"""Replay accepted endpoints, physical adjacencies and every actual integer length step.

No parameter search or pricing module is imported. Fractions bound every proof inequality.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import chain, repeat
from math import ceil, floor
from pathlib import Path
import json
import sys


HERE=Path(__file__).resolve().parent
FIFTH=HERE.parent.parent/"fifth"
sys.path.insert(0,str(FIFTH))
from certify import binlog, integer
from all_sizes import peak_gap


def read(path):
    return json.loads(path.read_bytes())


def recount(a,D,s):
    cl,cu=binlog(a+2)
    dl,du=binlog(D+1)
    m=integer(2*D*cl-du,2*D*cu-dl,floor)
    cl,cu=binlog(a)
    u=integer(2*D*cl,2*D*cu,ceil)
    cl,cu=binlog(3)
    g=m+integer(s*cl,s*cu,floor)-u
    h,j=divmod(m,s)
    q=1 << h
    p=(s-j)*(q-1)+j*(2*q-1)
    k=(3*p).bit_length()
    return m,u,g,k,max((3*p+1).bit_length(),(4*q*(1+int(j>0))-1).bit_length())


def endpoint(which, cert):
    mu=Q(2251,1000)
    I,Z=cert["input_side_log2"],cert["terminal_side_log2"]
    if which=="22501":
        assert min(I,Z)>=43969473469026==read(FIFTH/"replay.json")["uniform_threshold_log2"]
        return I*mu,Z*mu
    coins={230832668:Q(57,25)*230832668,2722324:Q(2321,1000)*2722324,
           288958:Q(2371,1000)*288958,1:Q(28074,10000)}
    coarse=read(FIFTH/"dynamic-witness.json")["coarse_kernels"]
    for r in (coarse["input"],coarse["output"]):
        coins[r["side_log2"]]=Q(r["rank_upper_log2"])+38
    def price(label,side):
        terms=cert["endpoint_representations"][label]
        assert sum(v*n for v,n in terms)==side
        return sum(coins[v]*n for v,n in terms)
    return price("entry",I),price("exit",Z)


def verify(data):
    name=data["name"]
    seed=read(FIFTH/"tighter"/(name+".json"))
    cert=data["variants"][-1]
    D,s,c=seed["D"],seed["s"],seed["C"]
    count=Counter(seed["startup"]+seed["tail"])
    p=cert["bulk"]
    count[c]+=p
    pr={h:recount(h,D,s) for h in count}
    grid=sum(pr[h][3]*v for h,v in count.items())
    total=sum(pr[h][2]*v for h,v in count.items())
    I,Z,W=cert["input_side_log2"],cert["terminal_side_log2"],cert["W"]
    ci,co=endpoint(name,cert)
    assert ci<=3*W and ci==Q(cert["input_rank_log2"]) and co==Q(cert["terminal_rank_log2"])
    ranked=cert["side_log2"]
    assert ranked==I+Z+total and grid==cert["total_regular_or_raw_grid_log2"]
    tau=Q(seed["target"])
    a=b=1
    for step,h in enumerate(chain(seed["startup"],repeat(c,p),seed["tail"])):
        m,u,g,_,_=pr[h]
        total-=g
        assert W+2*s*step>=m and Z+total>=u
        if step%2:
            a+=(b+2*a+h-2)//h
        else:
            b+=(a+2*b+h-2)//h
    assert total==0
    L=a+b-1
    e=cert["degree"]
    assert max(L.bit_length(),max(k[4] for k in pr.values()),330949)<=e
    shift=max(0,L.bit_length()-280)
    tight_upper=shift+binlog(-(-L//(1<<shift)))[1]
    cost=3*W+co+6*s*(step+1)+grid+6*D*tight_upper+(e*e-1).bit_length()
    assert cost<=Q(cert["rank_log2_upper"]) and tau*ranked-cost>=Q(cert["margin"])>0
    # Rebuild the length envelope from the exact leading half rounds.
    a=b=1
    for h in seed["startup"]+[c]*seed["exact_initial_bulk_rounds"]:
        a,b=b+(a+2*b+h-2)//h,a
    lam=Q(seed["perron_upper"])
    K=Q(max([c]+seed["tail"])-2,3)
    amp=max((a+K)/lam,b+K)
    f1,f2=lam,Q(1)
    for h in seed["tail"]:
        f1,f2=f2+(f1+2*f2)/h,f1
    def upper(x):
        return binlog(x.numerator)[1]-binlog(x.denominator)[0]
    rho=upper(lam)
    Lbound=upper(amp*(f1+f2))+(p-seed["exact_initial_bulk_rounds"])*rho
    base_charge=3*W+co+6*s*(step+1)+grid+6*D*Lbound+(e*e-1).bit_length()
    assert ceil(Lbound)+1<=e and 0<rho<1 and c*lam**2>=lam+c+2
    _,u,g,k,_=pr[c]
    assert Z+sum(pr[h][2] for h in seed["tail"])>=u
    assert W+2*s*len(seed["startup"])>=pr[c][0]
    slope=tau*g-6*s-k-6*D*rho-2
    coins=[(u,Q(rr)) for u,rr in read(FIFTH/"uniform-tighter.json")[0]["all_field_dyadic_gap_seeds"]]
    gap,extremal=peak_gap(g-1,coins,tau)
    wait=cert["uniform_wait"]
    guarantee=tau*ranked-base_charge+wait*slope-gap-tau
    assert slope>0 and guarantee>0 and ranked+wait*g==cert["uniform_side_log2"]
    return dict(name=name,single_log2=ranked,exact_length_bit_length=L.bit_length(),
                half_rounds_replayed=step+1,single_margin_lower_floor=floor(tau*ranked-cost),
                difference_envelope_minus_direct_charge=float(Q(cert["rank_log2_upper"])-cost),
                uniform_log2=ranked+wait*g,uniform_margin_lower_floor=floor(guarantee),
                worst_gap=extremal,common_extension_degree=e,base_field_cost_bits=(e*e-1).bit_length())


if __name__=="__main__":
    out=[verify(r) for r in read(HERE/"repriced.json")]
    (HERE/"audit.json").write_text(json.dumps(out,indent=2)+"\n")
    print(out)
