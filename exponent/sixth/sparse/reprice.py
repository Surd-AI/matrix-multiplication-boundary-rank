"""Reprice fixed Pass schedules with inside-out exact half-rounds and mixed endpoints.

Surd AI. GPT-6.2 Astra. Each comparison changes only the two labelled mechanisms.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor
from pathlib import Path
import json
import sys


HERE = Path(__file__).resolve().parent
FIFTH = HERE.parent.parent / "fifth"
sys.path.insert(0, str(FIFTH / "tighter"))
from replay import get_json, log_interval
from uniform_replay import complete_gap_scan


def lgup(x):
    return log_interval(x.numerator)[1]-log_interval(x.denominator)[0]


@lru_cache(None)
def stage(c,D,s):
    cl,cu = log_interval(c+2)
    dl,du = log_interval(D+1)
    m = floor(2*D*cl-du)
    assert m == floor(2*D*cu-dl)
    cl,cu = log_interval(c)
    u = ceil(2*D*cu)
    assert u == ceil(2*D*cl)
    xl,xu = log_interval(3)
    extra = floor(s*xl)
    assert extra == floor(s*xu)
    q,r = divmod(m,s)
    sums = (s+r) << q
    complete = 3*(sums-s) + 1
    raw = 3*(7*sums-3*s)+1
    fixed = 4*(1 << (q+int(r>0)))-1
    return m,u,m+extra-u,(raw-1).bit_length(),(complete-1).bit_length(),fixed.bit_length()


def kernels():
    base = get_json(FIFTH / "dynamic-witness.json")["coarse_kernels"]
    out = []
    for key in ("input","output"):
        row = base[key]
        out.append((row["side_log2"],Q(row["rank_upper_log2"])+38))
    for d,rate in ((230832668,Q(228,100)),(2722324,Q(2321,1000)),(288958,Q(2371,1000)),(1,Q(28074,10000))):
        out.append((d,rate*d))
    return sorted(out,key=lambda a:a[1]/a[0])


def endpoints(name, r, W, Z, adapt):
    if not adapt:
        eb,mu = r["endpoint_side_log2"],Q(r["endpoint_rate"])
        return (r["W"],r["input_power"]*eb,Q(r["input_power"]*eb)*mu,
                r["Z"],mu*r["Z"],["original"])
    if name == "22501":
        mu = Q(2251,1000)
        I = floor(3*W/mu)
        threshold = get_json(FIFTH/"fields.json")["all_n_threshold_log2"]
        assert min(I,Z) >= threshold
        return W,I,mu*I,Z,mu*Z,["existing any-field 2.251 uniform theorem",threshold]
    coins = kernels()
    def fill(size, cost, use, dimension, budget):
        use = list(use)
        for d, charge in coins[2:]:
            copies = (dimension-size)//d if budget is None else floor((budget-cost)/charge)
            copies = max(0,copies)
            size += copies*d
            cost += copies*charge
            if copies:
                use.append((d,copies))
        return size,cost,use
    tau=Q(r["target"])
    inputs=[]
    outputs=[]
    (va,ca),(vb,cb)=coins[:2]
    cap=max(ceil(3*W/tau),Z)+max(va,vb)
    for a in range(cap//va+1):
        for b in range((cap-a*va)//vb+1):
            size,cost=a*va+b*vb,a*ca+b*cb
            start=[(v,n) for v,n in ((va,a),(vb,b)) if n]
            vi,ci,ui=fill(size,cost,start,None,3*W)
            wz=max(W,ceil(ci/3))
            inputs.append((3*wz-tau*vi,wz,vi,ci,ui))
            zo,co,uo=fill(size,cost,start,Z,None)
            outputs.append((co-tau*zo,zo,co,uo))
    _,W,I,ci,ui=min(inputs)
    _,z,co,uo=min(outputs)
    assert z>=Z and ci<=3*W
    return W,I,ci,z,co,dict(entry=ui,exit=uo)


def run(name):
    r=get_json(FIFTH/"tighter"/(name+".json"))
    C,D,s=(r[k] for k in ("C","D","s"))
    tau=Q(r["target"])
    start,tail=r["startup"],r["tail"]
    prob={a:stage(a,D,s) for a in set(start+tail+[C])}
    m,u,g,raw,regular,_=prob[C]
    mult=Counter(start+tail)
    fixed=sum(v*prob[a][2] for a,v in mult.items())
    ahead=len(start)
    Wmin=max([0,m-2*s*ahead]+[prob[a][0]-2*s*j for j,a in enumerate(start)])
    suffix=0
    Zmin=0
    for a in reversed(tail):
        Zmin=max(Zmin,prob[a][1]-suffix)
        suffix+=prob[a][2]
    Zmin=max(Zmin,u-suffix)
    assert Wmin==r["W_min"] and Zmin==r["Z_min"]
    lam=Q(r["perron_upper"])
    rho=lgup(lam)
    K=Q(max([C]+tail)-2,3)
    a=b=1
    lead=r["exact_initial_bulk_rounds"]
    for h in start+[C]*lead:
        a,b=b+(a+2*b+h-2)//h,a
    amp=max((a+K)/lam,b+K)
    A,B=lam,Q(1)
    for h in tail:
        A,B=B+(A+2*B)/h,A
    intercept=lgup(amp*(A+B))-lead*rho
    e=r["common_extension_degree_worst_case"]
    desc=(e*e-1).bit_length()
    assert C*lam*lam >= lam+C+2 and 0<rho<1
    recv=[]
    gap,_,_,_=complete_gap_scan(g-1,tau)
    for adapt in (False, True):
        W,I,ci,Z,co,ui=endpoints(name,r,Wmin,Zmin,adapt)
        for conserve in (False,True):
            jgrid=4 if conserve else 3
            gc=prob[C][jgrid]
            grid0=sum(n*prob[a][jgrid] for a,n in mult.items())
            base=3*W+co+6*s*(len(start)+len(tail))+grid0+6*D*intercept+desc
            slope=tau*g-6*s-gc-6*D*rho
            v0=I+Z+fixed
            p=max(lead,floor((base-tau*v0)/slope)+1)
            assert p>=lead and all(pr[2]>0 for pr in prob.values())
            assert all(W+2*s*(len(start)+p+j)>=prob[h][0] for j,h in enumerate(tail))
            assert Z+suffix+p*g >= max(prob[h][1] for h in start)
            assert ci<=3*W and ceil(intercept+p*rho)+1<=e
            assert max(max(v[5],v[jgrid]+1) for v in prob.values())<=e
            v=v0+p*g
            L=intercept+p*rho
            grid=grid0+p*gc
            bill=3*W+co+6*s*(len(start)+p+len(tail))+grid+6*D*L+desc
            margin=tau*v-bill
            assert 0<margin<=slope
            # Insert j extra steps. e+j grows by a factor at most 2^j.
            wait=max(0,floor((gap+tau-margin)/(slope-2))+1)
            allmargin=margin+wait*(slope-2)-gap-tau
            assert allmargin>0
            recv.append(dict(adaptive_endpoints=adapt, summed_degree=conserve,
                input_side_log2=I,input_rank_log2=str(ci),W=W,terminal_side_log2=Z,
                terminal_rank_log2=str(co),endpoint_representations=ui,bulk=p,side_log2=v,
                original_printed_side_log2=r["side_log2"],rank_log2_upper=str(bill),
                margin=str(margin),margin_floor=floor(margin),previous_bulk_margin_upper_from_same_price=str(margin-slope),
                total_regular_or_raw_grid_log2=grid,degree=e,descent_bits=desc,
                uniform_wait=wait,uniform_side_log2=v+wait*g,uniform_margin_floor=floor(allmargin)))
    return dict(name=name,C=C,D=D,s=s,bulk_gain=g,raw_bulk_grid=raw,regular_bulk_grid=regular,variants=recv)


if __name__=="__main__":
    out=[run(n) for n in ("22505","22501")]
    (HERE/"repriced.json").write_text(json.dumps(out,indent=2)+"\n")
    for q in out:
        print(q["name"],[(i["side_log2"],i["uniform_side_log2"],i["margin_floor"]) for i in q["variants"]])
