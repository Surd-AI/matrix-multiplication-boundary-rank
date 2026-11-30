"""Rational-interval validation of a tapered finite Pass chain over Q."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
OLD=HERE.parent/"frontier"/"unequal"
sys.path.insert(0,str(OLD))
from sharpened_audit import check_endpoint
from review import binlog, floor, ceiling


def integer(lo,hi,fun):
    a,b=fun(lo),fun(hi)
    assert a==b
    return a


@lru_cache(None)
def stage(c,D,s):
    a,b=binlog(c+2); dl,du=binlog(D+1); tl,tu=binlog(c);rl,ru=binlog(3)
    m=integer(2*D*a-du,2*D*b-dl,floor)
    u=integer(2*D*tl,2*D*tu,ceiling)
    extra=integer(s*rl,s*ru,floor)
    h=m+extra-u
    assert h>0
    width,rest=divmod(m,s)
    q=(s+rest)<<width
    nodes=1+3*((q+3*q-2*s)+(3*q-s))
    grid=(nodes-1).bit_length()
    return m,u,h,grid


def up_log2(n):
    shift=max(0,n.bit_length()-90)
    z=(n+(1<<shift)-1)>>shift
    return Q(ceiling((shift+binlog(z)[1])*(1<<60)),1<<60)


def verify_row(params,tail,p,eb,mu,ip,tp,tau=Q(2251,1000),endpoints=None,startup=None):
    C,T,D,s=params
    assert all(c>=1 for c in tail) and p>0
    warm=tuple(c for n in range(1,T) for c in (3*n-1,3*n)) if startup is None else tuple(startup)
    seq=warm+(C,)*p+tuple(tail)
    counts=Counter(seq)
    profile={c:stage(c,D,s) for c in counts}
    copy_exponent=2*s
    Wmin=max([0]+[profile[c][0]-i*copy_exponent for i,c in enumerate(seq)])
    entry=ip*eb; entry_rank=mu*entry
    Z=tp*eb; terminal_rank=mu*Z
    if endpoints is not None:
        entry,entry_rank,Z,terminal_rank=endpoints
    W=max(Wmin,ceiling(entry_rank/3))
    after=0;Zmin=0
    for c in reversed(seq):
        _,u,h,_=profile[c]
        Zmin=max(Zmin,u-after)
        after+=h
    assert Z>=Zmin
    for j,c in enumerate(seq):
        assert W+j*copy_exponent >= profile[c][0]
    x=y=1
    for j,c in enumerate(seq):
        if j%2==0:
            y+=(x+2*y+c-2)//c
        else:
            x+=(y+2*x+c-2)//c
    A=x+y-1
    grid=sum(profile[c][3]*v for c,v in counts.items())
    side=entry+Z+after
    cost=3*W+terminal_rank+3*copy_exponent*len(seq)+6*D*up_log2(A)+grid
    margin=tau*side-cost
    return dict(arity=C,warm_terminal=T,depth=D,coordinates=s,bulk_steps=p,tail=list(tail),
          entry_power=ip,terminal_power=tp,endpoint_log2=eb,endpoint_mu=str(mu),
          input_side_log2=entry,input_rank_upper_log2=str(entry_rank),terminal_rank_upper_log2=str(terminal_rank),
          W_min=Wmin,W=W,Z_min=Zmin,Z=Z,side_log2=side,rank_upper_log2=str(cost),
          grid_log2=grid,margin=str(margin),margin_decimal=float(margin),
          target=str(tau),length_bit_count=A.bit_length(),
          max_local_batch_exponent=max(v[0] for v in profile.values()),
          max_local_column_exponent=max(v[1]+v[2] for v in profile.values()))


def main():
    src=json.loads((HERE/"proposed.json").read_bytes())
    candidates=[]
    for _,params,tail,(eb,_),ip,tp in src["top"]:
        from search import score
        mu=Q(226,100)
        _,p,*_=score(tuple(params),tuple(tail),(eb,float(mu)),ip,tp,detail=True)
        # Tighten the proposal. Only exact positive margins are issued.
        for k in range(max(1,p-3),p+4):
            rec=verify_row(params,tail,k,eb,mu,ip,tp)
            if rec["margin_decimal"]>0 and Q(rec["margin"])>0:
                candidates.append(rec);break
    best=min(candidates,key=lambda x:x["side_log2"])
    best["old_side_log2"]=src["previous"]
    best["saved_side_bits"]=src["previous"]-best["side_log2"]
    best["coarse_seed_proof_margin"]=check_endpoint(226,100,best["endpoint_log2"])
    assert best["saved_side_bits"]>0
    (HERE/"witness.json").write_text(json.dumps(best,indent=2))
    print(best)


if __name__=="__main__":
    main()
