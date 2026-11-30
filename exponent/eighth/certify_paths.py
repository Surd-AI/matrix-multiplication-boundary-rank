"""Fixed-candidate whole-chain certification. All acceptance tests use integer or rational bounds."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import ceil,floor
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
FIFTH=HERE.parent/'fifth'
sys.path.insert(0,str(FIFTH/'tighter'))
from replay import log_interval,get_json
from uniform_replay import complete_gap_scan
sys.path.insert(0,str(HERE.parent/'sixth'/'sparse'))
from reprice import endpoints,lgup
def stage(c,D,s):
    cl,cu=log_interval(c+2);dl,du=log_interval(D+1)
    m=floor(2*D*cl-du);assert m==floor(2*D*cu-dl)
    cl,cu=log_interval(c);u=ceil(2*D*cu);assert u==ceil(2*D*cl)
    cl,cu=log_interval(3);h=floor(s*cl);assert h==floor(s*cu)
    q,r=divmod(m,s)
    # 3*sum(Q_i-1)+1 recovered degree nodes; largest outer-axis length < 4*2^(q+1).
    assert q> (3*s+1).bit_length()
    k=q+(3*(s+r)-1).bit_length()
    return m,u,m+h-u,k,max(k+1,q+4)
def until(start,c):
    a=b=1
    for h in start+[c]*(60*c):
        a,b=b+(a+2*b+h-2)//h,a
    return a,b
def check(name,code):
    rec=get_json(FIFTH/'tighter'/(name+'.json'))
    C,D,s,tail,tau=rec['C'],rec['D'],rec['s'],rec['tail'],F(rec['target'])
    old=get_json(HERE.parent/'sixth'/'sparse'/'repriced.json')
    old=next(k['variants'][-1] for k in old if k['name']==name)
    data=get_json(HERE/'warm-candidates.json')[str(C)]['proposals'][code]
    _,initial,seq=data
    assert initial==[2,1]
    start=[2]+seq # Literally reproduce the 2x1 base, from the 1x1 state.
    pr={h:stage(h,D,s) for h in set(start+[C]+tail)}
    m,u,g,k,_=pr[C];freq=Counter(start+tail);fixed=sum(pr[h][2]*n for h,n in freq.items())
    wmin=max([m-2*s*len(start),0]+[pr[h][0]-2*s*j for j,h in enumerate(start)])
    zmin=suf=0
    for h in reversed(tail):zmin=max(zmin,pr[h][1]-suf);suf+=pr[h][2]
    zmin=max(zmin,u-suf)
    W,I,ci,Z,co,basis=endpoints(name,rec,wmin,zmin,True)
    assert ci<=3*W
    lam=F(rec['perron_upper']);lr=lgup(lam);assert C*lam**2>=lam+C+2 and lr<1
    a,b=until(start,C);shift=F(max([C]+tail)-2,3)
    amp=max((a+shift)/lam,b+shift);ta,tb=lam,F(1)
    for h in tail:ta,tb=tb+(ta+2*tb)/h,ta
    intercept=lgup(amp*(ta+tb))-60*C*lr
    grid0=sum(pr[h][3]*n for h,n in freq.items())
    slope=tau*g-6*s-k-6*D*lr
    e=max(v[4] for v in pr.values())+64
    desc=(e*e-1).bit_length()
    side0=I+Z+fixed
    pre=3*W+co+6*s*len(start+tail)+grid0+6*D*intercept+desc
    p=max(60*C,floor((pre-tau*side0)/slope)+1)
    assert ceil(intercept+p*lr)+1<=e and all(v[2]>0 for v in pr.values())
    assert all(W+2*s*(len(start)+p+j)>=pr[h][0] for j,h in enumerate(tail))
    assert Z+suf+p*g>=max(pr[h][1] for h in start)
    v=side0+p*g
    surplus=tau*side0-pre+p*slope
    gap,deficit,_,_=complete_gap_scan(g-1,tau)
    wait=max(0,floor((gap+tau-surplus)/(slope-2))+1)
    assert surplus>0 and surplus+wait*(slope-2)>gap+tau
    return dict(name=name,target=str(tau),selector=code,depth=D,axes=s,C=C,start=start,tail=tail,bulk=p,
                W=W,I=I,Z=Z,qualified_endpoint_charges=[str(ci),str(co)],endpoint_basis=basis,
                side=v,b=v+wait*g,old_side=old['side_log2'],old_all=old['uniform_side_log2'],
                gain=g,slope=str(slope),intercept=str(intercept),e=e,descent_bits=desc,
                margin=str(surplus),uniform_wait=wait,worst_gap_and_crop=str(gap+tau),
                uniform_margin=str(surplus+wait*(slope-2)-gap-tau))
def main():
    # Only the already frozen finite sample is repriced. No new path search.
    cand=get_json(HERE/'warm-candidates.json')
    r=[]
    for name in ('22505','22501'):
        chosen=[]
        for idx in range(8):
            x=check(name,idx);chosen.append(x)
        best=min(chosen,key=lambda a:a['b'])
        print(name,[(z['selector'],round((1-z['b']/z['old_all'])*100,4)) for z in chosen],best['side'],best['b'],best['margin'],flush=True)
        r.append(best)
    (HERE/'certificates.json').write_text(json.dumps(r,indent=2)+'\n')
if __name__=='__main__':main()
