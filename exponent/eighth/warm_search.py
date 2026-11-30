"""Search explicit finite Pass chains. Float arithmetic proposes only."""
from functools import lru_cache
from pathlib import Path
from math import ceil, floor, log2, sqrt
import json
import numpy as np
HERE=Path(__file__).resolve().parent
FIFTH=HERE.parent/'fifth'
@lru_cache(None)
def bank(limit,cap):
    sc=np.full((limit+1,limit+1),-np.inf)
    prev=np.zeros(sc.shape,dtype='int16')
    sc[1,1]=0
    # SECQUOIA's length-one side base C(1,b) is exactly a matrix wire of size b.
    for b in range(2,min(64,limit)+1):
        sc[b,1]=sc[1,b]=log2(b)
        prev[b,1]=prev[1,b]=-b
    for total in range(2,2*limit):
        aa=np.arange(max(1,total-limit),min(limit,total-1)+1)
        bb=total-aa
        for c in range(1,cap+1):
            x=bb+(aa+2*bb+c-2)//c
            ok=x<=limit
            a,b,x=aa[ok],bb[ok],x[ok]
            val=sc[a,b]+log2(1+2/c)
            improved=val>sc[x,a]+1e-10
            sc[x[improved],a[improved]]=val[improved]
            prev[x[improved],a[improved]]=c
    def path(a,b):
        out=[]
        while prev[a,b]>0:
            c=int(prev[a,b]);out.append(c)
            # Loss of the old right length under ceil is injective in b.
            olda=b
            oldb=(c*a-olda+1)//(c+2)
            assert oldb+(olda+2*oldb+c-2)//c==a
            a,b=olda,oldb
        return (int(a),int(b)),tuple(out[::-1])
    return sc,path
@lru_cache(None)
def initial(C,a,b):
    lam=(1+sqrt(1+4*C*(C+2)))/(2*C)
    for _ in range(30*C):a,b=b+(a+2*b+C-2)//C,a
    return log2(a+b-1)-30*C*log2(lam)
def choose(C,tau,limit,cap):
    sc,recover=bank(limit,cap)
    a,b=np.indices(sc.shape)
    lam=(1+sqrt(1+4*C*(C+2)))/(2*C)
    # Max-norm envelope after an additive rounding compensation. Search candidates then replay exact ceil.
    val=tau/3*sc-np.log2(np.maximum(1,(lam+1)/(lam+(1+2/C)/lam)*(a+(1+2/C)/lam*b+(.8*C))))
    loc=np.unravel_index(np.argpartition(val.ravel(),-1200)[-1200:],val.shape)
    hits=[]
    for a,b in zip(*loc):
        if min(a,b)==0 or not np.isfinite(sc[a,b]):continue
        init,path=recover(a,b)
        hits.append((tau/3*sc[a,b]-initial(C,int(a),int(b)),init,path))
    return sorted(hits,reverse=True)[:4]
if __name__=='__main__':
    out={}
    for C,tau in [(24,2.2505),(55,2.2501)]:
        orig=json.loads((FIFTH/'tighter'/('22505.json' if C==24 else '22501.json')).read_bytes())['startup']
        vals=[(tau/3*sum(log2(1+2/c) for c in orig)-initial(C,102,102),(1,1),tuple(orig))]
        for cap in [36,64,110]:
            vals.extend(choose(C,tau,280,cap))
        out[str(C)]={'baseline':vals[0][0],'proposals':sorted(set(vals),reverse=True)[:8]}
        print(C, vals[0][0],[(round(v,7),i,len(p),max(p,default=0)) for v,i,p in out[str(C)]['proposals']],flush=True)
    (HERE/'warm-candidates.json').write_text(json.dumps(out,indent=2))

