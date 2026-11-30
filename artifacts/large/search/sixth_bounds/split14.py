"""Two distinct zero rows per coordinate of the public ex14 support. Surd AI / GPT-6.2 Astra."""
from bisect import bisect_right
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from math import comb
import hashlib,json,re

HERE=Path(__file__).resolve().parent

@cache
def data():
    rows=[]
    for line in (HERE/'ex14.txt').read_text().splitlines():
        if re.match(r'^\d+\s*\|',line):rows.append(tuple(tuple(map(int,s.split(','))) for s in re.findall(r'\{([^}]+)\}',line)))
    assert len(rows)==14
    centers=[]
    for f in range(9):
        c,=(h for h in range(3) if all(f not in r[h] for r in rows));centers.append(c)
    axes=[(tuple(sorted(v))+tuple(sorted(w)),tuple(sorted(w))+tuple(sorted(u)),tuple(sorted(v))+tuple(sorted(u))) for u,v,w in rows]
    # policy[t][f] is the role applying the zero extension at this coordinate.
    policies=[[next(h for h in range(3) if h!=centers[f] and f not in r[h]) for f in range(9)] for r in rows]
    return rows,axes,centers,policies

@cache
def patterns():
    rows,axes,centers,policies=data();ans=[]
    for p in product(range(3),repeat=9):
        blocked=[None if j==0 else tuple(w for w in range(3) if w!=centers[f])[j-1] for f,j in enumerate(p)]
        if all(any(all(blocked[f]!=h or policies[t][f]!=h for f in range(9)) for t in range(14)) for h in range(3)):ans.append(p)
    return ans

def count(n):
    if n<1:raise ValueError('positive local dimension required')
    return sum((n-1)**p.count(0) for p in patterns())

@cache
def intervals(n):
    ps=[];ends=[]
    for p in patterns():
        sz=(n-1)**p.count(0)
        if sz:ps.append(p);ends.append((ends[-1] if ends else 0)+sz)
    return ps,ends

def digit_list(k,base,num):
    if base<=0 and num:raise ValueError('no regular digits at n=1')
    v=[0]*num
    for i in range(num-1,-1,-1):k,v[i]=divmod(k,base)
    assert not k;return v

def coordinates(index,n=9):
    ps,ends=intervals(n)
    if not 0<=index<ends[-1]:raise IndexError(index)
    i=bisect_right(ends,index);p=ps[i];ds=iter(digit_list(index-(ends[i-1] if i else 0),n-1,p.count(0)))
    return tuple(next(ds) if u==0 else n+1-u for u in p)

@cache
def reverse_patterns(n):return {p:i for i,p in enumerate(intervals(n)[0])}

def index(coordinates,n=9):
    if len(coordinates)!=9 or any(not 0<=z<=n for z in coordinates):raise ValueError('coordinate outside [0,n]^9')
    p=tuple(1 if z==n else 2 if z==n-1 else 0 for z in coordinates);i=reverse_patterns(n).get(p)
    if i is None:return None
    rem=0
    for z,u in zip(coordinates,p):
        if u==0:rem=rem*(n-1)+z
    return (intervals(n)[1][i-1] if i else 0)+rem

def unpermute(n,t,f,value):
    _,_,center,policy=data();other=tuple(w for w in range(3) if w!=center[f]);
    return 2*n-1-value if policy[t][f]==other[1] and value>=n-1 else value

def factor(role,t,z,row,col,n=9):
    """Coefficient of an entry of role X, Y or physical output in slot t."""
    _,axes,center,_=data();v=1
    for f,x in zip(axes[t][role],digit_list(row,n,3)+digit_list(col,n,3)):
        k=unpermute(n,t,f,z[f])
        if k==n and role==center[f]:v=-v
        elif k!=x:return 0
    return v

def dense(n):
    import numpy as np
    rows,axes,center,_=data();rng=np.random.default_rng(1283+n);N=n**3
    left,right=rng.integers(-2,3,size=(2,14,N,N),dtype=np.int64)
    def embed(a,t,h):
        arr=a.reshape([n]*6);dims=axes[t][h]
        for i,f in enumerate(dims):
            extra=-arr.sum(axis=i,keepdims=True) if h==center[f] else np.zeros_like(np.take(arr,[0],axis=i))
            arr=np.concatenate((arr,extra),axis=i);perm=[unpermute(n,t,f,v) for v in range(n+1)];arr=np.take(arr,perm,axis=i)
        return arr.transpose(np.argsort(dims)).reshape(tuple(n+1 if f in dims else 1 for f in range(9)))
    def fold(a,t,h):
        dims=axes[t][h];order=sorted(dims);a=a.sum(axis=tuple(f for f in range(9) if f not in dims));a=a.transpose([order.index(f) for f in dims]);
        for i,f in enumerate(dims):
            a=np.take(a,[unpermute(n,t,f,v) for v in range(n+1)],axis=i);core=np.take(a,range(n),axis=i)
            a=core-np.take(a,[n],axis=i) if h==center[f] else core
        return a.reshape(N,N)
    aggA=sum(embed(v,t,0) for t,v in enumerate(left));aggB=sum(embed(v,t,1) for t,v in enumerate(right));Z=aggA*aggB
    for t in range(14):assert np.array_equal(fold(Z,t,2),left[t]@right[t]);
    for t,h in product(range(14),range(3)):
        i,k=map(int,rng.integers(N,size=2));x=np.zeros((N,N),dtype=np.int64);x[i,k]=1;ref=np.broadcast_to(embed(x,t,h),(n+1,)*9)
        for _ in range(20):
            z=tuple(rng.integers(n+1,size=9));assert factor(h,t,z,i,k,n)==ref[z]
    return 14*N*N

def verify():
    rows,ax,center,policy=data();h=Counter();forced=set()
    for t in product(range(14),repeat=3):
        if len(set(t))==1:continue
        single=[]
        for f,c in enumerate(center):
            present=[s for s in range(3) if f not in rows[t[s]][s]]
            if len(present)==1:assert present==[c];single.append((t[c],f))
        assert single;h[len(single)]+=1
        if len(single)==1:forced.add(single[0])
    assert len(forced)==126
    cnt=Counter(9-p.count(0) for p in patterns());coef=[sum(v*comb(9-j,i)*(-1)**(9-j-i) for j,v in cnt.items() if 9-j>=i) for i in range(9,-1,-1)]
    checks=[]
    for n in (1,2,3,9):
        for p,end in zip(*intervals(n)):
            sz=(n-1)**p.count(0)
            for t in (end-1,end-sz):assert index(coordinates(t,n),n)==t
        checks.append([n,count(n)])
    base=8307*10388+3*728**2+2*728+1
    report=dict(author='Surd AI',model='GPT-6.2 Astra',source_sha256=hashlib.sha256((HERE/'ex14.txt').read_bytes()).hexdigest(),
       centered_roles=center,forced_row_coordinates=len(forced),offdiagonal_singleton_histogram=sorted(h.items()),
       coefficients_in_n_minus_one=[cnt[j] for j in range(10)],coefficients_in_n=coef,packet_sizes=checks,
       dense_integer_output_entries={n:dense(n) for n in (1,2,3)},rank_3645_with_archived_729_tails=6*count(9)+9*base)
    (HERE/'split14-verified.json').write_text(json.dumps(report,indent=2)+'\n');print(report)
if __name__=='__main__':verify()
