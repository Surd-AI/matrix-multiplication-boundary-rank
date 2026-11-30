"""Physical rational factors for a 14,406-square product; rows and columns are zero based."""
import argparse
from fractions import Fraction
from functools import cache,lru_cache
from itertools import islice
import hashlib
import json
from pathlib import Path
import sys
import numpy as np

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/"library"))
sys.path.insert(0,str(HERE.parent/"sixth_subpack"))
sys.path.insert(0,str(HERE.parent/"sixth_boundary"))
import lita_lita as lita
from leaf import six
from access import factor as border_factor
from boundary import boundary_rank

LOCK="f647f616a9ae89d2031628ded38dec2d56a274f00670c98bb9dfff8dea87acef"
FILE=HERE.parent/"seventh_support/lifted-final.json"
assert hashlib.sha256(FILE.read_bytes()).hexdigest()==LOCK
SPEC=json.loads(FILE.read_bytes())
OMIT=[[set(s) for s in triple] for triple in SPEC["omitted_coordinates"]]
AXES=[(sorted(v)+sorted(w),sorted(w)+sorted(u),sorted(v)+sorted(u)) for u,v,w in OMIT]
CENTER=SPEC["verification"]["centers"]
PIVOT=[[7 if min(h for h in range(3) if h!=CENTER[f])==next(h for h in range(3) if h!=CENTER[f] and f not in r[h])
        else 6 for f in range(12)] for r in OMIT]
FULL=(1<<38)-1


@cache
def transitions(f):
    return [(h,sum(1<<t for t,r in enumerate(OMIT) if f in r[h])) for h in range(3) if h!=CENTER[f]]


def leg_state(f,z,legs,d):
    if z<d-1:return legs
    which=0 if z==d else 1
    h,mask=transitions(f)[which]
    out=list(legs)
    out[h]&=mask
    return tuple(out)


@cache
def remainder(f,legs,d):
    if not all(legs):return 0
    if f==12:return 1
    return ((d-1)*remainder(f+1,legs,d)+remainder(f+1,leg_state(f,d,legs,d),d)
            +remainder(f+1,leg_state(f,d-1,legs,d),d))


def coordinates(t,d):
    legs=(FULL,)*3
    if not 0<=t<remainder(0,legs,d):raise IndexError(t)
    node=[]
    for f in range(12):
        for z in range(d+1):
            after=leg_state(f,z,legs,d)
            size=remainder(f+1,after,d)
            if t<size:
                node.append(z)
                legs=after
                break
            t-=size
    return node


def local(h,slot,node,row,col,d):
    digits=[]
    for v in (row,col):
        part=[]
        for _ in range(4):
            v,x=divmod(v,d)
            part.append(x)
        digits+=part[::-1]
    value=1
    for f,x in zip(AXES[slot][h],digits):
        k=node[f]
        if PIVOT[slot][f]==6 and k>=d-1:k=2*d-1-k
        if k==d and CENTER[f]==h:value=-value
        elif k!=x:return 0
    return value


@lru_cache(maxsize=12)
def lita_term(n,t):
    # The published LITA generator emits these five finite families in this order.
    # Stream to the chosen term so that large sparse coefficient objects need not
    # be materialised. The same term's three factors share their common scale.
    coords=lita._Coordinates(n)
    views=tuple(lita._View(coords,j) for j in range(3))
    families=(lita._triangle_terms,lita._edge_terms,lita._vertex_terms,lita._boundary_terms,lita._center_terms)
    stream=(row for f in families for row in f(coords,views) if all(row))
    return next(islice(stream,t,t+1)),coords.grid


def leaf_value(n,t,h,i,j):
    terms,den=lita_term(n,t)
    index=i*n+j if h!=2 else j*n+i
    return Fraction(terms[h].get(index,0),den)


PACK=SPEC["rank_bound"]
INNER=lita.lita_rank(48)*lita.lita_rank(50)
TAIL=INNER+boundary_rank(2400,2400,2400)
RANK=4*PACK+TAIL


def coefficient(h,t,i,j):
    if h not in (0,1,2) or not 0<=t<RANK or not (0<=i<14406 and 0<=j<14406):raise IndexError((h,t,i,j))
    a,x=divmod(i,2401)
    b,y=divmod(j,2401)
    outer=six()[h,:,6*a+b]
    if t<4*PACK:
        g,tt=divmod(t,PACK)
        node=coordinates(tt,7)
        return sum(int(outer[38*g+s])*local(h,s,node,x,y,7) for s in range(38))
    t-=4*PACK
    c=int(outer[152])
    if not c:return 0
    if t>=INNER:return c*border_factor(2400,2400,2400,t-INNER)[h].get(x*2401+y,0)
    if x==2400 or y==2400:return 0
    u,v=divmod(t,lita.lita_rank(50))
    return c*leaf_value(48,u,h,x//50,y//50)*leaf_value(50,v,h,x%50,y%50)


def dense_check(d):
    # Independently build the signed evaluation arrays and multiply them over Z.
    # Compare every entry of every product to a classical matrix multiplication.
    n=d**4
    rng=np.random.default_rng(38000+d)
    left,right=rng.integers(-2,3,(2,38,n,n),dtype=np.int64)
    def direct(h,slot,x):
        dims=AXES[slot][h]
        arr=x.reshape((d,)*8)
        for k,f in enumerate(dims):
            extra=(-arr.sum(axis=k,keepdims=True) if h==CENTER[f] else np.zeros_like(np.take(arr,[0],axis=k)))
            arr=np.concatenate((arr,extra),axis=k)
            if PIVOT[slot][f]==6:arr=np.take(arr,[*range(d-1),d,d-1],axis=k)
        return arr.transpose(np.argsort(dims)).reshape(tuple(d+1 if f in dims else 1 for f in range(12)))
    u=sum(direct(0,s,left[s]) for s in range(38))
    v=sum(direct(1,s,right[s]) for s in range(38))
    z=u*v
    for s in range(38):
        dims=AXES[s][2]
        a=z.sum(axis=tuple(f for f in range(12) if f not in dims))
        a=a.transpose([sorted(dims).index(f) for f in dims])
        for k,f in enumerate(dims):
            if PIVOT[s][f]==6:a=np.take(a,[*range(d-1),d,d-1],axis=k)
            last=np.take(a,[d],axis=k)
            a=np.take(a,list(range(d)),axis=k)
            if CENTER[f]==2:a=a-last
        assert np.array_equal(a.reshape(n,n),left[s]@right[s])
        for h in range(3):
            i,j=map(int,rng.integers(n,size=2))
            e=np.zeros((n,n),dtype=np.int64)
            e[i,j]=1
            whole=np.broadcast_to(direct(h,s,e),(d+1,)*12)
            for _ in range(10):
                node=tuple(rng.integers(d+1,size=12))
                assert whole[node]==local(h,s,node,i,j,d)
    return 38*n*n


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--get",type=int,nargs=4)
    a=ap.parse_args()
    if a.get:
        print(coefficient(*a.get))
    else:
        assert remainder(0,(FULL,)*3,7)==PACK
        assert (INNER,TAIL,RANK)==(2180836404,2198121205,270104886837)
        assert six().shape==(3,153,36)
        tests=[dense_check(d) for d in (1,2)]
        nonzero_packet_tests=0
        for g in range(4):
            for h in range(3):
                combined=six()[h,38*g:38*g+38].sum(axis=0)
                for index in np.flatnonzero(combined):
                    p=int(index)
                    # The lexicographically first node is all zero and every one
                    # of the 38 embeddings maps entry (0,0) to coefficient +1.
                    assert coefficient(h,g*PACK,(p//6)*2401,(p%6)*2401)==int(combined[p])
                    nonzero_packet_tests+=1
        assert nonzero_packet_tests>0
        # Query nonzero factors on each of the two rational leaf legs composed
        # in the tail; the six-dimensional outer leaf is checked in six().
        for h in range(3):
            p=int(np.flatnonzero(six()[h,152])[0])
            pos=[]
            for n in (48,50):
                form,_=lita_term(n,0)
                idx=next(j for j,v in form[h].items() if v)
                i,j=divmod(idx,n)
                pos.append((j,i) if h==2 else (i,j))
            i,j=(50*aa+bb for aa,bb in zip(*pos))
            assert coefficient(h,4*PACK,(p//6)*2401+i,(p%6)*2401+j)
            assert coefficient(h,4*PACK+INNER,(p//6)*2401+2400,(p%6)*2401+2400)
        receipt=dict(field="Q",n=14406,rank=RANK,packet=PACK,tail=TAIL,outer_rank=153,
                     original_public_composition=277076124105,public_dense=282511299380,
                     saved_against_public_composition=277076124105-RANK,saved_against_table=282511299380-RANK,
                     large_nonzero_packet_factor_checks=nonzero_packet_tests,
                     small_packet_integer_outputs=tests,public_LITA_leaf_sizes=[48,50],
                     source_rank_formula_checked=True,full_14406_tensor_expanded=False)
        (HERE/"physical14406.json").write_text(json.dumps(receipt,indent=2)+"\n")
        print(receipt)
