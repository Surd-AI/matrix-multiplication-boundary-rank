"""Signed physical factors for the restricted and full private-node constructions."""
from bisect import bisect_right
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path
import argparse, gzip, json
import numpy as np
from weighted import HERE, ROWS


def indices(mask):
    return [f for f in range(12) if mask>>f&1]


def digits(i,k,d):
    result=[0]*k
    for a in range(k-1,-1,-1):
        i,result[a]=divmod(i,d)
    return result


@cache
def local(d,integer,omit):
    # Each row lifts one of three roles as a function of z and the original digit.
    grow=integer and d%2==1
    D=d+2+grow
    eta=[(-1)**i for i in range(D)]
    if D%2:eta[-2:]=[1,-2]
    x=D-3
    first,second=(h for h in range(3) if h!=omit)
    u,v=(x+first,x+second) if grow else (x+second,x+first)
    outside=[j for j in range(D) if j not in (u,v) and not (grow and j==x+omit)]
    assert len(outside)==d and sum(eta)==0
    F=[[[1]*d for _ in range(D)] for _ in range(3)]
    for z in range(D):
        for j,o in enumerate(outside):
            F[first][z][j]=int(z==o)-(Fraction(eta[o],eta[u]) if z==u else 0)
            F[second][z][j]=(Fraction(1,eta[o]) if z==o else 0)-(Fraction(1,eta[v]) if z==v else 0)
    return eta,F


@cache
def axes(slot,h):
    a,b,c=map(indices,ROWS[slot])
    return ((b+c),(c+a),(b+a))[h]


def factor(d,integer,slot,h,node,i,j):
    value=prod(local(d,integer,0)[0][z] for z in node) if h==0 else 1
    for f,col in zip(axes(slot,h),digits(i,4,d)+digits(j,4,d)):
        o=next(role for role,m in enumerate(ROWS[slot]) if m>>f&1)
        value*=local(d,integer,o)[1][h][node[f]][col]
        if not value:break
    return value


class NodeIndex:
    """Unrank live nodes in 6+6 macro groups, then in ordinary base-x digits."""
    def __init__(self,d,integer,slots):
        self.x=d-1+int(integer and d%2==1)
        self.kinds=np.array([digits(i,6,4) for i in range(4096)],dtype=np.int8)
        self.free=(self.kinds==0).sum(axis=1)
        bits=1<<np.arange(6)
        self.block=[]
        for h in range(3):
            block=(self.kinds==h+1)
            if integer and d%2==1:block=(self.kinds!=0)&~block
            self.block.append((block*bits).sum(axis=1))
        self.ideals=[np.array([any((s&ROWS[t][h])==s for t in slots) for s in range(4096)])
                     for h in range(3)]
        self.powers=[self.x**k for k in range(7)]
        self.ends=[0]
        hist=np.zeros(13,dtype=np.int64)
        for a in range(4096):
            ok=self.suffixes(a)
            counts=np.bincount(self.free[ok],minlength=7)
            k=int(self.free[a]);hist[k:k+7]+=counts
            size=self.powers[k]*sum(int(v)*p for v,p in zip(counts,self.powers))
            self.ends.append(self.ends[-1]+size)
        self.poly=hist.tolist()

    def suffixes(self,a):
        ok=np.ones(4096,dtype=bool)
        for h,b in enumerate(self.block):
            ok &= self.ideals[h][b[a]|(b<<6)]
        return np.flatnonzero(ok)

    def coordinates(self,t):
        if not 0<=t<self.ends[-1]:raise IndexError(t)
        a=bisect_right(self.ends,t)-1
        offset=t-self.ends[a]
        for b in self.suffixes(a):
            free=int(self.free[a]+self.free[b])
            w=self.x**free
            if offset>=w:offset-=w;continue
            values=iter(digits(offset,free,self.x))
            return tuple(next(values) if not k else self.x+int(k)-1 for k in (*self.kinds[a],*self.kinds[b]))
        raise AssertionError(t)


SPEC=json.loads((HERE/'selected93.json').read_bytes())
OUTER=HERE.parents[1]/'closure/f2flags/leaves/5x5x5_m93_c843_ZT.json.gz'

@cache
def outer():
    a=json.loads(gzip.decompress(OUTER.read_bytes()))
    U,V,W=(np.array(a[k],dtype=np.int64) for k in 'uvw')
    return np.array([U,V,W.reshape(93,5,5).transpose(0,2,1).reshape(93,25)])

@cache
def indexed(d=14):
    return NodeIndex(d,True,tuple(SPEC['rows']))

def coefficient(h,t,i,j,d=14):
    n=5*d**4
    if h not in range(3) or not (0<=i<n and 0<=j<n):raise IndexError((h,t,i,j))
    node=indexed(d).coordinates(t)
    I,x=divmod(i,d**4);J,y=divmod(j,d**4)
    return sum(int(w)*factor(d,True,s,h,node,x,y)
               for w,s in zip(outer()[h,:,5*I+J],SPEC['rows']) if w)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--get',type=int,nargs=4,metavar=('LEG','TERM','I','J'))
    a=ap.parse_args()
    if a.get:print(coefficient(*a.get))
    else:print(indexed().ends[-1])
