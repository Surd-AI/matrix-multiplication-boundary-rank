"""Signed outer cancellations for the rational 3645-square construction.

Surd AI. GPT-6.2 Astra contributed the gauge choice, integer proof and assembly.
"""
from bisect import bisect_right
from functools import cache
import json
from pathlib import Path
import sys
import numpy as np
from access import Square
from assign import WIRES
from collide import allowed_count, components, equal_fines, patterns, split_pivots
from exact import reorder
from split14 import factor
import rational3645 as q

HERE = Path(__file__).resolve().parent


def chosen_signs(assignment):
    rows = q.outer()
    signs = np.ones((3,93),dtype=np.int64)
    used = set()
    for _,h,_,_,a,b,_ in assignment["selected"]:
        assert a not in used and b not in used
        used.update((a,b))
        if np.array_equal(rows[h,a],rows[h,b]):
            signs[h,b] = signs[(h+1)%3,b] = -1
        assert np.array_equal(rows[h,a]*signs[h,a],-rows[h,b]*signs[h,b])
    assert np.all(np.prod(signs,axis=0)==1)
    return signs


def certificate():
    assignment = json.loads((HERE/"assignment.json").read_bytes())
    signs = chosen_signs(assignment)
    signed = q.outer()*signs[:,:,None]
    pv = split_pivots()
    pats = list(patterns(pv))
    groups = []
    for g,(rows,bases) in enumerate(zip(assignment["groups"],assignment["bases"])):
        axes = reorder(bases)
        pairs = [(h,x,y) for grp,h,x,y,*_ in assignment["selected"] if grp==g]
        events = []
        for kinds,n,_,active in pats:
            normal = {f:i for i,f in enumerate(f for f,value in enumerate(kinds) if not value)}
            equations = set()
            for h,x,y in pairs:
                if set(active[h]) != {x,y}:
                    continue
                assert not np.any(signed[h,rows[x]] + signed[h,rows[y]])
                profiles = []
                for t in (x,y):
                    profiles.append(tuple(normal[f] if f in normal else
                                          -2 if 7+kinds[f]==pv[t][f] else -1 for f in axes[t][h]))
                eq = equal_fines(profiles)
                if eq is None:
                    continue
                assert profiles[0].count(-2)==profiles[1].count(-2)
                cl = components(n,eq)
                equations.add(tuple((i,j) for i in range(n) for j in range(i) if cl[i]==cl[j]))
            if equations:
                conditions = sorted(equations)
                removed = 8**n-allowed_count(n,8,conditions)
                events.append((sum(k*3**i for i,k in enumerate(kinds)),removed,conditions))
        groups.append(dict(rows=rows,bases=bases,saving=sum(x[1] for x in events),events=events))
    saving = sum(x["saving"] for x in groups)
    result = dict(n=3645,field="Q",groups=groups,tail_rows=assignment["tail"],signs=signs.tolist(),
                  rank=q.RANK-saving,savings=saving,baseline=q.RANK)
    (HERE/"signed-certificate.json").write_text(json.dumps(result,separators=(",",":"))+"\n")
    return result


class SignedSquare(Square):
    def __init__(self,filename="signed-triples.json"):
        self.spec=json.loads((HERE/filename).read_bytes())
        self.ends=[]
        for g in self.spec["groups"]:
            self.ends.append((self.ends[-1] if self.ends else 0)+q.PACK-g["saving"])
        self.outer = np.array(self.spec["signs"])[:,:,None]*q.outer()
        self.rank = self.ends[-1]+9*q.TAIL
        assert self.rank==self.spec["rank"]

    def local(self,g,h,z,rr,cc,coarse):
        group = self.spec["groups"][g]
        u,v = WIRES[h]
        val = 0
        for t,r in enumerate(group["rows"]):
            w = int(self.outer[h,r,coarse])
            if w:
                bases = group["bases"][t]
                val += w*factor(h,t,z,self.old_index(rr,bases[u]),self.old_index(cc,bases[v]))
        return val

    def coefficient(self,h,t,i,j):
        if h not in (0,1,2) or not 0<=t<self.rank or not (0<=i<3645 and 0<=j<3645):
            raise IndexError((h,t,i,j))
        ib,ii=divmod(i,729)
        jb,jj=divmod(j,729)
        if t<self.ends[-1]:
            g=bisect_right(self.ends,t)
            z=self.coordinates(g,t-(self.ends[g-1] if g else 0))
            return self.local(g,h,z,ii,jj,5*ib+jb)
        slot,inner=divmod(t-self.ends[-1],q.TAIL)
        row=self.spec["tail_rows"][slot]
        w=int(self.outer[h,row,5*ib+jb])
        if not w:return 0
        if inner>=q.INNER:
            return w*q.shell_factor(728,728,728,inner-q.INNER)[h].get(729*ii+jj,0)
        if ii==728 or jj==728:return 0
        big,small=divmod(inner,9846)
        return w*q.leaf_value(26,h,big,ii//28,jj//28)*q.leaf_value(28,h,small,ii%28,jj%28)


if __name__=="__main__":
    if len(sys.argv)==5:
        print(SignedSquare().coefficient(*map(int,sys.argv[1:])))
    else:
        data=certificate()
        scheme=SignedSquare("signed-certificate.json")
        for g,entry in enumerate(data["groups"]):
            scheme.coordinates(g,q.PACK-entry["saving"]-1)
        print("Q rank",scheme.rank,"removed",data["savings"])
