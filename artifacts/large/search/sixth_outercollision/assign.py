"""Arrange equal outer factors in pairs of active slots; freely permute the three fine digits of each wire."""
from collections import defaultdict
from itertools import permutations
from random import Random
import json
import collide
from collide import HERE,AXES,CENTER,OUTER,split_pivots,patterns,equal_fines,components

IDENTITY=(0,1,2)
WIRES=((0,1),(1,2),(0,2))

def pair_weights(pats):
    pv=split_pivots()
    hist=defaultdict(lambda:defaultdict(int))
    for kinds,n,_,active in pats:
        vs={f:i for i,f in enumerate(f for f,k in enumerate(kinds) if k==0)}
        for h,slots in enumerate(active):
            if len(slots)!=2:continue
            arr=[]
            for t in slots:
                arr.append(tuple(vs[f] if f in vs else -2 if 7+kinds[f]==pv[t][f] else -1 for f in AXES[t][h]))
            # Relabel just the used ordinary variables preserving their equalities.
            classes={};norm=[]
            for row in arr:
                norm.append(tuple(classes.setdefault(x,len(classes)) if x>=0 else x for x in row))
            hist[h,slots][tuple(norm),n-len(classes)]+=1
    weights=[]
    for (h,slots),values in hist.items():
        best=(-1,(),())
        for p in permutations(range(3)):
            for q in permutations(range(3)):
                tot=0
                for ((a,b),free),rep in values.items():
                    eq=equal_fines([a,tuple(b[x] for x in p)+tuple(b[x+3] for x in q)])
                    if eq is None:continue
                    n=max(a+b)+1
                    tot+=rep*8**(free+len(set(components(n,eq))))
                best=max(best,(tot,p,q))
        if best[0]:weights.append((best[0],h,slots,best[1],best[2]))
    return sorted(weights,reverse=True)

def solve():
    pats=list(patterns(split_pivots()));weights=pair_weights(pats)
    print('best for each slot pair',weights[:10],flush=True)
    pairs=defaultdict(list)
    for h in range(3):
        for a,b in combinations(range(93),2):
            if OUTER[a][h]==OUTER[b][h]:pairs[h].append((a,b))
    rng=Random(84085);best=0
    for it in range(100):
        used=set();arr=[[None]*14 for i in range(6)];basis=[[[IDENTITY]*3 for t in range(14)] for i in range(6)]
        selected=[];score=0
        candidates=[(rank*(.70+.30*rng.random()),rank,h,ts,p,q,a,b,g) for rank,h,ts,p,q in weights for a,b in pairs[h] for g in range(6)]
        for _,rank,h,(x,y),p,q,a,b,g in sorted(candidates,reverse=True):
            if a in used or b in used or arr[g][x] is not None or arr[g][y] is not None:continue
            used.update((a,b));arr[g][x],arr[g][y]=a,b
            basis[g][y][WIRES[h][0]]=p;basis[g][y][WIRES[h][1]]=q
            score+=rank;selected.append((g,h,x,y,a,b,rank))
        if score<=best:continue
        best=score;rem=[i for i in range(93) if i not in used];rng.shuffle(rem)
        for g in range(6):
            for t in range(14):
                if arr[g][t] is None:arr[g][t]=rem.pop()
        result=dict(weight_sum=score,groups=arr,bases=basis,tail=rem,selected=selected)
        (HERE/'assignment.json').write_text(json.dumps(result,indent=1)+'\n')
    print('best (before intersections)',best,flush=True)
if __name__=='__main__':
    from itertools import combinations
    solve()
