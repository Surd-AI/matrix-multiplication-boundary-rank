"""Certify exactly which physical terms vanish, after substituting the given outer rows."""
from functools import cache
from itertools import combinations
import json
from assign import IDENTITY,WIRES
from collide import HERE,AXES,OUTER,split_pivots,patterns,components,equal_fines,allowed_count

def reorder(wires):
    return [[tuple(AXES[t][h][i] for i in wires[t][WIRES[h][0]])+
             tuple(AXES[t][h][3+i] for i in wires[t][WIRES[h][1]]) for h in range(3)] for t in range(14)]

def zero_partitioner(outer_rows):
    @cache
    def circuits(slots):
        allm=[outer_rows[t] for t in slots]
        a=0
        for v in allm:a^=v
        if a:return ()
        if not slots:return ((),)
        first,*others=slots
        parts=[];minimal=[]
        for k in range(1,len(slots)):
            for tail in combinations(others,k):
                block=(first,)+tail
                if any(s.issubset(block) for s in minimal):continue
                a=outer_rows[first]
                for v in tail:a^=outer_rows[v]
                if a:continue
                minimal.append(set(block))
                for rem in circuits(tuple(t for t in others if t not in block)):parts.append((block,)+rem)
        return tuple(parts)
    return circuits

def classify(group,basis,pats,pv):
    axes=reorder(basis);splitters=[zero_partitioner(tuple(OUTER[t][h] for t in group)) for h in range(3)]
    sums=0;hit=0;out=[]
    for kind,n,_,active in pats:
        ev=[];normal={f:i for i,f in enumerate(i for i in range(9) if kind[i]==0)}
        for h,ts in enumerate(active):
            partitions=splitters[h](ts)
            if not partitions:continue
            profiles={}
            for t in ts:
                profiles[t]=tuple(normal[f] if f in normal else (-2 if 7+kind[f]==pv[t][f] else -1) for f in axes[t][h])
            for blocks in partitions:
                constraints=set()
                for block in blocks:
                    q=equal_fines([profiles[t] for t in block])
                    if q is None:break
                    constraints.update(q)
                else:
                    cls=components(n,constraints)
                    closure=frozenset((i,j) for i in range(n) for j in range(i) if cls[i]==cls[j])
                    if any(old.issubset(closure) for old in ev):continue
                    ev=[old for old in ev if not closure.issubset(old)]
                    ev.append(closure)
        if ev:
            eqs=[sorted(b) for b in ev]
            count=8**n-allowed_count(n,8,eqs)
            if count:
                sums+=count;hit+=1
                out.append([sum(x*3**i for i,x in enumerate(kind)),count,eqs])
    return dict(rows=group,bases=basis,saving=sums,pattern_count=hit,events=out)

def run(src='assignment.json',dst='certificate.json'):
    a=json.loads((HERE/src).read_bytes());pv=split_pivots();pats=list(patterns(pv))
    sources=[]
    for g,(rows,basis) in enumerate(zip(a['groups'],a['bases'])):
        z=classify(rows,basis,pats,pv);sources.append(z);print(g,z['saving'],len(z['events']),flush=True)
    old=6*983102014+9*87884525
    res=dict(n=3645,base=8,untouched_tail_rank=87884525,tail_rows=a['tail'],old=old,
             rank=old-sum(z['saving'] for z in sources),savings=sum(z['saving'] for z in sources),
             groups=sources)
    (HERE/dst).write_text(json.dumps(res,separators=(',',':'))+'\n')
    print('rank',res['rank'],'saved',res['savings'])
if __name__=='__main__':
    import sys
    run(*sys.argv[1:])
