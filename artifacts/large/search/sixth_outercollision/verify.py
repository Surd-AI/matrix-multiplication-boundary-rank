"""Independently enumerate equality patterns and compare exact physical zero factors."""
from collections import defaultdict
from itertools import product
from math import perm
from random import Random
import argparse,json,sys
from access import Square
from collide import HERE
from assign import WIRES
import split14
sys.path.insert(0,str(HERE.parents[1]/'closure/f2flags'))
from check_leaves import verify as check_leaf

def partitions(n,p=(),m=0):
    if len(p)==n:
        yield p,perm(8,m)
    else:
        for i in range(min(8,m+1)):
            yield from partitions(n,p+(i,),max(m,i+1))

def independent(s):
    _,original,center,_=split14.data();totals=[];reps=0
    ps=split14.patterns()
    for g,row in enumerate(s.spec['groups']):
        events={k:(cnt,eqs) for k,cnt,eqs in row['events']}
        old=0;saved=0
        for p in ps:
            positions=[f for f,j in enumerate(p) if j==0];n=len(positions);old+=8**n
            symbols=tuple(positions.index(f) if f in positions else (10-j) for f,j in enumerate(p))
            weights=[];profiles=[]
            for h,(u,v) in enumerate(WIRES):
                live=[];total=0
                for t,outrow in enumerate(row['rows']):
                    a=original[t][h];b=row['bases'][t]
                    axes=[a[i] for i in b[u]]+[a[3+i] for i in b[v]]
                    form=[]
                    for f in axes:
                        if p[f]==0:form.append((0,symbols[f]));continue
                        j=split14.unpermute(9,t,f,symbols[f])
                        if j==9 and h!=center[f]:break
                        form.append((1,j))
                    else:
                        r=s.outer[outrow][h];live.append((r,form));total^=r
                assert live
                if total==0:profiles.append(live)
            key=sum((3-v)*3**i for i,v in enumerate(p) if v)
            pub,eqs=events.get(key,(0,[]))
            if not profiles:assert pub==0;continue
            local=0
            for labels,count in partitions(n):
                reps+=1;dead=False
                for live in profiles:
                    acc=defaultdict(int)
                    for outer,form in live:
                        tup=tuple(v if type_id==1 else labels[v] for type_id,v in form)
                        acc[tup]^=outer
                    if not any(acc.values()):dead=True;break
                assert bool(dead)==any(all(labels[i]==labels[j] for i,j in eq) for eq in eqs)
                if dead:local+=count
            assert local==pub,(g,p,local,pub)
            saved+=local
        assert old==983102014 and saved==row['saving']
        totals.append(saved);print('group',g,saved,'orbits',reps,flush=True)
    return totals,reps

def verify(s):
    assert check_leaf([5,5,5],s.outer)==93
    allrows=[k for r in s.spec['groups'] for k in r['rows']]+s.spec['tail_rows'];assert sorted(allrows)==list(range(93))
    for r in s.spec['groups']:
        for bases in r['bases']:
            assert all(sorted(p)==[0,1,2] for p in bases)
    vals,num=independent(s)
    rng=Random(915435);samples=0
    for g,grp in enumerate(s.spec['groups']):
        ends,parts=s.blocks(g)
        for i,(end,(p,n,eqs)) in enumerate(zip(ends,parts)):
            if not eqs and i%97:continue
            for ix in [end-1,ends[i-1] if i else 0,rng.randrange(ends[i-1] if i else 0,end)]:
                z=s.coordinates(g,ix);vals_here=[u for u,j in zip(z,p) if j==0]
                assert all(j==0 and u<8 or j!=0 and u==10-j for u,j in zip(z,p))
                assert not any(all(vals_here[x]==vals_here[y] for x,y in e) for e in eqs)
                assert split14.index(z) is not None
                samples+=1
    return dict(n=s.n,rank=s.rank,saved=sum(vals),per_packet=vals,physical_equality_orbits=num,
                coarse_tensor_coefficients=5**6,random_and_endpoint_rank_queries=samples,
                tested_macro_patterns_per_packet=len(split14.patterns()),full_square_expanded=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--spec',default='certificate.json');p.add_argument('--out',default='verified.json');opt=p.parse_args()
    v=verify(Square(opt.spec));(HERE/opt.out).write_text(json.dumps(v,indent=2)+'\n');print(v)
