"""Recompute all 2^14 outer subset costs without a zeta transform and verify physical fine supports by boolean embedding."""
from functools import cache
import gzip
import json
from pathlib import Path
from itertools import product
from hashlib import sha256
import re
import struct
import numpy as np

HERE=Path(__file__).resolve().parent
EX=HERE.parent/'sixth_bounds'/'ex14.txt'


def original():
    rows=[[[int(x) for x in p.split(',')] for p in re.findall(r'\{([^}]*)\}',s)]
          for s in EX.read_text().splitlines() if s.strip()[:1].isdigit()]
    centers=[next(h for h in range(3) if all(f not in row[h] for row in rows)) for f in range(9)]
    return rows,centers


def outer_table(rows,centers):
    # Direct logical survival for each one of the 16,384 choices, grouped by identical live triples.
    masks=np.arange(1<<14,dtype=np.int32)
    counts=np.zeros(len(masks),dtype=np.int64)
    terms={}
    kills=[]
    for f,c in enumerate(centers):
        hp=[h for h in range(3) if h!=c]
        ks=[sum((f not in row[h])<<t for t,row in enumerate(rows)) for h in hp]
        kills.append([(0,0,0),tuple(ks[0] if h==hp[0] else 0 for h in range(3)),
                     tuple(ks[1] if h==hp[1] else 0 for h in range(3))])
    for digit in product(range(3),repeat=9):
        a=b=c=(1<<14)-1
        for i,v in enumerate(digit):
            x,y,z=kills[i][v]
            a&=~x;b&=~y;c&=~z
        if a and b and c:
            terms[a,b,c]=terms.get((a,b,c),0)+8**digit.count(0)
    for (a,b,c),w in terms.items():
        counts+=w*(((masks&a)!=0)&((masks&b)!=0)&((masks&c)!=0))
    return list(map(int,counts))


def full_fine(rows,centers,removed):
    mask=np.ones(125,dtype=bool)
    mask[list(removed)]=False
    coords=(mask[:,None]&mask[None,:]).reshape((5,)*6)
    agg=np.zeros((3,)+(6,)*9,dtype=bool)
    for row in rows:
        u,v,w=[tuple(sorted(s)) for s in row]
        axes=(v+w,w+u,v+u)
        for h,ax in enumerate(axes):
            allowed=coords
            for i,f in enumerate(ax):
                base=allowed.any(axis=i,keepdims=True)
                if h!=centers[f]:
                    base[:]=False
                allowed=np.concatenate((allowed,base),axis=i)
                noncenter=next(j for j in range(3) if j!=centers[f] and f not in row[j])
                if noncenter==max(j for j in range(3) if j!=centers[f]):
                    allowed=np.take(allowed,[0,1,2,3,5,4],axis=i)
            full=allowed.transpose(np.argsort(ax)).reshape(tuple(6 if f in ax else 1 for f in range(9)))
            agg[h]|=full
    return agg.all(axis=0).reshape(-1)


def coinchange(costs,n):
    # Unlimited-coin DP with sizes outermost, distinct from the last-packet recurrence.
    best=[0]+[10**30]*n
    for k,price in enumerate(costs):
        if k:
            for q in range(k,n+1):
                best[q]=min(best[q],price+best[q-k])
    return best


def main():
    d=json.loads((HERE/'packet.json').read_bytes())
    rows,centers=original()
    table=outer_table(rows,centers)
    assert table==list(struct.unpack('<16384I',gzip.decompress((HERE/'costs-9.u32.gz').read_bytes())))
    opt=[0]+[min(v for m,v in enumerate(table) if m.bit_count()==k) for k in range(1,15)]
    assert opt[1:]==[r['cost'] for r in d['optimal_costs']]
    assert coinchange(opt,93)==d['dp_all_costs']
    templates=[list([i+1 for i in range(14) if m>>i&1]) for m,v in enumerate(table)
               if m.bit_count()==9 and v==opt[9]]
    baseline=full_fine(rows,centers,())
    assert baseline.sum()==9335622
    probes=json.loads((HERE/'embeddings.json').read_bytes())
    best,removed=probes['best']
    nodes=full_fine(rows,centers,removed)
    assert int(nodes.sum())==best
    old=json.loads((HERE.parent/'sixth_outercollision'/'signed-triples-verified.json').read_bytes())
    saving=old['certified_removed']
    assert saving==784744
    scalar=7*(93*153*7+3*60**2+2*60+1)
    fieldfree=6*opt[14]-saving+98*best+5*scalar
    bundle=dict(outer_subset_cases=len(table),original_polynomial_full_fine_cost=int(baseline.sum()),
                all_optimal_9_slot_indices=templates,fine_source_nodes=6**9,
                integer_embed_122_omit=removed,charged_fine_full_cost=best,
                fine_active_bitvector_sha256=sha256(np.packbits(nodes,bitorder='little').tobytes()).hexdigest(),
                integer_tail_singleton_122=scalar,rank_tail_9=98*best+5*scalar,
                signed_big_saving=saving,full_packets=6,fine_packets=98,fine_singletons=5,
                rank_integer=fieldfree)
    (HERE/'verified.json').write_text(json.dumps(bundle,indent=2)+'\n')
    print(bundle)


if __name__=='__main__':
    main()
