"""Verify rational drops on equality orbits with the actual signed coarse forms."""
from collections import defaultdict
from math import perm
import json
from pathlib import Path
from random import Random
import numpy as np
from signed import SignedSquare, WIRES, HERE, q
import split14


def partitions(n,labels=(),used=0):
    if len(labels)==n:
        yield labels,perm(8,used)
        return
    for x in range(min(8,used+1)):
        yield from partitions(n,labels+(x,),max(used,x+1))


def main(filename="signed-certificate.json",out="signed-verified.json"):
    s=SignedSquare(filename)
    # Three signed gauges multiply to +1 on every scalar product.
    assert np.all(np.prod(s.spec["signs"],axis=0)==1)
    assert sorted(s.spec["tail_rows"]+[j for row in s.spec["groups"] for j in row["rows"]]) == list(range(93))
    old_axes=split14.data()[1]
    totals=[]
    tests=0
    for g,group in enumerate(s.spec["groups"]):
        removed=0
        for word,expected,conditions in group["events"]:
            digits=[(word//3**i)%3 for i in range(9)]
            ordinary=[i for i,v in enumerate(digits) if not v]
            symbolic=[]
            for h,(u,v) in enumerate(WIRES):
                slots=[]
                for t,row in enumerate(group["rows"]):
                    ax=old_axes[t][h]
                    p=group["bases"][t]
                    order=[ax[i] for i in p[u]]+[ax[3+i] for i in p[v]]
                    shape=[]
                    for f in order:
                        if not digits[f]:
                            shape.append(ordinary.index(f))
                        else:
                            k=split14.unpermute(9,t,f,digits[f]+7)
                            if k==9 and h!=split14.data()[2][f]:break
                            shape.append(-2 if k==9 else -1)
                    else:
                        # Radix 64 encodes integer linear forms with no cancellation
                        # between coarse coordinates, even for all 14 summands.
                        outer=sum(int(x)*64**j for j,x in enumerate(s.outer[h,row]))
                        slots.append((shape,outer*(-1)**shape.count(-2)))
                symbolic.append(slots)
            subtotal=0
            for labels,mass in partitions(len(ordinary)):
                if not any(all(labels[i]==labels[j] for i,j in eq) for eq in conditions):
                    continue
                tests+=1
                dead=False
                for slots in symbolic:
                    buckets=defaultdict(int)
                    for shape,value in slots:
                        key=tuple(k if k<0 else labels[k] for k in shape)
                        buckets[key]+=value
                    if not any(buckets.values()):
                        dead=True
                        break
                assert dead
                subtotal+=mass
            assert subtotal==expected
            removed+=subtotal
        assert removed==group["saving"]
        totals.append(removed)
    rng=Random(3645622)
    for g,group in enumerate(s.spec["groups"]):
        n=q.PACK-group["saving"]
        for ix in (0,n-1,rng.randrange(n)):
            z=s.coordinates(g,ix)
            for h in range(3):
                i,j=rng.randrange(3645),rng.randrange(3645)
                assert s.coefficient(h,(s.ends[g-1] if g else 0)+ix,i,j)==s.local(g,h,z,i%729,j%729,5*(i//729)+j//729)
    receipt={"field":"Q","n":3645,"rank":s.rank,"coarse_gauges_verified":93,
             "certified_removed":sum(totals),"removed_by_packet":totals,
             "deleted_ordinary_equality_orbits_checked":tests,"full_3645_expanded":False}
    (HERE/out).write_text(json.dumps(receipt,indent=2)+"\n")
    print(receipt)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--spec",default="signed-certificate.json")
    parser.add_argument("--out",default="signed-verified.json")
    args=parser.parse_args()
    main(args.spec,args.out)
