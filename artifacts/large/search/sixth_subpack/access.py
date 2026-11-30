"""Integer coefficient accessor for the 3645-square nested subpacket certificate."""
from argparse import ArgumentParser
from functools import cache
from pathlib import Path
import json
import sys
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
# Both directories provide access.py. The prior witness needs its own Square superclass.
sys.path.insert(0,str(HERE.parent/'sixth_outercollision'))
sys.path.insert(0,str(HERE.parent/'sixth_bounds'))
previous=sys.modules.get('access')
if previous is not None and Path(previous.__file__).resolve()==Path(__file__).resolve():
    del sys.modules['access']
try:
    import signed
finally:
    if previous is not None:
        sys.modules['access']=previous
from signed import q
import split14
from leaf import two,six
from replay import full_fine,original

SPEC=json.loads((HERE/'verified.json').read_bytes())
DIM=3645
R60=7*93*153
R61=R60+3*60**2+2*60+1
R122=7*R61
assert R122==SPEC['integer_tail_singleton_122']


@cache
def big():
    return signed.SignedSquare('signed-triples.json')


@cache
def positions():
    v=full_fine(*original(),SPEC['integer_embed_122_omit'])
    assert int(v.sum())==SPEC['charged_fine_full_cost']
    return np.flatnonzero(v).astype(np.uint32)


@cache
def map122():
    return [x for x in range(125) if x not in SPEC['integer_embed_122_omit']]


def leaf122(h,t,i,j):
    row,x=divmod(i,61)
    col,y=divmod(j,61)
    high,t=divmod(t,R61)
    twofactor=int(two()[h,high,2*row+col])
    if not twofactor:
        return 0
    if t>=R60:
        return twofactor*q.shell_factor(60,60,60,t-R60)[h].get(61*x+y,0)
    if x==60 or y==60:
        return 0
    a,rest=divmod(t,93*153)
    b,c=divmod(rest,153)
    xx,xa=divmod(x,30);xb,xc=divmod(xa,6)
    yy,ya=divmod(y,30);yb,yc=divmod(ya,6)
    return (twofactor*int(two()[h,a,2*xx+yy])*int(q.outer()[h,b,5*xb+yb])
            *int(six()[h,c,6*xc+yc]))


def finer_node(t):
    linear=int(positions()[t])
    out=[0]*9
    for i in reversed(range(9)):
        linear,out[i]=divmod(linear,6)
    return tuple(out)


def coarse_factor(h,child,block5,block6):
    parent,row6=divmod(child,153)
    row5=big().spec['tail_rows'][parent]
    return int(big().outer[h,row5,block5])*int(six()[h,row6,block6])


def coefficient(h,t,i,j):
    if not (h in (0,1,2) and 0<=t<SPEC['rank_integer'] and 0<=i<DIM and 0<=j<DIM):
        raise IndexError((h,t,i,j))
    top=big()
    if t<top.ends[-1]:
        return int(top.coefficient(h,t,i,j))
    t-=top.ends[-1]
    i5,x=divmod(i,729);j5,y=divmod(j,729)
    i6,i0=divmod(x,122);j6,j0=divmod(y,122)
    b5,b6=5*i5+j5,6*i6+j6
    per=SPEC['charged_fine_full_cost']
    if t<98*per:
        g,ix=divmod(t,per)
        z=finer_node(ix)
        a,b=map122()[i0],map122()[j0]
        return sum(coarse_factor(h,14*g+s,b5,b6)*split14.factor(h,s,z,a,b,5) for s in range(14))
    j,offset=divmod(t-98*per,R122)
    return coarse_factor(h,98*14+j,b5,b6)*leaf122(h,offset,i0,j0)


def main():
    args=ArgumentParser()
    args.add_argument('--get',nargs=4,type=int)
    opt=args.parse_args()
    if opt.get:
        print(coefficient(*opt.get));return
    top_end=big().ends[-1]
    rank=top_end+98*SPEC['charged_fine_full_cost']+5*R122
    assert rank==SPEC['rank_integer']
    scalar_end=top_end+98*SPEC['charged_fine_full_cost']
    cases=[]
    # Probe each of the three independent construction branches using physically nonzero coordinates.
    for h in range(3):
        for name,t in [('nested',top_end+257),('singleton-core',scalar_end),
                       ('singleton-shell',scalar_end+R60)]:
            hit=None
            if name=='nested':
                z=finer_node(t-top_end)
                fine=[]
                for s in range(14):
                    ax=split14.data()[1][s][h]
                    vals=[split14.unpermute(5,s,f,z[f]) for f in ax]
                    if any(k==5 and h!=split14.data()[2][f] for f,k in zip(ax,vals)):
                        continue
                    xy=[]
                    for start in (0,3):
                        allowed=[v for v,im in enumerate(map122()) if
                                 all(k==5 or k==w for k,w in zip(vals[start:start+3],divbase5(im)))]
                        xy.append(allowed[:5])
                    fine.extend((s,a,b) for a in xy[0] for b in xy[1])
            else:
                fine=[(1372,x,y) for x in range(122) for y in range(122)
                      if leaf122(h,t-scalar_end,x,y)]
            for child,x,y in fine:
                parent,r6=divmod(child,153)
                r5=big().spec['tail_rows'][parent]
                for k5 in np.flatnonzero(big().outer[h,r5]):
                    for k6 in np.flatnonzero(six()[h,r6]):
                        a5,b5=divmod(int(k5),5);a6,b6=divmod(int(k6),6)
                        if a6*122+x>=729 or b6*122+y>=729:continue
                        i,j=729*a5+122*a6+x,729*b5+122*b6+y
                        v=coefficient(h,t,i,j)
                        if v:
                            hit=[name,h,t,i,j,v];break
                    if hit:break
                if hit:break
            assert hit,(name,h,t)
            cases.append(hit)
    assert isinstance(coefficient(0,rank-1,0,0),int)
    out=dict(rank=rank,big_prefix=top_end,nested_end=scalar_end,
             physically_nonzero_access_queries=cases,full_3645_tensor_expanded=False)
    (HERE/'access-verified.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)


def divbase5(x):
    a,b=divmod(x,25)
    c,d=divmod(b,5)
    return a,c,d


if __name__=='__main__':
    main()
