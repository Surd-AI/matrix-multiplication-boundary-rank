"""Exact sparse aggregation of 105 simultaneous products. Surd AI / GPT-6.2 Astra."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import json,re,sys
HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent/'sixth_bounds'
def read(name):
    rows=[]
    for line in (SOURCE/f'{name}.txt').read_text().splitlines():
        if not re.match(r'^\d+\s*\|',line):continue
        sets=re.findall(r'\{([^}]+)\}',line)
        rows.append(tuple(sum(1<<int(f) for f in group.split(',')) for group in sets))
    assert all((r[0]|r[1]|r[2])==4095 and sum(v.bit_count() for v in r)==12 and all(v.bit_count()==4 for v in r) for r in rows)
    return rows
ROWS=read('ex105')
assert ROWS==read('w4e') and len(ROWS)==105

def pair_dir(tournaments,omit,f):
    # Bit o is one when the smaller of the two retained roles uses L.
    keep=[h for h in range(3) if h!=omit]
    if not tournaments[f]>>omit&1:keep.reverse()
    return keep

@cache
def flags(f,tournament):
    # For each special row and physical role, keep slots that have a nonzero form.
    choices=[[0]*3 for _ in range(2)]
    for t,r in enumerate(ROWS):
        omitted=next(h for h in range(3) if r[h]>>f&1)
        L,R=pair_dir([tournament]*12,omitted,f)
        for h in range(3):
            if h!=R:choices[0][h]|=1<<t # L dense at u; R is zero.
            if h!=L:choices[1][h]|=1<<t # L zero at v; R is dense.
    return choices

def polynomial(tournaments,slots=None,triple=False):
    allslots=(1<<105)-1 if slots is None else sum(1<<t for t in slots)
    keep=[flags(f,t) for f,t in enumerate(tournaments)]
    out=[0]*13
    def walk(f,a,b,c,n):
        if not a or not b or not c:return
        if f==12:out[n]+=1;return
        walk(f+1,a,b,c,n+1)
        for x,y,z in keep[f]:walk(f+1,a&x,b&y,c&z,n)
        if triple:
            # Integral odd d: the unused coordinate is zero on every retained leg.
            au,av,aw=keep[f][0];bu,bv,bw=keep[f][1]
            walk(f+1,a&au&bu,b&av&bv,c&aw&bw,n)
    walk(0,allslots,allslots,allslots,0)
    return out

def price(poly,d):return sum(v*d**i for i,v in enumerate(poly))

if __name__=='__main__':
    for t in range(8):
        p=polynomial([t]*12);print(t,p,[(d,price(p,d)) for d in (4,6,7,8,9,10)],flush=True)
