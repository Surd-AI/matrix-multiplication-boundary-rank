"""Coefficient access for the double-sentinel rational 3645-square construction.

Surd AI. GPT-6.2 Astra contributed the assembly, implementation and validation.
Leg 0 is the left input, leg 1 the right input, leg 2 the physical output.
"""
import argparse
from fractions import Fraction
from functools import cache
import gzip
import hashlib
import json
from pathlib import Path
import sys
import numpy as np
import split14

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(HERE.parent/"sixth_boundary"))
sys.path.insert(0,str(HERE.parent))
from sixth_boundary.access import factor as shell_factor
from boundary import boundary_rank

PACK = split14.count(9)
INNER = 8051*9846
TAIL = INNER+boundary_rank(728,728,728)
RANK = 6*PACK+9*TAIL


@cache
def outer():
    file = ROOT/"closure/f2flags/leaves/5x5x5_m93_c843_ZT.json.gz"
    obj = json.loads(gzip.decompress(file.read_bytes()))
    factors = np.array([obj[key] for key in "uvw"],dtype=np.int64)
    factors[2] = factors[2].reshape(93,5,5).transpose(0,2,1).reshape(93,25).copy()
    return factors


@cache
def loaded_leaf(n):
    ranks = {26:8051,28:9846}
    filename = ROOT/f"closure/{n}x{n}x{n}_r{ranks[n]}.npz"
    expected = json.loads((ROOT/f"small/large-audit/LITA{n}-exact.json").read_bytes())
    assert hashlib.sha256(filename.read_bytes()).hexdigest() == expected["sha256"]
    with np.load(filename,allow_pickle=False) as z:
        return {key:z[key] for key in z.files}


def leaf_value(n,leg,t,i,j):
    key = "uvw"[leg]+"_"
    data = loaded_leaf(n)
    start,end = data[key+"indptr"][t:t+2]
    hits = np.flatnonzero(data[key+"indices"][start:end] == i*n+j)
    if not len(hits):
        return 0
    assert len(hits)==1
    ix = start+hits[0]
    return Fraction(int(data[key+"numerators"][ix]),int(data[key+"denominators"][ix]))


def coefficient(leg,t,row,col):
    if leg not in (0,1,2) or not 0<=t<RANK or not (0<=row<3645 and 0<=col<3645):
        raise IndexError((leg,t,row,col))
    i,x = divmod(row,729)
    j,y = divmod(col,729)
    outer_coords = outer()[leg,:,5*i+j]
    if t<6*PACK:
        group,item = divmod(t,PACK)
        node = split14.coordinates(item,9)
        return sum(int(outer_coords[14*group+slot])*split14.factor(leg,slot,node,x,y)
                   for slot in range(14))
    slot,inner = divmod(t-6*PACK,TAIL)
    scalar = int(outer_coords[84+slot])
    if not scalar:
        return 0
    if inner>=INNER:
        return scalar*shell_factor(728,728,728,inner-INNER)[leg].get(729*x+y,0)
    if x==728 or y==728:
        return 0
    big,small = divmod(inner,9846)
    return scalar*leaf_value(26,leg,big,x//28,y//28)*leaf_value(28,leg,small,x%28,y%28)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--get",type=int,nargs=4,metavar=("LEG","TERM","ROW","COL"))
    args = parser.parse_args()
    if args.get:
        print(coefficient(*args.get))
        return
    factors = outer()
    exact = np.einsum("ti,tj,tk->ijk",*factors)
    target = np.zeros((25,25,25),dtype=np.int64)
    for i in range(5):
        for j in range(5):
            for k in range(5):
                target[5*i+j,5*j+k,5*i+k]=1
    assert np.array_equal(exact,target)
    loaded_leaf(26)
    loaded_leaf(28)
    assert RANK == 6626366079
    assert TAIL == 80861555
    # Explicit, nonzero queries for each leg in the two different leaf paths.
    tests = 0
    for leg in range(3):
        p = int(np.flatnonzero(factors[leg,84])[0])
        for n in (26,28):
            leaf = loaded_leaf(n)
            name = "uvw"[leg]+"_"
            assert leaf[name+"indptr"][0]==0
        s = int(loaded_leaf(26)[name+"indices"][0])
        v = int(loaded_leaf(28)[name+"indices"][0])
        x = (s//26)*28+v//28
        y = (s%26)*28+v%28
        assert coefficient(leg,6*PACK,729*(p//5)+x,729*(p%5)+y)
        assert coefficient(leg,6*PACK+INNER,729*(p//5)+728,729*(p%5)+728)
        tests+=2
    receipt = dict(n=3645,field="Q",rank=RANK,outer_rank=93,outer_integer_coefficients=15625,
                   exact_leafs=[26,28],selected_nonzero_tail_and_boundary_queries=tests,
                   packet_size=PACK,packets=6,tail_size=TAIL,tails=9,full_3645_expanded=False)
    (HERE/"rational3645.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(receipt)


if __name__ == "__main__":
    main()
