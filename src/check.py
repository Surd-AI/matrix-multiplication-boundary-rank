"""Independent full coefficient expansion and arbitrary-completion flattening checks."""
import argparse
from collections import defaultdict
from itertools import product
import json
from pathlib import Path
import random
import sys

if __name__ == "__main__":
    sys.dont_write_bytecode = True
from boundary import boundary_rank, decompose, hollow_square
from access import factor


def expected(a, b, c):
    return {(i*(b+1)+j, j*(c+1)+k, i*(c+1)+k): 1
            for i, j, k in product(range(a+1), range(b+1), range(c+1))
            if i == a or j == b or k == c}


def expanded(terms):
    result = defaultdict(int)
    for left, right, output in terms:
        for (i, x), (j, y), (k, z) in product(left.items(), right.items(), output.items()):
            result[i, j, k] += x*y*z
    return {key: v for key, v in result.items() if v}


def verify_lower_witness(dims, prime, rng):
    # Sample arbitrary additions on all three free faces, including their overlaps.
    # Use independent names (positive row, negative column, centre) on each small leg.
    a, b, c = dims
    upper = lambda i: ("row", i)
    lower = lambda j: ("col", j)
    star = ("corner", 0)
    names = [[upper(i) for i in range(x)] + [lower(j) for j in range(y)] + [star]
             for x, y in ((a,b),(b,c),(c,a))]
    completed = defaultdict(int)
    completed[star,star,star] = 1
    for leg, size in enumerate(dims):
        right, left = (leg+1)%3, (leg+2)%3
        for i in range(size):
            key = [star]*3
            key[leg], key[left] = upper(i), lower(i)
            completed[tuple(key)] = 1
    for leg in range(3):
        right, left = (leg+1)%3, (leg+2)%3
        for free, j, i in product(names[leg],range(dims[right]),range(dims[leg])):
            key = [None]*3
            key[leg], key[right], key[left] = free, upper(j), lower(i)
            completed[tuple(key)] += rng.randrange(prime)
    for leg in range(3):
        right, left = (leg+1)%3, (leg+2)%3
        columns = ([(star, lower(i)) for i in range(dims[leg])]
                   + [(upper(j), star) for j in range(dims[right])]
                   + [(star, star)])
        # None of the three free faces can change this identity minor.
        matrix = []
        for row in names[leg]:
            entries = []
            for r, l in columns:
                key = [None]*3
                key[leg], key[right], key[left] = row, r, l
                entries.append(completed[tuple(key)] % prime)
            matrix.append(entries)
        assert all(matrix[i][j] == int(i == j)
                   for i,j in product(range(len(matrix)),repeat=2)), (dims,leg,matrix)


def run_suite():
    if not __debug__:
        raise RuntimeError("run the integer checker without Python's -O option")
    rng = random.Random(620260)
    cases = sorted(set(product(range(1,6), repeat=3)) | {(n,n,n) for n in range(6,11)}
                   | {(1,2,13),(2,13,1),(13,1,2),(9,2,6),(6,9,2),(2,6,9)})
    results = []
    for a, b, c in cases:
        terms = list(decompose(a,b,c))
        assert len(terms) == boundary_rank(a,b,c)
        assert all(term == factor(a,b,c,j) for j,term in enumerate(terms))
        target = expected(a,b,c)
        assert expanded(terms) == target, (a,b,c)
        assert expanded(terms[1:]) != target
        for p in (2,3,5,101):
            verify_lower_witness((a,b,c),p,rng)
        results.append({"shape":[a,b,c],"rank":len(terms),"boundary_monomials":len(target)})
    hollow = []
    for n in range(1,11):
        target = expected(n,n,n)
        corner = (n+1)**2 - 1
        del target[corner,corner,corner]
        terms = list(hollow_square(n))
        assert expanded(terms) == target
        assert len(terms) == (6 if n == 1 else 3*n*n+2*n+2)
        hollow.append({"n":n,"rank":len(terms)})
    return {"seed": 620260, "full_shells": len(results), "hollow_squares": len(hollow),
            "deleted_first_term_mismatches": len(results),
            "sampled_flattening_minors": 3*4*len(results),
            "cases": results, "hollow_square": hollow}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    data = run_suite()
    if args.out:
        args.out.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(data["full_shells"], "full integer expansions;", data["hollow_squares"], "hollow squares")


if __name__ == "__main__":
    main()
