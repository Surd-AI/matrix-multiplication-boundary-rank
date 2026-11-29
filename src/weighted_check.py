"""Construct and check matrix-weighted multiplication shells over a prime field."""
import argparse
from functools import lru_cache
import hashlib
from itertools import product
import json
from math import isqrt
from pathlib import Path
import random
import sys

if __name__ == "__main__":
    sys.dont_write_bytecode = True

from boundary import decompose


@lru_cache(maxsize=32)
def is_prime(n):
    """Exact trial division. The regression cases use small characteristics."""
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % divisor for divisor in range(3, isqrt(n) + 1, 2))


def validate(prime, weights, corner):
    if type(prime) is not int or not is_prime(prime):
        raise ValueError("prime must be a prime integer")
    if type(corner) is not int:
        raise ValueError("corner must be an integer")
    if not isinstance(weights, (list, tuple)) or len(weights) != 3:
        raise ValueError("weights must contain exactly three matrices")
    for index, matrix in enumerate(weights):
        if not isinstance(matrix, (list, tuple)) or not matrix:
            raise ValueError(f"weights[{index}] must be a nonempty square matrix")
        for row in matrix:
            if not isinstance(row, (list, tuple)) or len(row) != len(matrix):
                raise ValueError(f"weights[{index}] must be square")
            if any(type(entry) is not int for entry in row):
                raise ValueError(f"weights[{index}] must contain integer residues")


def rank_factorization(matrix, prime):
    """Return independent column/row pairs whose outer products sum to the matrix."""
    residual = [[x % prime for x in row] for row in matrix]
    pairs = []
    while True:
        pivot = next(((i, j) for i, row in enumerate(residual)
                      for j, entry in enumerate(row) if entry), None)
        if pivot is None:
            return pairs
        i, j = pivot
        scale = pow(residual[i][j], -1, prime)
        column = [row[j] for row in residual]
        row = [x * scale % prime for x in residual[i]]
        pairs.append((column, row))
        residual = [[(x - a*b) % prime for x, b in zip(line, row)]
                    for line, a in zip(residual, column)]


def coordinate(dims, leg, row, col):
    """The third leg is stored as an output update at (col,row)."""
    if leg == 2:
        return col*(dims[2] + 1) + row
    return row*(dims[leg + 1] + 1) + col


def add_multiple(target, form, coefficient, prime):
    for index, value in form.items():
        total = (target.get(index, 0) + coefficient*value) % prime
        if total:
            target[index] = total
        else:
            target.pop(index, None)


def expected_rank(dims, ranks, corner):
    a, b, c = dims
    p, q, r = ranks
    adjustment = 1 if corner else min(2, p, q, r)
    return a*b + b*c + c*a + max(p+q, q+r, r+p) + adjustment


def construct(prime, weights, corner):
    """Return (rank-one triples, three matrix ranks). Sparse keys are physical indices."""
    validate(prime, weights, corner)
    corner %= prime
    dims = [len(matrix) for matrix in weights]
    pairs = [rank_factorization(matrix, prime) for matrix in weights]
    ranks = [len(factors) for factors in pairs]

    def unit(leg, row, col):
        return {coordinate(dims, leg, row, col): 1}

    centers, positive, negative, old = [], [], [], []
    for leg, rows in enumerate(dims):
        nxt = (leg + 1) % 3
        cols = dims[nxt]
        centers.append(unit(leg, rows, cols))
        positive.append([
            {coordinate(dims, leg, i, cols): x for i, x in enumerate(column) if x}
            for column, _ in pairs[leg]])
        negative.append([
            {coordinate(dims, leg, rows, j): x for j, x in enumerate(row) if x}
            for _, row in pairs[nxt]])
        old.append([[unit(leg, i, j) for j in range(cols)] for i in range(rows)])

    small_terms = []
    if min(ranks) == 0 or (corner == 0 and min(ranks) == 1):
        for leg, rank in enumerate(ranks):
            prev = (leg + 2) % 3
            for i in range(rank):
                term = centers.copy()
                term[leg], term[prev] = positive[leg][i], negative[prev][i]
                small_terms.append(term)
        if corner:
            term = centers.copy()
            term[0] = {key: corner for key in centers[0]}
            small_terms.append(term)
    else:
        # First build a nonzero corner. The hollow case subtracts that corner.
        scale = corner or 1
        inverse = pow(scale, -1, prime)
        substitutions, positive_indices, negative_indices = [], [], []
        for leg, rank in enumerate(ranks):
            nxt = (leg + 1) % 3
            cols = ranks[nxt]
            maps = {coordinate(ranks, leg, rank, cols):
                    {key: scale if leg == 0 else 1 for key in centers[leg]}}
            for i, form in enumerate(positive[leg]):
                maps[coordinate(ranks, leg, i, cols)] = {
                    key: (x*inverse if leg == 2 else x) % prime for key, x in form.items()}
            for j, form in enumerate(negative[leg]):
                maps[coordinate(ranks, leg, rank, j)] = form
            substitutions.append(maps)
            positive_indices.append({coordinate(dims, leg, i, dims[nxt]): i for i in range(dims[leg])})
            negative_indices.append({coordinate(dims, leg, dims[leg], j): j for j in range(dims[nxt])})

        for term in decompose(*ranks):
            lifted = []
            old_legs = []
            for leg, source in enumerate(term):
                image = {}
                for key, value in source.items():
                    if key in substitutions[leg]:
                        add_multiple(image, substitutions[leg][key], value, prime)
                    else:
                        old_legs.append(leg)
                lifted.append(image)
            if not old_legs:
                small_terms.append(lifted)
                continue
            # Absorb the active old-face term's small part into the old physical
            # variables. Each old face already charges one term per matrix unit.
            leg, = old_legs
            nxt, prev = (leg + 1) % 3, (leg + 2) % 3
            for key, x in lifted[nxt].items():
                j = positive_indices[nxt][key]
                for key2, y in lifted[prev].items():
                    i = negative_indices[prev][key2]
                    add_multiple(old[leg][i][j], lifted[leg], x*y, prime)
        if corner == 0:
            term = centers.copy()
            term[0] = {key: prime - 1 for key in centers[0]}
            small_terms.append(term)

    terms = []
    for leg, rows in enumerate(dims):
        nxt, prev = (leg + 1) % 3, (leg + 2) % 3
        for i, j in product(range(rows), range(dims[nxt])):
            term = [None]*3
            term[leg] = old[leg][i][j]
            term[nxt] = unit(nxt, j, dims[prev])
            term[prev] = unit(prev, dims[prev], i)
            terms.append(term)
    terms.extend(small_terms)
    if len(terms) != expected_rank(dims, ranks, corner) or any(not all(t) for t in terms):
        raise AssertionError("incorrect decomposition length or an empty factor")
    return terms, ranks


def compare_coefficients(prime, weights, corner, terms):
    """Expand the supplied terms, then subtract the independent three-index target."""
    a, b, c = map(len, weights)
    residual = {}

    def accumulate(key, coefficient):
        value = (residual.get(key, 0) + coefficient) % prime
        if value:
            residual[key] = value
        else:
            residual.pop(key, None)

    def left(i, j):
        return i*(b+1) + j

    def right(j, k):
        return j*(c+1) + k

    def output(i, k):
        return i*(c+1) + k

    for first, second, third in terms:
        for (u, x), (v, y), (w, z) in product(first.items(), second.items(), third.items()):
            accumulate((u, v, w), x*y*z)
    for i, j in product(range(a), range(b)):
        accumulate((left(i,j), right(j,c), output(i,c)), -1)
    for j, k in product(range(b), range(c)):
        accumulate((left(a,j), right(j,k), output(a,k)), -1)
    for k, i in product(range(c), range(a)):
        accumulate((left(i,b), right(b,k), output(i,k)), -1)
    for i, ii in product(range(a), repeat=2):
        accumulate((left(i,b), right(b,c), output(ii,c)), -weights[0][i][ii])
    for j, jj in product(range(b), repeat=2):
        accumulate((left(a,jj), right(j,c), output(a,c)), -weights[1][j][jj])
    for k, kk in product(range(c), repeat=2):
        accumulate((left(a,b), right(b,kk), output(a,k)), -weights[2][k][kk])
    accumulate((left(a,b), right(b,c), output(a,c)), -corner)
    return residual


def check(prime, weights, corner):
    terms, ranks = construct(prime, weights, corner)
    residual = compare_coefficients(prime, weights, corner, terms)
    if residual:
        raise AssertionError(f"nonzero coefficient residual at {next(iter(residual))}")
    return terms, ranks


def example_certificate(data):
    if not isinstance(data, dict) or set(data) != {"prime", "weights", "corner"}:
        raise ValueError("expected exactly the fields prime, weights and corner")
    p, weights, corner = data["prime"], data["weights"], data["corner"]
    terms, ranks = check(p, weights, corner)
    return {"prime": p, "shape": list(map(len, weights)), "matrix_ranks": ranks,
            "corner": corner % p, "rank": len(terms), "terms": terms}


def sample_matrix(n, rank, p, rng):
    matrix = [[int(i == j and i < rank) for j in range(n)] for i in range(n)]
    if n == 1:
        return matrix
    for _ in range(4*n):
        i, j = rng.sample(range(n), 2)
        coefficient = rng.randrange(1, p)
        if rng.randrange(2):
            matrix[i] = [(x + coefficient*y) % p for x, y in zip(matrix[i], matrix[j])]
        else:
            for row in matrix:
                row[i] = (row[i] + coefficient*row[j]) % p
    return matrix


def run_suite():
    seed = 260114
    rng = random.Random(seed)
    counts = {}
    total = 0
    branches = set()
    digest = hashlib.sha256()
    dimensions = ((1,1,1), (1,2,3), (2,3,1), (3,1,2), (2,2,2), (2,3,4), (4,4,3), (2,2,5))
    for prime in (2, 3, 5, 101):
        count = 0
        for dims in dimensions:
            for ranks in product(*(range(n+1) for n in dims)):
                for corner in (0, rng.randrange(1, prime)):
                    matrices = [sample_matrix(n, r, prime, rng) for n, r in zip(dims, ranks)]
                    terms, found = check(prime, matrices, corner)
                    if tuple(found) != ranks:
                        raise AssertionError(f"incorrect active ranks for {dims}")
                    payload = json.dumps([prime, matrices, corner, terms],
                                         separators=(",", ":"), sort_keys=True)
                    digest.update((payload + "\n").encode("ascii"))
                    count += 1
                    total += len(terms)
                    branches.add((min(ranks), bool(corner)))
        counts[str(prime)] = count
    return {"seed": seed, "cases_by_prime": counts, "tensors_verified": sum(counts.values()),
            "rank_one_terms_checked": total, "rank_corner_branches": [list(x) for x in sorted(branches)],
            "input_and_terms_sha256": digest.hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="JSON object containing prime, weights, corner")
    parser.add_argument("--out", type=Path, help="export the complete checked decomposition")
    args = parser.parse_args()
    if args.out and not args.input:
        parser.error("--out requires --input")
    if args.input:
        try:
            result = example_certificate(json.loads(args.input.read_text(encoding="utf-8")))
        except (OSError, ValueError) as error:
            parser.error(str(error))
        if args.out:
            args.out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
        result = {key: value for key, value in result.items() if key != "terms"}
    else:
        result = run_suite()
    print(json.dumps(result, indent=2))
