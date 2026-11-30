"""Integral decomposition of a one-index shell of rectangular matrix multiplication.

Surd AI. GPT-6.2 Astra contributed the proof, construction and implementation.
Every yielded triple is (left input, right input, output update), using
zero-based row-major coordinates. Factors are sparse integer dictionaries.
"""
import argparse
import json
from itertools import cycle, islice


def add_multiple(target, source, coefficient):
    for index, value in source.items():
        total = target.get(index, 0) + coefficient * value
        if total:
            target[index] = total
        else:
            target.pop(index, None)


def boundary_rank(a, b, c):
    if min(a, b, c) < 1:
        raise ValueError("all three core dimensions must be positive")
    return a*b + b*c + c*a + a+b+c - min(a, b, c) + 1


def decompose(a, b, c):
    boundary_rank(a, b, c)
    sizes = (a, b, c)
    median = sorted(sizes)[1]
    nodes = range(2*median + 1)
    weights = list(islice(cycle((1, -1)), len(nodes)))

    def coordinate(leg, row, col):
        if leg == 2:
            return col*(c+1) + row  # C[k,i] tests the physical output W[i,k].
        return row*(sizes[leg+1]+1) + col

    def pos(i, node):
        return int(i < median and node in (2*i, 2*i+1))

    def neg(j, node):
        return -int(j < median and node > 2*j)

    linear = []
    for leg, rows in enumerate(sizes):
        cols = sizes[(leg+1) % 3]
        node_forms = []
        for node in nodes:
            form = {coordinate(leg, rows, cols): 1}
            for i in range(rows):
                if pos(i, node):
                    form[coordinate(leg, i, cols)] = 1
            for j in range(cols):
                if neg(j, node):
                    form[coordinate(leg, rows, j)] = -1
            node_forms.append(form)
        linear.append(node_forms)

    for node in nodes:
        left = {index: weights[node]*v for index, v in linear[0][node].items()}
        yield left, linear[1][node], linear[2][node]

    for leg, rows in enumerate(sizes):
        after, before = (leg+1) % 3, (leg+2) % 3
        cols, remaining = sizes[after], sizes[before]
        for i in range(rows):
            for j in range(cols):
                corrected = {coordinate(leg, i, j): 1}
                for node in (2*j, 2*j+1):
                    if pos(j, node) and neg(i, node):
                        add_multiple(corrected, linear[leg][node], -weights[node]*neg(i, node))
                factors = [None]*3
                factors[leg] = corrected
                factors[after] = {coordinate(after, j, remaining): 1}
                factors[before] = {coordinate(before, remaining, i): 1}
                yield tuple(factors)

    # Only the longest wire can extend past the median. Its missing double-star
    # monomials are mutually independent copies of a scalar product.
    for leg, rows in enumerate(sizes):
        after, before = (leg+1) % 3, (leg+2) % 3
        for i in range(median, rows):
            factors = [None]*3
            factors[leg] = {coordinate(leg, i, sizes[after]): 1}
            factors[after] = {coordinate(after, sizes[after], sizes[before]): 1}
            factors[before] = {coordinate(before, sizes[before], i): 1}
            yield tuple(factors)


def hollow_square(n):
    """Omit the all-special monomial as well as the old cube."""
    if n < 1:
        raise ValueError("the core dimension must be positive")
    if n == 1:
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    if 0 < i+j+k < 3:
                        yield {2*i+j:1}, {2*j+k:1}, {2*i+k:1}
        return
    yield from decompose(n,n,n)
    corner = (n+1)**2 - 1
    yield {corner:-1}, {corner:1}, {corner:1}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimensions", type=int, nargs=3)
    parser.add_argument("--terms", action="store_true", help="print all physical rank-one terms")
    args = parser.parse_args()
    result = {"dimensions":args.dimensions, "rank":boundary_rank(*args.dimensions)}
    if args.terms:
        result["terms"] = list(decompose(*args.dimensions))
    print(json.dumps(result))
