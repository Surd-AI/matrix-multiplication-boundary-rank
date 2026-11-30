"""Export an exact rational product or multiply two supplied matrices mod p."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

import numpy as np
from threadpoolctl import threadpool_limits

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "scripts"))
from verify433 import factor, load_factors, multiply


def sparse_row(leaf, role, term):
    start, end = leaf[role + "_indptr"][term:term+2]
    for k in range(start, end):
        yield (int(leaf[role + "_indices"][k]),
               Fraction(int(leaf[role + "_numerators"][k]),
                        int(leaf[role + "_denominators"][k])))


def exact_term(spec, leaves, term):
    if not 0 <= term < spec["total_terms"]:
        raise ValueError("term index outside the decomposition")
    if term >= spec["core_terms"]:
        terms = factor(432, 432, 432, term - spec["core_terms"])
        return {role: [[*divmod(i, 433), v, 1] for i, v in sorted(form.items())]
                for role, form in zip("uvw", terms)}
    outer, inner = divmod(term, spec["leaf_ranks"][1])
    factors = {}
    for role in "uvw":
        entries = []
        for i, a in sparse_row(leaves[0], role, outer):
            block_row, block_col = divmod(i, 18)
            for j, b in sparse_row(leaves[1], role, inner):
                row, col = divmod(j, 24)
                v = a * b
                entries.append([24*block_row + row, 24*block_col + col,
                                v.numerator, v.denominator])
        factors[role] = sorted(entries)
    return factors


def input_matrix(path, prime):
    matrix = np.load(path, allow_pickle=False)
    if matrix.shape != (433, 433) or matrix.dtype.kind not in "iu":
        raise ValueError(f"{path} must contain a 433 x 433 integer array")
    # Conversion after reduction also accepts signed and unsigned 64-bit inputs.
    return np.remainder(matrix, prime, dtype=np.uint64 if matrix.dtype.kind == "u"
                        else np.int64).astype(np.int64)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    term = commands.add_parser("term", help="print one rational (u,v,w) triple")
    term.add_argument("index", type=int)
    product = commands.add_parser("multiply", help="multiply two integer .npy inputs modulo p")
    product.add_argument("left", type=Path)
    product.add_argument("right", type=Path)
    product.add_argument("output", type=Path)
    product.add_argument("--prime", type=int, choices=[1009, 10007], default=1009)
    args = parser.parse_args()
    spec = json.loads((ROOT / "examples/433.json").read_bytes())
    leaves = load_factors(spec, HERE / "objects", np)
    if args.action == "term":
        print(json.dumps(exact_term(spec, leaves, args.index)))
        return
    a = input_matrix(args.left, args.prime)
    b = input_matrix(args.right, args.prime)
    with threadpool_limits(limits=4, user_api="blas"):
        result = multiply(spec, a, b, args.prime, leaves, np)
    with args.output.open("xb") as f:
        np.save(f, result, allow_pickle=False)


if __name__ == "__main__":
    main()
