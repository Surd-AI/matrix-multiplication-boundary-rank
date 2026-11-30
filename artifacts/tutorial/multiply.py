"""Evaluate both 3-by-3 boundary maps and recombine the ordinary boundary with Strassen's core."""
import argparse
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src"))
from boundary import decompose, hollow_square


def flatten(matrix):
    if (not isinstance(matrix, list) or len(matrix) != 3
            or any(not isinstance(row, list) or len(row) != 3 for row in matrix)
            or any(type(x) is not int for row in matrix for x in row)):
        raise ValueError("Each input must be a 3-by-3 JSON array of integers.")
    return [x for row in matrix for x in row]


def evaluate(terms, left, right):
    output = [0] * 9
    products = []
    for u, v, w in terms:
        p = sum(left[i] * s for i, s in u.items()) * sum(right[j] * s for j, s in v.items())
        products.append(p)
        for k, weight in w.items():
            output[k] += weight * p
    return products, output


def core(a, b):
    x, y, z, t = a[0], a[1], a[3], a[4]
    e, f, g, h = b[0], b[1], b[3], b[4]
    p = [(x+t)*(e+h), (z+t)*e, x*(f-h), t*(g-e), (x+y)*h, (z-x)*(e+f), (y-t)*(g+h)]
    m, n, o, q, r, s, u = p
    return p, [m+q-r+u, o+r, 0, n+q, m-n+o+s, 0, 0, 0, 0]


def compute(A, B):
    a, b = flatten(A), flatten(B)
    products, shell = evaluate(decompose(2, 2, 2), a, b)
    hollow_products, hollow = evaluate(hollow_square(2), a, b)
    core_products, block = core(a, b)
    full = [x+y for x, y in zip(block, shell)]
    target = [sum(a[3*i+j]*b[3*j+k] for j in range(3)) for i in range(3) for k in range(3)]
    if full != target or hollow != shell[:8] + [shell[8]-a[8]*b[8]]:
        raise ArithmeticError("Matrix product or hollow boundary failed its direct check.")

    def rows(entries):
        return [entries[i:i+3] for i in (0, 3, 6)]

    return dict(A=A, B=B, shell_products=products, shell=rows(shell),
                hollow_products=hollow_products, hollow=rows(hollow),
                core_products=core_products, core=rows(block), AB=rows(full))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help='JSON file with matrices under keys "A" and "B"')
    args = parser.parse_args()
    data = json.loads((args.input or Path(__file__).with_name("input.json")).read_text(encoding="utf-8"))
    print(json.dumps(compute(data["A"], data["B"]), indent=2))
