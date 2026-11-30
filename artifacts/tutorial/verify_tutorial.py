"""Exhaustively verify each bilinear coefficient of the worked 3-by-3 maps."""
import json
from itertools import product
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from multiply import compute


def basis(row, col):
    return [[int((i, j) == (row, col)) for j in range(3)] for i in range(3)]


def verify():
    for i, j, u, v in product(range(3), repeat=4):
        result = compute(basis(i, j), basis(u, v))
        for r, c in product(range(3), repeat=2):
            full = int(j == u and (i, v) == (r, c))
            core = full * int(max(i, j, v) < 2)
            hollow = full - core - int(i == j == u == v == r == c == 2)
            for key, value in (("AB", full), ("core", core), ("shell", full-core), ("hollow", hollow)):
                if result[key][r][c] != value:
                    raise AssertionError((key, i, j, u, v, r, c))
    here = Path(__file__).resolve().parent
    sample = json.loads((here / "input.json").read_text(encoding="utf-8"))
    if compute(**sample) != json.loads((here / "output.json").read_text(encoding="utf-8")):
        raise AssertionError("Published worked example differs from the computed trace.")
    print("Verified 729 coefficients in each of four maps and the full example trace.")


if __name__ == "__main__":
    verify()
