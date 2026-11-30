"""Evaluate a direct binary square scheme on two row-major arrays of bits."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from random import Random
import struct

HERE = Path(__file__).resolve().parent


def multiply(n, left, right):
    if any(len(x) != n*n or any(bit not in (0, 1) for bit in x) for x in (left, right)):
        raise ValueError("Expected two flat row-major arrays of n squared bits.")
    entry = json.loads((HERE / "squares.json").read_bytes())[str(n)]
    raw = (HERE / entry["file"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
        raise ValueError("Incorrect scheme digest.")
    data = gzip.decompress(raw)
    offset = 8 if n == 15 else 0
    result = [0] * (n*n)
    for _ in range(entry["rank"]):
        supports = []
        for _ in range(3):
            length, = struct.unpack_from("<H", data, offset)
            offset += 2
            supports.append(struct.unpack_from(f"<{length}H", data, offset))
            offset += 2*length
        u, v, w = supports
        product = (sum(left[i] for i in u) & 1) * (sum(right[j] for j in v) & 1)
        for k in w:
            result[k] ^= product
    if offset != len(data):
        raise ValueError("Unexpected trailing scheme data.")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("side", type=int)
    parser.add_argument("--seed", type=int, default=23)
    args = parser.parse_args()
    n = args.side
    rng = Random(args.seed)
    a, b = ([rng.randrange(2) for _ in range(n*n)] for _ in range(2))
    c = multiply(n, a, b)
    expected = [sum(a[i*n+k]*b[k*n+j] for k in range(n)) % 2
                for i in range(n) for j in range(n)]
    if c != expected:
        raise ArithmeticError("Output mismatch.")
    print(f"Side {n}, seed {args.seed}: all {n*n} output bits agree.")
