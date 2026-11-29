"""Replay the optional complete 433-square example on two fixed modular inputs.

Install NumPy and threadpoolctl, then run from the repository root:
    python scripts/verify433.py --fetch

The online run reads five hash-checked data files from a pinned GitHub commit.
No third-party code is executed. To run offline, copy schemes/{432,433}.json
and the three required .gz objects into one folder, keeping their basenames,
and run with --objects FOLDER. The expected filenames and hashes are given
in examples/433.json. The repository itself contains no upstream factors.

This evaluates every product in the rational construction at two primes.
Each trial checks one matrix pair, not every rational tensor coefficient.
"""
import argparse
import gzip
import hashlib
from io import BytesIO
import json
from pathlib import Path
import sys
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "src"))
from access import factor
from boundary import boundary_rank


def checked_bytes(path, digest, compressed, folder, remote):
    if folder is None:
        with urlopen(remote + "/" + path, timeout=45) as response:
            body = response.read()
    else:
        body = (folder / Path(path).name).read_bytes()
    data = gzip.decompress(body) if compressed else body
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {path}")
    return data


def load_factors(spec, folder, np):
    remote = ("https://raw.githubusercontent.com/AntoineTilloy/explicit-matmul-schemes/"
              + spec["upstream_commit"])
    catalogue = {}
    for n, digest in spec["catalogue_sha256"].items():
        raw = checked_bytes(f"schemes/{n}.json", digest, False, folder, remote)
        catalogue[n] = json.loads(raw)
        if catalogue[n]["n"] != n or catalogue[n]["field"] != "Q":
            raise ValueError(f"unexpected catalogue entry for {n}")
    hashes = spec["object_sha256_uncompressed"]
    if (catalogue["432"]["root_object"] != hashes["recipe"]
            or int(catalogue["432"]["rank"]) != spec["core_terms"]
            or int(catalogue["433"]["rank"]) != spec["pinned_catalogue_433_bound"]):
        raise ValueError("catalogue and example disagree")

    def obj(key):
        return checked_bytes(f"src/cwschemes/data/objects/{key}.gz", key, True, folder, remote)

    recipe = json.loads(obj(hashes["recipe"]))
    core = recipe["nodes"][recipe["root"]]
    if (core["operation"], core["tensor"], core["rank"]) != ("product", [432]*3, spec["core_terms"]):
        raise ValueError("unexpected upstream 432-square product")
    children = [recipe["nodes"][key] for key in core["children"]]
    if len(children) != 2:
        raise ValueError("expected two Kronecker factors")
    leaves = []
    for n, rank, node in zip((18, 24), spec["leaf_ranks"], children):
        key = hashes[f"leaf{n}"]
        if (node["operation"], node["sha256"], node["tensor"], node["rank"]) != ("qcsr", key, [n]*3, rank):
            raise ValueError(f"unexpected {n}-square leaf")
        with np.load(BytesIO(obj(key)), allow_pickle=False) as data:
            leaf = {k: data[k] for k in data.files}
        meta = json.loads(str(leaf["metadata_json"]))
        if (meta["tensor"], meta["rank"], meta["axis_convention"]) != (
                [n]*3, rank, "U,V read row-major inputs; W writes row-major C=AB."):
            raise ValueError("unsupported physical coordinate order")
        leaves.append(leaf)
    return leaves


def reduce_leaf(leaf, n, rank, prime, np):
    result = []
    for role in "uvw":
        denominators, inverse_index = np.unique(leaf[role+"_denominators"], return_inverse=True)
        inverses = np.array([pow(int(v), -1, prime) for v in denominators], dtype=np.int64)
        residues = (leaf[role+"_numerators"] % prime) * inverses[inverse_index] % prime
        rows = np.repeat(np.arange(rank), np.diff(leaf[role+"_indptr"]))
        matrix = np.zeros((rank, n*n), dtype=np.float64)
        matrix[rows, leaf[role+"_indices"]] = residues
        result.append(matrix)
    return result


def compare(actual, expected, label, np):
    if not np.array_equal(actual, expected):
        i, j = np.argwhere(actual != expected)[0]
        raise ValueError(f"{label}[{i},{j}]: computed {actual[i,j]}, expected {expected[i,j]}")


def evaluate(spec, trial, leaves, np):
    p, seed = trial["prime"], trial["pcg64_seed"]
    outer_rank, inner_rank = spec["leaf_ranks"]
    if max(outer_rank, inner_rank, 576)*(p-1)**2 >= 2**53:
        raise ValueError("positive integer dot products may exceed exact binary64 precision")
    rng = np.random.Generator(np.random.PCG64(seed))
    a, b = rng.integers(0, p, (2, 433, 433), dtype=np.int64)
    def as_blocks(matrix):
        return matrix[:432,:432].reshape(18,24,18,24).transpose(0,2,1,3).reshape(324,576)

    u, v, w = reduce_leaf(leaves[0], 18, outer_rank, p, np)
    x, y, z = reduce_leaf(leaves[1], 24, inner_rank, p, np)
    left, right = (u @ as_blocks(a)) % p, (v @ as_blocks(b)) % p
    accum = np.empty((outer_rank, 576), dtype=np.float64)
    for first in range(0, outer_rank, 128):
        block = slice(first, first+128)
        inner_left = (x @ left[block].T) % p
        inner_right = (y @ right[block].T) % p
        products = inner_left*inner_right % p
        accum[block] = (z.T @ products).T % p
    core = (w.T @ accum) % p
    out = np.zeros((433,433), dtype=np.int64)
    out[:432,:432] = core.reshape(18,18,24,24).transpose(0,2,1,3).reshape(432,432)
    compare(out[:432,:432], (a[:432,:432] @ b[:432,:432]) % p, "core", np)
    flat = out.ravel()
    flat_a, flat_b = a.ravel().tolist(), b.ravel().tolist()
    count = boundary_rank(432,432,432)
    if (outer_rank*inner_rank, count, outer_rank*inner_rank+count) != (
            spec["core_terms"], spec["shell_terms"], spec["total_terms"]):
        raise ValueError("term ledger mismatch")
    for t in range(count):
        l, r, updates = factor(432,432,432,t)
        product_value = (sum(flat_a[i]*v for i,v in l.items()) *
                         sum(flat_b[i]*v for i,v in r.items())) % p
        for i, v in updates.items():
            flat[i] += product_value*v
    result = out % p
    compare(result, (a @ b) % p, "full", np)
    digest = hashlib.sha256(result.astype("<i8").tobytes(order="C")).hexdigest()
    if result.size != trial["outputs"] or digest != trial["output_sha256"]:
        raise ValueError("archived output digest mismatch")
    print(f"p={p} seed={seed} outputs={result.size} terms={spec['total_terms']} sha256={digest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--fetch", action="store_true", help="fetch pinned public data into memory")
    source.add_argument("--objects", type=Path, help="read the five upstream files from a local folder")
    args = parser.parse_args()
    try:
        import numpy as np
        from threadpoolctl import threadpool_limits
    except ImportError:
        parser.exit(2, "This optional example requires NumPy and threadpoolctl. "
                       "Install them with 'python -m pip install numpy threadpoolctl'.\n")
    spec = json.loads((ROOT / "examples" / "433.json").read_text(encoding="utf-8"))
    leaves = load_factors(spec, args.objects, np)
    with threadpool_limits(limits=4, user_api="blas"):
        for trial in spec["trials"]:
            evaluate(spec, trial, leaves, np)


if __name__ == "__main__":
    main()
