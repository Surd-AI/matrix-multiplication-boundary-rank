"""Independently replay each half round, including the entire integer length chain.

Surd AI; GPT-6.2 Astra. Reads pinned witnesses and frozen endpoint receipts.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import chain, repeat
from math import ceil, floor
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent


@lru_cache(None)
def small_log(n):
    if n.bit_count() == 1:
        return (Fraction(n.bit_length() - 1),) * 2
    with localcontext() as ctx:
        ctx.prec = 65
        a, b = Decimal(n).ln(), Decimal(2).ln()
        return (Fraction(a.next_minus()) / Fraction(b.next_plus()),
                Fraction(a.next_plus()) / Fraction(b.next_minus()))


def log_interval(n):
    shift = max(0, n.bit_length() - 192)
    step = 1 << shift
    return shift + small_log(n // step)[0], shift + small_log(-(-n // step))[1]


def get_json(p):
    return json.loads(p.read_bytes())


def check(filename):
    r = get_json(HERE / filename)
    c, p, D, s = (r[k] for k in ("C", "bulk", "D", "s"))
    freq = Counter(r["startup"] + r["tail"])
    freq[c] += p
    dl, du = log_interval(D + 1)
    xl, xu = log_interval(3)
    extra = floor(s * xl)
    assert extra == floor(s * xu)
    values = {}
    req_bits = 0
    for h in freq:
        l, u = log_interval(h + 2)
        m = floor(2 * D * l - du)
        assert m == floor(2 * D * u - dl)
        l, u = log_interval(h)
        source = ceil(2 * D * u)
        assert source == ceil(2 * D * l)
        low, rem = divmod(m, s)
        q = 1 << low
        axis = q * (1 + int(rem > 0))
        sum_q = (s - rem) * q + rem * (2 * q)
        laurent = 1 + 3 * ((3 * sum_q - s) + (4 * sum_q - 2 * s))
        grid = (laurent - 1).bit_length()
        req_bits = max(req_bits, (4 * axis - 1).bit_length(), laurent.bit_length())
        values[h] = m, source, m + extra - source, grid
    v0, mu = r["endpoint_side_log2"], Fraction(r["endpoint_rate"])
    old = get_json(HERE.parent / "dynamic-witness.json")
    frozen = get_json(HERE.parent / "fields.json")
    kernel = old if v0 == old["side_log2"] else old["coarse_kernels"]["input"]
    assert v0 == kernel["side_log2"]
    assert Fraction(kernel["rank_upper_log2"]) + frozen["singleton_log2_descent_upper"] < mu * v0
    ip, tp = r["input_power"], r["output_power"]
    assert r["W"] * 3 >= mu * ip * v0 and r["Z"] == tp * v0
    total_gain = sum(n * values[h][2] for h, n in freq.items())
    grid = sum(n * values[h][3] for h, n in freq.items())
    remaining, w_needed, z_needed = total_gain, 0, 0
    left = right = 1
    for j, h in enumerate(chain(r["startup"], repeat(c, p), r["tail"])):
        m, source, gain, _ = values[h]
        assert gain > 0
        remaining -= gain
        w_needed = max(w_needed, m - 2 * s * j)
        z_needed = max(z_needed, source - remaining)
        if j % 2:
            left += -(-(right + 2 * left - 1) // h)
        else:
            right += -(-(left + 2 * right - 1) // h)
    assert remaining == 0 and j + 1 == r["total_rounds"]
    assert w_needed == r["W_min"] <= r["W"] and z_needed == r["Z_min"] <= r["Z"]
    size = v0 * (ip + tp) + total_gain
    assert size == r["side_log2"] and grid == r["grid_log2"]
    length = left + right - 1
    term = log_interval(length)[1]
    assert term < Fraction(r["terminal_length_log2_upper"])
    req_bits = max(req_bits, length.bit_length())
    e = r["common_extension_degree_worst_case"]
    assert max(frozen["common_degree_for_singleton"], req_bits) <= e
    desc = (e * e - 1).bit_length()
    assert desc <= r["finite_field_descent_log2_allowance"]
    charged = r["W"] * 3 + mu * r["Z"] + 6 * s * (j + 1) + grid + 6 * D * term
    margin = Fraction(r["target"]) * size - charged - desc
    archived_margin = Fraction(r["margin_after_descent"])
    assert charged <= Fraction(r["rank_upper_log2_before_descent"])
    assert margin >= archived_margin > 0
    return dict(target=r["target"], side_log2=size, half_rounds_replayed=j+1,
                terminal_exact_integer_bit_length=length.bit_length(),
                terminal_most_significant_96_bits=hex(length >> (length.bit_length() - 96)),
                terminal_least_significant_96_bits=hex(length % (1 << 96)),
                terminal_log2_ceil=ceil(term), actual_node_degree_sufficient=req_bits,
                charged_extension_degree=e, exact_ceil_log2_degree_squared=desc,
                certified_margin_lower_floor=floor(archived_margin),
                direct_length_replay_margin_lower_floor=floor(margin))


if __name__ == "__main__":
    results = [check(f) for f in ("22505.json", "22501.json")]
    (HERE / "replay.json").write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))
