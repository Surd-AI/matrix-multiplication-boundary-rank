"""Independent all-size verification using exhaustive greedy cells and integer field degrees.

Surd AI. GPT-6.2 Astra. Only the singleton verifier supplies elementary log bounds.
"""
from fractions import Fraction as Q
from math import floor, ceil
from pathlib import Path
import json

from replay import get_json, log_interval


HERE = Path(__file__).resolve().parent
FIFTH = HERE.parent
COINS = ((50802232208, 22560), (24225744779, 22570), (230832668, 22800),
         (2722324, 23210), (288958, 23710), (1, 28074))
SCALE = 10000


def complete_gap_scan(max_gap, target):
    """Enumerate every reachable non-unit greedy digit tuple, without pruning or DP."""
    num = int(target * SCALE)
    assert num == target * SCALE and all(rate > num for _, rate in COINS)
    best = (-1, -1)
    positions = cells = 0

    def walk(idx, limit, start, cost):
        nonlocal best, positions, cells
        d, rate = COINS[idx]
        if d == 1:
            # With upper digits fixed, all these consecutive integers are covered.
            # The objective rises strictly on this entire unit-coin interval.
            positions += limit + 1
            cells += 1
            best = max(best, (cost + limit * (rate - num), start + limit))
            return
        for q in range(limit // d + 1):
            used = q * d
            walk(idx + 1, min(d - 1, limit - used), start + used,
                 cost + used * (rate - num))

    walk(0, max_gap, 0, 0)
    assert positions == max_gap + 1
    return Q(best[0], SCALE), best[1], cells, positions


def old_gap_fields():
    dynamic = get_json(FIFTH / "dynamic-witness.json")
    fields = get_json(FIFTH / "fields.json")["components"]
    base = get_json(FIFTH.parent / "frontier" / "unequal" / "direct-chain.json")["endpoint_parent"]
    old = get_json(FIFTH.parent / "frontier" / "multilabel_results.json")
    details = []
    for (d, rate), key in zip(COINS[:-1], ("input", "output", "shared_2.280_strassen_child",
                                            "gap_2321", "gap_2371")):
        layer = fields[key]
        ancestors = [layer]
        if key in ("input", "output"):
            ancestors.append(fields["shared_2.280_strassen_child"])
            kernel = dynamic["coarse_kernels"][key]
            assert d == kernel["side_log2"]
            slack = Q(rate * d, SCALE) - Q(kernel["rank_upper_log2"])
        elif key.startswith("shared"):
            assert d == base["log2_side"] and Q(*base["tau"]) == Q(rate, SCALE)
            slack = Q(base["margin_numerator"], base["margin_denominator"])
        else:
            kernel = next(r for r in old if r["log2_side"] == d)
            assert Q(*kernel["tau"]) == Q(rate, SCALE)
            slack = Q(kernel["strict_margin_units"], kernel["margin_units_denominator"])
        e = max(value for rec in ancestors for label, value in rec.items()
                if label.endswith("bit_length"))
        exact_loss = (e * e - 1).bit_length()
        assert slack > exact_loss
        details.append(dict(side_log2=d, rate=str(Q(rate, SCALE)), max_degree=e,
                            loss_bits=exact_loss, slack_after_descent_floor=floor(slack - exact_loss)))
    assert 7**10000 < 1 << 28074
    return details


def stage(h, D, s):
    dl, du = log_interval(D + 1)
    cl, cu = log_interval(h + 2)
    m = floor(2 * D * cl - du)
    assert m == floor(2 * D * cu - dl)
    ul, uu = log_interval(h)
    u = ceil(2 * D * uu)
    assert u == ceil(2 * D * ul)
    xl, xu = log_interval(3)
    extra = floor(s * xl)
    assert extra == floor(s * xu)
    low, rem = divmod(m, s)
    sum_axes = ((s - rem) << low) + (rem << (low + 1))
    grid = (21 * sum_axes - 9 * s).bit_length()
    return m, u, m + extra - u, grid


def upper_log(q):
    return log_interval(q.numerator)[1] - log_interval(q.denominator)[0]


def certify(which, expected):
    seed = get_json(HERE / (which + ".json"))
    D, s, C, p = (seed[k] for k in ("D", "s", "C", "bulk"))
    tau = Q(seed["target"])
    start, tail = seed["startup"], seed["tail"]
    m, u, g, k = stage(C, D, s)
    # Each inserted row has at least this many batch slots and this much source width.
    # All old batch prefixes and suffix gains can only increase under insertion.
    assert m <= seed["W"] + 2*s*len(start)
    assert u <= seed["Z"] + sum(stage(h, D, s)[2] for h in tail)
    assert all(stage(h, D, s)[2] > 0 for h in set(start + tail + [C]))
    # Rebuild the affine-to-linear Perron majorant at the original prefix.
    lead = seed["exact_initial_bulk_rounds"]
    a = b = 1
    for h in start + [C] * lead:
        a, b = b - (-(a + 2*b - 1) // h), a
    K = Q(max([C] + tail) - 2, 3)
    lam = Q(seed["perron_upper"])
    assert all(3*K >= h-2 for h in [C] + tail) and K >= 0
    assert 1 < lam < 2 and (lam + C + 2) / C <= lam * lam
    amp = max(Q(a + K, lam), b + K)
    x, y = lam, Q(1)
    for h in tail:
        x, y = y + (x + 2*y) / h, x
    rho = upper_log(lam)
    log0 = upper_log(amp * (x + y)) + (p - lead) * rho
    assert 0 < rho < 1 and log0 <= Q(seed["terminal_length_log2_upper"])
    # The field degree e0+j contains enough sites for L(j)<=2^(log0+j).
    # The other grids and every ancestor of the extended seed are fixed.
    e0 = seed["common_extension_degree_worst_case"]
    loss0 = (e0*e0 - 1).bit_length()
    assert ceil(log0) + 1 <= e0 and loss0 <= seed["finite_field_descent_log2_allowance"]
    # e0+j <= e0*2^j by induction, so the increase in descent cost is <=2j.
    slope = tau*g - k - 6*s - 6*D*rho - 2
    slack = Q(seed["margin_after_descent"])
    peak, arg, cells, total = complete_gap_scan(g - 1, tau)
    wait = max(0, floor((peak + tau - slack) / slope) + 1)
    margin = slack + wait * slope - peak - tau
    b = seed["side_log2"] + wait * g
    assert slope > 0 and margin > 0 and b == expected
    return dict(target=str(tau), gain=g, field_start_degree=e0,
                terminal_log2_growth_upper_less_than_one=True, field_loss_growth_bits_per_step=2,
                slope_floor=floor(slope), required_extra_stages=wait, greedy_cells_enumerated=cells,
                exact_dyadic_deficits_covered=total, largest_gap_excess=str(peak), maximizer=arg,
                worst_cost_including_final_crop=str(peak + tau), uniform_margin_lower_floor=floor(margin),
                all_integer_sizes_threshold_log2=b)


if __name__ == "__main__":
    results = [certify("22505", 836728961382076), certify("22501", 700500917832353670)]
    peer = get_json(FIFTH / "uniform-tighter.json")
    for r, p in zip(results, peer):
        assert r["maximizer"] == p["worst_dyadic_deficit"]
        assert r["worst_cost_including_final_crop"] == p["worst_gap_cost_plus_last_crop"]
        assert r["uniform_margin_lower_floor"] == p["uniform_margin_after_descent_lower_integer"]
    out = dict(algorithm="exhaustive enumeration of every greedy non-unit digit cell",
               gap_seeds=old_gap_fields(), all_sizes=results)
    (HERE / "uniform-replay.json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))
