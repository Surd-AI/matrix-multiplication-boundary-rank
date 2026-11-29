"""Replay the integral and prime-field shell checks and compare release certificates."""
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from check import run_suite as integer_suite
from weighted_check import compare_coefficients, construct, example_certificate, run_suite as weighted_suite


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def match(name, payload):
    expected = read_json(ROOT / "certificates" / name)
    # JSON object keys are strings; sparse terms are keyed by integers in memory.
    if json.loads(json.dumps(payload)) != expected:
        raise AssertionError(f"computed result differs from certificates/{name}")


def check_example():
    data = read_json(ROOT / "examples" / "weighted.json")
    result = example_certificate(data)
    match("example.json", result)
    for composite in (0, 1, 4, 9, 25, 341):
        try:
            example_certificate(dict(data, prime=composite))
        except ValueError:
            pass
        else:
            raise AssertionError(f"invalid characteristic {composite} was accepted")
    # Check the opposite sign of a nonzero coefficient in the exported example.
    # The verifier uses F_5, where the two signs differ.
    terms = [[dict(form) for form in term] for term in result["terms"]]
    first = terms[0][0]
    index = next(iter(first))
    first[index] = -first[index] % data["prime"]
    if not compare_coefficients(data["prime"], data["weights"], data["corner"], terms):
        raise AssertionError("changed coefficient passed the example checker")
    return result


def check_corner_controls():
    prime = 5
    identity = [[1, 0], [0, 1]]
    controls = []
    for name, diagonal in (("zero", [0, 0]), ("rank-one", [1, 0]), ("identity", [1, 1])):
        weights = [identity, identity, [[diagonal[0], 0], [0, diagonal[1]]]]
        cases = []
        for corner in (1, 0):
            terms, ranks = construct(prime, weights, corner)
            if ranks != [2, 2, sum(diagonal)]:
                raise AssertionError(f"unexpected weight ranks in {name}")
            residual = compare_coefficients(prime, weights, corner, terms)
            if residual:
                raise AssertionError(f"coefficient mismatch in {name}, corner {corner}: {residual}")
            if corner == 1:
                # With a hollow target, the same terms must leave precisely the all-new corner.
                if compare_coefficients(prime, weights, 0, terms) != {(8, 8, 8): 1}:
                    raise AssertionError(f"corner was not isolated in {name}")
            cases.append({"name": f"{name}-corner-{corner}", "corner": corner,
                          "terms": len(terms), "mismatches": len(residual)})
        controls.append({"D_c_diagonal": diagonal, "cases": cases,
                         "hollow_minus_full": cases[1]["terms"] - cases[0]["terms"]})
    result = {"prime": prime, "old_sides": [2, 2, 2], "D_a": identity, "D_b": identity,
              "coefficients_per_tensor": 9**3, "controls": controls}
    match("corner-controls.json", result)
    return result


def main():
    integer = integer_suite()
    match("integer.json", integer)
    print(f"Integer shells: {integer['full_shells']} full, {integer['hollow_squares']} hollow, "
          f"{integer['deleted_first_term_mismatches']} deleted-term controls.")
    weighted = weighted_suite()
    match("weighted.json", weighted)
    print(f"Weighted prime fields: {weighted['tensors_verified']:,} tensors, "
          f"{weighted['rank_one_terms_checked']:,} rank-one terms.")
    result = check_example()
    print(f"Example over F_{result['prime']}: {result['rank']} terms. "
          "Its altered coefficient and all six invalid characteristics were rejected.")
    controls = check_corner_controls()
    print("F_5 diagonal controls, full to hollow: " + ", ".join(
        f"{group['cases'][0]['terms']} to {group['cases'][1]['terms']} "
        f"({group['hollow_minus_full']:+d})" for group in controls["controls"]) + ".")
    print("All release certificates matched.")


if __name__ == "__main__":
    main()
