"""Compare every displayed row to the archived comparator and construction counts."""
from pathlib import Path
from decimal import Decimal
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def read(path):
    return json.loads((HERE / path).read_bytes())


def main():
    rows = read("counts.json")
    expected = {}
    direct = read("../binary/squares.json")
    rectangle = read("binary-rectangular.json")["square_ranks"]
    crops = {row["n"]: row["rank"] for row in read("binary-dis-crops.json")}
    for n, entry in direct.items():
        expected["F2", int(n)] = crops.get(int(n), rectangle[n]), entry["rank"]
    for n, baseline in [(243, read("binary-243.json")["rank"]),
                        (969, read("binary-969.json")["costs"]["969"])]:
        expected["F2", n] = baseline, read(f"../binary/side-{n}.json")["rank"]
    expected["F2", 3645] = (read("binary-3645.json")["prices"]["3645"],
                            read("../../certificates/binary-3645.json")["rank"])
    spec = read("../../examples/433.json")
    expected["Q", 433] = spec["pinned_catalogue_433_bound"], spec["total_terms"]
    controls = read("rational-composition.json")
    expected["Q", 3645] = controls["3645"]["original_packets"][0], controls["3645"]["with_round_six"][0]
    expected["Q", 14406] = controls["14406"]["original_packets"][0], read("../../certificates/rational-14406.json")["rank"]
    expected["Z", 3645] = read("integer-3645-allocation.json")["integer_rank"], read("integer-3645.json")["rank_integer"]
    signed = read("integer-192080.json")["full_square"]
    expected["Z", 192080] = signed["corrected_original_on_same93"], signed["rank"]
    page = (ROOT / "README.md").read_text(encoding="utf8")
    section = page.split("## Verified multiplication counts", 1)[1].split("## Finite thresholds", 1)[0]
    printed = re.findall(r"^\| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \| ([\d.]+)% \|", section, re.M)
    assert len(rows) == len(printed) == len(expected) == 19
    for row, cells in zip(rows, printed):
        n, base, products, saved = [int(s.replace(",", "")) for s in cells[:4]]
        assert [n, base, products, saved] == [row[k] for k in ("side", "baseline", "products", "saved")]
        assert expected.pop((row["domain"], n)) == (base, products)
        assert base - products == saved
        shown = Decimal(cells[4])
        assert (Decimal(100 * saved) / base).quantize(shown) == shown
    assert not expected
    print("All 19 README comparisons match the archived counts and rounded savings.")


if __name__ == "__main__":
    main()
