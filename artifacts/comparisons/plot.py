"""Render the 19 archived same-domain comparisons. Requires matplotlib."""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter

HERE = Path(__file__).resolve().parent
data = json.loads((HERE / "counts.json").read_bytes())
colors = {"F2": "#1e6589", "Q": "#b15a29", "Z": "#427451"}
groups = {"F2": "Binary field", "Q": "Rationals", "Z": "Integer coefficients"}
fig, ax = plt.subplots(figsize=(9, 8.5))
ys, labels = [], []
y = 0
for domain in groups:
    subset = [row for row in data if row["domain"] == domain]
    for row in subset:
        gain = 100 * row["saved"] / row["baseline"]
        ax.barh(y, gain, color=colors[domain], height=0.63)
        value = f"{gain:.4f}%" if gain < 0.01 else f"{gain:.2f}%"
        ax.text(gain + 0.16, y, value, va="center", fontsize=9)
        ys.append(y)
        labels.append(f'{groups[domain]}   {row["side"]:,}')
        y += 1
    y += 0.65
ax.set_yticks(ys, labels)
ax.invert_yaxis()
ax.set_xlim(0, 15.7)
ax.xaxis.set_major_formatter(PercentFormatter(xmax=100, decimals=0))
ax.set_xlabel("Reduction in bilinear products relative to the stated comparator")
ax.set_title("Fewer scalar products for complete square matrix multiplication", loc="left", weight="bold", pad=14)
ax.xaxis.grid(True, alpha=0.18)
ax.set_axisbelow(True)
for side in ("top", "right", "left"):
    ax.spines[side].set_visible(False)
ax.tick_params(axis="y", length=0)
fig.text(0.02, 0.012, "Comparators vary by row. Side 433 uses a pinned catalogue entry; side 3,645 over the integers uses an earlier project construction.", fontsize=8)
fig.tight_layout(rect=(0, 0.035, 1, 1))
fig.savefig(HERE / "savings.png", dpi=160)
