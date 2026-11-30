# Reproduce the comparison table

Run `python artifacts/comparisons/verify.py` from the repository root to compare all 19 printed rows with their archived counts and confirm the absolute and percentage differences. The table counts products of two input-dependent linear forms. Addition costs and elapsed time are outside this measure.

The binary controls use [rectangular composition](binary-rectangular.json), [direct DIS crops](binary-dis-crops.json), the [side-243 recipe](binary-243.json), [side-969 composition](binary-969.json), and a [public composition at 3,645](binary-3645.json). The [rational controls](rational-composition.json) retain both the dense catalogue counts and the stronger packet compositions. The [integer allocation at 3,645](integer-3645-allocation.json) records the earlier project control. The [integer comparison at 192,080](integer-192080.json) uses the same selected slots in both constructions.

The [numerical data](counts.json) and [chart](savings.png) use the same order as the README. To redraw the chart, install Matplotlib and run `python artifacts/comparisons/plot.py`.
