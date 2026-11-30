# Constructing and checking the finite thresholds

For a target exponent tau the output is a sufficient threshold b: the construction applies to every integer matrix side at least 2^b, over every field. Each candidate specifies the startup, repeated bulk and tail arities, interpolation depth, entry and exit budgets, extension degree and final cropping allowance. The Python programs work with these compact parameters; they never allocate matrices of the target side length.

From the repository root:

~~~sh
python -B exponent/eighth/warm_search.py
python -B exponent/eighth/certify_paths.py
python -B exponent/eighth/replay_paths.py
~~~

1. The optional search uses NumPy to propose startup paths on a bounded grid. The supplied [candidate list](eighth/warm-candidates.json) allows the search to be skipped.
2. The certifier uses the supplied earlier endpoint budgets, charges all stages and writes [two numerical certificates](eighth/certificates.json). Its acceptance comparisons use integers or rational intervals.
3. The independent arithmetic replay starts with the certified arities, recomputes integer lengths step by step, checks the inequalities and writes [the replay results](eighth/independent.json). The 2.2501 chain has 1,156,616 steps.

The inputs to this computation include prior endpoint and gap data. The [grid-model lower bound](../docs/GRID-BOUND.md) concerns the resource budget under its stated interpolation rules. This finite calculation and the Lean companion cover different mathematical statements.
