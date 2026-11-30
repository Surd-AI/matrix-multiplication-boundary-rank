# A full product at side 433

For a 433 by 433 matrix pair, split off the final row and column of each matrix. Partition the 432 by 432 cores into an 18 by 18 grid of 24 by 24 blocks. For each of the 3,031 terms of the 18-square scheme, form its two linear combinations of blocks. Multiply those two 24-square combinations with the 6,488-term inner scheme. Use the outer output weights to place the resulting blocks back into the 432-square output. The one-layer boundary contributes entries to all four output blocks, including the top left.

| Part | Bilinear products |
|---|---:|
| Core, $3{,}031\times6{,}488$ | 19,665,128 |
| Boundary, $3(432)^2+2(432)+1$ | 560,737 |
| Full product | 20,225,865 |

From the repository root, install NumPy and threadpoolctl. All five catalogue objects required for this example are bundled in [objects](objects/). The scripts check their hashes before use.

~~~sh
python -m pip install numpy threadpoolctl
python scripts/verify433.py
python artifacts/rational433/scheme.py term 0
python artifacts/rational433/scheme.py term 19665128
python artifacts/rational433/scheme.py multiply A.npy B.npy C.npy --prime 1009
~~~

Term indices start at zero. The first example exports a core term and the second exports the first boundary term. Each list entry is **[row, column, numerator, denominator]**, with zero-based coordinates. Sum the weighted entries of A listed in u, do the same for B in v, multiply the two sums once and add that product to C at the positions and weights given by w. Omitted coordinates have zero weight. This representation is exact over the rationals.

The custom-input command evaluates the construction modulo 1009 or 10007. Supply two integer NumPy arrays of shape (433, 433). It checks every resulting entry against conventional modular multiplication and writes a new array C.npy. The two fixed replay inputs can be regenerated from the [seed and hash manifest](../../examples/433.json). The implementation prioritizes checking the algebra; its time also includes the conventional reference product.

The two catalogue records, recipe, and compressed rational factors are from Antoine Tilloy's pinned catalogue and retain its [MIT license](LICENSE-catalogue.txt). The leaves are attributed there to LITA. [Catalogue revision](https://github.com/AntoineTilloy/explicit-matmul-schemes/tree/906edce8c315a30ca1890fd240280b1b12fe9507) · [LITA generator revision](https://github.com/khoruzhii/lita/tree/472a79fbc8248423a97bebb3aacbc89e769b9b3e)
