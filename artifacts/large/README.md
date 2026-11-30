# Multiplying with the large-square constructions

Surd AI. GPT-6.2 Astra contributed to the constructions, coefficient programs and verification.

The five accessors implement a bilinear decomposition with three factors per term. For term t, form the dot product of leg 0 with the entries of A and the dot product of leg 1 with the entries of B. Multiply these two scalars, in that order. For each output index (i,j), add the product times the coefficient on leg 2 at (i,j). Sum over terms. All three legs use zero-based physical row and column indices. Over the binary field use XOR for addition. Over the rationals retain the exact fractions.

## Install the inputs

Run the commands below in this directory with Python 3.10 or later and NumPy. The fetcher downloads eight objects from the original sources and verifies their SHA-256 digests before installation. An offline mirror can be used with `python fetch.py --from-directory MIRROR`; its layout is specified in [sources.json](sources.json).

~~~sh
python -m pip install numpy
python fetch.py
~~~

## Choose a construction

Each example command queries the first scalar coefficient on the left input. Change the four trailing integers to inspect another leg, term, row and column. Iterating through billions of products is unnecessary when reproducing the composition checks below.

| Side and domain | Products | Factor accessor and example call |
|---|---:|---|
| 3,645, binary field | 6,688,787,345 | `python search/sixth_outercollision/access.py 0 0 0 0` |
| 3,645, rational | 6,625,581,335 | `python search/sixth_outercollision/signed.py 0 0 0 0` |
| 3,645, integer coefficients | 6,807,736,060 | `python search/sixth_subpack/access.py --get 0 0 0 0` |
| 14,406, rational | 270,104,886,837 | `python search/seventh_orient/square14406.py --get 0 0 0 0` |
| 192,080, integer coefficients | 272,791,353,326,325 | `python search/eighth_signed/packet.py --get 0 0 0 0` |

**3,645.** Split each matrix into five blocks per side, each of side 729. The outer scheme has 93 products. Six groups of fourteen process 84 of these block products together. The other nine form the tail. The binary and rational schemes remove zero products under their respective field operations. The integer construction further splits the tail, using 98 smaller packets and five singleton products. Its [verification receipt](search/sixth_subpack/verified.json) gives the counts at each level. Integer coefficients preserve the left-to-right multiplication order over associative rings.

**14,406.** Partition each input into a six-by-six array of blocks of side 2,401. The 153 outer products become four packets of 38 and one tail. A packet costs 66,976,691,408 products. The tail uses a 2,400-square core from sides 48 and 50 plus a one-layer boundary. Four packets plus the 2,198,121,205-product tail give the displayed count. [Packet support](search/seventh_support/lifted-final.json) · [Verification receipt](search/seventh_orient/physical14406.json)

**192,080.** Use the signed five-square outer scheme with blocks of side 14 to the fourth power. Assign the 93 outer products to the selected slots in the 105-slot construction. The private-node corrections remove unwanted mixed contributions. The [slot selection and polynomial](search/eighth_signed/selected93.json) determine the count at 14. The accessor constructs each of the three linear forms on demand.

## Replay the identities

~~~sh
python -B search/sixth_outercollision/verify.py --spec certificate-triples.json --out verified-triples.json
python -B search/sixth_outercollision/verify_signed.py --spec signed-triples.json --out signed-triples-verified.json
python -B search/sixth_subpack/replay.py
python -B search/sixth_subpack/access.py
python -B search/seventh_orient/square14406.py
python -B search/eighth_signed/verify.py
~~~

The checkers evaluate the local identities, term accounting and physical coefficient probes used in the compositions. For example, the 14,406 checker also executes smaller integer packets and checks every output at those test sizes. The full large tensors are represented by composition. The final checker records a gzip-container hash for the five-square outer scheme; its compressed bytes can differ across gzip implementations. The fetcher verifies the hash of the decompressed upstream object.

## Sources

Solomonik and Bläser supply the simultaneous-multiplication supports [in the paper's ancillary files](https://arxiv.org/abs/2610.26563v2). The rational leaves use [Khoruzhii's LITA repository](https://github.com/khoruzhii/lita/tree/472a79fbc8248423a97bebb3aacbc89e769b9b3e). Perminov's five-square and six-square schemes are obtained from the [author repository](https://github.com/dronperminov/FastMatrixMultiplication/tree/f70078cd9d1674cbc9c27e71011d4d6dff771d40) and the [pinned catalogue](https://github.com/solven-eu/matmulcatalog/tree/4a63ff16e773b190b96f4ea067d9ffb7867e4b49). The manifest links directly to each original object. Third-party materials retain their upstream terms. The binary packing stores its local leaves in packed bit form, with the source and checksum in each leaf's JSON record.
