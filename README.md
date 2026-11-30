# Exact Rank of the One-Layer Boundary of Matrix Multiplication

**Surd AI**

[Read the paper (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Related work](docs/RELATED_WORK.md) · [Publication guide](docs/PUBLICATION.md)

Take a pair of 3-by-3 matrices and keep the product of their top-left 2-by-2 blocks. The remaining bilinear map has 19 coordinate monomials. Its exact rank is **17**. Delete the bottom-right corner monomial as well and its exact rank rises to **18**. The paper determines when this happens for every rectangular shape over every field.

## Run the multiplication

Start with the [worked 3-by-3 example](artifacts/tutorial/README.md). It lists every product of two linear forms, its signed output destinations and a complete numerical trace. Replace the inputs with your own matrices and run:

~~~sh
python artifacts/tutorial/multiply.py --input artifacts/tutorial/input.json
~~~

| What to inspect or run | Materials |
|---|---|
| Ordinary, hollow, rectangular and weighted boundaries | [Worked example and generalization](artifacts/tutorial/README.md) · [Weighted input](examples/weighted.json) · [Export and verify factors](src/weighted_check.py) |
| Binary full squares at sides 15 through 969 listed below | [Binary factors, compositions and replay guide](artifacts/binary/README.md) |
| Rational full product at side 433 | [Exact factors, custom-input evaluator and offline modular replay](artifacts/rational433/README.md) |
| Side 3,645 in three coefficient domains, rational side 14,406 and integer side 192,080 | [Large constructions, product counts and verification](artifacts/large/README.md) |
| Data underlying all 19 comparison rows | [Audit all rows](artifacts/comparisons/README.md) · [Machine-readable counts](artifacts/comparisons/counts.json) · [Chart](artifacts/comparisons/savings.png) · [Plot source](artifacts/comparisons/plot.py) |
| Finite exponent thresholds | [Search and certificate generation](exponent/README.md) · [Independent replay](exponent/eighth/replay_paths.py) |
| Rank-22 companion algebra | [Lean modules, hypotheses and archived reports](lean/README.md) |

## The result

Embed the tensor for an $a$-by-$b$ matrix times a $b$-by-$c$ matrix in the tensor obtained by adjoining one index to each of the three index sets. Let $S$ be the difference. Its exact tensor rank is

$$
R_F(S)=ab+bc+ca+\max(a+b,b+c,c+a)+1.
$$

Deleting the all-new corner raises the answer by one exactly when $\min(a,b,c)\ge 2$. With a square core of side $n$, this gives an optimal standalone extension cost of $3n^2+2n+1$. It yields an upper bound on the rank of the full enlarged product, whose algorithm may also change the core.

The weighted theorem replaces the three edge pairings by arbitrary matrices of ranks $p,q,r$. Keep the three old-block faces fixed. With $m=\max(p+q,q+r,r+p)$, the answer is $ab+bc+ca+m+1$ at a nonzero corner and $ab+bc+ca+m+\min(2,p,q,r)$ at a zero corner.

## Verified multiplication counts for full square products

Each row counts scalar products of linear forms for two arbitrary square inputs of the indicated side. At side 433 over the rationals, the construction saves **431 products** against Tilloy's explicit catalogue entry. The other rows compare constructions under the specified rules. These finite comparisons establish upper bounds. Global priority, the minimum rank of each full product, and wall-clock speed remain open in this comparison.

![Percentage reduction in scalar multiplication counts for 19 same-domain comparisons](artifacts/comparisons/savings.png)

### Binary field

| Side | Comparator | Surd AI | Products saved | Reduction | Comparison basis | Verification |
|---:|---:|---:|---:|---:|---|---|
| 15 | 2,011 | 2,007 | 4 | 0.20% | Public composition | All coefficients |
| 37 | 24,783 | 22,381 | 2,402 | 9.69% | Public composition | All coefficients |
| 38 | 25,574 | 23,465 | 2,109 | 8.25% | DIS crop | All coefficients |
| 41 | 32,669 | 29,721 | 2,948 | 9.02% | Public composition | All coefficients |
| 42 | 33,586 | 31,003 | 2,583 | 7.69% | DIS crop | All coefficients |
| 44 | 36,110 | 35,860 | 250 | 0.69% | Public composition | All coefficients |
| 45 | 42,051 | 38,501 | 3,550 | 8.44% | Public composition | All coefficients |
| 60 | 86,118 | 85,780 | 338 | 0.39% | Public composition | All coefficients |
| 61 | 97,099 | 90,581 | 6,518 | 6.71% | Public composition | All coefficients |
| 62 | 100,088 | 93,093 | 6,995 | 6.99% | Public composition | All coefficients |
| 63 | 102,266 | 99,232 | 3,034 | 2.97% | Public composition | All coefficients |
| 243 | 4,481,790 | 4,218,855 | 262,935 | 5.87% | Public composition | Composition |
| 969 | 206,907,392 | 196,828,517 | 10,078,875 | 4.87% | Public composition | Composition |
| 3,645 | 7,763,236,000 | 6,688,787,345 | 1,074,448,655 | 13.84% | Public composition | Composition |

The two DIS baselines crop public Drevet-Islam-Schost schemes at sides 40 and 44. The other baselines compose field-compatible schemes using the archived blocking, padding and tensor-product rules. The first eleven Surd AI constructions were checked coefficient by coefficient, including two independent checks at side 61. The larger constructions were verified through their constituent identities. For context, earlier project constructions at sides 61, 62 and 3,645 already used 95,480, 96,776 and 7,511,052,640 products respectively. [DIS paper](https://cs.uwaterloo.ca/~eschost/publications/DrIsSc09.pdf) · [Pinned catalogue](https://github.com/solven-eu/matmulcatalog/tree/4a63ff16e773b190b96f4ea067d9ffb7867e4b49) · [Side 3,645 verification](certificates/binary-3645.json)

### Rational coefficients

| Side | Comparator | Surd AI | Products saved | Reduction | Comparison basis | Verification |
|---:|---:|---:|---:|---:|---|---|
| 433 | 20,226,296 | 20,225,865 | 431 | 0.0021% | Tilloy catalogue entry | Construction and two modular runs |
| 3,645 | 6,727,760,538 | 6,625,581,335 | 102,179,203 | 1.52% | Public packet composition | Composition |
| 14,406 | 277,076,124,105 | 270,104,886,837 | 6,971,237,268 | 2.52% | Public 38-slot composition | Composition and factor checks |

Tilloy's dense table gives 7,053,818,618 and 282,511,299,380 at sides 3,645 and 14,406. The table above uses the smaller counts obtained by composing the original public packets. For side 433 the repository includes an [end-to-end verifier](scripts/verify433.py). [Tilloy's side-433 entry](https://github.com/AntoineTilloy/explicit-matmul-schemes/blob/906edce8c315a30ca1890fd240280b1b12fe9507/schemes/433.json) · [Dense table at the same revision](https://github.com/AntoineTilloy/explicit-matmul-schemes/blob/906edce8c315a30ca1890fd240280b1b12fe9507/comparisons/closure.csv) · [Solomonik-Bläser packet constructions](https://arxiv.org/abs/2610.26563v2) · [Comparison counts](certificates/rational-controls.json) · [Side 14,406 verification](certificates/rational-14406.json)

### Integer coefficients

| Side | Comparator | Surd AI | Products saved | Reduction | Comparison basis | Verification |
|---:|---:|---:|---:|---:|---|---|
| 3,645 | 6,826,275,061 | 6,807,736,060 | 18,539,001 | 0.27% | Earlier Surd AI allocation | Composition |
| 192,080 | 275,369,783,203,125 | 272,791,353,326,325 | 2,578,429,876,800 | 0.94% | Original correction on the same 93 slots | Composition and coefficient probes |

At side 3,645 the comparison measures the gain from outer-kernel cancellation and two-level cropping within the project. At side 192,080 both constructions use the same selected slots, isolating the gain from the correction formula. The large tensor was verified through its local identities and coefficient probes. [Side 192,080 verification](certificates/integer-192080.json)

## Finite thresholds near exponent 2.25

How large is "sufficiently large"? Write $R_F(n)$ for the bilinear rank of a full square product over a field $F$. For each row the construction gives $R_F(n)<n^\tau$ over every field for **every integer** $n\ge 2^b$. The earlier and revised values below are exponents of the side length. Even the revised thresholds are far beyond practical matrix sizes.

| Target $\tau$ | Earlier sufficient $b$ | Revised sufficient $b$ | Reduction in $b$ | Chain steps replayed |
|---:|---:|---:|---:|---:|
| 2.2505 | 833,281,126,985,647 | 766,728,484,222,774 | 7.99% | 101,237 |
| 2.2501 | 699,053,701,556,728,436 | 604,326,442,783,867,571 | 13.55% | 1,156,616 |

The construction changes the initial sequence of packing steps and pays for the resulting endpoint sizes and field descent. The integer replay checks the chain lengths, charges, and final inequalities using the supplied endpoint and gap data. Run it from the repository root with Python 3.

~~~sh
python -B exponent/eighth/replay_paths.py
~~~

The **lower bound** concerns the resources of a restricted construction. For a target $\tau=9/4+\varepsilon$, an exact chain in the full ordinary interpolation-grid model needs a certified square side $V$ satisfying $\log V=\Omega(\varepsilon^{-4}\log(1/\varepsilon))$ as $\varepsilon\to0^+$. Its hypotheses include full grid costs, per-step exactness, terminal polynomial costs and the specified endpoint charges. The number **2.2501** in the table is an upper-bound target for the multiplication count. The model obstruction gives no universal lower bound of 2.2501 on the matrix multiplication exponent. [Numerical certificates](exponent/eighth/certificates.json) · [Replay results](exponent/eighth/independent.json) · [Model and lower-bound argument](docs/GRID-BOUND.md)

## What Lean checks

A companion investigation into rank-22 candidates for 3-by-3 multiplication produced an explicit polynomial implication. For every rational vector $x$ of length nine, vanishing of the 18 projected coordinates $q(x)$ forces all 24 quotient coordinates $z(x)$ to vanish. Lean checks six quartic identities and the remaining coordinate identities. The archived compilation used Lean 4.30.0 and the mathlib revision pinned in the build file. The boundary theorem in the paper has a mathematical proof, and the exponent thresholds above have a Python arithmetic replay. The Lean certificate covers the polynomial implication in the companion investigation. [Proof](lean/BaseSquare.lean) · [Coordinate definitions](lean/SplitSquareData.lean) · [Compiler and axiom report](lean/base-square-verification.txt)

The [module index](lean/README.md) lists the rest of the rank-22 companion investigation and matching archived compiler reports. To build the displayed base-locus result with Lean and Lake installed:

~~~sh
cd lean
lake update
lake exe cache get
lake build BaseSquare
~~~

## Verify the construction

Run from the repository root with Python 3.9 or later. The verifier uses the standard library and works offline.

```sh
python scripts/verify.py
```

It checks 136 integer boundary decompositions, ten hollow squares and 2,568 matrix-weighted tensors across four prime fields. The code compares every trilinear coefficient with a separately constructed target. The paper proves the matching lower bounds. A further [six-case comparison](certificates/corner-controls.json) fixes the core at 2-by-2 over the field of five elements. With two edge weights equal to the identity, changing the rank of the third from 0 to 1 to 2 makes corner deletion save one product, leave the cost unchanged, or cost one extra product.

To inspect the three weights of a concrete example over the field of five elements and export all twelve of its rank-one terms, run

```sh
python src/weighted_check.py --input examples/weighted.json --out decomposition.json
```

Each output term contains three sparse factors in left-input, right-input, output order. The integer map keys in JSON are zero-based row-major indices serialized as strings. For the third factor, the output entry is indexed by the row of the first matrix and the column of the second. The example, expected outputs and verification receipts are in [examples](examples/) and [certificates](certificates/).

### Optional full product at side 433

To reproduce the application in Section 7, install NumPy and threadpoolctl and run the optional verifier from the repository root. It reads the five bundled files from a pinned catalogue revision and checks their SHA-256 hashes. Use `--fetch` to compare the online upstream data or `--objects DIRECTORY` to supply an external copy.

```sh
python -m pip install numpy threadpoolctl
python scripts/verify433.py
```

The verifier runs all 20,225,865 products on one input pair modulo 1009 and one modulo 10007. In each run all 187,489 outputs agree with a conventional modular product. The [replay manifest](examples/433.json) records the exact inputs' seeds, coefficient sources and expected output hashes.

## Read or build the paper

Sections 3–5 prove the ordinary and hollow cases. Section 6 treats singular and nonsymmetric weights. Appendix A writes out the 17-term example. Appendix B gives a slice invariant and the connection to the classical two-by-two algorithm. Appendix C explains how to recover the physical coefficients with arbitrary edge weights.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

Alternatively run `tectonic main.tex` in the same directory. The manuscript has an inline bibliography and uses standard LaTeX packages. The included PDF can be read without installing TeX.

## Reproduce the release files

From the repository root, run `python scripts/package.py`. The command writes the arXiv source archive, a copy of the manuscript PDF and the public repository ZIP into the adjacent `release/` directory. A SHA-256 manifest accompanies them. The [publication guide](docs/PUBLICATION.md) describes GitHub publication, arXiv upload and the metadata to check.

## Attribution

The manuscript is credited to Surd AI. GPT-6.2 Astra contributed to proof development, construction, implementation, verification, literature review and manuscript preparation. The related-work notes identify earlier results on dynamic peeling, partial multiplication, substitution and the smallest square case. Citation metadata is available in [CITATION.cff](CITATION.cff).
