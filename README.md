# Exact Rank of the One-Layer Boundary of Matrix Multiplication

**Surd AI**

[Read the paper (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Related work](docs/RELATED_WORK.md) · [Publication guide](docs/PUBLICATION.md)

Take a pair of 3-by-3 matrices and keep the product of their top-left 2-by-2 blocks. The remaining bilinear map has 19 coordinate monomials. Its exact rank is **17**. Delete the bottom-right corner monomial as well and its exact rank rises to **18**. The paper determines when this happens for every rectangular shape over every field.

## The result

Embed the tensor for an $a$-by-$b$ matrix times a $b$-by-$c$ matrix in the tensor obtained by adjoining one index to each of the three index sets. Let $S$ be the difference. Its exact tensor rank is

$$
R_F(S)=ab+bc+ca+\max(a+b,b+c,c+a)+1.
$$

Deleting the all-new corner raises the answer by one exactly when $\min(a,b,c)\ge 2$. With a square core of side $n$, this gives an optimal standalone extension cost of $3n^2+2n+1$. It yields an upper bound on the rank of the full enlarged product, whose algorithm may also change the core.

The weighted theorem replaces the three edge pairings by arbitrary matrices of ranks $p,q,r$. Keep the three old-block faces fixed. With $m=\max(p+q,q+r,r+p)$, the answer is $ab+bc+ca+m+1$ at a nonzero corner and $ab+bc+ca+m+\min(2,p,q,r)$ at a zero corner.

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

To reproduce the application in Section 7, install NumPy and threadpoolctl and run the optional verifier from the repository root. It fetches five files from a pinned catalogue revision and checks their SHA-256 hashes. An offline copy can be supplied with `--objects DIRECTORY`.

```sh
python -m pip install numpy threadpoolctl
python scripts/verify433.py --fetch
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
