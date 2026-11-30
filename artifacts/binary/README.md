# Binary-field factor collection

Surd AI, with GPT-6.2 Astra contributing construction and verification. All files describe exact bilinear algorithms for two arbitrary inputs over the field with two elements.

| Side | Factor data | How to use it |
|---|---|---|
| 15, 37, 38, 41, 42, 44, 45, 60, 61, 62, 63 | One gzip file named `side-N.bin.gz` per size | Read the stream described below. [Ranks, digests and exhaustive coefficient counts](squares.json) |
| 243 | [4,218,855-term recipe](side-243.json) | Compose the 47-term four-square inner formula with the indicated masked leaves. |
| 969 | [196,828,517-term recipe](side-969.json) | Follow the recipe nodes to obtain 2,209 inner products at side 16. Each support pattern selects a masked leaf. |

## Read a product

All three supports use row-major indices. For a term with supports U, V and W, XOR the entries of A indexed by U, XOR the entries of B indexed by V, AND the two bits, then XOR that product into every output indexed by W. Initialize the output to zero and apply this rule to all terms.

The decompressed side-15 file begins with two little-endian 32-bit integers (side and rank). The other direct files start immediately with the first term. Each term contains three sparse supports in U, V, W order. Each support starts with its length as an unsigned 16-bit little-endian integer followed by that many indices of the same type. The 61-square masked leaf files omit the side and rank header. The JSON manifests give their ranks and SHA-256 digests.

For a composite recipe the Python decoder reconstructs one term on demand. From this directory:

~~~python
import json
from pathlib import Path
from composition import Formula

scheme = Formula(json.loads(Path("side-969.json").read_bytes()))
left, right, outputs = scheme.term(0)
print(scheme.n, scheme.rank, left, right, outputs)
~~~

## Replay

With PowerShell 7, run `./verify.ps1 -Sides 15` for the smallest exhaustive test. Run `./verify.ps1 -Leaves` to test all eleven direct squares and all eight masked leaves. The C# checkers reconstruct the expected tensor over the binary field. The complete check accesses large arrays and takes longer than checking one side.

Run `python -B composition.py side-243.json side-969.json` with standard Python 3 to verify the inner tensor, profile assignments, term counts and sample factor support. The large identities follow by substituting the checked leaves. [Archived leaf checks](leaf-checks.json)

The side-15 and recursive four-square constructions draw on the characteristic-two AlphaTensor schemes. The direct larger schemes use cropped, reoriented or locally refined decompositions and the project's characteristic-two aggregation templates. The included files encode the selected constructions. [DeepMind's AlphaTensor](https://github.com/google-deepmind/alphatensor) · [Upstream license](AlphaTensor-LICENSE.txt)

For a runnable direct multiplication, use `python multiply.py 38 --seed 23`. The script evaluates all 23,465 products on two seeded binary matrices and compares all 1,444 output bits with the conventional product. To supply your own inputs, import `multiply(n, left, right)` from that module with flat row-major lists of bits.

Upstream attribution: Fawzi et al., *Discovering faster matrix multiplication algorithms with reinforcement learning* (DeepMind, 2022). Surd AI changed the factor bases, restricted and composed schemes, and refined individual decompositions. AlphaTensor licenses non-software materials under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and its software under Apache 2.0. [Upstream notice](https://github.com/google-deepmind/alphatensor#license-and-disclaimer) · [Paper](https://doi.org/10.1038/s41586-022-05172-4)
