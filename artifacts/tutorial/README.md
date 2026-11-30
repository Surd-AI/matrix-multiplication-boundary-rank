# Multiply two matrices with the boundary decomposition

The two [input matrices](input.json) give the full product **[[12, 7, 7], [17, 1, 0], [1, 9, 7]]**. Run the example from the repository root with Python 3:

~~~sh
python artifacts/tutorial/multiply.py
python artifacts/tutorial/multiply.py --input artifacts/tutorial/input.json
~~~

Replace the arrays named A and B with your own 3-by-3 integer matrices. The program prints the intermediate products and all nine entries of each result. [Expected output](output.json) · [Evaluator and seven-product core](multiply.py)

## The straight-line algorithm

Initialize nine shell outputs to zero. On each row multiply the left form in A by the right form in B **once**. Add that product to every positively signed output and subtract it from every negatively signed output. Coordinates use one-based row and column indices. For example, C31 means output row 3, column 1.

Use rows 1 through 17 for the ordinary boundary. For the hollow boundary use all 18 rows: the last row subtracts A33 times B33 from C33. A full 3-by-3 product is obtained by adding the ordinary boundary to the embedded product of the two top-left 2-by-2 blocks. The evaluator computes that core with Strassen's seven scalar products, so this particular full-product construction costs **24**. The matching lower bounds of 17 and 18 apply to the two boundary maps.

| Product | Left form | Right form | Signed output destinations |
|---:|---|---|---|
| 1 | `A13+A33` | `B13+B33` | `C31+C33` |
| 2 | `-A13+A31-A33` | `B13-B31+B33` | `-C13+C31+C33` |
| 3 | `A23-A31+A33` | `B23-B31+B33` | `-C13+C32+C33` |
| 4 | `-A23+A31+A32-A33` | `B23-B31-B32+B33` | `-C13-C23+C32+C33` |
| 5 | `-A31-A32+A33` | `-B31-B32+B33` | `-C13-C23+C33` |
| 6 | `A11-A13+A31-A33` | `B13` | `C13` |
| 7 | `A12+A32` | `B23` | `C13` |
| 8 | `A21` | `B13` | `C23` |
| 9 | `A22-A23+A31+A32-A33` | `B23` | `C23` |
| 10 | `A31` | `B11-B13+B31-B33` | `C31` |
| 11 | `A31` | `B12+B32` | `C32` |
| 12 | `A32` | `B21` | `C31` |
| 13 | `A32` | `B22-B23+B31+B32-B33` | `C32` |
| 14 | `A13` | `B31` | `C11+C13-C31-C33` |
| 15 | `A23` | `B31` | `C21+C23` |
| 16 | `A13` | `B32` | `C12` |
| 17 | `A23` | `B32` | `C13+C22+C23-C32-C33` |
| 18 | `-A33` | `B33` | `C33` |

For the sample matrices the first two forms on row 1 evaluate to 4 and 1. That single product contributes 4 to C31 and C33. All signed accumulations and the seven core products are available in the expected output.

## Rectangles and weights

For a 2-by-3 times 3-by-4 core, the enlarged inputs have shapes 3-by-4 and 4-by-5. Export the ordinary boundary's three sparse factors per product with the first command below. For each left or right form, flatten the corresponding enlarged input in row-major order and take the indicated signed linear combination. Distribute the scalar product according to the third factor on the flattened 3-by-5 output. Indices in these JSON files start at zero. Add the old core into the top-left 2-by-4 entries to obtain the full rectangular product.

~~~sh
python src/boundary.py 2 3 4 --terms
python src/weighted_check.py --input examples/weighted.json --out decomposition.json
python scripts/verify.py
~~~

The second command exports a weighted boundary over the prime field specified in the [weight file](../../examples/weighted.json). Apply its sparse triples by the same rule, reducing coefficients and sums modulo the prime. Changing an edge weight changes the target bilinear map. The third command checks the integer and finite-field identities coefficient by coefficient.
The tutorial-specific check, `python artifacts/tutorial/verify_tutorial.py`, tests all 81 pairs of input matrix units against independently computed targets for all nine entries of each map and checks the published example trace.
