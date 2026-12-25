# Integer Matrix Multiplication: Rank Bounds and Support Sparsity

A zero-import Lean 4 development of small matrix multiplication ranks and lower bounds, together with an exact Python search that certifies a support-reduction path for a rank-23 `<3,3,3>` scheme.

## Files

- `MatmulRankBounds.lean`: standalone Lean source with zero imports, zero `sorry` and 22 `#guard_msgs` axiom checks. All names live in namespace `Matmul`.

- `verify_matmul_schemes.py`: exact `int` arithmetic, no floats and no bare `assert`. Every check raises `ValueError` on failure. Requires Python 3.10 or later and the standard library only.

## Lean results

- `RankLE` counts ordered bilinear products with arbitrary integer tensor coefficients. The left input precedes the right, so no commuting input blocks are assumed.

- `rank222` proves R(2,2,2) = 7 and `rank221` proves R(2,2,1) = 4 for schemes with integer coefficients.

- `identityBound` eliminates a pivot. `binaryLower` and `intLower` give 20p <= 6r for `<2,2,p>` over F_2 and over Z. `lower222` and `lower221` specialize them.

- Lower bound argument: six invertible slices demand 12p terms. Twice the (i,k,l) by (m,j,n) flattening demands 8p more. Each product contributes at most six to this weighted sum.

- `strassenIdentity` checks the four entries over eight integers. `karatsubaIdentity` covers polynomial and complex products. `blockMM`, `rankSubmul` and `blockPowers` compose schemes.

- The theorems above depend on at most `[propext]` (12 guards). All table certificates below, `greyFlip` and `sparseImprovement` depend on no axioms (10 guards).

## Scheme table

U and V give the two input linear forms for each product. W gives its contribution to the output. The support counts nonzero coefficients across the three factors.

| Shape | Lean certificate | Products | nnz(U,V,W) | Sum |
| --- | --- | ---: | --- | ---: |
| 221 | `school221Cert` | 4 | 4,4,4 | 12 |
| 222 | `strassenCert` | 7 | 12,12,12 | 36 |
| 223 | `rect223Cert` | 11 | 16,16,16 | 48 |
| 233 | `rect233Cert` | 15 | 32,30,32 | 94 |
| 333 | `ladermanCert` | 23 | 51,51,51 | 153 |
| 333 | `grey333Cert` | 23 | 49,48,47 | 144 |
| 333 | `shear333Cert` | 23 | 49,46,45 | 140 |
| 333 | `sparse333Cert` | 23 | 49,45,45 | 139 |

## Certified path 144 to 140 to 139

- Shear step (144 to 140): subtract V column 3 from column 1 and add W column 1 to column 3 in the Grey scheme.

- Flip step (140 to 139): products 5 and 20 share W. Subtract U20 from U5 and add V5 to V20.

- Each intermediate scheme is a Lean certificate checked against every pair of matrix units. Python verifies each accepted step independently over Z and modulo two.

## Grey flip component

- Python exhausts the 576 ordinary binary flip vertices reachable from Grey modulo term order. For each vertex it minimizes support over all 28^3 unordered binary basis triples.

- Exactly one vertex attains 139 after basis minimization. No vertex goes lower.

- Basis changes commute with flips. Reduction modulo two preserves unimodularity and cannot increase support. Thus 139 is sharp for this component under integer shears and ordinary flips.

- The Python searches also establish minimal support for the 222, 223, 233 and Laderman tables within their respective unimodular orbits. Support counts entries before any sharing of sums.

## Reproduction

```bash
cd studies/matmul-rank-sparsity-zero-import
lean MatmulRankBounds.lean
python3 -I -B verify_matmul_schemes.py
python3 -I -O -B verify_matmul_schemes.py
python3 -I -B -W error verify_matmul_schemes.py
```

- Lean 4.37.1 and Lean 4.36.0 both compile the file with exit code 0 and no output. `leanchecker --fresh MatmulRankBounds` passes on the emitted `.olean` for both versions.

- Python 3.14.8 ran all three modes with exit code 0 and empty stderr. The stdout files matched byte for byte (1838 bytes).

- CI pins Lean 4.36.0 by release SHA-256 and runs the three Python modes on versions 3.11, 3.12 and 3.13.

## SHA-256 receipts

- stdout: `88e1d19018504539fdcf950c9f03caa65e235e7db89fec1e9c30d91557d6e0b1`

- `MatmulRankBounds.lean`: `392afd6e4011d75b9fcc660bfb818425de390f152d78ccd54853c934d7d3a2a5`

- `verify_matmul_schemes.py`: `3176cc75f9f38512012e869fe57cbb3ca54995de2d6ca3e105b51c15bbfff097`

- sparse333 ASCII via `encode`, no final newline: `8143552af16bb78ea70157b165965873eceecae94bc7f59c0a907c692839bf1f`

## Prior art and scope

- The classical ranks are known. R(2,2,2) = 7 already has a Lean and Mathlib proof in [thomasahle/matrix-multiplication](https://github.com/thomasahle/matrix-multiplication).

- Source schemes: [Hopcroft and Kerr](https://fmm.univ-lille.fr/2x3x3.html), [Laderman](https://fmm.univ-lille.fr/3x3x3.html) and [Grey](https://github.com/arbenson/fast-matmul/blob/master/codegen/algorithms/grey333-23-144). Flip graphs follow [Kauers and Moosbauer](https://www.algebra.uni-linz.ac.at/people/mkauers/publications/kauers22i.pdf).

- A rank-23 `<3,3,3>` scheme with support 139 is already known from Smirnov, published as [smirnov333-23-139](https://github.com/arbenson/fast-matmul/blob/master/codegen/algorithms/smirnov333-23-139) in `arbenson/fast-matmul`.

- This study contributes a zero-import Lean development of these bounds, a Lean-certified 144 to 140 to 139 path from Grey, and the 576-vertex Grey flip component calculation showing 139 is the component minimum.

- Global support optimality for rank-23 `<3,3,3>` schemes is not claimed and remains open here.
