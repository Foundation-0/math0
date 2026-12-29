# Shorter circuits and sparser formulas for small matrix multiplication

This package holds exact witnesses for four matrix multiplication schemes with improved operation counts, the verifier that checks them, and a Lean kernel proof for the 4×4×4 formula. Multiplying a 2×6 matrix by a 6×8 matrix takes 300 additions instead of the published 307. A rank-48 formula for 4×4 multiplication uses 616 nonzero coefficients instead of 681.

A rank-702 formula for 9×11 by 11×11 multiplication uses 30,029 nonzero coefficients instead of 30,080. A rank-40 ternary formula for 2×5 by 5×5 multiplication uses 290 nonzero coefficients instead of 363.

## Results

| Shape | Rank | Metric | Previous best | This package | Saving |
|---|---:|---|---:|---:|---:|
| 2×6×8 | 75 | additions | 307 | 300 | 7 |
| 4×4×4 | 48 | nonzero coefficients | 681 | 616 | 65 |
| 9×11×11 | 702 | nonzero coefficients | 30,080 | 30,029 | 51 |
| 2×5×5 | 40 | nonzero coefficients | 363 | 290 | 73 |

The 307-addition schedule for 2×6×8 is the one published in [FastMatrixMultiplication](https://github.com/dronperminov/FastMatrixMultiplication), which still lists 307 at its current head. The 4×4×4 search started from the public coefficient data in [mat_mul](https://github.com/gsidebottom/mat_mul).

The 9×11×11 search started from the rank-702 decomposition pinned in [fmm-oblique-records](https://github.com/heht24-cyber/fmm-oblique-records). The 2×5×5 baseline is the least certain of the four: 363 is the smallest count among the public ternary files for that shape, and no lower bound is claimed.

## What is in the package

- `gates.txt` encodes the 300-addition circuit for 2×6×8. Three sections list the gates of the first encoder (57 additions), the second encoder (120) and the output decoder (123). Each gate adds two earlier wires, and a negative wire number negates its value.

The whole reduction sits in the second encoder, which drops from 127 additions to 120 while producing exactly the same 48 output forms.
- `Wave2.lean` holds the rank-48 formula for 4×4×4 as 48 packed integers. Each packs 48 balanced base-five digits: the first 16 encode twice the left factor, the next 16 twice the right factor, and the last 16 the output factor.

The support splits 200 + 200 + 216 = 616.
- `verify.py` checks all four schemes with exact integer and fraction arithmetic. It evaluates every tensor coordinate, replays every gate on every basis vector, and rejects 1,260 single-entry and gate-sign mutations.

The 9×11×11 section of `verify.py` downloads its starting decomposition from the pinned public file, so that one section needs network access; the other three run offline.

## Verification

Run these commands from the package directory:

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

All three runs print the same output and exit 0:

```text
(4, 4, 4) 48 [200, 200, 216] 616 4096 OK 240 / 240
gate mutations 300 / 300
(2, 6, 8) 75 [258, 549, 273] 1080 9216 OK 240 / 240
(2, 5, 5) 40 [92, 106, 92] 290 2500 OK 240 / 240
(9, 11, 11) 702 [8055, 12319, 9655] 30029 1185921 OK 240 / 240
```

## Lean certificate

`Wave2.lean` is a pure-`Init` Lean 4.37.1 module. Its single theorem states that the 48 rows have total support 616 and that all 4,096 tensor coordinates match four times the 4×4 multiplication tensor, proved by `decide +kernel`. `#print axioms certificate` reports no axioms.

The package includes `lakefile.toml` and `lean-toolchain`, so `lake build` compiles the module and `lake env leanchecker --fresh Wave2` re-checks it from scratch.

## Scope

No rank reduction is claimed. Rank 48 for 4×4×4 and rank 702 for 9×11×11 match the best known ranks; only the coefficient counts improve. The 616 support is not claimed to be minimal, and the addition cost of evaluating the 616-coefficient formula was not computed, so it cannot be compared with addition-circuit records for 4×4×4.
