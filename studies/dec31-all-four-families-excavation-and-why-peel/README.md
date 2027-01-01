# December 31 cross-family excavation and recursive why-peel

Four files review what four mathematical preprint families share and where their claims diverge. The source edition is `openai/math` at commit `a2bbc6fd`. Three reports read the cited theorems and proof steps. One Python script re-verifies 177 finite identities using exact integer and rational arithmetic.

## Files

| File | Contents |
|---|---|
| `DEC31_FAMILIES_389_390_391_EXCAVATION.md` | Statement-by-statement review of families 389, 390 and 391. Each claim is marked STATED, CHECKED, DERIVED or OPEN. |
| `RECURSIVE_WHY_PEEL_ALL4_DEC31_RELEASE.md` | Cross-family comparison. Four tests check whether active correction, open attractors, shared transfer kernels, dissipation or arithmetic rigidity are common mechanisms. |
| `DEC31_GOLD_VEINS_AND_UNLOCKS.md` | Five research questions. Each has a strongest conclusion and a first decisive test. |
| `verify_dec31_cross_family_operators.py` | Exact verifier. 177 checks, 64 of them negative controls. No floats, no assertions, no third-party imports. |

## Verification

```bash
python3 -I -B verify_dec31_cross_family_operators.py
python3 -I -O -B verify_dec31_cross_family_operators.py
python3 -I -B -W error verify_dec31_cross_family_operators.py
```

All three modes exit 0. Stdout is byte-identical across modes: 15,683 bytes, SHA-256 `1f90f801284673d73555e988d3a6c80428305dd6531ce7cfb891fcf58f8996a9`. Stderr is 0 bytes. Peak memory is 19 MiB. No bytecode cache is written (`PYCACHE=0`).

Final line: `ALL CHECKS PASSED: 177 total, 64 negative controls`.

## Citations

The reports cite 239 distinct line ranges across 54 upstream files. Every range was checked against the source edition at `a2bbc6fd`.

## Scope

The reports review what the sources state and what finite calculations confirm. They do not certify the long proofs. CHECKED applies only to the indicated example or polynomial identity. `NO_FORCED_LINK` marks where the listed evidence does not support an inference.
