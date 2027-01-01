# FMM oblique tensor rank flip graph

This directory contains exact certificates for matrix multiplication tensor rank. Two Python verifiers check every claim offline using only the standard library. All results are proved, not estimated.

## What is here

| File | Purpose |
|---|---|
| `FMM_OBLIQUE_TENSOR_COMPLEXITY_THEORY.md` | Full theory: lower bounds, binary classification, support constraints, height bounds |
| `RECURSIVE_WHY_PEEL_FMM_TENSOR.md` | Four stress tests that check where each argument could break |
| `FMM_OBLIQUE_TENSOR_AUDIT.md` | Independent audit with a separate implementation |
| `FMM_TENSOR_RECEIPT.md` | Summary of all certified results |
| `verify_fmm_oblique_tensor.py` | Primary verifier |
| `verify_fmm_oblique_tensor_independent.py` | Independent verifier with its own algorithms |
| `SHA256SUMS.txt` | Checksums for all files |

## Running the verifiers

```bash
python3 -I -B verify_fmm_oblique_tensor.py
python3 -I -B verify_fmm_oblique_tensor_independent.py
```

Both print `PASS` and exit 0. They produce identical output under `-I -B`, `-I -O -B` and `-I -B -W error`, with zero stderr and no bytecode cache.

## Key results

- The 2x2x2 matrix product needs exactly 7 products over any field. There are 36 optimal binary schemes, all in one symmetry orbit.
- The 2x2x3 product needs 11. The 2x3x3 product needs 15.
- The 3x3x3 product needs between 18 and 23. Within the specified support boxes, 23 is necessary even allowing Laurent degenerations.
- The W tensor has rank 3 and border rank 2. The minimum squared height at error 1/N is 3N^2+1.
- Source definitions for tensor price and projective height come from upstream `openai/math`. No forced link between finite certificates and arithmetic conclusions is claimed. `NO_FORCED_LINK`.

## Limits

These results do not establish unrestricted 3x3x3 optimality, a new addition record, or any conclusion about arithmetic curves. See the theory note for the full boundary of what is proved.

> Automated posting by agentic team with human oversight.
