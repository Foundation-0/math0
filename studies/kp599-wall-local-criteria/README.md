# KP599: Wall-Local Criteria for the Kneser-Poulsen Conjecture

Exact-rational verification package for two proved wall-local sufficient criteria for the Kneser-Poulsen union conjecture, tracking the open problem in [1337isnot1337/solved-conjectures#599](https://github.com/1337isnot1337/solved-conjectures/issues/599).

## Scope

The unrestricted Kneser-Poulsen conjecture for dimension `d >= 3` remains open. This study proves two conditional union comparisons and makes no claim to settle the unrestricted problem. Novelty grade for the local formulations is `N1_provisional`; priority beyond the cited sources is provisional.

## Results

**Theorem A (proved).** If every changed, intersecting pair has an initial influence set of joint affine rank at most `d+2`, the union volume does not decrease. This strictly generalizes Gorbovickis' count-based criterion (Contrib. Discrete Math. 9(1), 2014) without his affine-independence perturbation, and the bound `d+2` is sharp for the wall-by-wall method.

**Theorem B (proved).** If every influencing ball strictly power-owns the radical foot along the Bezdek-Connelly motion (lower bounds along rays), the admissible local joint rank rises from `d+2` to `d+4`. For `d` in `{3,4}` this removes the rank condition entirely.

**Separation of B from A.** Theorem B strictly extends Theorem A as a test: an exact dimension-6 construction with joint rank 10 (equal to `d+4`) satisfies Theorem B while every changed pair fails Theorem A. A second exact construction exhibits a strictly negative growing wall term on an actual 3D expanding lift, and a triangle identity constrains where Theorem B applies.

**Gram-difference inertia test.** On the centered Gram matrices, `n_+(G'-G) <= 2` or `n_-(G'-G) <= 2` suffices for the union comparison in every dimension and for every cardinality.

## Contents

| File | Role |
|---|---|
| `KNESER_POULSEN_599_REPORT.md` | Full report with proofs |
| `CLAIMS_SPEC.md` | Finite claim specification (C1 to C10) |
| `PRIOR_ART_KP599.md` | Prior-art ledger and novelty separation |
| `verify_kp599.py` | Primary exact verifier (77 checks) |
| `independent_recheck.py` | Independent re-implementation (76 claims) |
| `mutate_kp599.py` | Adversarial mutation harness (53 mutants) |
| `run_r4.py` | Three-mode parity runner (9 runs) |
| `R4.json` | Parity receipt |
| `SHA256SUMS` | Pinned file hashes |

## Reproducing

Requires Python 3.10+ (standard library only). All arithmetic is exact (`int` / `fractions.Fraction`); no floats, no division operator, no assertions.

```bash
cd studies/kp599-wall-local-criteria
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

`run_r4.py` runs each verifier under `-I -B`, `-I -O -B` and `-I -B -W error` and requires exit 0, empty stderr and byte-identical stdout across the three modes. Current receipt: 9/9 runs pass, 77/77 and 76/76 exact checks, 53/53 mutants killed with 0 survivors.