# Cross-Family Gold Veins and Premise Reopens

Two studies auditing the December 31 `openai/math` release (commit `a2bbc6fd`, families 388 to 391). They strip four manuscript families down to bare operators and check every claim in exact rational arithmetic. Combined: 9,572 exact `int`/`Fraction` checks, three-mode byte-identical, zero stderr.

## What is here

| File | What it does |
|---|---|
| [CROSS_FAMILY_GOLD_MINING_SYNTHESIS.md](CROSS_FAMILY_GOLD_MINING_SYNTHESIS.md) | Peels all four families to bare operators, finds one unified 4-stage amplification engine across the three physics families and a 4-layer arithmetic realisation architecture in Family 389. Ranks seven gold veins with exact falsifiable claims and kill gates. |
| [PREMISE_REOPEN_AUDIT.md](PREMISE_REOPEN_AUDIT.md) | Audits prior falsified and closed-door threads against the release. Six Class A reopens, four Class B conditional shifts, seven Class C controls that stay dead. |
| [verify_cross_family_gold_veins.py](verify_cross_family_gold_veins.py) | 5,596 exact checks for the synthesis. Pure stdlib, zero floats. |
| [verify_premise_reopen_checks.py](verify_premise_reopen_checks.py) | 3,976 exact checks for the reopen audit. Pure stdlib, zero floats. |
| [SHA256SUMS.txt](SHA256SUMS.txt) | SHA-256 over every staged file. |

## Quick verification

Run in this directory with Python 3.10 or later:

```sh
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_cross_family_gold_veins.py
python3 -I -O -B verify_cross_family_gold_veins.py
python3 -I -B -W error verify_cross_family_gold_veins.py
python3 -I -B verify_premise_reopen_checks.py
python3 -I -O -B verify_premise_reopen_checks.py
python3 -I -B -W error verify_premise_reopen_checks.py
```

All six invocations must produce byte-identical stdout per script, empty stderr, and exit zero.

## The core finding

Stripping PDE, relativistic, celestial-mechanics, and arithmetic-geometry vocabulary to bare operators reveals one unified pattern. Families 388 (Navier-Stokes), 390 (vacuum GR), and 391 (Newtonian N-body) all run the same four stages: signal extraction beyond naive cancellation, remote action across disjoint support, active error suppression, and self-sustaining cascade. The sharp split is dissipative contraction (388, 390) versus symplectic volume conservation (391). Family 389 runs a separate 4-layer arithmetic realisation-lifting architecture.

Seven prior implicit assumptions break under exact bare-operator analysis. Seven adjacent controls stay dead. Every reopen carries a `NO_FORCED_LINK` boundary: no finite-dimensional operator check implies global PDE blowup, cosmic censorship failure, or motivic fullness.

## Epistemic boundary

The Family 388 Lean tree (4,425 files, 1,658,494 lines) is statically clean: zero `sorry`, zero `axiom`, zero `unsafe`. No kernel replay was executed, so formal validity remains statically clean, pending kernel replay. Families 389, 390, and 391 have no staged proof trees. Their headline claims (GRH, Langlands reciprocity, Bloch-Kato, failure of cosmic censorship) are unverified manuscript assertions.

Every bare-operator theorem, sharp threshold, counterexample, and kill gate in both studies is proved algebraically from first principles and independently certified in exact rational/integer arithmetic.
