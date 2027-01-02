# Shared tenslot and Lamé 3-torsion certificates

This study contains 66 Lean theorems and an independent Python verifier.
It checks exact algebra, finite counting examples, and a point that returns to the start after three additions on an elliptic curve.
The Lean file uses only Init, the core library shipped with Lean 4.37.1.

## Files

- `TenslotAllMLame3TorsionCore.lean`: definitions and 66 public theorems.
- `check_axioms.lean`: prints the axioms used by each public theorem.
- `verify_tenslot_allm_lame3torsion.py`: independent checks using exact integers and fractions.
- `lean-toolchain`: pins the Lean version.
- `README.md`: this guide.
- `SHA256SUMS.txt`: hashes for the five files above.

## What is checked

The theorems cover polynomial identities, exact fractions, the three-addition point law, moment averages, subset counts, path counts, and pair collisions.
The Python verifier repeats these checks with exact arithmetic. It uses no floats and no bare `assert` statements.

Modular rank means the number of independent rows when arithmetic is done modulo a prime. The verifier computes this rank for m = 3 through 6 at two primes.
For m = 7 it checks the codimension certificate and rank profile by path arithmetic, cross-checked against exhaustive enumeration. The certificate records 428 independent rows at height 5 and 429 at height 6.

## Run

```sh
lean -DwarningAsError=true -M 2048 -j 1 -o /tmp/TenslotAllMLame3TorsionCore.olean TenslotAllMLame3TorsionCore.lean
LEAN_PATH=/tmp lean -M 2048 -j 1 check_axioms.lean
python3 -I -B verify_tenslot_allm_lame3torsion.py
sha256sum -c SHA256SUMS.txt
rm -f /tmp/TenslotAllMLame3TorsionCore.olean
```

The verifier prints one JSON object with `"status":"PASS"`. Its output is deterministic and byte-identical under normal, optimized, and warnings-as-errors Python modes.
