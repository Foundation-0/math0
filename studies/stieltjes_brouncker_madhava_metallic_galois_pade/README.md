# Stieltjes Twins: Shifted-Brouncker x Kerala Madhava Rational pi Padé Acceleration, Higher-Degree Metallic-Mean Galois Progression, and Exact Padé/Balian-Bloch Sharpness

This directory contains a self-contained, pure-stdlib (`int` / `fractions.Fraction` only) **zero-float exact verification oracle** (`verify_stieltjes_metallic_pade.py`) certifying three pillars of exact results:

1. **Stieltjes twin duality**: Kerala Madhava's rational corrections `R_k(N)` (Yuktibhasa / Nilakantha) and Shifted-Brouncker Wallis tails `B_d(m)` are exact parity twins of the same Stieltjes continued-fraction family, with an exact level-count parity inversion and a unified Gauss-Euler / Dalzell-Beukers Padé bit-efficiency hierarchy for rational `pi` approximation.
2. **Higher-degree metallic-mean trinomials** `X^{k+1} - s^2 X^k - s^2 = 0`: a universal discriminant theorem, a non-monotone Galois group progression (`C_2 -> S_3 -> S_4 -> C_2 x S_3 -> S_6`), a zero-float Schur-Cohn-Fujiwara Pisot phase boundary with a Plastic-constant Mahler valley, and an exact `SU(2) -> SU(3)` Gell-Mann cubic Casimir obstruction.
3. **Exact rational Padé horizon-inertia incompatibility** collided against Balian-Bloch PEC/Weyl/modular-`E_4` Unruh cavity expansions, yielding a minimal rational `[1/2]` Padé theorem for simultaneous Cassini and flat-BTFR consistency.

## Strict Invariants

- Pure Python stdlib ONLY (`fractions`, `hashlib`, `json`, `os`, `sys`).
- ZERO floats (0 float literals, 0 `float()` calls, 0 `math` imports).
- ZERO bare `assert` statements (AST-verified).
- 3-mode byte-identical output (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), 0 B stderr.

## Reproducing All Checks

Requirements: Python 3.10+ (standard library only).

```bash
python3 -I -B verify_stieltjes_metallic_pade.py
python3 -I -O -B verify_stieltjes_metallic_pade.py
python3 -I -B -W error verify_stieltjes_metallic_pade.py
```

All three invocations must produce byte-identical stdout ending in `CHECKS: 8/8 PASS | TRAPS: 8/8 FIRED` with verdict `PASS`. The script also writes `stieltjes_metallic_pade_results.json` (canonical results payload) next to itself.

## Files

| File | Description |
|---|---|
| `verify_stieltjes_metallic_pade.py` | Zero-float exact oracle: 8 checks (C01-C08) + 8 adversarial traps (T01-T08) |
| `REPORT.md` | Full mathematical report with all exact theorems, formulas, and certified numbers |
| `README.md` | This file |

See `REPORT.md` for the complete statements of every theorem, discriminant formula, Galois group computation, and Padé incompatibility result verified by the oracle.
