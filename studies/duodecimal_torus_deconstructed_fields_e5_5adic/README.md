# Duodecimal Torus Covers x Deconstructed Fields x BSD E_5 5-Adic Asymmetry

Standalone pure-stdlib Python study (`int`/`Fraction` exact arithmetic, zero floats, zero bare `assert` statements) verifying six exact check pillars `P1..P6` plus six strict adversarial traps `T1..T6` across: duodecimal all-powers digit-sum-4 with full `6,344`-cell `P_3`/`P_4` modular torus covers and the universal base-`B` mod-`(B-1)` kill law; deconstructed-fields ranked subgroup systems with the Ch. 6 `lem:grid` multiplicative tensor-rank law `rk(U (x) V) == rk(U)*rk(V) == 6` over `F_2, F_5, F_7` vs the `Z/4Z` nilpotent collapse; the BSD `E_5: y^2 = x^3 - 25x` 2-isogeny descent (`0/15,000` primitive pairs mod `125` for `d = 2, 10`), generator `P = (-4, 6)` saturation, `601/601` Hasse odd-mode identities, and the **sharp 5-adic asymmetry** (`d = 10` dies already at mod `25` — a `25x` smaller proof — while `d = 2` requires mod `125`); and an exact harness-vs-training attribution decomposition with the 3-regime multi-agent parallel-execution RL (PARL) phase diagram.

## Contents

- `verify_duodecimal_fields_e5.py`: standard-library Python verifier using exact integers and `fractions.Fraction` across 6 check pillars and 6 adversarial traps, with zero floats and zero bare `assert` statements (AST-verified: 0 `ast.Assert` nodes, 0 float constants, 0 `float()` calls).
- `DISCOVERY_MAP.md`: full source inventory, per-pillar certified results, adversarial traps, and honest-scope statement.

## Replay

```bash
python3 -I -B verify_duodecimal_fields_e5.py
python3 -I -O -B verify_duodecimal_fields_e5.py
python3 -I -B -W error verify_duodecimal_fields_e5.py
```

All three modes must produce byte-identical stdout (SHA-256 `d585cfade2d9070dd2531b0d53e2cd5fe59b08afdd287a3c89e3ad13306eb6a1`) with empty stderr, reporting `"status": "PASS"`, `"pillars_passed": "6/6"`, `"traps_caught": "6/6"`, and payload SHA-256-12 `bc48c122da04`.

## Certified results summary

- **P1 (duodecimal digit-sum-4):** `1729^2 = 1002001_12` sharpness family; `v_2 - 2*v_3 in {2, 1, -2}` kills all `k >= 3` degenerate branches; mod-11 eliminates `5 | k`; `P_3` (`5,832` cells) and `P_4` (`512` cells) torus covers both sweep to `0` survivors with exact drop-one irredundancy `[48, 102, 69, 36, 12]` and `[12, 12, 12, 12, 12]`; universal base-`B` mod-`(B-1)` kills certified for `B in {8, 10, 12, 14, 16, 20}`.
- **P2 (deconstructed fields):** `Mat_Z` pushforward/pullback adjointness; `lem:grid` constraint nullity `== dim(U)*dim(V) == 6` over `F_2, F_5, F_7` matching the pure-tensor span rank `6`; `Z/4Z` zero-divisor collapse `X*X = {0}` and quaternion non-commutativity as sharp contrasts.
- **P3 (BSD E_5):** `0/15,000` soluble primitive pairs mod `125` for both `d = 2` and `d = 10`; torsion and witness points exact; binary compatibility kernel `8 = 2^(r+2)` giving `r_alg(E_5) == 1`; `2P = (1681/144, -62279/1728)` with congruent-number-5 triangle `(3/2, 20/3, 41/6)`; `23` good primes `p <= 97` with `13/13` inert CM primes `a_p == 0`.
- **P4 (odd-mode identity):** all `601/601` Hasse-admissible pairs `(p, a)`, `p <= 97`, satisfy the degree-12 odd-mode identity with `0` residuals; Prop 3.1 exact rational contraction vanishes to order `2r` (inadmissible for an order-`r` central zero); 3-tier formalizability audit (kernel-ready / analytic-library / open gap).
- **P5 (harness vs training):** exact harness shares `9/19` (GAIA), `5/23` (BrowseComp), `12/19` (WideSearch) in integer tenths of a percent; PARL reward 3-regime phase diagram: `(0,0)` Serial Collapse, `(3/10, 0)` Spurious Parallelism, `(3/10, 2/10)` TrueParallel stable under annealing to `(0,0)`.
- **P6 (sharp 5-adic asymmetry):** `Z/125Z` nilpotent ideal has exactly `25` elements with `(5Z/125Z)^3 = 0`; `d = 10` homogeneous space soluble counts `24 -> 0 -> 0` at mod `5/25/125` (dies at mod `25`, odd `v_5 = 1`, `25x` smaller proof) vs `d = 2` counts `4 -> 100 -> 0` (genuinely requires mod `125`).
- **Traps `T1..T6`:** all six adversarial mutations caught (drop-one torus prime, `Z/4Z` collapse, non-vacuous `d = 5` Selmer class, CM `a_3` mutation, PARL `lam2 = 0` spurious hack + `19/10` harness overstatement, `1729^2` sharpness + `x(2P)` square vs `x(P)` non-square).
