# Ten-Slot Integral Hodge, Kronecker Singlet Butterfly, E7 W8/4 Anatomy, and Gauss-Bonnet Phase Transition Study

This standalone study uses exact integer arithmetic, commutative ring identities, and pure `Init` Lean 4.37.1 proofs to certify four mathematical results. It resolves the ten-slot integral Hodge staircase (`m = 5, C_5 = 42`), proves the Kronecker polynomial butterfly and rank-`R` wall, maps `E_7` under `W_8/4` with Toeplitz `det_Z = 0`, and establishes the `(p, d)` Gauss-Bonnet transition.

## Contents

- `HodgeTenslotE7GaussBonnetCore.lean`: 110 public `import Init` Lean 4.37.1 theorems (24 headline pillar theorems and 86 algebraic and combinatorial lemmas) across four pillars, with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero `maxHeartbeats` or `maxRecDepth` overrides.

- `check_axioms.lean`: `#print axioms` check over all 110 public theorems (38 zero-axiom, 14 `[propext]`, 1 `[propext, Quot.sound]`, 5 `[propext, Classical.choice]`, 52 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_hodge_tenslot_e7_gauss_bonnet.py`: independent Python verifier using exact `int` and `fractions.Fraction` arithmetic across all four pillars, with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest covering the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `0cb2c2ed57824fbd6e522e6950c991627192afba627e502c08602e74730b7d1c`:

```bash
python3 -I -B verify_hodge_tenslot_e7_gauss_bonnet.py > out_ib.json
python3 -I -O -B verify_hodge_tenslot_e7_gauss_bonnet.py > out_iob.json
python3 -I -B -W error verify_hodge_tenslot_e7_gauss_bonnet.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `HodgeTenslotE7GaussBonnetCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/HodgeTenslotE7GaussBonnetCore.olean" HodgeTenslotE7GaussBonnetCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh HodgeTenslotE7GaussBonnetCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/HodgeTenslotE7GaussBonnetCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Pillar | Exact theorems and witnesses proved |
|---|---|
| Ten-slot integral Hodge problem (`m = 5, C_5 = 42`) and principal minors (7 headline theorems) | The `(m + 1)`-pin evaluation kernel projective dimension `C_m - 2^(m - 1) - 1` stays below `(m - 1)^2` for `m <= 4` (deficit `-4` at `m = 4`), crosses to `+9` (`25 > 16`) at `m = 5`, and stays strictly positive for all `m >= 5`. Over any discrete valuation ring, symmetric and skew-symmetric matrices with integral `1x1` and `2x2` principal minors are already integral, whereas cyclic shifts `C_n(p^-1)` admit no diagonal balancing weights for any `n >= 2` (`n = 2..6` checked at `p = 5` with `2^n - 2` zero proper minors and `det = (-1)^(n - 1)/5`). Exhaustive `16`-word checks certify `H/P = Z/2Z` on the `p = 2` trivalent tree (closed by an explicit abelian surface) and `H/P = Z/3Z` on the `p = 3` 4-star. At `m = 5`, `42` noncrossing matchings have 6-pin evaluation rank `16` (`dim ker = 26`) with an explicit `P_3`-kernel abelian fivefold vanishing on all `16` pin words and equaling `-4` at word `115`. On the `p = 2` ten-leaf binary tree, divisor products collapse to rank `1` mod `2`, certified integral `(2+8)` and `(4+6)` products climb `1 -> 36 -> 41` while vanishing mod `2` at word `51`, an unaligned twisted quartic fails mod `2^19` at word `51`, and a single tree-aligned twisted quartic (`2^17` dividing all `1024` words, quotient `-81,081` at word `51`) closes the rank to `42/42`. |
| Plucker-SWAP identity, `O(n^2 4^n)` Kronecker polynomial butterfly, and rank-`R` wall (6 headline theorems) | Over any commutative ring `R`, the 1-qubit Plucker-SWAP identity `delta(x,u) delta(y,v) - s(x,y) s(u,v) = delta(x,v) delta(y,u)` lifts universally for every `n` to `sum_{i=0}^n A_i = SWAP^(otimes n)`. The `n`-stage Kronecker polynomial butterfly `(I - t E)^(otimes n)` matches every slice contraction `Z_i` identically over any commutative ring, with total sum equal to `Tr(W_1 W_2)`. For every `n >= 1`, butterfly cost `n(n + 1) 4^n` is strictly below `2^n 16^n`, achieving certified speedup floors `6,241x` at `n = 6` and `233,016x` at `n = 8`. Linear projection after `W_Q` collapses associatively into `W_Q U`, an integer witness shows negative attention weights cancel constant values (`V = [1, 1] -> 0`), and fraction-free elimination proves no `(R + 1) x R` and `R x (R + 1)` integer matrices satisfy `A B = d I_(R+1)` for `d != 0` (blocking `17`-token recall at `R = 16`). |
| `E_7` and minuscule `56` under `W_8/4`, `sigma`-Hermitian Toeplitz `det_Z = 0`, and `F_3^2` caps (5 headline theorems) | Under `W_8/4 : 2 D_8^+ -> Lambda(H_8)`, all `240` `E_8` roots map integrally to norm-`4` vectors, `v_cut = (0^6, 2, 2)` maps to `(1, 0, -1, 0, -1, 0, 1, 0)`, `E_7` (`126`) maps to `8` odd axes `{1, 3, 5, 7}` plus `118` weight-4 vectors on `14` supports, and minuscule `56` maps to `4` even axes `{0, 2, 4, 6}` plus `52` weight-4 vectors on `13` supports (`57 = 1 + 56`, `57^4 = 10,556,001`). Across the `8` Serre II perpendicular subsystems of `E_7`, the `4` even-parity `A_1^4` triples hit `0` axes and `8` weight-4 vectors on `2` supports, while the `4` odd-parity `D_4` triples split `1 + 3` (`(-1, -1, -1)` captures all `8` odd axes plus `16` weight-4 vectors; the other `3` hit `0` axes and `24` weight-4 vectors on `6` supports). Universal Leibniz determinant transpose invariance proves `qConj(det M) = det M` over `R[Z]/(Z^2 - P)` for all `n` and all `sigma`-Hermitian matrices, forcing `(det M).im = 0` over `Int` for every Galois-conjugate Toeplitz matrix, alongside exact KNS `E_7/E_8` leading exponents and exhaustive `F_3^2` `54`-cap and signed Sidon ceiling `4` (`{1:18, 2:144, 3:576, 4:432, 5:0}`, `216 + 216`). |
| Combinatorial Myers-Gauss-Bonnet `(p, d)` phase transition and `B = J_(2k) - P_(2k)` spectrum (6 headline theorems) | For any closed triangulated surface with non-adjacent `d`-valent vertices, `6 chi = (6 - p) V_p - (d - 6) V_d` forces `p = 3` (`6 chi >= (2d + 6) V_d`) and `p = 4` (`chi >= V_d`) to be finite for all `d`, while `p = 5` satisfies `12 chi >= (12 - d) V_d`, hitting exact flatness uniquely at `d = 12` with sharp `S^2` ceilings `V_10 <= 12, V <= 72` (`d = 10`) and `V_11 <= 24, V <= 156` (`d = 11`). A rational angle `a/b` satisfies `1/6 < a/b < 2/d` iff `d < 12`, with exact `34 deg` witness giving `720 deg` total defect on `S^2`. Explicit closed triangulations verify the sharp `d = 10` stellated truncated dodecahedron (`V = 72, E = 210, F = 140, chi = 2`) and the `L = 3` stellated `(3.12.12)` flat torus (`V = 63, E = 189, F = 126, chi = 0`) plus the universal `L`-family (`V = 7 L^2, chi = 0`). For every `k >= 1`, `B_k = J_(2k) - P_(2k)` has `B_k(1) = (2k - 1) 1` and `B_k^2 = I` on `1^perp`, forcing `X = 0` for `k >= 2` over `Int` while `k = 1` admits `(1, -1)`. |

## Scope and Limits

The Lean proofs and Python checks certify the algebraic, lattice, combinatorial, and finite-tree results listed above. They do not formalize arbitrary-genus integral Hodge conjectures beyond the ten-slot Bruhat-Tits setting, continuous Euclidean coloring bounds beyond the discrete triangulation obstructions, or empirical neural-network training dynamics.
