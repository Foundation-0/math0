# Algebraic, Combinatorial, and Spectral-Parameter Obstructions in Graph Canonical Labeling

This standalone study uses exact integer arithmetic and pure-`Init` Lean 4.37.1 proofs to establish three sharp boundaries in graph canonicalization. It proves when finite-field incidence Gram matrices lose rank, when color-refinement split thresholds hit a hard plateau or drop to 2, and why permutation pair-orbit orders stay bounded by `floor(b^2 / 4)`.

## Contents

- `GraphCanonObstructionsCore.lean`: 23 public `import Init` Lean 4.37.1 theorems (zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `maxHeartbeats`).

- `check_axioms.lean`: `#print axioms` check across all 23 public theorems (2 zero-axiom, 1 `[propext]`, 20 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_graph_canon_obstructions.py`: standard-library Python verifier using exact integers and `fractions.Fraction` across 3 suites, with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `d2d55c25ec935bb69a8d8eac874d497e6c0f7e37a8a961ba307094687b31922b` and payload SHA-256 `794c631b9036a69aea66a1d4ce4366022dffcc8bb769f96336e4097aea0b333e`:

```bash
python3 -I -B verify_graph_canon_obstructions.py > out_ib.json
python3 -I -O -B verify_graph_canon_obstructions.py > out_iob.json
python3 -I -B -W error verify_graph_canon_obstructions.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `GraphCanonObstructionsCore.lean` with warnings treated as errors, run the fresh kernel checker, verify all axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/GraphCanonObstructionsCore.olean" GraphCanonObstructionsCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh GraphCanonObstructionsCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 check_axioms.lean
rm -f "$TMPD/GraphCanonObstructionsCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Pillar | Exact theorems and witnesses proved |
|---|---|
| Gram isotropic rank drop and incidence moments (11 theorems) | For every `h : Nat`, the subset family `A_h = {empty, {1}, ..., {h}, [h]}` has a unimodular `(h+1) x (h+1)` incidence submatrix `B_1` with an explicit two-sided integer inverse (full rank `h+1` over every field `F_p`). Its Gram matrix `M_2(h) = B_1^T B_1` satisfies `M_2(h) * Adj(h) = (h^2 - h + 2) * I` and `M_2(h) * (h+1, -2, ..., -2)^T = (h^2 - h + 2, 0, ..., 0)^T`. Every `h` satisfies `2 | (h^2 - h + 2)` (with odd-`h` mod-2 kernel `(0, 1, ..., 1)^T`), `h >= 3` gives `h^2 - h + 2 > h + 2` (witnesses `7, 11, 29, 67, 137`), direct 5x5 expansion gives `det(M_2(A_4)) = 14` vs `1`, and `det(a*I + b*J) = a^(k-1)*(a + k*b)` gives `det(I_h + J_h) = h + 1`. Both universal directions of the exact incidence-moment threshold `l = 1 + floor(log_2 min(r, 2^h - r))` hold over `Z` and every field including `F_2`. |
| Strongly regular graph plateau vs cycle-power and cubic collapse (6 theorems) | For every nontrivial strongly regular graph `SRG(n, k, lam, mu)` with `2*k + 1 <= n` and any root `r`, the uniform color valence is `b = k` and the 3-class partition `{r}, N(r), M(r)` is 1-WL equitable with nonsingleton sizes `k` and `n - 1 - k >= k`, blocking simultaneous `<= t` splitting for all `t < k`. Concrete certificates verify `Rook 4x4` and `Shrikhande` (`SRG(16, 6, 2, 2)`, separated by `12` vs `0` ordered triangles in `N(0)`) and `Petersen` (`SRG(10, 3, 0, 1)`). In contrast, cycle powers `C_{4m+1}^{(m)}` (`m >= 1`) have degree `2*m` yet exact common-neighbor counts separating all `2*m` pairs (`t = 2`), and two strictly 3-regular graphs (`Prism_5` on 10 vertices and `CFI(K_4)` on 40 vertices) stabilize non-discretely under 1-WL (`t = 1`) yet discretize under `t = 2 < 3 = Delta`. |
| Sharp `4x` Sylow pair-orbit bound and `3/4`-recurrence (6 theorems) | Universal integer AM-GM `4*x*(b - x) <= b^2` (sharp at `x = b / 2`) proves that for every `b >= 4` and every pair of cycle lengths `(c1, c2)` in a permutation of `b` points (same cycle or distinct cycles), `lcm(c1, c2) <= floor(b^2 / 4)`, four times tighter than `b^2`. Coprime splits attain exact `floor(b^2 / 4)` for every odd `b = 2k + 1` and `floor(b^2 / 4) - 1` for every `b = 4k`. For any sequence obeying `4 * a(i + 1) <= 3 * a(i)`, `sum_{i<k} a(i) + 4 * a(k) <= 4 * a(0)`, alongside the short-domain AM-GM bound `2*x*y <= x^2 + y^2`. |

## Scope and Limits

The Lean theorems and Python checks certify the algebraic, matrix-rank, color-refinement, permutation-order, and recurrence bounds listed above. They do not formalize full canonical-labeling algorithms, asymptotic group-theoretic recursion for all graphs, or complexity bounds beyond the proved discrete obstructions.
