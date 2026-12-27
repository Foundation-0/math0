# Exact fugacity phase boundary for variable-demand graph bounds

This package proves the exact fugacity threshold and the exact unit-weight exchange interval for Taletskii's variable-demand graph inequality with vertex demands in `{0, 1, 2, 3}`. It pairs a pure `Init` Lean `v4.36.0` proof (no Mathlib, no `Classical.choice`) with an independent offline exact-rational Python suite and counterfactual grader for `Foundation-0/math0` (`studies/taletskii-fugacity-boundary/`).

## Main theorems

Let `G` be a finite simple graph on `n` vertices and `r : Fin n -> Fin 4` assign a demand in `{0, 1, 2, 3}` to each vertex. Each vertex has integer cap `c_v = deg_G(v) - r(v)`. Let `P = posCapSum G r` sum the positive caps, `N = negCapSum G r` sum the magnitudes of the negative caps, and `S = P - N` be the signed cap sum. For a fugacity `lam > 0` in an ordered field `K`, `IndepPolyFull G lam` is the independence polynomial `I_lam(G)`, and `DemandAdmissPoly G r lam` is the partition function `F_lam(G, r)` summing `lam^|A|` over subsets `A` where every `v` in `A` has at most `c_v` neighbors inside `A`.

1. **Exact fugacity phase boundary (`fugacity_phase_boundary_iff`).** For every ordered field `K`, every `lam > 0`, and every `t > 0` satisfying `IsMinRate lam t` (meaning `t = min((1 + lam)^(1/3), ((1 + 2 * lam) / (1 + lam))^(1/2))`, stated without roots), the universal bound `P <= N -> F_lam(G, r) <= I_lam(G)` holds for all graphs `G` and demands `r` if and only if `6 * lam^3 <= 5 * lam + 2`.
2. **Root-free necessity (`necessity_of_universal`, `necessity_obstruction_K4_2K2`, `critical_fugacity_bracket`, `bracket_meaning`).** The 8-vertex graph `G8 = K_4(2, 2, 2, 2) uplus 2 K_2(1, 3)` has `P = 4`, `N = 4`, and `F_lam - I_lam = lam * (6 * lam^3 - 5 * lam - 2)`. Necessity holds in every ordered field with no root assumption, and the unique positive critical root satisfies `1069983 / 10^6 < lam_c < 1069984 / 10^6`.
3. **Two-branch universal potential (`universal_potential`, `universal_potential_sqrt`, `universal_potential_cube`, `two_branch_necessity_half`).** Throughout `0 < lam <= lam_c`, the stronger bound `F_lam(G, r) * t^N <= t^P * I_lam(G)` holds with rate `IsMinRate lam t`. Both branches are forced: at `lam = 1/2`, the square-root rate fails on one isolated vertex of demand `3` because `(3/2)^2 < (4/3)^3`.
4. **Sharp unit-weight exchange interval (`unit_exchange_interval_iff`).** At `lam = 1`, a positive base `t` in any ordered field `K` (including the rationals `Q`, with no root hypothesis) satisfies `F_1(G, r) * t^N <= t^P * I_1(G)` for all graphs and demands if and only if `11 <= 5 * t^4` and `2 * t^2 <= 3`, matching `[(11/5)^(1/4), sqrt(3/2)]`.
5. **Constructive rational model (`rational_unit_base`, `rational_sqrt_instance`).** `RationalModel.lean` builds `Rational` as a quotient of integer pairs and proves it is an `OrderedField` without `Classical.choice`, confirming the axioms are consistent and instantiating `t = 61/50` at `lam = 1` and `lam = 11/14, t = 6/5` on the square-root branch.

## Proof structure and repaired inequality

Reducing to fixed positive caps `1 <= c_v` with `d_v <= c_v + 3`, the induction chooses a pivot `v` of maximum cap `c`, breaking ties by maximum current degree `d`. Mixing vertex deletion and coarse neighborhood counting yields the repaired inequality `(2')`, namely `(1 + lam - t^c) W(d, c) <= lam * x`, which restores the missing factor of `lam` on the right-hand side.

When `(2')` is tight for `c in {2, 3}`, light neighbors in `A` saturate their cap `1` on edge `(u, v)`. For `c = 2`, every compatible heavy neighbor adds at least `lam^(a+1) J_T / (1 + lam)^(d-1)` to `I_0`, yielding refined inequality `(3)` with heavy-neighbor credit `z <= 1`.

On the square-root interval `[1, 123163/100000]`, the 49 local rows split into 37 coarse rows and 12 refined rows with zero bisections (`sqrt_refinedRows`), while `K_4` uses the exact cubic bound `6 * lam^3 <= 5 * lam + 2`. On the cube-root interval `[1, 6/5]`, coarse `(2')` first fails for row `(2, 5, 0)` between `1.174` and `1.175`, so the certificate splits at `t = 11/10` and applies `(3)` on `[11/10, 6/5]` (`cube_refinedRows`).

For cap-1 pivots of degree `2` or `3`, an exterior neighbor `w` has residual degree at most `d - 1` by tie-break. That forces `J_u / I_1 <= (1 + lam / (1 + lam)^(d-1))^(-1)` and closes the old worst-case corner. All scalar polynomial inequalities are certified in the Lean kernel by Mobius clearing on rational intervals (`evalPoly_nonneg_of_mobius`, `Certificates.lean`).

## Relation to prior work

Taletskii (`arXiv:2305.01577`, *Sb. Math.* 214(11), 2023) proved the unweighted degree-demand inequality for `k = 1, 2`, and Jalil (2026) treated `k >= 4`. They sit alongside independent-set methods of Kahn, Galvin and Tetali, Zhao, Davies, Jenssen, Perkins and Roberts, and Csikvari.

In `Foundation-0/math0`, pull request #352 proved the unit-weight theorem at `t = 11/9`, identified the `K_4 uplus 2 K_2` cubic necessity `6 * lam^3 <= 5 * lam + 2` and both unit-weight endpoint necessities `11 <= 5 * t^4` and `2 * t^2 <= 3`, established sufficiency up to `lam <= 1.02`, and covered `(1.221912, sqrt(3/2))`. Pull request #354 gave a general-`k` bound yielding `lam <= 0.10` at `k = 3`.

This study closes the entire remaining fugacity gap `[1.02, lam_c]` up to the exact root `6 * lam^3 = 5 * lam + 2` and proves sufficiency across the full closed unit-weight interval `[(11/5)^(1/4), sqrt(3/2)]`. Every step is formally proved in pure `Init` Lean `v4.36.0`, while the `256` scalar Mobius certificates, explicit witnesses, and `336,535`-case finite census are independently replayed in exact rational arithmetic.

## Verification summary and layout

| Component | Path | Verified scope |
| --- | --- | --- |
| Pure `Init` Lean `v4.36.0` library | `lean/TaletskiiFugacity.lean`, `lean/TaletskiiFugacity/*.lean` | `11` modules (`warningAsError = true`), `334` public theorems in `lean/taletskii_axioms_receipt.txt` (`80` zero-axiom, `36` `[propext]`, `218` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`). One 2-line reflective tactic abbreviation `macro "ring_in"` in `OrderedRing.lean` delegates to `ring_sound` and `decide +kernel`. |
| Structural signature & axiom audit | `lean/CheckSignatures.lean` | Structural `eqExprStrict` check of `7` core structures, `77` core definitions, `12` kernel `rfl` locks, and `18` headline theorems, a transitive-closure check confirming zero unpinned library helpers are reachable from the audited statements, `Lean.collectAxioms` over all `1,331` constants in all `11` modules (allowed set `{propext, Quot.sound}` only), and two-way exact-set verification of all `80` zero-axiom theorems over all `334` explicit public theorems. |
| Exact rational Python suite | `python/f0d1_exact_verifier.py`, `python/f0d1_counterfactual_grader.py`, `python/f0d1_fault_suite.py` | `256` repaired Mobius certificates replayed by independent exact Newton interpolation (`0` discrepancies), `336,535` labelled cases through order `5` (`52` orbit representatives plus `9,587` direct cases through order `4`), vendored `11`-file `counterfactual_harness` (`4/4` gates, `23,896` frames, `final_score = 1.000000000000`, read-only verdict check), and `77` planted faults with `77` clean twins across `41` distinct error codes (Aletheia 171 through 175). |
| End-to-end gate runner | `r4.sh`, `SHA256SUMS` | Bidirectional manifest check, symlink ban, comment-and-string-aware Lean token hygiene, `LEAN_NUM_THREADS=1 lake build`, `lake env leanchecker --fresh TaletskiiFugacity`, `lake env lean CheckSignatures.lean`, axiom receipt diff, and 3-mode isolated Python parity (`./python/verify_all.sh`). |

## Authoring provenance

The Lean library and the Python suite were authored independently across model families under `ant-router` (`ROUTE_GREEN`) with zero shared generated code:

| Slice | Authoring model | `ant-router` `task_sha256` (prefix) |
| --- | --- | --- |
| Lean `v4.36.0` library (`lean/TaletskiiFugacity*.lean`) | Claude Code `claude-opus-5-6` (`high`) | `af44f5d763aa56c0` |
| Exact Python verifier, grader & fault suite (`python/`) | Codex `gpt-6.2-sol` (`high`) | `43695caae4ce18a3` |

## Run everything

```sh
./r4.sh
```
