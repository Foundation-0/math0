# Connected k = 4 Taletskii Algebraic Reductions in Pure-Init Lean 4

This standalone Lean 4 package (`Lean v4.33.1`, core `Init` only, zero Mathlib dependencies) formalizes the algebraic reductions behind the connected `k = 4` Taletskii inequality. It proves six obstruction and contraction theorems over exact natural numbers, isolating one open stability lemma on 2-edge-connected `{4, 5, 6}`-degree cores other than `K_6`.

## Formalized Theorems (`ConnectedK4Obstructions.lean`, 1,894 lines)

`ConnectedK4Obstructions.lean` proves `78` theorems (`39` public, `39` private), with `28` headline theorems audited by `#print axioms` (`connected_k4_axioms.out`). Every theorem uses `0` `sorry`, `0` custom axioms, `0` `native_decide`, and `0` `decide +kernel` (`8` use no axioms, `6` use `[propext, Quot.sound]`, and `14` use `[propext, Classical.choice, Quot.sound]`).

| Reduction | Headline Lean Theorems | Proven Result |
|---|---|---|
| Unified potential | `connected_k4_reduces_to_phi_le_one`, `connected_k4_strict_of_sub_four` | `4^|V| D_4(G)^2 <= 2^|E| i(G)^2` implies `D_4(G) <= i(G)` at `2|E| <= 4|V|` (strict at `<`). |
| Edge identity | `d4_edge_identity`, `d4_edge_monotone`, `ind_edge_identity` | `D_4(G) = D_4(G - e) + T_u + T_v` (monotone) and `i(G - e) = i(G) + i(G - N[u] - N[v])`. |
| Bridge & pendant `K_6` | `ind_with_lower_bound`, `ind_with_lower_bound_deg_le_3`, `phi_bridge_exact_nat`, `k6_exact_invariants`, `pendant_k6_key_ineq`, `pendant_k6_quad_ineq`, `pendant_k6_algebraic_elimination` | `i(G) <= (2^{deg(v)} + 1) with(G, v)`, exact bridge join, `2*68^2 < 97^2`, eliminating pendant `K_6` at `deg_H(v) <= 3`. |
| All-`M` `K_6 - e` insert | `k6e_cell_weights`, `k6e_all_m_insertion_contraction`, `k6e_insertion_witnesses` | Cell weights `(22,8),(16,6),(11,5)` give `Phi <= (121/128)^M < 1` for every `M >= 1` in any `4`-regular host. |
| All-`M` ring pinch | `ti_k6e_cayley_hamilton`, `td_k6e_cayley_hamilton`, `mat2Trace_ti_eq_trI`, `mat3Trace_td_eq_trD`, `ring_k6e_all_m_phi_lt_one`, `ring_k6_bridge_all_m_phi_lt_one` | `tr(T_D^M)^2 < 8^M tr(T_I^M)^2` for `Ring(M*(K_6 - e))` and `(22^M)^2 < 16^M trI(M)^2` for `Ring(M*K_6)` for all `M >= 2`, with `2048^2 < 8*753^2`. |
| Density, SSSZ & Bethe | `density_wall_phi_lt_one`, `sssz_vertex_weight_neg_outside_456`, `sssz_min_deg_7_phi_lt_one`, `bethe_uniqueness_and_extremal_witnesses` | `|E| >= 4|V|` gives `Phi < 1`; integer SSSZ cutoff kills `delta >= 7`; `T_4` threshold `27/16 > 1` and `H_9 + 2L` (`18/52`, `Phi = 162/169`). |

## Open Scope and Verification

The full connected `k = 4` proof reduces to one open stability lemma: proving `Phi(G) <= 1` on 2-edge-connected graphs `G != K_6` with all degrees in `{4, 5, 6}` (in particular connected `5`-regular graphs other than `K_6`).

- **Lean build and kernel check (`Lean v4.33.1`, `packages = []`, `autoImplicit = false`, `-DwarningAsError=true`):** `lake build ConnectedK4Obstructions` passed in `3.241s` (`0` errors, `0` warnings); `lake env leanchecker --fresh ConnectedK4Obstructions` exited `0` in `44.128s`.

- **Exact Python companion (`verify_connected_k4.py`):** `6/6` positive suites and `6/6` planted-fault checks (`0` bare asserts, `0` floats); three isolated runs (`-I -B`, `-I -O -B`, `-I -B -W error`) gave identical SHA-256 `a16de5e1bd86d0d493430fa3e2a25581345793838b9d1ba6fbb844f8c15643ca`.

- **Reproduction:** Verify checksums with `sha256sum -c SHA256SUMS`, build with `lake build ConnectedK4Obstructions`, and kernel-check with `lake env leanchecker --fresh ConnectedK4Obstructions`.
