# ShtukaG2

This Lean package proves 645 theorems across five modules in pure `Init` Lean. The results cover finite wire-price projection and cap saturation, SPD LogDet rigidity with a compact `G2` obstruction, classification of Shtuka conditions over densely ordered Archimedean scales, sharp effective ABC bounds with Hall certificates, and split-`G2` torus Shtuka tomography with an exact minimum query count.

## Modules

| Module | Theorems | Contents |
| --- | --- | --- |
| `ShtukaG2.Tariff` | 49 | Finite wire-price projection on a rational grid. Proves a sharp two-row tariff optimum of `2/5` and a saturation counterexample at an extreme vertex. |
| `ShtukaG2.LogDet` | 154 | SPD LogDet rigidity: the unique minimiser of `tr(A H)` subject to `det(A H) ≥ 1` over SPD `H` is `H = A⁻¹`. The Lorentzian signature obstructs a minimum. The compact Fano `G2` form inside `SO(7)` forces the LogDet rigidity identity. |
| `ShtukaG2.Classification` | 125 | Complete classification of `ShtukaCondition` over densely ordered Archimedean positive scales. Block-parabolic `Ext`-blindness: standard trace functionals cannot distinguish certain extension classes. |
| `ShtukaG2.AbcHall` | 82 | Sharp effective ABC bounds with integer certificates. Proves `optimum 0 = 61` and `sharp 0 = 59`, a two-sided Hall bound including noncoprime cases, and a height tower collapse from `10` to `3`. |
| `ShtukaG2.Tomography` | 235 | Split-`G2` rank-2 torus Shtukas over `Z²`. Computes the `D6` Weyl group action, counts 240 metric-identical 3-forms, and proves the exact minimum of 15 cubic queries needed to separate all forms. |

## Key results

### Tariff (`ShtukaG2.Tariff`)

`optimum` proves that `2/5` is the exact minimum cap for a two-row one-column grid at scale `1/2`: there exists a row configuration achieving `2/5`, and every configuration needs at least `2/5`. `counterexample` produces an extreme vertex that is not a convex combination of distinct polytope points.

### LogDet (`ShtukaG2.LogDet`)

`LogDet_rigidity` proves that for any SPD matrix `A`, the unique solution to the LogDet barrier problem is `H = A⁻¹`. `Lorentzian_obstruction` and `no_min` show that indefinite signature prevents a minimum from existing.

`G2_LogDet_Rigidity` combines the compact `G2` form with the LogDet barrier: the standard prior and star both equal the Gram matrix of the `G2` 3-form, and any deviation strictly increases the trace cost.

### Classification (`ShtukaG2.Classification`)

`shtukaCondition_iff_chain` gives a complete classification: a Shtuka condition holds if and only if the translation function is constant on bands, has prescribed jumps, and forms a chain.

`extension_trace_blind` proves that block-parabolic extensions with matching `A` and `D` blocks are indistinguishable by the standard trace functional. `block_parabolic_unsatisfiable`, `kummer_unsatisfiable`, and `selmer_unsatisfiable` show that certain trace conditions cannot be satisfied.

### AbcHall (`ShtukaG2.AbcHall`)

`zero_price` computes `optimum 0 = 61` and `sharp 0 = 59` by kernel decision. `price_optimal` proves the price function is optimal for all valid inputs. `sharp_minimal` and `sharp_strict` establish that the sharp bound is strictly below the baseline. `hall_step` provides the two-sided Hall bound.

### Tomography (`ShtukaG2.Tomography`)

`minimal` proves that exactly 15 cubic queries are necessary and sufficient to separate all 3-forms: there exists a set of 15 queries that separates, and any separating set needs at least 15. `so_count` counts 240 metric-identical 3-forms under `SO(7)`. `no_factor` and `no_reconstruction` prove that the observed data cannot be factored or reconstructed from fewer queries.

## Build and verify

The modules use Lean 4.37.1 and its `Init` library. The audit reports `propext`, `Quot.sound` and `Classical.choice`. The strict two-axiom check fails because the proofs use standard arithmetic tactics that depend on `Classical.choice` in this toolchain.

```sh
lake build
lake env leanchecker --fresh ShtukaG2.Tariff
lake env leanchecker --fresh ShtukaG2.LogDet
lake env leanchecker --fresh ShtukaG2.Classification
lake env leanchecker --fresh ShtukaG2.AbcHall
lake env leanchecker --fresh ShtukaG2.Tomography
lake env leanchecker --fresh ShtukaG2
lake env lean AxiomAudit.lean
SHTUKA_AUDIT_ALLOW_CHOICE=1 lake env lean AxiomAudit.lean
sha256sum -c --strict SHA256SUMS
```
