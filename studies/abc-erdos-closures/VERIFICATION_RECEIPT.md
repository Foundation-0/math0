# Independent Verification Receipt (Lean v4.36.0)

All Lean files in `studies/abc-erdos-closures/lean/` were compiled from source under `leanprover/lean4:v4.36.0` against commit `6b1a33c` of `lsernau/abc-lean` (plus `studies/strassen-positivstellensatz-converse` for `PQ07TightMoves.lean`), inspected for zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`, checked with `#print axioms`, and verified via `leanchecker`.

## Upstream `lsernau/abc-lean` Independent Build & Kernel Replay
- `lake build Statements`: `RC=0` (63s)
- `lake build Theorems.Abc`: `RC=0` (934s)
- `lake build Theorems.Riemann`: `RC=0` (139s)
- `lake build Theorems.SumProduct`: `RC=0` (260s)
- `#print axioms` on `Theorems.{abc, abc_explicit, abc_finite, riemannHypothesis, generalizedRiemannHypothesis, erdos_szemeredi}`: `[propext, Classical.choice, Quot.sound]` only.
- `leanchecker` (`v4.36.0`) replay on `Theorems.Abc`, `Theorems.Riemann`, `Theorems.SumProduct`: `RC=0` (4s / 5s / 5s).

## Study Modules — `leanchecker` (`v4.36.0`) & `#print axioms`

| Module | Axioms | `leanchecker` (`v4.36.0`) |
|---|---|---|
| `PQ07TightMoves` | `[propext, Quot.sound]` (constructive) | `PASS (--fresh, 51s)` |
| `Erdos936FromAbc` | `[propext, Classical.choice, Quot.sound]` | `PASS (3s)` (also verified on Lean `v4.34.1`) |
| `Erdos936Unconditional` | `[propext, Classical.choice, Quot.sound]` | `PASS (4s)` |
| `Erdos977FromAbc` | `[propext, Classical.choice, Quot.sound]` | `PASS (3s)` |
| `FCBridge` | `[propext, Classical.choice, Quot.sound]` | `PASS (5s)` |
| `SeedCatalytic` | `[propext, Classical.choice, Quot.sound]` | `PASS (4s)` |
| `Astra.Range` .. `Astra.Rational` (9 modules) | `[propext, Classical.choice, Quot.sound]` | `PASS (9/9, 4–6s each)` |
| `Wave4ABC`, `Wave4Block`, `Wave4Factorial`, `Erdos367FromAbc`, `Erdos935FromAbc` | `[propext, Classical.choice, Quot.sound]` on the #367/#935 headline theorems | `PASS` |
| `Erdos393FromAbc` | No axiom declarations in source; headline `#print axioms` not separately recorded | `PASS` |
| `Erdos364FromAbc` | No axiom declarations in source; headline `#print axioms` not separately recorded | `PASS` |
| `FermatCatalanBealFromAbc` | No axiom declarations in source; headline `#print axioms` not separately recorded | `PASS` |

The `Wave4*`/`Erdos367`/`Erdos935` row and the three rows below it were replayed from source on Mathlib v4.36.0 (`fc4f59e`) with `lean` and `leanchecker`, replacing the earlier deferred entry. `Erdos364FromAbc.lean` compiles with one deprecation warning for `Set.mem_setOf_eq` at line 51.
