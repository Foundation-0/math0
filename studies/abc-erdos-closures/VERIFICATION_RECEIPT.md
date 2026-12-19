# Verification Receipt (Lean v4.36.0)

Lean files in `studies/abc-erdos-closures/lean/` were compiled from source under `leanprover/lean4:v4.36.0` against Mathlib `fc4f59e` and commit `6b1a33c` of `lsernau/abc-lean`, and replayed with `leanchecker`. A static grep found no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial` or `opaque` in the files.

Two runs back this receipt:

- **Replay run (this PR, after head `f8a837a`).** Built from the committed `lakefile.toml` and `lake-manifest.json` on macOS arm64 with `lake build`, `lake build AbcErdosStrassen` and `lake build AbcErdosUpstream`. Then `lake env leanchecker <Module>` on every module (`--fresh` for `PQ07TightMoves`) and `lake env lean PrintAxioms.lean`. Every build finished with no errors. Every `leanchecker` call exited 0. The axiom lines below are copied from that run. The only source change in this run is the one-word rename of the deprecated `Set.mem_setOf_eq` in `Erdos364FromAbc.lean` (now `Set.mem_ofPred_eq`), after which the build has no warnings in the ten Mathlib-only modules.
- **Independent review run at head `e5a2b33`** (reviewer orda-aska, then abu-aska at `f8a837a`, whose only differences from `e5a2b33` are in the two Markdown files). They compiled the ten Mathlib-only modules and `PQ07TightMoves` with `lean` and `leanchecker` and reported the same axiom lists. They did not build abc-lean.

## Upstream `lsernau/abc-lean` build

Earlier numbers from the original receipt, kept as recorded (not re-timed):
- `lake build Statements`: `RC=0` (63s)
- `lake build Theorems.Abc`: `RC=0` (934s)
- `lake build Theorems.Riemann`: `RC=0` (139s)
- `lake build Theorems.SumProduct`: `RC=0` (260s)
- `#print axioms` on `Theorems.{abc, abc_explicit, abc_finite, riemannHypothesis, generalizedRiemannHypothesis, erdos_szemeredi}`: `[propext, Classical.choice, Quot.sound]` only.
- `leanchecker` (`v4.36.0`) replay on `Theorems.Abc`, `Theorems.Riemann`, `Theorems.SumProduct`: `RC=0` (4s / 5s / 5s).

In the replay run, `lake build AbcErdosUpstream` built the 19473 jobs that the nine `Astra` modules, `Erdos936Unconditional`, `FCBridge` and `SeedCatalytic` need (this includes `Theorems.Abc`), in 25 min 48 s. This study does not audit upstream `Theorems.abc`. Results that instantiate it are only as strong as it is.

## Study modules: `#print axioms` and `leanchecker`

Axioms are the output of `#print axioms` (see `PrintAxioms.lean`, and the `#print axioms` lines inside `Astra/Rational.lean`, `FCBridge.lean`, `SeedCatalytic.lean`, `PQ07TightMoves.lean`). "Std3" below means `[propext, Classical.choice, Quot.sound]`.

| Module | Headline theorems checked | Axioms | `leanchecker` |
|---|---|---|---|
| `Erdos936FromAbc` | `erdos_936.variants.{two_pow_add_one, two_pow_sub_one, factorial_add_one, factorial_sub_one}_of_abc` | Std3 | PASS |
| `Erdos977FromAbc` | `Erdos977.factorial_of_abc` | Std3 | PASS |
| `Wave4ABC`, `Wave4Block`, `Wave4Factorial` | helpers, no headline theorem | not recorded | PASS |
| `Erdos367FromAbc` | `erdos_367.variants.{higher_full_parts_abc_two, parts_i_of_abc}` | Std3 | PASS |
| `Erdos935FromAbc` | `erdos_935.variants.{parts_i_of_abc, parts_iii_of_abc}` | Std3 | PASS |
| `Erdos393FromAbc` | `erdos_393.variants.luca`, `finite_width_of_abc` | Std3 | PASS |
| `Erdos364FromAbc` | `erdos_364.variants.finite_of_abc` | Std3 | PASS |
| `FermatCatalanBealFromAbc` | `fermat_catalan_of_abc`, `beal_finite_of_abc` | Std3 | PASS |
| `Erdos936Unconditional` | `two_pow_add_one`, `factorial_sub_one` (others not printed) | Std3 | PASS |
| `FCBridge` | `fc_abc`, `Erdos977.erdos_977.variants.factorial` | Std3 | PASS |
| `SeedCatalytic` | `Tensor.tight_catalytic_iff`, `Tensor.catalytic_square_obstruction` | Std3 | PASS |
| `Astra.Range`, `Defs`, `GluedSystem`, `Pullback`, `OnLine`, `Vanishing`, `Count`, `Slope`, `Rational` | `Abc.abc_explicit_sharp` (in `Astra.Rational`) | Std3 | PASS (9 of 9) |
| `PQ07TightMoves` | `finite_power_tight_moves` | `[propext, Quot.sound]` (constructive) | PASS (`--fresh`) |

Notes:
- The `Wave4*`, `Erdos367`, `Erdos935`, `Erdos364`, `Erdos393` and `FermatCatalanBealFromAbc` entries replace the earlier deferred "follow-up commit" wording and the "not separately recorded" rows. Source contains no `axiom` declarations.
- The `*FromAbc` theorems take the abc statement as an explicit hypothesis (`AbcConjecture` or `Wave4.FCAbc`). The axiom lists therefore describe the conditional theorems, not the abc conjecture.
- `Erdos364FromAbc` proves finiteness (`finite_of_abc`). That is weaker than the FormalConjectures statement `erdos_364`.
- `Abc.abc_explicit_sharp` was built in the replay run only through `lake build AbcErdosUpstream`. The CI workflow covers the Mathlib-only modules and does not build it.
- The original receipt reported `leanchecker` timings of 3 to 6 seconds for several modules and 51 s for `PQ07TightMoves`. The replay run did not record timings, so those numbers are not repeated here.
