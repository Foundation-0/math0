# Explicit ABC Sharpening, Erdős Closures, and Catalytic Strassen Bridges

This study packages Lean 4.36.0 formalisations built directly on top of the recently released [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) formalisation of the Alpöge et al. proof of the explicit rational ABC conjecture, together with independent kernel verification (`leanchecker`) and structural obstruction notes.

## Results Included

### 1. Sharpened Explicit Rational ABC Bound (`lean/Astra/*.lean`)
Inside the `WittVanishing` / `Vojta.Abc` parameter pipeline (`Range`, `Gluing/{Defs,GluedSystem,Pullback}`, `Main`, `WittVanishingOnLine`, `AuxiliaryPolynomial`, `SlopeOne`, `Rational`), we tighten the explicit constant in `abc_explicit` from

$$\exp\!\left(2^{2^{12n + 89}}\right) \quad\longrightarrow\quad \exp\!\left(2^{2^{\lfloor 23n/2 \rfloor + 84}}\right)$$

under the same hypotheses and radical exponent $1 + \frac{1}{n+1}$, strictly stronger for every $n \ge 0$ (a $2^5 = 32\times$ reduction in the inner tower exponent at $n = 0$, propagating directly to tighten the explicit Fermat threshold from $n > 2^{2^{89}} + 6$ to $n > 2^{2^{84}} + 6$).

Key parameter adjustments:
- `Range`: `2^12 → 3232`, `2^35 → 211815584`, `Q = z^n → z^(32n)`
- `Count` (`AuxiliaryPolynomial`): `j = 2900 → 2868` (`auxiliary2868`)
- `Slope`: `r = 8192(l + 3)`

### 2. Why the Double-Exponential Tower Survives Parameter Tweaks
Auditing `WittVanishing` shows the double exponential is structural rather than accidental. Gluing itself propagates truncation depth linearly; the compounding $m = 2^l$ enters upstream at `SlopeOne` (`m := 2^l`) and `TangentVectors/Parameters` (`jetOrder := 2^logJetOrder`), driven by Gibbs harmonic-sum counting over Witt weights $p^j$, while the vanishing threshold carries an explicit exponential factor $\ell^{2^{21}(m+1)}$. Breaking out of $2^{2^{\Theta(n)}}$ into a single exponential requires swapping both beams at once: additive-depth charts (such as Buium $p$-jets) paired with exponential slope decay $j_l / r_l \le 2^{-l}$.

### 3. Lean 4 Closures of Open Erdős Problems
Using exact `formal-conjectures` statement signatures (both conditional `of_abc` and unconditional via `@Theorems.abc` through `FCBridge.fc_abc`):
- **Erdős #936 (`Erdos936FromAbc.lean`, `Erdos936Unconditional.lean`):** all four parts ($2^n \pm 1$ and $n! \pm 1$ are eventually not powerful / finitely many powerful values), proved conditionally from ABC and unconditionally via `Theorems.abc`.
- **Erdős #977 (`Erdos977FromAbc.lean`, `FCBridge.lean`):** the factorial variant, $n! + 1$ only: the largest prime factor of $n! + 1$ grows faster than any constant multiple of $n$. There is no $n! - 1$ result here. Proved conditionally from ABC, with an unconditional instance through `@Theorems.abc` that is only as strong as that upstream theorem.
- **Erdős #367 (`Erdos367FromAbc.lean`) & Erdős #935 (`Erdos935FromAbc.lean`):** consecutive-block powerful-part upper bounds (including the $2 + o(1)$ main bound on #367 and Pell-lifting / block bounds on #935), built over shared `Wave4ABC`, `Wave4Block`, and `Wave4Factorial` helpers.
- **Erdős #393 (`Erdos393FromAbc.lean`):** conditional on the finite-triples ABC hypothesis `Wave4.FCAbc`, the least width `f n` of an interval whose subset product is `n!` tends to infinity (`erdos_393.variants.luca`), and each fixed width occurs for finitely many `n` (`finite_width_of_abc`).
- **Erdős #364 (`Erdos364FromAbc.lean`):** conditional on `Wave4.FCAbc`, finitely many `n` have `n`, `n+1` and `n+2` all powerful (`erdos_364.variants.finite_of_abc`). This is weaker than the FormalConjectures statement `erdos_364`, which asks that no such `n` exists.
- **Fermat-Catalan and Beal (`FermatCatalanBealFromAbc.lean`):** conditional on `AbcConjecture`, finiteness statements `fermat_catalan_of_abc` and `beal_finite_of_abc`.

Which parts are new: the ABC-conditional proofs of the open #936 variants, #977 `factorial`, #367 `parts.i` and #935 `parts.i`/`parts.iii`. FormalConjectures already records several neighbouring statements as solved with external proofs: #977 `factorial_of_abc`, #935 `parts_i_of_abc` and `parts_iii_of_abc`, #935 `parts.ii`/`ell_two`, #367 `parts.ii`, and #367 `higher_full_parts_abc_two`. The unconditional instances here add no strength beyond the upstream `Theorems.abc` they instantiate.

### 4. Catalytic Strassen Tight-Move Bridge (`SeedCatalytic.lean`, `PQ07TightMoves.lean`)
The `Seed` module in `abc-lean` constructs a non-tree element of the Strassen asymptotic spectrum over $\mathcal{O}_K$ via planar tensor networks and Pratt Shellsort diagonalisation. We isolate the exact boundary behaviour on both sides:
- `PQ07TightMoves.lean`: constructive refinement (`[propext, Quot.sound]`, not even `Classical.choice`) of `StrassenPositivstellensatz.TensorProfile.finite_power_tight_moves` inside `math0`, verified with `leanchecker --fresh`.
- `SeedCatalytic.lean`: `Tensor.tight_catalytic_iff` and `Tensor.catalytic_square_obstruction` within `New.Seed`.

## Reproduction

Pins: Lean `leanprover/lean4:v4.36.0`, Mathlib at commit `fc4f59e` (the v4.36.0 tag commit, also the pin in abc-lean's `lake-manifest.json`), and `lsernau/abc-lean` at commit `6b1a33c`. This study has no lakefile of its own. The modules split into three groups by what they import:

1. Mathlib only: `Erdos936FromAbc`, `Erdos977FromAbc`, `Wave4ABC`, `Wave4Block`, `Wave4Factorial`, `Erdos367FromAbc`, `Erdos935FromAbc`, `Erdos364FromAbc`, `Erdos393FromAbc`, `FermatCatalanBealFromAbc`. Compile each from `lean/` against a Mathlib checkout at `fc4f59e` with `lean/` and the Mathlib build on `LEAN_PATH`, then run `leanchecker` on the module. `Wave4ABC` imports all of Mathlib, so the Mathlib cache for v4.36.0 is the practical route.
2. abc-lean: `Astra/*` (9 modules), `Erdos936Unconditional`, `FCBridge`, `SeedCatalytic`. Build abc-lean at `6b1a33c` first (`lake build Theorems.Abc` is the long step), then compile these modules with the abc-lean build and `lean/` on `LEAN_PATH`. The `Astra` modules shadow upstream names such as `Abc.log_le_of_add_eq`: do not import `Astra.Rational` alongside upstream's `Rational` module in one environment.
3. Sibling study: `PQ07TightMoves` also needs `studies/strassen-positivstellensatz-converse` built and on `LEAN_PATH`.

## Attribution & Scope
The underlying ABC, Riemann, and Erdős–Szemerédi formalisation belongs to Alpöge et al. and [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (Apache-2.0). Our conditional Erdős statements follow the public `google-deepmind/formal-conjectures` signatures (Apache-2.0). All modules listed in [VERIFICATION_RECEIPT.md](VERIFICATION_RECEIPT.md) were independently compiled under Lean 4.36.0 with zero `sorry`/`admit`/`axiom` declarations, checked via `#print axioms`, and replayed through `leanchecker`.
