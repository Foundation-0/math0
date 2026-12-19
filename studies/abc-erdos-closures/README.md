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
Auditing `WittVanishing` shows the double exponential is structural rather than accidental. Gluing itself propagates truncation depth linearly. The compounding $m = 2^l$ enters upstream at `SlopeOne` (`m := 2^l`) and `TangentVectors/Parameters` (`jetOrder := 2^logJetOrder`), driven by Gibbs harmonic-sum counting over Witt weights $p^j$. The vanishing threshold also carries an explicit exponential factor $\ell^{2^{21}(m+1)}$.

Breaking out of $2^{2^{\Theta(n)}}$ into a single exponential requires swapping both beams at once: additive-depth charts (such as Buium $p$-jets) paired with exponential slope decay $j_l / r_l \le 2^{-l}$.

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

This study is a Lake package (`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`). It pins Lean `leanprover/lean4:v4.36.0`, Mathlib at commit `fc4f59e` (the v4.36.0 tag), and `lsernau/abc-lean` at commit `6b1a33c`. Abc-lean pins the same Mathlib commit. Run everything from this directory. `lake build` fetches the pinned packages and the Mathlib cache on first use.

There are three libraries, split by what the modules import:

| Command | Modules | Cost |
|---|---|---|
| `lake build` (default) | `Erdos936FromAbc`, `Erdos977FromAbc`, `Wave4ABC`, `Wave4Block`, `Wave4Factorial`, `Erdos367FromAbc`, `Erdos935FromAbc`, `Erdos364FromAbc`, `Erdos393FromAbc`, `FermatCatalanBealFromAbc` (Mathlib only) | about 2 minutes with the Mathlib cache |
| `lake build AbcErdosStrassen` | `PQ07TightMoves` (uses the sibling `../strassen-positivstellensatz-converse`, which has no other dependencies) | seconds |
| `lake build AbcErdosUpstream` | the nine `Astra.*` modules, `Erdos936Unconditional`, `FCBridge`, `SeedCatalytic` (need upstream abc-lean, including `Theorems.Abc`) | about 26 minutes on a laptop |

Kernel replay and axiom checks:

```
lake env leanchecker <Module>             # for each module; add --fresh for PQ07TightMoves
lake env lean PrintAxioms.lean            # headline theorems of the Mathlib-only modules
```

`.github/workflows/abc-erdos-closures-ci.yml` runs the first row, `leanchecker` on all ten modules, and the `PrintAxioms.lean` check on every push or pull request that touches this study.

The `Astra` modules are modified copies of upstream files and reuse upstream names such as `Abc.log_le_of_add_eq`. Do not import `Astra.Rational` alongside upstream's `Rational` module in one environment. Nothing in the Lake package does that.

## What is and is not checked

- Every "unconditional" result (`Erdos936Unconditional`, `FCBridge`) is the conditional proof applied to upstream `Theorems.abc` from abc-lean. It is exactly as strong as that theorem. This PR does not change, audit or independently verify `Theorems.abc`. The receipt records that it builds and replays cleanly, nothing more.
- The sharpened constant `Abc.abc_explicit_sharp` (`lean/Astra/Rational.lean`) is checked only by building `AbcErdosUpstream` (about 26 minutes). The CI workflow does not build it. No other theorem in this study uses it.
- The "structural obstruction" notes in section 2 are prose. No Lean or script backs them.

## Attribution & Scope
The underlying ABC, Riemann, and Erdős–Szemerédi formalisation belongs to Alpöge et al. and [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (Apache-2.0). Our conditional Erdős statements follow the public `google-deepmind/formal-conjectures` signatures (Apache-2.0).

All modules listed in [VERIFICATION_RECEIPT.md](VERIFICATION_RECEIPT.md) were compiled under Lean 4.36.0 with no `sorry`, `admit` or `axiom` declarations and replayed through `leanchecker`. The receipt says which headline theorems have a recorded `#print axioms` result.
