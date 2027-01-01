# Lean statement audit: unforced 3D Navier-Stokes breakdown

Source: `openai/math`, commit `a2bbc6fd` (PR #12). Paths are relative to `lean/` in that repository.
Reference text: C. L. Fefferman, *Existence and smoothness of the Navier-Stokes equation*, official CMI PDF including its errata page
(SHA-256 `c1b5f27b1a64705cfaf1afceea513db5deedca8a18ca56ab32e7f86445a06d0c`).

## 1. Verdict

1. **The formal statement is faithful.** No loophole was found in the 11 definitions and 4 theorem statements of `ComparatorChallenges/NavierStokes.lean`. The theorems are slightly *stronger* than the Clay alternatives (C) and (D): zero force, and every ν > 0 separately.

2. **The static source is clean.** 4,425 files and 1,658,494 lines under `OAI/MathematicalPhysics/NavierStokes/` contain 0 `sorry`, 0 `axiom`, 0 `unsafe`, 0 `implemented_by`, 0 `native_decide` and 0 `extern` in code. The 11 code occurrences of `admit` are identifiers, never the tactic.

3. **This is not a kernel check.** Nothing was compiled. No `#print axioms`, Comparator or independent-kernel run was made here. The claim "the four theorems are proved" therefore rests on the publisher's build until somebody replays it.

4. **One deviation, outside the Clay file:** `ComparatorChallenges/NavierStokesVelocity.lean:454` has an extra `sorry` inside a *definition*. It does not touch the Clay theorems (§6).

Evidence labels: **[S]** established by the static script; **[R]** read from the source by hand; **[N]** not checked.

## 2. Clause-by-clause comparison with the Clay text [R]

Line numbers refer to `ComparatorChallenges/NavierStokes.lean`.

| Clay clause | Lean | Line | Finding |
|---|---|---|---|
| (1) momentum equation, x ∈ ℝ³, t ≥ 0 | `derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) = nu • Δ (v · t) x - gradient (p · t) x + f x t` | 187-189 | Exact. The one-sided derivative at t = 0 is the right reading of "t ≥ 0". `fderiv v x (v x)` is (v·∇)v. |
| (2) div u = 0 | `∇⬝ (v · t) x = 0`, trace of `fderiv` | 77, 192 | Exact. |
| (3) u(x,0) = u°(x) | `v x 0 = u₀ x` | 194 | Exact. |
| u° is C^∞, divergence free | `ContDiff ℝ ∞ u₀`, `div_free` | 102-104 | Exact. In current Mathlib `∞` is C^∞; the analytic class is `ω`. |
| (4) decay of all derivatives of u° | `∀ m K, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C/(1+‖x‖)^K` | 120 | Equivalent. The operator norm of the m-th derivative and the maximum over multi-indices of order m bound each other in finite dimension. Real K, including negative K, adds nothing. |
| (5) decay of f in (x,t) | same with `iteratedFDerivWithin … (univ ×ˢ Ici 0)` and `(1+‖x‖+t)^K` | 155-156 | Equivalent. Joint derivatives cover all ∂ₓ^α ∂ₜ^m. |
| (6) p, u ∈ C^∞(ℝ³ × [0,∞)) | `ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0)`, same for p | 197-200 | Correct up to the boundary t = 0. |
| (7) ∫|u|² dx < C for all t ≥ 0 | `MemLp (‖v · t‖) 2` and `∃ E, ∀ t ≥ 0, ∫ ‖v x t‖^2 < E` | 215-218 | Equivalent; see §3.2. |
| (8) u°, f periodic | `IsOnePeriodic u₀`, `∀ t ≥ 0, IsOnePeriodic (f · t)` | 86, 132, 167 | Exact. |
| (9) decay of f in t | `C/(1+t)^K` | 169-170 | Equivalent. |
| (10) u periodic | `isOnePeriodic_velocity` | 232 | Exact. |
| Erratum: p(x+e_j,t) = p(x,t) | `isOnePeriodic_pressure` | 234 | **Included.** This matters: see §3.3. |
| (11) p, u ∈ C^∞ | inherited from the common structure | 230 | Exact. |
| Other erratum (sign of p·div θ) | not needed | - | It concerns the weak formulation, which the problem statement (A)-(D) does not use. |

### The four theorems

| Clay | Lean theorem | Content |
|---|---|---|
| ¬(A) | `not_navier_stokes_existence_and_smoothness_R3` | ∀ ν > 0: ¬(∀ admissible u₀, ∃ v p, solution with `f := 0`) |
| ¬(B) | `not_navier_stokes_existence_and_smoothness_periodic` | the same on ℝ³/ℤ³ |
| (C) | `navier_stokes_breakdown_R3` | ∀ ν > 0 ∃ u₀, f admissible with no solution |
| (D) | `navier_stokes_breakdown_periodic` | the same on ℝ³/ℤ³ |

CMI asks for a proof of **one** of (A)-(D). The claim is that (C) and (D) hold and (A) and (B) fail. The first two theorems are the strong ones: (C) and (D) follow by taking f = 0, for which (5) and (9) hold with C = 0. The reverse implication is false in general, so listing the unforced negations separately is informative.

**Quantifier over ν.** Fefferman fixes ν > 0 as a given of the problem. "For each ν > 0, not (A)" is stronger than "not (for all ν > 0, (A))". No viscosity is hidden or normalised in the statement.

## 3. Attempts to find a loophole [R]

**3.1 Junk values.** In Lean `fderiv`, `gradient`, `Δ` and `derivWithin` return 0 where the derivative does not exist. A definition of "solution" that is too *weak* does no harm to a non-existence theorem, but one that is too *strong* would.

Here the smoothness fields hold on `univ ×ˢ Ici 0`, so at every t ≥ 0 the spatial slices and the time slice are smooth, every operator takes its true value, and the structure is exactly the classical notion.

**3.2 Bochner integral.** `∫ ‖v‖²` is 0 for a non-integrable integrand, so the bound alone would admit infinite-energy fields. That would make non-existence *harder*, not easier. `MemLp` removes the ambiguity. The two fields together say exactly (7). No clause demands more than Clay does: no decay of derivatives of v, no decay of p, no uniform gradient bound.

**3.3 Pressure.**

- On ℝ³ no condition is imposed on p at infinity. This agrees with Clay and leaves candidates such as p + c(t), so the proof must exclude an arbitrary pressure. The uniqueness lemma `SolvesClassically.unique` and `ClassicalBreakdown/Pressure.lean` address this point.

- On the torus, without the erratum, a linear pressure p = −c'(t)·x + … yields accelerating frames and non-unique velocities. The Lean statement uses the corrected version. For non-existence, the periodic pressure is an *additional* demand on solutions, but it is the official one.

**3.4 Domain of functions.** `v : ℝ³ → ℝ → ℝ³` is total and unconstrained for t < 0. Every clause is restricted to t ≥ 0, so negative times are irrelevant.

**3.5 Vacuity.** The hypothesis `nu > 0` is satisfiable. `InitialVelocityConditionDecay` and `…Periodic` are satisfied by u₀ = 0, for which v = 0, p = 0 is a solution. So the predicates are not contradictory, and ¬∀ is not vacuous.

**3.6 Dimension and norm.** The generic `n` is instantiated at 3 through `EuclideanSpace ℝ (Fin 3)`, whose norm is Euclidean.

**3.7 What is *not* asserted.** The four theorems say that no global smooth finite-energy solution exists for some datum. They do not mention blowup rate, open sets of data or compact support. Those are in `StableFirstSingularities`, exposed by a separate challenge (§5).

## 4. Static census [S]

`python3 -I -B audit_ns_lean_static.py --repo-root LEAN_ROOT [--closure-root DIR]` strips nested comments, strings and character literals before counting. It was also tried on 9 adversarial snippets (nested comments, unbalanced quotes in doc-strings, tokens inside strings); all 9 were classified correctly.

| Quantity | Value |
|---|---|
| Files / lines / bytes | 4,425 / 1,658,494 / 67,394,581 |
| `sorry`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `extern` (code) | 0, 0, 0, 0, 0, 0 |
| `admit` (code / raw) | 11 / 46: six declarations, fields or lemmas *named* `admit`, and their uses |
| `sorryAx`, `ofReduceBool`, `trustCompiler`, `addDecl*`, `lcProof`, `bv_decide`, `debug.*` options | 0 |
| `opaque` | 7, each with a value |
| `partial`, `elab`, `elab_rules`, `macro`, `macro_rules`, `syntax`, `initialize` | 11, 16, 2, 91, 2, 6, 3 |
| `modifyEnv` | 1, whose only effect is `addAlias` (`Singularities/Assembly/Assemble.lean:226`) |

**Import closure of the four Clay theorems.** 3,237 of the 4,425 files (1,434,669 lines) are reached. By layer: HarmonicTransfer 1,092; PressureFeedback 1,013; StableCascade 531; VorticityPreparation 526; Singularities 17; Periodization 15; BoundedMild 14; Millennium 10; the remainder 19.

- `ViscosityControl` is absent. `ReturningProfiles` contributes one auxiliary module, `Locking.Engine`. **Paper V is not on the path to the Clay theorems.**

- **Staging gap.** 460 imported `OAI.*` modules lie outside the staged checkout. An audit of the staged tree alone is incomplete. The full external closure (505 modules, 185,461 lines) was fetched from the same commit into a temporary directory and scanned: again 0 for every forbidden token.

- The only import roots besides `OAI` are Mathlib and core Lean. Toolchain: `leanprover/lean4:v4.34.1`.

**`NavierStokes.json`.** Four theorem names; permitted axioms `propext`, `Quot.sound`, `Classical.choice`; `enable_nanoda: true`. The 4 statements and 11 definition bodies are textually identical between challenge and solution, after unfolding the local notation `∇⬝`. Textual identity is not elaborated identity; Comparator checks the latter. **[N]**

## 5. Proof entry points [R]

```
Millennium.not_…_R3
  <- Millennium/WholeSpace
  <- ClassicalBreakdown.unforced_breakdown : UnforcedBreakdown          (no hypotheses)
  <- ClassicalBreakdown.proof  [StableCascade.StableSingularityTheorem]  + classical uniqueness
  <- StableCascade.mainAPI     [StableCascade.Construction]
  <- Singularities/Assembly/Solo : 194 `realize_step`, `realize_goal`, `realize_link`
  <- VorticityPreparation, HarmonicTransfer, PressureFeedback layers

Millennium.not_…_periodic
  <- Periodization.blowup_on_large_tori  (all L with 4R <= L)
  <- rescaling u0(x) = L a(Lx) to the unit torus, at the same viscosity
```

- **VorticityPreparation** (Paper I): `WholeSpace.prepare_vorticity` states the 15-dimensional control space, the retraced flow, the finite-rank seed and uniformity over ν ∈ [a,b].

- **HarmonicTransfer** (Paper II) supplies emission and two-way transfer.

- **PressureFeedback** (Paper III): `feedback_under_preparation : PreparedResults` and `cancellation_and_local_control : ExperimentResults`.

- **StableCascade** (Paper IV): `StableFirstSingularities`, wrapped by the class `StableSingularityTheorem`.

- **ReturningProfiles, ViscosityControl** (Paper V): `stable_returning_profiles` and others, consumers of the cascade.

**Classes used as hypotheses.** About 2,000 `class` declarations carry *propositions* as typeclass arguments. Under this style a theorem can look unconditional while depending on an instance nobody built.

This was checked for the Clay chain: `StableSingularityTheorem`, `Construction` and `KernelTheory` are each produced by a `realize_*` command; these commands only elaborate ordinary `def`, `theorem` and `instance` commands, which the kernel checks; `unforced_breakdown` takes no hypothesis. The remaining instances were not traced one by one. **[N]**

**"Eventually" statements.** Steps hold for all sufficiently separated parameters, `∀ᶠ p in separated`, which would be vacuous if the filter were trivial. The source proves `NeBot separated` and `DyadicScale.exists_scale`.

## 6. Deviations, subtleties, limits

1. **Extra `sorry` in a challenge definition.** `NavierStokesVelocity.lean:454` is `w.liftOn word (by sorry)`, a well-definedness proof inside a definition. The file has 2 sorries for 1 listed theorem. Because the hole is a proof of a proposition, proof irrelevance makes it harmless *provided the proposition is true*, and Comparator must match the definitions.

The file concerns forced flows and velocity detection. It is caught by the `NavierStokes*` name pattern but belongs to another family, as does `NavierStokesAlternating`.

2. **Declared solution module.** `prescribe_first_singularities_holder` lives in `WholeSpace/JointFirstSingularities`, not in the module declared by its configuration, which imports it. This is legitimate.

3. **Independent kernel.** Among the Navier-Stokes and Euler configurations only `NavierStokes.json` sets `enable_nanoda: true`.

4. **The periodic result is in Lean only.** Paper IV derives (C), hence ¬(A). It claims nothing about (B) or (D), and a text search finds Fefferman's statements in none of the other four papers. There is no accompanying prose proof of the torus theorems, so a human reader must study `Periodization/`.

5. **Lean and paper hypotheses can differ.** `prepare_at_common_time` assumes `3 ≤ k`, whereas Theorem 1.1 of Paper V assumes k ≥ 4. The Lean statement is the stronger one. Agreement of the non-Clay challenge statements with the papers was only sampled. **[N]**

6. **Reviewability.** Internal names are metaphorical (`Planchet`, `Glass`, `FuseFeed`), and 1.43 million lines lie below four short theorems. Trust comes from the kernel, not from human reading.

7. **Publisher's caveat.** The repository describes its contents as raw research data and warns that unformalised results may contain errors.

8. **Provenance.** The challenge adapts the *Formal Conjectures* statement. Its header records that the file was modified, and explains the change: (A) and (B) are negated for each ν.

**To close the remaining gap:** build at the pinned toolchain, run Comparator on `NavierStokes.json` with the second kernel enabled, and confirm that `#print axioms` returns at most the three permitted axioms.
