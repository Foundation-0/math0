# What the weak BSD reduction gives math0

[bsd-further](https://github.com/1337isnot1337/bsd-further) is a project to shorten OpenAI's Lean proof of the weak
Birch and Swinnerton-Dyer conjecture over ℚ (weak BSD: the order of vanishing of an elliptic curve's L-function at
1 equals the rank of its rational points). This study looked through that repository at commit `1446e4a` for work
math0 can use. It found five things. Three are checked by a machine here, one is a list of leads, and one records what does not
transfer. A follow-up proves the signed Hasse–Weil functional equation, analytic parity, width-one modularity and an obstruction to the formal modularity statement.

**Status.** An AI coding agent did this work on 20 December 2026. No person has reviewed it. bsd-further's own notes
say that nobody has yet built its full proof from start to finish, and nothing here changes that.

| # | Finding | Status |
|---|---|---|
| 1 | math0 pins an older wording of weak BSD over ℚ than the one OpenAI proved. [`bridge/`](bridge/WeakBSDBridge.lean) proves the newer wording implies the pinned one. | Checked by Lean against math0's pins |
| 2 | The pinned upstream lists the Hasse–Weil conjecture over ℚ as solved, with no proof. [`hasse-weil/`](hasse-weil/HasseWeilRat.lean) proves it from 1,405 of bsd-further's 14,016 modules. | Checked by Lean; those 1,405 modules were built from scratch |
| 3 | bsd-further's import counter, ported as [`scripts/lean_closure.py`](../../scripts/lean_closure.py), now fails math0's CI if a tracked Lean file is never built. | In CI, with tests |
| 4 | Two open statements in the pinned upstream had weak BSD as their only unproved input. | Lead |
| 5 | Three things that looked promising do not transfer. | Recorded below |

## 1. Two wordings of weak BSD over ℚ

math0 checks its results against google-deepmind/formal-conjectures at commit `c77fdd4`. At that commit, weak BSD
over ℚ is `BSD.weak_birch_swinnerton_dyer_conjecture_rat`, labelled "research open". It says: take a curve whose
group of points is finitely generated. Then every meromorphic continuation of its L-series has order equal to the
free rank at `s = 1`. (A meromorphic continuation is a function on the whole complex plane, analytic except at
isolated poles, that agrees with the series where the series converges.)

Upstream later rewrote the statement as `WeierstrassCurve.Affine.Rat.weakBSD`. It says: some meromorphic
continuation exists, and its order at `s = 1` is `Module.finrank ℤ E.Point`. This is the statement in the
comparator challenge of OpenAI Math result 386, and the one bsd-further is working on.

`bridge/WeakBSDBridge.lean` proves three things with no assumption about either project.

- `weak_rat_of_existsForm`: the newer wording implies the pinned one.
- `existsForm_of_weak_rat`: the pinned wording implies the newer one, given that a continuation exists (Hasse–Weil
  over ℚ) and that the group of points is finitely generated (Mordell–Weil over ℚ).
- `freeRank_eq_finrank`: for a finitely generated abelian group, Mathlib's `AddCommGroup.freeRank` equals
  `Module.finrank ℤ`. Mathlib `v4.33.1` has no lemma for this, and the two wordings measure rank differently.

So a checked proof of the newer wording would settle the statement math0 pins. The bridge contains no such proof.
The newer wording is a hypothesis in it.

**How it is checked.** The package uses the same Lean, Mathlib and formal-conjectures commits as `lean/`, and CI
fails if they drift apart. The file ends with a check that `weak_rat_of_existsForm` has exactly the type
`ExistsForm → (type of the pinned theorem)` and that its four main theorems use only the axioms `propext`,
`Classical.choice` and `Quot.sound`. Swapping in the wrong theorem, or adding an axiom, makes the check fail; both
were tried. `leanchecker` replays the module through the kernel.

**What is not checked.** Both wordings read the L-series from Mathlib's `WeierstrassCurve.LSeries`. The bridge is
built on Mathlib `v4.33.1` and bsd-further on Mathlib `d13f23b`. The file that defines the L-series,
`Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean`, is byte-for-byte the same at both commits. The files it
imports changed between the two. This study did not compare every definition under it.

## 2. The Hasse–Weil conjecture over ℚ

The pinned upstream states `HasseWeil.exists_hasAnalyticContinuation_rat`: the L-series of an elliptic curve over ℚ
extends to a function analytic on the whole complex plane. Its label is "research solved". Its proof is `sorry`,
and upstream links no formal proof, at the pin or at its head on 20 December 2026.

The proof of weak BSD obtains this on the way, in its first three steps. Modularity gives a weight-two cusp form.
A Mellin transform continues that form's L-function to the plane. A comparison of Euler factors shows that
L-function is Mathlib's `E.LSeries`. `hasse-weil/HasseWeilRat.lean` runs those three steps and stops.

| Imports reached from | Modules | Lines |
|---|---:|---:|
| the full weak BSD theorem | 14,016 | 1,925,837 |
| `HasseWeilRat` | 1,405 | 188,376 |

That is a tenth of the proof. It is small enough to build on one ordinary machine.

**How it is checked.** In a checkout of bsd-further at `1446e4a`, with Lean 4.34.1 and Mathlib's prebuilt cache,
`lake build` compiled all 1,405 modules from scratch in about 20 minutes on four cores. There were no errors and no
`sorry` warnings. The theorem then compiled on top of those outputs. [`Check.lean`](hasse-weil/Check.lean) restates
the theorem with Mathlib terms only and reports the axioms `propext`, `Classical.choice` and `Quot.sound`. CI clones
the pinned commit, confirms the count of 1,405 modules, and repeats the build.

**What is not checked.** The 1,405 modules were elaborated and accepted by the Lean kernel once. `leanchecker` was
run on the final module only. The statement here is the pinned one with its definition unfolded, typed again by
hand; it cannot be compared by machine with the pinned upstream, because the two use different Mathlib commits. It
is therefore not in math0's catalogue. One lemma, `atlas_tune`, is copied from bsd-further, where it is private.

### 2a. The Hasse–Weil functional equation

[`HasseWeilFE.lean`](hasse-weil/HasseWeilFE.lean) uses 1,378 modules from the same 1,405-module dependency
closure. For every elliptic curve over ℚ, `Math0.HasseWeilFE.functionalEquation` proves the existence of a
positive level `N`, a sign `w = ±1` and an entire function `L` agreeing with Mathlib's `E.LSeries` on
`Re(s) > 3/2`, such that `Lambda N L (2 - s) = w * Lambda N L s` for every complex `s`.
The proof uses bsd-further's closed modularity theorem and the Mellin transform of the resulting cusp form.
The completed function `Lambda` is defined by the punctured limit of the product
`(√N / (2π))^s Γ(s) L(s)`. This supplies the removable value at each Gamma pole.

`certified` gives a single witness with `N > 1`, the entire completion, absolute convergence on that
half-plane, the Gamma product formula away from poles, the bound `1/3 ≤ ‖L 4‖` and `Lambda N L 4 ≠ 0`.
`Realized.support` identifies the primes dividing `N` exactly with the primes of bad reduction of `E`,
including 2 and 3. The exact arithmetic conductor, including the exponents at additive primes, is left open.
`raw_impossible` shows that a reflection formula using the literal product with Lean's totalized `Complex.Gamma`
fails at −2 and 4. `widthOneLaws` proves all four normalized eigenform coefficient laws with `qExpansion 1`.

### 2b. The formal modularity statement

[`ModularityObstruction.lean`](hasse-weil/ModularityObstruction.lean) reproduces the definitions from
[formal-conjectures at `e688457d92e4b8e29c5b1d9929df72c01d00191a`](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/Wikipedia/ModularityConjecture.lean).
The source file is byte-for-byte identical at math0's pin `c77fdd446d23539302aa73bcfae4a9fa962b8382`.
The proof uses these definitions with the Mathlib revision of the Hasse–Weil package.

That formulation defines the Fourier coefficients at level `N` via `qExpansion N`. The cusp at infinity
of `Gamma0 N` has width one. Expanding with period `N` inserts zeros at indices that are not multiples of
`N`, so the first coefficient is zero for `N > 1`. At `N = 1`, the space of weight-two cusp forms is zero.
`ModularityConjecture.refute` therefore proves the negation of `modularityConjecture E` for every rational
elliptic curve. The classical modularity theorem uses the width-one coefficients.

A second issue concerns the raw `ap` from reduction of the supplied rational equation. The file proves that
it agrees with the usual point-count trace when that reduction is smooth and gives explicit rational
rescalings of the curve of discriminant 37 for which `ap` changes at the good primes 2 and 3.

### 2c. Analytic parity

[`HasseWeilParity.lean`](hasse-weil/HasseWeilParity.lean) proves that the completed and uncompleted
L-functions have the same analytic order at `s = 1`. The bound at 4 ensures the order is finite.
`Math0.HasseWeilParity.analyticParity` shows that the sign of the functional equation is
`(-1)^r`, where `r` is that analytic order, using the same level, sign and continuation as the
functional equation. `rootNumber_neg_one_vanishes` shows that sign −1 forces both central
values to vanish. These results concern analytic order.

### 2d. Width-one modularity over ℚ

[`ModularityRat.lean`](hasse-weil/ModularityRat.lean) defines `WeierstrassCurve.eulerAp` from the
negative linear coefficient of the minimal local Euler polynomial at each prime. It proves invariance
under rational Weierstrass coordinate changes and, in `eulerAp_of_goodReduction`, the usual trace
formula `p + 1 - #E(𝔽ₚ)` using the reduced minimal model and counting the point at infinity.

`Math0.ModularityRat.modularity_rat` supplies a normalized weight-two eigenform using the width-one
coefficients and the corrected prime traces. `modularity_rat_all` identifies every Fourier coefficient
with Mathlib's `E.LFunction`, recovers the local Euler polynomials at all primes, and identifies the
primes dividing the level with the bad primes of the curve. Equality with the arithmetic conductor
remains open here.

[`CheckFE.lean`](hasse-weil/CheckFE.lean) checks the seven headline declarations and enforces the
exact axiom set `propext`, `Classical.choice` and `Quot.sound` for the principal and auxiliary
theorems. CI builds all seven follow-up theorem modules and CheckFE, runs the axiom checks and replays each module
through the kernel.

### 2e. Zeros, real axis and conditional rank parity

The [Hasse–Weil package README](hasse-weil/README.md) records three further modules now present on this branch: `HasseWeilZeros.lean` (nonvanishing outside the closed strip and trivial zeros), `HasseWeilRealAxis.lean` (symmetries, sign and bounded-height finiteness) and `HasseWeilGlobalParity.lean`. The last gives rank parity conditional on `WeakBSDEndpoint E`, with additional hypotheses on the rank and finite-points versions. These complement the analytic parity theorem rather than proving weak BSD or GRH. CheckFE checks 66 declarations in the combined follow-up package.

## 3. A check that every tracked Lean file is built

bsd-further counts its proof with a script that follows imports from the theorem. Its pull request check also
compares the files reached with the files git tracks, and fails on a file nothing imports.

math0 had the same gap. `scripts/verify.sh` builds what `lean/Math0.lean` imports. A proof file that is added but
never imported is not built, so its audit never runs. The catalogue count catches this for a catalogued result. For
any other file, the weekly kernel replay is the only check that lists files without following imports.

`scripts/lean_closure.py` is a port of that script in Python, so it needs no Lean toolchain. The first shard of the
Lean workflow now runs it before installing Lean. It fails if a tracked file under `lean/Math0` is unreachable, if
an imported file is untracked, or if a result imports anything outside Mathlib, formal-conjectures and Lean's own
libraries. Today all 266 modules (80,191 lines) pass.

The port reads import headers with a regular expression where the original uses Lean's parser. On bsd-further at
`1446e4a` it reports the same 14,016 modules, 1,925,837 lines and 73,680,086 bytes as the original.

## 4. Open statements that depended only on weak BSD

These are leads. Each still needs a large formal proof that nobody has written.

- **Tunnell's criterion for congruent numbers.** `CongruentNumber.Tunnell_odd_converse` and
  `Tunnell_even_converse` are labelled "research open" at the pin, with the note "assuming BSD". Tunnell's
  argument shows unconditionally that the counting condition forces `L(E_n, 1) = 0`. Weak BSD over ℚ then gives a
  point of infinite order, so `n` is congruent. What remains is Tunnell's theorem itself, which rests on
  Waldspurger's formula. The pinned upstream also leaves the unconditional direction unproved.
- **Goldfeld's conjecture.** `EllipticCurveRank.goldfeld_conjecture` says half the quadratic twists of a curve have
  rank 0 and half have rank 1. Its upstream docstring records that Corollary 1.2 of Smith's 2025 paper derives it
  from BSD for the twists. What remains is Smith's theorem.

The pinned upstream also has statements that say a record curve has rank exactly 28, 29, 30 or 31. Their docstrings
say these depend on the generalized Riemann hypothesis, so weak BSD alone does not reach them.

## 5. What does not transfer

- **Deleting unused lemmas.** bsd-further removed several thousand lemmas whose names appear only where they are
  declared. The same scan of `lean/Math0` finds 78 such lemmas out of 4,363. Most are sanity checks inside frozen
  statement files, kept on purpose. Nothing was removed.
- **Sato–Tate.** The pinned upstream states the Sato–Tate conjecture as solved and unproved. bsd-further proves an
  equidistribution statement of its own (`HaarTraces`) and uses it to find two primes with prescribed trace
  angles. It is not Sato–Tate and does not give it.
- **Modularity in the pinned wording.** The obstruction in Section 2b rules out this proposition. Section 2d proves a corrected
  statement using the width-one coefficients and the minimal local Euler factors.

Importing bsd-further into `lean/` is also not possible today. It needs Lean 4.34.1 and a later Mathlib than
math0's Lean 4.33.1 pin, which is why findings 1 and 2 are separate packages.

## Run it again

```sh
python3 scripts/test_lean_closure.py
python3 scripts/lean_closure.py --allow Mathlib,FormalConjectures,Lean,Std,Init,Batteries --tracked Math0

cd studies/bsd-further-transfers/bridge
lake exe cache get && lake build && lake env leanchecker -v WeakBSDBridge

cd ../hasse-weil
lake exe cache get && lake build && lake env lean Check.lean
lake env lean CheckFE.lean
lake env leanchecker -v HasseWeilFE
lake env leanchecker -v ModularityObstruction
lake env leanchecker -v HasseWeilParity
lake env leanchecker -v ModularityRat
lake env leanchecker -v HasseWeilZeros
lake env leanchecker -v HasseWeilRealAxis
lake env leanchecker -v HasseWeilGlobalParity
lake env leanchecker -v CheckFE
```

The first two commands need only Python and git. The Hasse–Weil package build clones bsd-further and builds the 1,405-module closure and all seven follow-up theorem modules and CheckFE.

## Sources and credit

- OpenAI and the original contributors wrote the proof of weak BSD
  ([OpenAI Math, result 386](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/docs/386.md)).
- Cinna Davis and contributors wrote the reductions in bsd-further. The import counter and the endpoint check
  pattern used here come from its `checks/` and `scripts/` directories. Both projects are under Apache 2.0.
- The statements are from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at the
  commit math0 pins.
- The fork read for this study was at `1446e4a`. Upstream has since added notes toward strong BSD, which this study
  did not read.
