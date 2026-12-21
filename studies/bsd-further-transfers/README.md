# What the weak BSD reduction gives math0

[bsd-further](https://github.com/1337isnot1337/bsd-further) is a project to shorten OpenAI's Lean proof of the weak
Birch and Swinnerton-Dyer conjecture over ℚ (weak BSD: the order of vanishing of an elliptic curve's L-function at
1 equals the rank of its rational points). This study looked through that repository at commit `1446e4a` for work
math0 can use. It found five things. Three are checked by a machine here, one is a list of leads, and one records what does not
transfer.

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
- **Modularity in the pinned wording.** bsd-further proves that every elliptic curve over ℚ has a weight-two cusp
  form matching its Euler factor at every prime (`RankCircuits.LT.modularity`). The pinned
  `ModularityConjecture.modularity_conjecture` instead counts solutions of the given equation modulo `p`. Getting
  from one to the other needs a comparison at primes of good reduction, and a change of level at primes where the
  given equation is not minimal. The second step appears to need oldforms, which bsd-further does not have. It
  was not attempted.

Importing bsd-further into `lean/` is also not possible today. It needs Lean 4.34.1 and a later Mathlib than
math0's Lean 4.33.1 pin, which is why findings 1 and 2 are separate packages.

## Run it again

```sh
python3 scripts/test_lean_closure.py
python3 scripts/lean_closure.py --allow Mathlib,FormalConjectures,Lean,Std,Init,Batteries --tracked Math0

cd studies/bsd-further-transfers/bridge
lake exe cache get && lake build && lake env leanchecker -v WeakBSDBridge

cd ../hasse-weil
lake exe cache get && lake build HasseWeilRat && lake env lean Check.lean
```

The first two commands need only Python and git. The last line clones bsd-further and builds 1,405 modules.

## Sources and credit

- OpenAI and the original contributors wrote the proof of weak BSD
  ([OpenAI Math, result 386](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/docs/386.md)).
- Cinna Davis and contributors wrote the reductions in bsd-further. The import counter and the endpoint check
  pattern used here come from its `checks/` and `scripts/` directories. Both projects are under Apache 2.0.
- The statements are from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at the
  commit math0 pins.
- The fork read for this study was at `1446e4a`. Upstream has since added notes toward strong BSD, which this study
  did not read.
