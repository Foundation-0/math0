# Formal Conjectures after the proofs: a reconciliation

Formal Conjectures at commit `836bc68` marks 1,387 number-theory statements as
open. Many of those labels are stale: the proof exists in the release, in this
repository, or as two formal halves in different libraries. This file sorts
the ones I found into four groups: already closed somewhere else, one step
left, short new arguments, and look-alikes that are not unlocked.

How the list was made: two keyword passes over the open AMS-11 statements
(about 200 hits), each hit read by me against the theorem files of
`lsernau/abc-lean` at `6b1a33c`, the list of bridges on the release's
verification page (as recorded in `LEDGER.md`, a `source_claim`), and this
repository's default branch at `7e3f336`. It is not a complete triage.
Statements that match none of the keywords were not read.

A correction, recorded because it is the failure this study warns about. The
first draft of this file presented the abc bridge and the Erdős 936 arguments
as new work to do. Both were already done: the bridge is on the release's list
and in `studies/abc-erdos-closures/lean/FCBridge.lean`, and Erdős 936 is in
`Erdos936Unconditional.lean` in the same study, which was merged while this
study was being written. My own ledger listed both. The table below is the
version checked against the ledger and the default branch.

## A. Marked open in Formal Conjectures, already closed elsewhere

| Statement | Where the proof is | Relative to |
|---|---|---|
| `ABC.abc` and its two variants | release bridge; `abc-erdos-closures/lean/FCBridge.lean` (`fc_abc`, main statement) | `Theorems.abc_finite` |
| `erdos_936.variants.*` (four: `2^n ± 1`, `n! ± 1` powerful finitely often) | `abc-erdos-closures/lean/Erdos936Unconditional.lean` | `Theorems.abc` |
| `erdos_977.variants.factorial` (`P(n! + 1)/n → ∞`) | release bridge; `FCBridge.lean` | `Theorems.abc` |
| `erdos_393` (`f(n) → ∞`) | release bridge; conditional form in `Erdos393FromAbc.lean` | abc |
| `erdos_935.parts.i`, `erdos_367.parts.i` | release bridges; conditional forms in `Erdos935FromAbc.lean`, `Erdos367FromAbc.lean` | abc |
| `FermatCatalanConjecture.fermat_catalan`, Darmon–Granville, parts of Beal | release bridges; `Theorems.fermat_catalan` | abc |
| `ERH.extended_riemann_hypothesis` | release bridge | `Theorems.extendedRiemannHypothesis` |
| `Buchi.buchi_problem`, negation of `erdos_ulam_problem`, parts of Goormaghtigh, `erdos_672`, `erdos_978`, `erdos_366`, `erdos_398`; `erdos_208.parts.i`; `erdos_145` | release bridges | various |

"Release bridge" means the verification page lists it; I did not build any of
them. The practical consequence: a pull request to Formal Conjectures that
flips these labels and cites the proofs is clerical work with a large effect on
what everyone downstream believes is open.

## B. One step left, found in neither place

| Open statement | The two halves | Step |
|---|---|---|
| `erdos_373` (`n! = a₁! ⋯ a_k!` has finitely many non-trivial solutions) | Formal Conjectures records `erdos_373.variants.of_abc` as proved (Palomar `PALOMAR-2026-12-10-000029`); `fc_abc` proves the hypothesis | **done** in `studies/erdos-373-artin-closures`: built together, local build **Earlier closures, missed when this table was written:** `markprizmic1-source/erdos373-lean` (13 December 2026, the same composition over OpenAI's abc) and pull request #224 of this repository (self-contained over `lsernau/abc-lean`, no prime number theorem; not yet reproduced). |
| `erdos_935.parts.iii` | `erdos_935.variants.parts_iii_of_abc` in `Erdos935FromAbc.lean`; `fc_abc` | apply |
| `artin_primitive_roots.parts.i`, `.parts.ii`, and the two power variants | `conditional_artin_primitive_roots.*` proved in Formal Conjectures assuming `HooleyHypothesis a`; `Theorems.extendedRiemannHypothesis` | **done** in `studies/erdos-373-artin-closures`: `HooleyHypothesis a` from the upstream theorem, the Hooley proof ported from Lean 4.35.0 to 4.36.0 with a five-line patch, all four statements composed; local build **Earlier closure, missed when this table was written:** `markprizmic1-source/artin-lean` (13 December 2026, the same composition over OpenAI's extended Riemann hypothesis). |
| `Catalan.pillais_conjecture` | `Theorems.pillai` | **done** in `studies/erdos-373-artin-closures/lean/PillaiClosure.lean` (local build): the same set after swapping the names of the two exponents; Formal Conjectures writes `a x^n − b y^m = c` with truncated subtraction, which agrees because `c > 0` A stronger theorem, with coefficients and an explicit bound, was already on the default branch: `weighted_pillai_explicit_bound` in `studies/effective-abc-bounds` and `studies/abc-improved`. `PillaiEffective.lean` in the same study puts that one in the Formal Conjectures form. |
| `SerreUniformity.serre_uniformity` | `Theorems.serre_uniformity_rat` | a real definitional comparison: thirteen listed `j`-invariants against `HasComplexMultiplication`; "every additive automorphism of `E[p]` is Galois" against upstream's `GeometricPoint` |
| `density_hypothesis_zeta_zeros` | `riemannHypothesis` (already solved in Formal Conjectures) and the classical bound `N(T) ≪ T log T` | under the Riemann hypothesis `N(σ, T) = 0` for `σ > 1/2`; formalise the zero count for `σ = 1/2` |

Formal Conjectures also holds three theorems proved from `RiemannHypothesis` as
a hypothesis (`erdos_233.variants.upper_bound`,
`cramer_conjecture.variants.conditional_rh`, `Mills.lower_bound_of_RH`) and five
equivalences (Robin, Lagarias, Li, Beurling–Nyman, Weil positivity). Since it
marks `riemannHypothesis` solved, each can be instantiated inside that library;
for example Robin's inequality `σ(n) < e^γ n log log n` for `n > 5040` is then a
theorem there.

Not closed, for the record: `serre_uniformity.variants.bound_37`. Upstream's
threshold over `ℚ` is `2^2^145`. The gap is a question about rational points on
`X_ns^+(p)` for `37 < p < 2^2^145`.

## C. Short new arguments

None of these is formalised. I did not find them in the release's list or in
this repository.

| Statement | Argument | What it gives |
|---|---|---|
| `OEIS/232616` `conjecture_2`, `conjecture_3` (Sun: `x^n ∓ n = y^m`) | Divide out `gcd(y^m, n) ≤ n`. abc with `ε = 1/10` and `1/n + 1/m ≤ 5/6` gives `x^n ≤ (K n^2.1)^12`, so `n`, then `x`, then `y` and `m` are bounded. The case `n = m = 2` has no solutions. | Finiteness. The conjectures state the exact solution sets, which needs a search no one can run with this constant. |
| `factorial_separation` (`|n! − m^k| > n` for `n ≥ 8`) | A difference `d` with `0 < |d| ≤ n` divides `n!`, hence `m^k`; divide out and apply abc with `rad(n!) ≤ 4^n` and `m ≤ (2 n!)^(1/2)`. | The inequality for all large `n`. |
| Rational Diophantine tuples have bounded size | A rational Diophantine quintuple `{a₁,…,a₅}` extends by `x` only if `y² = ∏(a_i x + 1)` has a rational point with that `x`, a curve of genus 2. `Theorems.mordell_uniform` bounds its points by `ack 11 4`, whatever the curve. | Size at most `5 + ack 11 4`. Not a Formal Conjectures statement; `rational_7_tuple` there asks for existence of a 7-tuple, which this does not decide. |

## D. Look-alikes that are not unlocked

| Statement | Why not |
|---|---|
| `montgomery_pair_correlation_conjecture` | Assumes the Riemann hypothesis and asks for more. |
| `rubinstein_sarnak_unconditional_chebyshev_bias` | Needs linear independence of the zeros as well. |
| `rank_claudeAlpogeHowell31` | Needs the Riemann hypothesis for an elliptic L-function and part of Birch–Swinnerton-Dyer. |
| `cramer_conjecture` and variants | The Riemann hypothesis gives `√p log p`, not `(log p)²`. |
| `erdos_364` (no three consecutive powerful numbers) | abc gives finitely many (`Theorems.powerful_triples_finite`), not none. |
| `erdos_398` (Brocard, exact) | abc gives finiteness (`Theorems.brocard_finite`); see `PRIZE_LADDER.md` for the gap. |
| `erdos_938` (three-term progressions of consecutive powerful numbers) | A direct application to `b² − d² = ac` bounds the common difference below by about `b^(1/2 − ε)`, and consecutive powerful numbers are within about `2√b` of each other. Just short. |
| `infinite_isWieferichPrime`, Wall–Sun–Sun | abc gives infinitely many non-Wieferich primes, the opposite direction. |
| `kummer_vandiver`, `class_number_problem` | No route from any proved hypothesis. |
| `erdos_368.lower_bound` | abc gives `P(n(n+1)) ≫ log n`, not `(log n)²`. |

## E. Open in Formal Conjectures, claimed by the other route

`openai/math` lists Lean proofs for the Beal conjecture, irrationality of all
odd zeta values, and transcendence results that would close `beal_conjecture`,
`irrational_odd`, `irrational_seven` and neighbours, and `zagier_conjecture`.
These are not in `lsernau/abc-lean`. I did not build them.
