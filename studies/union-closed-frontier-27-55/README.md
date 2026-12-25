# Union-closed sets: sharp frequency bounds 27/55 and 23/47 for pairs of 3-sets

A family F of finite sets is union-closed if the union of any two members is a member. Frankl's conjecture says that some element lies in at least half of the members of every such family (with at least one non-empty member). It is open.

This study does **not** advance Frankl's conjecture. It gives the exact best bound that a standard averaging argument can prove when F is known to contain two particular 3-sets. The bounds are sharp, and neither is attained.

## Results

Suppose F is union-closed, and F may use any number of further points.

* **Theorem 1.** If {1,2,3} and {1,2,4} are in F, some x in {1,2,3,4} lies in more than 27/55 of the members of F. The constant 27/55 cannot be improved.
* **Theorem 2.** If {1,2,3} and {1,4,5} are in F, some x in {1,...,5} lies in more than 23/47 of the members of F. The constant 23/47 cannot be improved.

Both constants lie below 1/2, so neither theorem touches the conjecture itself.

## General principle (Theorem A)

Let L be a non-empty set system with union [n]. Call a non-empty union-closed family G of subsets of [n] *L-closed* if A in G and B in L imply A ∪ B in G. Let d_x(G) be the fraction of members of G containing x, and define

c(L) = the infimum, over finite union-closed F containing L (with any extra points), of the largest frequency of a point of [n] divided by |F|.

**Theorem A.** c(L) is the maximum over probability weights w on [n] of the minimum over L-closed G of Σ_x w_x d_x(G). In particular it is rational.

*Lower bound.* For a set T of points outside [n], let G_T = {A ⊆ [n] : A ∪ T in F}. Each non-empty G_T is union-closed, and it is L-closed because L is in F. So Σ_x w_x freq_{G_T}(x) ≥ c |G_T|. Sum over T.

*Sharpness.* By linear programming duality with rational data, there are L-closed families P₀, ..., P_{p-1} (repeats allowed) with Σ_i freq_{P_i}(x) ≤ c Σ_i |P_i| for every x. Take pm extra points U and let F_m consist of:

* P_{j mod p} over the trace U minus {j}, for each j;
* all of 2^[n] over the trace U;
* the union-closure of L and the empty set over the empty trace.

Two different sets U minus {j} have union U, where every set is allowed, so F_m is union-closed. It contains L. Its size and frequencies are m times the period totals plus a bounded amount, so the ratios tend to at most c.

**What this rules out.** Any argument that averages frequencies over [n] with fixed weights, using only that F is union-closed and contains L, cannot prove a constant above c(L). The families F_m are explicit witnesses. The value c(L) ≥ 1/2 is Poonen's criterion for when Frankl's conjecture holds for a configuration.

## Exact values

| L | c(L) | weights w | local inequality for every L-closed G | L-closed G | tight G |
|---|---|---|---|---:|---:|
| {123} | 4/9 | 1,1,1 | 3 Σ\|A\| ≥ 4\|G\| | 90 | 3 |
| {1234} | 2/5 | 1,1,1,1 | 5 Σ\|A\| ≥ 8\|G\| | 4542 | 6 |
| **{123,124}** | **27/55** | 31,31,24,24 | 31(f₁+f₂) + 24(f₃+f₄) ≥ 54\|G\| | 2216 | 3 |
| **{123,145}** | **23/47** | 41,25,25,25,25 | 41 f₁ + 25(f₂+f₃+f₄+f₅) ≥ 69\|G\| | 808154 | 9 |

Here f_i is the number of members of G containing i. The first two rows are known (Wójcik) and act as controls.

Extremal period for {123,124}, 55 members, every point in exactly 27:

* one copy of A₀ = {∅, 1, 2, 12, 123, 4, 14, 24, 124, 1234} and one of its image under 3 ↔ 4;
* five copies of A₂ = {∅, 3, 4, 34, 123, 124, 1234}.

This gives |F_m| = 55m + 20 with frequencies 27m + 11, 27m + 11, 27m + 10, 27m + 10.

Extremal period for {123,145}, 47 members, every point in exactly 23:

* two copies of {∅, 1, 23, 123, 145, 12345} and two of its image under {2,3} ↔ {4,5};
* one copy of the 23-set family 2^{2,3,4,5} together with every set containing 123 or 145.

## Why neither bound is attained

Suppose the largest frequency equalled c|F|. All weights are positive, so all frequencies are equal and every non-empty fibre G_T is tight (equality in the local inequality).

1. **Every tight L-closed family contains the empty set.** This is checked by enumerating all tight L-closed families: 3 for {123,124} and 9 for {123,145}. Adding the empty set to an arbitrary tight family would not do, since the result need not stay L-closed, so the claim rests on the enumeration.
2. Let U be the set of all points outside [n] that F uses. The fibre over U contains the empty set, so U is in F. Taking unions with U puts every other fibre inside the fibre W over U.
3. For each tight W, the verifier finds two points i, j with freq_G(i) > freq_G(j) for every tight G inside W. Summing over fibres contradicts equal frequencies.

Steps 2 and 3 are a hand argument plus the Python check. They are not in Lean.

## Checks

```
python3 -I -B verify_frankl_frontier.py
lean FranklFrontierBounds.lean
```

**Python** (`verify_frankl_frontier.py`, `int` and `Fraction` only): 1490 checks, all pass, and 15 of 15 tamper tests are rejected at the intended check. It covers full enumeration of L-closed families for all four rows, the explicit F_m for m = 1, 2, 3 (closure, size, frequencies), non-attainment, 600 pseudo-random families, and the tampers. The {123,124} enumeration is confirmed by a separate brute force over all 2^16 subsets of 2^[4]. The {123,145} enumeration has no second method inside the verifier. A separate C++ run of the same recursion gave the same count, 808154, but that run is not included.

**Lean 4.37.1** (`FranklFrontierBounds.lean`, no imports, no `sorry`, no `native_decide`), the {123,124} case only:

* `check`, `local_ineq`: the integer certificate for all closed fibres.
* `lower_bound`: some x in {1,2,3,4} has 55 freq(x) ≥ 27|F|, for every number k of extra points (non-strict).
* `fam_uc`, `fam_mem`, `fam_counts`, `sharp`: F_m is union-closed, contains both triples, has the stated counts, and defeats every p/q > 27/55.
* `pt_join`, `pt_inj`: the exterior codes used for F_m are distinct subsets with the right unions.

Axioms: none for `check` and `fam_mem`; `propext` and `Classical.choice` for `pt_join` and `fam_uc`; those two plus `Quot.sound` for `local_ineq`, `lower_bound`, `pt_inj`, `fam_counts` and `sharp`.

**Not in Lean:** Theorem A in general, the {123,145} value, strictness, and a single statement joining the two halves. `lower_bound` encodes exterior sets as bit vectors while F_m uses codes for subsets of U, and the translation between the two is not formalised.

| Item | SHA-256 |
|---|---|
| stdout of `verify_frankl_frontier.py` (identical under `-I -B`, `-I -O -B`, `-I -B -W error`) | `db8eae19e0935c0259fbe406a891cf71e236f55ce2c1b0703b8bb8beb87f338b` |

## Prior work and limits

* The single-set constants (4/9 for {123}, 2/5 for {1234}) are Wójcik's. He defined s_k, which is c({[k]}) here, showed it equals a minimum average density, and determined the first ten values (1/2, 1/2, 4/9, 2/5, 9/25, ...). The asymptotics log₂(k)/(2k) are due to Wójcik, Balla and Ellis, Ivan and Leader ([arXiv:2201.11484](https://arxiv.org/abs/2201.11484), [arXiv:1309.3297](https://arxiv.org/abs/1309.3297)). I read search summaries of these, not the full papers.
* Theorem A is a routine common generalisation of Poonen's weight criterion (the 1/2 case) and Wójcik's s_k.
* I did not find the values 27/55 and 23/47 in one targeted search. That is weak evidence, so I do not claim they are new. Work by Vaughan, Morris and Pulaj on non-Frankl-complete triples is the first place to check.
* Both constants hold only under the stated hypothesis (two 3-sets in F), so they are not universal constants for Frankl's conjecture.

## Files

* `FranklFrontierBounds.lean`: Lean 4 file for Theorem 1 (non-strict bound and sharpness).
* `verify_frankl_frontier.py`: exact verifier.
