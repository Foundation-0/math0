# Erdős #44

Open. No general proof or counterexample was obtained. The statements below are proved in the accompanying notes. The algebraic and asymptotic arguments are written mathematics, with exact finite checks and a limited Lean development. They have not been formally verified in full or externally refereed.

## Main results

For $A\subset[1,N]$ Sidon, let $F_A(M)$ be the largest size of a Sidon subset of $[1,M]$ agreeing with $A$ through $N$, and set $\rho(A)=\limsup_{M\to\infty}F_A(M)/\sqrt M$. Changing the fixed cutoff costs only a bounded number of points. The question as quantified for **all** $N$ is equivalent to $\rho(A)=1$ for every finite Sidon $A$. For one direction impose successively larger cutoffs with the same $A$ and errors tending to zero. For the other take a large endpoint realizing the desired approximation.

| Scope | Result | Proof |
|---|---|---|
| Every $k=|A|\le3$ | $\rho(A)=1$. For triples, arbitrarily large Singer sets already have the exact prefix, with no deletions. | [Triples](TRIPLES.md), [smaller sets](LOWER.md) |
| Every $k\ge4$ | $\displaystyle \rho(A)\ge\frac{1+1/(16(k-3))}{\sqrt2}$. For $k=4$ the stronger bound is $151/192$. | [Three prescribed points and overlaps](LOWER.md#anchoring-three-points-and-using-overlaps) |
| One classical translated block with arbitrary deletions | The worst-prefix asymptotic coefficient for $k$ marks is $1/\sqrt2+\Theta(1/k)$ as $k\to\infty$. | [Restricted upper theorem and definitions](UPPER.md), [lower bound](LOWER.md) |
| Any infinite Sidon set | Its agreement with a single such block is at most $(1/\sqrt2+o(1))\sqrt{T+L}$ for a shift $T$ and a truncation of length $L$ comparable to the period and at most the period. | [Theorem 2](UPPER.md) |
| Arbitrary near-optimal integer sets | Almost every shift has at least $(1/2-o(1))\sqrt M$ ordered triples. Simultaneous zero counts are possible at all three requested test prefixes. | [Fourier argument and examples](ANALYSIS.md) |

The restricted families are affine Singer, Bose–Chowla and Ruzsa sets. Theorem 1 of UPPER.md takes the infimum over prescribed prefixes **after** optimizing the limsup over all choices of family, parameter, affine map, shift and deletions for each prefix. Its denominator uses the whole translated block, with the stated extension to comparable truncations. Theorem 2 also gives a separate bound for multiple possible lifts of each residue.

### How the bounds work

* A single old point gives a forest on the conflicting triples, with edges of the forest joining triples that overlap. The exact deletion cost equals its number of vertices minus its matching number. This also gives the fractional optimum. For several old points, a vertex destroys at most four ordered triples per old point. Small hitting sets and sublinear ordered counts are equivalent for fixed $A$.
* The elementary positive result averages translations of a shifted Ruzsa block. A shift just below a full period saves length to first order, while its expected number of conflicts falls quadratically in the overlap. The stronger constructions in [LOWER.md](LOWER.md) prescribe two or three points and reuse deletions across conflicts.
* For the upper bound, pairs of suitably chosen old points give joint distributions for conflicts sharing a summand and for conflicts sharing an output. The latter uses a genus-one curve and keeps track of the carry when lifting to the integers. Weighting a triple by the sum of its two normalized offsets and estimating the variance across old points gives the deletion bound. A zero-pattern argument selects a single finite prefix that works against all three families.
* A concrete test for a different approach is $A_0=\{1,2,4,9,31\}$. No large affine model in these families can contain it. A recurrence calculation and an elementary carry estimate in [Section 4](ANALYSIS.md#4-a-carry-bound-and-a-concrete-obstruction) force at least $(1/16-o(1))|D|$ deletions from a standard lift $D$ to accommodate this prefix. This is **not** a counterexample to #44.

### What remains

A proof of YES could construct near-optimal tails outside these restrictions with only $o(\sqrt M)$ one-old/three-new conflicts for every fixed prefix. A proof of NO needs an upper bound $\rho(A)<1$ for a particular prefix against **all** integer Sidon sets. Neither direction follows from the restricted theorem. For example, no argument here places an arbitrary near-optimal integer set close to one of the three families. The Fourier estimate allows $o(M)$ exceptional shifts, which could contain every member of the fixed prefix. Avoiding conflicts by a residue support of modulus $o(\sqrt M)$ costs a fixed proportion, but this does not rule out large-modulus or nonperiodic constructions.

## Exact experiments and verification

For the three test prefixes $N=\max A$ in the finite searches. At $M=40$ all three unrestricted optima are 8. With the extra constraint that all new marks come from one affine lift, the optimum depends on the family and period. See [all tabulated maxima](EXPERIMENTS.md), [witnesses and extrema](results.json) and the [independent oracle](ORACLE.md). The unrestricted search permits the empty tail as in the literal finite statement. Every asymptotic construction has nonempty tails.

Run from this directory with Python 3 and optionally Lean 4.37.1.

~~~sh
./replay.sh
./replay.sh --lean
~~~

The script runs each Python check in all three modes, compares the output byte for byte, checks for cached bytecode and audits Python syntax for bare assertions and inexact numeric literals or conversions. Division in the polynomial integration uses fractions. The logs are [base](logs/base.txt), [optimized](logs/optimized.txt), [warnings as errors](logs/warnings.txt) and [combined](logs/replay.txt).

| Check | Scope |
|---|---|
| [experiment.py](experiment.py) and [oracle.py](oracle.py) | Two independent algorithms for 113 unrestricted optima and 36 template rows covering 82,230 prefix and affine parameter combinations. The oracle also rejects 42 corruptions. |
| [lower_check.py](lower_check.py) | Exact counts for 12 translation averages and 18 two-stage constructions plus two rational integrations for each of six polynomials. |
| [triples_check.py](triples_check.py) | Arithmetic of a uniform bound and exact-prefix searches for all 504 Sidon triples through 16 in five fields. |
| [structure_check.py](structure_check.py) | 57 residue maxima, a symbolic recurrence, energy and convolution checks, 15,330 nonempty conflict forests and rational checks of load inequalities. |
| [curve_check.py](curve_check.py) | Singer parameters, output discriminants, branch resultants, Hasse bounds on simultaneous output counts, and directed path counts over eight fields, including three of characteristic two. |
| [Lean](lean/README.md) | Eight theorems on separated unions, mixed differences and local conflict structure. The author reports that the build and a fresh `leanchecker` replay use no proof holes or custom axioms; `bash replay.sh --lean` writes those transcripts (`lean/build.log`, `lean/leanchecker.log`), which are not committed. |

The independent oracle covers the finite search table. Finite checks of proof ingredients do not certify limiting distributions. The precise checks and the proof dependencies are described in each note.

## Problem record and prior work

The [problem page](https://www.erdosproblems.com/44) gives the statement and Bloom's correction to the proposed proof; see also the [forum thread](https://www.erdosproblems.com/forum/thread/44). The quantifiers also match the [formal declaration](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/44.lean).

The three-point construction builds on [Will Sawin's answer](https://mathoverflow.net/questions/501983/can-every-sidon-set-of-size-3-be-extended-to-a-finite-perfect-difference-set). The single-outsider and recurrence arguments in [Cinna Davis's research log](https://itsdavis.com/solved-conjectures/docs/erdos-kruckeberg-research/) motivated the simultaneous analysis. The notes cite the particular external theorems used. No claim of priority is made.
