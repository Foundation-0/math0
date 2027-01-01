# Exact greedy clocks and what the signed trace forgets

An independent audit of the study in [pull request 622](https://github.com/Foundation-0/math0/pull/622),
pinned at commit `3c49bfff89c52237e9fba8eefb2a5ef9846eed41`. Line references use the
pinned manuscript and certificate. This document records the verdict, a concrete
negative answer to Section 9 Question 3, and a standalone Lean formalisation.

## Decision

The classification survives. The plastic equality proposed in Section 9 Question 3
fails. For the plastic constant the least saturated level at age 11 is 23.

The state and class counts agree at age 11, yet there are exactly 44 surplus periodic
points at that level. At age 22 the same level is still saturated and the signed
discrepancy is minus 44.

This is a counterexample to an open proposal. The twelve observations and the five
theorems are left intact.

| Claim | Verdict | Scope of evidence |
| --- | --- | --- |
| Theorem 1, Lemmas 2.1 and 2.2, Appendix A | PASS | Strict greedy coding, marked periodic cuts, formal series proof. |
| Theorem 2, parts 1 to 3 | PASS | Sign, integral division and exterior powers checked. |
| Theorem 3 | PASS | The maximal pair term cannot cancel. The rate is a limsup. |
| Boundedness and growth summary | TIGHTENING | Include degree one and avoid a uniform two-sided estimate. |
| Theorem 4 | PASS | Unit hypothesis for full class coverage. |
| Theorem 5 | PASS | The logarithm at a vanishing surplus needs a convention. |
| Section 6 tables and Section 7 witnesses | PASS | Exact checks include rounded entries and both signs. |
| Section 9 | FALSIFIED for Question 3 | Questions 1 and 2 remain open here. |
| Formal coverage | PARTIAL | Standalone proofs cover split rigidity and two collisions. |

## Definitions that matter

All ages and moduli are positive. The greedy interval is [0,1) and the left-continuous
endpoint interval is (0,1]. The symbol d* denotes the latter expansion of one.

The count a_n includes all fixed points of the n-th iterate, including shorter orbits.
F_q(n) counts those in q^-1 R, and K(q,n) is the size of the full fixed kernel.

Write D_n = |N(b^n - 1)|, E(n) = a_n - D_n, and Delta(q) = P(q) - q^d. The order is
always R = Z[b]. The signed Lefschetz number on the torus is det(I - M^n) = -D_n.

Using either signed quantity as an unsigned count without correcting the sign corrupts
the residual.

## A negative answer to Section 9 Question 3

The question asks whether the unsigned surplus of the plastic clock at the least
saturated modulus always equals the absolute age defect. Its first untested age already
gives a counterexample.

Let b^3 = b + 1 with b > 1. Use triples for coefficients in the integral power basis
(1, b, b^2). Multiplication by b sends (a,c,d) to (d, a+d, c).

Write v_n = b^n - 1 and let w_n satisfy v_n w_n = q in the order. Reduction gives the
following identities.

| Age | v_n | w_n | q | a_n | Absolute norm | E(n) |
| --- | --- | --- | --- | --- | --- | --- |
| 11 | (3,7,5) | (-20,4,9) | 23 | 23 | 23 | 0 |
| 22 | (85,151,114) | (-18,7,5) | 23 | 485 | 529 | -44 |
| 12 | (4,9,7) | (-23,13,4) | 35 | 31 | 35 | -4 |
| 24 | (150,265,200) | (-29,10,9) | 35 | 855 | 875 | -20 |

For each row the coefficients of w_n and q have gcd one. Thus t/v_n = t w_n / q is
integral in the order precisely for multiples of q, which proves minimality.

The fixed counts also follow directly from B = z/(1 - z^5). They satisfy
a_n = a_{n-1} + a_{n-5} + 5[5 divides n-1] for n > 5, with first five values one.

Theorem 4 at age 22 gives Delta(23) >= 44 > 0 = |E(11)|. The same argument at age 24
gives Delta(35) >= 20 > 4 = |E(12)|. This proof needs no new orbit census.

The compression from age to least modulus forgets which subgroup is fixed and how each
fixed fibre permutes. In general, when the indexing set is nonempty,

```
Delta(q) >= max over n with e_n dividing q of |E(n)|.
```

For equality in the original bound at a particular age, all classes outside the fixed
subgroup must have size one. In the positive case every fixed fibre must be pointwise
fixed. In the negative case every surplus fibre in that subgroup must be a transposed
pair. These conditions follow by summing the individual triangle inequalities.

## Direct proof of the quadratic inputs

This argument makes the implications independent of the cited quadratic studies.
Suppose two distinct periodic representatives belong to one class. Their orbits are
jointly periodic and never meet.

The nonzero gaps g_t = a_t + b_t b lie in (-1,1) with integral coefficients, so b_t is
nonzero. For b^2 = m b plus or minus 1, multiplication and subtraction of the digit
difference give b_{t+1} = a_t + m b_t.

Integrality and the strict gap bound imply |b_{t+1}| <= |b_t|. Joint periodicity makes
that magnitude a constant k >= 1.

For the plus sign the coefficients alternate in sign, so g_{t+1} = -g_t and the digit
difference has magnitude k m <= m. Hence k = 1. The two digit sequences alternate the
extreme digits 0 and m.

At some phase one sequence represents a value outside the state interval, a
contradiction. This proves uniqueness, including the golden endpoint.

For the minus sign the coefficients retain their sign. Here b > 2, so k(1 - 1/b) < 1
forces k = 1. At every step the smaller point is below 1/b. Its digits are all zero and
the larger point is 1 - 1/b.

Both points are fixed and belong to the zero class. These are the only duplicates,
giving Delta(q) = 1 for every positive q and n.

## Proof and prose audit

Theorem 1 and Appendix A pass. The strict greedy interval and the quasi-greedy endpoint
are essential. The synchronisation argument only requires eventual periodicity of the
cut positions. An integer base has b^n - 1 fixed points.

Theorem 2 passes. Real small conjugates contribute positive factors in det(I - M^n), as
do complex conjugate pairs. The dominant root gives the single negative factor.

The toral map is an endomorphism for nonunits, and its fixed classes still have
cardinality |N(b^n - 1)| by the principal ideal argument.

Theorem 3 passes, including a nonminimal period. Group equal frequencies, isolate a
nonzero leading frequency x, then apply the shifts S - y for each other frequency y to
extract the leading coefficient at age one.

The growth prose needs tightening. Use the displayed limsup rather than a uniform
two-sided exponential estimate. For Tribonacci the normalised value equals
2 cos(n phi) + o(1) from the inverse nonreal pair.

The ratio of those conjugates cannot be a root of unity, so phi/pi is irrational and
normalised absolute values approach zero on a subsequence. A uniform positive lower
multiple is false. The bounded case also needs the integer bases included, and the
degree-one exception should be stated.

Theorems 4 and 5 pass. A periodic state has a unique periodic predecessor. At saturation
the source of the signed sum is the fixed subgroup, while the entire unsigned surplus
additionally counts all other classes.

For the logarithm at a vanishing surplus, take log 0 = -infinity, restrict to positive
values, or use log(1 + Delta) for the limsup.

The numeric tables pass. The thirteen saturated rows have eleven equalities. The seven
counterexamples in Section 7 pass with scope clarifications.

Section 9 Question 2 needs stronger wording: infinitely many zeros alone allow eventual
quasi-polynomials, so the reported non-eventual periodicity of the zero set is what
suffices. Questions 1 and 2 remain open in this audit.

## The metallic-clock return grid

The quadratic companion gives a structural bridge to a return-grid invariant. For the
matrix M with rows (0,1) and (1,m), where m >= 1, define U_0 = 0, U_1 = 1 and
U_{n+2} = m U_{n+1} + U_n. Then

```
M^n - I = [[U_{n-1} - 1, U_n], [U_n, U_{n+1} - 1]].
```

The first Smith factor of this matrix is g_n = gcd(U_n, |U_{n-1} - 1|), which is the
cokernel content of M^n - I. A reduced rational class p/q returns precisely when q
divides g_n.

The least saturated modulus is the last Smith factor e_n = |det(M^n - I)| / g_n, since
an integer annihilates the cokernel exactly when it is divisible by the exponent.

For the golden case m = 1 at n = 24 the entries are 28656, 46368, 46368 and 75024,
hence g_n = 144, e_n = 720 and the cokernel order is 103680. The standalone Lean
development proves this divisibility equivalence at every positive age.

## Reproducibility boundaries

The primary script computes 696 spectral age rows. Direct word replay covers 311, with
108 subgroup flags explicitly null above the size cap.

The independent oracle gives 4008 class-state age comparisons, of which 327 are
saturated. Every scheduled divisor set is complete.

Both programs use outward integer enclosures with ambiguity rejection. Their certificate
equality tests use Python equality after JSON decoding, which tolerates some numeric
type aliases and duplicate keys. The upstream checksums fix the pinned bytes.

A generalised interface should reject a zero constant coefficient in claimed degree
greater than one and enforce a strictly typed schema.

## Extending the quadratic stress families

Take the minimal polynomial X^2 - a X + b. If b >= 1, the Pisot condition is a >= b + 2.
The tail gives d* = (a-1)(a-b-1)^omega, G_1 = 1 and E(n) = b^n.

If b = -c <= -1, then 1 <= c <= a, and d* = (a, c-1)^omega with
E(n) = (-c)^n - (-1)^n.

In either case irrationality follows because the small conjugate is a nonzero algebraic
integer of degree at most two with absolute value below one. At b = 0 the polynomial is
reducible and neither quadratic formula applies.

## Independent census beyond the pinned range

| Plastic level | P(q) | q^3 | Delta | Singleton fibres | Double fibres | Primitive contributions |
| --- | --- | --- | --- | --- | --- | --- |
| 23 | 12211 | 12167 | 44 | 12123 | 44 | 44 at order 23 |
| 35 | 43095 | 42875 | 220 | 42655 | 220 | 4 at order 5 and 216 at order 35 |

At level 23 there are one fixed class, two class cycles of length 11, 23 of length 22
and 23 of length 506.

Consequently F_23(11) = K(23,11) = 23 and F_23(22) = 485 while K(23,22) = 529. The
second collision is more extreme. Neither of the two ages explains all 220 extra states
at level 35.

The lower bounds already settle the question without needing the new large
enumerations.

## What the standalone proof checks

The Lean development uses only Init and has no custom axioms.

Split algebra. The function higher enumerates exterior products by parity,
alternating_trace proves the determinant identity, and newton proves the reversed
characteristic coefficient recurrence for arbitrary lists. SplitData.closed_form cancels
the common trace. There is no hidden evaluation of an analytic exponential.

Rigidity. finite_separation kills competing frequencies and counts repeated poles in
characteristic zero. SplitData.obstruction finds a nonzero discrepancy within a bounded
distance of any starting age in the expanding cases.

SplitData.rigidity proves exactness if and only if the small-root list is empty or the
degree-two metallic equation and norm condition hold.

Dynamics and classes. periodic_word, full_class and full_state prove the order-membership
argument. metallic_no_gap excludes a nonzero integral coefficient sequence obeying the
derived strip and digit laws.

coercive_bound, budget_trap, saturated_return and maximal_return give the finite
inequalities and their attainment under a common return. Realization.classification
proves the five equivalences for supplied fibre tables.

Independent concrete proofs. The quadratic matrix swap, determinant sign, trace
correction and grid divisibility are symbolic at every positive age. The plastic
five-state graph and order multiplication compute the fixed counts and norms.

Plastic.collision and second_collision prove the divisibility equivalences for every
integral candidate modulus. no_equality excludes universal equality for any function of
the least modulus.

Open formal boundary. There is no construction here of the full realization from an
arbitrary real Pisot base. The real Parry coding and counting bijection, eventual
periodicity by lattice compactness, Smith reduction, and enumeration of the actual
fibres remain mathematical inputs.

The universal classification in Lean is conditional on the specified interfaces. The
integer matrix identities and polynomial counterexample calculations are unconditional.

## Recommendations and novelty accounting

Retain Theorems 1 to 5. Tighten the summary, the degree-one exception, the endomorphism
language, the logarithm convention, the integer alphabet budget and the Section 9
zero-set argument. Distinguish a fixed class from the image of a fixed state throughout.

Add levels 23 and 35 to the plastic census and record the least saturated modulus for
each age via the denominator of the inverse column. Replace Question 3 with the
scalar-action criterion and the paired-age counterexamples.

Add a regression testing the two equal moduli with unequal absolute errors.

The classification, formula, growth claim and original seven witnesses belong to the
peer study by zero-aska. The two collisions, the extra census levels, the finite
criterion, the direct gap proof, the fixed-level equality analysis and the standalone
proofs are contributions of this review relative to the pinned files.

This accounting makes no literature priority claim.
