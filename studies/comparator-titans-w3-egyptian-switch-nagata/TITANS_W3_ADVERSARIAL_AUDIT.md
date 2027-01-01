# Adversarial audit of three comparator declarations

## Source boundary

I checked the working tree against the Git objects at
`openai/math` commit `a2bbc6fd79ca59f967fa6599169d1e688ca75185`.
Paths below are relative to `lean/ComparatorChallenges/`. All 43 excluded
stems are distinct and present among 504 Lean files. The three distinct
stems below have empty intersection with that set.

The independent program
contains the exclusion list, exact declaration bytes through `:= by`, offsets
and whole-file SHA-256 digests. This covers the local definitions as well
as the conclusions.

| File and lines | Declaration | Definition checks |
| --- | --- | --- |
| `EgyptianFractions.lean:64-68` | `OAI.Problem337.one_expansions_finite_and_bounded` | 25-33 |
| `SwitchChain.lean:163-164` | `OAI.Problem315.switch_connectivity` | 11-73, 150-153 |

| `Nagata.lean:174-181` | `OAI.Nagata.Workers.W30.exists_positive_degree_equation_of_homogeneous_cycle` | 153-172 |

The scope excludes asymptotic enumeration, mixing and the Nagata conjecture.
The mathematical review below is independent of the finite tests. The
appendix supplies three `uncompiled_source` blocks.

I extracted each block
from the manuscript and checked both the isolated and full-file splices
directly with Lean 4.34.1, `autoImplicit=false` and Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. All six checks passed.
Each target depended only on `propext`, `Classical.choice` and `Quot.sound`.

Only the full files warned about unrelated upstream placeholders.

## Proof checks

### Unit fractions

The target is a conjunction of two universally quantified claims. The first
requires finiteness as well as a bound on `Set.ncard`, which by itself cannot
prove finiteness. The second uses zero-based indices. The actual lower bound
is 1, so the singleton (1) must survive.

At length zero the sum is 0 and
the box size is the empty product, also written `0^0 = 1`.

For a proper prefix of length i, let P be its product and R the remaining
reciprocal sum. The update of the pair (P, PR) at denominator d is
(dP, d(PR) - P), starting at (1, 1). Hence PR is integral. It is positive
because the tail includes d. Ordering gives d(PR) ≤ (k-i)P.

At the full
prefix PR is zero, so the positive lower bound must stop one step earlier.
Now P ≤ k^(2^i - 1) gives d ≤ k^(2^i), and multiplication advances the
prefix bound. Encode each positive coordinate by d-1. The resulting
injection is into a finite product of sizes k^(2^i), with no extra endpoint.
Their exponents sum to 2^k - 1.

The argument gives the two conjuncts in
either proof order.

For the sharp bound put q₀ = 1, gⱼ = qⱼ₋₁ + 1 and qⱼ = qⱼ₋₁ gⱼ.
Use one-based indices in this paragraph. Let Dⱼ be the prefix sum of
1/gᵢ - 1/dᵢ. At a first negative Dⱼ for j < k, partial summation gives

    sum(i ≤ j) (dᵢ/gᵢ - 1) = dⱼ Dⱼ - sum(i < j) (dᵢ₊₁ - dᵢ) Dᵢ < 0.

The arithmetic and geometric mean inequality forces the denominator
product through j below qⱼ. The positive integral remainder bound then
puts R above 1/qⱼ, contradicting R = 1/qⱼ + Dⱼ. At a zero gap, a
previous positive gap also yields a strict contradiction. This checks
both the inequality direction and the equality case.

For k ≥ 3 the
greedy prefix ends strictly below qₖ₋₁, which supplies the final denominator.
For k = 2 the formal completion (2, 2) violates strict increase.

### Switch connectivity

After n and d come the lower bound on n, degree bounds, graphicality,
then two arbitrary states in the same labeled fiber. Each intermediate
graph must lie in that subtype. A stationary invalid proposal does not
witness `SwitchStep`. A path of length zero uses reflexivity.

Preserve agreement on every edge with an endpoint outside the active set.
Subtracting the same frozen contributions in the two graphs ensures equal
residual degrees at each vertex. Write x for the desired neighbor and y for the current neighbor in the
next argument. At pivot v the two neighbor differences
therefore have the same size.

If the rows differ, take y adjacent only on
one side and x adjacent only on the other. Work on the side where vy is
present and vx absent, interchanging the sides and names if needed to
ensure residual degree of x at least that of y.

Outside v,x,y but inside
the active set, the number of x-only neighbors minus the number of y-only
neighbors is exactly 1 + deg(x) - deg(y). The xy contribution cancels.
This proves existence of a fourth vertex z even at equality. In the graph
02,12,13, picking from the unrestricted neighbor difference can wrongly
select endpoint 2 itself for v=0, x=1, y=2.

Remove vy,xz and insert vx,yz. Each matching has exactly one neighbor
on the four-set and no edges outside. Distinctness follows from vy. The
removed edges exist and both new edges were absent. The replacement
preserves every degree and swapping the matchings is a valid inverse.
Each repair reduces the row mismatch by two.

Once it is zero, freezing v
strictly reduces the active set. Repairs on the second graph have to be
reversed when composing the two directed paths.

For m active vertices a one-sided difference is bounded by both the
pivot degree and the number of active nonneighbors other than the pivot.
It drops by one per repair, and no repair is possible below four vertices.
Summing the resulting floor bounds gives 1 and 3 for four and five
vertices.

The five-cycle and its complement differ on ten edges, so at
least three steps are needed. The independent search checks that pair.

For the seven-vertex example the only candidate in the first graph is
frozen vertex 6. On the other side remove 02,14 for 01,24 and then
24,35 for 23,45. The six differing edges rule out one move. For perfect
matchings count components of the union with the fixed target, including
a shared edge as a single component.

Removing two edges from one alternating
cycle leaves two paths, and removing them from different components cannot
split either into two components. Reconnection increases the count by at
most one. Thus going from one component to r needs at least r-1 moves.
Joining successive target edges while carrying the unmatched pair forward
attains this value.

### Homogeneous cycles

Keep the arguments `cycle`, `nonzero`, `homogeneous` in that order. The
last hypothesis applies only on the support and gives primality,
nonbottom, principality and homogeneity, in that order. Keep the local
grading and decidable equality in scope. Use supported ideals for all
dependent choices.

For I = (g), nonbottom gives g ≠ 0 and primality excludes a unit. A
degree-zero nonzero ternary polynomial over the field is a unit.
Homogeneity puts every homogeneous component into I. A nonzero component
strictly below the total degree is impossible since it is divisible by g
and degrees add for nonzero factors over a domain.

Equivalently, the
nonzero top component is divisible by g with constant nonzero quotient.
The nonzero condition matters in either argument. The principal prime
condition makes g prime by testing divisibility of products.

Take the product of the selected generators raised to their support
weights. The domain property gives nonvanishing, including for every
partial product where factorization is used. The product is homogeneous
in the weighted sum of the generator degrees. Nonempty support, positive
weights and positive degrees make this sum positive.

Nonvanishing makes
it the actual total degree. In the associates monoid each prime class
has singleton factorization. Powers multiply its weight and products add
factorizations. The principal ideal of each such class is the original I.
The additive pushforward therefore sums the singletons of weight cycle(I)
at I, including value zero off support.

No choice of canonical scalar
representatives or global injectivity of the pushforward is needed.
For the separate uniqueness claim, equality of nonzero principal ideals
does give association by cancellation. All exponents are nonnegative,
so no outside factor can disappear, and a scalar is the only freedom.

The primitive representative argument applies to nonzero polynomials.
For the conic, the image of X^i Y^j Z^k after substitution has exponents
(2i+j,2k+j). With j in {0,1} the parity determines j, then i and k.
This proves independence of the reduced monomials over the field.

## Independent finite checks

`verify_titans_w3_independent.py` was written from the declarations and
mathematical witnesses before inspection of the other verifier. It imports
only the standard library. It reads no other executable or generated
certificate. The following tests provide finite evidence and regression
coverage. The general quantifiers are handled by the proofs above.

* Enumerate completions of a positive residual a/b. For two slots u < v,
  factor (au-b)(av-b) = b² and require both congruences. The smaller
  positive divisor is strictly below b. At earlier slots the next d
  satisfies 1/d < a/b < slots/d. Check exact tail sums, integer updates,
  every proper greedy cut, and a mixed-radix encoding with inverse.

  Counts for lengths 0 through 6 are 0, 1, 0, 1, 6, 72, 2320. Last
  denominator maxima for nonempty lengths 1, 3, 4, 5, 6 are
  1, 6, 42, 1806, 3263442. Greedy examples run through length 12.

* Generate matchings from graph incidence, enumerate all assignments
  to the free edges and compare directed reachability from every graph
  with its entire labeled degree fiber. Also test all ordered local
  degree comparisons in these graph spaces.

  On perfect matchings, check
  distances to a fixed target through ten vertices by a separate search,
  and replay explicit alternating paths through 64 vertices.

| Vertices | Graphs | Degree fibers | Ordered pairs | Directed moves | Max distance | Local comparisons |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 64 | 54 | 88 | 24 | 1 | 96 |
| 5 | 1024 | 533 | 3436 | 1920 | 3 | 4800 |
| 6 | 32768 | 6944 | 502112 | 184320 | 3 | 337920 |

* Expand X²(X+Y+Z)³(XZ-Y²)² by a coefficient formula and separately by
  sparse multiplication. Exact lexicographic division of the 24-term
  result recovers weights 2, 3, 2 and leaves a nonzero scalar. Check all
  63 nonempty triples of weights from 0 through 3, scalar associates and
  merged equal classes.

  Independently substitute (t,1,1), (1,1,t-2)
  and (1,1,t+1). At t=0 only the designated factor vanishes and it
  does so simply. Compare each first nonzero coefficient and its order
  for every triple, including rescaling by (-3)^a (1/2)^b (5/3)^c.

  A conic with invertible Hessian cannot split over
  the complex numbers, since a product of linear forms has Hessian of
  rank at most two. This test certifies the example and rejects X²+Y².
  The finite routine covers rational lines and nonsingular rational
  conics. The proof treats arbitrary supported homogeneous prime ideals.

* Mutations include repeated or disordered denominators, broken box
  endpoints, a repeated matching, missing or occupied edges, a wrong
  endpoint, zero or mixed-degree polynomials, reducible generators,
  unlisted factors, a changed coefficient and swapped weights of the
  same total degree.

  Only the checker's explicit rejection exception
  counts as a successful negative test.

## Declaration and mutation checks

Each statement occurs exactly once in the appropriate Lean block and
matches its source range byte for byte, including the final newline.
The first proof splits the product of claims before introducing k. The
second introduces n, d, three hypotheses, G and H, then applies the
stronger active-set result.

The last applies an auxiliary induction that
allows the empty cycle with witness 1. Only the final positive-degree
step invokes the nonzero-cycle hypothesis. It rules out a nonzero
constant via its zero factorization. These binder choices preserve the
three requested statements. None of the three blocks contains a proof
hole or added axiom.

I ran both programs against temporary changes to each quoted declaration
and to the surrounding upstream file independently. All 12 tampered
inputs failed.

An additional sign change from XZ-Y² to XZ+Y² initially passed the primary
program. Generation and recovery had used the same altered conic. Both
forms are prime and have degree two. Both products have the same two
endpoint coefficients already tested. The coefficient of X⁶Y²Z in the
full example is -2, since only X² times X³ times -2XZY² contributes.

Changing the sign gives +2. The primary program now checks this coefficient.
The independent program uses a separate multinomial expansion and also
rejects the other prime class explicitly.

After the correction I tested twelve temporary copies of the independent
program and five of the primary one under optimization. The changes
included a missing directed edge, an incorrect fiber pair count, the
frozen vertex, a greedy product, a conic sign, multiplicities, an omitted
family of triples and a disabled mutation test.

All 17 failed at their
expected certificate checks.

## Execution record

I compared raw standard output separately for each program and layout
under `-I -B`, `-I -O -B` and `-I -B -W error`. All 18 runs exited zero.
Each row below had identical bytes in all three modes, 0 B on standard
error and PYCACHE=0. Removing the checkout changes only provenance
reporting. Removing the manuscript also skips quote checks.

The same
mathematical tests run in each case.

| Program | Layout | Bytes | SHA-256 of standard output |
| --- | --- | ---: | --- |
| Primary | Checkout and manuscript | 375 | `06afbfd41bd61445e4d7d5daa4d46cf050aa392400b8f682d7c88642b2ff30d5` |
| Primary | Manuscript only | 382 | `a2702580282e05ca13f567df4a0c08f8db3b6c213566cba417f5d9aae9f35f33` |

| Primary | Standalone | 389 | `6ceffe20f0b1bef524386aa3530b3646bdc0952b92d487504d5f6a783c21d4cf` |
| Independent | Checkout and manuscript | 734 | `8b6e010e80ff834938516e056b687793c912451bf6d01b3f4294bb071f65fb3b` |
| Independent | Manuscript only | 707 | `906ba7255fe2ab06780d3a69611b3c53a9b6bb9656e2735f2cfb365a248c27c7` |

| Independent | Standalone | 658 | `792fd43deb9529602affd3c5b0696585337df2b35fa4c85bfff126b9b7ee3f8a` |

## T1-T4 review

The four tests in `RECURSIVE_WHY_PEEL_TITANS_W3.md` each specify a
decision and the next action after failure. I checked their application
to all three declarations.

| Test | Evidence and decision |
| --- | --- |
| T1 | The source ranges, excluded stems, binder order and output types above match. A displaced quotation or altered file failed comparison. |
| T2 | The unordered tuple (6,2,3), blocked seven-vertex switch and same-degree wrong cycle each invalidate the corresponding shortcut. The scripts reject them.

|
| T3 | The index in the denominator induction decreases. In the graph proof the ordered pair of active size and pivot disagreement decreases, even when other rows worsen. The cycle proof drops one support entry. Empty prefixes, empty active sets and the zero auxiliary cycle all have explicit base cases.

|
| T4 | I checked the isolated splice ranges, binder dependencies and axiom lists directly. The primary checker rejected its 5 + 5 + 6 + 6 assigned controls. Counts, labeled fibers and cycle weights agree across the two programs. |

The audit belongs to the manifest. Verify the final file set after freezing
this document with `sha256sum -c SHA256SUMS.txt`. Any edit reopens the
affected proof or execution check and requires a fresh manifest.
