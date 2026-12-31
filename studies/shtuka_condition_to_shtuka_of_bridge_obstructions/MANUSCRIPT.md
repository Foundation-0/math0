# Exact bridge obstructions between leg-modification shtukas and local-lattice shtukas

This study compares two definitions of a shtuka. The first, ShtukaCondition, prescribes defects
of a dilation equation along finitely many moving legs. The second, ShtukaOf, prescribes local
lattices with Frobenius transport and trace duality.

The study proves an exact combinatorial criterion for the moving-leg problem, shows that the
scalar conservation laws of that problem are strictly weaker than the criterion, builds a
finite arithmetic prototype for the height-flag problem with genuine noncommuting Frobenius
witnesses, and derives a conditional tensor-complexity bound.

Every finite claim is recomputed by two independent exact engines.

## 0. Scope, conventions and tags

Tags used throughout. N0 marks standard or classical material. N1 marks an exact result proved in this study for the stated data, without any claim of historical priority. N2 marks an open problem.

The original axiom texts of the two definitions are not included in this bundle. The finite
tests of section 4 are declared conventions of this study, written to mirror the stated axioms;
in particular the normalization U = h^2 in test 1 is a declared link between the axiom and the
height bound, not a derivation from the axiom text.

The geometric conditions of section 2 are verified only for the stated finite flag data.
Nothing here establishes an equivalence of the two original definitions.

## 1. The structural bridge (N0)

Both definitions share the pullback dilation (D_c X)(u) = X(u/c) on positive indices, with D_c
D_d = D_cd. In logarithmic coordinates this is translation by -log c, and it commutes with
pointwise maps of filtration spaces. ShtukaCondition prescribes the defects of D_t T = T along
finitely many moving intervals.

The finite tests of section 4 compare D_(1/m) Z with Z generically and add conjugation with
bounded transport for Frobenius powers.

Compact-support obstruction, scoped. Suppose a proposed comparison preserves and reflects
triviality and realizes Frobenius transport as exact isomorphisms T(p^j u) = T(u) for every u >
0 and some p > 1. Compact support makes the left side trivial for sufficiently large j, so T is
everywhere trivial. No such faithful comparison accommodates nonzero legs.

This argument does not contradict the original transport axiom, whose fibrewise boundedness and
generic equivalences are weaker.

## 2. Exact leg feasibility (N1)

Use finite decreasing filtrations P^0 = D with P^i = 0 for large i, the trivial filtration concentrated in weight zero. A leg type is a multiset of n integers, and a leg sequence prescribes one type per moving leg.

Theorem. Prescribed nonzero leg types are realizable precisely when their entries admit orderings v_i whose partial sums S_j = v_1 + ... + v_j are nonnegative in every coordinate for 1 <= j <= m and satisfy S_m = 0.

Proof sketch. T is constant on each gap between legs: for sufficiently close x < y inside a
gap, choose an allowed t just above y/x so that y/t lies in the interval of left constancy at
x; the dilation condition gives T(y) = T(x), and chaining these comparisons covers the gap.

Left constancy attaches each leg to its preceding gap, and compact support gives a chain of
flags P_0 = 0, P_1, ..., P_m = 0 whose consecutive relative positions are the leg types. For
two consecutive flags the integers m_ab count transitions a to b under simultaneous splitting
of the two filtrations, and their row and column sums are the respective graded dimensions.

Matching incoming and outgoing copies at each intermediate weight produces n paths that start
and end at zero, stay nonnegative, and have increments equal to the entries of each leg type.
Conversely, given such paths, fix a basis e_1,...,e_n and set P_j^a = span{e_r : S_{j,r} >= a}.

Used successively on the gaps, with 1 + eps chosen below every successive leg ratio so that a
dilation crosses at most one leg, these flags satisfy all three geometric conditions.

Scope. The criterion characterizes the difference-multiset leg types stated in the question. It does not classify full relative-position matrices, and no Hall or Littlewood-Richardson constraint is claimed; those would require extra structure or prescribed endpoints beyond this problem.

## 3. Conservation laws and balanced obstructions (N1)

Write delta_i for the sum of the entries of leg i and H_j = delta_1 + ... + delta_j. Every realizable chain satisfies the scalar conservation laws

```
sum_i delta_i = 0,   H_j >= 0 for every j,
```

together with the determinant identity prod_i q^(delta_i) = 1 for every q > 0. Abel summation gives the leg-location identity: for leg locations 1 < a_1 < ... < a_m,

```
prod_i a_i^(delta_i) = prod_{j<m} (a_j / a_{j+1})^(H_j) < 1,
```

because each ratio lies below 1 and some H_j is positive (the first nonzero leg must be componentwise nonnegative in some ordering, so its total is positive). Equivalently, -sum_i delta_i log a_i is the integral of wt(T(u)) against dlog u over u > 0.

Total balance is not sufficient. The table lists four leg sequences in dimension two, with the scalar profile, the partial sums, whether some ordering ends at zero when nonnegativity is ignored (vector balance), and the verdict.

| Sequence | delta profile | H profile | Vector balance | Verdict |
|---|---|---|---|---|
| C0: (0,1),(-1,1),(-1,1),(-1,0) | 1,0,0,-1 | 1,1,1,0 | yes | realizable |
| A: (0,2),(-1,-1),(1,-1) | 2,-2,0 | 2,0,0 | yes | impossible |
| B: (1,0),(2,-2),(-1,1),(-1,0) | 1,0,0,-1 | 1,1,1,0 | yes | impossible |
| C: (-1,1),(-1,1) | 0,0 | 0,0 | yes | impossible |

All four satisfy sum delta_i = 0 with every H_j >= 0, so all four obey the scalar conservation laws. Sequence A even has unpermuted total exactly (0,0). Yet A, B and C admit no valid path, for exact algebraic reasons.

Sequence A: after leg one the reachable states are (0,2) and (2,0), each with a zero coordinate. Leg two is (-1,-1), which subtracts 1 from both coordinates, so every continuation has a negative coordinate. The reachable set after leg two is empty.

Sequence B: leg two contains the entry -2, but after leg one every coordinate is at most 1, the states being (1,0) and (0,1). Every ordering of leg two therefore drives some coordinate to at most -1. The reachable set after leg two is empty.

Sequence C: every ordering of the first leg has a negative entry, so the first step already leaves the nonnegative orthant. The reachable set after leg one is empty.

Profile collision. C0 and B have identical delta profiles and identical H profiles, yet C0 is
realizable and B is not. No law depending only on the scalar profile can therefore decide
realizability; the obstruction lives in the vector structure of the entries, that is, in the
poset of nonnegative partial sums.

This is the precise sense in which the adjacent intersection tables yield obstructions beyond
determinant balance.

Verifier correspondence. For every featured sequence the verifier asserts the scalar profile,
total balance zero, every H_j >= 0, and vector balance before asserting the verdict. The
impossible sequences are asserted vector-balanced, so the negative checks isolate the path
obstruction rather than any imbalance.

The control C0 is asserted realizable with an explicit witness path whose states are (0,1),
(1,0), (0,1), (0,0), giving the negative checks a positive control of the same scalar shape.
Edge cases are asserted as well: a single nonzero leg is unbalanced and impossible, and an
all-zero leg sequence is realizable.

Intermediate lines, scoped. Across split realizations of C0 the intermediate flags are coordinate lines, and both coordinate lines occur, since the reachable states after leg one are (0,1) and (1,0). General non-split realizations are not constructed in this bundle and no claim about them is made.

## 4. Exact finite height-flag model (N1)

### 4.1 Conventions and the lattice

Take one residue level over k = F_l, one place, and a d-dimensional algebra A. Allow arbitrary
subspaces B_s of A independently at positive integer scales; generic equivalence is replaced by
equality. The increasing real filtration is F_b(B) = 0 for b < 0, B for 0 <= b < 1, and A for b
>= 1.

In adapted coordinates take the full lattice Z^d with basis weights w_i = 0 on B and 1 on its
complement, and squared norm Q(z) = sum_i 4^(w_i) z_i^2. Tensor powers carry the diagonal forms
Q_t(z) = sum over multi-indices of 4^(weight sum) z^2.

Span claim, verified for arbitrary integer vectors. For every tensor power t in {1,2,3} and
every level k in {0,1,2,3} the verifier checks two bounds over all basis indices. An index of
weight w > k satisfies 4^w > 4^k, so any nonzero integer coefficient on it contributes more
than 4^k to Q.

An index of weight w <= k satisfies 4^w <= 4^k, so the basis vector itself is admitted.
Together these prove that for arbitrary integer vectors the span of the reductions of {z : Q(z)
<= 4^k} is exactly the weight-at-most-k filtration piece.

The span is also computed explicitly over F_13 for every vector in the box [-1,1]^8 at levels k
= -1,0,1,2, giving dimensions 0,4,8,8, which match 0, B, A, A. The inverse image of B under
reduction has index l^(d - dim B); for the eight-dimensional instance the verifier computes
this index as 13^4 = 28561 from the determinant of the lifted basis.

The seven finite tests are declared as follows. Test 1: U = h^2 with 1 <= m <= s, giving
ht(B_s) <= s h / m for every such m, equivalently height at most h. Test 2: B_(ms) = B_s. Test
3: full inverse-image lattices and the tensor norms above. Test 4: equality of filtrations
under Frobenius conjugation in both directions for all powers.

Test 5: with theta = 1/log P, require F_p in F_(theta log p)(B_s); every comparison reduces to
the integer condition p < P and no logarithm is evaluated. Test 6: unique family among all
competitors satisfying tests 1 and 5. Test 7: filtered multiplication, unit and trace duality
with scalar target jumping at 1.

### 4.2 Uniqueness (N1)

Let W be the span of rho(F_p) over unramified primes p < P. For perfect trace the candidates
are exactly the subspaces with W <= B_s and dim B_s <= h. Existence and uniqueness hold
precisely when dim W = min(h, d): if dimension is available outside W, adjoining one vector
produces a second candidate.

For degenerate trace and W != A the criterion is dim L(W) = h with ker L <= W, where L(B) is
the trace-image space; any extra kernel vector costs zero height, and once height is saturated
every extension increases it.

### 4.3 Transport and duality (N1)

Uniqueness makes the family constant, proving test 2. Test 4 follows precisely when every
Frobenius normalizes W. For perfect trace, test 7 follows precisely when 1 lies in W, W W <= W
and W = W-perp. For the duality statement let beta_b = 0 for b < 1 and k otherwise; boundedness
at exponent b means tau(F_c(B) x) lies in beta_(c+b) for every c.

The solution spaces are 0, W-perp and A in the three filtration ranges, so equality with the
original filtration is equivalent to self-annihilation. A scalar target jumping at zero instead
admits every x at exponent zero and destroys self-duality for every proper short subspace.

The verifier computes W-perp explicitly for the matrix-ring instance (four elements,
characterized by x_0 = x_3 and x_2 = 0) and enumerates the three solution spaces with sizes 1,
4, 16.

### 4.4 Genuine noncommuting Frobenius realization (N1)

Take the splitting field of f(X) = X^3 - 4X^2 - X - 3 and adjoin sqrt(-311). The discriminant
is -1207 = -17 * 71; irreducibility modulo 2 and the nonsquare discriminant give Galois group
S_3 for the cubic splitting field.

Its quadratic subfield Q(sqrt(-1207)) differs from Q(sqrt(-311)) because 1207 * 311 = 375377 is
not a square, as 612^2 = 374544 < 375377 < 375769 = 613^2. The composite group is S_3 x C_2.
All of these arithmetic facts are asserted in the verifier.

Represent S_3 by r = [[0,-1],[1,-1]] and s = [[0,1],[1,0]] over the integers, and the central involution by swapping two blocks; the representation is integral and lifts to Z_13. Modulo 13 take A = M_2(F_13)[C_2] inside M_4(F_13) with tau(X + Yg) = tr(Y). The exact splitting data are:

| p | cubic roots mod p | sign of -311 mod p | chosen Frobenius |
|---|---|---|---|
| 2 | 0 | + | r |
| 3 | 1 | + | s |
| 5 | 1 | + | rs |
| 7 | 3 | + | 1 |
| 11 | 0 | - | rg |

The four matrices r, s, rs, 1 have absolute basis determinant 3; multiplication by the fifth
supplies the other four dimensions with combined absolute determinant 9, both nonzero modulo
13. Set P = 11 and h = 4. Then W = M_2(F_13), the even part.

It is normalized by every Frobenius, contains the unit, is closed under multiplication, and is
self-annihilating under the perfect cross pairing tau((X+Yg)(X'+Y'g)) = tr(XY' + YX'). All
seven finite tests hold, including transport for arbitrarily large powers.

The verifier asserts what was previously print-only. The unit is excluded from the short
witness <r> at P = 3, h = 1: no scalar multiple of r equals the identity modulo 13.

The p = 11 Frobenius element rg is checked explicitly: conjugation by it preserves the even/odd
decomposition and round-trips on every basis vector, its action equalling that of r because the
central involution cancels.

The flag checks assert that the basis length is even, that the unit lies in the short half, and
that the Gram determinant is a unit modulo q, tested prime by prime, rather than merely plus or
minus one. Short-half isotropy, triple products and closure under multiplication are asserted
for all four instances.

For comparison, P = 3 with h = 1 uniquely selects <r>. It fails normalization by s, because s r s = r^2 and r^2 is not a scalar multiple of r modulo 13 (its top-left entry is -1 while every multiple of r has top-left entry 0), and it excludes the unit. This shows why tests 4 and 7 need their own structural hypotheses.

### 4.5 Minimal counterexamples (N1)

Take A = F_2[C_2] in its regular representation with g^2 = 1, tau(a + bg) = b, h = 1, P = 5. For Q(sqrt(-2)), 3 splits and 5 is inert, so W = <1>. There are exactly five subspaces, and the verifier asserts the full candidate sets, not only their counts:

| Selection tests | Candidates |
|---|---|
| Both tests, perfect trace | <1> |
| Drop low height | <1>, A |
| Drop shortness | {0}, <1>, <g>, <1+g> |
| Augmentation trace tau'(a+bg) = a+b, both tests | <1>, A |

The augmentation pairing has rank one, so both listed lattices have trace-height one. Dimension two is minimal for non-uniqueness with a nonempty witness list: in dimension one an invertible witness spans the whole algebra and forces a unique candidate.

Logical limitation (N0). If height, shortness and equivalence are all trace-independent, changing the trace cannot affect test 6. The augmentation row therefore uses the explicitly declared trace-dependent height. Competitors in test 6 need only satisfy the retained selection tests.

## 5. Arithmetic tensor complexity

### 5.1 Rank versus height (N0/N1)

Let S = Z/l^n, let A be free of rank d over S, and let R be its minimal bilinear multiplication rank over S. Assume a short direct summand of rank h satisfying the perfect finite test 7. Then d = 2h and

```
2h <= R <= 4h^2 - 2h + 1.
```

Proof. Perfect pairing and self-annihilation give d = 2h. Applying the trace to any
multiplication decomposition produces a perfect bilinear form, which requires at least d terms
after residue reduction. For the upper bound choose a basis beginning with 1; compute the
(d-1)^2 off-unit products, the unit product, and the (d-1) sums (x_0 + x_i)(y_0 + y_i).

Subtracting diagonal products recovers every mixed sum, for a total of d^2 - d + 1 = 4h^2 - 2h
+ 1 products.

| Algebra | Short part and trace | h | d | R | Alder-Strassen 2d - t |
|---|---|---|---|---|---|
| (Z/25)[x]/(x^2 - x) | constants, x-coefficient | 1 | 2 | 2 | 2 (t = 2) |
| F_2[C_2] | constants, g-coefficient | 1 | 2 | 3 | 3 (t = 1) |
| M_2(F_2) | <I, E_12>, ordinary trace | 2 | 4 | 7 | 7 (t = 1) |
| five-prime algebra | even part, odd trace | 4 | 8 | 14 | 14 (t = 2) |

Evaluation at 0 and 1 gives rank two in the first row. The second algebra is the dual numbers
with a three-product formula. Strassen gives seven for the third, verified over the integers on
all input pairs with entries in {-1,0,1}.

Evaluation at g = 1 and g = -1 splits the last row into two matrix blocks, giving fourteen
products with exact interpolation modulo 13, the inverse of 2 modulo 13 being 7. The classical
Alder-Strassen bound R >= 2d - t over a field, with t the number of maximal two-sided ideals,
gives the last column, and the verifier asserts each inequality.

For the first three rows the upper bound at h - 1 is strictly below R (1 < 2, 1 < 3, 3 < 7), so
those heights are minimal for the bound. Reduction and integral Strassen also give rank seven
for M_2(S) at every level, independently of flag existence.

### 5.2 Sharp conditional moving-leg bound (N1)

Rank alone forces no leg complexity: the two original definitions assign no scalar
multiplication gates to geometric legs, and an unrelated two-leg excursion is possible for
arbitrarily large algebra rank. Impose the following additional compatibility rule.

Use N binary jet coordinates over Q; each newly active coordinate allows one scalar product of
two homogeneous linear forms in the inputs, of degree (1,1) in the input pair; linear
processing and storage are free. The homogeneity restriction is what lets the gate count bound
the rank, since a gate multiplying stored degree-two values would escape the count.

Under this rule,

```
R <= sum_{i,j} max(lambda_ij, 0) <= N floor(m/2),   m_min = 2 ceil(R/N).
```

Every binary path returns to zero by the end of the chain: each activation pairs with a later
deactivation, so each coordinate activates at most floor(m/2) times in m steps. This proves the
capacity bound. Alternating all coordinates on and off in batches schedules an optimal
decomposition, proving sharpness.

The verifier checks minimality in both directions for every pair (R, n) with R in {2,3,7,14}
and n in {1,2,3,4}: the zero-mask gain reaches R exactly at step m = 2 ceil(R/n), never
earlier, and never exceeds n floor(i/2) at step i. The table of section 5.1 uses N = h,
interpreting a basis of the dual of A/W as formal rational coordinate labels; arithmetic
remains over S.

This scheduling rule is additional structure, and the unique constant finite height family
itself has no scale jumps.

## 6. Verification

Two engines recompute every claim with exact integer arithmetic, no floats and no bare asserts,
so the -O flag changes nothing. The primary engine uses forward set dynamics for paths,
cofactor determinants, square-set Legendre symbols and dict dynamic programming for schedules.

The independent oracle shares no code with it: backward search from the goal state for paths,
the Leibniz permutation expansion for determinants, a Sylvester resultant for the cubic
discriminant, Euler's criterion for Legendre symbols, polynomial reduction for the algebra
products, and nullspace ranks for solution spaces.

Both emit byte-identical certificates under -I -B, -I -O -B and -I -B -W error.

The mutation suite injects fourteen paired semantic faults, one per engine at the same semantic
point, and every fault is rejected with its expected reason in both engines. Fourteen damaged
certificates are rejected.

Twenty-eight injected exceptions classify as crashes and never as kills, so crash_as_kill is
zero, and a falsified scoring that claims crashes as kills detects all 28, which shows the
classifier discriminates. Two live crash controls confirm the same behaviour on unmodified
stage anchors.

## 7. Remaining gap (N2)

The missing infinite theorem would construct a comparison preserving the actual local fibres,
their exponent calculus, trace-polarized Gaussian tensor filtrations and the Frobenius action,
while specifying how generic equivalence retains or discards compact moving-leg defects.

The finite construction isolates where additional information enters: the geometric side
supplies path conservation, the arithmetic side supplies height saturation, normalization and
trace polarity, and the conditional complexity theorem connects them once multiplication gates
receive explicit geometric meaning.

No equivalence of the two original shtuka definitions, and no identification with integral
spectral geometry, is established here.
