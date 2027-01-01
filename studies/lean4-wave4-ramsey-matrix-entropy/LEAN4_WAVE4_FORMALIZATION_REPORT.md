# Formalization report

Status is `uncompiled_source`. All five upstream declarations have active proof
bodies without added hypotheses. No elaborator, compiler or
independent kernel checker has run on these sources. The source review and
numerical certificates do not certify successful compilation.

## Statement inventory

Reference paths are relative to the upstream ComparatorChallenges directory at revision `a2bbc6fd`.
The input arguments are the two supplied mathematical notes, `COMPARATOR_WAVE6_FULL_SOLVES.md`
sections 1 to 6 and `COMPARATOR_TITANS_SOLVES.md` sections A and B. Each proof file preserves the
original imports, base definitions and target scope.

The first three modules redeclare common names and must be checked individually. They cannot all be
imported into one environment.

| Original source and lines | Active theorem in the corresponding Proof.lean file | Proof header lines |
| --- | --- | --- |
| EuclideanRamseyTransitive.lean 19-25 | `subset_of_finite_transitive_ramsey` | 614-619 |
| EuclideanRamseyQuadratic.lean 31-38 | `spherical_quadraticIndependent_ramsey_all` | 2561-2567 |
| EuclideanRamseyCircle.lean 21-24 | `at_most_five_circle_points_ramsey` | 2687-2689 |
| MatrixRemoval.lean 63-71 | `no_polynomial_removal_bound` | 1116-1123 |
| MetricEntropyDuality.lean 45-53 | `exists_entropy_duality_counterexample_with_covers` | 941-948 |

Both geometric targets call the shared real-row lemma with the
source declaration `AffineLift.tensorToScales`. The construction goes
through `finiteLift`, `halving`, `smoothing_of_halving` and
`tensorToScales_of_smoothing`. Neither target has a lift parameter.
The shared sections are repeated so each original import list suffices.

## Source design

**Finite transitive configurations.** `OrbitWords.Fixed` quantifies over palettes after the activity
has been fixed. The slot induction uses profiles indexed by the unfilled arguments and a second set
of profiles over raw words. A weighted count makes substitution multiplicative.

The template induction distinguishes one more letter at a time, using permutations in each of two
shorter words and a possible swap. The stabilizer step reads the inverse image of a point. Its
recursive call is on a strict subtype. The regular case transfers to finite actions.

Orthogonal blocks of size equal to the input dimension, divided by the square root of the activity,
preserve squared distances. A trailing zero makes the dimension positive even for zero-dimensional
input.

**Quadratic and circle configurations.** An explicit right inverse transports ordered row
independence into the reals. An adjugate in the tensor ring lifts the sphere equation without
dividing by a possibly noninvertible determinant. The plane argument uses the squared norm of a
difference of two scaled chords to prove noncollinearity.

Each of two lines kills at most two other labels. Their ordered product tests the coefficient of a
distinguished row.

The shared `AffineLift.finiteLift` argument replaces the Laurent ring calculation. Quotient the
moment and marginal space by the rational span of the affine atoms. In the quotient a quadratic
function of a row is a sum of functions of its evaluations. Difference along a direction in another
label's kernel to eliminate its contribution.

Dilation by two successively removes degrees above two. Polarization is rational bilinear, so the
tensor equations annihilate the target in the quotient. Repeated labels are grouped by their images.
This gives exact rational masses with the target signed moment and zero projected measures.

The contraction argument in `AffineLift.halving` uses rational separation, an invariant mean and
real polarization. The details are below. Iteration makes the loss strictly smaller than any
positive tolerance. `clearLaw` clears denominators and separates positive and negative masses.

Equal fibers give permutations and Lagrange's identity supplies a common correction of the two
energies. The resulting small squared scale and the unit scale can be mixed using a partition fixed
before the coloring. The Hales-Jewett line determines which blocks to permute. The finite orbit
lemma preserves each color under that permutation.

**Ordered matrix removal.** The proof uses a chain of signed layers meeting at the leaf, with
separate dummy blocks. At depth $h$, put $m=2^h$, $d=516h+2$ and $n=dm$. The original host forces
the two positions at index 64 to represent the same underlying point. Forgetting this row index
injects copies into a set of size $n^{131}$.

For edits, the protected selections use offsets $x,y,x+y$ modulo $m$. A changed protected cell
identifies at most one selection. A safe selection would propagate the positive root bit through the
shared layer to the opposite root. Hence a free repair costs at least $m^2$ cells. The sentinel
cannot lower that bound. Use $\varepsilon=d^{-2}$.

Choosing depth with $d^{2\lceil C\rceil}<c2^h$ gives $1<c\varepsilon^C n$, including for nonintegral
positive $C$. This weaker count than the original exact edit profile suffices for the strict target.

**Entropy duality.** The four imports and universe declaration are preserved. The construction uses
stacked integer projections instead of finite-field determinants. A projection collision fixes one
free coefficient. Charge the collisions and the union of inherited excluded sets against the
deletion budget. The remaining labels exclude short walks.

At each level store labels of heavy pivots and approximate their signed weights using a compact net
whose dimension is fixed before choosing the alphabet size. The change in ball indicators
telescopes. Code collisions define symmetric closed slabs inside the closed ball of radius three. A
smaller ball proves interior. Compactness gives a primal cover.

Representatives in code fibers give a dual cover. The separated rows force a lower bound on every
primal cover. The strict bound $N_D^{\lceil b\rceil}<N_P$ precedes the use of logarithms. A minimal
cover of a set containing zero must have positive size.

## How the loss contraction works

The two geometric sources share this alternative to the large-box
convolution estimate in the supplied notes. All laws are finite rational
combinations. For a row $w=(t,u)$ the affine evaluation is
$e_i(w)=t+a_i\cdot u$. Write

$$

 A(w)=\big(x\mapsto (u\cdot x)^2,\ (\delta_{e_i(w)})_i\big),\qquad
 T=\big(x\mapsto \|x\|^2,\ 0\big).

$$

Let $A\nu=\sum_w\nu_w A(w)$ and write
$p(\nu)=\sum_w\max(-\nu_w,0)\|u_w\|^2$ for the loss.
The original law $\mu$ from `finiteLift` satisfies $A\mu=T$.

### Rational separation

Suppose every representation has loss at least $\varepsilon>0$.
On pairs $(\nu,q)$ of a law and a rational scalar, take
$D(\nu,q)=A\nu-qT$ and $f(\nu,q)=q\varepsilon$.
On $\ker D$, the inequality $f(\nu,q)\le p(\nu)$ follows by dividing
by $q$ when $q>0$, and by nonnegativity when $q\le0$.
The source proves subadditivity on a common finite support and positive
rational homogeneity coefficient by coefficient.

In `qExtendStep`, a dominated functional $g$ on a subspace $V$ can
assign an outside vector $y$ any value between the two sets of bounds

$$

 g(x)-p(x-y)\quad\text{and}\quad p(z+y)-g(z),\qquad x,z\in V,

$$

where the cost ignores the scalar coordinate. Each lower bound is at
most each upper bound by subadditivity. Ordered completeness gives an
intermediate value. Scaling the positive and negative directions verifies
domination on the enlarged subspace. In `qExtend`, the supremum of a
nonempty chain of partial maps agrees with each member on its domain.
Zorn's lemma gives an extension $F$ to the whole space.

Since $F-f$ vanishes on $\ker D$, `qFactor` descends it through the
quotient to the range of $D$ and extends linearly to the ambient space.
The result $P$ satisfies

$$

 P(A\nu-qT)+q\varepsilon\le p(\nu).

$$

Setting $\nu=0$ and $q=\pm1$ gives $P(T)=\varepsilon$.
Using each sign of a single atom with $q=0$ gives
$-\|u\|^2\le P(A(t,u))\le0$. This is `qSeparate`.

### Invariant averaging and differences

`InterceptMean` uses linear averaging operators preserving uniform upper bounds and commuting with
translations. Call a bounded function small if, after any earlier such operator, each scalar
multiple can be averaged to lie uniformly below any prescribed positive tolerance. Two successive
averages with half the tolerance prove closure under addition.

For a translated difference $f(x+h)-f(x)$ the average over $N$ consecutive multiples of $h$
telescopes, with error bounded by $2\|f\|_\infty/N$. This also works after any earlier averaging and
rescaling. A small function has nonnegative supremum, since otherwise averaging its negative would
preserve a strictly positive lower bound.

Mathlib's real dominated extension theorem extends zero on this subspace under the supremum
functional. The resulting mean fixes constants, respects both bounds and annihilates bounded
translation differences. Its arbitrary linear extension to all functions is used only with bounded
inputs for these estimates.

Let $g(w)$ be the mean of $P(A(w+(t,0)))$ in $t$. Every common intercept translation carries zero
marginals to zero marginals and preserves the moment. Thus `qTranslate` and linearity give
$\sum_w\mu_w g(w)=P(T)$. The interval bounds on the atoms persist. The complete function of the
intercept is bounded. Its individual marginal summands need not be.

In `qEliminate` each row increment $v$ can be corrected by the intercept $-e_i(v)$ before
differencing the complete function. Invariance leaves the averaged difference unchanged, while the
summand at label $i$ cancels. After eliminating all labels, the remaining quadratic moment has
vanishing third differences.

Consequently $g$ has vanishing mixed differences of order $3+s$.

### Real quadratic descent and trace

Assume order $m+1$ differences vanish with $m\ge3$. By `vanTrim`, $2^m g(w)-g(2w)$ has vanishing
order $m$ differences. For the family $g(2^k w)$ each fixed order $m$ difference therefore grows by
a factor $2^m$ at every step. The absolute value is bounded by a constant times $4^k$ because only
finitely many row values enter that difference.

`qGrowthDiff` and `qDegree` force it to vanish. Iteration gives order three. Now $4g(w)-g(2w)$ is
additive and vanishes at zero. Under repeated halving it scales by $1/2$ and is bounded at rate
$1/4$, so it vanishes by `qDouble`.

The polarization $B(x,y)=g(x+y)-g(x)-g(y)$ is additive in each input.
`qExpand` uses the growth bound to give local boundedness, continuity
and real linearity in the first input. Symmetry gives the second input.
The intercept axis drops out by boundedness along the entire axis.
`qMoment` polarizes $A\mu=T$ to give
$\sum_w\mu_w u_{wi}u_{wj}=\delta_{ij}$. For the gradient basis $e_i$,
`qDescent` now yields

$$

 2P(T)=2\sum_w\mu_w g(w)=\sum_i B(e_i,e_i)=2\sum_i g(e_i)\le0.

$$

This contradicts the positive separation. For positive initial loss,
take half of it as the proposed lower bound. For zero initial loss,
retain the original law. Finally `qNormalize` coarsens every marginal
to value zero, proving that subtraction of the total mass at the zero
row preserves the target. The correction costs zero, even with no labels.
This completes the source argument for `halving`.

## Verification boundary

The static checker pins the supplied source hashes, declaration contexts and header texts. It also
checks shared source blocks, delimiters, forbidden tokens, declaration scopes and mutations.

It tests template refinement through five letters, cut weights through length 16, rational circle
separation, signed fibers, trace correction, degree trimming and a finite telescoping convolution.
The dual tests check the two extension bounds, positive scaling, translation averages, dyadic degree
and a signed trace.

They reject incorrect signs, a lost moment and extra polynomial terms. The matrix tests use all
layer roles through depth five and all intermediate bit strings through depth four. For the entropy
example take $a=21/20$, $b=2$ and a ten-dimensional cube of radius $21/20$. The sign centers cover
it and its corners are separated.

For a polar vector with largest absolute coordinate $t$, subtract the signed axis of magnitude
$1/10$ there. The residual mass is at most $\min(10t,1)-t+|t-1/10|$. Testing both linear segments
gives the scaled polar bound and $20^2<2^{10}$. This example alone covers only one pair of
parameters.

Run `python3 -B verify_lean4_wave4_static.py --strict` and `python3 -B
verify_lean4_wave4_independent.py --strict`. Both require active upstream targets. Without the
reference directory only the live upstream comparison is omitted. The source checks do not validate
deduction, termination, implicit arguments, tactic success or imported dependencies.

In particular the partial-map coercions, tensor calculations, finite sums and tactic resource limits
still need elaboration checks. All five sources await separate serialized builds and fresh kernel
verification.

## Reproduction

For each script run the ordinary and strict commands under the four flag
sets below, once in the package directory and once in a temporary directory
with only the five proof files and two scripts. The hash seeds were 39,
156, 273 and 390 respectively. Isolated mode ignores environment settings.

| Interpreter flags | Expected status | Standard error | Bytecode files |
| --- | --- | --- | --- |
| `-B` | 0 | 0 B | 0 |
| `-B -O` | 0 | 0 B | 0 |
| `-B -OO` | 0 | 0 B | 0 |
| `-B -I -S` | 0 | 0 B | 0 |

The 32 invocations met those conditions. Output bytes agreed within
each script across flags, reference availability and strictness.
Run `sha256sum -c SHA256SUMS.txt` to check the complete source package.
