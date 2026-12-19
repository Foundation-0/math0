# Why finite certificates decide these questions

## What information about the roots is actually needed?

Count the turns of a complex number as a *real* parameter runs along the
imaginary axis. Put $p(iw)=U(w)+iV(w)$ with real polynomials $U,V$.
For a root $\alpha+i\beta$ off that axis, the corresponding factor
contributes

$$
\frac{d}{dw}\arg(iw-\alpha-i\beta)
=\frac{-\alpha}{\alpha^2+(w-\beta)^2}.
$$

Its integral from minus to plus infinity is $+\pi$ for a left root and
$-\pi$ for a right root. The total change divided by $\pi$ is thus
$n_L-n_R$. Strict stability asks for the maximum possible value $n$,
with no axis roots. A common real zero of $U,V$ immediately precludes
this. Even a shared quadratic factor without real roots precludes
strict stability because it gives roots reflected across the imaginary axis.

### From phase to a rational form

The slope $V/U$ records phase modulo $\pi$. Its jumps, counted with
orientation, restore the missing turns. For clarity rotate $(U,V)$ by
a constant real change $(U+tV,V-tU)$ with rational $t$, if necessary
so that the first component has degree $n$ and simple zeros. For a
coprime pair a generic choice works. The change scales the form below by
$1+t^2$ and preserves winding. At infinity the two limiting slopes agree.
Each passage of the slope from $+\infty$ to $-\infty$ adds one,
the reverse subtracts one. This is the Cauchy index with that convention.

In the monomial basis of degrees 0 through $n-1$, consider the symmetric
Hermite–Bézout form defined by the coefficients of

$$
H(x,y)=\frac{V(x)U(y)-U(x)V(y)}{x-y}.
$$

At distinct zeros of $U$ the off-diagonal evaluations vanish. At a
real zero $r$ the diagonal is $-V(r)U'(r)$, with exactly the sign
of the oriented passage. A conjugate pair of nonreal zeros gives a real
two-dimensional block of signature zero by taking real and imaginary
parts of the evaluation vectors. The Vandermonde change is invertible.
So the signature gives the index and strict stability gives a positive
definite form. A common factor makes this form singular. This explains why
rational operations can suffice even for irrational roots.

### Two ways to eliminate

Write $b_j=a_{n-j}$ after making the leading coefficient positive and
extend by zero outside the index range. The leading Hurwitz minors are
$\Delta_k=\det[b_{2j-i}]_{1\le i,j\le k}$. The first two Routh
rows are the alternating subsequences of $b$. With previous rows
$T,B$, the next entry at column $j$ is
$T_{j+1}-(T_0/B_0)B_{j+1}$. This is the remainder operation on the
odd and even parts, or equivalently elimination of the shifted rows of
the Hurwitz matrix. Successive first entries are

$$
b_0,\quad \Delta_1,\quad \Delta_2/\Delta_1,\quad
\ldots,\quad \Delta_n/\Delta_{n-1}.
$$

The Routh–Hurwitz criterion requires every entry positive. At a first
zero pivot some required minor has already vanished. Stopping there
answers the strict question, even though counting right roots in a
singular table would require extra rules.

The independent Liénard–Chipart criterion uses all positive coefficients
and just the odd leading minors. Real stable factors consist of positive
linear factors and quadratics with positive coefficients. The classical
criterion supplies sufficiency of the reduced list. The second checker
builds the minors directly. A Bareiss step replaces a trailing entry by
the determinant of its bordered two-by-two block divided by the previous
pivot. The determinant condensation identity makes these divisions exact
after clearing denominators. Python checks the integer remainders and
undoes the scale to power $k$. C computes the same identities in reduced
rational arithmetic. No Routh entries feed the minor test.

### The unit disk

For a real degree-$d$ polynomial set $p^*(z)=z^dp(1/z)$.
A strict disk polynomial must satisfy $|a_0|<|a_d|$ by its root product.
The paired Jury–Marden rows reduce it to

$$
q(z)=\frac{a_dp(z)-a_0p^*(z)}{z}.
$$

On the unit circle the reflected polynomial has the same modulus. A circle
zero persists in the reduced row. In its absence the first term strictly
dominates and Rouché's theorem gives the same number of interior zeros
before removing the zero at the origin. This proves equivalence one row
at a time. Python removes integer content. C scales each row to monic.

Independently, $s=(z-1)/(z+1)$ has real part
$(|z|^2-1)/|z+1|^2$. The polynomial
$(1-s)^np((1+s)/(1-s))$ has leading coefficient $(-1)^np(-1)$.
A degree drop signals a forbidden root at −1. At $s=1$ its value is
$2^na_n$, so denominator clearing adds no finite root. One implementation
uses binomial sums, the other homogeneous Horner steps.

## Why four corners can certify infinitely many polynomials

For fixed $w>0$, the real part uses only even coefficients, and the
imaginary part only odd coefficients. Independent intervals therefore
give an axis-aligned rectangle of values in the complex plane, the
Mikhailov value set. The signs of the successive powers of $i$
give four alternating endpoint patterns, independent of frequency.
They describe the four corner curves for all $w$.

The crucial step is excluding a zero on a **side**. If all four corners
are Hurwitz, each corner has strictly increasing argument by the derivative
above. Two corners forming a horizontal side share the very same imaginary
part $y(w)$. At $y=0$ the phase derivative is $y'/x>0$. Both
real parts must have the same sign, so their segment misses zero. For a
vertical side use $-x'/y>0$ at $x=0$. The argument also covers
collapsed sides. At zero frequency every value is positive. By continuity
the origin cannot enter without a first boundary contact. Negative
frequencies follow by conjugation.

The coefficient box is connected and its leading coefficient stays
positive and bounded away from zero. Roots cannot escape through infinity
or cross the imaginary axis. The stable root count therefore extends
from one corner to the entire box. Necessity follows because all four
corners belong to it. Four is a uniform sufficient list. Low degree or
degenerate boxes can have redundant tests. Counting binary vertices in
the examples is a separate finite check.

### One bad vertex, and what changes with dependence

For positive cubics stability reduces to
$f=a_1a_2-a_0a_3>0$. Fix lower vector $(1,2,2,1)$ and upper vector
$(h,3,3,2)$. The smallest $f$ is $4-2h$ at corner 3. For
$h=3/2$ the whole box is stable. For $h=2$ this single corner is

$$
2+2s+2s^2+2s^3=2(1+s)(1+s^2).
$$

It vanishes at $i$, and every other vertex is strict. At $h=5/2$
the corner has two right roots by the two Routh sign changes. Every
other vertex has $f\ge1$. Another record has the boundary factor
$(s+1)(s^2+2)$. Evaluation works in the basis $(1,iw)$ by replacing
$(iw)^2$ with $-w^2$, requiring no square root.

Coupling changes the value set. On the line from $(1,2,2,1)$ to
$(5,3,3,9/8)$, $f(t)=3-t/8+t^2/2$. Its minimum on the unit interval
is $383/128$ at $1/8$. The enclosing box includes the unattainable
corner $(5,2,2,9/8)$, which fails. Thus a successful enclosing-box
test remains sufficient for a subset, while failure can be inconclusive.

Conversely the segment from $(1,5/4,5/4,1)$ to
$(19/2,13/4,13/4,1)$ has
$f(t)=9/16-7t/2+4t^2$. Its endpoints give $9/16,17/16$, yet at
$7/16$ it gives $-13/64$. Testing just the two realizable parameter
vertices would certify a false conclusion. An initial hand label for this
example missed the second failing box corner. Its determinant is
$65/16-19/2<0$. Both verifiers rejected that label, and the record
now carries the four exact signs $(1,0,0,1)$.

## What can rounding change?

With $R=2^{16}$ and $d=\pm2^{-39}$, the factorization
$(s+R)(s^2+ds+R^2)$ gives a pair with real part $-d/2$.
The only perturbations to $(R^3,R^2,R,1)$ are $Rd,d$. Each is
smaller in magnitude than half the smaller neighboring binary64 gap at
its power of two. Both companions thus round to the same marginal problem.
Any deterministic binary verdict using only those rounded entries must
misclassify at least one of the originals.

The two strict reversals go further. Let $p(s)=s^3+3s^2+xs+c$,
$u=3x-c$, and $q$ the nearest binary64 value to $x$.

| $c$ | Exact $u$ | $q\,2^{52}$ | Stored $3q-c$ | Correctly rounded real part of stored pair |
|---|---|---|---|---|
| 4 | $2^{-55}$ | 6004799503160661 | $-2^{-52}$ | $+6973315552057542/2^{109}$ |
| 5 | $-2^{-55}$ | 7505999378950827 | $2^{-52}$ | $-6755399441055744/2^{109}$ |

Here $u=\Delta_2$. Both $x$ lie in the interior of their rounding
cells in $(1,2)$. Consider the monic companion with columns
$(0,1,0)^T,(0,0,1)^T,(-c,-q,-3)^T$. The following real-part calculation
is specific to these cubics. It models round-to-nearest binary64 operations
by exact integer inequalities. No library benchmark is implied.

Write the isolated real eigenvalue as $-3+t$. Put $h=9+q$ and
$v=3q-c$, exactly representable by a single fused multiply-add. The
shifted equation is $t^3-6t^2+ht-v=0$. At $\pm2^{-55}$ the linear
term dominates the constant and nonlinear terms. The derivative is
positive throughout that tiny interval, so a root $t_*$ there has
sign $v$. The remaining factor is
$s^2+t_*s+c/(3-t_*)$, whose discriminant is negative.
The paired real part is exactly $-t_*/2$.

One Newton step from zero with a rounded derivative gives
$t_1=\operatorname{RN}(v/\operatorname{RN}(h))$. The stored integers
$D,N$ encode $\operatorname{RN}(h)=D/2^{52}$ and
$|t_1|=N/2^{108}$. Write $H=2^{52}h$. The integers are interior to
their binades and satisfy

$$
8\mid D,\quad |H-D|<4,\quad
2|DN-2^{108}|<D,\quad 4|HN-2^{108}|<H.
$$

The first three conditions prove the two rounding steps. The last gives
$|t_1-v/h|<2^{-110}$. Also
$|t_*-v/h|=|6t_*^2-t_*^3|/h<2^{-110}$.
Together these give less than half a spacing at $t_1$. Halving is
exact, so even correctly rounded real parts of this stored matrix give
the opposite stability verdict for the rational input. No assumption
about a particular general-purpose eigensolver is needed.

## Why one invisible mode blocks feedback

Let $W=[B,AB,\ldots,A^{n-1}B]$. Cayley–Hamilton makes its range
invariant under $A$. If this is a proper subspace then the annihilator
is nonzero and invariant under the transpose. Over the complex numbers it
contains a left eigenvector $v^TA=\lambda v^T$ with $v^TB=0$.
Conversely such a vector kills every block of $W$, or equivalently
annihilates the PBH pencil $[\lambda I-A\mid B]$. Transposing the
system and swapping input with output gives the observability criterion.
The two criteria agree on *full rank*. A deficient Kalman rank need not
equal an individual deficient pencil rank.

Checking only a supplied list of rational eigenvalues can miss a mode.
The records prove that the product of all supplied linear factors, with
multiplicity, equals the characteristic polynomial. A nonsplit spectrum
is outside this certificate class. Python uses elimination on $W$
and the order of the zero root in the characteristic polynomial of
$MM^T$ for each PBH block $M$. This works because real Gram
matrices are symmetric and their nullity equals the row deficiency of
$M$. C directly reduces the pencils. The complete factorization
condition also tests repeated eigenvalues and defective systems.

For $A=\begin{bmatrix}1&2\\0&-1\end{bmatrix}$,
$B=(1,-1)^T$, $C=(1,0)$, the ranks are 1 and 2. At $\lambda=1$
the PBH ranks are 1 and 2, and at −1 both are 2. The vector
$v^T=(1,1)$ gives $v^T(A-BK)=v^T$ for *every* $K$. No feedback
gain can move that unstable pole.

For a controllable single-input pair the last coordinate of the Krylov
basis instead supplies Ackermann's formula
$K=e_n^TW^{-1}\phi(A)$ for a monic degree-$n$ target $\phi$.
Indeed $e_n^TW^{-1}A^jB$ vanishes up to $j=n-2$ and equals 1
at the next power. These identities put the system in controllable
companion coordinates where the feedback sets the characteristic
coefficients. Both implementations recompute $\det(sI-A+BK)$.
For the double integrator, target $s^2+3s+2$ gives $K=(2,3)$.

## Why storage proves optimality and a uniform gain bound

Write $V(x)=x^TPx$, $F=A-BK$ and
$L=x^TQx+u^TRu$. For regulators require symmetric $P,Q,R\succ0$.
The continuous gain solves $RK=B^TP$. With this gain the equation

$$
A^TP+PA-PBR^{-1}B^TP+Q=0
$$

is precisely the coefficient identity making
$L+\dot V=(u+Kx)^TR(u+Kx)$.
For discrete time put $S=R+B^TPB\succ0$ and solve
$SK=B^TPA$. The discrete equation

$$
P=Q+A^TPA-A^TPBS^{-1}B^TPA
$$

gives $L+V(Ax+Bu)-V(x)=(u+Kx)^TS(u+Kx)$.
At $u=-Kx$, the positive matrix $Q+K^TRK$ equals
$-F^TP-PF$ or $P-F^TPF$. Testing on an eigenvector proves
strict closed-loop stability. Integrating or summing proves optimality
since finite-cost trajectories have vanishing terminal storage under
these strict costs. For continuous time, both $x$ and $\dot x$
are square-integrable, so $V$ has integrable derivative and its
limit is zero. C tests stationarity and the reduced Riccati equation.
Python solves for the gain and compares the closed-loop storage decrease
with the stage cost.

Two worked records share $P=\begin{bmatrix}2&1\\1&2\end{bmatrix}$
with pivots $(2,3/2)$ and $R=1$. The double integrator with
$Q=\operatorname{diag}(1,2)$ gives the continuous gain $(1,2)$.
The discrete plant with rows $(1,1/2),(0,1/2)$ and $B=(1,1)^T$
has $S=7$ and gain $(3/7,3/7)$. Both residuals vanish exactly.

### From a supremum to a finite inequality

Take the strictly proper continuous system $\dot x=Ax+Bu$,
$y=Cx$, with zero feedthrough and $\gamma>0$. Seek a symmetric
positive $P$ such that

$$
\begin{bmatrix} A^TP+PA+C^TC & PB \\ B^TP & -\gamma^2 I \end{bmatrix}
\prec0.
$$

The quadratic form is $\dot V+\|y\|^2-\gamma^2\|u\|^2$.
Completing the square in $u$, or taking a Schur complement, reduces
this linear matrix inequality to strict negativity of

$$
E=A^TP+PA+C^TC+\gamma^{-2}PBB^TP.
$$

It implies $A^TP+PA\prec0$, hence internal stability. The strict
block inequality gives a uniform positive gap $\epsilon I$.
At any real frequency substitute $x=(iwI-A)^{-1}Bu$ using complex
vectors and conjugate transposes. The storage term becomes
$2\operatorname{Re}(x^*Piwx)=0$. For every nonzero $u$,

$$
\|C(iwI-A)^{-1}Bu\|^2
\le (\gamma^2-\epsilon)\|u\|^2 .
$$

This uniform gap survives the supremum. A merely pointwise strict
inequality would need another argument. For the triangular example
$G(s)=1/((s+2)(s+1))$, $P=I$, $\gamma=1$, the pivots of
$-E$ are $3,2/3$. For $G(s)=1/(s+1)$, $P=1$, the pivot
$1-\gamma^{-2}$ distinguishes equality at 1 from the valid bound
$1+2^{-60}$.

The algebraic stopping point is congruence. In a symmetric elimination
step with leading pivot $d$, subtracting the corresponding multiples
of its row and column splits off $d$ and its Schur complement.
Iteration gives $LDL^T$. All pivots must be strictly positive for
$P$ and $-E$. An asymmetric matrix or a zero pivot fails.
For fixed gain bound the block matrix is affine in the storage variables.
The positive semidefinite cone is self-dual under the trace pairing
because testing against $xx^T$ recovers every quadratic form.
This is the convex structure behind storage certificates and the
bounded-real lemma. The checker establishes the sufficient direction
by a feasible rational point. Failure of a supplied point proves no
infeasibility, and no dual optimum or frequency sweep is assumed.

## Evidence and novelty

**N0.** The root criteria, interval theorem, PBH equivalence, placement
formula, Lyapunov identities, regulators and bounded-real lemma are
classical results. The constructions use elementary factorization,
congruence and rounding cells. There is no new theorem or priority claim.

**N1, local artifact only.** The paired verifiers, exact reversal records,
matched interval and affine examples, and reproducible coordinate faults
are the engineering contribution here. No external literature comparison
was performed. This label refers only to work in this repository.

Proofs over a continuous box or all frequencies depend on the stated
hypotheses. The grid, replay and mutation counts refer only to their
specified finite populations. Two independent algorithms can still share
a mistaken problem specification. Analytic controls, equivalent changes
of coordinates and direct substitution test that separate failure mode.
