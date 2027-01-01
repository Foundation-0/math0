# A compact rotation detecting halting

We use the definitions from openai/math, ForcedNavierStokesComputation.lean
lines 6-204. The mathematical claim on lines 206-229 uses an open observer.
The repeated field can be zero, since the statement imposes no decoding
requirement on the repeated part of the motion. Peer review suggested
encoding the first stopping time in the amplitude so that a nonhalting
input leaves the particle on the boundary of the open observer.

## Machine and signal

Start at the specified initial configuration. Freeze the machine at a
missing transition. Let $N$ be the first index with transition absent, if
any. Take $h=2^{-N-1}$ in that case and $h=0$ otherwise. Each legal step
has only one successor. Induction along any successful path identifies its
endpoint with the iterate at its length. Induction on time in the other
direction gives reachability of every frozen iterate. Hence $0\le h\le1/2$
and $h>0$ is equivalent to the given halting condition, including $N=0$.

For accuracy $2^{-j}$ test indices $0,\ldots,j$. Return the exact dyadic
if a first stop is seen, otherwise zero. An unseen finite $N$ gives
$2^{-N-1}\le2^{-j-2}$. This computation is uniform. Decode the outer pair of
machine number and list of symbols, and the inner tuple of state and symbol
bounds, initial state, blank and nested table of optional triples. These
are the products, lists and options of naturals on lines 45-57. Use default values
for failed decodes, an empty row for a missing state and a missing
transition for an out-of-range column. These choices make the bounded
simulation total on arbitrary natural numbers. On actual codes decoding
is inverse to encoding, and the ordered lists enumerate exactly the indices of the original table. Use
an integer head and a finite list of writes, latest first. If absent,
read the original input at a nonnegative in-range position and the blank
elsewhere. Inductively this agrees pointwise with Function.update in the
source. This does not require deciding unbounded halting.

## Fields and trajectories

Use
\[
 E(s)=\begin{cases}\exp(-1/s)&s>0\\0&s\le0,\end{cases}
 \quad S(t)=\frac{E(t)}{E(t)+E(1-t)},\quad
 A(t)=(\pi/2+h)S(t),\quad d=A'.
\]
For $s>0$, $E^{(j)}(s)=P_j(1/s)e^{-1/s}$, with
$P_0=1$, $P_{j+1}(u)=u^2(P_j(u)-P_j'(u))$ by differentiation.
Each expression and its quotient by $s$ tend to zero at $0+$ by exponential
decay. Induction gives smoothness and zero derivatives there. The denominator
of $S$ is at least $e^{-2}>1/9$ since one argument is at least $1/2$.
Here $e<3$ follows by the factorial series. Thus $0\le S\le1$,
$S=0$ on $t\le0$, $S=1$ on $t\ge1$, and every derivative of $d$ vanishes
on both closed rays.

Write $r=x-(2,0,0)=(X,Y,Z)$, $q=X^2+Y^2+Z^2$,
$Jr=(-Y,X,0)$ and $c(q)=e E(5-q)$. Define
\[
 U(t,x)=d(t)c(q)Jr,\qquad p=0,\qquad
 f_0=U_t+(U\cdot\nabla)U,\quad f_1=-\Delta U,\quad f=f_0+\nu f_1.
\]
The fields depend on the machine and input through $h$. They are globally
smooth. At $t\ge0$ ordinary derivatives agree with those within the right
half-line including at zero. At $t<0$ a time derivative within that
half-line is zero since the point is outside its closure. Thus all iterated
mixed derivatives on the required domain agree with ordinary derivatives.
All fields and their derivatives vanish for $t\ge1$, $t\le0$ or $q\ge5$.
This gives zero data, common compact support in space, bounded mixed
derivatives and period one after time one. In the specified sup norm
$\|x\|>5$ implies $q>5$, so the radius may be fixed to 5. Set
$\mathrm{repeated}(M)(t)=0$ for all real $t$.

Since $r\cdot Jr=0$ and $\operatorname{tr}J=0$, the divergence vanishes.
The convection term is $d^2c^2(-X,-Y,0)$ because the tangential derivative
of $q$ is zero. The Laplacian is $d(4qc''+10c')Jr$ by the product rule and
$\Delta q=6$. Thus $-\nabla p+\nu\Delta U+f$ equals $U_t+(U\cdot\nabla)U$
for every $\nu$.

For a starting label $a$ rotate around the vertical line through $(2,0,0)$
by angle $A(t)c(q(a))$, keeping height fixed. This starts at the identity
and preserves $q$, so differentiation gives the velocity at the current
point for every label, including the axis and exterior. For the fixed
label $q=4$ and $c(4)=1$. Its coordinates are $(2+2\cos A,2\sin A,0)$.
If $h=0$ the first coordinate is always at least 2. If $h>0$ then at time
one the position is $(2-2\sin h,2\cos h,0)$ with $0<h\le1/2<\pi/2$,
strictly inside the observer. This proves the equivalence.

## Comparison class and uniqueness

Every spatial derivative is $d(t)$ times a fixed smooth compactly supported
function and so has a continuous representative as an $L^2$-valued curve.
The derivative of the velocity curve in $L^2$ is $d'(t)c(q)Jr$, a
continuous curve agreeing with timeD for nonnegative times. Velocity and
first spatial derivative bounds are global. Zero pressure uses zero gauge.

For any competing solution put $w=u-U$ and $P=p-c_0(t)$ with the competitor's
pressure gauge $c_0$. Euclidean dot products can be used for energy since
$|v|_\infty\le |v|_2\le\sqrt3|v|_\infty$ identifies the two $L^2$ topologies
and their derivative limits. Volume is product Lebesgue measure. Fix any
finite time interval starting at zero. Its slab bounds and the comparison
hypotheses give $w,\partial_iw,\partial_i^2w,w_t,P,\partial_iP$ in spatial
$L^2$ at each time, $u$ bounded and $w$ continuously differentiable into
$L^2$, with the specified one-sided derivative at zero. At each time
subtract the equations to obtain
\[
 w_t+(u\cdot\nabla)w+(w\cdot\nabla)U=-\nabla P+\nu\Delta w,\qquad
 \operatorname{div}w=\operatorname{div}u=0 .
\]
No time derivative of the pressure gauge occurs.

For the energy estimate let $A_0$ bound $\|u(t,x)\|_\infty$ and $B_0$
bound $\|\partial_i U(t,x)\|_\infty$ on this slab for all $i$. For each
pair of component indices, put $a=u_i$, $b=U_i$, $y=\partial_i u_j$,
$d=\partial_i U_j$ and $z=w_j$. Then
\[
 -z(ay-bd) \le
  (A_0^2/(4\nu)+1)z^2+B_0^2(a-b)^2+\nu(y-d)^2 .
\]
Indeed $ay-bd=a(y-d)+(a-b)d$. Complete the square using
$(az+2\nu(y-d))^2\ge0$ and use $|z(a-b)d|\le z^2+B_0^2(a-b)^2$.
After summation the first two terms give $C\sum_j w_j^2$, with
$C=3(A_0^2/(4\nu)+1+B_0^2)$. The last term cancels the integrated
viscous term.

Here is the justification for both integrations by parts. For smooth
$g,k$ with $g,k,\partial_i g,\partial_i k$ in $L^2$, the three products
$gk,g\partial_i k,k\partial_i g$ are integrable by Cauchy-Schwarz.
Hence $\int g\partial_i k=-\int k\partial_i g$. For instance, apply
compactly supported integration by parts with the extra factor
$S((4-|x|_2^2/R^2)/3)$, then let $R$ tend to infinity. Its derivative
is bounded by a constant times $1/R$, and dominated convergence applies
to the two main products. Take $(g,k)=(w_j,\partial_i w_j)$ for diffusion
and $(g,k)=(w_i,P)$ for pressure. The pressure contribution sums to zero
since $\sum_i\partial_i w_i=0$. All four required functions for each
application are in $L^2$ by the comparison assumptions.

Let $\mathcal E(t)=\sum_j\|w_j(t)\|_{L^2}^2$. Each coordinate projection
is a continuous linear map into scalar $L^2$, so its derivative is the
corresponding projection of $w_t$. Differentiating the three squared norms
and using the preceding estimate gives
\[
  \mathcal E'(t)/2=\int\sum_j w_j\partial_t w_j\le C\mathcal E(t).
\]
Thus $e^{-2Ct}\mathcal E(t)$ is nonincreasing and starts at zero. At each
time spatial continuity makes equality pointwise since every open ball
has positive volume. The interval was arbitrary. Equality implies equality
of all spatial derivatives and of the time derivatives within the half-line,
even at zero. Substitution gives $\nabla p=0$. Integration along the
segment between any two points proves the pressure assertion.

## Uniform effective bounds and evaluation

The formal evaluator uses sums of products. An atom has a tag from 0 to 9
and a natural number $m$. The ten values in order are
\[
 -m,\ X,\ Y,\ Z,\ G_m(t),\ G_m(1-t),\ G_m(5-q),\
 B=(E(t)+E(1-t))^{-1},\ e,\ \pi/2+h,
 \qquad G_m(s)=s^{-m}E(s).
\]
Use the value zero for $G_m$ at every nonpositive argument. The empty
sum represents zero and the empty product represents one. Differentiation
uses
\[
 G_m'=G_{m+2}-m G_{m+1},\qquad
 B'=B^2(G_2(1-t)-G_2(t)).
\]
The first formula holds across zero by flatness. The chain rule for
$5-q$ contributes respectively $-2X,-2Y,-2Z$ for the three spatial
directions. On a monomial split off the first factor and apply the
product rule recursively. Concatenate lists to add polynomials and use
all pairs of monomials to multiply them. These finite traversals are
primitive recursive. Start with $(\pi/2+h)G_0(t)B$, differentiate in
time and multiply by $eG_0(5-q)Jr$ to obtain the velocity. Generate the
two force coefficients by their defining operations. Process each mixed
derivative list from last to first. The time rule restricts a full
derivative to the half-line. The space rule differentiates on coordinate
lines and identifies the result with the corresponding value of the
Fréchet derivative, which exists by smoothness. This proves that evaluation
of the generated polynomial gives precisely the requested mixed derivative.

At nonnegative times return zero outside $t\le1$, $\|x\|_\infty\le5$.
All mixed derivatives vanish there by localization. Inside this box
each atom has absolute value bounded by $D_m=m+m!+10$. In fact
$|X|\le7$, $|Y|,|Z|\le5$, $B\le9$, $e<3$, $|\pi/2+h|\le3$ and
$u^m e^{-u}\le m!$ for $u\ge0$ by the exponential series.
For a monomial take the product of $D_m+2$ over its factors. For a
polynomial take the sum $L$ of those products. This bounds its magnitude.
It also bounds its error divided by $\delta$ if every factor is computed
within $\delta\le1$. To see the induction step, write an approximate
product minus an exact one as
$\tilde a(\tilde b-b)+(\tilde a-a)b$. If the remaining product has bound
$K$ and error at most $K\delta$, this is bounded in magnitude by
$(D_m+1)K\delta+K\delta$. Thus $n+L$ bits per atom suffice for $n$ output
bits since $L\le2^L$. Summing the three component bounds gives a computable
integer bound for the vector in the specified norm. The support radius
algorithm always returns 5. These estimates require no efficiency claim.

For rational $s>0$ compute $p=s^{-m}$ exactly and ask for the exponential
at $-1/s$ with as many extra bits as the nonnegative numerator of $p$.
This integer bounds $p$, so the same precision argument applies. For
any rational $x$ and integer $j>|x|$ the interval
\[
 [(1+x/j)^j,\ (1-x/j)^{-j}]
\]
contains $e^x$ by $1+y\le e^y$ applied to both signs. The endpoints
converge to $e^x$. A rational search for width at most the requested
tolerance terminates and gives its lower endpoint. For $\pi$ take four
times the first $2\cdot2^n$ terms of the alternating arctangent series
at 1. The next term bounds the error by $4/(4\cdot2^n+1)<2^{-n}$.
One extra bit each for $\pi$ and $h$ suffices for $\pi/2+h$.
To evaluate $B$ use ten extra bits on each summand of its denominator.
The total error is at most $2^{-n}/512$. The exact denominator is at
least $1/9$ and the approximate one at least $1/18$, so inversion
amplifies the error by at most $162$.

## Numberings and relative computation

The machine and tape data use natural pairing, finite lists and options.
The rational oracle uses a raw code pairing a signed numerator code with
a positive denominator. The computability instance for rationals uses
the rank of that pair among valid codes in increasing order, starting
at zero. Validity tests positivity and coprimality. Count valid pairs
strictly below a raw code to obtain its rank. Conversely search for the
valid pair of a specified rank. This terminates since there are infinitely
many valid pairs, for instance all integer numerators with denominator one.
The sign encoding, projections, divisions with remainder and bounded
greatest common divisor tests are primitive recursive. Given a numerator
and positive denominator one can find the reduced rational by searching
for a valid pair with equal cross products. This proves computability
of the arithmetic used above. Total folds on finite lists follow by
recursion on length, reversing the list for a right fold. These operations
realize one typed algorithm on all inputs for each family. The specified
accuracy obligations only concern actual machine codes and nonnegative
rational times.

Finally fix a machine, input and $\nu>0$. Choose an integer $K\ge|\nu|$
once for this viscosity. If $b_0,b_1$ bound the two coefficient derivatives,
$b_0+Kb_1$ bounds the affine derivative by linearity. Compute both coefficients
and the viscosity to precision $n+k$ with $k=K+b_1+2$. The approximate
viscosity has magnitude at most $K+1$, so the error is at most
$(1+(K+1)+b_1)2^{-n-k}\le 2^{-n}$. A computable name needs no oracle.
For any given valid name, the prescribed oracle supplies its raw rational
code at the requested integer. Convert that code to the dense numbering
as above. Composition and pairing give the required relative computation.
The bounds and radius algorithms of the three original families were
already uniform in the input code, independently of viscosity.
