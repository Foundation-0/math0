# Soundness and limits of the rational verifier

All Python references point to `tensor_continuum_absint.py`. The Lean companion is compiled and kernel-checked (53 theorems, Lean 4.37.1, leanchecker --fresh RC=0). Its statements are about rational arithmetic. The real-variable arguments below additionally use elementary analysis. The finite tests exercise implementations and witnesses. Universal claims rely on the deductions given here.

## N0 · Interval order and affine transfers

* **Concretization.** A finite box denotes the rationals between its bounds, with reversed bounds denoting bottom. Top contains every rational. For finite $S$, $\alpha$ is the min–max hull with empty hull bottom. For any box $B$, $\alpha(S)\subseteq B$ iff $S\subseteq\gamma(B)$, by the two extrema. For arbitrary $S$, the Lean semantic completion intersects every containing rational box. This closure is extensive and idempotent. Against a closed target it gives the same adjunction. See Python lines 31–136 and `RationalAbsIntSoundness.lean:12-44`.
* **Order.** The hull of a union is the least upper bound, intersection the greatest lower bound, so both are monotone in each operand. Widening retains the old box on containment and jumps to top on escape. Both arguments are enclosed, and a sequence iterated this way can grow at most once. Narrowing intersects two independently sound enclosures of the same set. It preserves that set. Arbitrary repeated intersections need not stabilize, so Newton has a finite iteration budget. See Lean lines 46–105 and 148–183.
* **Numerics.** Strict arithmetic needs inhabited finite inputs. Addition and negation use ordered endpoints. A product is linear in each argument separately, so the four corner products suffice irrespective of signs. Reciprocation reverses endpoints on either side of zero. An enclosure meeting zero blocks division. For a differentiable function with root $x$ in $I$, $f(m)=(m-x)q$ for a divided difference $q$ in the derivative range. If $0\notin D\supset f'(I)$, then $x\in I\cap(m-f(m)/D)$. Endpoint bracketing and continuity supply existence, the derivative sign supplies uniqueness. See lines 606–635 and Lean lines 185–289. The Lean Newton statement is the rational algebraic implication under the divided-difference premise.
* **Correlations.** A vector of affine forms uses one shared assignment $e_j\in[-1,1]$. Each scalar $x=c+u$ has $u=\sum a_j e_j$, $|u|\le R=\sum|a_j|$. Combining like indices and scaling preserve evaluation exactly. For $y=d+v$, $|v|\le S$, use $cd+du+cv+RS e_{new}$. For each old assignment take $e_{new}=uv/(RS)$ if $RS>0$, otherwise zero. Earlier assignments still realize all earlier values because the symbol is fresh. Division lifts the guarded reciprocal interval to a new affine symbol before multiplication. This can lose correlation but preserves inclusion. The lattice operations act on boxes. General zonotopes have no assumed exact join here. See lines 139–198 and Lean lines 294–359, 366–450, 454–515.

## N1 · Checked graph semantics

The Python program (lines 236–362) is a separate straight-line IR. The caller supplies named, pairwise disjoint root buffers with finite element intervals, a declared effect set, a fixed handler routing table and an output contract per root.

| Stage | Checked rule and inductive invariant |
|---|---|
| Borrow → copy → end | A loan references a live version. Reads require permission. A copied immutable tensor remains valid after the loan ends. Whole roots conservatively alias within one version. |
| Write → new version → return | A write consumes the only mutable version with no live loan, requires permission, checks shape and installs a fresh version. Return consumes it with the same loan check. All roots return once. An outstanding loan, token or suspended computation fails exit. |
| Perform → resume | This is a first-order Reader effect. An operation and handler read must both be authorized. A handler takes the current snapshot at its routed token. The next instruction must resume exactly once. The supplied value carries its original dependencies. |
| Mix, concatenate, divide | A tensor is a vector of shared forms, a linear map when available and a set of possible input origins. Matrix multiplication and stacking propagate the map. Guarded division drops it and unions origins. SSA names must be fresh and all operands defined. |
| Return → contract | Linear mass equality checks column sums against the source projection. Energy equality checks $A^T A=P^T P$ for output and source maps. Missing linear evidence fails either claim. Each range must fit its declared envelope. Positivity requires a strictly positive lower bound. |

By induction, two concrete initial stores agreeing on an output's tracked origins produce identical values there. Each instruction is deterministic given its operands and fixed routing. Union is conservative even for zero coefficients. There is no data-dependent control flow. A contract checks that every origin belongs to its allowed set. This covers value non-interference, with no timing, hardware, arbitrary pointer alias, or resumable multi-shot semantics. Accepted rational graphs have finite values by induction and exclude divisors whose bounds touch zero. **OBSTRUCTION** · This gives no overflow or rounding claim for an IEEE implementation.

**N1 · Graph examples** (lines 365–418). The reflection $H=I-vv^T/3$, $v=(1,1,-2)$, has $H^TH=I$ and fixes the all-ones vector. It maps $[1,2]^3$ into $[2/3,7/3]^3$. For cyclic shift $S$, the periodic upwind scheme $F=(2I+S)/3$ preserves mass and $[1,2]^3$. Its Gram matrix is $I/3+2\mathbf1\mathbf1^T/9$, so the **squared** energy on the zero-sum subspace contracts by $1/3$. Repeating the first row in place of the second keeps the coefficient multiset and row sums but breaks mass. Requiring energy equality for $F$ also fails.

## N1 · Spin and quaternion steps

Use the [Landau–Lifshitz form of LLG](https://www.iue.tuwien.ac.at/phd/bendra/node-6.html) with time rescaled to unit precession, field $H=e_3$, damping $\alpha=1$ and step $2\tau=1$. Freeze $w=\tau H+a(m\times H)$, $a=\alpha\tau$, at the old unit spin. Then $2w\times m$ is the Euler increment. The Cayley step solves $m'-m=w\times(m'+m)$, so dotting with the sum proves exact norm conservation. The denominator $1+|w|^2$ is positive. For $m=(x,y,z)$ on the sphere define
$$D=1+\tau^2+a^2(1-z^2),\quad A=2-D-2az,\quad B=2\tau(1-az),\quad C=2a(1-z^2)(1-az).$$
Then $m'=((Ax-By)/D,(Bx+Ay)/D,z+C/D)$. The cleared norm identity has degree at most six in $z$ and is checked at seven distinct rationals. The increase $C/D\ge0$ proves dissipation of $-z$ and forward invariance of any north cap. Euler at the same step increases squared norm by $4|w\times m|^2$ off the poles.

For $z\ge999/1000$ the cap lies in $|x|,|y|\le1/20$. Use the displayed reduced formula as a smooth extension across this convex box. With $U=A/D,V=B/D,W=z+C/D$, the squared Frobenius norm of its derivative is
$$2(U^2+V^2)+(x^2+y^2)((U')^2+(V')^2)+(W')^2.$$
Rational interval substitution with $x^2+y^2\le2/400$ gives a strict upper bound below $4/9$. Integration along chords gives Euclidean Lipschitz constant $2/3$ on the cap. **OBSTRUCTION** · Both poles are fixed, ruling out a global strict contraction. See lines 421–508.

**N1** · On $S^3$, the implementation represents the Cayley transform of a pure quaternion $u=(1/3,-2/5,1/2)$ by left multiplication with $(1-|u|^2,2u)/(1+|u|^2)$. It verifies the complete matrix Gram identity and inverse round trip on four shared forms. Its Lipschitz constant is exactly 1.

## N1 · Harmonic BAOAB

For the [BAOAB splitting](https://arxiv.org/abs/1304.3269) choose unit mass, frequency and temperature. Use half-step $a=1/4$, $b=1-a^2$, and thermostat $u'=cu+s\eta$ with $c=3/5,s=4/5$. Kick and drift give $u=p-ax$, $y=x+au$. Then drift and kick give $x'=y+au'$, $p'=u'-ax'$. The code compares every quadratic coefficient of
$$b(x')^2+(p')^2-(bx^2+p^2)=b((u')^2-u^2).$$
For centered independent unit-variance noise it also checks stationary covariance $\mathrm{diag}(1,b)$ by the full response matrix. An input box $|x|,|p|\le1,|\eta|\le2$ gives sharp coordinate bounds $17/10,19/8$ by affine propagation, the eight corners and a graph with a handled noise request. A Gaussian has no such global noise bound.

For two trajectories using the same noise at each step, the difference map is the state matrix $A$. In $W=\mathrm{diag}(b,1)$ the one-step gain is 1 with equality when $u=0$. The two-step test checks both diagonal minors and the determinant of $L^2 W-(A^2)^T W A^2$. It passes at $943/1000$ and fails at $942/1000$. The undamped control is an isometry in this metric. **OBSTRUCTION** · Independent forcing separates even identical inputs. Ordinary pathwise energy conservation also fails. See lines 511–603.

## N1 · Continuum witnesses

* For the [Reissner–Nordström metric and curvature](https://www.mdpi.com/2624-960X/2/3/29) use $M=1,Q=1/2$ in geometric units. The metric function is $f=((r-1)^2-3/4)/r^2$ and the Kretschmann scalar is $K=(48(r-1/4)^2+1/2)/r^8$. Four Newton steps on the numerator of $f$ from $[1/10,1/2]$ and $[3/2,2]$ retain unique roots in boxes of width below $10^{-12}$. The printed brackets round outward. On $[15/8,4]$ interval evaluation of both factorizations proves strict positivity. Cleared derivative signs sharpen the ranges to $[1/225,33/64]$ and $[1351/131072,2134900736/2562890625]$. Translating the same interval left by $1/8$ crosses a root. See lines 606–684.
* For $u_t+u_r=0$ on the unit square take $u=1+(r-t)^2$. Derivatives cancel identically. The spatial integral is $4/3-t+t^2$ with derivative the negative of the boundary flux difference. Splitting the range of $r-t$ at zero improves the affine enclosure $[0,2]$ to $[1,2]$ for the flux. Reversing velocity breaks the polynomial identity. This is a manufactured solution, separate from the periodic finite-volume example. See lines 687–706.
