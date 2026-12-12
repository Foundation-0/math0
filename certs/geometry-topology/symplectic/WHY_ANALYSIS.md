# Why does the same antisymmetric form keep appearing?

Begin with two observations of a state, $u^\top z$ and $v^\top z$. Their canonical bracket is a single number, $u^\top Jv$. A change of coordinates can preserve volume while changing that number. A calculation that retains only the determinant has already discarded the information needed to decide whether the two observations form a canonical pair.

Throughout, $z=(q,p)$ in grouped order,
$J=\left(\begin{smallmatrix}0&I\\-I&0\end{smallmatrix}\right)$ and $\omega(u,v)=u^\top Jv$. The sign convention for Hamiltonian evolution is $\dot z=J\nabla H$.

## Why does preserving a pairing fix a volume?

Pulling the two-form back by $S$ replaces $J$ by $S^\top J S$. If this equals $J$, taking determinants gives only $(\det S)^2=1$. To fix the sign, pull back the nonzero top form $\omega^{\wedge n}/n!$. It is unchanged and is multiplied by $\det S$, so $\det S=+1$. Both readers also compute the determinant by Bareiss elimination.

Since $J^{-1}=-J$, inversion gives $S J S^\top=J$. This second identity acts on covectors. The chain rule now gives $\{f\circ S,g\circ S\}=\{f,g\}\circ S$ for all differentiable observables. A Hamiltonian vector field has derivative $A=J\nabla^2 H$ satisfying $A^\top J+JA=0$. Differentiating the pullback along the flow gives zero, hence Liouville volume preservation.

The reverse implication fails already in four dimensions. In $(q_1,q_2,p_1,p_2)$ order take $S=\operatorname{diag}(2,1/2,1,1)$. Its determinant is one, yet the two canonical pairings scale by 2 and $1/2$. In two dimensions the distinction disappears because $S^\top J S=(\det S)J$.

### How much can a canonical projection shrink?

Let $a,b$ be the two rows of $S$ belonging to a conjugate pair. The orthogonal projection of the image of the unit ball onto that plane has area $\pi\sqrt{G}$ with
$$
G=\|a\|^2\|b\|^2-(a^\top b)^2.
$$
This follows by taking the determinant of the two-row Gram matrix. Subtract the component of $b$ parallel to $a$. Since $J^\top a$ is perpendicular to $a$ and has the same norm, Cauchy–Schwarz gives
$1=|a^\top J b|^2\le G$.
This exact linear bound is what `S` certifies. The Euclidean ball and the projection specify the metric data in the statement. A symplectic transformation can greatly shorten a single coordinate.

Darboux's theorem explains why a nondegenerate closed two-form can be written locally in canonical coordinates. Gromov's non-squeezing theorem constrains embeddings of a ball in a symplectic cylinder even for nonlinear maps. The row calculation has no global nonlinear analogue by mere differentiation. Neither theorem is proved by the finite examples here.

## Why is the characteristic polynomial real and even?

For $V=V^\top\succ0$, $JV$ is similar to the nonsingular real skew matrix $V^{1/2} J V^{1/2}$. Real orthogonal block reduction gives conjugate eigenvalues $\pm i\nu_k$, $\nu_k>0$. Thus
$$
p_V(x)=\det(xI-i J V)=\prod_k(x^2-\nu_k^2).
$$
The square root is used in the argument only. Under $V\mapsto S^\top V S$, the matrix $JV$ changes by similarity because $JS^\top=S^{-1}J$. The spectrum is invariant even when the ordinary eigenvalues change.

One reader evaluates $\det(tI-JV)$ at $0,\pm1,\ldots,\pm n$, checks the even symmetry and interpolates in $t^2$. Substitution of $-ix$ and multiplication by $(-1)^n$ gives $p_V$. The other uses
$\operatorname{tr}((-(JV)^2)^k)/2=\sum_j \nu_j^{2k}$
and Newton identities. Sturm variation differences count distinct roots, including in the presence of degeneracy. At an open endpoint the first nonzero Taylor coefficient determines the sign on the interior side. This handles a repeated root at $1/2$ without shifting the threshold.

### What goes wrong over the rationals?

Real Williamson reduction supplies a symplectic congruence to $\operatorname{diag}(\nu,\nu)$. The example `irrational_pair` already needs $\sqrt2$ and $\sqrt3$. There is a second obstruction even when every root is rational. For $V=\operatorname{diag}(3,1/3)$ the positive root is 1. A rational first column $(x,y)$ normalised to unit $V$-length would satisfy $(3x)^2+y^2=3$. Clearing denominators gives a primitive integer triple with $a^2+b^2=3d^2$. Modulo 3 both $a$ and $b$ must vanish, and substitution then forces $3\mid d$, a contradiction. This is why the format distinguishes a spectral claim from a supplied rational basis.

## Why does a variance bound depend on a skew form?

For centred canonical operators $R_j$ take the physical input $[R_j,R_k]=iJ_{jk}$ in units $\hbar=1$. The symmetric second moments give $V$. For $L=\sum_j w_j R_j$,
$$
0\le \langle L^\dagger L\rangle=w^*(V+iJ/2)w.
$$
Positivity for every complex $w$ is the Robertson–Schrödinger matrix inequality. For one mode this includes the covariance correction $V_{qq}V_{pp}-V_{qp}^2\ge1/4$. A real null vector of $V$ would also have zero quadratic value for the positive semidefinite Hermitian matrix. It would therefore lie in its kernel and be killed by invertible $J$. Consequently a physical covariance is strictly positive definite.

Hermitian elimination factors the matrix by congruence as $LDL^*$. A zero pivot is allowed only if its remaining column vanishes, since an off-diagonal $b\ne0$ would give a principal minor $-|b|^2$. The example `zero_pivot_coupling` exercises precisely this failure. Independently, a real Williamson transformation splits the inequality into Hermitian blocks with ordinary eigenvalues $\nu_k\pm1/2$. Thus the spectral decision asks whether the **open** interval $(0,1/2)$ is empty of roots. This equivalence does not require a rational diagonalising basis.

### Why can partial transposition detect entanglement?

Transposition in position coordinates reverses momentum. On the second mode this gives $\Lambda=\operatorname{diag}(1,1,1,-1)$. The operation preserves ordinary positive definiteness but reverses one canonical pairing. For a separable state, partial transposition preserves positivity term by term in a convex mixture of product states. A violation of uncertainty by $\Lambda V\Lambda$ therefore rules out separability. The Peres–Horodecki criterion gives this necessary condition. Simon’s theorem gives the converse for a Gaussian state with one mode on each side. The readers do not infer separability from positive partial transpose for arbitrary states.

Write $t=b/a=\tanh r$. The rational data are $t$ and the hyperbolic triple, with no rationality requirement on $r$ itself. Put
$$
c=\frac{a^2+b^2}{2(a^2-b^2)},\qquad s=\frac{ab}{a^2-b^2}.
$$
The two diagonal blocks have common diagonal $c$ and correlations $s,-s$. Their product is $(c^2-s^2)I=I/4$. After reflection the correlations agree, and the smallest symplectic eigenvalue is $c-|s|$. For $b>0$, the witness $w=(1,-1,i,-i)$ is an eigenvector of the reflected uncertainty matrix with eigenvalue $c-s-1/2$. Its squared norm is 4. With $(a,b)=(2,1)$ this gives $-4/3$. General negative directions can be obtained by realifying the Hermitian form and lifting a Schur-complement direction. Their negative quadratic values suffice even if the directions are not eigenvectors.

The mixed-state boundary uses $c=(1+x)/2$, $s=(1-x)/2$. Both original modes equal $\sqrt{x}$. The reflected ones are $x,1$. At $x=1/2-10^{-7}$ the original is physical while $w$ gives $4(x-1/2)=-1/2500000$ after reflection. A rule accepting $\nu\ge1/2-10^{-6}$ would miss this and the one-mode violation. The error belongs to that tolerance rule. Floating-point arithmetic alone does not imply such an error.

A global symplectic congruence preserves the original spectrum. Local symplectic changes preserve the entanglement across a fixed split. General symplectic maps can change it. In `global_shear` the coefficient of $x^2$ changes from $-5/2$ to $-177/2$ upon reflection, with constant term $9/16$ in both cases. The partial transpose exposes information discarded by the original spectrum.

## Why can a symplectic step still be unstable?

Take $M=\operatorname{diag}(K,I)$, $K=K^\top\succ0$, and $A=JM$. The infinitesimal identity $A^\top J+JA=0$ only cancels the linear term of $(I+hA)^\top J(I+hA)$. Euler leaves a quadratic defect. Block elimination gives
$$
\det(I+hA)=\det(I+h^2K),\qquad
(I+hA)^\top M(I+hA)-M=h^2\operatorname{diag}(K^2,K).
$$
For $K=[\omega^2]$ both area and physical energy multiply by $1+h^2\omega^2$ at every step. A positive initial energy therefore grows exponentially in the step count.

Velocity Verlet composes a half kick, drift and half kick. Each shear preserves $J$ by symmetry of its off-diagonal block. Direct multiplication gives
$$
T=\begin{pmatrix}I-h^2K/2&hI\\-hK_h&I-h^2K/2\end{pmatrix},
\qquad K_h=K-h^2 K^2/4.
$$
All blocks commute. Expanding $T^\top D T$ with $D=\operatorname{diag}(K_h,I)$ yields $D$. For one mode the trace is $2-h^2\omega^2$. The invariant is positive definite exactly for $0<h\omega<2$ at positive steps. At equality $T$ has a nontrivial Jordan block at $-1$. Position can grow linearly while the invariant stays constant. Above the boundary one reciprocal eigenvalue has modulus greater than one.

Midpoint instead gives $T=(I-hA/2)^{-1}(I+hA/2)$. For either $B=J$ or $B=M$, the relation $A^\top B+BA=0$ implies
$(I-hA/2)^\top B(I-hA/2)=(I+hA/2)^\top B(I+hA/2)$.
The two factors commute, proving preservation. For $x=h^2\omega^2>0$ the trace is $2(4-x)/(4+x)$, strictly between $-2$ and 2. The Verlet threshold cannot be transferred to midpoint.

The four long orbits use periods 6 and 6 for Verlet, 4 and 12 for midpoint. A check at the final state alone could hide drift on a periodic orbit. The tests deliberately replace the Verlet invariant by physical energy on a six-step return and require rejection at an intermediate step. Independently, the matrix congruence proves invariance for every initial condition and every nonnegative step count at that fixed step size.

### Why do the fourth-order coefficients matter?

For a symmetric second-order splitting the formal logarithm has the form $hA+h^3 E_3+O(h^5)$. Baker–Campbell–Hausdorff composition of stages with weights $w_j$ gives leading coefficients $\sum w_j$ and $\sum w_j^3$. A palindrome eliminates the even orders of the logarithm. Consistency and cubic cancellation require these sums to be 1 and 0. With three stages $(a,b,a)$ one obtains $b=-\sqrt[3]2\,a$ and $a=1/(2-\sqrt[3]2)$. The rational nine-stage alternative uses eight weights $1/6$ surrounding a central $-1/3$. Both satisfy the exact equations.

Each oscillator composition has commuting symmetric blocks $T=\left(\begin{smallmatrix}A&B\\C&A\end{smallmatrix}\right)$ with $A^2-BC=I$. This gives the invariant $\operatorname{diag}(-C/h,B/h)$. Its definiteness is a separate question. A conserved quadratic form, even when positive, need not generate the discrete map as its exact time-$h$ flow. Such a generator involves a matrix logarithm. The certificates concern exact quadratic invariants. The formal modified-Hamiltonian expansion explains why one searches for them and gives no blanket convergence or stability guarantee.

## Where the explanation stops

The canonical form fixes which directions are paired. Liouville volume follows by taking its top exterior power. Quantum uncertainty also needs the commutator scale and positivity of expectations. Separability adds a tensor-product split and the Gaussian hypothesis. Numerical stability adds the Hamiltonian, the discrete map and the signature of an invariant. None of those additional inputs can be recovered from $J$ alone.

**N0** covers the mathematical identities, established theorems, examples and composition rules. **N1 candidate** refers only to the engineering work of checking the same rational evidence by independent algorithms, including the exact counterexamples to tolerance and stability shortcuts. No priority claim is made. No external literature search or formal proof build is part of this local verification.
