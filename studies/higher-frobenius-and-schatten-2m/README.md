# Higher Frobenius towers and dyadic Schatten inequalities

At degree $p$, avoiding zero with a constant nonzero derivative determines the leading coefficient modulo $p$. At degree $2p$, even knowing the sum of the two Frobenius coefficients can leave the question open.

Take $p=5$. The polynomials $1+x+x^{10}$ and $1+x+3x^5-2x^{10}$ have the same formal derivative modulo five and the same values at zero and one. The first takes the values $1,3,2,3,1$ on the five residues. The second vanishes at three. Which information survives if we iterate different polynomials and then take differences of the iterates?

The tree calculation below gives a particularly asymmetric answer. Every leaf contributes to the scale. Only the rightmost leaf supplies the polynomial whose top coefficient decides whether the determinant attains its valuation bound.

## Which polynomials qualify?

Let $p$ be prime, $k\ge1$, $d=kp$ and $G(x)=\sum_{i=0}^d a_i x^i$ over the integers. With $c\ne0$ in $\mathbb F_p$, the two conditions $G'=c$ in $\mathbb F_p[x]$ and $0\notin G(\mathbb F_p)$ are equivalent to

$$
G(x)=cx+H(x^p)\pmod p,\qquad H(t)=\sum_{j=0}^k b_jt^j,\qquad
b_j=a_{jp},\qquad H(r)+cr\ne0\quad(r\in\mathbb F_p).
$$

The derivative removes precisely the coefficients outside degrees $0,1,p,2p,\ldots,kp$. Fermat's identity then reduces the value test to degree $k$. In particular $b_0\ne0$ and $\sum_{j=1}^k b_j\ne-b_0-c$. For $k=1$ the reduced function is affine, so avoiding zero forces $b_1=-c$. The example above explains why the whole residue test matters for higher degrees.

The derivative condition is coefficientwise. Adding $(x^3-x)^2$ to $1+x-x^3$ preserves both the values and derivative values on $\mathbb F_3$, but changes the formal derivative there as a polynomial.

### Counting the classes

For fixed nonzero $c$, write $N_p(k)$ for the number of qualifying towers. The exact count and the density among **all** coefficient strings of length $kp+1$ are

$$
N_p(k)=\sum_{j=0}^{p}(-1)^j\binom pj p^{\max(0,k+1-j)},\qquad
\delta_p(k)=\frac{(p-1)N_p(k)}{p^{kp+1}}.
$$

The exponent truncates because once enough values are prescribed only the zero polynomial can vanish at all the prescribed points. For $k+1\ge p$, the numerator simplifies to $(p-1)^{p+1}p^{k+1-p}$. For $k\ge2$, requiring a unit at degree $kp$ leaves $N_p(k)-N_p(k-1)$ choices per slope.

| $p$ | $k$ | Per slope | All slopes | Unit top, all slopes |
|---|---|---|---|---|
| 2 | 2 | 2 | 2 | 1 |
| 3 | 2 | 8 | 16 | 12 |
| 5 | 2 | 44 | 176 | 160 |
| 5 | 3 | 204 | 816 | 640 |

The proof counts coefficient strings directly. If $A(n,s)$ counts polynomials with $n$ coefficients avoiding the first $s$ residues, then $A(n+1,s+1)=A(n+1,s)-A(n,s)$. Among the strings surviving the first $s$ tests, a root at $s$ fixes the constant term. Dividing by $x-s$ preserves the earlier tests and takes the remaining coefficients through a triangular change of variables. Each step translates a whole residue system, so the quotient runs uniformly through the shorter strings. Translating the linear coefficient by $c$ finishes the count.

See [Frobenius.lean](Frobenius.lean) for `classification`, [Density.lean](Density.lean) for `quotient_uniform` and `density_formula`, and [TowerClasses.lean](TowerClasses.lean) for `expanded_iff` and `full_degree_count`.

## A determinant that reads the rightmost leaf

For nodes $z_0,\ldots,z_d$, put $V=\prod_{i<j}(z_j-z_i)$ and let $M_d(z,f)$ have rows $(1,z_i,\ldots,z_i^{d-1},f(z_i))$. Synthetic division gives

$$
\det M_d(z,f)=V f[z_0,\ldots,z_d],\qquad
\det M_d(z,G)=V a_d.
$$

These identities include repeated nodes. When the factors are nonzero, the second gives $v_p(\det)=v_p(V)+v_p(a_d)$. For example at $p=3$, both $1+x+x^3+2x^6$ and $1+x+2x^3+3x^6$ qualify. The second adds exactly one to the Vandermonde valuation.

Give each leaf its own $G_\ell$ with unit constant derivative $c_\ell$ modulo $p$, arbitrary integer polynomial $P_\ell$ and iteration count $m_\ell p^{e_\ell}$ with $p\nmid m_\ell$. Define

$$
F_\ell(x)=x+p^{r_\ell}(G_\ell(x)+pP_\ell(x)),\qquad
D_\ell(x)=F_\ell^{\circ(m_\ell p^{e_\ell})}(x)-x,\qquad
D_{(L,R)}(x)=D_L(x+D_R(x))-D_L(x).
$$

Take $r_\ell\ge2$ for $p=2$ and $r_\ell\ge1$ for odd primes. Let $*$ denote the rightmost leaf and put

$$
W=\sum_\ell(r_\ell+e_\ell),\qquad
U=\prod_\ell m_\ell\prod_{\ell\ne *}c_\ell .
$$

At a node, Taylor expansion takes the derivative of the left polynomial and keeps the right polynomial. Repeating this observation proves, for an integer polynomial $Q_T$,

$$
D_T=p^W(UG_*+pQ_T),\qquad
\det M_d(z,D_T)=Vp^W\left(Ua_{*,d}+pQ_T[z_0,\ldots,z_d]\right).
$$

Thus for $V\ne0$, the determinant has **exactly** valuation $v_p(V)+W$ iff $p\nmid a_{*,d}$. A nonunit top can cause extra divisibility or a zero determinant. The tree law itself only needs the derivative condition.

On a coset $u+p\mathbb Z$ and for distinct $z,w$, the valuation of $D_T(u+pz)-D_T(u+pw)$ is $W+1+v_p(z-w)$. Each target $y\equiv D_T(u)\pmod{p^{W+1}}$ therefore has a unique lift $0\le z<p^s$ at precision $p^{W+1+s}$. The executable lift appends the digit $-R(Uc_*)^{p-2}\bmod p$, where $R$ is the signed residual divided by the current modulus. For $G$ itself take $W=0,U=1$. The lift of $1+x+x^{10}$ to target $8$ from $u=1$ gives $z=116$ modulo $5^4$.

The proofs are in [IntegerPolynomials.lean](IntegerPolynomials.lean), [Frobenius.lean](Frobenius.lean), [TreeLaw.lean](TreeLaw.lean) and [Lifting.lean](Lifting.lean). The main declarations are `top_difference`, `perturbed_val_iff`, `rightmost_law`, `tree_determinant_iff`, `isometry` and `tree_hensel`.

## Dyadic cycles of rectangular matrices

For $q=2^m$ with $m\ge1$, let $A_i$ be conformable integer matrices forming a closed cycle, $C=\operatorname{tr}(A_1\cdots A_q)$ and $S_q(A)=\operatorname{tr}((A^\top A)^{q/2})$. Then

$$
C^q\le\prod_{i=1}^q S_q(A_i),\qquad
q t |C|\le\sum_{i=1}^q w_i S_q(A_i)
\quad\text{if }w_i,t\ge0,\quad t^q\le\prod_i w_i .
$$

The weighted form uses integer weights. Clearing denominators gives the rational version. Substituting $A_i=X_i^\top X_i$ replaces each cost by $S_{2q}(X_i)$, with independent row counts for the $X_i$.

Why does an induction on the cycle length control the cost of multiplying two adjacent matrices? Cyclic rotation gives

$$
S_q(AB)=\operatorname{tr}\big((A^\top A\,BB^\top)^{q/2}\big).
$$

The right side is itself a $q$-cycle. Applying the current trace inequality to those alternating Gram factors gives $S_q(AB)^2\le S_{2q}(A)S_{2q}(B)$. Now contract every adjacent pair in a $2q$-cycle and square the shorter bound. The induction starts at the two-factor Lagrange identity.

### Equality and signs

The product bound has an exact recursive equality test.

* For two edges, flatten $A$ and $B^\top$ into two columns. Every two by two minor must vanish.
* At greater length a zero moment product gives equality. Otherwise the contracted cycle and **every** alternating Gram cycle used in the contraction must pass the shorter test.

For weighted equality, all $w_iS_q(A_i)$ must agree. If their product is positive, the product bound and $t^q\le\prod_i w_i$ must both be sharp. Alternating $A^\top,A$ for a square $A$ attains both unweighted bounds at every depth.

Entrywise nonnegativity ensures $C\ge0$. Even positive semidefinite factors can have a negative product trace. The four Gram matrices of the row vectors $(1,0),(1,1),(1,-2),(1,0)$ give $-1$. For a balanced eight-cycle take seven copies of the two by two matrix with diagonal $1+t$ and off-diagonal $1-t$, and reverse the sign of $t$ in the last copy. Its trace moves from zero at $t=1$ to $-65\,280$ at $t=2$ while every row and column sum stays two.

For an $n$ by $r$ matrix put $Z_{ij}=nA_{ij}-\sum_u A_{uj}$. Iterating the trace inequality for a symmetric square gives the centred moment floor

$$
\left(\sum_{ij}Z_{ij}^2\right)^{2^h}\le r^{2^h-1} S_{2^{h+1}}(Z).
$$

[Trace.lean](Trace.lean) contains the integer Lagrange identity. [DyadicCycles.lean](DyadicCycles.lean) proves `dyadic_cycle` and `cycle_equality`. [MomentBounds.lean](MomentBounds.lean) and [Equality.lean](Equality.lean) prove the weighted and factorised forms, `weighted_equality`, `centred_moment_floor` and the sign examples. A `Chain m` has $2^m$ edges. Each fork records the shared dimension, and the outer dimension closes the trace. The statements cover finite integer matrices and dyadic lengths.

## Verification

The study uses Lean 4.36.0 and only `Init` plus local modules. The arithmetic, determinant, iteration and finite sum foundations adapt the earlier Artin–Schreier and curvature study in [#231](https://github.com/Foundation-0/math0/pull/231). All dependencies needed for replay are here.

Run `./verify.sh` from this directory. It compiles 10 proof modules and [CheckAxioms.lean](CheckAxioms.lean) with warnings as errors, checks all 224 public theorems, and replays every module in verbose and fresh modes. The totals comprise 145 arithmetic and 79 matrix theorems, including the supporting results adapted from #231. Thirteen theorems use no axioms. The union is `propext`, `Classical.choice` and `Quot.sound`. Set `LEAN_CHECKER` to the checker executable if needed.

[verify.py](verify.py) independently checks 79,030 ambient coefficient strings, 12 mixed tree determinants, 1,362 lifts and 1,693 matrix cycles. It uses exact integer and rational arithmetic, including Gaussian elimination and interpolation by rational weights. The three isolated runs produce identical output across 171,389 checks including 78 negative controls.
