# Minimal power-trace characterization of Weil purity via dual Hankel quadratic forms

For a monic real $q$-palindromic polynomial of known degree $2g$, exactly $g$ initial power traces are necessary and sufficient in the worst case to decide whether every root has modulus $\sqrt q$. Two quadratic forms of size $g$ give the decision, including when roots repeat or fall at the endpoints of the associated interval.

## 1. Scope and classical ingredients

Hermite's quadratic form detects real-rootedness by positive semidefiniteness. This is the Hermite–Sylvester criterion. The weighted variant with weight $4q-y^2$ is equally classical and appears in the same literature; moment theory calls it a localizing matrix. For reciprocal polynomials the classical Chebyshev substitution converts a circle condition to an interval condition.

Schur–Cohn theory addresses the related problem of locating roots relative to the unit circle. [Nathanson on Hermite–Sylvester](https://arxiv.org/abs/1911.01745) · [Lakatos on the Chebyshev transform](https://publi.math.unideb.hu/paper/823/download/) · [Schur–Cohn algorithm](https://mathworld.wolfram.com/Schur-CohnAlgorithm.html)

John Baez's Post-Millennium Problem 1 motivates the use of Frobenius traces from finite-field point counts. The result here concerns a finite reciprocal polynomial of known degree and scale.

It identifies the sharp trace count and verifies the resulting test on rational examples and on polynomials recovered from smooth curves. [Baez, Post-Millennium Problem 1](https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/)

## 2. From the reciprocal polynomial to the interval

Fix $g\ge1$ and $q>0$. Let $P$ be monic of degree $2g$ and satisfy

$$
P(X)=q^{-g}X^{2g}P(q/X).
$$

If $P(X)=\sum_{k=0}^{2g}p_kX^k$, comparison of coefficients gives $p_k=q^{g-k}p_{2g-k}$ for $0\le k\le g$. In particular $p_0=q^g$, so all roots are nonzero.

Set $Y=X+q/X$. The Laurent polynomial $X^{-g}P(X)$ is invariant under $X\mapsto q/X$. Its coefficients at $X^k$ and $X^{-k}$ are in the ratio $1:q^k$. For $0\le k\le g$, the invariant Laurent polynomial $Y^k$ has highest term $X^k$ with coefficient one.

Subtract the coefficient of $X^g$ times $Y^g$ and descend one degree at a time. At every step invariance removes the matching negative power as well. This constructs a monic real polynomial $Q$ of degree $g$ with $P=X^gQ(X+q/X)$. A nonzero polynomial in $Y$ has a nonzero highest Laurent term after substitution, which gives uniqueness.

For each root $y$ of $Q$ with multiplicity $\mu$, the corresponding factor of $P$ is $(X^2-yX+q)^\mu$. If $|z|=\sqrt q$ for a root $z$ of this quadratic, then $y=z+q/z=z+\bar z$ is real and lies in $[-2\sqrt q,2\sqrt q]$. Conversely, a real $y$ in that interval gives the two roots $(y\pm i\sqrt{4q-y^2})/2$, both of modulus $\sqrt q$. At an endpoint they coincide.

Call $P$ Weil-pure when every root has modulus $\sqrt q$. The arguments above show this holds exactly when every root of $Q$ is real with $y^2\le4q$.

## 3. Recovering all moments from the first $g$ traces

Write $z_1,\ldots,z_{2g}$ for the roots of $P$ with multiplicity, $s_k=\sum_b z_b^k$ for integer $k$, and $e_k$ for the elementary symmetric functions, with $s_0=2g$ and $e_0=1$. Differentiating $E(T)=\prod_b(1-z_bT)=\sum_k(-1)^ke_kT^k$ gives $-TE'(T)/E(T)=\sum_{k\ge1}s_kT^k$ as formal series. Comparing coefficients yields

$$
 k e_k=\sum_{i=1}^k(-1)^{i-1}e_{k-i}s_i \qquad (1\le k\le 2g).
$$

Thus the supplied traces determine $e_1,\ldots,e_g$ successively. Since $p_k=(-1)^ke_{2g-k}$, reciprocity gives $e_{2g-k}=q^{g-k}e_k$ for $0\le k\le g$. This recovers all of $P$ and hence all of $Q$.

Let $u_m$ be the sum of the $m$th powers of the roots of $Q$ with multiplicity, with $u_0=g$. Write $Q(Y)=Y^g+b_1Y^{g-1}+\cdots+b_g$. The same formal derivative applied to $T^gQ(1/T)$ gives

$$
u_m=-\sum_{i=1}^{\min(g,m-1)} b_i u_{m-i}-
\begin{cases}
m b_m & 1\le m\le g,\\
0 & m>g.
\end{cases}
$$

This recurrence determines $u_1,\ldots,u_{2g}$ and every higher moment. Another expression is

$$
u_m=\frac12\sum_{j=0}^{m}\binom{m}{j}q^j s_{m-2j}.
$$

Indeed each quadratic factor of $P$ supplies two values of $z$ with $z+q/z=y$, counted twice even at an endpoint. Summing $(z+q/z)^m$ over all roots of $P$ therefore gives $2u_m$. Expanding the binomial gives the displayed expression. The reciprocal multiset gives $s_{-k}=s_k/q^k$ for $k>0$.

Both expressions compute the same root sum identically for every $m\ge0$. In the binomial expression any higher $s_k$ is a moment of the reconstructed $P$, supplied by its Newton recurrence. The primary verifier compares the two expressions through $m=2g$. With rational $q$ and rational supplied traces, every recovered coefficient and matrix entry is rational.

## 4. The two forms and their ranks

For $0\le i,j<g$ define

$$
H^{(0)}_{ij}=u_{i+j},\qquad
H^{(1)}_{ij}=4q\,u_{i+j}-u_{i+j+2}.
$$

Let $y_1,\ldots,y_r$ be the distinct roots of $Q$ with multiplicities $\mu_a>0$ summing to $g$. For a real column $c$, put $f(Y)=\sum_{i=0}^{g-1}c_iY^i$. Expansion of the matrix products gives

$$
c^\top H^{(0)}c=\sum_{a=1}^r \mu_a f(y_a)^2,\qquad
c^\top H^{(1)}c=\sum_{a=1}^r \mu_a(4q-y_a^2) f(y_a)^2.
$$

If all $y_a$ lie in the interval, the weights are nonnegative. The matrix of evaluations at any subset of the distinct real roots has full row rank by Lagrange interpolation in degree at most $r-1$. Therefore the first form has rank $r$, and the second has rank $|\{a:y_a^2<4q\}|$. Repetitions reduce the rank of the first form and endpoint weights vanish in the second.

The second form is the weighted Hermite form with weight $4q-y^2$, called a localizing matrix in moment theory, and its rank is the localizing rank.

Suppose $Q$ has a nonreal pair $y_1=\alpha+i\beta$, $y_2=\alpha-i\beta$ with $\beta\ne0$. Lagrange interpolation on all distinct roots gives a polynomial $f$ with values $i,-i,0,\ldots,0$. The interpolant has real coefficients because conjugating its coefficients preserves the interpolation data, and the interpolant of degree at most $r-1$ is unique.

The first form on its coefficient vector is $-2\mu_1<0$ since the two multiplicities agree.

If all roots are real but $y_1^2>4q$, interpolate real values $1,0,\ldots,0$ on the distinct roots. The second form then takes the value $\mu_1(4q-y_1^2)<0$. The degree bounds in both arguments are at most $g-1$. Thus the two forms are positive semidefinite together exactly when $P$ is Weil-pure.

### Exact inertia

The primary verifier uses rational symmetric congruence. With a nonzero diagonal pivot $d$, subtract $H_{ij}/d$ times the pivot vector from each remaining basis vector, using the entries in the pivot row. This clears the pivot row and column off the diagonal.

With a zero diagonal and an off-diagonal entry $b\ne0$, the two-by-two block has a pivot $2b$ on the vector $e_i+e_j$. If the remaining block is zero, its basis vectors give the zero pivots.

The routine tracks the change of basis $U$ and checks $U^\top H U=D$ entry by entry. Permutations and basis additions make $U$ invertible. Sylvester's law gives the inertia $(n_+,n_0,n_-)$ by counting signs in $D$. Positive semidefiniteness is $n_-=0$. A strict positivity check on all leading principal minors would discard the pure polynomial with $Q=(Y-1)^2(Y+1)$, whose first form has rank two.

## 5. Why $g-1$ traces cannot suffice

At $q=1$, changing only the constant term of $Q$ changes only the $X^g$ coefficient of $P$. The first $g-1$ traces stay fixed by the formal derivative relation. The $g$th trace changes by $-g$ times the coefficient change. To carry either construction to any fixed $q>0$, replace $P_1(X)$ by $q^gP_1(X/\sqrt q)$. This multiplies the $k$th trace by $q^{k/2}$ and preserves the purity verdict at the new scale.

### Family A. A nonreal pair for every $g\ge2$

Let $D_0=2$, $D_1=Y$ and $D_{n+1}=YD_n-D_{n-1}$. Then $D_n(X+1/X)=X^n+X^{-n}$ by induction. Compare $Q=D_g$ and $Q=D_g+3$. Their lifts are $X^{2g}+1$ and $X^{2g}+3X^g+1$. All roots of the first lift have modulus one.

For $y=2\cos\theta\in[-2,2]$, the substitution gives $D_g(y)=2\cos(g\theta)\in[-2,2]$, so $D_g+3$ is positive on that interval. For $y>2$, write $y=x+x^{-1}$ with $x>1$; then $D_g(y)=x^g+x^{-g}$ increases strictly from 2, so $D_g+3$ is positive on $[2,\infty)$. Parity gives $D_g(-y)=(-1)^gD_g(y)$.

For even $g$, $D_g+3$ is then positive on the whole real line and has no real root. For odd $g$, $D_g(y)\to-\infty$ as $y\to-\infty$ while $D_g(-2)+3=1$, so $D_g+3$ has exactly one real root, lying in $(-\infty,-2)$.

The lift $X^{2g}+3X^g+1$ has $2g$ distinct roots: substituting $w=X^g$ gives $w^2+3w+1=0$, whose two roots are distinct and nonzero, and each value of $w$ yields $g$ distinct values of $X$. Hence $Q=D_g+3$ is square-free, so its real root is simple for odd $g$.

The other $g-1$ roots for odd $g$, and all $g$ roots for even $g$, are nonreal. Nonreal roots of a real polynomial come in conjugate pairs, so $Q$ has a nonreal pair for every $g\ge2$.

Here $H^{(0)}$ has a negative direction from interpolation and a positive direction from $f=1$. At $g=1$, every real monic $Q$ is linear and $H^{(0)}=[1]$. Family B supplies the genus-one witness.

### Family B. Real escape for every $g\ge1$

Take $r_i=1+i/g$ for $1\le i\le g$, $F(Y)=\prod_i(Y-r_i)$, $d=1/(3g)$ and $\varepsilon=d^g/2$. Compare $Q=F$ and $Q=F-\varepsilon$. The first has $g$ distinct roots in $[-2,2]$, including $r_g=2$.

At each $r_i\pm d$ every factor has absolute value at least $d$. Across each of these disjoint intervals $F$ changes sign, and subtracting $\varepsilon$ preserves the two signs. For $i<g$, the resulting root lies below 2. In the last interval the new polynomial is negative at $2$ and positive at $2+d$. There is exactly one root in each interval by the degree bound.

For the escaped polynomial $H^{(0)}$ has inertia $(g,0,0)$ and $H^{(1)}$ has inertia $(g-1,0,1)$ by surjectivity of real interpolation. The latter is indefinite for $g\ge2$ and is a negative scalar for $g=1$.

| $g$ | Family A lifts | Family B roots of $F$ | $\varepsilon$ |
| --- | --- | --- | --- |
| 1 | Linear case | $2$ | $1/6$ |
| 2 | $X^4+1$, $X^4+3X^2+1$ | $3/2,2$ | $1/72$ |
| 3 | $X^6+1$, $X^6+3X^3+1$ | $4/3,5/3,2$ | $1/1458$ |
| 4 | $X^8+1$, $X^8+3X^4+1$ | $5/4,3/2,7/4,2$ | $1/41472$ |
| 5 | $X^{10}+1$, $X^{10}+3X^5+1$ | $6/5,7/5,8/5,9/5,2$ | $1/1518750$ |

The bundle checks the shared trace prefix, the distinguishing last trace and the stipulated failure mode for all nine pairs. These pairs establish sharpness over reciprocal polynomials. For actual smooth projective curves over finite fields the Weil bounds already guarantee purity.

## 6. Independent arithmetic checks

The oracle extracts $Q$ in the Chebyshev basis using the recurrence $D_{n+1}(Y;q)=YD_n(Y;q)-qD_{n-1}(Y;q)$ with initial values $D_0(Y;q)=2$ and $D_1(Y;q)=Y$. It checks the inverse substitution by polynomial multiplication.

Multiplication by $Y$ on $\mathbb Q[Y]/(Q)$ has the companion matrix $C_Q$, so $\operatorname{Tr}(C_Q^m)=u_m$. This follows by triangularizing over $\mathbb C$, which counts each eigenvalue with its algebraic multiplicity.

For a symmetric matrix $H$, the oracle interpolates $\det(\lambda I-H)$ from exact determinants. Remove its factor $\lambda^{n_0}$ and let $V_+$ and $V_-$ be coefficient sign variations after substituting $\lambda$ and $-\lambda$. Descartes' rule gives upper bounds on the positive and negative root counts, respectively.

Their sum is at most the degree of the nonzero factor. In a gap of odd length between consecutive nonzero coefficients, the total contribution is one. In a gap of even length it is zero or two. Each contribution is at most the gap length. Since all eigenvalues are real, the bounds are equalities.

A positive semidefinite matrix has alternating coefficient signs in the monic factor with its zero roots removed.

The oracle also divides $Q$ by $\gcd(Q,Q')$ and applies Sturm's theorem to the resulting square-free polynomial $A$. Signs at $\pm2\sqrt q$ are computed as signs of $a+b\sqrt{4q}$ using rational squares when the terms oppose. The usual variation difference counts the right endpoint and excludes the left endpoint. The oracle adds the left endpoint if it vanishes.

Independently, $A(Y)A(-Y)$ is a polynomial in $t=Y^2$. Sturm counting its distinct roots on $[0,4q]$ counts the squares of the real roots of $A$ in the target interval. A positive square has two preimages exactly when the roots belong to $\gcd(A(Y),A(-Y))$. The oracle folds this common factor in the same way and adds its positive-square count. The zero square has a single preimage.

The final interval count is checked against the direct Sturm count. Sturm counting on the whole real line also checks the signature of the ordinary form. The interval and endpoint counts give the signs from real roots in the second form. Each conjugate pair adds one positive and one negative entry.

To see the last claim, write the conjugate pair's contribution as $2\mu\operatorname{Re}(w(a+ib)^2)$ with $w=4q-y^2\ne0$. In the two real evaluation coordinates $a,b$ its matrix has determinant $-4\mu^2|w|^2$. Interpolation makes these coordinates independent across distinct pairs and real roots.

## 7. Smooth models over the field of three elements

For an odd-degree square-free $f$ of degree $2g+1$, the smooth projective completion of $w^2=f(x)$ has genus $g$ and one point at infinity. For $n=1,\ldots,4$, one verifier builds $\mathbb F_{3^n}$ by trial division for a monic irreducible modulus. It counts square roots of each value of $f$ in that field.

The other enumerates monic irreducible polynomials over $\mathbb F_3$ of degrees up to four. At a closed point of degree $d$ with defining polynomial $h$, it evaluates the quadratic character $\chi_h$ of $f\bmod h$ in the residue field. For $d\mid n$ the same value has character $\chi_h^{n/d}$ over $\mathbb F_{3^n}$, by the parity of the relative norm exponent.

A closed point of degree $d$ gives $d$ values of $x$ when $d\mid n$. Hence

$$
N_n=3^n+1+\sum_{d\mid n} d\sum_{\deg h=d}\chi_h^{n/d}.
$$

The verifiers test square-freeness by trial division against squares and by a derivative GCD, respectively. Both enumerate the $3^5=243$ monic quintics and retain the same 162 square-free equations. The count refers to equations, so isomorphic curves can occur.

Using the degree and reciprocal functional equation of the curve zeta numerator, the first $g$ values $s_n=3^n+1-N_n$ reconstruct $P$. For $g<4$ the remaining counts $N_{g+1},\ldots,N_4$ are held out and checked against this reconstruction, which gives 324 checks for the genus-two sample.

For $g=4$ all four counts are needed to specify the degree-8 Weil polynomial, so that record has no held-out count. Both engines regenerate these examples among the 165 smooth-model records.

| $g$ | $f(x)$ over $\mathbb F_3$ | $(N_1,N_2,N_3,N_4)$ | $P(X)$ |
| --- | --- | --- | --- |
| 1 | $x^3-x$ | $(4,16,28,64)$ | $X^2+3$ |
| 2 | $x^5+x$ | $(4,14,28,110)$ | $X^4+2X^2+9$ |
| 3 | $x^7+1$ | $(4,10,28,82)$ | $X^6+27$ |
| 4 | $x^9+x$ | $(4,10,28,154)$ | $X^8+18X^4+81$ |

The genus-four example has $Q=(Y^2-6)^2$, so exact curve data can also exercise a singular form. Additional polynomial controls give $Q=Y(Y^2-16)$ at $q=4$ and $Q=Y(Y^2-12)$ at $q=3$. Both have two boundary roots and localizing rank one.
