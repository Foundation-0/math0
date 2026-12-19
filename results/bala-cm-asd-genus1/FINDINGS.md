# CM congruences for the step-3 and step-4 Bala sums and the exact locus at 5

## Conclusions and conventions

Write $C_k=\binom{2k}{k}$ and use falling-factorial binomials, including for negative upper arguments. Set
$$
 B_s(N,M;c)=\sum_{k=0}^N\binom Nk c^{N-k} C_k\binom{M+sk}{sk},
 \qquad v_{m,s}(N;c)=B_s(N,mN;c).
$$
Let $\Delta_r=v_{m,s}(np^r;c)-v_{m,s}(np^{r-1};c)$ for $r\ge1$ and **set $\Delta_0=0$**, even when $p\mid n$. Write $L$ for backward shift and $Q_a=1-paL+p^3L^2$.

**Theorem 1 (written proof below).** For $c=-4$, every integer $m$, every $n\ge1$, every prime $p\ge5$ and $r\ge2$,
$$
 (Q_a\Delta)_r\in p^{2r-1}\mathbb Z_p
$$
for $s=3$ with $a=a_p(y^2=x^3+1)$ and $s=4$ with $a=a_p(y^2=x^3-x)$. Here $a_p=p+1-\#E(\mathbb F_p)$. The standard modular identifications are respectively $\eta(6\tau)^4$ at level 36 and $\eta(4\tau)^2\eta(8\tau)^2$ at level 32, both of weight two. See the [eta-quotient table and discussion](https://msp.org/involve/2012/5-1/involve-v5-n1-p01-s.pdf) and the LMFDB entries [36.2.a.a](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/36/2/a/a/) and [32.2.a.a](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/32/2/a/a/). Only good-reduction elliptic Frobenius is used in the proof.

**Theorem 2 (step 6).** Under the same hypotheses let $a=a_p(y^2=x^3+1)$ and $b=a_p(y^2=x^3-1)=\left(\frac{-1}{p}\right)a$. If $a=b$, Theorem 1 holds with $s=6$. Always,
$$
 (Q_a Q_b\Delta)_r\in p^{2r-2}\mathbb Z_p\qquad(r\ge4).
$$
For the class of primes with distinct traces, neither individual factor works uniformly at the genus-one precision. The exponent $2r-1$ for their product is false already at $p=7,r=4,m=-1,n=1$. The exact valuations of the product at $r=4,5$ there are $6,8$. The table below distinguishes sharp uniform bounds from refinements seen at particular depths.

**Theorem 3 (the locus).** For every $s,R\ge1$ and $c\in\mathbb Q_5$, the congruences $\nu_5(\Delta_r)\ge3r$ for every $m\in\mathbb Z,n\ge1,1\le r\le R$ at $p=5$ hold exactly on
$$
 \bigcup_{b\in B_s^*}(b+5^{R+2}\mathbb Z_5),\qquad
 B_s^*=\begin{cases}\{0,-4\}&s=1,2,\\\{0\}&s\ge3.\end{cases}
$$

These are mathematical proofs. The Lean file certifies specified algebraic steps. Priority for Theorem 1 is a candidate only. The original conjecture, the earlier 192 checks and the proposed local derivation are credited to the supplied earlier synthesis and earlier audit.

## 1. Extracting the differential that actually occurs

Work initially with $m<0$. Use formal series in $t$ bounded below, with coefficients Laurent polynomials in $z$ over $\mathbb Z_p$. All substitutions and constant terms below are finite at each fixed $t$-degree, or coefficientwise $p$-adic limits. Write $D=t\partial_t$, $D_z=z\partial_z$, $\sigma f=f(t^p,z^p)$, and $\mathcal C f$ for the series keeping exponents divisible by $p$ in both variables and dividing both by $p$. On one-variable series write $C$ for the same operator. In either dimension let $\mathcal D$ denote sums of Euler derivatives $Df+D_z g$ of integral series. The coefficient condition for $\mathcal D$ at exponents $(i,j)$ is divisibility by $p^{\min(\nu_p(i),\nu_p(j))}$, with zero constant term. Indeed divide each nonconstant coefficient by an exponent of least valuation. Thus $\mathcal C\mathcal D\subset p\mathcal D$. In one variable replace the minimum by $\nu_p(i)$.

Put
$$
 G=(1-t^{-1})^{-1}=-t/(1-t),\quad F=t^s(2+z+z^{-1})-4,\quad X=G^m F.
$$
Then $v_{m,s}(N;-4)=\operatorname{CT}G X^N$. In fact $G^{mN+1}=(1-t^{-1})^{-mN-1}$ is a polynomial in $t^{-1}$ whose $t^{-sk}$ coefficient is $\binom{mN+sk}{sk}$. The $z$ constant term of $(2+z+z^{-1})^k$ is $C_k$. The expansion of $G$ at zero gives $CG=G$, so the lower-scale value is $\operatorname{CT}G\,\sigma(X^{N/p})$.

For a unit after monomial removal, with invertible leading coefficient, put $H_U=p^{-1}\log(U^p/\sigma U)$ when the quotient is $1\bmod p$. This is integral by the logarithm series. Here the leading monomials cancel and Fermat's congruence gives the required constant congruence. For $N=np^r$, $r\ge1$, write $d_r=\Delta_r/N$, $d_0=0$. Since $\sigma(X^{N/p})=X^N\exp(-NH_X)$,
$$
 d_r\equiv \operatorname{CT} X^N G (H_F+mH_G)\pmod {p^r}. \tag{1}
$$
Indeed the exponential terms of degree $j\ge2$ after division by $N$ have order at least $(j-1)r-\nu_p(j!)\ge r$. This proves integrality as well. A weight in $\mathcal D$ contributes zero modulo $p^r$ by integration by parts against $X^N$. Here $D X^N=N X^N D X/X$ and likewise for $z$, with integral logarithmic derivatives. Now $H_G=\sum_{j\ge1,p\nmid j}t^j/j$. The coefficient of $G H_G$ at $k>0$ is the negative sum of $1/j$ over units $0<j<k$. For $p\mid k$ pair $j$ with $k-j$ modulo $p^{\nu_p(k)}$. Hence $G H_G\in\mathcal D$.

Take the square root $y=\sqrt{1-t^s}$ with constant 1 and put
$$
 \alpha=\frac{1-y}{1+y}=\frac{t^s}{(1+y)^2},\qquad
 P=1+\sum_{j\ge1}\alpha^j(z^j+z^{-j}).
$$
We have $F=-(1+y)^2(1-\alpha z)(1-\alpha/z)$ and $P F=-4y$. The logarithmic defect of the prefactor is $-H_\alpha$ since $(1+y)^2\alpha=t^s$. For $j>0$ the coefficient of $z^{\pm j}$ in $H_F$ is
$$
 -\alpha^j/j+\mathbf1_{p\mid j}(\sigma\alpha)^{j/p}/j
$$
where the second term is taken only when defined. If $p\mid j$ this equals $\alpha^j(\exp(-jH_\alpha)-1)/j\equiv-\alpha^j H_\alpha\bmod p^{\nu_p(j)}$. For unit $j$ integrality suffices. The difference from $-P H_\alpha$ is therefore a $D_z$ derivative, still so after multiplication by $G$. We have proved
$$
 d_r\equiv T_r(P\theta)\pmod {p^r},\quad
 T_u(h)=\operatorname{CT}X^{np^u}h,\qquad
 \theta=-G H_\alpha. \tag{2}
$$
The choice of expansion and the vanishing of $G$ at zero matter here. A genus calculation on the bivariate generating series alone would leave this step unproved.

## 2. Integral reduction of the logarithmic weight

We prove
$$
 \theta \in \sum_{\substack{1\le i<s\\2i\ne s}}\mathbb Z_p\,\omega_i+D\mathbb Z_p[[t]],
 \qquad \omega_i=t^i/y. \tag{3}
$$
A weight $f$ means the differential $f\,dt/t$. We give pole and denominator estimates because a reduction over $\mathbb Q_p$ alone would be insufficient.

Set $Y=\sigma y$, $A=((1+y)^p+(1-y)^p)/2$, $B=((1+y)^p-(1-y)^p)/2$. Then $A^2-B^2=1-Y^2$. For $R=(1+Y)/(A+B)$, direct multiplication gives
$$
 \alpha^p/\sigma\alpha=R^2,\qquad (R-1)/(R+1)=(1-A)/(Y+B)=:U.
$$
Cancel $t^{sp}$ in the first quotient using $\alpha=t^s/(1+y)^2$. All remaining denominators are units at $t=0$. In particular $R\equiv1\bmod p$ and
$$
 H_\alpha=\frac4p\sum_{j\ge0}\frac{U^{2j+1}}{2j+1}.
$$
Regard the expansion as a sum of Laurent polynomials in $y$ evaluated at $y(t)$. The polynomial $1-A$ is divisible by $p$ and has even degrees from 2 to $p-1$. The difference $B-y^p$ has a factor $p$ and odd degrees from 1 to $p-2$. Also
$$
 Y=y^p(1+pV)^{1/2},\qquad
 V=\frac{1-(1-y^2)^p-y^{2p}}{p y^{2p}},
$$
where $V$ has even degrees between $-2(p-1)$ and $-2$. The sign of the square root follows by reduction modulo $p$ or evaluation at $t=0$. Expanding $(Y+B)^{-1}$ first by the integral binomial series for the square root and then by a geometric series, $U/p$ is a sum of terms of order at least $k\ge0$ with odd degrees between $-(p-2)-2k(p-1)$ and $-1$. Indeed factor $2y^p$ from $Y+B$. Every extra power of $p$ in these expansions costs at most $2(p-1)$ degrees downward.

In the $(2j+1)$st power there is an extra order $2j-\nu_p(2j+1)\ge j$ after division by $p(2j+1)$. Thus $H_\alpha$ is a sum of terms $p^k$ times integral combinations of $y^{-l}$ with $l$ odd,
$$
 1\le l\le p-2+2k(p-1).
$$
Indeed, if the $2j+1$ factors of $U/p$ have assigned orders summing to $h$, the pole bound is $(2j+1)(p-2)+2h(p-1)\le p-2+2(h+j)(p-1)$ and we may assign order $h+j$. Only finitely many contributing terms occur at each assigned order. Finally $-G=(t+\cdots+t^s)/y^2$. It remains to reduce $p^k t^i y^{-l-2}$.

For $f_l=t^i y^{-l}$ differentiation gives
$$
 f_{l+2}=\frac{2}{sl}D f_l+\frac{sl-2i}{sl}f_l. \tag{4}
$$
When $i=s$ use $t^s y^{-l-2}=2D(y^{-l})/(sl)$ directly. When $2i=s$ the last coefficient at $l=1$ vanishes. In general iterate down to $f_1$. In any intermediate product the denominator indices are consecutive descending odd numbers. At each modulus $p^v$ the progressions $d$ and $sd-2i$ each hit zero once per $p^v$ indices because $p\nmid 2s$. Hence the excess denominator count is at most one. For the derivative coefficient the final denominator has no matching numerator, but the same estimate holds since $\lceil h/p^v\rceil-\lfloor(h-1)/p^v\rfloor=1$ for $h$ denominator indices. A vanishing numerator simply ends the iteration. The total loss is at most $\lfloor\log_p l\rfloor$, at most $k$ since $p-2+2k(p-1)<p^{k+1}$ for $p\ge5$ (induct on $k$). The remaining order $k-\lfloor\log_p(p-2+2k(p-1))\rfloor$ tends to infinity. Both coefficients and integral primitives therefore converge. This proves (3).

## 3. Frobenius on the reduced weights

For each pair $i,s-i$ with $i<s/2$, use the following curve of trace $a_i$.

| $s$ | $i$ | map $(t,y)\mapsto(x,Y_E)$ from $y^2=1-t^s$ | elliptic equation |
|---|---|---|---|
|3|1|$(-t,y)$|$Y_E^2=x^3+1$|
|4|1|$(t^{-2},y/t^3)$|$Y_E^2=x^3-x$|
|6|1|$(t^{-2},y/t^3)$|$Y_E^2=x^3-1$|
|6|2|$(-t^2,y)$|$Y_E^2=x^3+1$|

We claim for either $j=i$ or $s-i$ that
$$
 (C^2-a_i C+p)\omega_j\in pD\mathbb Z_p[[t]]. \tag{5}
$$

**Low indices.** The pullback of $dx/(2Y_E)$ is a unit constant times $\omega_i\,dt/t$. All curves have good reduction for $p\ge5$. At $(0,1)$ on the source the maps give integral formal paths. For a finite image translate by its inverse on the elliptic curve. For an infinite image the parameter $-x/Y_E=-t/y$ is integral. The last row is allowed to start in degree two.

Here is the formal group argument to fix the precision. Write $P(t)$ for the resulting path based at the identity. Over $\mathbb F_p$ the elliptic Frobenius $\pi$ satisfies $\pi^2-[a_i]\pi+[p]=0$ (the classical Frobenius characteristic equation). Coefficient reduction gives $P(t^p)=\pi P(t)$ there. Thus the formal point
$$
 [p]P(t)-[a_i]P(t^p)+P(t^{p^2})
$$
has parameter in $pt\mathbb Z_p[[t]]$. Its formal logarithm lies in the same ideal because the invariant differential is integral, so the coefficient in degree $h$ of its primitive has denominator at worst $h$ and $h-\nu_p(h)\ge1$. In characteristic zero the primitive is additive by invariance and its zero constant. Dividing by the pullback unit, with $\omega_i=\sum b_k t^k$, this says
$$
 p\ell(t)-a_i\ell(t^p)+\ell(t^{p^2})\in pt\mathbb Z_p[[t]],\qquad
 \ell(t)=\sum_{k>0} b_k t^k/k.
$$
Taking degree $p^2 n$ yields order at least $2+\nu_p(n)$ for $b_{p^2n}-a_i b_{pn}+p b_n$. This is stronger than (5). Degree $pn$ also gives $b_{pn}\equiv a_i b_n\bmod p$. The elliptic congruence framework is classical, as reviewed by [Li and Long](https://arxiv.org/abs/1303.6228). This argument needs neither ordinarity nor an invertible linear term for the path.

**High indices.** Write $j=s-i$, $W(k)=C_k/4^k=\prod_{h=1}^k(2h-1)/(2h)$. The nonzero coefficients of $\omega_j$ at $j+sk$ are $W(k)$. For $s=3,4,6$ every prime under consideration is $1$ or $-1\bmod s$.

* If $p\equiv1\bmod s$ and $p^d\mid j+sk$, for each $1\le v\le d$ the residue of $k$ modulo $p^v$ is $j(p^v-1)/s$, an integer strictly greater than $(p^v-1)/2$. Doubling carries at all these levels, hence $\nu_p W(k)\ge d$ by the factorial valuation formula. Thus $\omega_j\in D\mathbb Z_p[[t]]$, proving (5).
* If $p\equiv-1\bmod s$, $a_i=0$. For the cubic curves the cube map permutes $\mathbb F_p$ when $p\equiv2\bmod3$. For $x^3-x$ use $x\leftrightarrow -x$ and the nonsquareness of $-1$. Write $b=(pi-j)/s$, an integer with $0\le b<(p-1)/2$. At degree $n=i+sh$ the coefficients of $C\omega_j$ and $\omega_i$ are $W(ph+b)$ and $W(h)$, respectively. Both vanish outside this progression. The ratio
$$
 U(h)=W(ph+b)/W(h)
$$
is the product of numerator units divided by denominator units after deleting all factors divisible by $p$ in the odd/even product up to $ph+b$. The deleted terms give exactly $W(h)$ since $b<(p-1)/2$. Changing $h$ by $p^d$ appends $p^{d+1}$ indices. Both the odd and the even factors run over complete residue systems modulo $p^{d+1}$, giving $U(h+p^d)\equiv U(h)\bmod p^{d+1}$. Therefore $U$ extends continuously to $\mathbb Z_p$, with the same estimate for arguments congruent modulo $p^d$. Put $\lambda=U(-i/s)$. We get
$$
 E=C\omega_j-\lambda\omega_i\in pD\mathbb Z_p[[t]].
$$
For $p\mid n$ the coefficient at $n$ of $(C^2+p)\omega_j$ is
$$
 \lambda\bigl([t^{pn}]\omega_i+p[t^{n/p}]\omega_i\bigr)+[t^{pn}]E+p[t^{n/p}]E.
$$
Each displayed contribution has order at least $1+\nu_p(n)$ by the low-index result at $n/p$ and the estimate on $E$. For unit $n$ it suffices that $C\omega_i\equiv0\bmod p$. This proves (5) also in the inert case.

Every integral derivative satisfies (5) for any integral trace. Thus (3) allows a decomposition $\theta=\sum_i\theta_i$ by pairs, each satisfying (5). Assign the derivative part to any one pair. If the traces agree, retain a single weight.

## 4. Returning to the binomial coefficients

For any integral one-variable weight $f$,
$$
 \mathcal C(Pf)-P Cf\in p\mathcal D. \tag{6}
$$
The constant Fourier mode agrees. At $z^{\pm j}$ with $j>0$ the difference is $C((\alpha^{pj}-(\sigma\alpha)^j)f)$, divisible by $p^{1+\nu_p(j)}$ because $\alpha^p/\sigma\alpha\in1+p\mathbb Z_p[[t]]$. Also $P Dg$ is in $\mathcal D$ for integral $g$. Indeed at mode $\pm j$ use $\alpha^j Dg=D(\alpha^j g)-j\alpha^j(D\alpha/\alpha)g$ and absorb the last term by $D_z$. Equations (5) and (6) now give
$$
 (\mathcal C^2-a_i\mathcal C+p)(P\theta_i)\in p\mathcal D. \tag{7}
$$

For $u\ge1$,
$$
 T_u(h)\equiv T_{u-1}(\mathcal C h)\pmod {p^u},
$$
since $X^p\equiv\sigma X\bmod p$ and raising to $np^{u-1}$ improves this to modulus $p^u$. The constant-term transfer itself is exact. Set $e_{i,u}=T_u(P\theta_i)$ for $u\ge1$ and $e_{i,0}=0$. Applying the transfer twice to the leading term and once to the middle term, then integrating (7) by parts at scale $r-2$, gives
$$
 e_{i,r}-a_i e_{i,r-1}+p e_{i,r-2}\equiv0\bmod p^{r-1}
 \qquad(r\ge2).
$$
Indeed $T_{r-2}(p\mathcal D)$ is divisible by $p^{r-1}$. At $r=2$ replacing the actual $T_0$ in the last term by zero changes nothing modulo $p$. By (2), $d_u-\sum_i e_{i,u}\in p^u\mathbb Z_p$ for $u\ge1$. With a single trace this proves the normalized assertion for $d_r$. Multiplication by $np^r$ yields Theorem 1, even with an extra factor $p^{\nu_p(n)}$.

For two traces split $\Delta$ into the sequences $np^u e_{i,u}$, attaching the error $np^u(d_u-\sum e_{i,u})$ to one sequence and using zero at depth zero. Each satisfies its own $Q$ congruence at order $2r-1$. Applying the other factor yields the three lower bounds
$$
 2r-1,\qquad 1+2(r-1)-1=2r-2,\qquad 3+2(r-2)-1=2r-2.
$$
The operators commute. This proves the product assertion, including at $r=4$. For $m\ge0$ approximate $m$ by $m-p^h<0$ as $h\to\infty$. Each fixed finite difference is polynomial in $m$ over $\mathbb Q_p$ and the divisibility ideals are closed. This extends both theorems to every signed $m$.

**Geometry of step 6.** The table uses $y^2=1-t^6$. For the model in the question $W^2=u^6-1$ the maps are $(u^2,W)$ to $Y^2=x^3-1$ and $(-u^{-2},W/u^3)$ to $Y^2=x^3+1$. They extend to the smooth completions. The invariant differentials pull back to independent multiples of $u\,du/W$ and $du/W$. They span the genus-two holomorphic space, so the induced map from the Jacobian to the product is an isogeny over $\mathbb Q$ (surjective differential and equal dimensions). The same independence holds in characteristic $p\ge5$. Quadratic twisting or substitution $x\mapsto-x$ in the character sum gives $b=\left(\frac{-1}{p}\right)a$. Distinct traces occur at $p\equiv7\bmod12$ (nonvanishing at split primes also follows from the low-index coefficient at degree $p$ for $s=3$). There the product simplifies to
$$
 1+(2p^3-p^2a^2)L^2+p^6 L^4.
$$
This is a degree-four recurrence with three nonzero terms, distinct from a degree-two recurrence. For equal traces a single degree-two factor suffices. The product expansion in general is in `CmAsdCore.split`. At $p=7,m=1,n=2,s=6$ the two individual orders at $r=4$ are 5 and 4, and the product orders at $r=4,5$ are 6 and 8.

The following two rows rule out **any** fixed integer trace replacing the two distinct traces at $p=7$.

At $s=6,p=7,n=1,r=3$ the equation for a putative common trace $c'$ is $c'(\Delta_2/49)\equiv(\Delta_3+343\Delta_1)/343\bmod49$. At $m=1$ the two data are $17,23$, forcing $c'=10\bmod49$. At $m=2$ they are $2,27$, forcing $38\bmod49$. So no single trace even works across these two choices. For the product counterexample at $m=-1,n=1$, the residues of $\Delta_1,\ldots,\Delta_4$ modulo $7^7$ are $40964,195853,300125,369754$. The product at depth four is $369754-98\cdot195853\equiv117649=7^6\bmod7^7$. This is the first possible depth and smallest prime with unequal traces, already at $n=1, |m|=1$.

## 5. Exact locus at 5

### The center congruences

We use the verified the companion classification report, sections 1–4 at its permitted centers. For completeness here is the argument in the form needed here. Write $p=5$, $p^r\mid N,M$ with $N>0$. For $c=0$ only $C_N\binom{M+sN}{sN}$ survives. For nonnegative $M$ apply the classical [Jacobsthal relative binomial congruence](https://mathoverflow.net/questions/26137/binomial-supercongruences-is-there-any-reason-for-them/26147)
$$
 J(a,b)=\frac{\binom{a+b}a}{\binom{(a+b)/p}{a/p}}
 \equiv1\pmod {p^{\nu_p(ab(a+b))}}
$$
for positive multiples of $p$ and use $J=1$ for a zero argument. The ratio is $J(N,N)J(M,sN)\equiv1\bmod p^{3r}$. Extend by polynomial continuity to signed $M$.

For $c=-4$, $s=1,2$, write $\ell=N-k$. The reflected summands whose sum is $B_s(N,M;-4)$ are
$$
 A_k=\begin{cases}
 \binom Mk C_k(-1)^\ell C_\ell,&s=1,\\
 \binom M{2k} C_k\,4^\ell\binom{M-k-1/2}{\ell},&s=2.
 \end{cases} \tag{8}
$$
Indeed for $M\ge0$ the series in $z^N x^M$ of the defining sums is
$[S(1-x)]^{-1}(1-4z/[S(1-x)^s])^{-1/2}$ with $S=1+4z$. For $s=1$ this is $S^{-1/2}(1-x)^{-1}(1-4zx/(1-x))^{-1/2}$. For $s=2$ use $S(1-x)^2-4z=(1-Sx)^2-4zSx^2$ to expand it as $\sum_k C_k S^{-1/2}(zS)^k x^{2k}(1-Sx)^{-2k-1}$. Extracting gives (8), then polynomiality gives all $M$. Half-integer factors with $4^\ell$ are integral by expansion of $S^{M-k}S^{-1/2}$.

For the center comparison take $M=-L$ with $L>0$ first. Set $t_k=\min(r,\nu_p(k))$. The factor $\binom M{sk}$ gives $r-t_k$ powers by extracting $M/(sk)$ when $k>0$. Each level $q=p^i$, $t_k<i\le r$, gives another power. If $k\bmod q>q/2$ use $C_k$. Otherwise use $C_\ell$ in the first case or the product
$$
 \frac{(-2)^\ell}{\ell!}\prod_{h=k+1}^{N}(2h-1+2L)
$$
in the second. The partial block includes the marked residue $(q+1)/2$, in addition to one hit per full block. At other levels full blocks suffice. Thus $\nu_p A_k\ge2(r-t_k)$.

For $p\mid k$, put $R(x)=J(x,x)$. The two summands in (8) equal, respectively,
$$
 (-1)^N\frac{L}{L+k}\binom{L+k}k C_k C_{N-k},\qquad
 (-1)^{N-k}\frac{L}{L+2k}\binom{L+2k}{2k}
 \frac{C_k C_{N+L}}{C_{k+L}}\binom{N+L}{N-k}.
$$
These follow by factorial cancellation. In the ratio to the summand with $N,L,k$ all divided by $p$, the signs and rational prefactors cancel. The noncentral ratios $J(L,sk)$ and, where present, $J(N-k,k+L)$ are $1\bmod p^{r+2t_k}$. Use
$R(x+y)=R(x)R(y)J(2x,2y)/J(x,y)^2$
at $(k,N-k)$ or $(k,L)$ to reduce the joint central ratio to $R(N)$ or $R(N+L)/R(L)$ at the same precision. Both are $1$ at that precision. With the summand bound this gives a difference divisible by $p^{3r}$.

For unit $k$, put $W_k=k^2 A_k$. These weights are in $p^{2r}\mathbb Z_p$ even at the intervening nonunits. Dividing successive terms for $k\ge2$ gives
$$
 \frac{W_k}{W_{k-1}}=
 (1+(L/s)/(k-1))(1-N/(k-1))
 \begin{cases}
 (2k-1)/(2k-1-2N),&s=1,\\
 (2k-1+L)/(2k-1+2L),&s=2 .
 \end{cases}
$$
Within either open half of any block of length $q=p^i$, $1\le i\le r$, the two adjacent indices avoid $q\mid k-1$ and $q\mid2k-1$. The ratio is $1\bmod p^{r-i+1}$, hence weights are constant modulo $p^{3r-i+1}$ there. Unit inverse squares sum to zero modulo $q$ on each half. On all units this follows by multiplication by 2 and inversion of 3, and negation exchanges halves. Replace each weight first by a representative on its level-$r$ half. The weighted inverse-square sum vanishes modulo $p^{3r}$. Refine from level $i+1$ to $i$. The partitions nest on units, and each change is divisible by $p^{3r-i}$ against a sum divisible by $p^i$. The final pointwise error at level 1 is in $p^{3r}$. This proves the required unit-sum bound. Approximate arbitrary $M$ by negative multiples of $p^r$ as before. This finishes the center comparison.

### Detecting the initial classes

At $m=0,n=r=1$ the difference is
$$
 f(c)=c^5+10c^4+60c^3+200c^2+349c+250.
$$
If $\nu_5(c)<0$ the monic term alone has minimum valuation. For integral $c$, reduction at the 125 residues gives exactly $0,49,72,121,123$ as roots. One may also use $f\equiv c^5-c\bmod5$ and $f'\equiv-1\bmod5$, so the five displayed roots exhaust the unique lifts. At $m=-1,n=r=1$ the difference is
$$
 c^5-c+\sum_{1\le k\le4/s}\binom5k C_k(-1)^{sk}\binom4{sk}c^{5-k}.
$$
Indeed the smaller sum equals $c$ and $\binom{-5+sk}{sk}=(-1)^{sk}\binom4{sk}$. Its residues are as follows.

| $s$ | 0 |49|72|121|123|
|---|---:|---:|---:|---:|---:|
|1|0|25|100|0|50|
|2|0|75|50|0|75|
|3|0|35|70|115|80|
|4|0|85|120|40|5|
|$\ge5$|0|75|60|105|95|

Consequently $c=b+d$ with $b\in B_s^*$ and $e=\nu_5(d)\ge3$. If $d=0$ the center comparison applies at every depth.

### Perturbation and exact failure depth

For finite $e$ let $N=n5^a$, $M=mN$. Choose the positions contributing $d$ first, or use $\binom Nk\binom{N-k}j=\binom Nj\binom{N-j}k$. This gives
$$
 B_s(N,M;b+d)-B_s(N,M;b)=
 \sum_{j=1}^N \binom Nj d^j B_s(N-j,M;b). \tag{9}
$$
The upper shift stays **fixed** at $M$. We claim
$$
 \nu_5 B_s(N-j,M;b)\ge a-\lfloor\log_5(2j)\rfloor. \tag{10}
$$
Count levels $q=5^i>2j$, $1\le i\le a$. At zero the central binomial $C_{N-j}$ carries at each such level. At $-4$ apply (8) at length $N-j$. For a given summand the levels $q\nmid k$ are covered by $\binom M{sk}$ since $5\nmid s$ and extraction of $M/(sk)$ gives at least $a-\nu_5(k)$ when positive. When $q\mid k$ the remaining length $\ell=N-j-k$ has residue $q-j>q/2$. This gives a carry in $C_\ell$ for $s=1$. For $s=2$ the relevant product up to sign is
$$
 \frac{2^\ell}{\ell!}\prod_{h=k+1}^{N-j}(2h-1-2M).
$$
Each complete block supplies one multiple of $q$, and the partial block also contains $(q+1)/2$ modulo $q$ since $q\mid M,k$. All other levels have nonnegative net contribution. This includes $k=0$ and zero summands may be dropped. This proves (10).

The $j$th summand of (9) now has order at least
$$
 2a+je-\nu_5(j)-\lfloor\log_5(2j)\rfloor\ge 2a+e.
$$
Here $\nu_5\binom Nj\ge a-\nu_5(j)$ and each of the two losses is at most $j-1$ since $2j<5^j$. The inequality is strict for $j>1$ because $e\ge3$. If $e\ge R+2$, then $2(r-1)+e\ge3r$ for every $r\le R$. Applying (9) at both scales and using the center comparison proves sufficiency.

For $m=0,n=1$, the center values at length $h$ are $C_h$ or $(-1)^h C_h$ by (8) or the original formula. The $j=1$ term has order exactly $2a+e$ since doubling $5^a-1$ produces exactly $a$ carries. Thus if $e<R+2$ choose $r=e-1\le R$. The lower perturbation has order $3r-1$, the upper has order $3r+1$, and the center difference has order at least $3r$. The first failure is therefore **exactly** at $e-1$, with order $3r-1$. This proves Theorem 3 and shows that only $m=0,n=1$ through depth $R$ and $m=-1,n=1$ at depth one are needed for necessity.

## 6. What the computations establish about precision

The full grid in `deep.csv` uses $s=3,4,6$, $p=5,7,11,13,17,19$, $m=-p,-3,-2,-1,0,1,2,3,p$, $n=1,2,3$, and all depths through 5. It adds $(p,m,n)=(13,13,5),(5,-1,5),(7,2,7)$ for every step. The starting rectangle gives 1,296 genus-one tests. The enlarged set gives **1,320**. There are 440 additional quadratic tests for equal traces at step 6 and 330 degree-four tests at step 6. These totals count recurrence evaluations, not distinct primes or independent proofs. The table gives **observed minima** of the valuation of $Q_a\Delta$. Multiples include zero.

| $s$ | trace | $m$ | $r=2$ | $3$ | $4$ | $5$ |
|---|---|---|---:|---:|---:|---:|
|3,4 individually|nonzero|unit|3|5|7|9|
|3,4 individually|nonzero|multiple|3|5|7|9|
|3,4 individually|zero|unit|3|5|8|10|
|3|zero|multiple|3|6|9|11|
|4|zero|multiple|3|6|8|11|

* At $p=m=13,n=5$, **each** genus-one step attains $3,5,7,9$. Thus even $p\mid m$ does not buy a uniform digit. Testing only $n\le3$ would miss this. For $m=0$ separately the center reduces to $(-1)^N C_N$ and the differences themselves have order at least $3r$.
* At $p=5,s=3,m=n=1$ the orders are $3,5,8,10$. Thus neither $2r$ nor $3r-2$ holds uniformly for inert primes. The latter fails even at depths 4 and 5. At $p=5,s=3,m=5,n=2$ the orders are $3,6,9,11$, refuting both uniform upgrades even with the two restrictions combined. In the inert case Theorem 1 also gives $\nu_p\Delta_r\ge\lfloor3r/2\rfloor$ by induction from $\nu_p\Delta_1\ge1$. **Whether $2r$ holds for every inert case restricted to $r\ge4$ remains open here.** There is no claim of pointwise sharpness for each untested depth.
* At $p=7,s=3,m=n=1,r=3$ replacing $-4$ by $+3$ lowers order 5 to 4. At $p=5,s=3,m=n=1,r=3$ changing the sign on $p^3$ does the same. These controls check the integer lift and the determinant sign.
* At step 6 the minimum product orders are $6,8$. One should not infer $2r-1$ from the passing $r=4,p=7,m=n=1$ sample.

## 7. Prior-art boundaries

This is a targeted literature and sequence search. The distinction between the classical tools and the application concerns what was found in the cited sources. It cannot certify absence elsewhere.

| Source checked | Established context | Boundary of this application |
|---|---|---|
| Atkin–Swinnerton-Dyer and Honda, reviewed by [Li–Long](https://arxiv.org/abs/1303.6228) | Frobenius congruences, formal groups and modular forms | Applied to the low-index differentials in section 3. There is no hypothesis that the original Bala sums are modular Fourier coefficients. |
| [Coster–van Hamme, 1991](https://ir.cwi.nl/pub/1600/1600D.pdf) | CM supercongruences of ASD type for Legendre polynomials | A precedent for elliptic supercongruences. The two-variable extraction (1)–(3) and high-index calculation are additional steps. |
| [Li–Long–Tu, A Whipple formula revisited](https://arxiv.org/abs/2103.08858) | Hypergeometric transformations, Galois representations and modularity | The specific Whipple data differ from the free integer shift and step parameter here. |
| [Osburn–Sahu–Straub](https://arminstraub.com/downloads/pub/supercongruences-sporadic.pdf) | Prime-power congruences for sporadic Apéry-like sequences and binomial techniques | Direct background for center congruences and block arguments. |
| [Sun–Tauraso](https://arxiv.org/abs/0805.0563) | Central-binomial sums, including harmonic weights and prime-power cutoffs | Related to the first-digit sums. The proof here bypasses a harmonic lift of the earlier digit heuristic. |
| [Bala, A363985](https://oeis.org/A363985) and [A363986](https://oeis.org/A363986) | The families with steps 1 and 2, and the proposed $3r$ tower | The step-3 and step-4 difference recurrence and the variable-base local classification are separate statements. |
| [Beukers–Vlasenko, Dwork crystals I](https://academic.oup.com/imrn/article/2021/12/8807/5843658) | Cartier operators, constant terms and formal derivatives | The explicit weight $-G H_\alpha$, its reduction and the transfer estimate are proved here. No ordinary-crystal hypothesis is imposed at inert primes. |

I found no statement of the full signed, all-$n$, all-depth step-3/4 result in this search. The candidate contribution is the proof linking those sums to elliptic congruences and the precision correction for step 6. The proposed 5-adic result was already in the supplied audit. This report supplies its proof and independent tests. I would retain a candidate pending outside review pending outside review and a broader priority check.

## 8. Reproduction and assurance

Run from this directory. No reference implementation is imported or executed. All three Python scripts use the standard library and explicit exceptions, with zero bare assertions. The supplied CSV makes the grid audit runnable without a compiler. Recompute it for a full replay.

```bash
g++ -Wall -O3 -std=c++17 -fopenmp deep.cpp -o deep
./deep > replay.csv
cmp deep.csv replay.csv
bash repeat.sh verify_asd verify_bridge verify_locus
bash build.sh
```

`repeat.sh` runs `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` separately and compares stdout byte for byte. The receipts (`replay.log`, `lean.log`) and `repeat.sh` are from the author's working tree and are not shipped in this PR.

| Output | SHA-256 |
|---|---|
| `deep.csv` | `f049a84365852bd47c741286376865452bfdc0cb59dabc7e8958d587072b9c22` |
| `verify_asd.log` | `58c401454da741af6dbec7abc3256585a5fbee5c841dd70ec77512cf826d9ea6` |
| `verify_bridge.log` | `3d4a3dbc7a4e1cb154e52fa8591f34e7ce5c56fc09617fcba1b7291fc3fe9ad9` |
| `verify_locus.log` | `e80e9d716854f05328ba9a55db6797eaae44b621f65c4687b25ec1180f6148d1` |

* `deep.cpp` uses the ratio of consecutive summands, stripping prime powers and accumulating a common denominator for the running sum with one final unit inversion. Products use unsigned 128-bit intermediates with modulus $p^{14}$, and the valuation columns are capped at 14. Negative shifts stop at the first zero. `Q` columns use $a$, and `P` columns the product with $b$. Only step 6 uses both. The repeated-factor columns for steps 3 and 4 are diagnostics.
* `verify_asd.py` recomputes the trace by character sums, audits the entire grid with expanded polynomials, and independently evaluates 1,848 entries with factorial and inverse-factorial tables and 1,041 by direct integer arithmetic. These overlap. The largest grid entries rely on the C++ computation. It checks the false lift, false sign, incompatible traces and sharp product failures.
* `verify_bridge.py` needs no CSV. It constructs $H_\alpha$ independently from $D\log\alpha=s/y$ and $H_\alpha(0)=-\log(4^{p-1})/p$. The logarithm is truncated only after the omitted terms vanish to the required precision by $i-1-\nu_p(i)$. It tests 202 Cartier coefficients and 40 direct comparisons using $PF=-4y$. Dropping the measure factor fails 38 times.
* `verify_locus.py` needs no CSV. It checks the filters, 40 one-digit lifts through $R=5$, 1,620 ball samples, 936 bounds, and three negative controls. For the deepest lifts it truncates (9) where $je\ge3R$. It also checks against the independent Laurent constant term of $(X+X^{-1}+2+c)^N$ for $m=0$ through depth four.

### Lean scope

`build.sh` runs the following inside the requested lock.

```bash
flock /tmp/lean_build.lock bash -ec '
  lean --version
  lake build
  lake env "$HOME/.local/bin/leanchecker" --fresh CmAsdCore
'
```

The toolchain is Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Pure `import Init`, zero proof holes, zero warnings, build and fresh checker both returned 0. This version prints “does not depend on any axioms” for an empty list. The literal output was recorded in `lean.log`, which is not shipped in this PR.

| `#print axioms` result | Declarations in `CmAsdCore` |
|---|---|
| `[]` | `signedFilters`, `rootCheck`, `allRoots`, `failureDigit`, `radiusDigit`, `shiftFactor`, `twistTerms` |
| `[propext]` | `chooseShift`, `scaled`, `split`, `reduceStep`, `poisson` |

These certify the cleared identities, the two filters and the depth arithmetic. The signed reduction and split polynomial use the standard integer lemmas in Init. The formal power series, convergence, valuation estimates, elliptic Frobenius argument and universal quantifiers of the three mathematical theorems are outside this Lean core.
