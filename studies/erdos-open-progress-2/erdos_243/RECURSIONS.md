# Obstruction to constructions from a single rational recursion

This is a partial result for [Erdős #243](https://www.erdosproblems.com/243). It excludes a family of constructions with no sign, magnitude or frequency constraint on positive numerator increments. It does not bound arbitrary increments on all rational orbits.

## Statement

Write $h(P/Q)$ for the logarithm of the largest absolute coefficient of a relatively prime polynomial pair over $\mathbb Z$ defining a rational map, after removing common integer content. The same convention defines $h$ on rational constants.

**Theorem.** Suppose $1\le a_1<a_2<\cdots$ are integers, $a_{n+1}/a_n^2\to1$, and $\sum 1/a_n$ is rational. Suppose on some tail there are points $x_n\in\mathbb P^1(\mathbb C)$ and nonconstant rational maps $F_n,R_n$ over $\mathbb Q$ satisfying
$$
x_{n+1}=F_n(x_n),\qquad a_n=R_n(x_n).
$$
Assume $\deg R_n$ are bounded and $h(R_n)=o(\log a_n)$. Either of the following hypotheses suffices for the eventual Sylvester recurrence.

1. The $F_n$ belong to a finite set, with arbitrary choices at each step.
2. The $F_n$ are polynomials of bounded degree with $h(F_n)=o(\log a_n)$, their leading coefficients belong to a finite set, and all their coefficients have denominators dividing one fixed positive integer.

For example the second case permits monic integer polynomials with unrestricted lower coefficients subject to the height bound. The first permits arbitrary switching among finitely many rational formulas, even Möbius transformations. The initial $x_n$ need not be rational.

The proof uses the forced quadratic evolution from the tail reduction. Related work in the [December 2026 research branch](https://github.com/1337isnot1337/solved-conjectures/blob/734945a95ab4e6595afb7a172b0f3d309f714f33/research/erdos-graham-reciprocal-sum/classifying-rational-maps.md) studies individual rational representations of a denominator via critical values for $h(R_n)=o(n)$. We use the extra relation between successive inputs, at a much larger allowed coefficient height. No claim of priority is intended.

## From one orbit to polynomial identities

Use the [tail reduction](TAIL.md), with $C_n,D_n$ the product-cleared coordinates. Let
$$
r_n=C_{n+1}/C_n,\qquad c_n=r_n/2,\qquad b_n=r_{n+1}-r_n/4.
$$
Then $r_n\to1$, $h(r_n)=o(n)$ since $\log C_n=o(n)$, and the exact evolution is
$$
a_{n+1}=Q_n(a_n),\qquad
Q_n(X)=X^2/r_n-X+r_{n+1}=(X-c_n)^2/r_n+b_n.
$$
Indeed $D_{n+1}=a_n(C_n a_n-C_{n+1})$ and $C_{n+1}a_{n+1}=D_{n+1}+C_{n+2}$. Also $\log a_n\sim\kappa 2^n$ for some $\kappa>0$. To see this, summing the increments of $2^{-n}\log a_n$ gives a finite limit since $\log(a_{n+1}/a_n^2)\to0$. From a sufficiently late index $N$, all errors in the logarithmic recurrence have magnitude below one and $\log a_N>1$, so that the limit is positive.

Discard a finite prefix to ensure $b_n>c_{n+1}$ at every step. For any $m$ the numbers
$$
B_{i,m}=Q_{m-1}\circ\cdots\circ Q_i(c_i),\qquad i<m,
$$
with indices on this tail, are distinct and exceed $c_m$. Indeed $Q_i(c_i)>c_{i+1}$ and $Q_j$ is strictly increasing on $[c_j,\infty)$. An earlier start therefore gives a larger final value.

For all sufficiently late $n$ we have the **identity of maps**
$$
 R_{n+1}\circ F_n=Q_n\circ R_n. \tag{1}
$$
Otherwise, after clearing denominators the unequal maps give a nonzero polynomial $W$ with root $x_n$, of bounded degree and integer coefficients of absolute value $\exp(o(2^n))$ or smaller. This bound follows from a bounded number of operations on the coefficient tuples. We may exclude $x_n=\infty$, since then $a_n=R_n(\infty)$ would have height $o(2^n)$. Write $R_n=P/V$ in the defining normalization. The resultant in $X$ of $W(X)$ and $P(X)-T V(X)$ is a nonzero integer polynomial in $T$ because no root of $W$ is common to $P,V$. It vanishes at $a_n$ and has coefficients of magnitude at most $\exp(o(2^n))$ by the determinant formula. The elementary root bound contradicts $\log a_n\sim\kappa 2^n$. This proves (1).

## Poles and the reduction to polynomials

Write $d_n=\deg R_n$ and $f_n=\deg F_n$. We have
$$
d_{n+1}f_n=2d_n.
$$
The odd part of $d_n$ can only decrease by divisibility. Eventually $d_n=D2^{m_n}$ with $D$ a fixed odd number, $0\le m_n\le M$, and $f_n=2^{1+m_n-m_{n+1}}$. In particular a consecutive run of degree-one maps $F_n$ has length at most $M$.

For the pole set $P_n=R_n^{-1}(\infty)$ we have $P_n=F_n^{-1}(P_{n+1})$. The cardinalities are nonincreasing and eventually constant, say $s$. Each point of $P_{n+1}$ then has only one preimage under $F_n$, with full multiplicity $f_n$. There are at most two such points when $f_n>1$. For instance, place two such targets and their preimages at zero and infinity by Möbius changes. The map becomes $z\mapsto A z^{f_n}$, which has no further points of full multiplicity. Thus $s\le2$.

If $s=2$, the only possible critical points of $F_n$ lie in $P_n$, also true for degree one. Take any preimage of $c_i$ under $R_i$ and iterate it by the $F_j$. All images avoid the pole sets by (1). The first image is a critical point of $R_{i+1}$ and remains critical for every subsequent $R_m$. Indeed local degrees multiply in (1), $Q_i$ has local degree two at $c_i$, and the $F_j$ are unramified along that path. This gives all the distinct critical values $B_{i,m}$ for $R_m$, contradicting bounded degree as $m$ grows. A rational function of degree $d$ has at most $2d$ critical points, by differentiating in affine coordinates, counting any multiple poles among the zeros of the derivative numerator and allowing infinity as well.

Thus $s=1$. In case 1, the pole belongs to a fixed finite set at every late index. At indices with $f_n>1$ it is a critical point of one of finitely many maps, and otherwise it is the preimage of such a point under at most $M$ Möbius maps. Choose from finitely many Möbius coordinates to put it at infinity in each domain, transforming $F_n$ on both sides to match and $R_n$ by precomposition. All maps become polynomials and the $F_n$ still have only finitely many possibilities, now over $\mathbb C$.

In case 2 either all late poles are infinity, in which case the maps are already polynomials, or they are all finite, since $F_n(\infty)=\infty$. In the latter case write $P_n=\{p_n\}$. The unique-preimage property implies $F_n(X)=p_{n+1}+A_n(X-p_n)^{f_n}$, where $A_n$ is its leading coefficient. In the coordinate $z=1/(X-p_n)$, the map is $z\mapsto z^{f_n}/A_n$, from a finite set. The $R_n$ become polynomials.

We now have polynomial identities (1) satisfying one of the following two conditions. Either the $F_n$ range over a finite complex set, or we retain the rational height and coefficient hypotheses of case 2 with all $R_n$ polynomials.

## Common polynomial components

We give the elementary decomposition fact used to handle variable degrees. A normalized right component of $P$ is a monic polynomial $H$ with zero constant term such that $P=U\circ H$.

**Lemma.** If $A\circ P=B\circ L$ for nonconstant complex polynomials, then $P,L$ share a normalized right component of degree $g=\gcd(\deg P,\deg L)$. For fixed $P$ there is at most one normalized right component of any prescribed degree.

**Proof.** Write $T=A\circ P=B\circ L$ of degree $N$, with leading coefficient $a$, and put $p=\deg P$, $l=\deg L$. For large positive $t$ the $N$ solutions of $T(X)=at^N$ can be labelled $x_j=t(\zeta^j+o(1))$, $0\le j<N$, where $\zeta$ is a primitive $N$th root of unity. This follows by scaling $X=tZ$ and continuity of the simple roots of $Z^N-1$. Distinct indices modulo $N/p$ give distinct $P$-values by their leading terms. There are at most $N/p$ such values since each solves $A(Y)=at^N$. Hence the classes of equal $P$-value are precisely those residues. The same holds for $L$, so each class of equal pairs $(P,L)$ has size $g$.

Consider the monic gcd in $\mathbb C(X)[Y]$ of $P(Y)-P(X)$ and $L(Y)-L(X)$. Its coefficients belong to $\mathbb C[X]$, by Gauss's lemma after making both polynomials monic in $Y$. Outside finitely many $X$ it specializes to the monic gcd, by Bézout for the remaining coprime factors. At $X=x_j$ its roots are exactly the $g$ points of the pair class, all simple since they are simple roots of $T(Y)-at^N$. Thus the gcd has degree $g$ in $Y$. Its constant coefficient as a polynomial in $Y$ has magnitude asymptotic to $t^g$ at $X=x_j$, as the product of the $g$ roots up to sign. Consequently that coefficient is a polynomial of degree $g$ in $X$. Normalize it by subtracting its constant term and dividing by its leading coefficient to obtain $H$.

On each pair class $H$ is constant, and those $g$ points exhaust the fiber. Both $P,L$ are constant on infinitely many full fibers of $H$. Any polynomial constant on those fibers is a polynomial in $H$. Indeed expand it as $\sum_{k=0}^{g-1}X^k U_k(H(X))$ by division by the monic polynomial $H$. On each fiber the resulting polynomial of degree less than $g$ takes just one value on $g$ distinct points, so all $U_k$ for $k>0$ vanish on infinitely many values. This proves existence. For uniqueness, if $P=U\circ H$ with $\deg H=g$ and $\deg U=u$, the coefficients of $P$ in degrees $gu-1$ down to $gu-g+1$ after division by the leading coefficient determine the successive lower nonconstant coefficients of $H$ recursively, with factor $u$ on the new unknown in each equation. The constant term is zero. $\square$

Take $J=M+1$ and $L_n=F_{n+J-1}\circ\cdots\circ F_n$. Its degree $2^{J+m_n-m_{n+J}}$ is divisible by $2^{m_n}$. By (1) iterated $J$ times, $L_n,R_n$ have a common normalized right component $H_n$ of degree $2^{m_n}$. Write $R_n=S_n\circ H_n$, so $\deg S_n=D$. Both $H_n$ and $H_{n+1}\circ F_n$ are right components of the composition of $J+1$ consecutive maps starting at $n$, and the latter has twice the former's degree. The lemma and uniqueness therefore give
$$
H_{n+1}\circ F_n=U_n\circ H_n,\quad \deg U_n=2,\qquad
S_{n+1}\circ U_n=Q_n\circ S_n. \tag{2}
$$
Here the last equality follows by cancelling the surjective $H_n$.

When $F_n$ vary over finitely many possibilities, so do $H_n,U_n$. In the rational polynomial case the recursion for coefficients in the uniqueness proof shows that the $H_n$ have bounded coefficient denominators and logarithmic height $o(2^n)$. Indeed the length $J$ is fixed, the $L_n$ have bounded denominators and finitely many leading coefficients, and all divisions in that recursion use this finite data. Recovering the outer coefficients in compositions with monic $H_n$ by subtracting leading powers shows that $U_n$ have bounded coefficient denominators, finitely many leading coefficients and height $o(2^n)$, and $h(S_n)=o(2^n)$.

## Odd degree and the critical orbit

At each step translate the input coordinate so the unique finite critical point of $U_n$ is zero. Its output is translated using the next step's coordinate. Denote the resulting quadratic by $A_n z^2+B_n$ and continue to denote the transformed observations by $S_n$. Either $A_n,B_n$ range over finite sets, or the $A_n$ range over a finite set of nonzero rationals, the $B_n$ are rationals with bounded denominators, and $h(S_n)=o(2^n)$. This follows since the critical point is minus the linear coefficient divided by twice the leading coefficient.

By (2), $(S_n(z)-c_n)^2$ is even. Hence $S_n(z)-c_n$ is odd, since it has odd degree $D$. In particular $S_n(0)=c_n$. Suppose $D>1$. If $S_n(z)-c_n=K z^D$, then
$$
 S_{n+1}(y)=\frac{K^2}{r_n A_n^D}(y-B_n)^D+b_n.
$$
Oddness about the output center forces the coefficient of $y^{D-1}$ to vanish, so $B_n=0$, which would give $S_{n+1}(0)=b_n\ne c_{n+1}$. Therefore there is a nonzero root of $S_n(z)-c_n$ at every step. Its first image under $A_n z^2+B_n$ is a critical point of $S_{n+1}$ by local degrees in (2). Its later images remain critical, because their $S_m$-values $B_{n,m}>c_m$ ensure that they are never zero. Again the number of distinct critical values is unbounded. This contradiction proves $D=1$.

## The linear case

Now write $S_n(z)=\alpha_n z+c_n$. The two coefficient equations in (2) are
$$
 A_n\alpha_{n+1}=\alpha_n^2/r_n,\qquad
 B_n\alpha_{n+1}=\beta_n:=b_n-c_{n+1}=r_{n+1}/2-r_n/4\longrightarrow1/4.
$$
In the rational polynomial case the $B_n$ in fact belong to a finite set. Since the $A_n$ lie in a nonzero finite set and $r_n\to1$, some fixed $K>1$ gives $K|\alpha_{n+1}|\le(K|\alpha_n|)^2$. If $K|\alpha_n|<1$ even once on this tail, iteration gives $-\log|\alpha_{n+j}|\gg_n 2^j$, contrary to $h(\alpha_{n+j})=o(2^{n+j})$. Thus the $B_n$ are bounded by the second equation, and have bounded denominators.

In both cases $B_n\ne0$ eventually. Consequently
$$
\frac{\beta_n r_n}{\beta_{n-1}^2}=\frac{B_n}{A_n B_{n-1}^2}\longrightarrow4.
$$
The right side belongs to a finite set, so equality to four holds eventually. To see the arithmetic force of this identity, define $G=\gcd(C_{n-1},D_{n-1})$ and
$$
 (u,v,w,z)=(C_{n-1},C_n,C_{n+1},C_{n+2})/G.
$$
These are integers with $\gcd(u,v)=1$ by the exact tail updates. At every sufficiently late step,
$$
 \delta_n:=\frac{\beta_n r_n}{4\beta_{n-1}^2}
 =\frac{u^2(2vz-w^2)}{(2uw-v^2)^2}.
$$
Since $\gcd(u,2uw-v^2)=1$, the reduced numerator of $\delta_n$ is divisible by $u^2$. In particular $h(\delta_n)\ge2\log u$, even without any assumptions on the input maps. Equality $\delta_n=1$ forces $u=1$. Then $C_{n-1}\mid D_{n-1}$, so $r_{n-1}$ is an integer and must equal one on this late tail. Thus $r_n=1$ eventually and the quadratic recurrence is Sylvester.

## Allowing arbitrary integral leading coefficients

There is an exact boundary when only the leading coefficients of the polynomial input rules are restricted. Under the original rational-sum and growth hypotheses, the following are equivalent.

* All late $C_n$ have prime factors in a fixed finite set.
* There is a representation as in the theorem with polynomial $F_n$ of bounded degree and $h(F_n)=o(\log a_n)$, whose **leading coefficients** have denominators supported on a fixed finite prime set. The lower coefficients can be arbitrary rationals subject to the height bound.

For the forward implication one can even require squarefree positive integer leading coefficients from a finite set, quadratic $F_n$, rational $x_n$, affine $R_n$, and $h(F_n),h(R_n)=o(n)$.

**Necessity.** Repeat the proof through the odd-degree reduction. The only changes needed concern the coefficients. If the single pole is finite then the input maps reduce to monomials $z^{f_n}/A_n$ as above, possibly with infinitely many different coefficients. Each normalized component $H_n$ is a pure power by uniqueness, and each $U_n$ is a quadratic monomial. The odd-degree argument would then give $S_{n+1}(0)=b_n\ne c_{n+1}$, impossible. Thus in the single-pole case it is infinity. The coefficient recursions for $H_n,U_n,S_n$ and the translations still involve only boundedly many rational operations, so all heights remain $o(2^n)$, even for unbounded coefficient denominators. The odd-degree reduction uses only (2) and the critical values. We again get $S_n(z)=\alpha_n z+c_n$, and
$$
 A_n=(\operatorname{lc} F_n)^{2^{m_{n+1}}},\qquad
 \gamma_n=C_n\alpha_n,\qquad
 \gamma_{n+1}=\frac{\gamma_n^2}{A_n C_n}.
$$
The first identity uses the monic normalization of $H_n,H_{n+1}$, and the last uses $A_n\alpha_{n+1}=\alpha_n^2/r_n$. We have $h(\gamma_n)=o(2^n)$. For each prime $p$ outside the fixed denominator set, $v_p(A_n C_n)\ge0$. If $v_p(\gamma_n)<0$ at one late index, the magnitude of this negative valuation at least doubles forever, violating the height bound. Hence $0\le v_p(A_n C_n)\le 2v_p(\gamma_n)$. If $v_p(\gamma_n)=0$ then $v_p(\gamma_{n+1})=0$ too. Outside the fixed set, every prime in every later $C_n$ or leading coefficient therefore divides the numerator of one fixed initial $\gamma_N$.

**Sufficiency.** Let $S$ be the finite set of primes in the $C_n$ on the tail. For each $p\in S$ put
$$
 w_{p,n}=\sum_{j\ge0}2^{-j-1}v_p(C_{n+j}),\qquad
 k_{p,n}=\lceil w_{p,n}\rceil.
$$
These are $o(n)$ because $v_p(C_m)=o(m)$ and the geometric weights have finite first moment. Since $2w_{p,n}=v_p(C_n)+w_{p,n+1}$, we have $2k_{p,n}-v_p(C_n)-k_{p,n+1}=2\lceil w_{p,n}\rceil-\lceil 2w_{p,n}\rceil\in\{0,1\}$. Thus
$$
 \gamma_n=\prod_{p\in S}p^{k_{p,n}},\qquad
 A_n=\frac{\gamma_n^2}{C_n\gamma_{n+1}},\qquad
 \alpha_n=\gamma_n/C_n
$$
give $A_n\mid\prod_{p\in S}p$. Take
$$
 x_n=(a_n-c_n)/\alpha_n,\qquad R_n(z)=\alpha_n z+c_n,\qquad
 F_n(z)=A_n z^2+\beta_n/\alpha_{n+1}.
$$
The two coefficient equations in the linear case hold by construction, so these inputs and observations realize the given orbit. All coefficient heights are $o(n)$ since $S$ is finite and $\log C_n=o(n)$. This proves the equivalence.

## A quantitative extension with varying leading coefficients

Let $u_n=C_n/\gcd(C_n,D_n)$ be the reduced numerator, and let $L_n^*$ be the least positive common denominator of all coefficients of the polynomial $F_n$. The conclusion of case 2 of the theorem still holds if its finite leading set and fixed denominator conditions are both replaced by
$$
 h(\operatorname{lc} F_n)+\log L_n^*=o(\log(2u_n)).
$$
In particular this allows unbounded leading coefficients of integral input polynomials. The degree and full height assumptions on the maps stay in force.

**Proof.** Assume a non-Sylvester orbit. Then $u_n\to\infty$ by the forced-tail reduction of [TAIL.md](TAIL.md), since a nonzero relative jump has magnitude at least $1/u_n$. Also $u_{n+1}\le r_n u_n\le 2u_n$ eventually, by divisibility of the clearing gcd. Use the necessity proof of the previous section up to its formula for $A_n$. No valuation argument or fixed denominator support is needed to reach that formula. In particular $h(A_n)=o(\log u_n)$. For the translated constant term $B_n$ of the quadratic $U_n$, the logarithm of its reduced denominator is $o(\log u_n)$. Indeed the calculations constructing the $H_j,U_j$ and translating the critical points use a bounded number of additions and multiplications and divide only by bounded integers or products of leading coefficients of $F_j$. Only $n\le j\le n+J+1$ occur. The denominator of a sum or product divides the product of the input denominators, and the hypothesis also bounds the log denominators of the reciprocals of those leading coefficients. Since $u_j\le2^{j-n}u_n$, each logarithmic contribution is $o(\log u_n)$.

It remains to control archimedean sizes. From $A_n\alpha_{n+1}=\alpha_n^2/r_n$ and $h(\alpha_n)=o(2^n)$, iterating forward gives
$$
 \log |\alpha_n|=\sum_{j\ge0}2^{-j-1}\big(\log |A_{n+j}|+\log r_{n+j}\big).
$$
For each $\varepsilon>0$ and all sufficiently large $n$, the magnitude of the summand before multiplication by the weight is bounded by $\varepsilon(\log u_n+j\log 2)$ for every $j\ge0$. Thus $\big|\log |\alpha_n|\big|=o(\log u_n)$. Since $B_n=\beta_n/\alpha_{n+1}$ and $\beta_n\to1/4$, combining this estimate with the denominator bound gives $h(B_n)=o(\log u_n)$. Now
$$
 h(\delta_n)=h\left(\frac{B_n}{4A_n B_{n-1}^2}\right)=o(\log u_{n-1}),
$$
contradicting $h(\delta_n)\ge2\log u_{n-1}$. This proves the extension.

## Limitation

The actual maps $Q_n$ always have small height. Their leading coefficients are $1/r_n$, which need not belong to a finite set. The theorem gives no way to replace these maps for a general hypothetical counterexample by inputs and observations in either of its two classes. The final equivalence is a characterization with a weaker coefficient condition. It neither rules out finite prime support nor proves such support under the hypotheses of #243. The unrestricted integer-seed question remains unresolved.
