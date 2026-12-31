# Sharp asymptotic divisor bound at fixed field size

Write $D=\deg G$, $s=\dim_{\mathbb F_q} L(G)$ and $N=N(F)$ for the number of rational places of a global function field with full constant field $\mathbb F_q$. Write $g$ for its genus. The question is how many rational places one unit of degree can support as the dimension grows.

**Theorem.** For each fixed prime power $q$, every sequence with $s\to\infty$ satisfies $\limsup N/D\le q-1$. Equality is attained as a limit with $D/g\to0$, $G$ supported at one rational place, and $\mathbb F_q(L(G))=F$. The same limit holds using just the $N-1$ rational places away from $G$.

Equivalently, the sharp asymptotic lower bound for $(q+1)D/N$ is $(q+1)/(q-1)$ when $N>0$. Over $\mathbb F_{16}$ this is $17/15$. A second construction attains it above any fixed even level of the Garcia–Stichtenoth tower, or as that level grows.

## Quantifiers in Remark 4.3

[Ben-Aroya and Ta-Shma, pp. 266–267](https://theoryofcomputing.org/articles/v009a005/v009a005.pdf#page=14) ask whether a denominator $f(\ell)$ can grow without bound for $s>\ell$. The theorem rules this out even along sequences with $D/g\to0$. In fact one may prescribe any positive cap $\eta_\ell$ on $D/g$ and take the level sufficiently large at each $\ell$.

For $\ell\ge1$ let $C_q(\ell,\eta)$ be the infimum of $(q+1)D/N$ with $s>\ell$, $N,g>0$, $D/g\le\eta$ and the stated support and generation conditions. Our finite inequalities give

$$
\frac{q+1}{q-1}\frac{\ell}{\ell+2}
\ \le\ C_q(\ell,\eta)\ <\ \frac{q+1}{q-1}
\qquad(\eta>0).
$$

This determines the limit uniformly in the cap. It leaves the finite infimum undetermined. At fixed $q$ no such asymptotic factor tends to 1. If the fields vary, the sharp factors tend to 1 as $q$ increases.

## Counting vanishing orders

Set $H_i=1+q+\cdots+q^{i-1}$ with $H_0=0$, and $L_s=\sum_{i=0}^{s-1}H_i$. Take $s\ge2$. Each of the $H_s$ lines of sections has an effective divisor $(u)+G$ of degree $D$. At a rational place $P$, order at least $j$ cuts out $L(G-jP)$, of codimension at most $j$ by taking successive residues. It contains at least $H_{s-j}$ lines for $1\le j<s$.

Summing over orders counts multiplicity, including at poles allowed by $G$. Counting only rational places can only decrease total degree. Thus

$$
N L_s\le D H_s,\qquad (q-1)L_s=H_s-s,\qquad
(s-1)N\le(q-1)(s+1)D.
$$

The last inequality uses $2H_s\ge s(s+1)$ since $q^i\ge i+1$. This argument works even when sections identify different places. The coefficient is the one in [Homma, Theorem 3.2](https://arxiv.org/abs/1108.4975) for projective curves, with projective dimension $s-1$. We use the count directly on the function field.

## A multiplier that preserves splitting

Start with a field $B$ of genus $b$ and rational place $P$. Take functions $h,y_0$ with sole poles at $P$ of positive orders $S,s_0$ respectively. Assume the characteristic divides $S$ and does not divide $s_0$. Assume $h$ has $S$ distinct rational zeros and $y_0$ is nonzero at all other rational places away from $P$.

Put $F_0=B$ and, for $i\ge1$, take
$$
F_i=F_{i-1}(y_i),\qquad y_i^q-y_i=h y_{i-1},\qquad t_i=s_0+S H_i.
$$
At every chosen zero the right side vanishes at every level. Over $\mathbb F_{16}$, iterating $A(z)=z^2+z$ alone gives at most 16 rational roots of $A^{\circ j}(z)=0$. Here $A^{\circ4}(z)=z^{16}+z$, and the multiplier restores a zero right side after each group of four quadratic extensions.

**Ramification.** Suppose the sole pole upstairs at level $i-1$ is $P_{i-1}$, with $P_0=P$, and $y_{i-1}$ has order $-t_{i-1}$ there. The next right side has pole order $S q^{i-1}+t_{i-1}=t_i$, coprime to $q$. At any place above it, $qv(y_i)=-e t_i$. Hence $q\mid e$. Degree at most $q$ forces degree and index $q$, residue degree 1 and a unique place $P_i$.

Consequently $v_{P_i}(y_i)=-t_i$. This rational place keeps the constant field unchanged. Away from the pole the monic equation has derivative $-1$, so it defines a finite étale algebra there. The root is integral and there is no other ramification. All translations by $\mathbb F_q$ act since the extension has degree $q$.

Choose $0<B'<q$ and $A'$ with $qA'-t_iB'=1$. With $\pi$ a lower uniformiser, $\pi^{A'}y_i^{B'}$ is an upper uniformiser. Translation by a nonzero constant changes it by an element of order $qA'-(B'-1)t_i=t_i+1$, since $B'$ is prime to the characteristic. Hilbert's different formula gives $(q-1)(t_i+1)$. This also follows from [Stichtenoth, Proposition 3.7.10](https://link.springer.com/book/10.1007/978-3-540-76878-4).

**Genus and points.** Hurwitz gives $2g_i=q(2g_{i-1})+(q-1)(t_i-1)$. Iterating, with $g_0=b$, gives

$$
2g_k+S H_k=2b q^k+(q-1)(s_0-1)H_k+S k q^k.
$$

At a chosen zero the residue equation has $q$ simple rational roots. At every remaining finite rational place the first right side is nonzero, so there is no rational root. A rational place can only lie over a rational place. Hence for $k\ge1$ the count is $N=S q^k+1$, including infinity. Write $Y=N-1$.

**Exact spaces.** Let $A$ be the ring of functions on the base regular off $P$. The ring upstairs regular off $P_k$ is free over $A$ on the monomials $\prod_{i=1}^k y_i^{e_i}$, $0\le e_i<q$. Indeed the successive monic equations give this basis, and the finite étale domain over the smooth affine base is normal. It is therefore the integral closure there.

Put $n=q^k$ and $w_i=q^{k-i}t_i$. The monomial weights $\sum e_i w_i$ are distinct modulo $n$. Reduction modulo $q$ determines $e_k$, since $t_k$ is a unit modulo $q$. Subtract its term, divide by $q$ and repeat. A base coefficient contributes a multiple of $n$, so largest pole orders cannot cancel.

This also checks the genus. For a monomial of weight $w$, its residue class has $\lfloor w/n\rfloor$ gaps below $w$, then the $b$ gaps at $P$ shifted by $w$ and scaled by $n$. Summing and using the gap theorem gives
$$
2g_k=2bn+(q-1)\sum_{i=1}^k w_i-(n-1).
$$

## The rational base works for every prime power

Take $B=\mathbb F_q(x)$, $P=\infty$, $y_0=x$ and $h=x^q-x$. Here $S=q$, $s_0=1$, $t_i=H_{i+1}$. At level $k\ge1$ put $G=D P_k$ with $D=H_{k+1}$. We obtain

$$
Y=q^{k+1}=(q-1)D+1,\qquad N=(q-1)D+2,\qquad 2g_k+D=1+kY.
$$

In the order $x,y_1,\ldots,y_k$ the pole weights increase from $q^k$ to $D$, since $H_{i+2}-qH_{i+1}=1$. As $D<2q^k$, no product of two or more generators fits. The preceding basis argument gives precisely $1,x,y_1,\ldots,y_k$, hence $s=k+2$ and full field generation.

Now $(k-1)D<2g_k$, so $D<g_k$ for $k\ge3$ and $D/g_k\to0$. Both $N/D$ and $Y/D$ tend to $q-1$ from above. Taking $k$ arbitrarily large proves the claimed strict finite upper bound. For $q=16,k=3$ the tuple $(D,g,s,N)$ is $(4369,96120,5,65537)$.

**Projective consequence.** These sections have no common zero. The constant section works away from infinity and $y_k$ works at infinity. The resulting map is birational since the affine coordinates generate $F_k$. Its image is geometrically integral of degree $D$, since the pullback of the hyperplane bundle has degree $D$ and the map has degree one.

The $q^{k+1}$ affine rational tuples give distinct image points and infinity gives another. Thus the limsup of the maximal number of rational points per degree for irreducible projective curves is at least $q-1$. Together with [Beelen, Montanucci and Vicino, Theorem 1.5(1)](https://arxiv.org/pdf/2201.00602#page=2), this gives Homma's $D(q)=q-1$. This consequence uses the rational base alone.

## An extension above the second Garcia–Stichtenoth tower

Fix even $m\ge2$. Over $\mathbb F_{16}$ take the first $m$ variables starting with $x=x_1$ and
$$
x_{j+1}^4+x_{j+1}=\frac{x_j^4}{x_j^3+1}.
$$

Write $R=4^{m-1}$. The base genus $b=(2^m-1)^2<4R$ is the published [Garcia–Stichtenoth formula](https://doi.org/10.1006/jnth.1996.0147). Above infinity the right side has pole order one at each step. The valuation argument gives degree four and total ramification, so $x$ has pole order $R$ at the unique place $P$.

For $\alpha^4+\alpha\ne0$, the right side at $\alpha$ is $\alpha^5/(\alpha^4+\alpha)$, a nonzero norm divided by a nonzero trace in $\mathbb F_4$. Each such trace fibre has four elements, all again of nonzero trace. Thus all 12 eligible values split into $R$ places each.

Use just 11 such values in a set $U$. Define
$$
h=\prod_{\alpha\in U}(x-\alpha),\qquad
y_0=1+(x^{16}-x)u,\qquad (u)_\infty=(17R+1)P.
$$
Riemann–Roch gives the required $u$, since $17R>2b-2$ and increasing the coefficient by one raises the dimension from $17R+1-b$ to $17R+2-b$. Now $S=11R$, $s_0=33R+1=3S+1$, and $y_0=1$ at every finite rational place.

Take $k=2a$ with $a\ge3$, $v=16^a$ and $G=D P_k$ with $D=v t_a$. Then
$$
Y=11Rv^2,\qquad 15D=Y+(484R+15)v,\qquad 1<15D/Y\le1+46/v.
$$

In particular $4D<3Rv^2$ since $v\ge4096$. A nonconstant base function regular off $P$ of pole order $d$ would have at most $16d$ finite rational places, by counting its 16 finite fibres. Thus $d\ge12R/16=3R/4$. Omitting one split value ensures that no nonconstant base coefficient fits.

Now $16t_i-t_{i+1}=484R+15>0$. The weights $w_i$ decrease strictly and $w_a=D$. All exceed $11Rv^2/15$ by the pole formula, so no product of two fits. The basis is precisely $1,y_a,\ldots,y_{2a}$, of size $a+2$.

These sections recover $h=(y_{a+1}^{16}-y_{a+1})/y_a$ and then every earlier $y_i$ by backward substitution. The index of $\mathbb F_{16}(h,y_0)$ in $B$ divides both pole degrees $S$ and $3S+1$, so it equals 1. This proves full generation even though the original base generators need not lie in the space.

The genus formula gives $2g_k\ge S(kv^2-H_k)>(k-1)Y$, hence $D<g_k$ and $D/g_k\to0$ uniformly in $m$. Each degree 16 step factors as four Artin–Schreier steps because $A^{\circ4}(z)=z^{16}+z$ and the full degree is 16. Each quadratic step has the same odd pole order $t_i$, with total different $(8+4+2+1)(t_i+1)$.

## Scope and prior work

The [earlier counterexample](https://github.com/kolinhuang0427/open-math-results/blob/31809c956b629271fd5705cc83d6dc4e8c6e311e/targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound/COUNTEREXAMPLE.md) uses two quadratic steps and $D/g\to1/2$. Here every new equation uses the same multiplier. In both families $N/g\to0$, consistent with Drinfeld–Vlăduţ.

Theorem 4.4 in the original paper bounds $g$ above by $M(M-1)(s-2)+M(2r+1)$ where $D-1=M(s-2)+r$ and $0\le r<s-2$. In the rational family $g$ grows on the scale of $kD$ while that ceiling grows on the scale of $D^2/k$. There is room for both full generation and vanishing $D/g$.

The finite counting coefficient and the projective upper bound are prior results. Searches for Remark 4.3, Homma's constant, affine space filling curves and splitting towers found no matching sharp construction in the material examined. The priority of the constructions and the equality for Homma's constant remains unverified.
