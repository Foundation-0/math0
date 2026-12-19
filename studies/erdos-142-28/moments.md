# Moving the averaging interval and increasing the degree

Let $r(n)$ count ordered pairs of nonnegative summands from $A$, with repetition allowed. Write $d^*_{\rm Ab}$ for upper Abel density, the limsup as $x\uparrow1$ of $(1-x)\sum_{n\in S}x^n$. Put

$$
k=\frac{1093768}{10^6},\qquad
d_5=1-\frac{(6-k)^2}{32}=\frac{123888868159}{500000000000},\qquad
d_7=1-\frac{(8-k)^2}{48}=\frac{4749368159}{750000000000}.
$$

**Theorem.** If the missing sums have upper Abel density at most $d_5$ then $\limsup r(n)\ge6$. With upper Abel density at most $d_7$ we have $\limsup r(n)\ge8$. Both statements also apply to upper natural density, by summation by parts.

**Finite intervals.** Extend $H_B(m)$ and $h_B(m)$ from [the finite calculations](horizons.md) to $B=6,7$. For $4\le B\le7$,

$$
h_B(m)\asymp H_B(m)\asymp (m+1)^2.
$$

The upper bound at seven here has no numerical implied constant. In particular even if the counts below $m$ may be arbitrarily large, one cannot cover $[m,N]$ with ordered counts at most seven along any sequence with $N/(m+1)^2\to\infty$.

The analytic argument and the lower bound eight for asymptotic bases are due to [Jana Hesse, §§2–5 and Appendix A](https://github.com/azxer-gif/erdos-turan-lower-bound-8/blob/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf). Hesse uses $k=1367141/1250000$ for the density conclusions. Here we give a degree-eight rational certificate in the same coordinates and check that the estimates hold uniformly as the support and averaging interval both change. Only the density constants improve in the asymptotic assertion. The unrestricted [additive basis problem](https://www.erdosproblems.com/28) remains open.

## Uniform block estimates

We detail the needed version of Hesse's argument to specify the uniformity. Let $r(n)\le B_0$ globally for a fixed constant. This always holds for a single eventually bounded sequence, and below we arrange $B_0=7$ for the varying family. Set

$$
u=-\log t,\quad x=e^{-2t},\quad \sigma=1-x,\quad
f(z)=\sum_{a\in A}z^a,\quad
\alpha=\sigma f(x)^2,\qquad \beta=\sigma\sum_n r(n)^2x^n.
$$

Let $d$ be the Abel weight of the missing sums at $x$. Angle averages use probability measure on the circle. Brackets denote the average over any interval $U\le u\le U+L$ with **both** $U,L\to\infty$. Errors below are uniform for fixed $B_0$ and fixed derivative orders.

For the eventual cap five take $(a,b)=(6,8)$, and for seven take $(8,12)$. On the positive even counts in the respective ranges $r^2\le ar-b$. Odd counts can occur only at a diagonal $2j$ with $j\in A$, of total weight $\sigma f(x^2)\le\sqrt{B_0\sigma}$. Thus

$$
\beta\le a\alpha-b+bd+o(1).
$$

Any fixed exceptional prefix for a single sequence contributes $O(\sigma)$. For varying supports this step uses a global cap.

Put $z=e^{-t+i\theta}$ and $X=(2t)^{1/4} f(z)$. Choose a smooth function $0\le\eta\le1$ equal to one on $(-\infty,1/2]$ and zero on $[1,\infty)$. Use the periodic weight $q=\eta(2\log|\theta|/\log t)$ for $|\theta|\le\pi$, taking $q(0)=0$. It vanishes for $|\theta|\le\sqrt t$ and equals one beyond $t^{1/4}$. We need only the arc at zero. The derivatives $\partial_u q$ and $t\partial_\theta q$ are uniformly $O(1/U)$.

Write $\mathcal E$ for angle integration with weight $q$ followed by block averaging, and put $m_0=\mathcal E|X|^2$, $C=\mathcal E|X|^4$. Then

$$
m_0=\langle\sqrt\alpha\rangle+o(1),\qquad
C\le\langle\beta-\alpha^2\rangle+o(1).
$$

Indeed the full quadratic and quartic angle integrals are $\sqrt{2t/\sigma}\sqrt\alpha$ and $(2t/\sigma)\beta$ by Parseval. Both are bounded. The omitted quadratic mass tends to zero by Cauchy–Schwarz. For the fourth moment project $\sqrt\sigma f(z)^2$ onto the unit vector $\sqrt\sigma/(1-z)$. Their inner product is $\alpha$. Outside $|\theta|\le\sqrt t$ the vector's squared mass is $O(\sqrt t)$ by integrating $O(t/\theta^2)$. Cauchy–Schwarz on the inner arc therefore charges at least $\alpha^2-o(1)$ to the omitted fourth moment.

## Derivative identities

Use $D=-it\partial_\theta$, $U_j=D^j X$ and $W_{i,a}=D^a(U_i^2)$. For each fixed $j$, $\int|U_j|^4$ is uniformly bounded. The $n$th coefficient of $U_j^2$ in angle has absolute value at most $\sqrt{2t}(tn)^{2j}r(n)e^{-tn}$, whose squared sum is bounded by comparison with a geometric series. The same estimate with another factor $(tn)^a$ bounds $\int|W_{i,a}|^2$.

For either list $Z_l=U_l$ or $Z_l=W_{i,l}$ one has

$$
\partial_u Z_l= Z_{l+1}-(l+\lambda)Z_l,
\qquad \lambda=1/4\ \text{or}\ 2i+1/2
$$

respectively. Integration by parts in angle moves $D$ between the two entries of an averaged inner product at cost $O(1/U)$. Integrating its $u$ derivative costs $O(1/L+1/U)$ including the two endpoints. Thus raising either index by one multiplies the inner product by half the sum of the two current values of $l+\lambda$, up to $o(1)$. This applies also to two different $W$ lists. Consequently, with $(y)_r$ the rising factorial and $c_{ij}=\mathcal E(W_{i,0}\overline{W_{j,0}})$,

$$
\mathcal E(U_a\overline{U_b})=\frac{(1/2)_{a+b}}{2^{a+b}}m_0+o(1),
\qquad
\mathcal E(W_{i,a}\overline{W_{j,b}})
=\frac{(2i+2j+a+b)!}{(2i+2j)!\,2^{a+b}}c_{ij}+o(1).
$$

These numbers are real by angle reflection. To control rounding residuals we use

$$
|c_{ij}|\le 4(i!j!)^2 2^{i+j} C+o(1).
$$

For completeness, replace $e^{-t+i\theta}$ in $X$ by $e^{-tw+i\theta}$, retaining its prefactor. On $|w-1|=1/\sqrt2$, $w=s+iy$, this is $s^{-1/4}$ times the field at scale $st$ and angle $\theta-ty$. The log-scale shift is bounded, so its endpoint cost is $O(1/L)$, and the two weight changes cost $O(1/U)$ by the derivative bounds. Thus the weighted fourth moment at $w$ is $C/s+o(1)\le4C+o(1)$. Cauchy's formula at one and Jensen give $\mathcal E|U_i|^4\le4(i!)^4 2^{2i} C+o(1)$. Cauchy–Schwarz gives the displayed residual estimate.

## The rational certificate

Use monic polynomials $L_i(s)=\sum_{j=0}^i l_{ij}s^j$ given by

$$
l_{ii}=1,\qquad l_{i,j-1}=-\frac{j(2j-1)}{4(i-j+1)}l_{ij}.
$$

Put $Y_i=L_i(D)X$ and $Z_{ij}=Y_i\overline{Y_j}$. Then $\mathcal E Z_{ij}=\mathbf1_{i=j}(2i)!m_0/16^i+o(1)$ by the quadratic identity. This is Laguerre orthogonality for the probability weight proportional to $s^{-1/2}e^{-2s}$, or follows by finite substitution.

[rows.json](rows.json) contains five rows, each divided by $10^{32}$. The first two act on $Z_{ii}$ for $0\le i<8$, then $Z_{ij}+Z_{ji}$ for $0\le i<j\le8$ in lexicographic order. The next two act on $Z_{ij}-Z_{ji}$ in the same strict order. The last acts on $Y_iY_j$ for $0\le i\le j\le5$ except $(5,5)$, in lexicographic order. To find the data I extended Hesse's degree-five rows by zeros and used projected steps increasing the sum of squared means, correcting the coefficient of $c_{00}$ towards one and the other coefficients towards zero. The optimisation is unnecessary for verification.

For frequencies $s,v$ express the symmetrised $L_i(s)L_j(v)$ as $P_{ij}$ in $S=s+v,V=sv$. A monomial $S^a V^i$ operates on $X^2$ as $W_{i,a}$. Evaluate a pair of such polynomials by bilinearity using the quartic formula above. In a squared absolute value, entries $ij,kl$ contribute the pairing of $P_{il},P_{jk}$ for an intensity row, and $P_{ij},P_{kl}$ for the product row.

Sum the five resulting squared norms and collect $\ell_{ij}c_{ij}$ for $i\le j$. This bounds $B m_0^2+o(1)$ from below by Cauchy–Schwarz, since $\mathcal E1\le1$, where $B$ is the sum of the squares of the four intensity means after removing the common $m_0$ factor. Hence

$$
B m_0^2\le D_0 C+o(1),\qquad
D_0=\ell_{00}+\sum_{i\le j,\ i+j>0}4(i!j!)^2 2^{i+j}|\ell_{ij}|.
$$

[The expansion](moments.py) uses the recurrence for $s^r+v^r$. [The independent expansion](moment_oracle.py) uses the three-term recurrence for the monic polynomials and the substitution $(s-v)^2=S^2-4V$. They agree on $B$ and every coefficient. The residual sum is below $10^{-14}$, $D_0>0$ and $B/D_0>k$. These checks are exact rational comparisons.

## The two conclusions

For $y=\sqrt\alpha$ the function $ay^2-y^4$ has a concave majorant given by the line from the origin to its graph at $\sqrt{a/3}$ followed by the graph itself. Indeed the ratio to $y$ is maximised there and the two slopes agree. Subtracting $\kappa y^2$, with $\kappa=B/D_0<a/3$, the maximum of the majorant so adjusted is $(a-\kappa)^2/4$ at $y^2=(a-\kappa)/2$. Jensen's inequality and the estimates for $C,m_0$ now give

$$
\liminf\langle d\rangle\ge1-\frac{(a-\kappa)^2}{4b}
>1-\frac{(a-k)^2}{4b}.
$$

For a fixed sequence this proves the density assertions by taking $U=L\to\infty$.

Finally suppose a sequence of intervals $[m,N]$ permits cap seven and full coverage there, with $R=N/(m+1)^2\to\infty$. Keep only the summands in $[\lceil m/2\rceil,\lfloor N/2\rfloor]$ and form $f$ from those. The cap now holds globally. As in [the one-radius proof](horizons.md), summing the lost pairs gives

$$
d\le \sigma m +\sigma\lceil m/2\rceil f(x)+x^{\lfloor N/2\rfloor+1}.
$$

Average over $2\log(m+1)+\tfrac13\log R\le u\le 2\log(m+1)+\tfrac23\log R$. Both the left endpoint and length tend to infinity. Uniformly there, $(m+1)\sqrt{\sigma}\to0$ and $tN\to\infty$, so $d\to0$ by $\sqrt\sigma f(x)\le\sqrt7$. This contradicts the strictly positive lower bound for its block average. The Sidon construction supplies the matching order from below.
