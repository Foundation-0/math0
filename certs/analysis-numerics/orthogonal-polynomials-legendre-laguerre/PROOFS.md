# Certificate proofs

## Polynomial families

[The two constructors](src/families.py) share no polynomial operations. One shifts and combines coefficient vectors by the recurrences below. Each sequence starts at 1, with first-degree terms $x,2x,x,1-x$, respectively.

$$
\begin{aligned}
(n+1)P_{n+1}&=(2n+1)xP_n-nP_{n-1},\\
H_{n+1}&=2xH_n-2nH_{n-1},\\
He_{n+1}&=xHe_n-nHe_{n-1},\\
(n+1)L_{n+1}&=(2n+1-x)L_n-nL_{n-1}.
\end{aligned}
$$

The other constructor differentiates each term of $(x^2-1)^n$ exactly $n$ times and divides by $2^n n!$ for $P_n$. For Hermite it applies $(cx-D)^n$ to 1 with $D=d/dx$ and $c=2,1$. Conjugating $-D$ by the Gaussian factor gives $e^{cx^2/2}(-D)e^{-cx^2/2}=cx-D$. Both Hermite constructions use integers. For $L_n$ the second path uses the coefficient $(-1)^k\binom nk/k!$ obtained from $e^x D^n(e^{-x}x^n)/n!$.

For each Legendre polynomial the verifier checks $P_n(1)=1$, $P_n(-1)=(-1)^n$ and $P'_n(1)=n(n+1)/2$. It collects every coefficient in the following equations, with $p$ denoting the corresponding polynomial.

$$
\begin{aligned}
P:\ & (1-x^2)p''-2xp'+n(n+1)p=0,\\
H,He:\ &p''-cxp'+cnp=0,\\
L:\ &xp''+(1-x)p'+np=0.
\end{aligned}
$$

For every ordered pair the verifier multiplies the coefficient vectors and integrates the product term by term. The Gram entry is zero for $m\ne n$. The table gives the tested diagonal and the moments used to compute it. Gaussian odd moments vanish, with $(-1)!!=1$.

| Family | Measure | Moments | Squared norm |
|---|---|---|---|
| $P$ | $dx$ on $[-1,1]$ | $M_j=(1+(-1)^j)/(j+1)$ | $2/(2n+1)$ |
| $H$ | $e^{-x^2}dx/\sqrt{\pi}$ on $\mathbb R$ | $M_{2k}=(2k-1)!!/2^k$ | $2^n n!$ |
| $He$ | $e^{-x^2/2}dx/\sqrt{2\pi}$ on $\mathbb R$ | $M_{2k}=(2k-1)!!$ | $n!$ |
| $L$ | $e^{-x}dx$ on $[0,\infty)$ | $M_j=j!$ | $1$ |

The latter three moment formulas follow by integration by parts. For general Legendre degree, integration by parts $n$ times in Rodrigues kills every polynomial of lower degree. All boundary terms vanish. Writing $c_n=2^{-n}\binom{2n}{n}$ for the leading coefficient gives

$$
\int_{-1}^1 P_n^2\,dx=\frac{c_n}{2^n}\int_{-1}^1(1-x^2)^n\,dx
=\frac{c_n}{2^n}\frac{2^{2n+1}(n!)^2}{(2n+1)!}=\frac{2}{2n+1}.
$$

The middle integral follows by $u=(1+x)/2$ and repeated integration by parts.

## Christoffel–Darboux

Set $K_n(x,y)=\sum_{k=0}^n (2k+1)P_k(x)P_k(y)/2$. Multiply Bonnet's recurrence at $x$ by $P_k(y)$, subtract the expression with $x,y$ exchanged and sum in $k$. Successive cross terms cancel, giving

$$
(x-y)K_n(x,y)=\frac{n+1}{2}\left(P_{n+1}(x)P_n(y)-P_n(x)P_{n+1}(y)\right).
$$

Differentiate in $x$ before setting $y=x$. Then

$$
K_n(x,x)=\frac{n+1}{2}\left(P'_{n+1}P_n-P'_nP_{n+1}\right)(x)\ge\frac12.
$$

The constant summand gives the lower bound. The verifier compares the bivariate coefficients including the border of degree $n+1$ in each variable, then sums along $i+j=k$ and compares with the differentiated expression. It also accumulates the kernel independently on the Cartesian square of $\{j/8:-10\le j\le10\}$.

## Turán sign on the real line

Write $\Delta_n=P_n^2-P_{n-1}P_{n+1}$ and $T_n=n(n+1)\Delta_n/(2n+1)$ with $T_0=0$. Eliminating $P_{n+1}$ and $P_{n-2}$ by Bonnet gives

$$
T_n-T_{n-1}=\frac{n}{4n^2-1}(P_{n-1}^2-P_n^2).
$$

At $n=1$ this follows directly from $P_2$. The derivative identities are

$$
(1-x^2)P'_n=n(P_{n-1}-xP_n),\qquad
(1-x^2)P'_{n-1}=n(xP_{n-1}-P_n).
$$

For example, summing Bonnet in a formal variable $t$ gives $(1-2xt+t^2)G_t=(x-t)G$ with $G(x,0)=1$, hence $G=\sum P_nt^n=(1-2xt+t^2)^{-1/2}$. Comparing coefficients in $(1-x^2)G_x=tG+t(t-x)G_t$ proves the first identity. Use Bonnet once more for the second.

Subtracting the squared identities and cancelling a polynomial factor gives $(1-x^2)((P'_n)^2-(P'_{n-1})^2)=n^2(P_{n-1}^2-P_n^2)$. With $a_k=1/[k(4k^2-1)]$, summation by parts yields

$$
T_n=(1-x^2)\left[a_n(P'_n)^2+\sum_{k=1}^{n-1}(a_k-a_{k+1})(P'_k)^2\right].
$$

The bracket is strictly positive everywhere since $a_k$ decreases strictly to zero and $P'_1=1$. Thus for every $n\ge1$ the determinant is positive inside $(-1,1)$, zero at both endpoints and negative for $\lvert x\rvert>1$. The machine checks the polynomial factorization and each positive weight through degree 24. The grid includes 96 exterior witnesses, for example $\Delta_1(5/4)=-9/32$.

## Gauss–Legendre quadrature

For any $n\ge1$, orthogonality forces $n$ distinct simple roots in $(-1,1)$. Otherwise the product of linear factors at just the interior sign changes has degree less than $n$ and its product with $P_n$ has a fixed sign and nonzero integral.

For these roots $x_i$, let $\ell_i$ be the cardinal polynomials and set $w_i=\int_{-1}^1\ell_i$. Divide $f=qP_n+r$. For $\deg f\le2n-1$, both $q$ and $r$ have degree below $n$, allowing the zero polynomial. Orthogonality kills the integral of $qP_n$. Interpolation integrates $r$ and the nodes annihilate $qP_n$. Applied to $\ell_i^2$ this proves $w_i=\int_{-1}^1\ell_i^2>0$ for every order.

At a root $x_i$, the kernel $K_{n-1}(x,x_i)$ vanishes at every other node and integrates to 1 by orthogonality. Hence $1/w_i=K_{n-1}(x_i,x_i)=(1-x_i^2)P'_n(x_i)^2/2$ by the confluent and derivative identities.

### Two exact computations for orders 1 through 5

[The rational path](src/gauss.py) uses the factorial expansion of Rodrigues and divides each $x^m$ for $0\le m\le2n$. It reconstructs the dividend coefficient by coefficient and integrates $qP_n$ and $r$ separately. Empty quotient arrays mean zero. Remainders are padded to length $n$.

The radical path evaluates Bonnet and its derivative directly in quadratic extensions. Each positive node in the table occurs with its negative. Odd orders also have a single zero node. Each sign $s=\pm1$ selects one positive node for the last two orders.

| $n$ | Positive nodes | Weight of each such node | Weight at zero |
|---|---|---|---|
| 1 | none | — | $2$ |
| 2 | $\sqrt3/3$ | $1$ | — |
| 3 | $\sqrt{15}/5$ | $5/9$ | $8/9$ |
| 4 | $\sqrt{525+70s\sqrt{30}}/35$ | $1/2-s\sqrt{30}/36$ | — |
| 5 | $\sqrt{245+14s\sqrt{70}}/21$ | $(322-13s\sqrt{70})/900$ | $128/225$ |

A record `{"a":a,"b":b,"d":d}` encodes $a+b\sqrt d$, recursively. The outer radicands have respective norms $35^2\cdot105$ and $21^2\cdot105$, both nonsquares, so neither is a square in its lower field. Signs of opposing summands follow by comparing squared magnitudes. The code verifies interior roots, distinctness, positive weights and the derivative formula. It accumulates both signs of each node before descending to the lower field. Every radical coefficient must cancel before the result can be compared to the rational integral of the remainder.

For Gauss nodes the sum on $P_n^2$ is zero and its integral is $2/(2n+1)$. Thus the first missed monomial $x^{2n}$ has error $2/((2n+1)c_n^2)$. For **arbitrary** real nodes $z_i$, use $\prod_{i=1}^n(x-z_i)^2$ instead. Its integral is strictly positive and every weighted sum on those nodes vanishes. This proves the degree bound even for repeated nodes or signed weights.

## Equispaced rules

[Gauss–Jordan elimination](src/equispaced.py) inverts $V_{ki}=x_i^k$ with $x_i=2i/n-1$ for $0\le i,k\le n$. The verifier checks the inverse by cardinal evaluation and multiplies it by the exact moment vector. Independently it expands and integrates $\prod_{j\ne i}(nt-j)/(i-j)$ on $[0,1]$. The weights double under the interval change. Each negative weight gives a witness $\ell_i^2$ whose computed integral is positive and whose quadrature sum is $w_i<0$.

The normalized sum of absolute weights on $[-1,1]$ is $\sum_i |w_i|/2$. It equals 1 for a positive rule and increases from $6857/4725$ at 8 panels to $152921/49896$ at 10. The data also record interpolant minus function for $1/(1+25x^2)$ at $19/20$. Its magnitude grows at each even panel count from 2 through 12. This finite observation concerns interpolation, separate from quadrature exactness.

## Binary64 comparison

The Horner numerator is $2^{40}P_{40}$. Its coefficient at degree $40-2j$ is $(-1)^j\binom{40}j\binom{80-2j}{40}$ and odd coefficients vanish. Each integer is converted to binary64 before addition. Multiplication and addition round separately. Bonnet forms $((2k+1)x)P_k$ first. The [oracle](src/conditioning.py) uses the exact dyadic value of the input and the Leibniz expansion

$$
P_n(x)=2^{-n}\sum_{j=0}^n\binom nj^2(x-1)^j(x+1)^{n-j}.
$$

The exact monomial sum must agree. Both computed floats are then converted back to rational numbers for the relative error tests.

## Native scales and bounds

Let $S_n=n!d^n$ and $A_n=S_nP_n(a/d)$. The Legendre update is $A_{n+1}=(2n+1)aA_n-n^2d^2A_{n-1}$. Laguerre replaces $(2n+1)a$ by $(2n+1)d-a$. Both Hermites use $d^n$ as their scale. The kernel output is $2S_n^2 K_n$ and the determinant output is $(n+1)S_n^2\Delta_n$. The Gram scales for entry $(m,n)$ are $45045m!n!$, $64$, $1$ and $m!n!$ in the family order above.

The C reference uses closed-form integer coefficients, direct monomial sums and known diagonal norms. Before executing the hardware kernels, a checked scalar pass tests every add, subtract and wide product for signed overflow on the full finite grid. It checks each operand of a packed widening multiply against the signed 32-bit range. Full-width multiplication uses the low product and two cross products in base $2^{32}$, retaining the low 64 bits. The preflight ensures that this bit pattern represents the exact signed result. These checks apply to the fixed domain in the verifier.
