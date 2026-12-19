# Polynomial certificates

## Two coefficient constructions

All coefficient vectors use increasing powers of $x$. The two constructors
import only standard arithmetic. Neither imports the other, a polynomial
library, a table of coefficients or the verifier's polynomial operations.

[The recurrence](../spectral/recurrence.py) starts at $p_0=1$ and uses
$p_1=x,2x,x$ for $T,U,P$ respectively. Both Chebyshev families obey
$p_{k+1}=2xp_k-p_{k-1}$. Legendre uses
$(k+1)P_{k+1}=(2k+1)xP_k-kP_{k-1}$. With $a=\alpha$, $b=\beta$,
$s=a+b$, $t=2k+s$, Jacobi starts at $p_1=((s+2)x+a-b)/2$ and uses
the following relation for $k\ge1$.

$$
\begin{aligned}
2(k+1)(k+s+1)t\,p_{k+1}
&=(t+1)\big[t(t+2)x+a^2-b^2\big]p_k\\
&\quad-2(k+a)(k+b)(t+2)p_{k-1}.
\end{aligned}
$$

[The explicit constructor](../spectral/explicit.py) expands
$U_n$ as the sum of $(-1)^j\binom{n-j}{j}(2x)^{n-2j}$ for
$0\le2j\le n$. For $T_n$, multiply each term by $n/(2(n-j))$ when
$n>0$. It expands Legendre by differentiating $(x^2-1)^n$ exactly
$n$ times and dividing by $2^n n!$. Jacobi uses the Leibniz expansion

$$
p_n(x)=2^{-n}\sum_{j=0}^n
  \binom{n+a}{j}\binom{n+b}{n-j}(x-1)^{n-j}(x+1)^j.
$$

The normalisations follow the [three-term relations](https://dlmf.nist.gov/18.9.i)
and [explicit formulas](https://dlmf.nist.gov/18.5).
The verifier compares all 3,249 scalar coefficients through degree 17.
Degree 17 supplies the boundary term for the last kernel.

## Gram matrices

For $w(x)=(1-x)^a(1+x)^b$ the Rodrigues identity reads

$$
w p_n=\frac{(-1)^n}{2^n n!}
 \frac{d^n}{dx^n}\big[(1-x)^{n+a}(1+x)^{n+b}\big].
$$

Integrating against any polynomial of degree below $n$ gives zero after
$n$ integrations by parts. All boundary terms vanish. Against $p_n$ the
remaining derivative is $n!$ times its leading coefficient
$2^{-n}\binom{2n+a+b}{n}$. Substitution $u=(1+x)/2$ then gives the
[squared norm](https://dlmf.nist.gov/18.3#T1)

$$
h_n=\frac{2^{a+b+1}(n+a)!(n+b)!}
 {(2n+a+b+1)n!(n+a+b)!}.
$$

For Legendre, $a=b=0$ and $h_n=2/(2n+1)$. The code expands
$w p_m p_n$ and integrates monomial by monomial. For Chebyshev it uses
$dx/(\pi\sqrt{1-x^2})$ for $T$ and the same measure times $1-x^2$
for $U$. The first measure has odd moments zero and even moments
$\binom{2j}{j}/4^j$ by $x=\cos\theta$. The squared norms are $1/2$
except for $T_0$, whose squared norm is 1. This keeps all entries rational.

Each of the 19 cases has all $13^2$ ordered entries checked against
$h_n\delta_{mn}$. They include Legendre separately from Jacobi $(0,0)$.

## Kernel, composition and series

Write $k_n$ for the leading coefficient of $p_n$. In the expansion of
$xp_n$ the coefficient of $p_{n+1}$ is $a_n=k_n/k_{n+1}$. Integrating
$xp_n p_{n-1}$ in either order shows that the coefficient of $p_{n-1}$
is $a_{n-1} h_n/h_{n-1}$. All lower terms vanish by orthogonality.
Subtracting the expansions in $x$ and $y$ and summing gives the
[Christoffel–Darboux identity](https://dlmf.nist.gov/18.2.v)

$$
(x-y)K_n(x,y)=\frac{a_n}{h_n}
 \big[p_{n+1}(x)p_n(y)-p_n(x)p_{n+1}(y)\big],
\qquad K_n=\sum_{j=0}^n p_j(x)p_j(y)/h_j .
$$

[The checks](../spectral/identities.py) compare the coefficients of
$x^i y^j$ for $i>j$. Antisymmetry supplies the rest. Each of the 323
identities also has four off-diagonal and two diagonal evaluations.
At $x=y$ the check uses
$K_n(x,x)=(a_n/h_n)(p'_{n+1}p_n-p'_n p_{n+1})(x)$.

Substitution $x=\cos\theta$ gives $T_n(x)=\cos(n\theta)$ and
$U_{n-1}(x)=\sin(n\theta)/\sin\theta$ in the open interval.
Composition and the Pell identity follow there, hence as polynomials
everywhere. The code expands all $17^2$ compositions directly and
compares them with the closed form for $T_{mn}$ through degree 256.
The Pell checks include $n=0$ with $U_{-1}=0$.

For $\sum_{k=0}^n c_kT_k$, set $b_{n+1}=b_{n+2}=0$ and use
$b_k=c_k+2xb_{k+1}-b_{k+2}$ down to $k=1$. Substituting
$c_k=b_k-2xb_{k+1}+b_{k+2}$ into the sum cancels all interior terms.
The result is $c_0+xb_1-b_2$, with the full constant coefficient.
The backward polynomial agrees with the explicit monomial sum for
every unit vector and a dense rational vector at each degree 0 through
16. Linearity covers all coefficient vectors at those degrees. A separate
numeric backward sweep checks each series at eight rational arguments.
