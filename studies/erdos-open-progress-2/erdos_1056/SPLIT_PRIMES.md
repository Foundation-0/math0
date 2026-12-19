# Widely separated indices near rational fractions of $p$

This note controls equal factorials near the points $j(p-1)/b$ for a fixed denominator $b$, where the indices may be a distance of order $p$ apart. It is a written proof only. The finite checks in [checks/central_binomial.py](checks/central_binomial.py) and [checks/central_field.py](checks/central_field.py) test the character-sum reductions (4) and the factorial power formula for 164 pairs $(p,b)$ with $5\le p\le251$, $3\le b\le16$, $b\mid p-1$, but not the counting argument.

**Theorem 4.** Fix $b\ge3$, let $D=\varphi(b)$ and let $1\le H\le X/(4b)$ be an integer. For primes $p=bm+1\in[X,2X]$ consider the indices
$$
1\le n<p,\qquad n=jm+h,\qquad 0\le j\le b,\quad|h|\le H .
$$
Outside at most
$$
O_b\Big(X^{1-1/D}H^2\Big(1+\frac{H\log(2H)}{\log X}\Big)\Big) \tag{3}
$$
exceptional primes, no two indices in one neighbourhood have equal factorials, and two indices in different neighbourhoods can have equal factorials only if both labels lie in $\{0,b\}\cup\{b/2\text{ if $b$ is even}\}$. In particular every fibre in the union of the neighbourhoods has at most three elements, or two for odd $b$. For $H=\lfloor X^{1/(3D)-\varepsilon}\rfloor$ the exceptional count is $O_b(X^{1-3\varepsilon})$.

This concerns primes $\equiv1\pmod b$ only, and it says nothing about indices outside the neighbourhoods.

## 1. Encoding the factorials by Jacobi sums

Write $F_j=(jm)!\bmod p$, $U=(\mathbb Z/b\mathbb Z)^\times$ with representatives $1\le s<b$, $[t]$ for the residue of $t$ in $[0,b-1]$, $\zeta=e^{2\pi i/b}$ and $R=\mathbb Z[\zeta]$. The cyclotomic polynomial is irreducible, so $1,\zeta,\dots,\zeta^{D-1}$ is a $\mathbb Z$-basis of $R$, the automorphisms are $\sigma_s:\zeta\mapsto\zeta^s$, and norms of elements of $R$ are integers. No ideal-theoretic input is used.

Fix a generator $g$ of $\mathbb F_p^\times$ and define ring maps $\rho_s:R\to\mathbb F_p$ by $\zeta\mapsto g^{sm}$, $s\in U$. An element killed by every $\rho_s$ lies in $pR$, by evaluating its reduced representative at $D$ distinct points. Let $\chi(g^u)=\zeta^u$, $\chi(0)=0$, and for $1\le i\le b-1$ put
$$
C_i=-\sum_{t\in\mathbb F_p}\chi^{-i}(t)\chi^{-1}(1-t).
$$
Under $\rho_s$ the summand becomes $t^{(b-[si])m}(1-t)^{(b-s)m}$; expanding and using that $\sum_tt^e$ is $-1$ when $p-1\mid e>0$ and $0$ otherwise gives
$$
\rho_s(C_i)=(-1)^{[si]m}\binom{(b-s)m}{[si]m},\qquad\rho_s(C_i)=0\iff[si]+s>b .
$$
In particular $\rho_1(C_i)=\binom{(i+1)m}{im}$. Set $D_0=D_1=1$ and $D_j=\prod_{i<j}C_i$ for $2\le j\le b$. Telescoping gives $\rho_1(D_j)=F_j/F_1^{\,j}$, and Wilson's theorem gives
$$
F_j^{\,b}=\rho_1(E_j),\qquad E_j=D_j^{\,b}(-D_b)^{-j}. \tag{4}
$$
For $i<b-1$ every conjugate of $C_i$ has absolute value $\sqrt p$ (the classical Gauss sum factorisation of Jacobi sums), and $C_{b-1}=\chi(-1)=\pm1$.

## 2. Factoring into a bounded set of monomials

By pigeonhole on $\{0,\dots,\lfloor p^{1/D}\rfloor\}^D$ there is a nonzero $\pi=\sum_{\nu<D}n_\nu\zeta^\nu$ with $|n_\nu|\le p^{1/D}$ and $\rho_1(\pi)=0$. Put $L_s=\sigma_{s^{-1}}\pi$, so $\rho_s(L_s)=0$ and $\prod_{s\in U}L_s=cp$ with $c\in\mathbb Z$, $1\le|c|\le D^D$.

For $i<b-1$ the set $S_i=\{s\in U:[si]+s>b\}$ has $D/2$ elements (pair $s$ with $-s$). The element $K_i=p^{-1}C_i\prod_{s\notin S_i}L_s$ lies in $R$ because its numerator vanishes under every $\rho_s$, and its conjugates are bounded by $D^{D/2}$, so $K_i$ ranges over a finite set depending only on $b$, and it is nonzero. Thus
$$
C_i=(K_i/c)\prod_{s\in S_i}L_s ,
$$
also for $i=b-1$ with $S_{b-1}=\varnothing$. Counting carries, the exponent of $L_s$ in $D_j$ is $\lfloor js/b\rfloor$ for $j<b$ and $s-1$ for $j=b$. So $E_j$ is a constant from a finite set depending on $b$ times a Laurent monomial $\prod_sL_s^{e_s(j)}$ with
$$
e_s(j)=j-[js]\quad(0<j<b),\qquad e_s(0)=e_s(b)=0 .
$$
Every $e_1(j)=0$. For $s\equiv-1$ the interior exponents $2j-b$ separate the labels except that the midpoint $j=b/2$ shares exponent $0$ with the endpoints. For large $p$ every factor with a negative exponent reduces to a unit under $\rho_1$ (exclude prime divisors of the finitely many constant norms; for $s\ne1$, $L_s$ occurs in $D_b$ and $\rho_1(D_b)\ne0$).

## 3. Eliminating one coordinate

For an admissible offset $h$, $(jm+h)!\equiv F_jR_{j,h}$ where, using $m\equiv-1/b$, $R_{j,h}$ is the product of $u-j/b$ over $1\le u\le h$ for $h\ge0$, or the inverse product over $h+1\le u\le0$ for $h<0$. Its numerator and denominator are at most $(b(H+1))^H$ in absolute value.

*Labels with different exponents.* Take $j\ne k$ with $e_{-1}(j)\ne e_{-1}(k)$, fix the offsets and the constants. By (4), a collision gives, under $\rho_1$, a congruence between two monomials in the $L_s$, $s\ne1$, with exponents the positive and negative parts of $e_s(j)-e_s(k)$ and coefficients in $R$ of height $\exp(O_b(1+H\log(2H)))$. Regard the $L_s$ as linear forms in the $n_\nu$ and substitute $n_0=-\sum_{\nu\ge1}n_\nu\zeta^\nu$, which is allowed because $\rho_1(\pi)=0$. The remaining $D-1$ forms are independent, so the resulting difference $G\in R[n_1,\dots,n_{D-1}]$ is a nonzero polynomial of degree $O_b(1)$. There are $O_b(X^{1-1/D})$ vectors $w=(n_1,\dots,n_{D-1})$. If $G(w)\ne0$, $p$ divides its nonzero norm, of logarithmic size $O_b(\log X+H\log(2H))$, which allows $O_b(1+H\log(2H)/\log X)$ primes $\ge X$. If $G(w)=0$, there are only $O_b(X^{1-2/D})$ such $w$ (a nonzero polynomial of bounded degree in $r$ variables has $O(\ell^{r-1})$ zeros in a box of side $\ell$); restoring $n_0$ costs $O_b(X^{1/D})$, and each nonzero $\pi$ has norm $O_b(X)$, hence $O_b(1)$ prime divisors $\ge X$. Summing over the $O_b(H^2)$ offset pairs gives (3).

*Within one neighbourhood.* At an interior label $j/b$ has a reduced denominator $v>1$, so a nonempty consecutive product of the $u-j/b$ has denominator $v^{\text{length}}$ and cannot equal $1$. At $j=0$ the factors are integers $\ge2$, and at $j=b$ they are negative integers of which only $-1$ has modulus one. So each ratio differs from $1$ over $\mathbb Q$, and counting prime divisors of the numerator of the difference costs $O_b(H^2(1+H\log(2H)/\log X))$ in total.

The pairs not covered by the exponent test are exactly those between the endpoints and the possible midpoint, and the neighbourhoods are disjoint for large $X$. $\square$
