# Which carries can lift together?

Ahraz Arifuddin

Let $p$ be an odd prime, $s\ge3$, $h\ge1$ integers, $X=p^h$, $m=X-1$, $M=(p-1)/2$. I use falling binomials and write $v=v_p$, with $v(0)=\infty$. The order is the valuation of

$$
\Delta(X)=4-2\binom{X-1+s}{s}
 +\sum_{j=0}^p C_j\binom{p(X-1)+sj}{sj},\qquad
 C_j=(-4)^{p-j}\binom pj\binom{2j}j .
$$

All rational reductions below invert units after cancelling the indicated powers of $p$. We extend the evaluation to $s=0,1,2$ only as representatives of residue classes containing positive steps $s\ge3$.

## 1. Three digits after division by the prime

Put $q=(2^{p-1}-1)/p$, $D_0=-8q-4pq^2$. For $0\le u<p$ put

$$
H_u=\sum_{i=1}^u i^{-1},\quad J_u=\sum_{i=1}^u i^{-2},\quad
E_u=(H_u^2-J_u)/2,\quad P_u=\prod_{i=1}^u(1-p/i).
$$

For $1\le j<p$ use

$$
sj=pb_j+u_j,\quad 0\le u_j<p,\quad
w_j=\frac{\binom{2j}j}{j4^{j-1}},\qquad
W_j=C_j/p=(1+pq)^2w_jP_{j-1}.
$$

The identity follows by extracting $p/j$ from $\binom pj$ and cancelling the signs. Exactly the indices $j>M$ in this range have $v(W_j)=1$, because $(2j)!$ then includes $p$ once.

**Theorem 1.** The following formulas work without a restriction on the number of digits of $s$. Write $b=nX+t$, $0\le t<X$. Use $T(b)$ modulo $p^3$ given by

$$
T(b)=
\begin{cases}
1+[p=3]\,9n(n+1)/2 & t=0,\\
\displaystyle\frac{X(n+1)}{b}\left(1+p H_{\lfloor(t-1)/p^{h-1}\rfloor}\right)&t>0 .
\end{cases}
$$

Define

$$
U(b,u)=(1+pmH_u+p^2(m^2E_u-mbJ_u))
 \left(1+[p=3]\,9mb(b+m)/2\right),
$$

$$
R=\frac{C_p-2}{p}+[p=3]\,3C_p\,ms(s+m)/2.
$$

Then $\Delta(X)$ is divisible by $p$ and

$$
\boxed{F_h:=\Delta(X)/p\equiv D_0+
 \sum_{j=1}^{p-1} W_j T(b_j)U(b_j,u_j)+R T(s)\pmod{p^3}.} \tag{1}
$$

Let $f$ be any integral representative on the right. Order at least two means $f=0\bmod p$. On those hits order at least three means $f/p=0\bmod p$. **On the latter hits order at least four is equivalent to $f/p^2=0\bmod p$.** The explicit step polynomials in Section 3 give these last two tests without repeating the product.

### Proof of the rising factor

Separating multiples of $p$ in $\prod_{i=1}^{pb+u}(1+pm/i)$ gives the exact product of $\binom{X-1+b}b$ and the unit factors. If $t>0$ write the binomial as

$$
\frac Xb\prod_{i=1}^{b-1}(1+X/i).
$$

Multiples of $X$ telescope to $n+1$. All other factors are one modulo $p$. Hence the valuation is exactly $h-v(t)+v(n+1)$, including propagation into the upper digits. Only $i$ divisible by $p^{h-1}$ can affect the remaining product modulo $p^2$. Complete groups of nonzero residues contribute zero to the reciprocal sum by pairing opposites. The last group ends at $\lfloor(t-1)/p^{h-1}\rfloor$. The prefactor already contributes at least one power, proving the formula.

For $t=0$ use $\prod_{i=1}^{X-1}(1+nX/i)$. The layer $v(i)=h-2$, when present, contributes one modulo $p^3$ by the same pairing. Lower layers are individually one to this precision. The top layer is $\prod_{i=1}^{p-1}(1+np/i)$. At three it is $1+9n(n+1)/2$. For $p\ge5$, $J_{p-1}=0\bmod p$ by inversion and the sum of squares. Pairing $i$ with $p-i$ gives $H_{p-1}=-pJ_{p-1}/2\bmod p^2$. Thus the top layer is one modulo $p^3$. Taking $n=1$ also shows $C_p=2\prod_{i=1}^{p-1}(1+p/i)\equiv2\bmod p^3$ for $p\ge5$, and $C_3=20$ when $p=3$.

### Proof of the unit and endpoint factors

Write $B(l)=\prod_{i=1}^{p-1}(1+lp/i)$. Complete blocks of unit factors have ratio $B(l+m)/B(l)$ at block $l$. At $p\ge5$ they are one modulo $p^3$. The remaining $u$ factors give $1+pmH_u+p^2(m^2E_u-mbJ_u)$ by expanding $1/(pb+i)$. At three the exact full block is

$$
1+\frac{9m(2l+1+m)}{(3l+1)(3l+2)}
 \equiv 1+9m(2l+1+m)/2\pmod{81}.
$$

The denominator is $2\bmod9$. Multiplying $b$ blocks gives $1+9mb(b+m)/2\bmod81$.

The term at $j=p$ and the separate subtraction have **the same** rising factor $T(s)$. Their coefficient before division is $C_p$ times the product of $s$ complete blocks, minus two. At three this gives $R$ as stated. For $p\ge5$ the discrepancy from $C_p-2$ is divisible by $p^3$, enough unless $X\mid s$. In that case $p\mid s$. To gain the last power, the cubic elementary symmetric sum on all unit reciprocals vanishes modulo $p$ by pairing, so

$$
B(l)\equiv1+lpH_{p-1}+l^2p^2E_{p-1}\pmod{p^4}.
$$

The ratio minus one is consequently $p^3$ times an affine function of $l$ modulo $p^4$. Its sum over $s$ blocks vanishes to that precision since $p\mid s$. Finally $(4+(-4)^p)/p=D_0$. This proves (1), including the endpoint.

## 2. The support of the first digit

For $P=p^{h+1}$ the first test reduces to

$$
F_h\equiv -8q+\sum_{\substack{1\le j\le M\\sj\bmod P<p}}w_j\pmod p. \tag{2}
$$

Indeed $T(b_j)$ is one modulo $p$ precisely when $X\mid b_j$, and zero otherwise. Also $\sum_{j\le M}w_j=8q\bmod p$. For the latter identity, $\binom{2j}j/4^j\equiv(-1)^j\binom Mj$ by multiplying the factors, and integrating $((1-x)^M-1)/x$ from zero to one gives $-H_M$. Expanding $2^p-2$ by binomials and dividing by $p$ gives $2q\equiv H_{p-1}-H_M$.

**Theorem 2.** A nonempty support in (2) has unique parameters

$$
1\le d\le M,\qquad 0\le r<p,\qquad (d,r)=1,\qquad sd=aP+r .
$$

Its indices are exactly $j=d\ell\le M$ with $r\ell<p$. Conversely every such pair gives one residue of $s$ modulo $P$ at every height. It passes precisely when $\sum_\ell w_{d\ell}\equiv8q\bmod p$ on that segment. An empty support passes precisely when $p\mid q$.

**Proof.** If $sj=A_jP+u_j$ and $sk=A_kP+u_k$ with both remainders below $p$, then $P(A_j k-A_k j)=u_k j-u_j k$ has absolute value less than $P$, even for $j,k<p$. Thus all $A_j/j$ coincide. Reduce this fraction to $a/d$, allowing $0/1$. Then $d\mid j$, $sd-aP=r$ is a nonnegative integer below $p$, and $\gcd(r,d)=1$ since $P$ is a unit modulo $d$. Multiplication gives exactly the segment claimed. Conversely solve $sd\equiv r\bmod P$. Coprimality forces the fraction already reduced and $j=d$ is present. This also proves uniqueness. The same argument works for the full range $1\le j<p$ with $d<p$.

## 3. All lifts over a first residue

For a fixed residue write $s=s_0+zP$, $0\le s_0<P$. In (1) this replaces $b_j$ by $b_j+zjX$, leaving the remainders fixed. For $t>0$ the only changes in $T$ are $n\mapsto n+zj$ and a reciprocal factor $(1+zjX/b)^{-1}$. Its linear truncation suffices because $v(X/b)\ge1$ and another power is outside. For $t=0$ use the first line of $T$. The unit $U$ is unchanged modulo $p^3$, and $R$ is unchanged too. For $T(s)$ the shift of $n$ is $pz$. Consequently on **every** first hit, including the empty case,

$$
\Delta(X)/p^2\equiv A+Bz+pCz^2\pmod{p^2}. \tag{3}
$$

Indeed the linear and quadratic coefficients in $F_h$ are divisible by $p$ and $p^2$, respectively. Values of (1) divided by $p$ at $z=0,1,2$ determine (3) by second differences since two is a unit. Thus order three requires $A+Bz=0\bmod p$. On a solution $z_0$ between zero and $p-1$, write $z=z_0+py$. **Order four holds exactly when**

$$
\boxed{(A+Bz_0)/p+Cz_0^2+By\equiv0\pmod p.} \tag{4}
$$

Here $A,B$ are retained modulo $p^2$. A unit $B$ gives one child at each stage. If $B=0\bmod p$ and $p\mid A$, each root of $A/p+(B/p)z+Cz^2$ modulo $p$ gives all $p$ children. These formulas count residue classes modulo $p^{h+2}$ for order three and $p^{h+3}$ for order four. These periods need not be minimal.

### A single computation for arbitrarily many heights

Assume $p\ge5$ and the support is nonempty. Write $a=a_h+dz$ where $0\le a_h<d$ solves $a_hP\equiv-r\bmod d$. In the following sums take $1\le j<p$. Define

$$
u_j=rj/d\bmod p,\quad c_j=(rj-du_j)/p,\quad
v_j=c_j/d\bmod p,\quad n_j=1+\lfloor aj/d\rfloor
$$

using least nonnegative residues. Then $db_j=ajX+c_j$, with $|c_j|<p$. For $c_j=0$, $d\mid j$ and $X\mid b_j$. For $c_j\ne0$, $b_j$ is a unit and $\lfloor b_j/X\rfloor=n_j-1$ because $|c_j|<X$ and $c_j<0$ is impossible when $d\mid j$.

Set

$$
G=D_0+[r=0](C_p-2)/p+\sum_{c_j=0} W_jP_{u_j}.
$$

Substitution into (1) yields, modulo $p^3$,

$$
F_h\equiv
\begin{cases}
G+p^2\sum_{c_j=0}W_j H_{u_j}
 +p\sum_{c_j\ne0}\dfrac{W_j n_j}{v_j}
 \left(1+p\left(H_{v_j-1}-H_{u_j}-\dfrac{n_j-1}{v_j}\right)\right)& h=1,\\
G+p^2\sum_{c_j\ne0}W_j n_j/v_j& h=2,\\
G& h\ge3 .
\end{cases} \tag{5}
$$

For $c_j=0$ the last block is $P_{u_j}$ with the correction $p^2H_{u_j}$ only at height one. Otherwise at height one expand $1/b_j=1/(v_j+p(n_j-1))$ to two digits. At height two only $1/v_j$ survives. Also $X\mid s$ exactly for $r=0$. This proves (5). Constancy in the last line concerns the **same pair** $(d,r)$ at each height. The corresponding residue of $s$ moves.

At three the only first pairs are $(1,r)$ for $r=0,1,2$. Here $s=3Xz+r$, $b_j=jXz+\lfloor rj/3\rfloor$. For $h\ge2$ the only positive remainder in $b_j\bmod X$ is one at $j=2,r=2$. Its contribution vanishes modulo 27 because $3\mid W_2$. The endpoint vanishes modulo 27 for $r>0$ since $3\mid R$, and for $r=0$ its factor $T(s)$ is one modulo 27. In the surviving unit factors replacing $m$ by $-1$ changes nothing modulo 27. Thus (1) is independent of $h\ge2$ for fixed $r,z$. The three polynomials for $\Delta/p^2$ modulo nine in increasing order of $r$ are $7+3z+3z^2$, $3z+3z^2$, $4+3z+3z^2$ at these heights.

For example $(p,d,r,h)=(13,2,3,1)$ gives $s=86+169z$ and polynomial $70+82z+26z^2\bmod169$. Taking $z=2$ proves order at least four for **every** $s\equiv424\bmod28561$. Directly $\Delta(13)\equiv7\cdot13^4\bmod13^5$ at 424. Neither $13\mid q$ nor $\binom{26}{13}\equiv2\bmod13^4$ holds. At five the three first classes have constant polynomials $15,10,20\bmod25$ at every height, excluding order four there.

## 4. The first stable height at a fixed step

Return to $s\ge3$. Define

$$
A_*=\Delta(0)=4+\sum_{j=0}^{\lfloor(p-1)/s\rfloor}
 C_j(-1)^{sj}\binom{p-1}{sj},\quad
 a_*=v(A_*),\quad t_*=\max\big(\{0\}\cup\{v(b_j):1\le j<p,\ b_j>0\}\big).
$$

The rising product at zero is zero if $b_j>0$. The remaining binomials give the indicated signs. Since $p-j\ge2$ in the sum, $A_*\equiv4\bmod16$, so $A_*\ne0$ and $a_*<\infty$. For $a_*\ge1$, Theorem 1 gives $p\mid\Delta(p^h)$ and the estimate $v(\Delta(p^h)-A_*)\ge1+h-t_*$ proved under Theorem 3 holds for any $h>t_*$, so $A_*\equiv\Delta(p^h)\equiv0\bmod p$. Let $h^*$ be the least positive height from which **every** order equals $a_*$.

**Theorem 3.** Write $a=a_*$ and $t=t_*$. For $s\ge p$ and $p\nmid q$,

$$
\boxed{h^*=\begin{cases}
1& F_1\not\equiv0\pmod p,\\
t+1& F_1\equiv0\pmod p .
\end{cases}} \tag{6}
$$

For all primes and steps the following piecewise finite formula includes ties and arbitrary constant order. Use the set of positive integers

$$
I=[1,a-1]\cup[\max(1,t-a+1),t+a-1].
$$

Let $R_i$ be the least residue of $F_i$ modulo $p^a$ and $J=\{i\in I:R_i=0\text{ or } p^{a-1}\nmid R_i\}$. Then

$$
\boxed{h^*=\begin{cases}
1 & J=\varnothing,\\
1+\max J & J\ne\varnothing .
\end{cases}} \tag{7}
$$

This uses at most $3a-2$ residues irrespective of the length of the carry chain. For $a\le3$ use (1). Section 6 gives the factorial formula at any precision. For $s<p$ one has $t=0$, so (7) uses just heights $1,\ldots,a-1$. For $a=2$ a discrepancy is exactly a failed first test or a third factor. For $a=3$ a discrepancy is exactly failure of order three or passage to order four.

**Proof.** For $h>t$ each $b_j>0$ gives valuation at least $h-t$ in $T(b_j)$ by the exact rising-factor calculation. For $b_j=0$ the unit product differs from its value at zero by a multiple of $p^{h+1}$. The endpoint coefficient before division is always divisible by $p^2$, and $v(s)\le t+1$ since $b_1=s/p$ when $p\mid s$. Thus

$$
v(\Delta(p^h)-A_*)\ge1+h-t\qquad(h>t).
$$

In particular every $h\ge t+a$ is stable. This also gives a uniform tail bound for the truth of order at least $k$ from $h\ge t+k-1$ for $k\ge2$.

When $s\ge p$ all $b_j$ are positive. Those divisible by $p$ correspond to the full support at height one in Section 2. On that support $b_j=pA_j$ and all $A_j/j$ coincide, so every such $b_j$ has the same valuation $t$. Therefore the first support is unchanged from height one through $t$ and empty thereafter. When $p\nmid q$, $A_*=4-4^p$ has order one. This proves (6), including $t=0$ where the support is already empty.

To prove (7) it remains to examine $a\le h\le t-a+1$ if nonempty. Then $t>0$ and $s\ge p$. Unit $b_j$ vanish from $F_h$ modulo $p^a$ because $h\ge a$. Those of valuation $t$ give

$$
\binom{X-1+b_j}{X-1}=\prod_{i=1}^{X-1}(1+b_j/i)\equiv1\pmod{p^a}
$$

since $t-h+1\ge a$. The same alternatives apply to $s$, whose valuation is either zero or $t+1$. In the unit factors one may set $m=-1$ modulo this precision, even allowing the division by $p$ at the endpoint. Thus $F_h$ is constant modulo $p^a$ throughout this middle interval. Its last height represents the entire interval in the search for the last discrepancy. Outside the interval and below $t+a$ all heights are in $I$. The condition defining $J$ is exactly $v(\Delta(p^i))\ne a$. This proves the formula.

## 5. Returning to the prefix

For $3\le s\le p$, $p\ge5$, put $k=\lfloor(p-1)/s\rfloor$ and

$$
S=\sum_{j=1}^k w_j,\qquad
L=\sum_{j=1}^k w_j(H_{j-1}+H_{sj}),\qquad
U_*=\sum_{j=1}^k w_j(E_{j-1}+H_{j-1}H_{sj}+E_{sj}).
$$

The exact formula $A_*/p=D_0+(1+pq)^2\sum_{j\le k}w_jP_{j-1}P_{sj}$ follows from Section 4. On $S\equiv8q\bmod p$ define

$$
D=(S-8q)/p+2qS-4q^2-L,\quad N=q^2S-2qL+U_*,
\qquad B=\sum_{j=k+1}^{M}w_j/b_j .
$$

For $j>k$, $1\le b_j<p$. Set

$$
Y=p\sum_{j=1}^k W_j H_{sj}
+\sum_{j=k+1}^{p-1}\frac{W_j}{b_j}(1+p(H_{b_j-1}-H_{u_j}))
+[s=p]\frac{C_p-2}{p^2}.
$$

**Corollary.** At a first hit the order-three criterion is $D+[h=1]B\equiv0\bmod p$. On order-three hits the order-four criterion is

$$
\boxed{\frac{D+[h=1]Y}{p}+N+[h=2]B\equiv0\pmod p.} \tag{8}
$$

Indeed expanding both $P$ factors through degree two gives $A_*/p^2\equiv D+pN\bmod p^2$. Formula (1) adds $Y$ at height one, $pB$ at two and zero thereafter to this quotient. In particular $Y\equiv B\bmod p$. This proof covers the empty prefix $s=p$, including the endpoint at height one. At three the only old step $s=3$ fails (2).

The 36 misses for $29<p\le1000$ have a finite explanation. At each hit with fixed $k$, compare the common target $(S-8q)/p+2qS-4q^2$ to $L$ and $L-B$. Both images omit the target. The certificate records the two differences as $D$ and $D+B$ via separate columns. For example the two steps 8 and 9 at 47 give $(D,B)=(28,13),(46,24)$. The complete check uses all 36 rows. Replacing the formal input $q$ by $q+pu$ moves both differences by $-8u\bmod p$ while preserving the support. This explains why a carry-only argument using just the first quotient digit would lose information. It does not assert that the actual quotient can vary at fixed $p$.

At 3967, $s=2152$, we have $k=1$, target 519, $L=3077$, $D=1409$, $B=2558$ modulo the prime. Only the height-one comparison succeeds. The next digit is 493. The finite gap above 29 therefore cannot extend to all heights at all larger primes.

## 6. Exact computation and its limits

For any $k$ the exact binomial residue modulo $p^k$ follows by writing

$$
n!=p^{\sum_{i\ge1}\lfloor n/p^i\rfloor}
\prod_{i\ge0}\prod_{\substack{1\le l\le\lfloor n/p^i\rfloor\\p\nmid l}}l .
$$

This is repeated separation of the multiples. Each complete unit block of length $p^k$ has product $-1$ by pairing inverses, since $(x-1)(x+1)=0\bmod p^k$ forces $x=\pm1$ for odd $p$. For (7) evaluate the original sum modulo $p^{a+1}$ before division. This supplies a finite digit test even if $a>3$.

The independent large-prime replay uses a shorter table. Each partial product $f_r(l)=\prod_{i=1}^r(lp+i)$ for $r<p$ is cubic modulo $p^4$. Four values determine it by forward differences in the binomial basis. For $r=p-1$ the nonconstant differences are multiples of $p^2$ by the reciprocal pairing. Relative to $f_{p-1}(0)$ their products vanish modulo $p^4$. Thus the product of $q'$ full blocks is the constant to power $q'$ times one plus the sum of relative changes. The sum of $\binom li$ over $0\le l<q'$ is $\binom{q'}{i+1}$. This proves the independent factorial algorithm without using (1) or (5).

For each odd prime through 1000 the verifier checks $p\nmid q$, enumerates every segment in Theorem 2, and solves (3) by (4). For fixed $d$ the segment length is $\min(\lfloor M/d\rfloor,\lfloor(p-1)/r\rfloor)$ with the second entry infinite at zero. The intervals in `supports` invert this monotone condition and impose coprimality. The 23,274 passing first classes include 22,724 with $d>1$. For $p\le s<p^2$ the nonempty first supports at height one are exactly those with $d>1$ **among the passing classes**, and at larger heights all fail (2). There are 47 third-order hits and zero fourth-order hits in the 49,269,250 pairs in this strip. Every survivor is checked again by factorials.

The independent prefix enumeration uses $w_1=2$, $w_j/w_{j-1}=(2j-1)(j-1)/(2j^2)$ directly from the binomial. It checks (8) through 5000. The complete lists and their denominators are in the [readme](README.md). Finite census claims are restricted to the displayed ranges. Existence of further stable fourth-order prefix lifts, or an asymptotic law in the prime, remains **open**.
