# The multiplier 4 at lengths up to 200

Put $F_k(t)=\prod_{i=1}^k(t+i)$ and suppose $F_k(m)=4F_k(n)$ with $n\ge0$, $k\ge2$, $m\ge n+k$. Write
$$
X=2m+k+1,\qquad Y=2n+k+1,
$$
so that $X\equiv Y\equiv k+1\pmod 2$ and $X\ge Y+2k$. This note proves that no such representation has $2\le k\le200$ and $Y\le2^{1024}$, and that none has even $k\le200$ at any height. The first statement is a finite computation organized by the centered estimate (1). The second is an algebraic argument at large height.

## 1. Centered estimates

Write $\alpha=4^{1/k}$, $w=(k-1)^2$, and $u_i=(2i-k-1)^2$ for $1\le i\le k$. Pairing the offsets of opposite sign gives
$$
16=\prod_{i=1}^k\frac{X^2-u_i}{Y^2-u_i}.
$$
Each quotient increases with $u_i$, and at least one $u_i$ is positive. Therefore
$$
X^k<4Y^k,\qquad 16(Y^2-w)^k\le (X^2-w)^k.
$$
Since $X-Y\ge2k$ and $(1+2/k)^k\ge4$ by the first three binomial terms, $Y>k^2$. These three consequences are proved in [lean/Strip.lean](lean/Strip.lean).

Put
$$
C=\frac{k^2-1}{6}(\alpha-\alpha^{-1}),\qquad E=Y(\alpha Y-X).
$$
We show
$$
C\le E\le\frac C{1-w/Y^2}<\frac k2,\qquad E-C<\frac{2k^3}{Y^2}. \tag{1}
$$

*Lower bound.* Let $\theta=(\alpha^2Y^2-X^2)/(\alpha^2-1)$, so $0<\theta\le w$, and put $c=1-\alpha^{-2}$. Dividing each factor by $\alpha^2$ and taking logarithms,
$$
0=\sum_i\log\!\left(1+\frac{c(u_i-\theta)}{Y^2-u_i}\right)
 = c\sum_i(u_i-\theta)\int_0^1\frac{dt}{Y^2-u_i+tc(u_i-\theta)}.
$$
The positive integral weights increase with $u_i$. Thus $\theta$ is a weighted mean of the $u_i$ with weights increasing in $u_i$, so it is at least the ordinary mean $(k^2-1)/3$; this follows by summing $(u_i-u_j)(w_i-w_j)\ge0$ over pairs. Now $E=(\alpha^2-1)\theta/(\alpha+X/Y)\ge C$.

*Upper bound.* Factoring $X^2/Y^2$ out of each quotient gives
$$
2k\log(\alpha Y/X)=\sum_i\log\!\left(1+\frac{u_i(1-Y^2/X^2)}{Y^2-u_i}\right)\le\frac{k(k^2-1)(1-\alpha^{-2})}{3(Y^2-w)}.
$$
Applying $1-z\le-\log z$ at $z=X/(\alpha Y)$ proves $E\le C/(1-w/Y^2)$. Convexity of $4^t-4^{-t}$ on $[0,1/2]$ gives $\alpha-\alpha^{-1}\le3/k$ by the chord bound, and $w/Y^2<1/k^2$, so the strict bound $E<k/2$ follows. Finally $E-C\le Ew/Y^2<2k^3/Y^2$.

## 2. Even lengths above height 2^1024

Let $k=2h\le200$ and $H(Z)=\prod_{j=1,3,\ldots,k-1}(Z^2-j^2)$. Then $H(X)=4H(Y)$ with both values positive. At infinity write
$$
\sqrt{H(Z)}=Z^h\sum_{r\ge0}a_rZ^{-2r},\qquad P(Z)=2^h\sum_{2r\le h}a_rZ^{h-2r},
$$
taking the positive root for $Z>k$. The numbers $4^ra_r$ are integers, because $4^r\binom{1/2}{r}=(-1)^{r-1}2\binom{2r-2}{r-1}/r$ for $r\ge1$ is twice a signed Catalan number and $\sqrt{H(Z)}/Z^h$ is a product of the series for $\sqrt{1-j^2Z^{-2}}$. Hence $P$ has integer coefficients. Moreover $\sum_r|a_r|k^{-2r}\le2^h$: each factor $\sqrt{1-t}$, $0\le t<1$, has absolute coefficient sum $2-\sqrt{1-t}\le2$ since all coefficients after the first are negative.

Suppose $Z\ge2^{1024}$. The omitted powers start at $2r=h+1$ or $h+2$, so
$$
|P(Z)-2^h\sqrt{H(Z)}|\le4^hk^{h+2}/Z<2^{-8},
$$
using $h\le100$ and $k<256$. If $Y\ge2^{1024}$ then also $X>2^{1024}$, and $2^h\sqrt{H(X)}=2\cdot2^h\sqrt{H(Y)}$ makes the integer $P(X)-2P(Y)$ smaller than 1 in absolute value. Hence $P(X)=2P(Y)$.

Now $R=P^2-4^hH$ is nonzero since $H$ has simple roots and so is not a square. By the choice of the cutoff, its degree $e$ is at most $h-1$, and all its exponents are even. The absolute coefficient sum of $P$ is at most $4^hk^h$ by the bound on the $a_r$, that of $H$ is at most $(2k^2)^h$, and that of $R$ is at most $2(4k)^{2h}$. If $r_e$ is the leading coefficient of $R$ then $|r_e|\ge1$ and
$$
|R(Z)/Z^e-r_e|\le2(4k)^{2h}/Z^2<1/4
$$
throughout the range, including the case $e=0$. From $P(X)=2P(Y)$ and $H(X)=4H(Y)$ we get $R(X)=4R(Y)$, with $R(Y)\ne0$. But
$$
|R(X)/R(Y)|\le\frac53\left(\frac XY\right)^e<\frac{10}3,
$$
because $X/Y<\alpha$ and $\alpha^{e}<\alpha^h=2$. This contradiction excludes every even $k\le200$ with $Y\ge2^{1024}$.

[evenk_check.py](evenk_check.py) confirms the finite ingredients for each of the 100 even lengths: integrality of $4^ra_r$ and of $P$, $R\ne0$ with only even exponents and $\deg R\le h-1$, the three coefficient-sum bounds, the partial sums of $\sum|a_r|k^{-2r}$, and the two numerical inequalities at $Z\ge2^{1024}$. Adding 1 to the lowest coefficient of $P$ must break the degree test, which gives 100 negative controls.

This is the argument of Vjeko Kovač for $k=6$ in the forum thread, carried out with explicit constants uniformly over the even lengths up to 200. The same expansion was used for $k=8,12$ in a later comment on the thread.

## 3. Exact enumeration below height 2^1024

Set $B=2^{1024}$. Two programs test $2\le k\le200$ and $k^2<Y\le B$, including pairs with a common factor. Both enforce $X\equiv Y\equiv k+1\pmod2$ and $X\ge Y+2k$ before accepting a witness. All roots in the bounds are isolated by integer powers: for a scale $M$, the stored integer $L$ satisfies $L^k\le4M^k<(L+1)^k$.

### A. Scaled lattice enumeration

[height_a.py](height_a.py) takes $M=2^{2176}$ and writes $z=LY-MX$. The pairs $(Y,z)$ run through the lattice with basis $(1,L-M),(0,M)$. Put
$$
J=\left\lfloor\frac{(k^2-1)(L^2-M^2)}{6L}\right\rfloor.
$$
Then $J\le MC<J+1+k^2$, because the derivative of $(k^2-1)(x-1/x)/6$ is less than $k^2$ for $x\ge1$. Also $0\le ME-Yz<B^2$ by the choice of the root bracket.

On a dyadic range $H=2^i\le Y<2H$, (1) implies
$$
A=J-1-B^2\le Yz\le U=J+k^2+2+\left\lfloor2k^3M/H^2\right\rfloor .
$$
The program checks $A>0$. It therefore suffices to enumerate the rectangle $\lfloor A/(2H)\rfloor\le z\le\lfloor U/H\rfloor$ with the stated bounds on $Y$, intersecting the end ranges with $k^2<Y\le B$.

For speed, the program reduces the basis by signed swaps and integer shears, which preserve the lattice. For the resulting columns $(a,b),(c,d)$ it checks $a>0$ and $ad-bc=M$. A point with coefficients $u,v$ has $vM=az-bY$, so the corners of the rectangle bound $v$. For each integer $v$, the two coordinate intervals give integer bounds on $u$ by floor division, reversing inequalities when $b<0$ and testing the fixed coordinate separately when $b=0$. This covers every lattice point in the rectangle whatever the quality of the reduction. The program rechecks the product interval, recovers $X=(LY-z)/M$, and tests the original equation by pairing opposite factors.

Across all lengths the program meets 2,344,788 points with the correct parity of $Y$. Six satisfy the product interval. Two also pass the parity and separation tests, namely $(k,m,n)=(8,71,59)$ and $(172,35043,34761)$, and both fail the exact equation.

### B. Continued fractions and modular products

[height_b.py](height_b.py) handles $k=2$ directly and takes $M=2^{2112}$ for $k\ge3$. For consecutive convergents $r/s,\ p/q$ of $L/M$ let $q'=hq+s$ be the next denominator, here with $h$ the next partial quotient, and use the cell $q\le Y<q'$. The code checks that the cells cover the required range without a gap. The Euclidean recurrence gives $e=ps-rq=\pm1$ and $|p-qL/M|\le1/q'$, since $L/M=(pt+r)/(qt+s)$ with complete quotient $t\ge h$.

Write $j=pY-qX$. Since $0\le(\alpha-L/M)qY<2^{-64}$, inequality (1) gives
$$
-1-2^{-64}<j<1+kq/(2Y).
$$
Thus $-1\le j\le\lceil k/2\rceil$, and $j\ge2$ forces $2(j-1)\lfloor Y/q\rfloor\le k-1$. Every possible point has the form
$$
(X,Y)=a(p,q)+ej(r,s),\qquad a=e(sX-rY).
$$
The required parities determine $a$ and $j$ modulo 2. For each $j$, the cell, the global range and the floor bound give an interval of possible $a$. The program first tests the product equation modulo 65521 using a residue table; division by two in recovering the offsets is valid modulo this odd number. It then evaluates the full products for every survivor.

The program examines 117,468 cells and 3,355,253 candidates, performs 59 full evaluations, and finds no solution. The intermediate counts of A and B differ because they enumerate different supersets of the same set.

### Controls

Both programs first accept known representations and reject their perturbations. A uses $F_3(25)=9F_3(11)$, $F_3(13)=16F_3(4)$, $F_2(7)=36F_2(0)$ and $F_4(1679)=2378^2F_4(32)$, perturbs each coordinate by $\pm1$, and adds inadmissible cases such as the overlapping identity $F_{12}(4)=4F_{12}(3)$ and negative or Boolean inputs, 42 rejections in all. B uses the first three together with $F_3(47)=140^2F_3(0)$, perturbs the coordinates of $(N,k,X,Y)$, adds seven inadmissible cases, and rejects two perturbed root brackets, 57 rejections in all. B also checks, for $3\le k\le16$ and $Y\le2048+k$, that its cells contain every pair of the strip found by a direct scan with exact powers. These test the implementations; completeness rests on the reductions above.

## 4. Consequences

Combining §2 and §3: no even $k\le200$ gives a representation of 4 at any height, and every representation with $k\le200$ has $2n+k+1>2^{1024}$. For odd $k\le200$, [PRIME_POWERS.md](PRIME_POWERS.md#prime-powers-in-both-blocks) then shows that no factor of either block is a prime power, because a prime-power factor would force $n+k<50(k-1)^2\,32^{k-1}$ and hence $Y<2(n+k)<2^{1024}$. A factor equal to 1 is excluded by the same height bound.

The square-root expansion has half-integral exponents for odd $k$, so §2 does not extend to odd lengths, and its cutoff depends on the length. For instance $k=5$ with $Y>2^{1024}$ remains open.
