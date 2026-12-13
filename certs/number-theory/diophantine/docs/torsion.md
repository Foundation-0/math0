# Full rational torsion on fifteen curves

On $E\colon y^2=x^3-1386747x+368636886$, the point $P=(-933,29160)$
has order eight. Its fourth multiple is $(1011,0)$, so $Q=(282,0)$
gives a second, independent point of order two. The resulting sixteen
points exhaust the torsion. Both the reduction at 11 and the reduction at
13 have exactly sixteen points.

The same two-sided test proves all fifteen entries below. In the table
$E$ has equation $y^2=x^3+Ax+B$, $C_n$ means a cyclic group of order
$n$, and $O$ is the point at infinity. The two rightmost columns give
each good prime together with the number of points over its prime field.
The generator of the longer cyclic factor is $P$. In the product cases
$Q$ generates the other factor.

| $E(\mathbb Q)_{\rm tors}$ | $A$ | $B$ | $P$ | $Q$ | $(p,r)$ | $(q,s)$ |
|---|---:|---:|---|---|---|---|
| $C_1$ | −1 | 1 | $O$ | $O$ | (5,8) | (13,19) |
| $C_2$ | −2 | 0 | (0,0) | $O$ | (5,10) | (7,8) |
| $C_3$ | 0 | 4 | (0,2) | $O$ | (5,6) | (7,3) |
| $C_4$ | −2 | 1 | (0,1) | $O$ | (7,12) | (11,8) |
| $C_5$ | −432 | 8208 | (24,108) | $O$ | (7,10) | (23,25) |
| $C_6$ | 0 | 1 | (2,3) | $O$ | (5,6) | (7,12) |
| $C_7$ | −43 | 166 | (3,8) | $O$ | (5,7) | (11,14) |
| $C_8$ | 1269 | 127386 | (−15,324) | $O$ | (5,8) | (7,8) |
| $C_9$ | −219 | 1654 | (11,24) | $O$ | (5,9) | (7,9) |
| $C_{10}$ | −58347 | 3954150 | (3,1944) | $O$ | (7,10) | (13,10) |
| $C_{12}$ | −1947 | 108214 | (−37,360) | $O$ | (7,12) | (11,12) |
| $C_2\times C_2$ | −1 | 0 | (−1,0) | (1,0) | (5,8) | (11,12) |
| $C_2\times C_4$ | −351 | 1890 | (−3,54) | (6,0) | (5,8) | (7,8) |
| $C_2\times C_6$ | −24003 | 1296702 | (39,648) | (111,0) | (7,12) | (11,12) |
| $C_2\times C_8$ | −1386747 | 368636886 | (−933,29160) | (282,0) | (11,16) | (13,16) |

## The lower bound and the group law

The record describes the map $(i,j)\mapsto iQ+jP$ from
$C_d\times C_n$, with $d=1$ or $2$. The readers check all of the
following on the supplied points.

1. The discriminant $\Delta=-16(4A^3+27B^2)$ is correct and nonzero.
   Every finite entry lies on $E$ and has integral coordinates. For
   $y\ne0$ the readers check $y^2\mid\Delta$ and the stronger
   $y^2\mid(4A^3+27B^2)$. The latter uses the cubic discriminant up to
   sign. These Lutz–Nagell conditions are necessary. Membership in the
   finite group follows from the next two checks.
2. Entry $(0,0)$ is $O$ and all $dn$ entries are distinct.
3. For every ordered pair of entries, the sum equals the entry obtained
   by adding the row indices modulo $d$ and the column indices modulo $n$.

Together these prove an injective group homomorphism. In particular, the
first return to $O$ occurs at the claimed order for each generator. The
fifteen tables contain 107 entries and entail 1,009 ordered sums.

The Python implementation computes affine sums with reduced fractions.
The C implementation verifies the line equations after clearing
denominators. For $P_1+P_2=P_3$ and slope $t/u$ (chord or tangent), it
checks

$$
u^2(x_1+x_2+x_3)=t^2,\qquad
u(y_1+y_3)=t(x_1-x_3).
$$

The first identity follows from the sum of the three intersection roots.
The second places $-P_3$ on the line. Identity and vertical lines,
including doubling a point with $y=0$, are handled separately.

## Why two good primes prove the upper bound

For a prime $p\nmid\Delta$, the standard good-reduction theorem gives
a group homomorphism to $E(\mathbb F_p)$ that is injective on torsion
of order coprime to $p$. One way to see the injectivity is to take
the formal parameter $z=-x/y$ at $O$ in the reduction kernel. Here
$z\in p\mathbb Z_p$ and multiplication by $m$ has integral series
$mz+O(z^2)$. When $p\nmid m$ and $z\ne0$, the first term has strictly
smaller valuation than all higher terms. Such a point cannot be killed
by $m$.

The readers verify primality, good reduction, and both point counts
$r=\#E(\mathbb F_p)$ and $s=\#E(\mathbb F_q)$ with $p<q$. Python
counts square roots by residue multiplicity. C enumerates affine pairs.
Each count includes $O$ once. Two extra tests handle the exceptional
characteristics.

* $p\nmid s$ excludes a rational point of order $p$ by reduction at $q$.
* $q\nmid r$ excludes a rational point of order $q$ by reduction at $p$.

Thus all rational torsion injects into both finite groups. Its order
divides $\gcd(r,s)$, which the readers require to equal $dn$. This
establishes maximality, including for the trivial group. A curve whose
reductions do not give this equality may need a different proof. Mazur's
classification supplies the list of groups to exhibit. The order
argument for each individual curve is independent of the classification.

## Record layout and rational checks

After the word `torsion` come the nine integers
`d n A B Delta p r q s`, then $dn$ triples in row-major order.
`0 0 0` denotes $O$ and `1 x y` denotes an affine entry. The last
section has a count $k$ from zero to four followed by $k$ groups of
seven integers `h X1 Y1 X2 Y2 X3 Y3`. Each group claims a further
sum of finite points with $(x_i,y_i)=(X_i/h^2,Y_i/h^3)$, at least
one coordinate nonintegral. These extra points need not be torsion.
The C reader works on the isomorphic curve with coefficients
$Ah^4,Bh^6$. Bounds are $5\le p<q\le97$, $2\le h\le32$, and
absolute value at most $10^9$ on $A,B$ and stored coordinates.
Even the square of a tangent numerator is at most
$(3\cdot10^{18}+32^4\cdot10^9)^2<2^{123}$.

For the first curve, put $T=(0,1)$. The four extra checks compute
$2T=(1/4,-7/8)$, then $3T=(56,419)$, then $4T$ in two ways. Both
$2T+2T$ and $3T+T$ give $(-223/784,24655/21952)$. Negating the
output ordinate preserves curve membership and breaks the asserted
sum. Other negative tests supply a valid proper subgroup with a
complete addition table to exercise the upper-bound check alone.
