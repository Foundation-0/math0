# Inert Bala differences at −4

Ahraz Arifuddin

At step four, 7 buys one digit at odd depths. The first digit comes from
$-7/24$. The interesting issue is what happens at depth three. The two
terms there have the same lower bound. Once that tie is settled, strict
inequality takes over.

I use falling binomials, including at negative upper indices. Write

$$
V(N)=\sum_{k=0}^N {N\choose k}(-4)^{N-k}{2k\choose k}{mN+sk\choose sk},
\qquad
\Delta_r=V(np^r)-V(np^{r-1}),\quad \Delta_0=0.
$$

## Which indices carry?

Take $m=n=1$, $1\le k\le(p-1)/2$, $c_k=\lfloor sk/p\rfloor$ and
$u_k=-{2k\choose k}/(k4^k)$. I computed both
$H=\sum_{c_k>0}u_k$ and $W=\sum_k c_k u_k$.
The distinction matters as soon as a block can cross two multiples of $p$.

Subtract the $m=0$ sum. The last binomial at an interior index becomes
$\binom{p+sk}{p}-1\equiv c_k\pmod p$ by coefficient extraction from
$(1+x)^{p+sk}$ modulo $p$. The upper half already carries in
$\binom{2k}k$. In the lower half,
$\binom pk/p\equiv(-1)^{k-1}/k$ and $4^p\equiv4$.
At $k=p$ the product
$\binom{(s+1)p}p=(s+1)\prod_{i=1}^{p-1}(1+sp/i)$ reduces to $s+1$
modulo $p^2$ by pairing $i,p-i$. The same argument gives
$\binom{2p}p\equiv2$. Thus the endpoint correction cancels the change
at depth zero. The center sum itself is $(-1)^N\binom{2N}N$ by taking
the constant term of $(z+z^{-1}-2)^N$.
This gives the first-digit test $\Delta_1\equiv-4pW\pmod{p^2}$.
The finite check uses the complete sum, including both endpoints.

For $s=3,\ldots,10$ and $p=5,7,11,13,17,19,23,29,31,37,41,43$,
these are **all** the numerator hits for $W$.

| $(s,p)$ | $W$ | orders of $\Delta_1,\Delta_2,\Delta_3$ |
|---|---:|---|
| (4,7) | −7/24 | 2, 3, 5 |
| (5,23) | −206840633/908328960 | 2, 2, 4 |
| (6,13) | −5317/15360 | 2, 3, 4 |
| (9,11) | −6127/7680 | 2, 2, 3 |
| (10,11) | −6127/7680 | 2, 2, 3 |

The single-count sum $H$ hits (4,7) and six false positives
(5,7), (6,7), (8,29), (9,17), (9,29), (10,17). All six have order one.
It misses the other four weighted hits. At (4,7) the counts are 0,1,1,
so both sums give $-6/32-20/192=-7/24$. The numerator has order one
and the denominator is a unit. Only steps three and four use the
elliptic inert test here, with traces counted on $y^2=x^3+1$ and
$y^2=x^3-x$ respectively. All twelve trace-zero rows were checked through
depth three. The eleven others give 1,3,4.

## Two steps at a time

Let $L$ shift back one depth. Apply $1-apL+p^3L^2$ to $\Delta$ to get
$F$, then $1-ap^2L+p^5L^2$ to $F$ to get $Q_{21}$. Each output starts
at depth two with earlier slots zero. At trace zero, $F=Q_0\Delta$.
Assume $v(F_2)\ge3$, $v(F_3)\ge5$ and
$v(Q_{21,r})\ge3r-4$ for $r\ge4$. Then

$$
v(F_r)\ge b_r=\lfloor5r/2\rfloor-2
=(2r-1)+(\lfloor r/2\rfloor-1),\qquad r\ge2.
$$

Indeed $b_r=b_{r-2}+5\le3r-4$ from depth four. The inequality is strict
from depth five, so equality at three and four propagates on both parities.
The universal Lean proofs use valuation inequalities. The second-filter
estimate remains a hypothesis. The sweep covers 524 inert comparisons
in 154 families and 220 second-filter comparisons in 126 families.
Each bound is attained at every tested depth in its range.

At (4,7), $m=n=1$, the raw orders are 2,3,5,6,8,9 against the generic
1,3,4,6,7,9. The filtered orders are 3,5,8,10,13. Since
$\Delta_{2k+3}=F_{2k+3}-p^3\Delta_{2k+1}$, the first order two gives
$v(\Delta_{2k+1})\ge3k+2$. Equality at depth three needs a separate
check. For example, abstract inputs $\Delta_1=p^2$, $\Delta_3=p^6$
give $v(F_3)=5$ yet the raw order exceeds five. For $k\ge1$,
$5k+5>3k+5$, so the verified depth-three equality suffices thereafter.

## The quadratic obstruction

Put $G=(1-t^{-1})^{-1}$, $X=G^m(t^s(2+z+z^{-1})-4)$ and let
$\sigma$ raise the variables to the fifth power. Expand at infinity for
$m=1$. With $B=\sigma X$, $Z=(X^5/B-1)/5$ and
$H_X=\log(1+5Z)/5$, reduction modulo 25 gives
$H_X=Z-5Z^2/2$. In $(1+5Z)(H_X-5H_X^2/2)$ the quadratic coefficient
is $5-5/2-5/2=0$. The remaining extraction is

$$
\operatorname{CT} GX^5(H_X-5H_X^2/2)
\equiv \operatorname{CT} GBZ
=\frac{18464-4}{5}\equiv17\pmod{25}
$$

at $(s,p,m,n,r)=(3,5,1,1,1)$. Keeping every fifth coefficient fixes
$G$, which gives the lower value. The residue is a unit. This disproves
universal vanishing on the proposed two-step set $s\in\{3,4\}$.
For $p\nmid n$, $v_p(\Delta_r)\ge3r$ suffices after division by $N$.
The center $m=0$ and genus-zero steps one and two supply control cases.
Lean checks the reduced coefficient cancellation for arbitrary second
moment, the extracted residue, the valuation implication and finite
controls. The formal series reduction is given above.

## Residual rows

At $(s,p,m,n)=(6,5,5,1)$ the orders start 3,3. Depth two rules out a
uniform cubic tower. At $s=p=5$ compare the last binomial with
$\binom{mN/5+k}{k}$ at positive depths. The full values agree modulo
$5^{3r}$ with that step-one sum for both rows through depth eight.
The lower endpoint of a difference has its own precision, so I checked
the differences separately.

| $(m,n)$ | raw orders through depth eight | depths meeting $3r$ |
|---|---|---|
| (3,2) | 4,7,10,12,15,18,21,24 | 1–8 |
| (4,2) | 2,6,9,14,16,19,22,25 | 2–8 |

These are finite Jacobsthal collapse checks. Neither row establishes an
infinite tower.

## Verification boundary

Lean 4.36.0 imports only Init. The kernel checks the induction, all 96
rational pairs by cross multiplication and all 96 direct first differences
modulo $p^3$, the small obstructions and the orders and comparisons on
the displayed residue tables. It computes the step-five prefixes through
depth four and the seven-adic prefix through depth three. The full tables
are recomputed during the build by a separate Lean evaluation using exact
integer binary splitting. This evaluation supplies no proof term.
Python independently strips prime powers from the consecutive term ratio,
inverts unit products in blocks and checks small cases against direct sums.
A capped order certifies only a lower bound at the cap.

Run from this directory.

```sh
lake build
lake env leanchecker --fresh BalaInert
python3 -I -B verify_bala_inert_harmonic_q21.py
python3 -I -O -B verify_bala_inert_harmonic_q21.py
python3 -I -B -W error verify_bala_inert_harmonic_q21.py
sha256sum -c SHA256SUMS
```
