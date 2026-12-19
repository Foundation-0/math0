# Perfect-power ratios and the limits of direct congruence sieves

This is a partial result for Erdős #677. All starts satisfy \(n\ge0\), \(m\ge n+k\) and both lengths are \(k>0\).
Write \(P_k(n)=\prod_{i=1}^k(n+i)\), \(c_k(n)=P_k(n)/M(n,k)\).
The defect reduction is also used in [Julsgaard, §2](https://aixiv.online/pdf/2612.03214). All arguments needed here are included below.

**Result.** For every \(8\le k\le150\), a putative collision must have \(c_k(m)/c_k(n)\) outside the rational \(d\)-th powers for every prime divisor \(d\) of \(k\). There are no bounds on \(n,m\) in this statement. The computer check treats all possible ratios of that form, even some that may fail additional defect restrictions. For arbitrary \(k\) we give a finite upper bound on the earlier centre in each such case. This leaves all ratios for \(k=8\), among many others.

## Which ratios need checking?

At a prime power \(q=p^a\) write \(N_q(n)\) for the number of multiples in the block. The exponent of \(p\) in the defect is
\[
\sum_{a\ge1}\max(0,N_{p^a}(n)-1).
\]
Powers exceeding \(k\) contribute zero. Powers dividing \(k\) contribute independently of \(n\). Each other power contributes two possible consecutive integers. The difference of two defect exponents therefore has magnitude at most
\[
e_p=\lfloor \log_p k\rfloor-v_p(k).
\]
A collision implies \(P_k(m)/P_k(n)=c_k(m)/c_k(n)>1\). If this ratio is \((b/a)^d\) with coprime integers \(b>a>0\), then each exponent of \(b/a\) lies between \(-\lfloor e_p/d\rfloor\) and \(\lfloor e_p/d\rfloor\). The code takes their Cartesian product and keeps \(b>a\). The case \(d=k\) is empty since \(e_p<k\). Thus we take a prime \(d\mid k\) with \(d<k\).

## Explicit bound via polynomial truncation

Let
\[
x=2n+k+1,\qquad y=2m+k+1,\qquad h=k-1,\qquad t=k/d,
\qquad F(X)=\prod_{i=1}^k(X+2i-1-k).
\]
It suffices to rule out \(a^d F(y)=b^d F(x)\). Write
\[
F(X)=X^k Q(X^{-2}),\qquad
Q(z)=\prod_{u=h,h-2,\ldots,\ u>0}(1-u^2 z).
\]
Put \(H(z)=Q(z)^{1/d}=\sum h_j z^j\), choosing the branch through \(H(0)=1\). Set \(r=\lfloor t/2\rfloor\) and let \(l>r\) be the first index with \(h_l\ne0\). Such an index exists with \(l\le\lfloor k/2\rfloor\). Indeed \(Q-(\sum_{j=0}^r h_j z^j)^d\) has degree at most \(\lfloor k/2\rfloor\), and is nonzero because \(Q\) has simple roots. Its order of vanishing at zero is \(l\).

We use two bounds on the coefficients.

* \(d^{2j}h_j\) is integral. In \(\binom{1/d}{i}\), all prime factors of \(i!\) apart from \(d\) cancel against \(1,1-d,\ldots,1-(i-1)d\), by counting multiples of each prime power coprime to \(d\) in this progression. At \(d\) the denominator has exponent at most \(i+v_d(i!)\le 2i\). Expand \((1+(Q-1))^{1/d}\) up to \(i=j\). The code computes the scaled coefficients \(H_j=d^{2j}h_j\) from \(f_i=[z^i]Q(d^2z)\) by differentiating \(H^d=Q\), giving
  \[
   d j H_j=\sum_{i=1}^j(i-d(j-i))f_i H_{j-i}.
  \]
* With \(D=2h^2\), Cauchy's estimate on \(|z|=1/D\) gives \(|h_j|\le2^t D^j\), since there are no roots inside or on the circle and \(|H|\le(3/2)^{\lfloor k/2\rfloor/d}\).

Define
\[
T(X)=\sum_{j=0}^{r}h_j X^{t-2j},\qquad
R(X)=F(X)^{1/d}-T(X),\qquad
W=2^{t+4}(k+1)b(D d^2)^l.
\]
**Claim.** Every solution has \(x<W\).

For \(X\ge W\), put \(z=D/X^2\) and \(s=2l-t\ge1\). We have \(z\le1/2\) and \(2^t D^l d^{2l} z\le1/16\), directly by the choice of \(W\) and \(l\ge1\). The leading term of \(R(X)\) is \(h_l X^{-s}\). The ratio of the absolute sum of subsequent terms to the leading magnitude is at most \(2^t D^l d^{2l}\sum_{i\ge1}z^i<1\). For the derivative the same estimate applies with an additional factor \((s+2i)/s\le1+2i\) inside the sum. This still gives a ratio below one since \(\sum_{i\ge1}(1+2i)z^i\le10z\). Thus \(R\) has fixed nonzero sign and strictly decreasing magnitude for \(X\ge W\).

If \(y>x\ge W\), then
\[
0<|bR(x)-aR(y)|\le b|R(x)|\le b 2^{t+1}D^l/x < d^{-2r}.
\]
But in a solution this is \(|aT(y)-bT(x)|\), a multiple of \(d^{-2r}\). This proves the claim.

## Bounding and enumerating the remaining lattice points

Write \(\alpha=(b/a)^{1/t}\), \(A=\alpha^2-1\), \(\mu=(k^2-1)/3\) and \(\delta=A\mu/(2\alpha)\).
For a solution, \(S=\alpha^2 x^2-y^2\) satisfies
\[
A\mu\le S\le A\mu\, x^2/(x^2-h^2),\qquad S\le Ah^2.
\]
Indeed, for \(u\) ranging from \(-h\) to \(h\) by twos, the sum of
\(\log((y^2-u^2)/(\alpha^2(x^2-u^2)))\) is zero by the product equation. Each summand equals
\[
(Au^2-S)\int_0^1\frac{dv}{(1-v)\alpha^2(x^2-u^2)+v(y^2-u^2)}.
\]
Thus \(S/A\) is a weighted average of \(u^2\) with positive weights increasing in \(u^2\). This average is at least the unweighted mean \(\mu\), by summing pairwise differences times weight differences. The ratio between extreme weights is at most \(x^2/(x^2-h^2)\), since \(y>x\).

Consequently
\[
\delta\le x(\alpha x-y) < h^2(\alpha-1),\qquad
x(\alpha x-y)\le\delta(1+4h^2/x^2)\quad(x\ge2h).
\]
For the first upper bound divide \(S\le Ah^2\) by \(\alpha+y/x>\alpha+1\). For the sharper one use \(y/x\ge\alpha(1-h^2/x^2)\), so that
\(2\alpha/(\alpha+y/x)\le 1/(1-h^2/x^2)\), then \((1-z)^{-2}\le1+4z\) for \(0\le z\le1/4\).

Let \(H_0\) be the binary length of \(W\). In the independent bounded audit set \(d=1\) and \(H_0=64\) directly, bypassing the truncation step. Set \(M=2^{2H_0+\operatorname{bits}(b)+32}\) (a precision parameter here), and obtain \(P=\lfloor M\alpha\rfloor\) by exact integer root extraction of \(\lfloor bM^t/a\rfloor\). Write \(\delta_-,\delta_+\) for the bounds on \(\delta\) from \(P/M,(P+1)/M\). The code checks \(\delta_- M>2^{2H_0}\), so every solution has
\[
0<Px-My\le MC/x,\qquad C=\left\lceil h^2((P+1)/M-1)\right\rceil .
\]

For each dyadic band \(Q_0\le x<2Q_0\) below \(2^{H_0}\), the code takes a continued-fraction convergent \(p/q\) of \(P/M\) of denominator at most \(\lceil Q_0/\lfloor\sqrt C\rfloor\rceil\) with next denominator larger. It checks the determinant and approximation bounds. Let \(e=Pq-Mp\) and \(v=qy-px\). Then
\[
0<ex-Mv=q(Px-My)\le MCq/Q_0.
\]
Thus \(v\) lies between \(\min(eQ_0,2eQ_0)/M-Cq/Q_0\) and \(\max(eQ_0,2eQ_0)/M\). For each possible integer \(v\) we use the next convergent with signs adjusted to find \(q w-pu=1\). Every lattice point on that line is \((vu+cq,vw+cp)\) for integer \(c\).

When \(Q_0>4Cq\) and \(Q_0\ge 2h\), the search interval on a line can be shortened.

* For \(v\ne0\), use \(|ex-Mv|\le MCq/Q_0+2Q_0q\), a deliberately enlarged bound. If \(e=0\), the original bound precludes \(v\ne0\).
* For \(v=0\), necessarily \(e>0\), and
  \[
  \delta_- Mq/(e+q)\le x^2\le\delta_+ Mq/e+4h^2.
  \]
  Indeed \(y/x=p/q\). The sharp bounds on \(x(\alpha x-y)\) give \(D_0\le x^2\le D_0(1+4h^2/x^2)\le D_0+4h^2\) with \(D_0=\delta/(\alpha-p/q)\). Substitute the root bracket.

Finally the code checks parity, filters the equation modulo 65537, and tests surviving disjoint pairs by exact GMP products. The residue table uses an unsigned long of at least 64 bits. In the ordinary branch the number of steps on a line is at most \(4C+1\) when \(Q_0\ge2h\), and at most \(2h\) otherwise. In the shortened branch it checks the interval size before conversion to a machine integer. No numerical estimate of a real root enters these checks.

## Why a fixed collection of direct congruences cannot settle the problem

Fix \(k\ge2\) and **any** pair of residue classes for the two starts modulo \(L=\operatorname{lcm}(1,\ldots,k-1)\). This fixes their defects \(c_n,c_m\). For any finite set of primes and requested precisions there exist arbitrarily large disjoint starts in the classes for which the LCMs have equal finite valuations at all those primes and even identical normalized units to the requested precisions.

To see this, add all primes dividing \(L\) to the set. For each prime \(p\) put \(f=v_p(L)\). Choose \(1\le i,j\le k\) matching minus the prescribed starts modulo \(p^f\), possible since \(p^f\le k-1\). At this prime take starts \(-i+p^T u\) and \(-j+p^T v\) with units \(u,v\) and \(T\ge f+s\) for precision \(s\ge1\). Each LCM has valuation exactly \(T\). The product of the other factors in the first block has valuation
\(v_p((i-1)!(k-i)!)=v_p(c_n)\), since these other factors differ from \(r-i\) by a multiple of \(p^T\). After dividing by \(c_n p^T\), the product is congruent modulo \(p^s\) to
\[
u\,\frac{\prod_{r\ne i}(r-i)}{c_n}.
\]
Here the rational coefficient is a \(p\)-adic unit. There is an analogous expression for the second block, so the units can be chosen to match. Prescribe these starts modulo \(p^{T+s}\) and combine independently by CRT. Adding large multiples of the joint modulus enforces positivity and disjointness. This explains the limitation of tests on the original product equation at finitely many primes. It does not preclude global descent or a sieve on additional global invariants.

## Reproduction and totals

Run in this directory with GNU C++ and GMP.

```sh
g++ -O3 -std=c++17 -Wall -Wextra runge.cpp -lgmpxx -lgmp -o runge
./runge 8 150 > replay.csv
cmp replay.csv runge.csv
./runge 8 22 64 > bounded.csv
cmp bounded.csv base.csv
```

The CSV has one row per nonempty pair \((k,d)\). The ratio count treats different choices of \(d\) separately. The power-ratio search stops on an unexpected disjoint product solution. In bounded mode the program checks any such solution by GMP LCM. Neither run found any disjoint product solutions. The exclusion does not depend on claims about the status of smaller lengths.

| File | Lengths | Ratios counted with multiplicity | Dyadic bands | Lattice points scanned | Parity and modular hits |
| --- | --- | ---: | ---: | ---: | ---: |
| runge.csv | 8 through 150, perfect powers only | 6,335 | 3,646,088 | 9,574,806,707 | 455,208 |
| base.csv | 8 through 22, all ratios, \(2n+k+1<2^{64}\) | 20,361 | 1,222,828 | 351,144,924 | 125,644 |

For the first row 102 lengths give at least one nonempty case and the largest binary length of \(W\) is 761. There is no separate upper bound on \(m\) in either row. The second row is a bounded audit of the main search.

In the machine-integer calculations, \(b^d\) divides \(\operatorname{lcm}(1,\dots,k)\), hence \(\alpha\le k\) and \(C\le k^3\). The checked approximation bound gives \(|e|Q_0/M\le\lfloor\sqrt C\rfloor\), so the signed line indices fit as well.
