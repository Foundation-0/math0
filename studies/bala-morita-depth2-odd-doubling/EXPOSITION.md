# Where the second digit comes from

Ahraz Arifuddin

Let $p\ge5$ be prime, $h=(p-1)/2$, $1\le s<p$ and $m\in\mathbb Z$.
Write $R_v(x)=\prod_{i=1}^v(x+i)/i$, including $R_0=1$. Define

$$
V(N,m,s)=\sum_{k=0}^N\binom Nk(-4)^{N-k}\binom{2k}k R_{sk}(mN),
\qquad \Delta=V(p,m,s)-V(1,m,s).
$$

Put $sk=pa_k+r_k$ with $0\le r_k<p$. The first digit is
$P=\Delta/p\bmod p$. When this polynomial vanishes identically we ask for
$Q=\Delta/p^2\bmod p$.

## Strip one factor at a time

First subtract the value at zero. Taking the constant term of
$(x+2+x^{-1}-4)^N=x^{-N}(x-1)^{2N}$ gives
$V(N,0,s)=(-1)^N\binom{2N}N$. Hence $\Delta(0)=0\pmod{p^3}$ by
Wolstenholme's congruence. The $k=p$ endpoint cancels against the $N=1$
endpoint to the same precision by the binomial scaling congruence
$\binom{ap}{bp}\equiv\binom ab\pmod{p^3}$ for $a\ge b\ge0$.
For negative $m$, the zero factors handle $-s\le m<0$.
For $m<-s$, use $R_{sp}(mp)=(-1)^s\binom{-mp-1}{sp}$ or the unit
product below. In the latter proof each complete block of $p-1$ units
contributes 1 modulo $p^3$ since $H_{p-1}=0\pmod{p^2}$ and
$\sum_{i=1}^{p-1}i^{-2}=0\pmod p$.

At each step of the rising product, keep the multiples of $p$ apart.
They reproduce the original rising product at the smaller index $a_k$.
The remaining factors give the Morita $\Gamma_p$ quotient

$$
R_{sk}(mp)=R_{a_k}(m)
\prod_{1\le i\le sk,\ p\nmid i}(1+mp/i)
\equiv R_{a_k}(m)(1+mpH_{r_k})\pmod{p^2}.
$$

Indeed $\Gamma_p(n+1)/\Gamma_p(n)$ is $-n$ on units and $-1$ on
multiples of $p$. Taking the ratio of the recursions at $mp+i$ and $i$
gives the displayed product. Complete blocks disappear in the linear
term. Only the last $r_k$ reciprocals remain.

Write $A_k=\binom pk(-4)^{p-k}\binom{2k}k$. For $1\le k\le h$ set
$w_k=\binom{2k}k/(k4^{k-1})$. Expanding the other binomial gives

$$
W_k=A_k/p=w_k4^{p-1}\prod_{i<k,\ i\ge1}(1-p/i)
\equiv w_k[1+p(2q_p(2)-H_{k-1})]\pmod{p^2},
$$

where $q_p(2)=(2^{p-1}-1)/p$. Above $h$ the central binomial contributes
another $p$. Set $\widetilde w_k=A_k/p^2$ there.

## Three sources

For $I_v=\{1\le k\le h:a_k=v\}$ put $B_v=\sum_{I_v}w_k$.
The first digit is $\sum_{v\ge1}B_v(R_v-1)$. The leading coefficient of
$R_v$ is $1/v!$, a unit for $v<p$. Thus a uniform lift is equivalent to
$B_v=0\pmod p$ for every positive carry. At such a pair the three
contributions modulo $p$ are

$$
\begin{aligned}
Q^{(i)}&=\sum_{v\ge1}\left(\frac{\sum_{k\in I_v} W_k}{p}\right)(R_v(m)-1),\\
Q^{(ii)}&=\sum_{k=1}^h w_k H_{r_k}\,mR_{a_k}(m),\\
Q^{(iii)}&=\sum_{k=h+1}^{p-1}\widetilde w_k(R_{a_k}(m)-1).
\end{aligned}
$$

Add them to get $Q$. Divide the first bucket only after summing modulo
$p^2$. Its Fermat quotient term drops out because it multiplies $B_v$.
The other two sources need only one digit. For arbitrary slopes before
a uniform lift, retain $p\sum W_k(R_{a_k}-1)$ in $\Delta$ and add
$p^2(Q^{(ii)}+Q^{(iii)})$ modulo $p^3$.

The lower carries are at most $\lfloor(s-1)/2\rfloor$ and all carries
are below $s$. For $s\ge2$ even the extra factor $m$ in source (ii)
leaves degree at most $s-1$. Lean multiplies the numerator polynomial by
$m+v$ at step $v$ and normalizes by its constant term $v!$.

## Reflect the upper half

Put $k=p-j$. Modulo $p$, $\binom pj/p=(-1)^{j-1}/j$.
Removing the factor $p$ from $(2p-2j)!$ and using Wilson's theorem yields
$\binom{2p-2j}{p-j}/p=-(j-1)!^2/(2j-1)!$. Multiplication gives

$$
\widetilde w_{p-j}\equiv\frac{2\cdot4^j}{j^2\binom{2j}j}
=\frac8{j^3w_j}\pmod p.
$$

With $E_0=1$ and $\sum_{i=0}^n\binom{2n}{2i}E_{2i}=0$ for $n>0$,
the finite certificates test

$$
T=\sum_{j=1}^h\widetilde w_{p-j}
\equiv 4\sum_{j=1}^h(-1)^j/j^2
\equiv 8(-1)^h E_{p-3},\qquad
\sum_{j=1}^h w_j H_j\equiv0,\qquad
\sum_{j=1}^h w_j H_{2j}\equiv-T.
$$

These last two sums give the cancellations at slopes 1 and 2. At slope 1
the upper carries vanish. At slope 2 every upper carry is one, adding $Tm$.
Lean computes Euler numbers through the small prime grid. At 3109 the
alternating sum is 1680 and $T=502\equiv8\cdot840$.

## Two evaluations

| $(s,p)$ | Lift | Harmonic | Upper | Total |
|---|---|---|---|---|
| $(3,3109)$ | $386m$ | $2056m^2+1043m$ | $200m^2+702m$ | $2256m^2+2131m$ |
| $(4,7)$ | $2m$ | $3m$ | $3m^3+3m^2+2m$ | $3m^3+3m^2$ |

At 3109 the lift splits as $1224+2271$ and the harmonic term as
$2096m+2056m(m+1)$. The upper buckets are $(0,102,400)$.
At 7 the upper buckets are $(0,0,5,4)$. The lower carry-one remainders
are 1 and 5, so $H_5=H_1$ makes the harmonic quadratic coefficient
a multiple of $B_1=0\pmod7$. For $c_i=[m^i]Q$, the remaining
difference has the following rational representative from the dual weights

$$
c_2-c_3=\tfrac12(4/3+32/45)+\tfrac56\cdot4=196/45=4\cdot7^2/45.
$$

To recover $c_1$, evaluate at $-1$. When $p/2<s<p$, every $k\ge2$
contains the zero factor at $i=p$. Exactly

$$
\Delta(-1)=4-4^p+2p4^{p-1}(-1)^s\binom{p-1}s.
$$

Expand the signed binomial as $1-pH_s$ modulo $p^2$. With
$F=(4^{p-1}-1)/p$ this gives

$$
\Delta(-1)\equiv p(2-4F)+2p^2(F-H_s)\pmod{p^3}.
$$

At 7, division by 49 leaves $3-2H_s$, zero at $s=4$. Hence
$c_1=c_2-c_3-Q(-1)=0$. The half-range zero recurs at $(10,17)$
and fails at $(9,17)$. Outside the half range the computed polynomial
at $(3,3109)$ gives $Q(-1)=125$ and $c_1=2131$.

## Why doubling is unique

For positive $d,p$, Euclidean division gives
$\lfloor\lfloor dsk/p\rfloor/d\rfloor=\lfloor sk/p\rfloor$.
The refined carry belongs to $[dv,dv+d)$ exactly on $I_v$.
Subtracting $dv$ gives the unique offset, so disjoint summation gives

$$B_v(s,p)=\sum_{j=0}^{d-1} B_{dv+j}(ds,p).$$

Let $q=\lfloor(s-1)/2\rfloor$ and $t=s-2q\in\{1,2\}$. The top
interval in $k/p$ runs from $q/s$ to $1/2$, excluding the right endpoint.
It fits in the first refined interval precisely when $dt\le2$.
For $d>1$ this forces $t=1,d=2$. If the inequality fails, the portion
beyond the first refined interval has positive length and contains grid
points for every sufficiently large prime. A particular small grid can
miss part of the split.

For $s=2m+1$, $2sk/p<s$ throughout the lower half. Carry $2m+1$
is impossible. Therefore $B_{2m}(2s,p)=B_m(s,p)$ exactly, for arbitrary
weights. At 3109 this transports the zero from slope 3 to slope 6,
leaving $P_{6,3109}=2631m$. At 3119 the top bucket is 655, exactly
the second difference. Doubling slope 4 at 7 instead splits zero into
$6+1$ modulo 7. At 5 the first of those two sub-buckets is empty.
