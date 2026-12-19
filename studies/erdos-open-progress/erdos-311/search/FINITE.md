# Two integer products realizing the improvement

The four stationary minima also yield ordinary products with **integer exponents**, each on a finite interval of records. This note uses the ratio bootstrap, polynomial minima, monotonicity of $C(q)=U(q)/V(q)$ and shifted averaging lemma of the [main report](../REPORT.md). [finite_check.py](finite_check.py) checks the new finite calculations.

| $K$ | $L$ | Records | Degree | Upper bound on the penalty | Strict bound on the lower limit |
|---:|---:|---:|---:|---:|---:|
|64|32|69|134330|$4\cdot10^{-6}$|0.8127235|
|650|$2^{64}$|655|757976713988725475901370|$2\cdot10^{-20}$|0.81272134509199892|

## Exponents

Set $t=1/q$ and use the main certificate's six weights $W=(A,B,C_2,D,E,D)$ in the order $X,X-Y,X-Z,X-Y-Z,X-Y+Z,X+Y-Z$. Put
$$
  V(t)=t^5W(1/t),\qquad
  P(t)=\sum_{r=0}^{K-1}\min(2^r,L)t^r .
$$
At age $r$ from the newest record $m$, take the six exponents $[t^r]P(t)V(t)$. These are fixed integers independent of $q$. The checks verify nonnegativity, degree $70P(1)$ and support up through age $K+4$, including the older arguments $Y,Z$. The signed forms are nonzero by the same bootstrap as in the main proof.

## Local calculation

Group primes by $n_{j-1}<p\le n_j$. As in the main proof let $b$ count successive records from $j$ with binary labels and $M$ count all successive records with either binary or second-level labels. In records strictly before $j$ the labels are zero. For each $s=m-j\ge0$ and $(b,M)$, let $d_{b,M,s}$ be the **minimum saving** in this product. Compute this by a forward recurrence. At step $i=0,\ldots,M-1$ use exponent row $s-i$, scoring its vanishing forms, with zero rows for out-of-range indices. Keep the minimum total for each pair of last labels. The starting pair is $(0,0)$. Rows for records before $j$ are already free of $p$ and thus contribute neither cost nor saving relative to the baseline which charges each row its own newest height. Rows for records at or after $j+M$ get no savings. This is legitimate even if only an older argument could have forced cancellation, since a lower estimate for savings suffices.

Write $S_{b,M}(q)$ for the stationary phase minimum for $W$. The recurrence gives exactly
$$
   \sum_{s\ge0}d_{b,M,s}t^s
     = P(t)t^5 S_{b,M}(1/t)-\mathcal L_{b,M}(t),
$$
where the four losses are
$$
 \begin{array}{c|cc}
 b & M=b+5 & M=b+6\\\hline
 9 & t^9 & t^9+J\\
 10 & t^{10} & t^{10}+tJ
 \end{array}
 \quad
 J=2L t^{K+10}(1+t^2)(1+t^3).
$$
The code checks the coefficient identity separately for each $0\le s<K+5+M-1$. Beyond that range both sides vanish. A coefficient takes a minimum before forming the polynomial. Thus this check controls every prime of every phase, independently of the minimizing path in other windows.

## Averaging and endpoint

Apply the main report's weighted summation over $m$. If the limiting normalized prime log masses in the four phases at $j$ are $u_{b,M}$, the corresponding masses at $j=m-s$ are $t^s u_{b,M}$ by the same shift argument. One can pass to a subsequence to obtain these four limits. The phase partition gives
$$
 \sum u_{b,M}=1-t,\qquad
 \sum t^b u_{b,M}=\frac{1-t}{2},\qquad
 \sum t^M u_{b,M}=\frac{1-t}{3}.
$$
Indeed, for $p$ in the block at $j$, the first record heights at least $2p$ and $3p$ are indexed by $j+b$ and $j+M$, respectively. Grouping by either new index and applying the prime number theorem proves the corresponding identity. These three equations also give
$$
 u_{9,15}+t u_{10,16}=q^9/2-q^{14}/3 .
$$
To see this, subtract $u_{9,14}-t u_{10,16}=q^{14}/3-t$ from $u_{9,14}+u_{9,15}=q^9/2-t$.

The total finite loss is consequently
$$
 \sum u_{b,M}\mathcal L_{b,M}
   =\frac{1-t}{2}+Lt^{K-4}(t^5-2/3)(1+t^2)(1+t^3).
$$
The full denominator and size terms scale by $P(t)t^5$ relative to the stationary argument. In particular the normalized size coefficient is $P(t)R(t)/t$ with
$$
 R(t)=V_0+tV_1+t^2(V_2+V_3+V_4+V_5)
     =3+9t+19t^2+19t^3+2t^4+18t^5 .
$$
The product therefore gives $c\le C(q)+\sum u_{b,M}\mathcal L_{b,M}/(P(t)R(t)/t)$. On $[1000/1077,40/43]$ bound each positive increasing factor of the numerator at the right endpoint, the first summand at the left endpoint, and bound the denominator below by $P(1000/1077)R(1000/1077)/(40/43)$. This gives the penalties in the table. At each target $a$, for $q\le 5/(2a)-2$ the strictly increasing $C$ plus the penalty bound is strictly below $a$ by substitution at that cutoff. Larger $q$ give $B(q)<a$. As in the main argument the maximum of the continuous minimum over the compact interval is strictly below $a$.

Run the finite calculation with `timeout -k 5 15 python3 -I -B -W error finite_check.py`.

## Discovery and repeatability

The exact LP in [steady.py](steady.py) was used to find the weights. Its model only tests geometric record heights $q^i$ for discovery. For each prime interval within $(q^{-1},1]$ and nonnegative row weights $x$, let $Z(x)$ be the least weighted saving over label paths, counting row $i$ with weight $q^{-i}$. The phase cost is $\frac{q}{q-1}\sum_j x_j-Z(x)$. The LP minimizes the sum of the phase costs times interval lengths under $\sum_j q^{2-\operatorname{len}(f_j)}x_j=1$. For the simplex implementation a constant times the normalizing linear form is subtracted from each cost, the sign is reversed, and the equality is relaxed to an upper bound. The positive objective forces equality. Each newly found minimizing path supplies an exact constraint on one phase. The dictionary uses integer pivots with a common scale. At $q=269/250$, the reduced integer weights have short expansions in $250/269$ after clearing $269^5$. Reducing successively modulo 250 recovers the coefficients. The ordering of the columns is printed in the trace. The three logs record the search for the original forms and tests of increased width and increased layer count.

~~~sh
timeout -k 5 15 python3 -I -B -W error steady.py > discovery.log
timeout -k 5 30 python3 -I -B -W error steady.py 4 1.07607352 > width4.log
timeout -k 5 30 python3 -I -B -W error steady.py 3 1.07607352 4 > level4.log
~~~

The two extended runs both gave 8127175839757019 when their scores were scaled by $10^{16}$ and rounded down. The intermediate trace columns give the iteration, cumulative pivot count, relaxation score and candidate score scaled by $10^{12}$, and bit length of the common denominator. The last iteration uses $10^{16}$, followed by positive weights relative to the first, scaled by $10^6$. No claim of optimality for general products relies on these runs.
