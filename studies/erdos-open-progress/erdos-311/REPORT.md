# Erdős #311 · How the record product loses information

18 December 2026 · Partial results. All logarithms are natural. Terminating decimal bounds are exact rationals.

For $V_N=\{\sum_{n\in A}1/n:A\subseteq\{1,\ldots,N\}\}$ put
\[
 \delta(N)=\min_{v\in V_N,\ v\ne1}|v-1|,\quad R_N=\frac{-\log\delta(N)}{N},
 \quad c_*=\liminf_{N\to\infty} R_N .
\]
The [original problem](https://www.erdosproblems.com/311) asks whether $R_N$ tends to a constant in $(0,1)$.

## Results

**I obtain**
\[
 \boxed{c_*<0.81272134509199892}.
\]
The upper endpoint falls by $0.00000305303248108$ from the [degree-376 baseline](baseline/REPORT.md). The proof below averages the contributions of a prime from its first appearance through its last useful record. This accounts for information lost at the ends of a 15-record product.

| Calculation | Number of records | Degree | Strict upper endpoint |
|---|---:|---:|---:|
| Baseline | 15 | 376 | 0.81272439812448 |
| [Shorter of the two new integer products](search/FINITE.md) | 69 | 134330 | 0.8127235 |
| [Long integer product](search/FINITE.md) | 655 | 757976713988725475901370 | 0.81272134509199892 |
| [Four path calculations](certificate.json) | At most 16 labels per prime, averaged over records | Six weighted forms per record | 0.81272134509199892 |

**A limit on this particular method.** A [seven-word witness](ideas/DUAL.md) satisfies all the relaxed inequalities at $c=0.8127213450919989$. The gap to the boxed endpoint is $2\cdot10^{-17}$. This covers arbitrary multiplicities and shifts of the same six forms, with the oldest-error estimate and first prime digit used below. It survives taking the leading labels through any fixed cofactor depth. It gives no positive lower bound on $c_*$. In particular it rules out a route to 0.80 in this model only.

**Neighbor results.** For #317 let $M(n)$ be the least positive magnitude of a signed reciprocal sum with coefficients in $\{-1,0,1\}$, and $L_n=\operatorname{lcm}(1,\ldots,n)$. The upper natural density of $n$ with $L_nM(n)\le e^{\alpha n}$ is at most $6\alpha$ for $0\le\alpha<1/8$. For #311 the upper natural density of $R_n\ge1-\alpha$ is at most $4\alpha$ for $0\le\alpha<1/6$. See [proof and scope](NEIGHBORS.md). These improve specific cited bounds. I make no global priority claim.

**What remains open.** Neither convergence nor positivity of $c_*$ follows. The opposite-direction construction in the baseline still gives $-\log\delta(N)\ge(1-o(1))N/b(N)$, where $b(N)=\min\{k:|V_k|\ge N\}$. Since $b(N)\to\infty$, that guarantee on $R_N$ tends to zero. This investigation does not improve that asymptotic construction.

## 1. Audit of the starting point

I read the [complete baseline report](baseline/REPORT.md), [discovery calculation](baseline/explore/CERT.md), [table](baseline/explore/certificate.txt), [certificate](baseline/certificate.json), [generator](baseline/make_certificate.py), both [CRT](baseline/oracle_a.py) and [split](baseline/oracle_b.py) checks, the [runner](baseline/verify.py), [lattice experiment](baseline/lattice.py) and [Lean source](baseline/lean/Gap311.lean). The original certificate includes 32 exact gaps, four lifts, 15 exponent rows and 45 transitions. Its `rate` field is the coarser $2031811/2500000$. Both original verifiers separately test the tighter decimal. The [original audit](baseline/lean/README.md) describes 23 **finite** Lean theorems. Its fresh replay covered the arithmetic, including the product lemma. The full table, asymptotic reduction, Fourier argument and sieve were paper proofs. The new formal coverage is itemized in Section 8.

The earlier product argument goes back to [Sawin](https://www.erdosproblems.com/forum/thread/311#post-7308), [the plateau inequality](https://isitsolved.com/journal/2612.00594/an-unconditional-record-spacing-bound-for-erdos-problem-311) and the [15-factor preprint](https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos). The latter gives $(\sqrt{25849}-73)/108$. A 15-factor product on three records and the baseline's 376 factors on fifteen records are different calculations.

### Why that decimal appeared

Write $n_m$ for successive strict record heights, increasing in $m$. Let $q=\limsup n_m^{1/m}$. The old 376-factor product gave two necessary inequalities, with $A_i$ counting factors by oldest argument and $D_i/6$ the incremental prime cost per row from the 45 transitions,
\[
 c\le B_0(q)=\frac{5}{2(q+2)},\qquad
 c\le C_{15}(q)=\frac{\sum_{i=0}^{14}D_i q^{14-i}}
                       {6\sum_{i=0}^{14} A_i q^{15-i}}.
\]
The first decreases, the second increases in the relevant window. The [old exact comparison](baseline/REPORT.md#23-passing-to-a-single-ratio-without-assuming-geometric-growth) puts the crossing between 1.07607351984172 and 1.07607351984173. Rounding the corresponding bound upwards produced 0.81272439812448. Simply scaling every exponent cancels between numerator and denominator. Extending the interval of records changes which savings can be guaranteed **together** on overlapping triples.

## 2. Reducing small errors to a narrow range of record ratios

We give the proof assuming $c_*\ge c_0'=0.81272134509199892$ and obtain a contradiction. Set $c=c_*$. The LCM bound below gives $c\le1$. We use $c_0=8127/10000<c$ for the preliminary steps. The choice $c=c_*$ is valid with $o(n)$ remainders, since $R_n\ge c-o(1)$. This avoids any inference of strictness by taking a limit of strict inequalities.

Write $e(A)=\sum_{a\in A}1/a-1$. Its numerator on denominator $L_N$ is the integer
\[
 Z_N(A)=\sum_{a\in A}L_N/a-L_N .
\]
Thus $\delta(N)\ge1/L_N$. We use the prime number theorem in the forms $\vartheta(y)=\sum_{p\le y}\log p=y+o(y)$ and $\log L_N=N+o(N)$, the latter following by bounding the higher powers by $\sqrt N\log N$. For a prime $p>N/3$ up to $N$ and large $N$, the only possible multiples are $p,2p$. In half-unit labels the coefficient of the pole of $e(A)$ at $p$ is
\[
 x_p(A)=2\mathbf1_{p\in A}+\mathbf1_{2p\in A}.
\]
Precisely, $2Z_N(A)\equiv (L_N/p)x_p(A)\pmod p$. A zero of an integer linear form on the labels removes $p$ from its denominator. This remains true if one of the errors was obtained at a smaller cutoff.

There are infinitely many strict drops under the hypothesis. Choose one signed error $e_m$ attaining each new minimum, then
\[
 0<|e_m|=\delta(n_{m+1}-1),\qquad
 -\log |e_m|\ge c n_{m+1}-o(n_{m+1}).
\]
The LCM bound first gives $n_{m+1}=O(n_m)$. Put $N=n_m$, $V=n_{m+1}$, $M=n_{m-1}$ and $(X,Y,Z)=(e_m,e_{m-1},e_{m-2})$. For $N/2<p\le N$, the labels of $X,Y$ are binary, so $XY(X-Y)$ saves at least one prime factor. Its factors are nonzero by strict record magnitudes. Clearing denominators and taking logs gives
\[
 c(V+2N)\le(5/2)N+o(N). \tag{1}
\]
In particular $r_m=n_{m+1}/n_m$ eventually satisfies $r_m<1077/1000$.

If any of $X-Y-Z,X-Y+Z,X+Y-Z$ vanished, one error would be a sum of the other two. All three would have magnitude $O(e^{-c_0 N})$, since $|Z|\le |X|+|Y|$ and the eventual $c_0$ bound holds up to the preceding plateau. At an upper-half prime the two summands cannot both have the nonzero binary label, because their sum would have a forbidden label. Their nonzero product would give $2c_0\le3/2+o(1)$, impossible infinitely often.

For completeness take the product
\[
 [XYZ(X-Y)(X-Z)(Y-Z)]^2 (X-Y-Z)(X-Y+Z)(X+Y-Z).
\]
For the first six factors count the equal pairs of $0,X,Y,Z$ and double. Including the last three forms, the minimum number of zeros is at least six on three binary labels, at least one on three labels from $\{0,1,2,3\}$, and at least two if the last two are binary. These small tables are checked directly. For example, distinct labels in the second case include $1+2=3$. A binary split into two pairs contributes four doubled-pair zeros plus two more. Other binary splits have at least three equal pairs. Using $(N/2,N],(N/3,N/2]$ and the extra saving on $(M/2,N/2]$ yields
\[
 c_0(2V+4N+9M)\le (34/3)N+M/2+o(N). \tag{2}
\]
Here $M/2>N/3$ eventually by (1). Pass to a subsequence where $r_{m-1}\to r=\liminf r_i$, using $r_m\ge r-o(1)$. This gives
\[
 2c_0r^2+(4c_0-34/3)r+9c_0-1/2\le0.
\]
The left side decreases on $[1,1.077]$ and is positive at $1.075$. Hence eventually
\[
 \ell=43/40\le r_m\le u=1077/1000.
\]
We use exactly this interval below.

## 3. Following a prime through the records

### 3.1. Averaging over an irregular sequence

Take $q=\limsup_m n_m^{1/m}\in[\ell,u]$ and $t=1/q$. The next step needs no assertion that $r_m$ tends to $q$. Define $a_m=t^m n_m$. For each integer $h\ge1$ choose $m_h\ge h^2$ with $a_{m_h}\ge\exp(-m_h/h)$, possible since $\limsup a_m^{1/m}=1$. For a sufficiently late fixed $m_0$ put
\[
 \rho_h(m)=\exp(-2|m-m_h|/h),\qquad
 T_h=\sum_{m\ge m_0}\rho_h(m)a_m,\qquad
 [v]_h=T_h^{-1}\sum_{m\ge m_0}\rho_h(m)t^m v_m .
\]
The sums converge for $v_m=O(n_m)$ by the root test. Since $T_h\ge\exp(-m_h/h)$, every fixed initial segment is negligible after normalization. Splitting off such a segment shows $[o(n_m)]_h=o(1)$. The ratio $\rho_h(m-k)/\rho_h(m)$ lies between $e^{-2|k|/h}$ and $e^{2|k|/h}$. Reindexing gives, for any fixed integer $k$,
\[
 [v_{m+k}]_h=q^k[v_m]_h+o(1). \tag{3}
\]
Here and below brackets mean that the displayed expression is a sequence in $m$. The assertion holds for signed $v$ by applying the bound on the ratio to absolute values. The finitely many extra or missing boundary terms vanish. In particular $[n_m]_h=1$. Averaging (1) gives $2c(q+2)\le5$.

### 3.2. Three crossing counts

For each large prime let $m$ be its first record index, so $n_{m-1}<p\le n_m$. Let $b$ be the first offset $k\ge0$ with $n_{m+k}\ge2p$ and $j$ the first with $n_{m+k}\ge3p$. Here $b$ is a path length, distinct from the counting function $b(N)$. Since
\[
 u^9<2<\ell^{10},\qquad u^5<3/2<\ell^6 ,
\]
we have $b\in\{9,10\}$ and $d=j-b\in\{5,6\}$. For instance $n_{m+8}\le u^9 n_{m-1}<2p$ and $n_{m+10}\ge\ell^{10}n_m>2p$. Apply the same argument at the crossing of $2p$ to obtain the second duration. This treats the possibility that a product of 15 successive ratios crosses 3 in either direction.

Record the labels $x_0,\ldots,x_{j-1}$ of that prime in the corresponding minimizing subsets. Set $x_{-2}=x_{-1}=0$. The first $b$ labels lie in $\{0,2\}$ and the rest in $\{0,1,2,3\}$. Let $i$ index all such words together with their durations. This is a fixed finite set. Define
\[
 U_{i,m}=\sum_{\substack{n_{m-1}<p\le n_m\\\text{word }i}}\log p,\qquad
 \pi_{i,h}=\frac{[U_{i,m}]_h}{1-t}.
\]
The prime number theorem gives $U_{i,m}=O(n_m)$. At row $m$ the total weight entering is $\vartheta(n_m)-\vartheta(n_{m-1})$. The total crossing $2p$ is $\vartheta(n_m/2)-\vartheta(n_{m-1}/2)$ and equals $\sum_i U_{i,m-b_i}$. The analogous statement for $3p$ uses $j_i$. Finitely many initial rows can be ignored. By (3),
\[
 \sum_i\pi_{i,h}\longrightarrow1,\qquad
 \sum_i\pi_{i,h}t^{b_i}\longrightarrow\tfrac12,\qquad
 \sum_i\pi_{i,h}t^{j_i}\longrightarrow\tfrac13. \tag{4}
\]
These are the only distributional constraints used in the bound. They follow from actual crossings even if adjacent ratios are strongly correlated.

### 3.3. Six forms per row

In the order
\[
 X,\quad X-Y,\quad X-Z,\quad X-Y-Z,\quad X-Y+Z,\quad X+Y-Z
\]
use the weights $W=(A,B,C_2,D,E,D)$ given by
\[
\begin{aligned}
 A&=4+3q+6q^2+6q^3+6q^4+3q^5,\\
 B&=4q+3q^2+3q^3+7q^4+3q^5,\\
 D&=2q^2(1+q^2+q^3),\qquad E=2q^2(1-q+q^2),\\
 C_2&=D+E .
\end{aligned}
\]
All are positive. These real weights multiply log inequalities for individual nonzero rationals. No fractional power of an integer is being used in a divisibility argument.

Let $g(x,y,z)$ be the sum of weights of forms evaluating to zero on $(x,y,z)$. Let $T=\sum W_f$ and $K=C_2+2D+E$. For each form $f$ the integer $L_{n_m}f(X,Y,Z)$ is nonzero. Every zero label evaluation for $n_m/3<p\le n_m$ supplies a distinct prime divisor of that integer. Taking logs, the negative log magnitude of the form is at most $\log L_{n_m}$ minus the saved log prime mass. Conversely its magnitude is bounded above by three times the magnitude of the oldest error involved. Thus
\[
 c(A n_{m+1}+B n_m+K n_{m-1})+
 \sum_i\sum_{k=0}^{j_i-1}U_{i,m-k}\,g(x_{i,k},x_{i,k-1},x_{i,k-2})
 \le T n_m+o(n_m). \tag{5}
\]
The $k=0,1$ terms use the zero padding. We have charged every form at its newest height. Actual extra divisibility can only improve the estimate.

Write $S_i=\sum_{k<j_i}t^k g(x_{i,k},x_{i,k-1},x_{i,k-2})$. By (3) the average of (5) is
\[
 c(q A+B+K/q)+(1-t)\sum_i\pi_{i,h}S_i\le T+o(1). \tag{6}
\]
The essential change from the 15-row calculation is that **one prime follows one word** across every overlapping triple, including those straddling the ends of a short window.

## 4. Exact optimization and endpoint

### 4.1. The four minima

For fixed $(b,j)$ start at the state $(0,0)$ with cost zero. At step $k$ add a label $x$ from the appropriate alphabet. From state $(y,z)$ with cost $P$ propose the cost
\[
 qP+g(x,y,z)
\]
at state $(x,y)$. Keep the least proposal at each new state. Since $q>0$ and every later transition uses only the last two labels, induction gives the least possible $s_i=q^{j-1}S_i$ at termination. The four rows of [the certificate](certificate.json) store these polynomial minima in ascending order. A particularly useful identity holds for the minimizing cost in **all four** cases,
\[
 (q-1)S_{\min}(b,j)=H(q)+q^{-b-1}G(q)+q^{-j}F(q), \tag{7}
\]
where
\[
\begin{aligned}
 H&=4q+7q^2+q^3+11q^4+5q^5,\\
 G&=2-2q+2q^2-2q^3-9q^4+3q^5-11q^6-5q^7,\\
 F&=-2q^3-2q^5-2q^6 .
\end{aligned}
\]
The polynomial check is $(q-1)qP=q^jH+q^{j-b-1}G+F$ for terminal minimum $P$. The [Lean recurrence](lean/Paths.lean) instead requires a polynomial lower bound at each state, checked on every incoming edge. If $p(q)$ is a proposed nonnegative difference, evaluate its coefficients from high to low, multiplying the accumulated lower bound by $\ell$ when nonnegative and by $u$ otherwise, then adding the next coefficient. Clearing a power of 1000 makes every such check integral. The [tables](lean/Tables.lean) are checked by the kernel. Both oracles also verify attainability of the minima. Inequality in the lower-bound direction suffices here.

By (4) and (7) the second term of (6) is at least
\[
 \frac1q\left(H+\frac{G}{2q}+\frac F3\right)+o(1).
\]
For comparison with [the formal statement](lean/Transfer.lean), set $w_{h,i}=\pi_{i,h}q^{-j_i}$. The three moments there are $\sum w q^j,\sum w q^{j-b},\sum w$. Multiplying (6) by $q$ gives $c(q^2A+qB+K)+q(q-1)\sum_i w_{h,i}s_i\le qT+o(1)$. One can take the constant rate sequence $c$, with a common vanishing nonnegative slack covering the pair and row errors.

### 4.2. Crossing the pair bound

Taking limits, multiplying by $6q^2$ and collecting coefficients gives
\[
 c\le \min\left(\frac5{2(q+2)},\frac{U(q)}{V(q)}\right), \tag{8}
\]
\[
\begin{aligned}
 U(q)&=-6+6q-6q^2+6q^3+139q^4-45q^5+145q^6+91q^7,\\
 V(q)&=108q^3+12q^4+114q^5+114q^6+54q^7+18q^8 .
\end{aligned}
\]
The second quotient increases on $[\ell,u]$ by the exact derivative check in [oracle A](oracle_a.py). The difference from the pair bound changes sign from negative to positive between
\[
 r=1.0760850752812496849,\qquad r'=1.0760850752812496850 .
\]
In particular the maximum of the minimum in (8) is at the unique crossing, strictly below $5/(2(r+2))<0.81272134509199892$. This contradicts the initial hypothesis.

There is also a direct strict endpoint certificate. Put $a=0.81272134509199892$. For $q\ge r$ use the pair bound. For $q\le r$ let $P=U-aV$. We have $P(r)<0$, and the polynomial $(P(q)-P(r))/(q-r)$ after removing the removable singularity is positive throughout the interval by a Horner lower enclosure. [Lean](lean/Scalar.lean) checks this with cleared denominators, requiring only nonnegativity of the quotient. [Oracle B](oracle_b.py) independently encloses $P'$ from below.

### 4.3. Back to integer exponents

The [finite witnesses](search/FINITE.md) can be expanded without a solver. For $(k,L)=(64,32)$ or $(650,2^{64})$ form
\[
 P_k(t)=\sum_{r=0}^{k-1}\min(2^r,L)t^r,\qquad
 w_{s,f}=[t^s]P_k(t)t^5W_f(1/t).
\]
Take factor $f$ at age $s$ from the newest record with multiplicity $w_{s,f}$. All these coefficients are nonnegative integers. Total degree is $70P_k(1)$. In the finite calculation some savings are lost because the prime can meet the beginning or end of the product. The exact coefficient checks of [finite check A](search/finite_check.py) and [finite check B](oracle_b.py) bound that loss in the quotient by $4\cdot10^{-6}$ and $2\cdot10^{-20}$ respectively for the two products. Both checks cover both products. This supplies fixed integer witnesses independently of using real weights to take the average in (5). The shorter witness is convenient if only strict improvement matters.

## 5. Why the method stops

**L0. What arithmetic fact would determine the answer?** Set
\[
 m_N=\min_{\substack{u\in\{0,1\}^N\\\sum u_n L_N/n\ne L_N}}
        \big|\sum_n u_n L_N/n-L_N\big|.
\]
Exactly $R_N=(\log L_N-\log m_N)/N$. Looking back from an answer $c_*$, one would know $\limsup(\log m_N)/N=1-c_*$. For $c_*=0$ one needs a subsequence on which even the first nonzero numerator has log size $(1-o(1))N$. For $c_*>0$ one needs a uniform positive exponential saving in that numerator for every sufficiently large cutoff. Counting all possible numerators alone answers neither question. The $0,1$ restriction applies to each coefficient. There is no imposed cardinality bound on the subset.

**L1. Why use multiple records?** The grid bound for a single nonzero error uses only $m_N\ge1$. The binary labels force a prime to divide one of three nonzero scaled forms on two distinct records. Taking negative logarithms compares a forced number of cancellations with the real sizes that would follow from a hypothesized rate. The plateau up to $n_{m+1}-1$ pays for the *next* height. A single estimate at $n_m$ would lose that factor.

**L2. Why did the product have an end effect?** A single cutoff window may see only the last few digits of one prime's word or only the first few of another. Minimizing the savings separately in each window lets a prime choose incompatible continuations across windows. The new calculation retains one word for every prime in (5) before minimizing. This removes the ends in (6). The two finite products quantify the remaining cost if one insists on integer exponents in a single window. The [exact boundary loss](search/FINITE.md#local-calculation) has a term $t^b$ and a second term present only at the longer second duration. The growing-then-constant coefficients of $P_k$ make both small relative to the total weight. Degree by itself has no such effect.

**L3. Why does the new average still stop near 0.813?** A precise obstruction is possible. Put $q_d=1.076085075281249685$ and $c_d=0.8127213450919989$. In the relaxed calculation take geometric heights $q_d^m$, error costs $c_d n_{m+1}$, and distribute prime positions at birth over these seven words, with the [listed rational masses](ideas/dual.json).

~~~text
20202020231231    202020202312312   202020202313231
222222202312312   220222202312312   202020202231231
220220220231231
~~~

The masses reproduce the actual three interval lengths for this geometric ratio. At **every** translated row, the normalized savings $S_f$ for the six individual forms obey
\[
 S_f+c_d r_f<1,\qquad (r_f)_f=(q_d,1,1/q_d,1/q_d,1/q_d,1/q_d),
 \qquad 2c_d(q_d+2)<5.
\]
The construction, including a strict slack test on every coordinate, is in [DUAL.md](ideas/DUAL.md). Arbitrary nonnegative combinations of these inequalities remain feasible. This witness is stronger than the failure to find a better set of weights in a finite search.

**L4. Why can't one simply count more cofactor blocks?** After $3p$ one may select any subset of $p,2p,3p$ at the current record in the leading-label relaxation. In sixths the eight possible labels are $\{0,2,3,5,6,8,9,11\}$. Given the two previous labels $y,z$ in sixths, avoid $\{0,y,z,y+z,y-z,z-y\}$. At least two choices remain. Every difference is bounded by 22 in magnitude, so there are no accidental zeros modulo $p>22$. The resulting infinite continuation avoids all six zeros at once. The [extension theorem](ideas/lean/Dual311.lean) proves this for every starting pair of second-level labels. Thus treating later labels as wildcards was already exact for worst-case first-digit savings on these forms. This argument says nothing about extra prime powers or further nonlocal constraints.

**L5. Which condition was thrown away?** The words specify leading digits at each large prime. They do not force the *same small integer* to satisfy them on the real scale. At a cutoff $N$, choose disjoint blocks at primes $p>\sqrt N$. Let $I_p\subseteq[1,\lfloor N/p\rfloor]$ be the cofactor choices, and let $C$ be all denominators outside the selected blocks. The exact test for a proposed signed nonzero numerator $m$ requires both
\[
 m\equiv (L_N/p)\sum_{a\in I_p}a^{-1}\pmod p,\qquad
 L_N+m-\sum_p\sum_{a\in I_p}L_N/(pa)
       \in \left\{\sum_{n\in J}L_N/n:J\subseteq C\right\}.
\]
The second condition enforces exact completion. The dual construction requires no common small numerator, exact completion, or record minimality. A proof exploiting any of them would have additional input. This is the stopping point for the present relaxation. There is no impossibility result for a broader product method or for #311.

### Separating the four proposed bottlenecks

| Proposed cause | What the tests establish |
|---|---|
| (a) Finite depth | Longer products work. The obstruction persists with arbitrary shifts and any fixed number of explicit leading cofactor layers for the six forms. |
| (b) Degree or scaling geometry | Repeating the same factors scales both sides equally. Moving their relative weights and tracking the full prime path changes the bound. |
| (c) Prime density or LCM asymptotics | The coefficients $1,1/2,1/3$ are already the leading terms of exact crossing counts. Improving only the $o(N)$ error in those estimates cannot change (8). |
| (d) Product architecture | The seven words limit the six-form, first-digit, oldest-error calculation to within $2\cdot10^{-17}$ of our endpoint. No bound of this precision is asserted for other forms or for general polynomial products. |

## 6. The other direction and non-product tests

### 6.1. Why the grid converse misses a single numerator

The [baseline construction and converse](baseline/REPORT.md#3-constructing-sums-on-both-sides-of-one) use $s(k)=\log |V_k|$, $P_0=N/b(N)$ and $G_N(D)=\#\{0\le a<D:a/D\in V_N\}$ for integer $a$. The construction takes cofactor length slightly above $b(N)$, proves almost complete coverage for most suitable primes, sieves away forbidden numerator classes, then finishes the exact rational remainder with small dyadic denominators. This gives $\log D\sim P_0$ and a step of size $\exp(-(1+o(1))P_0)$ on both sides of one, after a diagonal limit. The associated grids satisfy $\log G_N(D)\sim\log D$.

For the converse reduce $D$ to $\gcd(D,L_N)$, preserving represented values. If $\log G_N(D)\sim\log D$, this changes log size by only a lower-order amount. At primes $p\mid D$ above $(1+\epsilon)P_0$, the number of admissible classes is at most $|V_{\lfloor N/p\rfloor}|\le p^{1-\eta}$ for some fixed $\eta>0$ by the baseline's scaling estimate for $s$. Such primes occur to the first power. Counting permitted CRT classes gives
\[
 \log D-\log G_N(D)
   \ \ge\ \eta\!\!\sum_{\substack{p\mid D\\p>(1+\epsilon)P_0}}\log p .
\]
For a near-full grid the left side is $o(\log D)$, forcing the large-prime cost to be small and $\log D\le(1+o(1))P_0$. For one exceptional point the left side may be as large as $\log D$. The missing implication would control the **position** of the first survivor from the cardinality of the survivors. Even singleton residue sets at every prime can select a CRT class containing $1$. The actual reciprocal classes are prescribed, so that example only diagnoses the insufficiency of a cardinality argument.

### 6.2. What the searches tested

* [Exact simplex search](search/steady.py) generated the weights by introducing constraints for low-saving paths. At the rational trial $q=269/250$, the reduced integer entries yield the degree-five polynomials by modular coefficient recovery. The search used geometric ratios for discovery. Equations (3)–(8) remove that assumption. At $q=1.07607352$ allowing fourth-record forms with coefficients in $\{-1,0,1\}$ or adding the third cofactor layer separately produced the same trial quotient to the reported 16 places. See [width](search/width4.log) and [levels](search/level4.log).
* [Quadratic search](nonlinear/qsearch.py) tested 553 primitive linear coefficient triples, with first coefficient from 1 to 4 and the other two from $-6$ to 6, and 6870 nonsingular primitive ternary quadratic forms with coefficients from $-2$ to 2 up to sign. It used $q=215217/200000$, the exact common scale $6\cdot215217^{15}\cdot200000^{14}$ and the three geometric phases. A nonsingular quadratic receives one saving at a zero and a second at the origin. Its size cost uses the minimum over its monomials. No candidate had positive reduced cost in this [trial LP](nonlinear/search.log). This was a screen at one ratio, without a proof of nonvanishing on actual errors for all proposed polynomials. It is not an optimality certificate.
* [Greedy, adaptive slack and heterogeneous CRT](nonproduct/README.md) were checked at $N=20,24,28,32,36,40$. The adaptive rule reserves the last twelve denominators and tests 17 slack settings. It matched the unrestricted optimum only at 28. Prohibiting primes above $N/2$ missed all six global optima. At 40, for example, the restricted magnitude was $29/410810400$ and the global magnitude was $1891/1188638811360$. Actual subsets appear in [runs.json](nonproduct/runs.json). These tests are deliberately small, with independent exhaustive checks. They make no claim to extend the [published cutoff table](https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos).

A successful small-gap construction raises a lower bound on $-\log\delta$. Lowering the upper bound on $c_*$ requires an exclusion argument along a subsequence. For a non-product route in that direction one could try to exclude both signs in the interval $1\le |m|\le L_N e^{-aN}$ by the joint CRT and completion test in L5. Our finite solver does this up to a supplied trial magnitude at fixed $N$. It supplies no uniform exclusion for large $N$. Neither direction closed the asymptotic gap.

## 7. Neighbouring problems

[NEIGHBORS.md](NEIGHBORS.md) gives the complete transfer proof and the individual problem checks. The [additional sweep](probe_311_neighbors.py) writes an [exact post-run manifest](311_NEIGHBORS_CERT.json) with parameter grid, source hashes and falsified hypotheses. It is a reproducibility record, with no claim of prospective registration.

| Check | Calculation and result |
|---|---|
| Thresholds | For ten primes from 5 to 53 the sweep checks all three cutoffs surrounding $p,2p,3p,p^2$. At $p^2$ the surviving weights switch to multiples of $p^2$. On the record scale $q^{15}$ crosses 3 inside the interval. Dropping the 16th label would leave the proof incomplete. |
| Log and dual comparison | The integer products and logarithmic path average agree to the requested endpoint. The seven-word distribution simultaneously keeps the demand of every individual form below one. This separates removable boundary loss from a limitation of the six inequalities. |
| Factored basis | With independent labels in $V_2,V_3,V_4$, the counts of zeros for each of the first three forms are $16,64,256$ respectively out of $64,512,4096$ triples. For each of the last three they are $10,30,108$. These raw counts diagnose symmetry only. The optimization uses dependent words. The extension proof avoids all six zeros simultaneously, so no late single factor forces another saving. |
| Exceptional cases | At the ambiguous 15th transition the two longer-duration corrections satisfy the exact shift identity in (7) and [the finite loss calculation](search/FINITE.md). The adaptive tie at 28 disappears at 32, where the best gap comes from the opposite side of one. |
| Opposite directions | A prime omitted from a binary block forces a zero of $X$. Two included primes at the same position in successive records instead force a zero of $X-Y$. The signed neighbor adds the opposite-sign cancellation $X+Y$. The upper-density proof exploits these alternatives. A single small signed sum still need not approximate one. |

The exact identity $V_N-V_N=\{\sum_{n\le N}\epsilon_n/n:\epsilon_n\in\{-1,0,1\}\}$, as sets of attainable values, is an exact identification via the identity on values. Pairs of subsets have nonunique representations. At $N=9$ the resulting 2943 signed values give $M(9)=1/630$ versus $\delta(9)=1/252$. Transferring the signed minimum directly to one is only a structural analogue, with an explicit obstruction. The same classification applies to #310 (missing denominators and exact hit), #312 (arbitrary multiset), #313 (prime-only numerator), #314 (consecutive first crossing), and #321 (one injective cube required). For #320 the generalized inverse defining $b$ is an exact reformulation of the distinct count via $b(m)\le N\iff m\le |V_N|$. Treating a near-full grid as a proof about the very first numerator is rejected as a change of meaning.

The useful second transfer goes from two signed magnitudes in #317 back to two unsigned errors in #311. Grouping repeated rational values gives $6\alpha$ in place of [the earlier #317 upper bound](https://isitsolved.com/journal/2612.00600/a-density-one-lower-bound-for-signed-sums-of-reciprocals) $\min(1,6\alpha/(1-8\alpha))$. In #311 it gives lower density at least $3/5$ for $\delta(n)>e^{-0.9n}$ versus [the cited $2900/13279$](https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos). The counting step uses the short common-cutoff products. The long product and grid converse alone do not solve a neighbor. These density statements leave room for isolated exceptions.

## 8. Verification and replay

The [two original checkers](baseline_recheck.log) also accepted the original certificate on replay. All new code is under this directory. The main input is [certificate.json](certificate.json), SHA-256 `b40886c1ef707973aabb413d7156e2c649d6be4e993a25c09b83d070aada8500`.

* [A](oracle_a.py) works in $t=1/q$, propagates prefix costs and certifies signs by direct interval or homogeneous polynomial tests. It recovers the numerator from the cancellation of adjacent strips. [B](oracle_b.py) works in $q$, minimizes suffixes, verifies polynomial identities of degree at most 21 at 22 integers, and bounds the derivative of $U-aV$ by Horner arithmetic. The two implementations share no application code. [Finite A](search/finite_check.py) and `oracle_b.py --finite` (with the certificate path before the flag) independently verify every boundary coefficient and endpoint of both integer products.
* Each negative run must reject deliberately. Crashes, timeouts and silent acceptance fail the tests. R4 refers to `-I -B`, `-I -O -B` and `-I -B -W error`. The [runner](verify.py) checks parity, scans Python sources for assertion statements and floating/complex literals and rejects bytecode caches. Core numeric work uses integers and exact fractions.

| Evidence | Controls | Rejections over two checks and three modes |
|---|---:|---:|
| [Record](verification.log) | 66 | 396 |
| [Dual and continuation](ideas/verification.log) | 63 | 378 |
| [Density](neighbor317/verification.log) | 64 | 384 |
| [Non-product](nonproduct/verification.log) | 32 | 192 |
| Total | 225 | 1350 |

### Scope of Lean 4.33.1

The three projects contain 49 new audited theorems, excluding reused copies of the 23 baseline lemmas. All fresh replays returned 0. No proof placeholder, `admit` or native decision shortcut occurs in these project sources. The audits find only subsets of `propext`, `Classical.choice` and `Quot.sound`.

| Project | New theorems | Formal coverage |
|---|---:|---|
| [Record](lean/Transfer.lean) | 17 | Polynomial interval arithmetic, arbitrary legal traces, four certified lower bounds, identity (7), the pairing and endpoint argument, and the limiting implication `Peel.limit_record` from the `Counts` hypotheses. [Build](lean/build.log), [axioms](lean/axioms.log), [core replay](lean/checker.log), [transfer replay](lean/transfer_checker.log). |
| [Dual](ideas/lean/Dual311.lean) | 11 | Exact phase masses, six strict inequalities, arbitrary lists with repetitions, and an infinite continuation avoiding all six cancellations modulo every modulus above 22. [Audit and replay](ideas/lean/verify.log). |
| [Density](neighbor317/Frequent.lean) | 21 | The signed and unsigned statements, including the products, induction and eventual density estimates, conditional only on two explicit standard prime number theorem limits. [Audit](neighbor317/axioms.log), [replay](neighbor317/checker.log). |

**Formal boundary.** The new numerical endpoint is a Lean theorem under explicit hypotheses on the record ratio, legal paths, three limiting counts and averaged inequalities. Sections 2–3 prove that actual reciprocal subsets under the contrary assumption satisfy those hypotheses on paper. In particular the prime number theorem, extraction of records, and weighted shift estimate (3) were not formalized end to end. The integer convolution witnesses have two exact checks and a paper proof. Lean reaches the same endpoint by the path calculation. The geometric interpretation of the dual masses uses the paper argument in [DUAL.md](ideas/DUAL.md). No formal proof of the entire original problem or its $N/b(N)$ construction is claimed.

### Reproduction

Run from this report's directory. The two Mathlib projects pin the baseline dependency revision; run `lake exe cache get` in each before building. The dual project needs only Lean. The table and scalar generators propose source data, with the polynomial identities and inequalities checked in the kernel.

~~~sh
timeout -k 5 220 python3 -I -B -W error verify.py
timeout -k 5 120 python3 -I -B -W error ideas/verify_dual.py
timeout -k 5 180 python3 -I -B -W error neighbor317/verify.py
timeout -k 5 270 python3 -I -B -W error nonproduct/verify.py
timeout -k 5 20 python3 -I -B lean/tables.py
timeout -k 5 20 python3 -I -B lean/scalar_gen.py
timeout -k 5 1150 bash lean/replay.sh
timeout -k 5 930 bash ideas/lean/verify.sh
timeout -k 5 940 bash neighbor317/replay.sh
~~~

The [finite product notes](search/FINITE.md#discovery-and-repeatability) include the separate exact discovery commands. The main verifier also reproduces the quadratic screen and the neighbor sweep. The remaining mathematical question is how to turn the local information at many primes into a lower bound on the first nonzero, globally completable numerator, or to construct exceptionally small such numerators at every large cutoff.
