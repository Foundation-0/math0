# Erdős problem 311 — reciprocal subset sums near one

**18 December 2026 · Partial results. The original question remains open in this investigation.**

Write $V_N=\{\sum_{n\in A}1/n:A\subseteq[1,N]\cap\mathbb Z\}$, with the empty sum included. Use natural logarithms and put
\[
 \delta(N)=\min_{v\in V_N,\ v\ne1}|v-1|,\qquad
 R_N=-\frac{\log\delta(N)}{N},\qquad
 b(N)=\min\{k:|V_k|\ge N\}.
\]
The [live question](https://www.erdosproblems.com/311) asks whether $R_N$ converges to some $c\in(0,1)$. A one-sided estimate with an exponent less than one would leave both positivity and convergence to be addressed.

## Results and limits

I obtain the following two unconditional bounds, with proofs below.
\[
 \boxed{\displaystyle \liminf_{N\to\infty} R_N < 0.81272439812448,}
 \qquad
 \boxed{\displaystyle -\log\delta(N)\ \ge\ (1-o(1))\,\frac{N}{b(N)}.} \tag{1}
\]
The first proof uses a product of 376 linear factors in 15 consecutive signed record errors. It tightens the value $(\sqrt{25849}-73)/108$ in the [15-factor preprint](https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos). The second proof chooses a small positive numerator by sieving. It gives coefficient one at the scale where earlier grid arguments give an unspecified positive constant. I make no claim of priority. The preprints cited here include unreviewed work. The arguments below derive the estimates used, with the prime number theorem as the standard analytic input.

In fact, let $P_0=N/b(N)$ and define
\[
 G_N(D)=\#\{0\le a<D:\ a\in\mathbb Z,\ a/D\in V_N\}
 \quad (D\text{ a positive integer}).
\]
There exist $D$ with $\log D\sim P_0$ and $\log G_N(D)\sim\log D$. Conversely, for **any** sequence $D\to\infty$ with $\log G_N(D)\sim\log D$ we have $\log D\le(1+o(1))P_0$. The construction also gives a common step $\Delta>0$ with $-\log\Delta\sim P_0$ such that $1+j\Delta\in V_N$ for every integer $|j|\le\lfloor\exp((\log\log N)^2)\rfloor$. These grids give genuine one-target approximations. The converse needs many represented numerators and does not apply to a single minimizer.

Both $b(N)\to\infty$ and $b(N)=(\log N)^{1+o(1)}$. Thus the second inequality in (1) does not force $\liminf R_N>0$. The first does not force it to be zero. Under convergence to a positive constant, the stronger known restriction $c<0.693009$ follows from Sawin's collision argument. Section 5 proves it and quantifies a limitation of that method.

## 1. Statement, sources and exact arithmetic

I retrieved the [problem](https://www.erdosproblems.com/311), [thread](https://www.erdosproblems.com/forum/thread/311), [discussion](https://www.erdosproblems.com/forum/discuss/311) and [claims page](https://www.erdosproblems.com/forum/thread/311/proof-claims). On 18 December 2026 these pages showed eight comments, zero claims and zero expositions. The [pinned registry](https://github.com/teorth/erdosproblems/blob/18cb92a53c57916bdff8621190fd6ef642ac58e7/data/problems.yaml#L5843-L5859) says open. [PRIOR.md](PRIOR.md) records the source and repository checks, including humanfia/math, 1337isnot1337/solved-conjectures, 0thernes and Formal Conjectures. No full result was found within that scope. This cannot certify that no unindexed or unpublished result exists.

The [forum exchange](https://www.erdosproblems.com/forum/thread/311#post-110) credits Kovač for the equivalence with the original Erdős–Graham restriction excluding every subset containing a subsum of one. For completeness, process $1,2,\ldots,N$, adding $1/n$ if the new total would stay strictly below one. The residual after step one is one. At a skip the residual is at most $1/n$, and at an addition for $n\ge2$ it is at most $1/(n-1)-1/n\le1/n$. Thus an admissible sum has positive deficit at most $1/N$. Any nonzero error excluded by the older formulation has at least one extra term beyond an exact subsum, hence size at least $1/N$. The two minima coincide, including ties. A version of this greedy proof appears in the [Lean4Human discussion](https://github.com/lean4human/L4H-20261215-135457-F3E9-ErdosGrahamUnitFractionApproximationRate/issues/2).

Let $L_N=\operatorname{lcm}(1,\ldots,N)$. Put
\[
 x(A)=\sum_{n\in A}1/n-1,\qquad M_N(A)=L_Nx(A)=\sum_{n\in A}L_N/n-L_N\in\mathbb Z .
\]
Hence $\delta(N)\ge1/L_N$. We use the prime number theorem in the forms $\pi(y)\sim y/\log y$, $\vartheta(y)=\sum_{p\le y}\log p\sim y$ and $\log L_N=N+o(N)$. The last follows from the second since prime powers of exponent at least two contribute at most $\sqrt N\log N$. All prime sums below range over primes. At finitely many cutoffs comparable to $N$ these errors are uniformly $o(N)$.

If $q=p^a\le N<p^{a+1}$, $a\ge1$, the exact congruence is
\[
 M_N(A)\equiv (L_N/q)\sum_{\substack{j\le N/q\\qj\in A}} j^{-1}\pmod p. \tag{2}
\]
Indeed, terms with $q\nmid n$ vanish after scaling, $L_N/q$ is a unit, and $1\le j<p$. For $q>N/2$ we have $p\mid M_N(A)$ exactly when $q\notin A$. In particular, when $p>N/2$ is present, the numerator has the fixed nonzero residue $L_N/p$ modulo $p$. For smaller $q$ the sum itself can vanish. Formula (2) only fixes one digit. A test of the digits alone does not prove exact equality of rational sums.

## 2. A bound from fifteen successive records

The starting point is [Sawin's product](https://www.erdosproblems.com/forum/thread/311#post-7308), followed by the plateau argument of [iis:2612.00594](https://isitsolved.com/journal/2612.00594/an-unconditional-record-spacing-bound-for-erdos-problem-311) and the [15-factor bound](https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos). We work throughout with the **signed** errors, ordered by their absolute values. Write $d_t(n)$ for the analogous minimum at a fixed rational target $t$. The proof applies to $t=1$ and to any such fixed $t$, since eventually its denominator divides $L_n$ and the large primes under consideration do not divide that denominator.

### 2.1. Restricting consecutive ratios

Suppose $d_t(n)\le e^{-cn}$ for every sufficiently large $n$, with $c\ge c_0=8127/10000$. There are infinitely many strict drops, at heights $n_m$. Choose signed errors $e_m$ realizing the new minima. Put $r_m=n_{m+1}/n_m$. Constancy up to the next drop gives
\[
 0<|e_m|=d_t(n_{m+1}-1)\le \exp(-c n_{m+1}+c).
\]
In a triple set $x=e_m$, $y=e_{m-1}$, $z=e_{m-2}$ and $V=n_{m+1}$, $N=n_m$, $M=n_{m-1}$. For $N/2<p\le N$ the labels of $L_N x,L_N y$ in units of $L_N/p$ are binary. Among them and zero some pair agrees. Thus the nonzero integer $L_N^3xy(x-y)$ is divisible by every one of these primes. Its log absolute value is at least $N/2+o(N)$ and at most $3N-c(V+2N)+o(N)$. Therefore
\[
 c(V+2N)\le (5/2)N+o(N),\qquad
 \limsup r_m\le 5/(2c)-2<1.077. \tag{3}
\]
The saving comes from dividing out primes in a denominator estimate, resolving a sign-of-exponent issue in the original post.

For all sufficiently large $m$, none of $x-y-z,x-y+z,x+y-z$ can vanish. Otherwise one of the three errors is the sum of the other two, say $u+v$. By rearrangement $|z|\le|x|+|y|$, so all three are $O(e^{-cN})$. The two summands cannot both have binary label one at any prime in $(N/2,N]$ since the third would have label two. Consequently $L_N^2uv$ is a nonzero integer divisible by all those primes. This would give $2c\le3/2+o(1)$, impossible. Every two-term difference is nonzero by strict decrease of magnitudes.

Consider
\[
 [xyz(x-y)(x-z)(y-z)]^2(x-y-z)(x-y+z)(x+y-z).
\]
At $N/2<p\le N$ at least six of the 15 factors vanish modulo $p$ after scaling each by $L_N$. A binary split of $0,x,y,z$ into two pairs gives four repeated differences and two vanishing last factors. Every other split has at least three equal pairs before doubling. For $N/3<p\le N/2$, labels in units of $L_N/(2p)$ are in $\{0,1,2,3\}$. Equal pairs suffice, and if all are distinct then $1+2=3$ gives a vanishing final factor. In $(M/2,N/2]$, the labels of $0,y,z$ are binary up to scaling, giving at least two vanishing factors. By (3), $M/2>N/3$ eventually. The total log divisibility is at least $3N+N/6+(N-M)/2+o(N)$. Bounding each factor by the size of its oldest error times three gives
\[
 c_0(2V+4N+9M)\le (34/3)N+M/2+o(N). \tag{4}
\]
For $r=\liminf r_m$ take a subsequence with $r_{m-1}\to r$. Since $r_m\ge r-o(1)$, (4) implies
\[
 2c_0r^2+(4c_0-34/3)r+9c_0-1/2\le0 .
\]
The polynomial decreases on $[1,1.077]$ and is positive at $1.075$ by substitution. Thus eventually
\[
 \ell=43/40\le r_m\le u=1077/1000.
\]
All terminating decimals here and below specify rational numbers.

### 2.2. Integer exponents and local costs

Set $N_i=n_{m-i}$ for $0\le i\le14$. In row $i$ write $(X,Y,Z)=(e_{m-i},e_{m-i-1},e_{m-i-2})$. Take the product $F$ of powers of
\[
 X,\quad X-Y,\quad X-Z,\quad X-Y-Z,\quad X-Y+Z,\quad X+Y-Z
\]
using the first six entries after the row index. The last three entries $h_{i1},h_{i2},h_{i3}$ describe increments in an upper bound for the number of factors that can retain a prime in their denominator. The [raw table](explore/certificate.txt) omits the row index.

~~~text
 i    X   X-Y  X-Z  X-Y-Z X-Y+Z X+Y-Z     h1 h2 h3
 0    4    4    2     2     0     2       14  6  2
 1   10   10    6     4     2     4       30 16  4
 2   12   10    2     2     0     2       12  8  2
 3   12    6    2     2     0     2       12  6  2
 4   12   10    6     4     2     4       30 16  4
 5   16   14    6     4     2     4       30 16  4
 6   16   10    2     2     0     2       12  8  2
 7   12    6    2     2     0     2       12  6  2
 8   12   10    6     4     2     4       30 14  4
 9   13   10    3     3     1     1       15 10  1
10   10    4    0     0     0     0        0  0  0
11    7    4    2     2     0     2       14  6  2
12    7    6    3     3     1     1       15  8  1
13    6    4    0     0     0     0        0  0  0
14    3    0    0     0     0     0        0  0  0
~~~

The product has degree 376 and uses no older errors. It is nonzero by §2.1 applied at each of the finitely many shifted heights. Counting by oldest argument, the weights are
\[
 A=(4,14,28,38,24,32,46,38,24,29,36,19,11,18,15),
 \quad \log|F|\le -c\sum_{i=0}^{14}A_i n_{m+1-i}+O(1).
\]

For $N_{14}/3<p\le N_0$ the prime occurs just once in $L_{N_0}$ for large $m$. Label the errors in units of $L_{N_0}/(2p)$ after scaling. A row variable has level $\min(3,\lfloor N_i/p\rfloor)$, with respective alphabets
\[
 \{0\},\qquad \{0,2\},\qquad \{0,1,2,3\},\qquad \{*\}.
\]
A form counts if it involves a wildcard with nonzero coefficient or if its ordinary label value is nonzero. Each uncounted form has no $p$ in its reduced denominator by (2). Overcounting can only weaken the estimate.

The 45 changes of level occur in decreasing order of $N_i/j$, $1\le j\le3$. This is exactly the decreasing order of $\ell^{-i}/j$, since $u^9<2<\ell^{10}$, $u^{14}<3$ and $u^5<3/2<\ell^6$. Indeed every ratio of heights $d$ rows apart lies between $\ell^d$ and $u^d$. At each event the maximum possible count increases by the corresponding $h_{ij}$. Here is a reproducible finite calculation of that assertion. Use zero padding for the two missing variables.

~~~text
levels = [0]*15
budget = 0
for i,j in order of increasing j times (43/40)^i
    levels[i] = j
    budget += h[i,j]
    state = {(0,0): 0}
    for k from 14 down to 0
        next = empty map
        for (y,z), v in state
            for x in alphabet[levels[k]]
                gain = sum of row k weights of forms counted on (x,y,z)
                next[x,y] = max(next.get((x,y),0), v + gain)
        state = next
    check max(state.values()) == budget
~~~

For each fixed pair, all future additions use only that pair. Taking the maximum among suffixes with the same pair therefore preserves the optimum by induction. The 45 maxima are

~~~text
14 44 56 68 98 128 140 152 182 197 203 203 219 233 241
256 262 262 278 278 294 296 304 308 314 316 330 332 342 346
346 350 356 358 366 368 368 372 372 373 373 375 376 376 376
~~~

Thus the first-power cost at $p$ is at most $\sum_{i,j}h_{ij}\mathbf1_{p\le N_i/j}$. Below $N_{14}/3$ this expression equals 376 and all higher powers together cost $o(N_0)$ in log denominator. Summing by the prime number theorem gives
\[
 \log\operatorname{den}(F)\le \tfrac16\sum_i D_i n_{m-i}+o(n_m),\quad
 D_i=6h_{i1}+3h_{i2}+2h_{i3},
\]
\[
 D=(106,236,100,94,236,236,100,94,230,122,0,106,116,0,0).
\]
Since $|F|\ge1/\operatorname{den}(F)$,
\[
 6c\sum_i A_i n_{m+1-i}\le \sum_i D_i n_{m-i}+o(n_m). \tag{5}
\]

### 2.3. Passing to a single ratio without assuming geometric growth

Put $q=\limsup_m n_m^{1/m}\in[\ell,u]$, $b_m=n_m q^{-m}$. For each integer $s\ge1$ pick $m_s\ge s^2$ with $b_{m_s}\ge e^{-m_s/s}$, possible since $\limsup b_m^{1/m}=1$. Let $w_m=\exp(-2|m-m_s|/s)$ and $T_s=\sum_{m\ge m_0}w_m b_m$ for a sufficiently large fixed $m_0$. This converges for each $s$ by the root test, and is at least $e^{-m_s/s}$ for large $s$. Every fixed initial segment is $o(T_s)$ because its weights are $O(e^{-2m_s/s})$. Thus summing an $o(n_m)$ term against $q^{-m}w_m$ gives $o(T_s)$, by first cutting off a fixed initial segment. For fixed integer $a$, the ratio $w_{m-a}/w_m$ lies between $e^{-2|a|/s}$ and $e^{2|a|/s}$. Changing variables, the initial boundary terms being negligible, gives
\[
 T_s^{-1}\sum_{m\ge m_0}w_m q^{-m}n_{m+a}\longrightarrow q^a.
\]
Apply this to (3) and (5). Necessarily
\[
 c\le\min\{B(q),C(q)\},\quad B(q)=\frac5{2(q+2)},\qquad
 C(q)=\frac{\sum_i D_i q^{14-i}}{6\sum_i A_i q^{15-i}} .
\]
$B$ decreases and $C$ increases. For the latter, the sign of the derivative is the sign of
$\sum_{i,j}(j-i-1)D_i A_j q^{28-i-j}$.
Replacing $q$ by $\ell$ in positive terms and $u$ in negative terms gives a lower bound greater than 791814 by integer arithmetic. Substitution gives $C-B<0$ at $q_-=1.07607351984172$ and $C-B>0$ at $q_+=1.07607351984173$. Hence there is a unique crossing $q_*$, and
\[
 \liminf_n -\log d_t(n)/n\le B(q_*)< B(q_-)<0.81272439812448 .
\]
Indeed $B(q_*)>c_0$, and a larger lower limit would give the initial hypothesis with $c>B(q_*)$. The two exact checks of the rational estimates are described in §6.

The argument also gives a bounded interval statement. For each fixed $c>B(q_*)$ there is $H(c)>1$ such that every sufficiently large $[X,H(c)X]$ contains an integer $n$ with $d_t(n)>e^{-cn}$, uniformly for targets with denominator dividing $L_{\lfloor X/10\rfloor}$. Otherwise take integers $X_j\to\infty$ with the opposite inequality throughout $[X_j,jX_j]$ and targets $t_j$ as specified. Integer left endpoints suffice by increasing $H$ slightly. List $X_j$ as an initial height, all subsequent strict drops and the artificial endpoint $jX_j+1$. The LCM bound gives $c(n_{i+1}-1)\le\log L_{n_i}$ at each true height including the initial one. Thus the number of heights tends to infinity, and dividing the heights by $X_j$ permits a diagonal subsequence converging coordinatewise to a positive nondecreasing sequence starting at one. For every fixed triple, the same estimates (3) and (4) pass to the limit with zero remainder. The target has no denominator prime above $X_j/10$, all finite triples used strict records, and the pair bound ensures $M>2N/3$ before applying (4). The limiting ratios eventually lie strictly between $\ell,u$ by the same argument. For each fixed sufficiently late window the original ratios are then in this interval for all large $j$. Its primes above $N_{14}/3$ exceed $X_j/10$, so (5) also passes to the limit with zero remainder. Applying the weighted summation to this limiting sequence gives the same contradiction. No convergence of the original record ratios was assumed.

## 3. Constructing sums on both sides of one

[Tang's note](https://github.com/QuanyuTang/erdos-problem-311-note/blob/main/On_Erd%C5%91s_Problem_311_v2.pdf) gives the upper bound on the gap displayed on the problem page. A sharper starting point is [Chen's recursive counting and modular coverage preprint](https://hexagonmath.org/pdf/2611.01291v1), especially §§2–4 and 10. [Allen's variant](https://hexagonmath.org/pdf/2612.02249v1) uses a rectangular family of denominators for Fourier decay. The [moving-target preprint, §4](https://isitsolved.com/journal/2612.00599/optimal-multiplicity-for-every-attainable-moving-target) explicitly discusses the implication of full local coverage for a grid with $\log D\gg N/b(N)$. I give the details needed here because the use of **almost** complete local coverage with a variable numerator affects the leading coefficient.

### 3.1. Counting distinct values

Write $s(k)=\log|V_k|$, $s(0)=0$. A new denominator at most doubles the count, so $0\le d_j=s(j)-s(j-1)\le\log2$. Distinct subsets of the primes up to $k$ have distinct sums, by clearing their product and reducing modulo each prime. Thus $s(k)\ge\pi(k)\log2$.

We need $s(k)=o(k)$ and $s(\lfloor tk\rfloor)/s(k)\to t$ for each fixed $t>0$. The following proof is a form of the recursive argument in Chen's preprint. Let $v=\lfloor(\log k)/4\rfloor$ and separate every prime $p>k/v$ up to $k$. The multiples of different such primes are disjoint for large $k$. A block of multiples of $p$ gives the values $V_{\lfloor k/p\rfloor}/p$. After multiplying a total by $L_k$ and reducing modulo $p$, its block value before division by $p$ is recoverable. Indeed $L_v$ is a unit modulo $p$ and $L_v\sum_{a\le v}1/a<p$ for large $k$ by the prime number theorem. Each possible cofactor sum therefore reduces injectively. The other denominators have LCM of log size $O(k/\log k)$ by summing primes up to $k/v$ and higher powers up to $k$. Their sums lie between zero and $1+\log k$, so they contribute at most $O(k/\log k)$ to log cardinality. Taking their empty subset gives the opposite bound. Thus
\[
 \begin{aligned}
 s(k)&=\sum_{k/v<p\le k}s(\lfloor k/p\rfloor)+O(k/\log k)\\
 &=\sum_{j\le v}d_j\,\pi(k/j)-s(v)\pi(k/v)+O(k/\log k)\\
 &=(1+o(1))\frac{k}{\log k}F(v)+O(k/\log k),\qquad F(v)=\sum_{j\le v}d_j/j .
 \end{aligned}
\]
Here $\pi(k/j)\sim k/(j\log k)$ uniformly for $j\le v$ and $s(v)\le v\log2$. Partial summation gives $F(v)=s(v)/v+\sum_{j<v}s(j)/(j(j+1))$, which tends to infinity by the prime lower bound. Also $F(v)=O(\log v)$. Replacing $k$ by $\lfloor tk\rfloor$ changes $v$ by $O_t(1)$, proving the asserted ratio. In particular $s(k)=O(k\log\log k/\log k)$.

In the remainder of §3 and in §4 set
\[
 L=\log N,\quad \lambda=\log L,\quad b=b(N),\quad
 K=\lceil(1+\epsilon)b\rceil,\quad P=N/K
\]
for fixed $0<\epsilon<1$. From the last paragraph and the lower bound by prime subsets,
\[
 L\le s(b)\le L+\log2,\qquad
 L\lambda/\log\lambda\ll b\ll L\lambda,\qquad
 s(K)=(1+\epsilon+o(1))L . \tag{6}
\]
For the size bounds one can first use $L/\log2\le b$ and $b=O(L\log L)$ from the prime lower bound, then $\log b\sim\lambda$ in the upper estimate for $s(b)$. Monotonicity handles all integer roundings in the ratio limit.

### 3.2. A near-coverage lemma at almost every prime

For all but $o(P/\log P)$ primes $P/\lambda<p\le P$, the reduction of $V_K$ modulo $p$ misses at most $p e^{-3\lambda^2}$ residues. Every denominator up to $K$ is invertible in this range. We give a proof with two disjoint sets of denominators.

**A reserved set for Fourier decay.** Use
\[
 \mathcal R=\{ra:\ r\text{ prime},\ 10L\le r\le20L,\ 1\le a\le U=\lceil10\log\lambda\rceil\}.
\]
The products are distinct, $\max\mathcal R\le20LU=o(b)$, and $|\mathcal R|=O(L\log\lambda/\lambda)=o(L)$. For each prime $p$ tested and $1\le h<p$, define
\[
 E(p,h)=\sum_{n\in\mathcal R}\left\|\frac{h n^{-1}\bmod p}{p}\right\|^2
\]
where the norm is distance to the nearest integer. We count pairs with $E(p,h)\le\lambda^2$. Drop rows $r$ whose contribution exceeds $\lambda^4/L$. At most $L/\lambda^2$ rows are dropped out of $(10+o(1))L/\lambda$. In any remaining row the centered representatives $v_{ra}\equiv h(ra)^{-1}\pmod p$ have $|v_{ra}|\le p\lambda^2/\sqrt L$. The integers $a v_{ra}$ are equal, since they are congruent and each has absolute value less than $p/2$. Their common value $v_r=v_{r1}$ is divisible by $W=L_U$, where $\log W=(10+o(1))\log\lambda$. Hence
\[
 k_r=(r v_r-h)/p\in\mathbb Z,\qquad
 |k_r|\le 21\sqrt L\,\lambda^2,\qquad k_r\equiv-hp^{-1}\pmod W .
\]

Record a common class modulo $W$, a set of $J_0=\lceil2L/\lambda\rceil$ surviving rows (choose the first such rows), and their $k_r$ in increasing order of $r$. Two pairs with the same record satisfy $r\mid hp'-h'p$ for every selected $r$. The product of these rows exceeds $N^2$ because $\log(10L)>\lambda$. The determinant has absolute value below $N^2$, so is zero. Reducedness of $h/p,h'/p'$ gives identical pairs.

There are at most $2^{O(L/\lambda)}$ row sets. Since $W\ge\lambda^9$ eventually, there are at most $1+42\sqrt L\,\lambda^2/W=O(\sqrt L/\lambda^7)$ options per integer for a given class. The log number of records is bounded by
\[
 O(\log\lambda)+O(L/\lambda)
 +\lceil2L/\lambda\rceil(\lambda/2-7\log\lambda+O(1))
 \le L-10L\log\lambda/\lambda
\]
for large $N$. The number of primes with any bad frequency is therefore $o(P/\log P)$, using $\log(P/\log P)=L-O(\lambda)$.

**The remaining denominators.** Let $\mathcal V$ be the set of distinct rational sums from $[1,K]\setminus\mathcal R$. The decomposition of each full sum gives $|\mathcal V|\ge|V_K|2^{-|\mathcal R|}\ge N$ eventually by (6). Choose $Z$ uniformly from $\mathcal V$, with one representing subset fixed for each value. For the additive character $e_p(y)=\exp(2\pi i y/p)$ write $\phi_p(h)=\mathbb E e_p(hZ)$ after reduction. For an independent copy $Z'$,
\[
 \sum_{h\bmod p}|\phi_p(h)|^2=p\,\Pr(Z\equiv Z'\pmod p)
\]
by summing a geometric series. The contribution of $Z=Z'$ to the sum over tested primes is at most $P^2/N$. Otherwise $L_K(Z-Z')$ is a nonzero integer of log absolute value $O(K)$, divisible by at most $O(K/L)$ tested primes, as $\log(P/\lambda)\sim L$. Thus
\[
 \sum_{P/\lambda<p\le P}\sum_{h\bmod p}|\phi_p(h)|^2
 \ll P^2/N+PK/L\ll P\lambda .
\]
Discarding primes with inner sum exceeding $e^{\lambda^2}$ costs $o(P/\log P)$ more primes.

**Combining the two sets.** Independently of $Z$, take each reciprocal in $\mathcal R$ with probability $1/2$. Its sum has Fourier transform of modulus
$\prod_{n\in\mathcal R}|\cos(\pi (hn^{-1}\bmod p)/p)|\le e^{-2E(p,h)}$.
The inequality follows from $|\sin\pi t|\ge2\|t\|$ and $1-x\le e^{-x}$. At every retained prime the squared Fourier mass at nonzero frequencies of the combined sum is at most $e^{-4\lambda^2}e^{\lambda^2}=e^{-3\lambda^2}$. If its distribution is $\mu$, the same geometric series identity gives
\[
 p\sum_{a\bmod p}|\mu(a)-1/p|^2\le e^{-3\lambda^2}.
\]
Each missing residue contributes $1/p$ on the left. The two denominator sets are disjoint, so the support is contained in the reduction of $V_K$. This proves near-coverage.

### 3.3. A small numerator avoiding all bad classes

Let $\mathcal P$ be the retained primes and $D=\prod_{p\in\mathcal P}p$. The prime number theorem and the exceptional count give $\log D=(1+o(1))P$. Put $J=\lfloor e^{\lambda^2}\rfloor$, so $J<P/\lambda$ eventually. For $p\in\mathcal P$ forbid the classes of $m$ for which
\[
 j m (D/p)^{-1}\notin V_K\bmod p
 \quad\text{for at least one integer }1\le |j|\le J . \tag{7}
\]
Each of these multipliers is a unit. The forbidden proportions $\alpha_p$ satisfy
$\alpha_p\le2J e^{-3\lambda^2}\le2e^{-2\lambda^2}$. We will find an allowed integer in **every** interval of $M=\exp(o(P))$ consecutive integers. This avoids a requirement of complete coverage even at a single prime.

Let $T=\sum_p\alpha_p=o(P/\log P)$, summing over $\mathcal P$, and let $r$ be the least odd integer at least $12(T+1)$. Take $M=\lceil P^{4r}\rceil$, so $\log M=o(P)$. For each set of $i$ primes the number in a given such interval satisfying all their forbidden conditions differs from $M\prod\alpha_p$ for those primes by at most $P^i$. This follows by counting classes modulo their product via the Chinese remainder theorem. Truncate inclusion-exclusion through $r$ to bound the allowed count from below. Indeed an integer in exactly $k>0$ forbidden sets contributes zero for $k\le r$ and $-\binom{k-1}{r}$ for $k>r$, whereas an allowed integer contributes one. The total absolute counting error is at most $(r+1)P^{2r}$.

For independent classes the truncated main proportion is at least
\[
 \prod_{p\in\mathcal P}(1-\alpha_p)-\frac{T^{r+1}}{(r+1)!}
 \ge e^{-2T}-(e/12)^{r+1}>\tfrac12 e^{-2T}.
\]
The first inequality follows by the even truncation one term farther and the elementary symmetric sum bound obtained by expanding $T^{r+1}$. The second uses $\alpha_p\le1/2$ and $n!\ge(n/e)^n$. Since $(r+1)P^{2r}=o(M e^{-2T})$, the count is positive. This holds also for $r>|\mathcal P|$, interpreting missing terms as zero.

### 3.4. Lifting the congruences to exact sums

For an allowed $m$ and $1\le|j|\le J$, put $w=1+jm/D$. At each $p\in\mathcal P$ choose $I_p\subseteq[1,K]$ realizing (7)'s desired residue. Form
\[
 S=\sum_{p\in\mathcal P}\ \sum_{a\in I_p}\frac1{pa}.
\]
These denominators are at most $PK=N$, with no duplication because $p>K$ and the $p$-blocks are disjoint. Multiplying $w-S$ by $DL_K$ gives an integer divisible by each $p\mid D$, so $L_K(w-S)$ is integral. Uniformly,
\[
 0\le S\le (1+\log K)\frac{\lambda}{P}\pi(P)=O(\lambda^2/L)=o(1). \tag{8}
\]
Take first an allowed $1\le m\le M$. Then $0<|jm|/D\le JM/D=e^{-(1+o(1))P}<1/N$. At least one chosen block is nonempty since otherwise $D\mid jm$, impossible. Thus $S\ge1/N$ and $1/2<w-S<1$ for **both** signs.

Here is a direct dyadic completion, following [Chen, Lemma 10.1](https://hexagonmath.org/pdf/2611.01291v1#page=20). For $R=w-S$ with $1/4\le R<1$ and $L_K R$ integral, let $B$ be a power of two in $[K,2K)$, and let $d$ run over the maximal powers of odd primes in $L_K$. Choose $v_d\in[0,d)$ integral congruent to $d B^2 R$ modulo $d$, a rational residue with denominator coprime to $d$. Then
\[
 R'=R-\sum_d\frac{v_d}{dB^2}
\]
has denominator dividing $B^2$. Indeed, multiplying by $B^2\prod_d d$ and reducing modulo each $d$ cancels its entire odd prime power. The subtracted sum is below $K/B^2=o(1)$. Each $v_d$ has a binary expansion giving distinct reciprocal denominators $dB^2/2^a$ for the set bits $2^a<B$. They are disjoint across different $d$ by their odd parts. Finally $0<R'<1$ has a finite binary expansion using powers of two through $B^2$. All completion denominators are at most $KB^2<4K^3<P/\lambda$ for large $N$, disjoint from the initial blocks. This proves $w\in V_N$.

Consequently $\Delta=m/D$ gives the stated progression at this fixed $\epsilon$, with $-\log\Delta\sim P$. In addition, take $j=-1$ and vary $m$ in $[D/4,D/2]$. Then $1/2\le w\le3/4$, and (8) gives $1/4<w-S<1$. Taking one allowed numerator in each disjoint length-$M$ interval gives $G_N(D)\ge D/(4M)-2$ and hence $\log G_N(D)\sim\log D$.

Since $P/P_0\to 1/(1+\epsilon)$, letting $\epsilon\downarrow0$ proves the second bound of (1). For the simultaneous existence statements one can take $\epsilon=1/k$ for successively larger fixed $k\ge2$, passing to the next value only beyond increasing cutoffs where all the relative errors above are at most $1/k$. This gives sequences with $\log D\sim-\log\Delta\sim P_0$.

## 4. A matching converse for grids with many represented points

Suppose $D\to\infty$ and $\log G_N(D)=(1-o(1))\log D$. Replacing $D$ by $\gcd(D,L_N)$ preserves $G_N(D)$, since any represented fraction in $[0,1)$ has reduced denominator dividing both integers. The new log denominator is between $\log G_N(D)$ and $\log D$, so it suffices to treat $D\mid L_N$.

Fix $\epsilon>0$. For a prime $p\mid D$ above $(1+\epsilon)P_0$, we have $p>\sqrt N$ eventually. A represented $a/D$ requires
\[
 a\equiv (D/p)\sum_{pj\in A}1/j\pmod p .
\]
This follows by multiplying the equality by $p$ and reducing in rationals whose denominators are units at $p$. At most $\exp(s(\lfloor N/p\rfloor))$ classes are possible. By (6) and the ratio limit of §3.1,
\[
 s(\lfloor N/p\rfloor)\le\big(1/(1+\epsilon)+o(1)\big)L,\qquad
 \log p\ge(1-o(1))L .
\]
Hence each such prime allows at most $p^{1-\eta}$ classes, for some fixed $\eta>0$ depending only on $\epsilon$. These prime components have exponent one in $D$. By the Chinese remainder theorem
\[
 \log G_N(D)\le \log D-\eta\!\!\sum_{\substack{p\mid D\\p>(1+\epsilon)P_0}}\log p .
\]
The sum is $o(\log D)$. The remaining primes and higher powers cost at most $\vartheta((1+\epsilon)P_0)+\sqrt N\log N=(1+\epsilon+o(1))P_0$. Absorb the error and let $\epsilon\downarrow0$. This establishes the converse. It is possible for a very sparse set of numerators to include an exceptionally small one, which is the reason this conclusion does not settle the minimum.

## 5. What the other approaches can certify

### 5.1. A necessary condition on a positive limit

Here is [Sawin's conditional bound](https://www.erdosproblems.com/forum/thread/311#post-7311) in a deterministic form. Put $C_j=|V_j|$. If $R_N\to c>0$, then
\[
 c\le 1-\sum_{j\ge1}\frac{1}{j(j+1)C_j}. \tag{9}
\]
Fix $0<\alpha<1$, an integer $k\ge2$ and $J\ge1$. Choose $k$ different fixed proportions in $[1-\alpha,1]$ and take signed minimizers at the corresponding floored proportions of $N$. Their absolute values are distinct for large $N$ because their normalized negative logarithms divided by $N$ have distinct limits. Each pairwise difference is at most $2\exp(-c(1-\alpha)N+o(N))$ in magnitude.

At a prime in $(N/(j+1),N/j]$, $j\le J$, at most $C_j$ cofactor labels occur after scaling by $L_N$ and dividing by the common unit $L_N/p$ modulo $p$. Among $k$ labels at least $(k^2/C_j-k)/2$ pairs agree by Cauchy–Schwarz applied to the class counts. Each agreement contributes a prime divisor to the corresponding nonzero scaled difference. Multiplying all pairwise differences, using the prime number theorem and letting $N\to\infty$ gives
\[
 c(1-\alpha)\le 1-\sum_{j=1}^J\frac{k/C_j-1}{(k-1)j(j+1)} .
\]
Now let $k\to\infty$, then $J\to\infty$, then $\alpha\downarrow0$. In fact the proof also works with $c$ the positive lower limit if the successive record-height ratios tend to one, by taking $k$ recent records. The first twelve counts, obtained by $V_0=\{0\}$ and $V_j=V_{j-1}\cup(V_{j-1}+1/j)$, are
\[
 2,4,8,16,32,52,104,208,416,832,1664,1856.
\]
They already give $c<0.693009$. This conditional conclusion and (1) concern different hypotheses.

### 5.2. A limitation on polynomial products of the leading residues

Consider fixed nonzero homogeneous polynomials over the rationals in $k$ scaled errors at a common cutoff. Fix a positive degree $d$ and such a polynomial $P$ of degree $d$. Clear fixed coefficient denominators. If a label vector $a\in V_j^k$ is a zero of multiplicity $m$, evaluation on the scaled errors is divisible by $p^m$ for $N/(j+1)<p\le N/j$ once $N$ is large for fixed $j$. Indeed the vector is congruent to $(L_N/p)a$ modulo $p$. Homogeneity preserves the multiplicity under this scaling, and every term of its expansion at this point has degree at least $m$ in the increments, which are all divisible by $p$. Rational coefficients arising from $a$ have denominators prime to $p$.

The multiplicity version of the polynomial grid bound is
\[
 \frac{1}{|S|^k}\sum_{a\in S^k}\operatorname{mult}_a(P)\le d/|S|
\]
for any nonempty finite $S\subset\mathbb Q$. Multiplicity is the degree of the first nonzero term in the expansion at the point, zero at a nonroot. For one variable this follows by factoring the roots. In more variables write the polynomial in the last variable with leading coefficient $B$ and last degree $r$. For each prefix $a$ take a coefficient of total prefix order $\operatorname{mult}_a(B)$ in the expansion about $a$ that retains the leading term. The resulting univariate polynomial has degree $r$. At each last coordinate $b$ the original multiplicity is at most that prefix order plus this univariate multiplicity at $b$. Sum over $b$ and apply induction to $\deg B\le d-r$. This proves the inequality.

Thus a bound requiring a uniform multiplicity for **every** possible label vector at each prime cannot guarantee a saving per degree above the sum in (9). The leftover primes at or below $N/(J+1)$ can save at most $1/(J+1)$ on the normalized scale if counted once per degree. Letting $J$ grow removes this tail. This is sharp for that restricted calculation in the limit of many variables by the pair product in §5.1. It is not an upper bound on the true valuations of a specially chosen error vector.

There is a related obstacle to adapting linear forms after seeing leading residues. For fixed $k,J$ distribute the primes of each of the first $J$ layers among all $C_j^k$ rational patterns by always putting the next weight $\log p$ into a least-loaded class. The class weights differ by at most $\log N$ by induction. These labels can be assigned independently across these primes since their denominator blocks are disjoint for large $N$. No near-one condition has been imposed. Every nonzero linear form annihilates at most $C_j^{k-1}$ rational patterns, by fixing all coordinates but one with nonzero coefficient. Even for integer coefficients of size $\exp(o(N))$ chosen after the assignment, nonzero evaluations on the finitely many fixed patterns have, after clearing denominators, total log prime-divisor weight $o(N)$ per form. So the same obstruction applies to savings from the first digit in this relaxation. A successful proof with this approach would need additional information, such as correlations forced by small real errors or higher digits.

### 5.3. Pigeonholes and lattices

At a cutoff $N$ the exact problem is to minimize $|\sum_n (L_N/n)u_n-L_N|$ over $u_n\in\{0,1\}$ excluding zero error. The count in §3.1 bounds the number of distinct attainable values by $\exp(o(N))$. It gives a spacing for some pair by sorting the values in $[0,1+\log N]$. The difference then has coefficients in $\{-1,0,1\}$, as in [problem 317](https://www.erdosproblems.com/317). The terms with negative sign need not have reciprocal sum one. Likewise a counting argument for almost all real targets cannot be applied at the specified target.

To see exactly what a short-vector search would give, consider the integer lattice generated by the vectors
\[
 (2\mathbf e_n,B L_N/n)\quad(1\le n\le N),\qquad
 (\mathbf1,B L_N)
\]
with $B$ a positive integer. Comparing binary sums of the first vectors to the last one gives first coordinates $\pm1$ and last coordinate $B M_N(A)$. The lattice alone allows other coefficients, the target multiplicity need not be one, and exact representations give zero in the last coordinate. An LLL length guarantee by itself neither enforces the constraints nor excludes all better solutions. The exact CRT search in §6 retains these conditions. For a further scale check, at $k$ errors one can impose local linear annihilation modulo primes of product $Q$ on an integer coefficient vector. Pigeonholing the $(H+1)^k$ vectors in $[0,H]^k$ yields a nonzero vector in $[-H,H]^k$ if $(H+1)^k>Q$. The resulting combination of the errors may be identically zero. Even to rule that out by dominance for geometrically separated absolute errors requires ratios beating the coefficient scale. With $\log Q\sim N$ this argument budgets about $N/k$ in log coefficient size, while evenly spaced samples in a window of length $\alpha N$ under a hypothetical rate $c$ have adjacent log separations $c\alpha N/(k-1)+o(N)$ for fixed $k$. This does not supply dominance in a short window. Other lattice methods could still work.

The [exact LLL experiment](lattice.py) excludes denominator one and primes in $(N/2,N]$. It replaces $L_N$ by the LCM $D$ of the remaining denominators, uses $B=1$, and inserts one extra coordinate just before the last to track the coefficient of the target generator. It reduces the basis with Lovász parameter $3/4$, checks the final Gram–Schmidt data, and tests signed sums of up to three distinct reduced rows. After normalizing the target coefficient to $-1$ by a sign change, it retains first coordinates in $\{-1,1\}$ and tests the last coordinate exactly. A separate meet-in-the-middle calculation finds the optimum among the allowed sets.

At $N=24$ the search found $A=\{3,6,7,9,14,15,16,22\}$ giving $1+1/55440$. No smaller nonzero error is possible under these restrictions since $D=55440$. At $N=26,28,30$ the row search found only exact hits among valid subsets. The restricted minima had positive numerator magnitudes $20,28,28$ on denominators $3603600,10810800,10810800$, respectively. This [trace](lattice.log) illustrates why a negative short-vector search cannot certify the minimum. The asymptotic construction in §3 also avoids all primes above $N/2$, since every prime factor in its denominators is at most $\max(P,4K^3)<N/2$ eventually.

## 6. Verification and reproduction

The finite input is [certificate.json](certificate.json). The entry for the rational benchmark is $2031811/2500000=0.8127244$. The tighter endpoint in (1) is also checked. All algorithms used to verify the claims operate on integers or exact rational numbers. The initial search for weights used numerical linear programming to suggest candidates. Its numerical output is not used as evidence of optimality or correctness. The [discovery note](explore/CERT.md) records the search and the exact table.

* [Oracle A](oracle_a.py) partitions denominators into disjoint blocks of multiples of maximal powers $q>\sqrt N$, with a leftover set. It computes all block sums of the integer weights and buckets them modulo the underlying prime by (2). It sieves possible signed numerators up to the claimed bound by CRT, tries both signs in increasing absolute value, and requires exact completion from the leftover subset sums. This proves the first nonzero gap at each height $1,\ldots,32$. For the product calculation it recurses from row 14 back to row 0 with a wildcard flag. It bounds the derivative and brackets the crossing by rational comparisons.
* [Oracle B](oracle_b.py) computes exact residuals for the first 16 denominators, then adds the other subset sums incrementally and searches nearest distinct values on the integer scale $32!$. It evaluates the record product by a forward dynamic program with two trailing zero labels and independent powers of ten in place of wildcards. They force any form involving them to be nonzero. For each endpoint $a$ it verifies positivity of
  \[
  f(q)=a\sum A_i q^{15-i}-\sum(D_i/6)q^{14-i}
  \]
  on $[\ell,U_a]$, $U_a=5/(2a)-2$, by checking that every coefficient of $(1+t)^{15} f((\ell+tU_a)/(1+t))$ is positive. This covers the full closed interval, including the limit as $t\to\infty$ via the leading coefficient. Thus even the maximum of $\min(B,C)$ on $[\ell,u]$ is strictly below $a$, by continuity and $B(q)<a$ for $q>U_a$. Neither oracle imports the other, the generator or a shared mathematical module.
* The four entries under “lifts” have $(K,|\mathcal P|,m)=(4,6,1),(6,10,4),(8,11,16),(11,15,6)$. Each includes the primes and actual denominators. Both checks verify the cofactor conditions, distinctness, height constraints and exact equality $1-m/D$. A clears a common denominator and uses integer block products. B subtracts reduced fractions and tests modular inverses. The examples illustrate the arithmetic of the construction. They do not test a prime number theorem asymptotic.
* The [test runner](verify.py) uses the same external inputs for both programs. It requires exit 0 and the expected success output on valid data, then an explicit rejection with exit 1 on each bad input. A crash or timeout fails the suite. The [log](verification.log) records all 46 distinct mutations and checks the separate LLL trace in each mode. Both programs passed in all three required interpreter modes, for 276 negative runs. The source scan detects Python assertion statements and floating or complex literals. No Python bytecode cache was created.
* The [Lean module](lean/Gap311.lean) formalizes 23 finite results, among them the LCM bound, the prime-power divisibility test, weighted linear-form spacing, the three-factor product and equality of the two threshold predicates for the Erdős–Graham formulation. [Build](lean/build.log), [fresh replay](lean/checker.log) and [axiom audit](lean/axioms.log) returned 0. There are no proof placeholders and only the standard three axioms appear. See the [Lean notes](lean/README.md) for the pinned dependencies. The 376-factor table, limiting arguments, Fourier estimates and sieve are paper proofs, with the specified arithmetic checks. Lean has not verified those asymptotic theorems or the full conjecture.

From this report's directory, the following commands regenerate the finite data, run the checks and replay Lean.

~~~sh
timeout -k 5 60 python3 -I -B make_certificate.py
timeout -k 5 180 python3 -I -B -W error verify.py
timeout -k 5 930 bash lean/verify.sh
~~~

## 7. Outstanding question

A disproof would follow from a zero lower limit of $R_N$, or from genuinely different subsequential limits. The product argument proves a positive constant upper bound on the lower limit. The sieve constructs small gaps but yields a normalized rate guarantee tending to zero. Neither establishes that a positive limit exists or rules out every such limit. The missing information concerns the location of the very first allowed nonzero numerator, beyond what its allowed residue counts and the estimates for many numerators control.
