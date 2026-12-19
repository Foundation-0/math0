# Non-local constraints on double jumps

Notation follows the [README](README.md). $F(N)$ is the largest Sidon subset of $[1,N]$; $a+a$ is allowed, so for integer sets a repeated unordered sum with repetitions is the same as a repeated positive difference. A span of $L$ occupies $L+1$ sites. Throughout, $R(t)=\lfloor5t/2\rfloor+\lfloor t/10^8\rfloor+1$. Modular parameters $(M,t)$ are $(q^2+q+1,q+1)$ for Singer, $(q^2-1,q)$ for Bose–Chowla and $(p(p-1),p-1)$ for Ruzsa sets.

None of the statements below proves eventual $F(N+3)\le F(N)+1$ or produces infinitely many exceptions at a fixed $k$. They use complete rulers, all cyclic cuts or the whole sequence of record times, which is exactly the information the [endpoint-window method](ENDPOINT.md#barrier-why-k--3-is-out-of-reach-of-local-methods) cannot see.

[MathLab, §4, Theorem 4.3 and Proposition 4.5](https://hexagonmath.org/pdf/2612.01079v1#page=21) improve on $3/2$ for the largest **one-step** gap of a perfect difference set, with a related finite-rank saturation argument and a transfer from Altman–Chase. The argument in §1 treats the **two-step** gap of an arbitrary modular Sidon set; adjoining a positive gap to a one-step bound gives no extra term of order $t$, so the two layers are packed jointly here, with explicit errors and an integer semicircle count on seven points. The [Singer formalization](https://arxiv.org/abs/2605.03274) already uses distinct one-step cyclic gaps to cut the circle.

## 1. The cyclic theorem

### Rotation and the elementary comparison

Take increasing representatives $a_0,\ldots,a_{t-1}$ and extend periodically by $a_{i+t}=a_i+M$. Write
$$
g_d(i)=a_{i+d}-a_i,\quad A_d=\{g_d(i):0\le i<t\},\quad H_d=\max_i g_d(i).
$$
For $1\le d<t$, all $t(t-1)$ directed gaps across these layers are distinct. A coincidence modulo $M$ gives equal nonzero ordered differences, so modular Sidonicity identifies both endpoints. Each layer has sum $dM$, since each elementary step appears $d$ times.

Cutting out the open arc of length $H_d$ leaves $t-d+1$ marks on $M-H_d+1$ sites. Conversely any arc containing that many marks contains that many consecutive marks. Removing the two outside margins gives a complementary gap of at most $H_d$. Thus the minimum width is exactly $M-H_d+1$. In particular
$$
2tH_d\ge 2dM+t(t-1),\qquad
 2t(M-N)<2dM+t(t-1)\ \Longrightarrow\ t+1\le F(N)+d .
$$
The first inequality compares $A_d$ with the largest $t$ integers at most $H_d$. See [Cyclic.lean](lean/Cyclic.lean), especially `of_gap`, `turning_bound`, `volume`. The use of cut representatives is valid because every integer equality is a modular equality and the points retained have distinct residues.

For $d=2$ and $M\sim t^2$, this gives the coefficient $5/2$. We next prove
$$
H_2>R(t)\qquad(t\ge 10^9).
$$

### The cost of a nearly packed second layer

Suppose $H_2\le R=R(t)$. Put $b=\lfloor t/10^8\rfloor+1$, $L=R+1$, and
$$
I_d=[\,\lfloor t/2\rfloor+b+1+(d-1)t,\ \lfloor t/2\rfloor+b+dt\,]\cap\mathbb Z .
$$
These adjacent blocks each have $t$ sites, and $I_2$ ends at $R$. Both $A_1,A_2$ lie below $L$. Directed difference counting gives $t^2\le M+t$. Comparing $2M$ to the sum of the largest $t$ integers at most $R$ yields $|M-t^2|\le bt$. Thus for $1\le d\le6$ the first moments of $A_d$ and $I_d$ differ by at most $10bt$. Indeed the midpoint of $I_d$ differs from $dt$ by at most $2b$.

Here is the exact deficit identity used in [Deficit.lean](lean/Deficit.lean). For $S\subset[0,R]$ of size $s$, set $C=R+1-s$. Then
$$
2\sum_{x\in S}x+2\sum_{x\in S}(C-x)_+
 +2\sum_{0\le x\le R,\ x\notin S}(x-C)_++s^2=(2R+1)s .
$$
Subtract the actual sum from the sum on $[C,R]$ to see the identity. For $S=A_1\cup A_2$, every missing value in $[t,R]$ costs at least $t/3$. For $S=A_2$, each present value below $t$ costs at least $t/3$. Using sums $3M,2M$ respectively, the two deficits before doubling are at most $(2b+4)t$ and $(b+3)t$. Thus each count is at most $100b$, deliberately rounded up.

For $3\le d\le6$, at most $200b$ entries of $A_d$ are below $L$. Each such entry at least $t$ occupies a hole in the first two layers. Each smaller one starts at an index where $g_2(i)<t$. The latter assignment is injective. This is the reason to control *both* deficits.

### Transferring to a test function

For a finite set $S$ write $m(S)=\sum_{x\in S}x$ and $f[S]=\sum_{x\in S} f(x)$. For every integer-valued 6-Lipschitz $f$ we claim
$$
|f[A_d]-f[I_d]|\le136000bt,\qquad 1\le d\le6. \tag{1}
$$
The underlying comparison in [Transport.lean](lean/Transport.lean) is elementary. For equal-size $S,T$ with $y\le p$ for all $y\in T\setminus S$,
$$
|f[S]-f[T]|\le6(m(S)-m(T))+
                   12p\,\#\{x\in S\setminus T:x<p\}.
$$
Cancel common elements and subtract $f(p)$ from every remaining summand. For the exceptional $x<p$, replacing $6(x-p)$ by $6|x-p|$ costs at most $12p$.

For the top $t$ sites and the top $2t$ sites ending at $R$, take $S$ to be the ideal interval, $T$ the corresponding actual layer or union, and $p$ its ideal left endpoint. The error is at most $120bt$ for each comparison. Subtracting gives the first layer.

For a union of $j$ consecutive layers starting at layer 3, $1\le j\le4$, take $S$ actual, $T=[L,L+jt)$, $p=L+jt\le7t$. The error is at most
$$
6\cdot40bt + 12\cdot7t\cdot800b\le68000bt .
$$
Subtract consecutive prefix comparisons to get (1). The formal induction is `Transport.series` and its application is `Exclusion.compare`.

### Seven points contradict six nearly packed layers

On the integer circle of circumference $4t$ put
$$
\rho(z)=\min_{m\in\mathbb Z}|z-4tm|,\qquad f_d(x)=\rho(6(x-dt)).
$$
Each $f_d$ is 6-Lipschitz. For the centered benchmark,
$$
6\sum_{i=0}^{t-1}\rho\big(3(2i+1-t)\big)\ge7t^2-9 .
$$
To see this, put $c_i=3(t-1-2i)_+-2(t-3-6i)_+$. The summand is $c_i+c_{t-1-i}$. With $u=\lfloor t/2\rfloor$ and $v=\lfloor(t+2)/6\rfloor$, summing $c_i$ gives $3u(t-u)-2v(t-3v)$. Use $u(t-u)\ge(t^2-1)/4$ and $v(t-3v)\le t^2/12$. The actual midpoint displacement of $I_d$ costs at most $12bt$ in the sum. Applying (1) and rounding the loss up gives
$$
6f_d[A_d]\ge7t^2-9-10^6bt . \tag{2}
$$

For **any seven** integer points on the circle of circumference $4t$, the sum of the 21 unordered circular distances is at most $24t$. Use the $2t$ semicircle cuts with integer offsets $0,\ldots,2t-1$, counting repeated partitions with multiplicity. A pair at distance $s$ is separated exactly $s$ times, and a partition separates at most $3\cdot4=12$ pairs.

Apply this to the points $6(a_{i+j}-jt)$ for $0\le j\le6$ modulo $4t$ and sum over the $t$ starts $i$. For each lag $d$ there are $7-d$ pairs, and each pair position runs through a complete cyclic layer. Hence
$$
\sum_{d=1}^{6}(7-d) f_d[A_d]\le24t^2.
$$
By (2), $21(7t^2-9-10^6bt)\le144t^2$. This is impossible since $21\cdot10^6 b\le t$ for $t\ge10^9$. This proves the asserted two-step gap theorem. The constants were chosen for a simple exact proof.

See [Phase.lean](lean/Phase.lean) for the integer sums and cuts, [Blocks.lean](lean/Blocks.lean) for the seven-point aggregation, and [Exclusion.lean](lean/Exclusion.lean) for `large_two` and `cyclic_exclusion`. The kernel checks the finite inequalities including all floors. In particular $H_2> (5/2+10^{-8})t$, by integrality.

## 2. Consequences for arbitrary integer witnesses

Let $A\subset[1,N+k]$ be Sidon with $t\ge F(N)+2$. Nothing in this section assumes that $A$ originally came from a finite field.

### Forced sums of two positive differences

For $M\ge N+k$, if $M\notin D^+(A)+D^+(A)$, translating by $-1$ and reducing modulo $M$ produces a modular Sidon set of the same size. Indeed, two unequal ordinary pair sums congruent modulo $M$ must differ by exactly $M$. If $x+y=u+v+M$, then $x>u$ and $y>v$, since each individual difference is less than $M$. The two positive differences would sum to $M$.

Thus `Exclusion.forced_interval` gives
$$
[N+k,N+R(t)]\subset D^+(A)+D^+(A)\quad(t\ge10^9). \tag{3}
$$
There is a separate **deletion-resistant** conclusion `Exclusion.robust_interval`. For $t\ge3$ and every $r\in A$, set $S=A\setminus\{r\}$. Then
$$
[N+k,N+\lfloor(3t-8)/2\rfloor]\subset D^+(S)+D^+(S).
$$
Indeed, a missing $M$ would give $s=t-1$ modular marks. Their first gaps satisfy $2sH_1\ge2M+s(s-1)$, where $M\ge s^2-s$. Since $2(M-N)\le3s-5$, one could fit all $s>F(N)$ marks. Empty intervals impose no condition.

### Arbitrary translations of a subset

The following is [Surgery.lean](lean/Surgery.lean). Again delete any one mark and call the survivors $S$. Color an arbitrary subset $P\subset S$ and move each colored point by $+h$. **Exactly** the following obstruction prevents a Sidon embedding of the same cardinality. There are $x,y,u,v\in S$, $x\in P,\ y\notin P$, with either

* $y+v=x+u+h$ and $u,v$ of the same color, or
* $y+v=x+u+2h$ and $u\in P,\ v\notin P$.

Compare the counts of colored terms in two equal image sums. Equal counts would give an original equality. Unequal counts give the two displayed alternatives after reordering the terms. An identification of individual marks is detected by doubling them. Conversely either alternative gives an image collision of distinct source pairs. This proves `block_iff`. Every choice fitting in $N$ consecutive positions must be obstructed.

**A directed path for each deletion.** Draw an edge $x\to y$ if $y+v=x+u+h$ or $x+u+2h$ for some $u,v\in S$ with $\{x,u\}\cap\{y,v\}=\varnothing$. Repeated summands on the same side are allowed. For every $k\le w\le h$ there is a directed path from some $a\le w$ to some $b$ with $b+h>N+w$, using only the surviving marks. When $h\le N$ the path has positive length.

Indeed, take $P$ to be everything reachable from the first group, including the group itself. If it misses the target group, moving $P$ fits in $[w+1,w+N]$. The obstruction then yields an edge leaving $P$. If the equality has a canceled term, the remaining two marks, one colored and one uncolored, differ by $h$. Doubling this pair gives a disjoint-support edge. This contradicts reachability.

For $k=3,\ h=w=3,\ N\ge3$, combine this with the endpoint pattern of [Theorem 4](ENDPOINT.md#theorem-4-structure-of-k--3-violations), oriented as $\{1,2,N+1,N+3\}$ in the two end windows. Even after erasing any one mark there must be a path from the surviving left pair to the surviving right pair, using offsets $3$ or $6$ in the pair sums. The path need not be monotone in the original mark positions.

**A whole interval for each cut.** If $g>k$, $c+g\le N+k$ and $(c,c+g)\cap A=\varnothing$, take $P=S\cap[1,c]$. Every shift $k\le h<N+g$ fits the survivors into $N$ sites, as seen by taking the window start to be $1+\max(k,c+h-N)$. For
$$
h\in[k,g-1]\ \cup\ [N+k,N+g-1]
$$
the second obstruction is impossible. Both cross differences would be at least $g$ and at most $N+k-1$, with average $h$. Thus **each** such $h$ is $y-x+v-u$, where $x\le c,\ y\ge c+g$ and $u,v$ are on the same side. This holds after every deletion. The formal statements are `bad_path`, `gap_block` and `bad_gap`.

### A finite limit of the entire two-part translation method

At $N=112,\ k=3$, the following 13 marks have the required end pattern.
$$
A=\{1,2,13,19,22,45,49,59,84,100,108,113,115\}.
$$
**After any one deletion, no translation of any subset of the survivors gives 12 distinct Sidon marks in 112 sites.** This includes translations which reorder the marks. A common translation of the result is free. Moving a subset by $-h$ is equivalent to moving its complement by $h$. For $h\ge227$ any moved and unmoved marks have distance at least $227-114=113$. A constant move leaves the diameter unchanged, at least 112 after any one deletion. This reduces the check to $0\le h\le226$.

The certificate [Rigid.lean](lean/Rigid.lean) uses kernel reduction to check the original ruler, a competing ruler, and the Boolean search over those 227 shifts. Here is the interpretation of the computation. Interleave the original extremes. At each mark, branch over erasing it if the deletion remains available, placing it unchanged, or adding $h$. Require a deletion at the leaf. The state keeps masks for already placed coordinates $x$, reflected coordinates $350-x$, and their positive pairwise distances. At placement $y$, right-shift the first mask by $y$ and the second by $350-y$. No reflection underflows since $y\le341$. The resulting masks give the distances to marks on the right and left. An intersection detects a duplicate mark or a midpoint. An intersection with the stored distance mask detects reuse. A bit of index at least 112 violates the span restriction. All rejections persist under extension. Thus the recursion visits exactly the admissible branches. The initial and shorter ruler checks disable deletion and use shift zero. Lean verifies the finite evaluations, with this encoding argument supplied here.

The input was selected by a [difference search](translation/prospect.cpp). The [independent C++](translation/block.cpp) and [Python](translation/moves.py) searches respectively fix the deletion before checking distances and incorporate it inside a sumset search. Both found zero successful triples $(r,h,P)$ on the positive shift range. For comparison the [known rulers](https://en.wikipedia.org/wiki/Golomb_ruler#Known_optimal_Golomb_rulers) of sizes 8, 10 and 11 in [test.txt](translation/test.txt) gave 23, 1 and 5 successes. See [the repeated runs](logs/translation.txt).

The [competing set](https://en.wikipedia.org/wiki/Golomb_ruler#Known_optimal_Golomb_rulers) $\{1,3,6,26,38,44,60,71,86,90,99,100,107\}$ already gives $F(112)\ge13$. This rules out using the first ruler as a witness of a double jump. The example shows precisely where a universal deletion-and-translation argument fails. It leaves room for exploiting minimal span or a sufficiently-large-size hypothesis.

## 3. Record counting at the square-root scale

Write $\Delta(n)=F(n+w(n))-F(n)$, with $w(n)$ any nonnegative integer width. Set $T=\sum_{U<n\le X}\Delta(n)$ and $E=\#\{U<n\le X:\Delta(n)\ge2\}$. If $0\le U\le X$ and throughout this interval
$$
w(n)\le K,\qquad b\,w(n)\le aF(n)+D
$$
for nonnegative integer parameters, write $p=F(U), q=F(X+K)$. Then
$$
4bE\le 2bT\le (q-p)\left(a(q+p-1)+2D\right). \tag{4}
$$
Count a crossing of rank $j$ whenever $F(n)\le j<F(n+w(n))$. For each $p\le j<q$, if the first crossing is at $m$, all crossing starts are in $[m,m+w(m))$. Indeed a start at least $m+w(m)$ already has $F>j$. Thus $b$ times the number of crossings is at most $aj+D$. Sum over $j$ to prove (4). For constant $k$ this gives $2E\le k(F(X+k)-F(U))$. Its purpose here is the adaptive estimate, especially for nonmonotone widths.

For $w(n)=\lfloor\varepsilon\sqrt n\rfloor$ we can also count from below. The case $\varepsilon=0$ is immediate. If $j<F(X)$, take the first $m\ge1$ with $F(m+w(m))>j$. Minimality gives $F(m-1+w(m-1))\le j$, using $F(0)=w(0)=0$. Consequently all starts in
$$
[m,m+w(m-1))
$$
cross $j$. They are at most $X$, since $F(X)>j$. This argument allows an empty interval. For fixed $0<\alpha<\varepsilon<\beta$, the classical $F(n)\sim\sqrt n$ gives
$$
\alpha F(n+w(n))\le w(n-1)+O(1),\qquad
 w(n)\le\beta F(n)+O(1).
$$
The first inequality gives at least $\alpha j-O(1)$ crossings for $j<F(X)$. The upper count gives at most $\beta j+O(1)$ for $j<F(X+w(X))$. Both upper rank limits are asymptotic to $\sqrt X$. Sum, divide by $X$, and squeeze to obtain the mean $\varepsilon/2$.

Every double jump contributes at least two to the gain. Monotonicity permits any widths eventually bounded by $\varepsilon\sqrt n$ in the upper density conclusion. For $o(\sqrt n)$ widths let $\varepsilon$ decrease to zero. See [Density.lean](lean/Density.lean), `adaptive`, `mean` and `upper_density`. These are unconditional mathematical consequences of the classical asymptotic, which the Lean file takes as a hypothesis for the last two. The rank argument itself uses very little specific to Sidon sets. It gives no finiteness result at fixed width.

## 4. Counterexample search and what the shift test certifies

For a fixed cyclic input $D$, unit $u$ modulo $M$, and $0\le j<t$, write $W_j(u)$ for the least window width in **sites** that fits $t-j$ residues of $uD$ after translation. Let $W_j^*=\min_u W_j(u)$. Suppose a cut fits all $t$ marks in $N+k$ sites. Then
$$
W_0(u)\le N+k,\qquad F(N)<t-1\ \Longrightarrow\ N<W_1^* .
$$
Consequently a necessary condition is $W_0(u)-W_1^*<k$. Using $W_1(u)$ instead only tests rotations of one dilation. Even passing the stronger test does not bound $F(N)$ from above. For a cut retaining $t-j$ marks with $0\le j\le t-2$, use $W_j(u), W_{j+1}^*$ instead. In particular one must distinguish a gain furnished by a specific construction from the full maximum.

### Concrete false positives at k = 3

* In $\mathbb Z/24$, take $D=\{1,3,4,8,17\}$ from Bose–Chowla. For $u=7$ the shortest full and four-mark widths are 12 and 10. The full cut $\{0,2,7,10,11\}$ has the exact endpoint pattern, but at $N=9$ all its rotations miss the four-mark target. Switching to $u=1$ gives $\{0,2,3,7\}$ among the representatives, in only eight sites. In fact $F(9)=4$.
* For the Singer set $\{0,1,5,11\}\bmod13$, use $u=2$. The analogous widths are 7 and 5. At $N=4$ this cut fails to supply three marks by rotation alone. With multiplier 1 three marks fit in four positions.

[OrbitExamples.lean](lean/OrbitExamples.lean) checks the ordered-difference and full-rotation count calculations for both examples by kernel reduction. Coordinates in this section are zero-based and may be translated by one.

### Exact scan

[make_inputs.py](cyclic/make_inputs.py) generates all three families for prime bases through 31, omitting sizes below three. For Singer and Bose it tests for a full nonzero cycle of multiplication by $x$ in a degree 3 or 2 quotient over $\mathbb F_p$. This witnesses a field with primitive $x$, since every nonzero vector is a power of an invertible element. Singer selects projective exponents with zero quadratic coefficient. Bose selects powers with linear coefficient one. Ruzsa selects $i\equiv g^i\bmod p$ with $g$ primitive modulo $p$. [construction.txt](cyclic/construction.txt) records the polynomials and roots. The oracles ingest [sets.txt](cyclic/sets.txt) as untrusted numerical instances and independently check modular Sidonicity. Neither needs a finite-field theorem to certify the widths.

Some rows from [the full output](logs/cyclic.txt) follow. Each ordered pair in the last two columns gives counts of units for $k=3,4$ respectively.

| Input | $M$ | $t$ | Units | $W_0^*,W_1^*$ | $W_0(u)-W_1(u)<k$ | $W_0(u)-W_1^*<k$ |
|---|---:|---:|---:|---:|---:|---:|
| Singer 3 | 13 | 4 | 12 | 7, 4 | 6, 6 | 0, 6 |
| Bose 5 | 24 | 5 | 8 | 12, 8 | 4, 4 | 0, 0 |
| Singer 19 | 381 | 20 | 252 | 284, 247 | 0, 6 | 0, 0 |
| Bose 19 | 360 | 19 | 96 | 258, 236 | 0, 4 | 0, 0 |
| Singer 31 | 993 | 32 | 660 | 785, 748 | 0, 0 | 0, 0 |
| Bose 31 | 960 | 31 | 256 | 766, 721 | 0, 0 | 0, 0 |
| Ruzsa 31 | 930 | 30 | 240 | 738, 704 | 0, 0 | 0, 0 |

The full row order is family ID, $M,t,\varphi(M)$, $W_0(1),W_1(1)$, $W_0^*,W_1^*$, the four counts, then the sum and maximum across units of the weighted phase score from §1 (zero placeholders below seven marks), minimum $H_2$ across units and the corresponding slack $2tH_2-4M-t(t-1)$. The scan counts affine parameter pairs with multiplicity. It is finite and does not cover arbitrary fields or arbitrary integer rulers.

## 5. What still blocks resolution

For $k=3$, the endpoint pattern allows a gain of two. For any large witness $A$, the sumset $D^+(A)+D^+(A)$ must contain the full interval in (3). A shorter interval must persist after every deletion, and every fitting two-part displacement must fail. We could not derive a contradiction from these requirements. Pair sums have enough potential differences to cover intervals of order $t$. A modular reduction preserving Sidonicity anywhere in (3) would finish that case for the particular ruler, but ordinary Sidonicity gives no such reduction.

Conversely a Singer, Bose or Ruzsa cut near $q^2$ in the exclusion range always has a competing cut retaining the requisite number of marks. Outside that range, a long isolated gap can let the full set fit well before the universal threshold. To obtain a counterexample one would still need an upper bound on **all** integer competitors at the shorter length. The scan gives no such bound along an infinite sequence.

The mean and density estimates leave room for infinitely many isolated exceptions. The missing step is still divergence of the successive minimal-span gaps, or a bounded subsequence of them. No fixed $k\ge3$ is settled by this report.

