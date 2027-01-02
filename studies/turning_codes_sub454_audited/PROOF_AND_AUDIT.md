# Turning codes of spanning paths — audited proof and repair report

## Released statements (audited and repaired)

This report releases only the repaired statements below, together with the standalone exact-arithmetic verifier `verify_turning_codes_sub454.py` shipped in this directory.

| Claim | Repaired statement | Where proved |
|---|---|---|
| A3 | Every planar general-position set, every $n\ge3$: directed all-left and all-right frequency at least $n!(50/227)^n(n+1)^{-19000}$. The uniform counting argument is supplied below; the proof yields the stronger exponent $17{,}615\le19{,}000$. | §2 |
| B3 | Six-scalar reconstruction at eight points, both eight-point-window identities for every $n\ge8$, the stated universal divisibilities, and the eight-point comparison. The independent census strengthens $8/33$ to the sharp $92/63$ in the scaled comparison. | §3 |
| C3 | All convex $n$-gons obey the tangent-product run law. The first-flip degree-four truncation is negative on convex sets for $n\ge8$. The obstruction applies to specified truncation and absolute-tail arguments; any general impossibility claim about proof techniques is withdrawn. | §4 |

These statements combine mathematical proofs with independently checked finite certificates. The Python programs do not formalize the analytic or combinatorial proofs. No claim about publication priority, the status of any repository, or a record among all other work is certified.

## 1. Object being counted

[Antić, Elashmawi, Glišić, Saghafian, Tkadlec and Wenk, v1, §1.1](https://arxiv.org/pdf/2612.11185v1#page=4) take $S\subset\mathbb R^2$, no three collinear, and count all $n!$ orderings. The first vertex is free. Path edges may cross. The sign of $\det(p_{i+1}-p_i,p_{i+2}-p_i)$ gives $L=+1$ or $R=-1$. Write $f_S(w)$ for the number of such permutations having the specified $n-2$ signs. Reversal reverses the word and swaps letters, so the two constant-word frequencies agree. A simple path here visits each vertex once. A plane path would additionally forbid crossings.

[Theorem 1.4](https://arxiv.org/pdf/2612.11185v1#page=8) gives the **lower** bound $n!/(6+o(1))^n$ for $L^{n-2}$. A3 improves an **upper** bound on the asymptotic denominator base, equivalently on $\limsup_n\sup_{|S|=n}(n!/f_S(L^{n-2}))^{1/n}$. It says nothing new about the number of distinct words, the upper bound on individual frequencies in Theorem 1.3, a prescribed starting point, or a shorter code on a spanning path. In fact every word occurs by Lemma 1.2. [Section 4](https://arxiv.org/pdf/2612.11185v1#page=14) distinguishes least frequency of one zigzag (4.1) from strict maximality of both constant words for $n\ge5$ (4.2).

The point $O$ below is an auxiliary geometric centre. Requiring every successive triangle to contain a specified $O$ restricts the paths. Using additional positive triples keeps the same target frequency. Numerically $227^3=11697083<108\cdot 50^3=13500000$, and $227^4=2655237841<648\cdot50^4$. This beats both comparison constants in the question. The factor $(n+1)^{19000/n}\to1$ accounts for the asymptotic notation. The ratio $300/227$ compares exponential rates only.

### What the fixed-centre example establishes

Place $m$ generic, tightly clustered points in each of angular bins $0,2,4,7,9,11$ of a cyclic twelve-bin antipodal fan. Label them $U,A,B,C,D,U$, merging the extremes. A repeated cluster cannot surround $O$ with a third point because its opposite bin is empty. Two distinct occupied bins have no antipodal tie. Testing the three forward gaps, each less than a half-turn, gives exactly the rotations of $UAC,UBC,UBD,ABD,ACD$ for positive enclosing triples. Either realization of $U$ works.

Partition a linear word into $2m$ successive disjoint triples. There are $2m$ copies of $U$ and at most one per triple. With one $U$ per block there is room for at most one of $A,D$, so their combined population forces exactly one. Blocks are rotations of $UAC,UBD$. Checking the two windows across a block boundary gives the chains
$$
 UAC\longrightarrow UBD\longrightarrow ACU\longrightarrow BDU,\qquad
 DUB\longrightarrow CUA
$$
with self-loops everywhere and no other edges. Without the middle transition of the first chain there are three words. With it, the positive lengths of the $UBD,ACU$ runs can each be $1,\ldots,m$, and the outer lengths are forced. Thus exactly $(m^2+3)(2m)!(m!)^4$ directed paths qualify. Taking the $6m$-th root of the factorial ratio gives $6/2^{1/3}$. This is an obstruction for a prescribed balanced centre and this enclosing-triangle restriction. It gives neither a lower bound on the unrestricted denominator base nor optimality over choices of centre. The verifier also checks the transfer count through $m=32$.

## 2. A3 — complete proof with the missing estimates

### 2.1 Geometry and all boundary cases

Use the large construction for $n\ge11574$ only. Around each point take a disjoint disk of equal tiny radius. No line meets three disks since the finitely many nondegenerate triangles have positive minimum width. Apply [Ceder's six-partition theorem, Theorem 3](https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf#page=3) to their union, with each disk of unit mass. The three concurrent lines spoil at most six disks, so every open sector contains at least $n/6-6$ unspoiled centres. See also [Bukh's partition proof](https://www.borisbukh.org/buckbuck.html) and [v1, Appendix A](https://arxiv.org/pdf/2612.11185v1#page=17). Perturb the concurrence and directions within the open conditions on those centres. Avoid all input points on lines, all point-pair lines through $O$, and directions parallel to point-pair differences. There are finitely many forbidden incidences. This preserves all required populations and removes angular and same-side distance ties.

Number sectors counterclockwise from $S_0$. Select $m=\lfloor n/6\rfloor-8$ points in each, $N=6m$, retaining at least two reserves per sector and $48\le n-N\le53$. For each opposite pair, order its combined $2m$ rays modulo $\pi$ inside the same angular interval and split between ranks $m,m+1$. Write $p_j$ for the late-half fraction of $S_j$. Then $p_{j+3}=1-p_j$. With $x=p_0,y=1-p_1,z=p_2$, cyclic shifts by two in either direction give the two cyclic coordinate permutations, a half-turn complements all three, and reflection $j\mapsto5-j$ swaps early/late and gives $(z,y,x)$. Reverse each reflected path on pulling back to restore $L$. These operations generate all permutations and simultaneous complementation. Sort, complement if the median exceeds $1/2$, and sort again. This covers the entire closed $F_y$, including ties. A grid of 729 sampled trials alone would not do so.

Bins $2j,2j+1$ denote early, late. Three cyclic forward bin gaps in $\{2,3,4,5\}$ put each consecutive pair strictly less than $\pi$ apart. The three cross products about $O$ are positive and sum to the turn determinant. This proves strict enclosure and positivity regardless of radii. After duplicating bins 7 and 8 there are 60 such cycles.

Let the two bounding rays of $S_0$ be $\theta_0,\theta_1$. Sending $\theta_1+\pi,\theta_0$ to the positive $X,Y$ axes preserves orientation. $X$ is a positive multiple of distance to $\ell_0$ on $S_3,S_4$. A point $u\in S_3$ is in quadrant IV, $v\in S_4$ in I. For $w\in S_0$ in II and $X_v\ge X_u$, the determinant is
$$
 (X_v-X_u)(Y_w-Y_u)+(Y_v-Y_u)(X_u-X_w)>0.
$$
For $w\in S_1\cup S_2$ in III and $X_u\ge X_v$ it is
$$
 (X_u-X_v)(Y_v-Y_w)+(Y_v-Y_u)(X_v-X_w)>0.
$$
Even equality of the distances works. Reversing the needed order can give $-14300$ on $(-150,-100),(-1,-2),(300,100)$. The triple $(-15,-10),(-10,-200),(50,10)$ turns left with $O=0$ outside.

The unsplit populations of 7,8 are $(1-x)m\ge(1-y)m\ge m/2$. Take the nearest $(1-y)m$ of their union. Let $r$ be the fraction of this selection from 7. Keep the near parts as 7,8 and label the far parts 12,13 respectively. The extra cycles are $(7,13,0/1)$ and $(12,8,2/3/4/5)$. They need no enclosure hypothesis. The normalized population vector is
$$
 b=\tfrac16(1-x,x,y,1-y,1-z,z,x,h,1-y-h,y,z,1-z,1-x-h,h),
 \qquad h=r(1-y).
$$
It is nonnegative of sum one even at empty bins. The independent tests cover 8,280 integer relabelings and 537 general-position samples, including every integer rank regime for $m\le6$, integral circles, near-boundary rays, large radial disparities, clustered points and a determinant-one shear of size $10^{40}$. All 607,120 enclosing and 64,916 extra test triples passed.

### 2.2 What the continuous certificate bounds

For cycle $c=(a,b,d)$, put weight $w_c$ on each of its three rotated transitions $(a,b)\to(b,d)$. States $e$ are ordered bucket pairs. Let $f_e=\sum_{c\ni e}w_c$, using directed pairs, and $b_i=\sum_{c\ni i}w_c$ for buckets. Thus $\sum w_c=1/3$, $\sum f_e=1$. There are 72 possible states and 198 distinct transitions. With $H(b)=-\sum b_i\log b_i$ and natural logs the target is
$$
 J=H(b)+G(w),\qquad
 G(w)=3\sum_c w_c\log w_c-\sum_e f_e\log f_e
     =\sum_e\sum_{c\ni e}w_c\log(w_c/f_e).
$$
All zero terms and zero rows have value zero by continuity. The sign matters. The number of words contributes $-G$ to log frequency per core point.

Take $z=y+(1-y)t$, $0\le t\le1$, possible since $1-y\ge1/2$. The triangle with vertices $(0,0),(0,1/2),(1/2,1/2)$ is tiled by joining all three edge midpoints. Cross the four closed triangles with the whole $t$-interval and either closed half of the $r$-interval. Each prism has twelve corner coefficients $\mu$, products of a barycentric coordinate and two affine interval weights. They are nonnegative of sum one. The independent checker transcribes only the 36 integer data rows in dense form and regenerates their columns geometrically. The 1,083 nonzero entries are positive integers, each row totals 160, and all 504 bucket marginals equal $480b_i$. Interpolate rows divided by 480. Both $w$ and $b$ are separately affine in the triangular variable, $t$, and $r$. Thus all marginal identities hold everywhere, including shared faces. No assumption of joint convexity of $J$ in four variables is required.

For each state, log-sum gives convexity of $\sum a_i\log(a_i/\sum a_i)$ on the nonnegative orthant. Equivalently its interior quadratic form is $\sum h_i^2/a_i-(\sum h_i)^2/\sum a_i\ge0$. Extend to the boundary continuously. Hence $G$ at the mixture is at most the same mixture of corner values. For $g(s)=-s\log s$, all corner values on $[a,b']$ lie above its chord. Their weighted mean is at least that chord at the mean argument. Its maximum defect is at most
$$
 \min\{(b'-a)^2/(8a),\, b'/e\}.
$$
Use the first term only if $a>0$, from $|g''|\le1/a$ and the quadratic interpolation remainder. The second follows by comparison with the lower chord from zero, where the defect is $s\log(b'/s)$. Constant intervals cost zero. Applying this to each marginal and using the **same mixture** for $G$ bounds $J$ by the largest corner $J$ plus the sum of defects. Separate affinity gives exactly this interpolation on any subtriangle times two subintervals. In particular no coordinatewise substitution or inference from a grid of samples is involved.

For common denominator $Q$, integer bucket, cycle and state numerators $B_i,C_c,F_e$, the corner numerator for $QJ$ is
$$
 Q\log Q-\sum B_i\log B_i+3\sum C_c\log C_c-\sum F_e\log F_e .
$$
The certificate uses upper logs on positive terms, lower logs on negative terms, then subtracts a lower target. Its atanh argument is $\le1/3$ and successive squared powers have ratio $\le1/9$. The retained log-series tails are safe, the latter even charging the last retained power again at denominator 43. The partial exponential series underestimates $e$ and gives the correct reciprocal upper bound. The reduced denominators in the corner cache divide the parent scale exactly. Ceiling a negative bound toward $+\infty$ is correct.

The independent checker uses 92 fractional bits, reducing to $1\le s\le2$ and summing $(1-1/s)^j/j$ for $1\le j\le100$. At each step the power-rounding error is less than two units by contraction, and the term error is less than three. The omitted tail is at most $2^{-100}/101$. Adding 301 units encloses each reduced log. It checks exact mass interpolation and agreement at shared corners. Bisection replaces either endpoint of an edge by its midpoint in the two children, or bisects an interval. These are closed covers meeting on the common face. Each root has $1/8$ of parameter volume, and child volume is checked at every depth. The volume sums supplement the geometric cover proof.

| Root triangle (certificate numbering) | Leaves, lower half of $r$ | Leaves, upper half |
|---|---:|---:|
| 0,3,5 | 147 | 419 |
| 3,1,4 | 1,579 | 1,839 |
| 5,4,2 | 193 | 372 |
| 3,4,5 | 228 | 510 |

All 5,287 leaves close by depth 20. There are 7,756 root-labelled cache keys but **6,321 distinct parameter points**. The independent worst upper bound for $J-\log(227/50)$ is
$$
 \frac{-10683167781905633695716}{2^{92}}
 \le \frac{-155460550955}{2^{56}}\le -0.000002157 .
$$
This is a bound on the maximum, with no claim of locating the optimizer. A 400-box cap hit by an earlier draft run is inconclusive. The independent power comparison
$(5Q)^Q\prod C_c^{3C_c}>22^Q\prod B_i^{B_i}\prod F_e^{F_e}$
omitting zeros proves failure at six knots, including $(1,1,2)$, **for these weights**. This leaves other constructions at 4.40 open.

### 2.3 Flooring, the seam and the actual path

Let $A_{jc}$ be the integer rows, $D=480$. Floor entire blocks $M_j=\lfloor N\mu_j/D\rfloor$, and use $\sum_jM_jA_{jc}$ copies per rotation. Relative to the ideal $Nw_c$ every count only decreases. The number of unused core points is
$$
 L=N-D\sum_jM_j<12D=5760.
$$
State balance holds exactly because every added cycle is closed. The number $k_i$ of occurrences of bucket $i$ is at most $Nb_i$, including if the latter is zero. For $n\ge11574$, $N\ge24D$, so some $M_j\ge2$. This works with no lower bound on individual positive masses. Tiny contributions can all disappear except the largest block.

Each directed transition lies on a directed triangle, so weak components equal strongly connected components (SCCs). The certificate construction merges overlapping knot components correctly. Independently flooding the directed pair graph for every one of the $8(2^{12}-1)=32760$ support choices gives 227 distinct supports, 32,759 one-component cases and just the singleton $\{(0,1,2)\}$ with two components. This enumeration includes impossible subsets and therefore covers every flooring pattern.

In a single component, choose a triangle $(a,b,c)$ from a maximally repeated knot with successive coarse sector gaps 2 and 3 in either order. All 36 knots have such an enclosing rotation. Remove one whole triangle, one copy of each rotation. Every affected multiplicity remains positive. Use **any** Euler circuit of the residual graph rooted at $(a,b)$, outputting the first bucket of each departing pair, then append $a,b,c$. Cyclically, this restores exactly the removed transitions. Linearly the word starts $a,b$ and ends $b,c$. These occurrences of the same bucket need distinct points. A raw tour cut arbitrarily lacks this endpoint guarantee. For example $(0,4,8)$ at knot $(0,0,0)$ has both outer sectors even, unsuitable for this two-pool attachment.

In the exceptional support the two lists of cycles per block, up to rotation, are
$$
 ((0,5,7):24,(0,5,13):32,(7,13,0):24),\quad
 ((3,5,10):24,(3,7,10):32,(3,13,10):24).
$$
Open the first at $(13,0,5)$ and the second at $(10,3,7)$. Both removed triangles have multiplicity $32M$, $M\ge2$. No degree imbalance or loss of support occurs. Concatenate the linear words. The only new windows are $(0,5,10)$ and $(5,10,3)$, with fine gaps $(5,5,2)$ and $(5,5,2)$ respectively. The outer sector gaps are 2 and the outside sectors 4 and 3 have opposite parity. **This joins two paths. It does not produce one balanced SCC.** The argument depends solely on surviving support, even off the exact corner point.

Fix the $k_i$ actual points in each bucket in advance. All bijections to its occurrences work since every permitted triple is valid for arbitrary representatives. Put all other points, including reserves, into pools by sector parity. In each pool every triple from its three different sectors surrounds $O$. The hull must have vertices in all three, since any two of these sectors lie in an open half-plane through $O$. Around an interior point hull order equals angular order. Thus each cyclic sector-to-next-sector hull edge exists. For first core sector $s$, end the prefix with a CCW hull edge from $s-4$ to $s-2$. For last sector $d$, begin the suffix with one from $d+2$ to $d+4$, indices modulo 6. The pools are distinct. Extend the suffix by deleting the previous point and taking the next CCW supporting edge at the current hull vertex. The prior supporting line leaves every candidate on its left. Construct the prefix backwards with clockwise edges, then reverse. This exhausts each pool.

The four junction windows have cyclic sector gaps $(2,2,2)$ or a permutation of $(2,3,1)$. In the latter the gap 3 is exactly the already certified core pair with fine gap at most 5. Every gap is strictly below $\pi$ in angle. This proves strict turns through both joins. No arbitrary open trail is assumed to work. Fixed pool lengths and, if needed, fixed component lengths allow decoding the labelled core, its bucket words, and the residual rooted state walks from adjacent letters after restoring cyclic wraparound. Thus parallel-edge labels and cyclic starting points are never counted as extra permutations.

### 2.4 Uniform finite-$n$ bound without a Stirling remainder

This is the main implication missing from the earlier draft. The inequality $36D+1200<19000$ alone bounds no counting error. The following argument proves a slightly stronger exponent with elementary inequalities.

Let $T^*$ be the ideal transition counts, and $T'$ the integer counts **after** opening one or two triangles. Thus $T^*\ge T'$ entrywise with removed mass $h=L+3s$, $s=1$ or 2. For a matrix $T$ define
$$
 E(T)=\sum_e d_e\log d_e-\sum_{e,u}T_{eu}\log T_{eu},\qquad d_e=\sum_u T_{eu}.
$$
This is total mass times conditional entropy. $E(T^*)=-NG(w)$. For the mixture $T^*=T'+\Delta$, revealing the binary component indicator before the successor costs at most its binary entropy. The removed part has at most 14 possible next letters per state. Therefore, with $H_2$ in nats,
$$
 E(T^*)\le E(T')+h\log14+NH_2(h/N)
 \le E(T')+h(\log14+\log(N/h)+1)
 \le E(T')+2h\log(n+1).
$$
Use $h\ge1,\ e<3,\ 42<n+1$. Zero rows are harmless. In particular this avoids differentiating at a vanishing weight.

For each residual SCC fix an in-arborescence toward the specified root. At each nonroot order the multiset of successors with the tree successor last. At least $1/d_e$ of all multiset orders qualify. At the root use any order. Following the lists consumes all arcs. Balance forces the first stop to be at the root. If some outgoing arc remains, unused arcs form a balanced graph and the unused last exits propagate along the tree to the supposedly exhausted root, a contradiction. Different lists are reconstructed from the walk. This proves the rooted count directly, with no convention-dependent BEST multiplier.

For row counts $t_j$ of sum $d>0$ and support size $q$, the multinomial coefficient is at least $\exp(dH(t/d))/(d+1)^q$. Under probabilities $t_j/d$ the given type is a mode, since moving a surplus to a deficit increases the probability, and there are at most $(d+1)^q$ types. Multiplying and allowing one last-exit factor per state gives at least $\exp E(T')/(n+1)^{198+72}$ rooted word choices, simultaneously over both components.

Put $B_i=Nb_i$. For the fixed used sets the number of assignments is
$$
 \prod k_i!\ \ge\ \frac{\prod B_i!}{(n+1)^L}
 \ \ge\ \frac{N!\exp(-NH(b))}{(n+1)^L}
 \ \ge\ \frac{n!\exp(-NH(b))}{(n+1)^{L+53}}.
$$
The middle inequality is the multinomial theorem at probabilities $b_i$. Combining these independent choices and the injection above gives
$$
 f_S(L^{n-2})\ge n!\exp(-NJ)(n+1)^{-(L+53+2h+198+72)}
 \ge n!(50/227)^n(n+1)^{-17615}.
$$
Indeed $3L+53+12+198+72\le36D+335=17615$ and $N\le n$. This implies the advertised $K=19000$. For $3\le n<11574$, $n!\le n^n<(n+1)^{19000}$, and hull peeling alone supplies a path. This includes $n=3$ and every size at which the displayed core size would be nonpositive. No Stirling constant, divisibility of $n$, or positive lower bound on a bucket fraction is required.

### 2.5 Executable claims and counterexamples

An earlier generator ensured uniqueness, but its general-position claim is **false**. Flatten the 14 buckets then the six reserves, in insertion order before any pops. Each row below is a minimal three-point collinearity witness with zero determinant.

| Seed | Zero-based indices | Points |
|---|---|---|
| 101 | 1069,1174,1209 | `(-33879,-23929), (-32063,-21799), (-27523,-16474)` |
| 103 | 765,1636,1728 | `(-15134,59578), (-108706,-80780), (-110380,-83291)` |
| 104, prime | 87,4799,5371 | `(248865,53506), (-55401,-35984), (-4044,-20879)` |

I reproduced all three triples and checked seed 102 by reduced slopes. The reported 13,642 strictly positive consecutive turns and absence of revisits still hold. All four earlier examples are below $n_0$ with two reserves per sector. They exercise a variant of the construction. The prime case has 12 positive interpolation weights, eight surviving blocks by knot index, and 162 unused points. For a direct repair of those inputs, replace $p_i$ by $M p_i+(i,i^2)$, with $M=16(1+\max_i\|p_i\|_\infty)(n+1)^4$. Each determinant modulo $M$ is a nonzero Vandermonde of magnitude less than $M$. For an originally nonzero determinant, its leading term has magnitude at least $M^2$, exceeding the absolute lower terms by expansion. Strict original turns persist.

The independent constructor in the verifier builds 38 new general-position examples with the correct reserve rule, using that same modular argument and explicit angular and rank checks. It verifies all 446,652 turns and every point exactly once. These include all 36 knots at $n=11597$, the interior $(m,X,Y,Z,A)=(1999,1,2,1996,1996)$ where only one root triangle survives and 474 core points remain, and $(2856,238,476,1666,595)$ where all twelve $M_j=2$ and 5,616 core points remain. Here $X=mx,Y=my,Z=mz,A=mr(1-y)$. An earlier draft trap constructs a support without deriving its floors. Independent interpolation at the stated older $m=9,p=(0,5/9,4/9)$ gives eight counts $25/36$, eight $10/9$, four $8/9$. Flooring leaves eight cycles in three SCCs. This explains why whole blocks matter.

## 3. B3 — exact meanings, proofs and a stronger census

### 3.1 Spectrum and local factorization

Write $\chi(a,b,c)$ for the orientation sign and
$W_I=\sum_\pi\prod_{j\in I}\chi(\pi_j,\pi_{j+1},\pi_{j+2})$, with zero-based positions and bit $j$ for turn $j$. Then $2^{n-2}f(w)=\sum_I W_I\prod_{j\in I}w_j$. A translated mask has the same coefficient by permutation symmetry. Reversal reflects the mask and multiplies by $(-1)^{|I|}$. An isolated first or last selected turn cancels by swapping its outer two points, which no other selected turn uses. A single odd run cancels by reversing its block. An interior singleton between nonsingleton outer runs needs at least seven positions. Hence through length six the only possible masks at length six are

| Masks | Coefficient |
|---|---|
| 0 | $8!$ |
| 3,6,12,24,48 | $W_2$ |
| 15,30,60 | $W_4$ |
| 27,54 | $W_{2+2}$ |
| 51 | $W_{2,2}$ |
| 59,55 | $c_5,-c_5$ respectively |
| 63 | $W_6$ |

There are 15 **allowed** modes. “Exactly 15 nonzero” fails already on $C_8$, with only 13, since $c_5=0$. At $n\le7$ the same argument gives no odd coefficient, forcing equal zigzag frequencies. The four-point sum is 8 for convex position and 0 otherwise, as also follows from $\alpha$ below. Thus $W_2=8(n-4)!\,\mathrm{cr}(S)$ with $\mathrm{cr}$ the count of convex four-subsets. At eight $W_{2,2}=64\,\mathrm{cr}_2$ with **ordered** complementary convex four-sets. An unordered convention would require 128. On $C_8$ the check is $64\cdot70=4480$.

Here are the local sums, with each sum over the orders of the indicated set. Use $[abc]=\chi(a,b,c)$.
$$
\begin{aligned}
 \alpha(u;A)&=\sum_{abc\in{\rm Perm}(A)}[abc][bcu],\\
 \gamma(v;B)&=\sum_{abcd\in{\rm Perm}(B)}[vab][abc][bcd],\\
 \delta(u,v;A)&=\sum_{abc\in{\rm Perm}(A)}[abc][bcu][cuv].
\end{aligned}
$$
For $\alpha$, the value is 6 for $u$ interior, 2 for convex, and $-2$ for another point interior. For $\gamma$ it is 0 if $B$ is convex and $4\sum_{b\in B-\{q\}}[vqb]$ if $q$ is interior to $B$. Both sides of the line $vq$ meet the outer triple, giving magnitude 4. Finally $\delta=2\,\mathrm{sgn}(\alpha(u;A))\,\mathrm{maj}(u,v;A)$, where majority means the sign of $\sum_{a\in A}[uva]$. The exact finite proof is `check_b.local`. It expands the six or 24 terms for all 62 admissible sorted five-point sign arrays, every distinguished vertex and ordered pair. Completeness is proved below. No collinear case belongs to the theorem.

For $n\ge8$, let $c_5,W_6$ refer to one fixed translate of masks 59 and 63. Group the permutations by the eight points $T$ of its window. The remaining points have $(n-8)!$ placements. Split mask 59 at its shared fourth vertex $v$. For 63 split along the middle directed pair $u,v$. Reversing the right three-turn block negates its product, so that block contributes $-\delta(v,u;B)$. Rewriting the majority in the common direction $u,v$ cancels the minus. Thus
$$
\begin{aligned}
 c_5 &= (n-8)!\sum_T\sum_{v\in T}
  \sum_{A\sqcup B=T-\{v\},\,|A|=3}\alpha(v;A)\gamma(v;B),\\
 W_6 &=4(n-8)!\sum_T\sum_{u\ne v\in T}
 \sum_{A\sqcup B=T-\{u,v\},\,|A|=3}
 \mathrm{sgn}(\alpha(u;A)\alpha(v;B))\,\mathrm{maj}(u,v;A)\mathrm{maj}(u,v;B).
\end{aligned}
$$
There is no extra window-count multiplier. A first independent ten-point test omitted the reversal minus while using opposite majority directions and got $+5760$. Direct enumeration of all $10!$ paths gave $-5760$ in each of three windows. Correcting that sign in the audit code matched all three, with $c_5=1088$ throughout. The sign convention in the window identity is correct.

### 3.2 Divisibility

Only 59 and 55 contribute to the odd part. Substitution gives $c_5(T)=16(f_T(RLRLRL)-f_T(LRLRLR))$. Both six-letter zigzags are individually fixed under reverse-complement. Reversal pairs their permutations without fixed points. Thus $32(n-8)!\mid c_5(S)$. The supplied $-288$ witness has counts 302 and 320 in that order. Figure 2 of v1 already exhibits the split, reproduced as 58 and 54. The nearby wording about mirror images in v1 conflates complementation with reverse-complementation. Only the latter is forced by path reversal.

For an **unordered** pair in a fixed eight-set, $P_{uv}$ is the sum over both middle directions. Reversal gives equal contributions, hence $P_{uv}=8\sum_{|A|=3}\epsilon_A$ with the 20 signs in the $W_6$ formula. One direction need not be divisible by 32. Adjacent vertices 0,1 of $C_8$ give 80 per direction, 160 combined. For each of the two majority factors the count of negatives is $\binom{6-L}{3}+L\binom{6-L}{2}$, as the complement bijects the triples. With $L$ positive points these counts are $20,20,16,10,4,0,0$.

Fix the other six points. Move the test vertex from $u$ to $v$ along a path crossing pair lines transversely away from intersection points. Only triples containing the crossed pair $a,b$ can change. On the segment the moving point switches between interior and convex, leaving the sign of $\alpha$ positive. Beyond an endpoint that endpoint switches between interior and convex for each of the four choices of the third point. Thus the total number of negative $\alpha$'s changes by an even number. The negative-product count is therefore even, and $20-2\#\{\epsilon_A=-1\}$ is divisible by four. This proves $32\mid P_{uv}$. Summing over eight-sets containing the pair and applying the outside factorial gives the corresponding all-$n$ version.

An earlier finite test checked 20 maps and only a divisibility condition on their GCDs. That cannot prove the universal assertion. The replacement writes each independent increasing-triple sign as $1-2b_T$, $b_T\in\{0,1\}$, and normalizes ordered triples by permutation parity. In any path the selected triples are distinct. For a product on support $U$ the coefficient at $V\subseteq U$ is its sign times $(-2)^{|V|}$. The verifier groups and expands all products, including the factorial for unused positions. The GCD of multilinear integer coefficients equals the GCD of all Boolean values by subset summation and integer Möbius inversion. Repeating with $(012,013,023,123)$ fixed to $(+,-,+,-)$ restricts to nonrealizable maps, since the four affine dependence cofactors then all have the same sign, impossible for a dependence summing to zero. Both GCD computations give
$$
 (192,64,64,128,32,64,32)
$$
in table order excluding the constant and appending $P_{01}$. The sandwich proves sharpness also for the entire nonrealizable subfamily. In particular $64(n-8)!\mid W_6$.

### 3.3 Why the finite census covers every planar case

Sort by distinct horizontal coordinates, rotating generically first. On any four increasing points write consecutive slopes $A,B,C$, positive horizontal gaps $p,q,r$, $a=B-A,b=C-B$. The four lexicographic orientation signs are those of
$$
 a,\quad a+\frac{r}{q+r}b,\quad \frac{p}{p+q}a+b,\quad b.
$$
After positive rescaling they sample the linear segment from $a$ to $b$ in order and switch sign at most once. The verifier generates all lexicographic triple arrays, forcing sign 3 to copy 2 when 1 differs from 2, and sign 4 to copy 3 when 1 differs from 3, for every quadruple. This is equivalent to at most one switch. Additional unrealizable arrays can only enlarge the tested family.

For the larger enumeration place an extreme vertex at the origin, all others at $x>0$. Relabel by increasing $y/x$ so $[0ij]=+$ for $i<j$. On the other points use $(y/x,1/x)$. The homogeneous column cycle is even and scaling is positive, so all their signs are preserved and the new first coordinates are sorted. Thus applying the preceding test to the remaining $n-1$ points is exhaustive. These are labelled sign arrays, not counts of unlabelled order types. There is no need to trust a representative database.

The independent verifier sums permutation products across these arrays in parallel with integer bit positions and exact binary carries, then inverts all 64 Walsh entries for every distinct eight-point scalar tuple. It also directly enumerates the 403,200 paths on the nine supplied sets and one additional witness.

| $n$ | Anchored arrays | Scalar tuples | Minimum $W_4/W_2$ | Minimum $W_{2+2}/W_2$ |
|---|---:|---:|---:|---:|
| 7 | 908 | 106 | $-6/11$ | $-1/3$ |
| 8 | 24,698 | 5,657 | $-29/72$ | $-1/33$ |

An earlier draft only evaluates a rational expression at sampled points. For any mask fitting a seven-point block, summing its coefficient over the eight possible seven-subsets gives the eight-point coefficient, by grouping the first seven vertices. Thus the seven-point bounds transfer with the same positive $W_2$ normalization. Direct substitution gives
$$
 64(f(L^6)-f(LLLLRR))=2(W_2+W_4+W_{2+2})\ge(8/33)W_2>0 .
$$
The constant multiplies the **scaled** gap and is a lower bound. Minimizing the joint ratio directly gives **$92/63$**, attained by
`(0,0),(360,720),(360,3240),(441,6174),(490,8330),(245,4900),(980,20580),(17640,476280)`
with scalars $(4032,-1088,0,256,-192,1024)$.

The same enumeration certifies minimum $\mathrm{cr}=19$, minimum $W_{2+2}=-128$, minimum $W_6/W_2=-17/75$ and maximum $|c_5|/W_2=1/14$. The negative $W_6=-1088$ witness is genuine. The least gap of the constant over a nonconstant is 32, and the least gap of a nonzigzag over even the **larger** zigzag frequency is 40. Supplied witnesses attain these bounds. Thus both conjectures hold at eight, without relying on unprovided larger-scale experiments. For $LLLRRR$ the scaled constant-minus-competitor gap is $2W_2+4W_4+2c_5+2W_6$. Minimizing also over its complement replaces $+2c_5$ by $-2|c_5|$. Any all-size extension would need control of $W_6-|c_5|$ for this worst case. No all-size conjecture follows.

## 4. C3 — all-size convex law and a precise obstruction

Sample independent uniform circular positions $U_1,\ldots,U_n$ in turns. Their ranks induce the uniform path on any convex polygon because only cyclic order determines signs. The increments $D_i=(U_{i+1}-U_i)\bmod1$ are independent uniform by successive conditioning. Turn $i$ is left exactly when $D_i+D_{i+1}<1$. Put $B_i=D_i$ for odd $i$ and $1-D_i$ for even $i$. Then
$$
 \sigma_i=(-1)^{i-1}\mathrm{sgn}(B_{i+1}-B_i).
$$
A zigzag gives a monotone sequence, so $f(\mathrm{zig})=n$. All left gives alternating comparisons, hence $n A_{n-1}$ paths for Euler zigzag number $A_{n-1}$. Flipping the first letter of the L-zigzag gives $n(n-2)$, by choosing any rank except the smallest for $B_1$ and sorting the rest increasingly. This agrees with [v1, Theorem 1.1](https://arxiv.org/pdf/2612.11185v1#page=3).

Distinct runs use disjoint sets of the independent $B_i$. For a run define
$Kf(t)=\int_t^1 f(s)\,ds-\int_0^t f(s)\,ds$.
The nonalternating comparison moment of length $j$ is $\int_0^1 K^j1$. As a formal series $F=\sum_{j\ge0}x^j K^j1=1+xKF$ has $\partial_tF=-2xF$ and $F(0)+F(1)=2$. Integration gives $\int F=\tanh(x)/x$. Odd moments vanish. For length $2k$ the alternating prefactor is $(-1)^k$ at either starting parity. This converts the coefficient to $[x^{2k+1}]\tan x>0$. Therefore
$$
 W_I(C_n)/n!=\prod_{\text{runs }R}[x^{|R|+1}]\tan x .
$$
The empty product is one. Masks with all runs even are uniquely tiled by $0$ and $11$, giving $F_{n-1}$ with $F_1=F_2=1$. Independent circular-order enumeration and $T'=1+T^2,T(0)=0$ reproduce all 504 values from $C_5$ through $C_{10}$, including supports $3,5,8,13,21,34$. A finite loop alone does not prove the all-size result.

### Where low degrees fail

For $m=n-2$, $z=LRLR\ldots$, $z'=RRLR\ldots$, define the degree-$\le k$ truncated scaled gap by
$$
 D_k=\frac1{n!}\sum_{|I|\le k}W_I\big(\chi_I(z')-\chi_I(z)\big),
 \qquad \chi_I(w)=\prod_{i\in I}w_i .
$$
The full sum is $2^m(f(z')-f(z))/n!$. Only masks containing turn one contribute. On convex sets all degree $2j$ surviving contributions have sign $(-1)^{j-1}$. Degree two gives $2/3$. Degree four gives a first run of four or two runs of two separated by at least one zero, hence
$$
 D_4=2/3-2(2/15+(n-6)/9)=2(39-5n)/45\qquad(n\ge6).
$$
It first becomes negative at eight and stays negative on convex sets. On $C_8$ this is $-2/45$ **normalized**, or $-1792$ after multiplying by $8!$. Adding $2W_6=4352$ gives $2560=64(48-8)$. The true gap is positive. For the general-position set
`(0,0),(0,1),(1,2),(1,3),(2,0),(2,1),(3,2),(3,3)`
the corresponding unnormalized truncation is **+3840**, with counts 162 and 62. Universal general-position negativity fails at the first proposed size.

For fixed $j\ge1$, put $b_i=[x^{2i+1}]\tan x$. Degree exactly $2j$, for $m\ge2j$, contributes
$$
 2(-1)^{j-1}\sum_{s=1}^j \binom{m-2j}{s-1}
 [u^j]\Big(\sum_{i\ge1}b_i u^i\Big)^s .
$$
The first run starts at one. Reserve $s-1$ separating zeros, then distribute the rest after the $s$ runs. The $s=j$ term supplies the only leading power. Therefore
$$
 D_{2d}\sim\frac{2(-1)^{d-1}}{3^d(d-1)!}\,n^{d-1}
$$
for fixed positive $d$. Even $d$ diverges negatively, odd $d>1$ positively, and $D_2=2/3$. The next degree alone has absolute sum of order $n^d$, larger than the partial sum. Thus a proof requiring the retained gap to dominate the termwise absolute omitted tail, or its direct Cauchy–Schwarz/Parseval upper bound, fails for any fixed cutoff. Odd cutoffs add no convex terms. Degree two actually orders every nonzigzag above either zigzag in the truncated comparison for $n\ge5$, by $2W_2$ per same-letter adjacency before normalization. That ordering alone says nothing decisive about the signed tail.

There is a further information limitation. For even $n\ge6$, modify the convex histogram algebraically to
$$
 f'(w)=f(w)+n(n-3)\chi_{[m]}(w)\chi_{[m]}(z).
$$
It has identical proper Walsh moments, total, integrality, reverse-complement symmetry and positive counts. Indeed every nonzigzag has at least $n(n-2)$ paths by Theorem 1.1, also seen by forcing a local peak or valley of the comparison sequence to the global extreme and interleaving the two sides. Both zigzags rise to $n(n-2)$ and $z'$ drops to $n$. The verifier checks this construction at 6, 8 and 10. This histogram is **nongeometric** since its maximal $W_2$ already forces convexity. The example rules out inference from proper moments and those generic histogram constraints alone. Nothing here excludes signed cancellations, extra geometric inequalities, or every method using bounded-degree data. Any general impossibility claim about proof techniques must be narrowed accordingly.

## 5. Reproducibility

The shipped verifier `verify_turning_codes_sub454.py` is standalone: pure standard library, no file or network input, and all decision arithmetic in integers or rationals. It embeds the integer flow certificate and the witness data. AST inspection finds zero bare `assert` statements, zero float literals, and zero `float()` or `complex()` calls.

Run from this directory. Each command must exit zero with empty stderr, and the three stdout captures must be byte-identical:

```bash
python3 -I -B verify_turning_codes_sub454.py > run1.out 2> run1.err
python3 -I -O -B verify_turning_codes_sub454.py > run2.out 2> run2.err
python3 -I -B -W error verify_turning_codes_sub454.py > run3.out 2> run3.err
sha256sum run*.out
wc -c run*.err
cmp run1.out run2.out && cmp run1.out run3.out
```

Every check raises an exception on failure, so exit zero with the printed JSON summary constitutes a full pass of all embedded certificates. Verified on CPython 3.14.8: all three modes exit zero with zero stderr bytes and byte-identical stdout of SHA-256 `0c247c056e14d60fa143677a4a6e6757fb609377ba100f3999e08a2c1a1597d7`.

Verifier file SHA-256: `cfd3fc6a365b1566b56d13fbf13a85533537fb8efd26ac3c6077d5dc9a8c99e8`.

## 6. Scope of release

Only the repaired statements of §2–§4 are released. The frequency direction (a lower bound on all-left/all-right frequency), the specified-centre qualification of the fixed-centre obstruction, the rooted counting proof, and the narrowed bounded-degree scope are retained. Exploratory extensions floated in earlier drafts — alternative vertex benchmarks, larger-scale censuses, and timing claims — have no corresponding data or continuous proof here and remain outside this certification. Nothing in this report claims publication priority, and Conjectures 4.1–4.2 of the source paper are settled only at the finite sizes explicitly certified above, not for arbitrary $n$.
