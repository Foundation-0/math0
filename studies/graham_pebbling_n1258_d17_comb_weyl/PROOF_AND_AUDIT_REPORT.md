# Independent Mathematical Audit: Graham Pebbling Identical-Factor Counterexamples and Repaired Companion Theorems

**SHIP_WITH_REPAIR.** Retain the 8,036-vertex square witness. Withdraw the claimed optimum at fixed $m,b$, the inference of eight waves from support alone, the constant-delay fit and any claim to have settled the geometry at $n=4$. The reduction in factor order is real relative to [Appozai, Paper B, Theorem 1.4](https://github.com/Appozai/Graph-Pebbling/blob/main/results/incidence-squares/main.tex#L143-L149). Priority over all constructions is unverified. The audit itself supplies smaller examples. The direct counterexample to optimality is in §2. A separate routing proof in §3 reaches **1,258 vertices and diameter 17**.

| Claim | Verdict | Decisive finding |
|---|---|---|
| At most 15 active arms | **CERTIFIED_N2** | Positive excess in Theorem 1.1 is impossible, even without symmetry. |
| $m=16,\ b=8,\ F=292,\ D=53,\ N=8036$ | **CERTIFIED_N2** | $\pi(J)=2^{53}$ and $\pi(J\square J)\ge 2^{106}+1$. |
| $D=53$ optimal at $m=16,b=8$ | **FALSIFIED** | Another admissible degree profile gives $F=140,D=49,N=3770$ under the very same theorem. |
| Dyadic packing | **REPAIRED_N2** | The 258 disjoint requirements prove optimality of 53 for that profile **under the paper’s size test**. |
| Modular comb and skew | **REPAIRED_N2** | The aligned continuous identity and discrete-block polynomial hold. Unique wave count by support and a common deterministic linear delay fitting the plots are **FALSIFIED**. |
| Finite hint covariance and dip | **REPAIRED_N2** | Both curves hold exactly. The example concerns a fixed instance. The matched two-memory case is also monotone. |
| Exceptional Weyl invariants | **REPAIRED_N2** | All tabulated moments survive. A dimension proof replaces the three-point test. The proposed geometric resolution is **PARTIAL**. |

The [standalone verifier](verify_graham_pebbling_n1258_d17.py) and [exact results](audited_results.json) check the finite claims below. The universal arguments are given here. No Lean replay or formal certification of these new instantiations is claimed.

## 1. What Paper B actually proves

I checked the [original manuscript](https://raw.githubusercontent.com/Appozai/Graph-Pebbling/main/results/incidence-squares/main.tex), the cached archive’s PDF and TeX, and the [Lean definitions and statement](https://github.com/Appozai/Graph-Pebbling/blob/main/results/incidence-squares/verification/IncidenceSquare.lean#L4864-L4895). The cached `results/incidence-squares/main.tex` matched the archive’s `SHA256SUMS` at `a520f5630c25c51c2bcf2072a64b39ff1b3ec4259174cdcde8abe1bc4ca6fe25`. The [archive](https://github.com/Appozai/Graph-Pebbling) identifies the preprint as **Hexagon** 2612.13110v1. Relevant TeX lines are 69–75, 91–116, 143–175, 233–375 and 378–529. Lean lines 555–637, 1671–1684 and 4864–4895 agree on the inputs and losing boards.

An unrestricted move consumes two pebbles at a vertex and creates one at a neighbor. The rooted price is the least mass making **every** configuration solvable at that target. The ordinary price is the maximum over targets. Graham’s inequality asks for $\pi(G\square H)\le\pi(G)\pi(H)$ for all finite connected graphs. Each Cartesian edge changes exactly one coordinate. Paper B proves genuine counterexamples with **identical** factors by verifying a sufficient criterion. It makes no $J\square K_2$ claim here.

**Definition 2.1 and Theorem 1.1.** Take finite nonempty $I$, a distinguished **arm** $r_*\in I$, and a family of subsets $\mathcal A$ with $r_*\in A$ for every member and
$$
\forall S\subseteq I\quad\exists A\in\mathcal A\quad 2|A\cap S|\ge |S|.
$$
For integer $L\ge3$, put $F=|\mathcal A|,\ D=2L-1,\ Q=2^D,\ N=2+(L-1)(|I|+F)$. The actual poles are $x,s$ at levels $0,D$. Each level $1,\ldots,L-1$ has one vertex per arm and each level $L,\ldots,D-1$ one per mask. Every interior level is a clique. Attach each pole to its neighboring level, join successive copies of each label, and join arm $i$ at $L-1$ to mask $A$ at $L$ exactly when $i\in A$. There are no other edges.

* $N^2<2^{L-1}$ suffices for the factor conclusion $\pi(J)=\pi(J,s)=Q$. It is a sufficient concentration estimate.
* For the obstruction take a **set** $\mathcal M\subseteq I^2$ of ordered pairs, integer $b\ge0$, $4|\mathcal M|\le2^L$. In every mask, the number of pairs with first entry in it and the number with second entry in it must each be at most $b$. A diagonal pair is a product site. It adds no loop to $J$. Symmetry, positive marked degree at $r_*$, high girth, regularity and a separate weight-function certificate are absent from the hypotheses.
* Put $P_0\ge0$ integral pebbles at $(x,x)$ and one at each $(v_{i,1},v_{j,1})$ for $(i,j)\in\mathcal M$. If $P_0+4b<Q^2$ the board loses at $(s,s)$. Taking $P_0=Q^2-4b-1$ yields the **lower bound** $\pi(J\square J)\ge Q^2+|\mathcal M|-4b$. No equality for the square follows.

### Baseline and 16-arm witness

For $ij\le48$ the count is 198. Arm 48 costs one and is required. With $d_i=\lfloor48/i\rfloor$, summing coefficients through degree 48 in $\prod_{i=1}^{47}(1+z^{d_i})$ gives **5,894,679,808,950**. The checker uses base $2^{48}$ without carries. The last $\lceil r/2\rceil$ entries of any increasing $r$-set have total cost at most 48, so adjoining arm 48 gives the cap 49. The first passing $L$ is 100, $D=199,N=583,573,301,090,804$, with price $2^{199}$ and square lower bound $2^{398}+2$. The draft scans only to 256. For the claimed unique minimum, direct counts through 255 give excess 1 only at 49 among $n\ge48$. For $n\ge256$, the first 64 rows alone give excess at least $n(\sum_{i=1}^{64}1/i-4)-68>1$.

For the new object take $I=\{0,\ldots,16\}, r_*=16$. Mark both orientations between 0 and 8–15, and between 1–2 and 3–6, plus $(7,7)$. Both degree lists are $(8,4,4,2,2,2,2,1^9,0)$. Thus there are $16+16+1=33$ distinct sites. The distinguished arm still has all its graph vertices.

I reconstructed the masks from even subsets of the nine unit arms, lexicographic ranks and the three bridge designs. The sorted 16-bit words, encoded big-endian before adding the common bit, match the original witness at SHA-256 `2bb99129832f1d56e21b13692249d0e91bf955e7221221504524875f3fb9851c`. All $258+6+8+20=292$ are distinct. Both costs equal 8 for every mask. The verifier uses a distance transform on the full 17-cube, initializing each mask to $-|A|$ and relaxing both directions of each coordinate once. After processing a coordinate subset one has minimized over paths changing only those bits. At completion
$$
\min_A (|S\triangle A|-|A|)=|S|-2\max_A|S\cap A|.
$$
The eight bridge blocks on nine units do cover all pairs. Seven blocks would force replication counts $4,3^8$, since each point needs three appearances. The six excess pair incidences must all be doubles, as only one point has room for a tripled pair. Yet the 21 pairs of blocks have 30 total intersection points, hence at least nine repeated point-pair incidences counted over block pairs, a contradiction. Thus the auxiliary covering number $C(9,4,2)=8$ is correct.

For the full family there are **0 failures among 65,535 nonempty active sets and 0 among all 131,072 sets**. Weighted half-coverage fails since $16<33$. This explains why the proof first pairs helpers on each arm. It does not prove uniqueness of that proof strategy.

The graph has $2+26(17+292)=8036$ vertices, 2,033 incidence edges and 1,118,239 total edges, degree range 17–309 and girth 3. Singleton coverage and the common arm put every vertex on an increasing pole-to-pole geodesic. Each edge changes level by at most one. Two interior vertices can be joined by following a geodesic to the other level and taking at most one clique step. Thus $J$ is simple, connected and has diameter exactly 53. The two size checks are
$$
64,577,296<67,108,864,\qquad 132\le134,217,728.
$$
Here $P_0=2^{106}-33$. The initial product mass is **exactly** $2^{106}$ and the last-step budget falls short by one. The factor-order ratio is $145893325272701/2009$, approximately **72,619,873,206.919**. The map rounds to 72,619,873,207, the JSON floors to 72,619,873,206. The price ratio is $2^{146}$. The mask ratio is about $2.0187\cdot10^{10}$.

## 2. Where optimality breaks

**Four-block proof.** Sort the positive row degrees $d_1\ge\cdots\ge d_m$ and pad with zeros as needed. Half-covering the first $r$ rows costs at least the sum of the cheapest $\lceil r/2\rceil$ among them, giving
$$
\sum_{i=\lfloor r/2\rfloor+1}^{r}d_i\le b .
$$
For padded prefixes the same inequality follows by dropping trailing zeros and taking a shorter tail, or by adding free dummy labels. The prefixes $1,3,7,15$ partition these 15 terms into four bounded blocks. Thus $m\le15$ implies $|\mathcal M|\le4b$. This excludes **positive excess** for every such pair of families, including asymmetric relations, and separately applies to columns. It does not exclude zero-excess data, all pebbling graphs or other constructions. If $|I|\le16$, remove $r_*$ first. The remaining rows have cap $b-d_*$ because every mask includes it. Restoring it gives at most $4b-3d_*$. Thus 17 total arms are necessary. Even if $m=16$ counts only non-distinguished arms, an active common row of degree $d_*>0$ at $b=8$ would give at most $(33/8)(8-d_*)+d_*<32$ by the next bound.

For 16 positive rows, $8d_{16}\le\sum_{8}^{15}d_i\le b$. The dyadic sequence and its 15-term prefix attain the two LP bounds $33/8$ and 4 after normalization. But at $b=8$ integrality forces only total 33, equality in the blocks and nine terminal ones. Enumerating all sorted positive lists with the prefix inequalities gives **four** possibilities, written before the final nine ones.
$$
(8,4,4,2,2,2,2),\quad(8,5,3,2,2,2,2),\quad
(8,5,3,3,2,2,1),\quad(8,6,2,2,2,2,2).
$$

**Valid packing.** In the dyadic profile let $H_7$ be the first seven arms. For each even subset $E$ of the nine unit arms, $H_7\cup E$ needs $4+|E|/2$ hits. Even the cheapest such hits cost 8. They must take exactly $E$ and $4-|E|/2$ twos. These 256 requirements are disjoint, and the first one and first three arms as targets force two further classes. Extra zero-cost labels cannot merge classes. Among 4,990 legal active masks (1,800 maximal), 12 classes have one choice, 120 have four and 126 have six. The draft’s deletion test isolates one choice **inside its family**. There are four legal choices for that target. The 258 bound is a packing lower bound. In fact, it cannot be attained for the dyadic profile. A target consisting of arms 0, 1, 2 and two cost-2 arms needs three hits, forcing a cost-4 arm and those two cost-2 arms. These six extra requirements use no core class. Choosing one cost-2 arm and one unit instead forces a cost-4 arm, that cost-2 arm and the specified unit, with room for at most one more unit. Each of the four cost-2 arms therefore needs at least five such masks to cover all nine units. This brings the dyadic lower bound to at least $258+6+20=284$. For the other two profiles with seven non-unit entries, the original 258-class argument still works because the seven heavy entries all cost at least two and at least four cost exactly two.

For $F\ge258$, all $3\le L\le26$ fail the paper’s size condition already at $|I|=17,F=258$. In particular $6877^2=47,293,129>2^{25}$. The checker scans the entire range. Thus 53 is optimal **for the dyadic degree profile subject to Theorem 1.1’s test**. The draft’s C02 only uses that one profile and tests $L=26$ alone.

**Explicit refutation.** Use the third profile. Mark both orientations of $0$ with $6,\dots,13$, of $1$ with $2,\dots,5$, and of $(2,3),(2,4),(3,5)$. Add diagonals at 1, 14 and 15. This realizes $(8,5,3,3,2,2,1^{10},0)$ on both axes with $30+3=33$ marks. The 140 hexadecimal words in [`ALTERNATIVE`](verify_graham_pebbling_n1258_d17.py#L142) are the complete certificate. Bit $i$ denotes arm $i$, and bit 16 is added to every word. A greedy covering search found them. Verification needs no search. Both costs are exactly 8 and the full 17-cube has no failure.
$$
L=25,\quad N=2+24(17+140)=3770,\quad N^2=14,212,900<2^{24},\quad132\le2^{25}.
$$
Hence **$D=49,\ \pi(J)=2^{49},\ \pi(J\square J)\ge2^{98}+1$**. This alone refutes the draft’s parameter-wide optimum.

For the ten-unit profile with six heavy arms, consider three target classes. Take all six heavies with five units, the heavies except one two with two units, and all six with one unit. Their sizes are 252, 90 and 10. Exhausting cost-at-most-eight types shows one mask hits at most 6, 3 and 1 respectively and cannot serve two classes. The verifier counts choices of intersection size $j$ within each group by $\binom{a}{j}\binom{n-a}{k-j}$ for mask size $a$, group size $n$, target size $k$. Thus $F\ge42+30+10=82$. Under Theorem 1.1 at these parameters this excludes every $L\le23$. **The minimum diameter under this test is either 47 or 49.** $L=24$ would require $F\le108$ with 17 arms. This audit does not decide it.

## 3. Independent proof of the graph conclusions, including shorter lifts

**REPAIRED_N2.** The following argument proves the two direct instances again and also gives witnesses outside the sufficient size test. It replaces the pole estimate in Paper B §4. The product argument uses the local invariant in [§3](https://github.com/Appozai/Graph-Pebbling/blob/main/results/incidence-squares/main.tex#L267-L375). None of the four rows asserts a minimum among actual graphs.

| $F$ | $L$ | $D$ | $N$ | Passes original size test | $\pi(J)$ | Lower bound for $\pi(J\square J)$ |
|---:|---:|---:|---:|:---:|---:|---:|
| 292 | 27 | 53 | 8036 | yes | $2^{53}$ | $2^{106}+1$ |
| 140 | 25 | 49 | 3770 | yes | $2^{49}$ | $2^{98}+1$ |
| 292 | 10 | 19 | 2783 | no | $2^{19}$ | $2^{38}+1$ |
| 140 | 9 | 17 | 1258 | no | $2^{17}$ | $2^{34}+1$ |

**Product.** Label factor vertices by $B(x)=\varnothing,\ B(v_{i,j})=\{i\},\ B(a_{A,j})=A,\ B(s)=I$. For $z=(u,v)$ put $W(z)=2^{\ell(u)+\ell(v)}$ and $R(z)=\mathcal M\cap(B(u)\times B(v))$. A rising move doubles weight and can only enlarge eligibility. Everywhere $4|R|\le W$. A coordinate at $x$ gives no credits, two arm vertices allow at most one, and otherwise $W\ge2^L\ge4|\mathcal M|$. The verifier also checks all label pairs at their minimum levels.

Each live pebble carries a pile count $p$ and a set $E\subseteq R(z)$ of credits, disjoint across pebbles, with $p+4|E|\ge W(z)$. Initially each pile pebble carries one count, each helper its own credit. A move sums the counts. On a rise unite credits. Otherwise erase them, since $p_1+p_2\ge2W(z)-4|R(z)|\ge W(z)\ge W(z')$. This covers arbitrary detours. At a predecessor of $(s,s)$ the two tokens together require $Q^2$ while their union has at most $b$ credits by the respective axis cap. Total available is at most $P_0+4b=Q^2-1$. Thus there is no first arrival. The proof uses no concentration bound.

**Factor.** Write $T=2^L,\ H=2^{L-1},\ Q=TH$. Greedy pushing on a length-$k$ path yields $\lfloor\sum_{j=0}^k 2^j C_j/2^k\rfloor$ at the end, by repeated division with remainder. Disjoint stocks can be pushed separately even along shared paths. A pile of $Q-1$ at $x$ cannot solve $s$ because $\sum_v 2^{\ell(v)}C(v)$ never increases. It remains to route any mass $Q$.

For an interior target at level $k$, project all off-path pairs laterally onto a geodesic through it. Unless already solved, the two inward path weights, measured from the respective poles, sum to at least $Q-U$, where $U<N$ counts unpaired off-path sites. Each projected pair retains weight at least two. Failure would bound the sum by $2^k+2^{D-k}-2\le Q/2$, impossible since $2N<Q$.

Suppose a pole target loses. Write $o$ for its opposite pole, $d$ for distance from $o$, and $M=Q-C(o)$. Projecting pairs to **any one** pole geodesic $P$ gives
$$
\sum_{v\in P}(2^{d(v)}-1)C(v)<U_P<N,\qquad U_P\le M. \tag{1}
$$
Indeed the projected path weight is at least $Q-U_P$ plus the displayed gains, and $Q$ suffices. A different path may be tested for each chain.

**From $x$ to $s$.** If the farthest occupied depth $d$ were at least $L$, choose a path through that site. Then
$$
2^d-1<U_P\le16(L-1)+(F-1)(d-L+1).
$$
The verifier checks the reverse weak inequality for every $L\le d<D$. All off-pole stock therefore lies on arms and $M<17N$ by (1) on each chain. Separate pairs at each site, keeping one residual pebble per odd site. Move each pair sideways to the common arm, or retain it there if already on it. This reserves weight at least two per pair.

Pair the residuals within each arm. For an arm pair at depths $i\le j$, spend $2^j-2^i$ from $x$ to make two at $j$, move them sideways to the common arm, then spend $T-2^j$ to reach the chosen mask hub at level $L$. On the common arm skip the sideways move and use the same total budget $T-2^i$ directly. This works even at $j=L-1$. Choose the hub mask to half-cover the arms with a remaining singleton. Each selected singleton at depth $i$ delivers for $T-2^i$. Each delivery saves at least two, so total savings cover **all** residuals, including those unused.

There are $q\le17(L-1)\le H$ assisted deliveries. The pile can fund them since $Q-17N\ge17(L-1)T$. With $R$ residuals and savings $S\ge R$, the remaining pile and reserved projected stock have path weight at least
$$
Q-M-qT+S+(M-R)\ge(H-q)T .
$$
Push them along the common arm. This gives at least $H$ pebbles in total at the hub and solves along the last $L-1$ edges.

**From $s$ to $x$.** Let $A_f$ count all pebbles at depths at least $L$ from $s$. Applying (1) once on each of the 17 far arm chains gives $A_f\le17\lfloor(N-1)/(T-1)\rfloor\le H-F$. If $A_f>0$ then $M\ge T$ by (1) through one such pebble. Ignore all far stock. Each near mask chain leads to the common arm hub at depth $L$. Its weighted stock $W_i$ contributes to $W=\sum_i W_i\ge2(M-A_f)$.

Write each $W_i$ as full units of $T$ and at most one positive remainder. If there are at least $H$ full units we are done. Otherwise select the largest $H$ entries across the chains, padding with zeros if necessary. There are at most $H+F$ entries after padding. By averaging their selected sum satisfies
$$
S\ge WH/(H+F)\ge M ,
$$
where the last inequality follows from $(H-F)M\ge2HA_f$, using $T=2H$ when $A_f>0$. Assign padding to any chain. For a chain with $k_i$ selections totaling $S_i$, spend $k_iT-S_i\ge0$ from $s$. Since $W_i\ge S_i$, path pushing delivers at least $k_i$ integral pebbles. There is no fractional splitting. The total cost $Q-S\le Q-M$ is available. Again $H$ at the hub solves. This contradicts either pole loss and proves the claimed prices.

For the shorter rows in table order, the minimum forward depth margins are 588 and 244, pile surpluses are 320,305 and 40,054, and the far cap is 34 against allowances 220 and 116. The verifier checks these inequalities and all depth-pair costs. The proof above handles the quantification over boards.

### Paper U and other controls

The [Paper U](https://github.com/Appozai/Graph-Pebbling/blob/main/results/proof-strategy-barriers/main.tex#L166-L176) attribution of the square example needs repair. Its full stock and demand $(0,2,0,2),(0,0,1,1)$ win in fixed order HV. Removing the common last pebble gives $(0,2,0,1),(0,0,1,0)$, losing HV and winning VH. C03 changes the root to $(0,0)$. The one-move win and the losing bad branch then hold but test something different. Three examples do not verify all five classes.

Independent decreasing-mass recursion confirms [the cycle examples](https://github.com/Appozai/Graph-Pebbling/blob/main/results/proof-strategy-barriers/main.tex#L273-L274), including the 9-move minimum, the C5 savings $0,0,0,2$, and all 12,376 C7 boards of mass 11 up to fixing the root. Thus $\pi(C_7)=11$. The mass-10 board has distance potential $5/4$. The value $\rho=9$ uses [Paper Q’s two-constraint charged-set formula](https://github.com/Appozai/Graph-Pebbling/blob/main/results/integral-vertex-cuts/main.tex#L333-L360), a different quantity. C08 checks arithmetic and analogies. The collision probability rounds to 0.370037. On constants, pair-symmetric zero-sum and pair-antisymmetric vectors, $J-P$ acts by $2k-1,-1,1$, proving the stated multiplicities. No cross-portal implication follows.

## 4. Satoshi, continuous comb versus observed pairs

[Hanke §§4.1–4.3, Figs. 10–11](https://arxiv.org/pdf/2612.50696v1#page=12) and [the plotted coordinates](https://arxiv.org/src/2612.50696v1) are the primary evidence. The chunk arithmetic is correct. $R=8\cdot2048\cdot10000=2^{18}5^4$, $2^{32}/R=16384/625$, and $5R/2^{32}=3125/16384$. The 2,048 ratio is the ideal 43-versus-32 leading-zero comparison.

**Exact comb proof.** Let $X,Y$ be independent continuous uniforms on $[0,W)$, where $S,S'\mid W$. Under lockstep the larger true residue wins. Above means the trial residues rank the pair the same way. Equivalently condition on the first true residue winning, by exchange symmetry.

1. Put $g=\gcd(S,S')$, $a=S/g,\ b=S'/g$, and write each draw as $gK+U,\ 0\le U<g$.
2. By complete periods and CRT, $K\bmod a,K\bmod b$ are independent uniforms independent of $U$.
3. Given $U_X,U_Y$, the two comparison signs are independent. By symmetry their means are $\operatorname{sgn}(U_X-U_Y)/a$ and $\operatorname{sgn}(U_X-U_Y)/b$.
4. Hence their product has expectation $1/(ab)$. Continuous ties have measure zero.
5. Agreement has probability $(1+1/(ab))/2=1/2+g^2/(2SS')$.

This covers **every** positive pair using a common-period interval. Without alignment $W=S=3,S'=2$ gives $2/3$ versus $7/12$. For iid integer positions conditioned on distinct true steps, counting trial ties as failures, the probability for $S>1$ is $(1-1/S-1/S'+1/(ab))/(2(1-1/S))$. Indeed the sign product now has mean $(1-1/g)/(ab)$ and both tie with probability $1/(gab)$. Skew changes the winner rule even at $S'=S$.

The checker integrates 240 cases by unit-cell order, then checks all 80 wave divisors. The peak is unique since $ab=1$ iff $S=S'$, and all other values are at most $3/4$. At $5000,20000$ the value is $3/4$, at $2500,40000$ it is $5/8$, and at $8000,16000$ it is $21/40,41/80$. T05’s stated minimum is only over four wrong trials. The global minimum is **$1280001/2560000$ at 32768**.

**Skew.** The eight blocks are discrete, the two steps are independent continuous uniforms, and nonce order must be independent of step order within the same block. For $0\le\theta\le1$, block gap $d>0$ has mass $2(8-d)/64$, gap zero has mass $1/8$. A delay $u=d\theta/7$ in wave-step units inverts a triangle strip of area $u-u^2/2$. Since $E[d/7]=3/8,\ E[(d/7)^2]=3/14$, the probabilities in draft order are
$$
(1/2,c,1/2-c,0),\qquad c=3\theta/8-3\theta^2/28 .
$$
A higher block never finishes earlier when its step is already later. At $113/500$, $c=554943/7000000$, giving the quoted $25.5000,4.0432,21.4568,0$ and $50(1/2-c)=2945057/140000$ expected reds per 400 under the iid wave model. With 10,000 integer steps and strict comparisons the inversion probability is instead $126759277/1600000000$, by summing $10000-h$ for positive gaps $h<10000u$. If iid thread identities can coincide, continuous same-thread pairs contribute only blue-above, shifting $1/4096$ from red-above to blue-above.

**Support and failed fit.** I checked the TeX points in `figures/pairs-scatter.tex` and `figures/pairs-step.tex`. Of 400 points, 51 share an eighth, with quadrants $28,4,19,0$. The verifier embeds all 19 red positions and all 51 step pairs. Under equal aligned waves and cross-wave natural order, no red may cross a wave boundary. Six do for 16 waves. Among 1–10 waves, counts of such reds are $0,0,0,0,4,3,4,0,5,9$. The red gap $62120-52984$ in units of $10^{-5}$ excludes every count at least 11, even allowing one last unit of error per coordinate. Divisibility removes 3, leaving **1, 2, 4, 8**. The binomial likelihood ratio $(4/5)^{19}(76/75)^{381}\approx2.2405$ is a proxy. Eight triples contribute dependent comparisons alongside 384 doubles.

The four blue inversions have gaps 1366, 1650, 959 and 2260. The last requires $\theta\ge113/500$, even allowing ties. Conversely the red step pair $(3073,3189)$ bounds the common delay. To match plotted coordinate $z/10^5$ to step $j$, require the distance of $Rz-10^5j$ to $10^9\mathbb Z$ to be at most $R$, allowing one last printed unit. Among red points only $(91804,89723)$ and $(44820,42874)$ qualify on both axes. In either case the two blocks differ by one under the assumed eight contiguous blocks per wave. Hence $\theta\le7(3189-3073)/10000=203/2500$, a contradiction. This refutes the draft’s fixed linear offsets under those assumptions. Hanke’s accumulating delays and reported hardware reproduction are separate empirical claims.

## 5. Guided reasoning

[Shi, Pan and Dokmanić, Eqs. (2)–(5) and Supplement S2, Proposition 1](https://arxiv.org/html/2612.45656v1) fix the Hamiltonian as the prefix grows. For success $A$ and next correct hint $B$ under the current clamped law $\pi_M$, with $\pi_M(B)>0$,
$$
p(L+1)-p(L)=\frac{\pi_M(A\cap B)-\pi_M(A)\pi_M(B)}{\pi_M(B)}
=\frac{\operatorname{Cov}_{\pi_M}(1_A,1_B)}{\pi_M(B)} .
$$
Restriction to $B$ gives $Z_{M-1}(S)/Z_M(S)=\pi_M(B\mid S)$ whenever the denominator is positive. The identity is a direct finite conditioning corollary. Varying temperature or field with the hint could break its premise.

Use the paper’s ordering with answer site 7, teacher all plus and rival negative sets $\{1,5,6,7\},\{2,5,6,7\}$. The original rotates the answer to 0. There are **three memories total**. At $h=0$ every tested main instance has energy numerator spacing 8, so $q=2$ corresponds to the same $\beta=7\log(2)/4$ in Eq. (3). Rebuilding the 21 pair interactions and cross-checking all 128 states by Hamming distance gives, in increasing hint order,

| Reference | Exact $p(0),\ldots,p(6)$ |
|---|---|
| Matched, three memories | $1/2,\ 523/859,\ 299/411,\ 125/221,\ 1/2,\ 9/11,\ 8/9$ |
| Flips at 3 and 4, three memories | $1/2,\ 2684/3341,\ 2122/2217,\ 9/38,\ 8/145,\ 3/8,\ 2/3$ |
| Matched, one memory | $1/2,\ 141/197,\ 113/141,\ 95/113,\ 82/95,\ 36/41,\ 8/9$ |

Both three-memory curves have covariance signs $++--++$. The matched drop is $187/822$, the mismatched drop $289954/321465$. At four matched hints each free site sees couplings $1,1,-1,-1$ from the prefix, in common units, so the field cancels and spin reversal gives exactly $1/2$. The dip persists at $h=2/7$ with $2261/2560>729/865>37/45$. These calculations establish existence. They do not identify two metastable basins or thermodynamic phases. Under uniform iid rivals with replacement, fixing each rival’s answer sign by global sign symmetry leaves $64^2$ equally weighted cases. Of these, 3,367 have a decrease and 81 the stated sign pattern, yet their mean rises strictly throughout.

After gauging by the teacher, aligned $P=1$ has positive pair couplings. For aligned equal-weight $P=2$ they are proportional to $1+u_i u_j\ge0$ for the gauged rival $u$. Clamping preserves ferromagnetism, so FKG gives nonnegative covariance of the increasing events in both cases. At $P=1$, finite positive inverse temperature and finite field, condition on all except one answer spin and the new hint. Their odds ratio is $\exp(4\beta/N)>1$. When any other answers are all correct, a positive-probability event, the conditional covariance is strictly positive. Otherwise it is zero. Both conditional means increase weakly in the remaining spins, so their covariance is nonnegative by association. Total covariance gives strictness. Thus **three is minimal here for a matched dip**. Some three-memory choices also increase throughout. A single mismatched memory flipping site 1 gives $1/2\to56/197$, so alignment matters.

## 6. Exceptional Weyl groups and Article 2

Normalize roots to $q(x)=\langle x,x\rangle=2$. Define $S_j(x)=\sum_{w\in\Omega}\langle w,x\rangle^j$ with $\Omega$ one minuscule orbit for $E_6,E_7$ and the root orbit for $E_8$. The other $E_6$ orbit is its negative. Even moments agree.

| Type | Roots / summands | $S_2/q,S_4/q^2$ | $S_6/q^3$ on root / minuscule | Sextic and values on root / minuscule |
|---|---:|---|---|---|
| $E_6$ | 72 / 27 | 6, 3 | $3/2,\ 11/4$ | $11q^3-4S_6$ gives 40, 0 |
| $E_7$ | 126 / 56 | 12, 6 | $3,\ 7$ | $7q^3-S_6$ gives 32, 0 |
| $E_8$ | 240 / 240 | 60, 36 | 30 identically | Only multiples of $q^3$ |

**Proof beyond samples.** C07 uses three $E_8$ test points, T07 two. The new checker generates orbits by simple reflections, checks the Cartan matrices, fundamental weights and minuscule pairings, and evaluates every orbit point. For rank $r$ drop the first generator to obtain $D_{r-1}$ acting on $m=r-1$ coordinates, fixing a coordinate $t$ in the root span. Even sign changes force common exponent parity. Permutations then give a spanning list of monomials in $t$, elementary symmetric functions of $x_i^2$, and $(\prod x_i)^s,\ s=0,1$. Impose the omitted reflection on this list at integer points. Every invariant solves these homogeneous linear equations, so exact rational nullity is a rigorous **upper bound** even with finitely many points. Powers of $q$, the separating moments and $S_5\ne0$ for $E_6$ attain the bounds. Dimensions starting in degree one are
$$
E_6:(0,1,0,1,1,2),\quad E_7:(0,1,0,1,0,2),\quad E_8:(0,1,0,1,0,1,0,2).
$$
The same bounds hold for orientation-preserving subgroups here. Any extra anti-invariant would vanish on every reflecting hyperplane and have degree at least 36, 63 or 120 respectively. Thus the vanishing sextics are unique **up to scalar**. The $E_8$ identities hold polynomially on all $\mathbb Q^8$, including zero before division. At degree 8 the ratios are 39 on roots and $5110417/167042$ on $(1,\ldots,8)$. This last vector lies on a reflecting hyperplane. The verifier also exhibits a regular separating vector $(1,2,4,\ldots,128)$.

**Geometric limit.** [Engel–Marquand, Article 2, pp. 21–26](https://arxiv.org/pdf/2612.50916v1#page=21) explicitly qualify the proof. Artifact 4(3) includes $n=4$ at statement level. Theorem 9 sketches $n\ge6$, and §3 omits $2\le n\le5$. Theorem 7’s list requires $d\ge5$, whereas the full-image argument at $n=4$ only gives $d\ge3$. Conditional on the isotropic injection, $2(n-1)\le d$ permits $G_{25},G_{32}$ at 4 and only $G_{32}$ of those two at 5. For the real exceptional types $6\le n\le d+1$ gives $2+3+4=9$ pairs.

The relevant intersections $[(\phi_\mu^*\theta^\vee)^k h^{n-1-k}]_{P_b}$ have degree $2k$ in the moving class under linear dependence of the maps up to translation. Thus $n=4$ reaches degree six, while degree eight needs $n\ge5$. [Example 11](https://arxiv.org/pdf/2612.50916v1#page=26) is the **$n=5$** LSV $OG_{10}$ case. Given its stated images and a common linear normalization, the Fano surface forces the cubic intersection to vanish for minuscule weights and the four-dimensional theta image gives positivity for roots. Weyl invariance then forces a multiple of the displayed $E_6$ sextic. The orbit calculation does not prove those images, fix the geometric scale, or supply the missing cubic-vanishing, integrality and Riemann–Roch constraints. In particular the $E_8$ scalar identity alone leaves the $n=4$ case undecided.

## 7. Reproduction and disposition

I read every line of the original draft's discovery map (101 lines), draft verifier (1,145 lines) and draft results JSON (288 lines). The original writes next to itself, so I ran a byte-identical copy in temporary storage. All regenerated JSON files matched the supplied file. The replacement imports no draft code or results. It uses only the standard library and prints deterministic JSON. AST inspection found zero float literals, `float` calls or bare assertions in either verifier. All true divisions in the replacement operate on fractions.

| Original Python lines | Audit coverage |
|---|---|
| 1–121, 209–282, 982–989 | Exact arithmetic, LP dual and primal, full tail proof and compact baseline |
| 125–206, 283–402, 991–1015 | Both cap axes, independent 17-cube coverage, packing and profile counterexample |
| 405–487, 916–973 | Paper U correction, cycle recursion, collision arithmetic and spectrum |
| 493–650, 1017–1043 | Model identities, integer controls, original plots and global divisor sweep |
| 656–761, 1045–1069 | Fixed temperature, all Gibbs cells and matched controls |
| 767–913, 1071–1086 | Reflection orbits, invariant dimensions and geometric scope |
| 1089–1145 | Serialization, exit status and hashes |

**Shipped files, relative to `studies/graham_pebbling_n1258_d17_comb_weyl/`**

- `README.md`
- `PROOF_AND_AUDIT_REPORT.md`
- `verify_graham_pebbling_n1258_d17.py`
- `audited_results.json`

Python 3.14.8. All six executions exited 0. The original reported 8/8 and 7/7 in each mode. The letters identify full SHA-256 values shared across modes.

| Invocation | Original stdout | Original JSON | Audited stdout and JSON | stderr each |
|---|---|---|---|---|
| `python3 -I -B` | A | B | C | 0 B |
| `python3 -I -O -B` | A | B | C | 0 B |
| `python3 -I -B -W error` | A | B | C | 0 B |

| Object | SHA-256 |
|---|---|
| A | `0ab7785090e5e7378d74729326a9464c18452f1d7bdc057294069b9bf931814a` |
| B | `65d02d4d71dc7ec282f2bd47512a29dbfd18a6f5dc3a310853b2f8636b3ada9e` |
| C | `5c06e5358bf865a7cbf7e0041649004fc1c2e656e16bad05693c9c5bcaffdcaa` |
| Empty stderr | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Original source | `6e0cefaa8796e870decf743907bef0b191029a577845f7bac09e8892b7adf064` |
| Audited source | `4df6bb205b630c9153e8010851ac22f8a7ed2e3cc7d0ed64b0479a1731444836` |
| Original canonical payload, excluding digest field | `8fe375a0bd2fda3e43e42388e13787020015a93475b0e5798ea918c3f304d094` |

Six in-memory mutations under optimization were rejected individually. They removed the common bit, duplicated a diagonal mark, increased the losing pile by one, altered a red step, changed a rival answer, and perturbed a fundamental weight. No original file, Git repository, PR or external post was changed.

**Release recommendation — SHIP_WITH_REPAIR.** Ship the corrected statements with their proof boundaries. The 140-mask certificate resolves the original optimality question negatively even if the independent shorter-lift proof is reviewed separately.
