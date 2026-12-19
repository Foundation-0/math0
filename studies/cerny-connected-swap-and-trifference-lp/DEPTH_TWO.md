# The last token and the projected fourth moment

Once a token is already at the merge target, why charge it the distance back to the source? Removing that trip gives an exact reset formula even when the two sites are far apart. A related overcount occurs in the fourth moment. Keeping the sizes of the components that contribute to each projected sum gives the sharp uniform constant $55/18$ at $t=1/2$.

This addendum uses the conventions of the [study](README.md). The two proofs are independent.

## Which token pays for a reset?

### The terminal pair

Take a connected simple graph $G$ on $Q$ with $n\ge2$ vertices. Each edge transposition costs one letter. The only other letter $c$ sends $u$ to $w\ne u$ and fixes everything else. Write $d$ for graph distance, $k=d(u,w)$ and $\sigma(u)=\sum_{x\in Q}d(x,u)$. A shortest reset stops as soon as one token remains. Its last step has to be $\{u,w\}\to\{w\}$.

The starting configuration therefore owes one fewer trip to $u$ than the sum of distances suggests. In particular,

$$
\operatorname{rt}(Q)=n-1+\sigma(u)-k.
$$

The adjacent case is $n-2+\sigma(u)$. Already on the four-vertex path, $0\mapsto2$ costs seven letters, one fewer than the adjacent formula predicts.

### A distance function on every nonempty subset

For a singleton put $D(S)=0$. For $|S|\ge2$ put

$$
h(x)=\min\{1,d(x,w)-d(x,u)\},\qquad
D(S)=|S|-1+\sum_{x\in S}d(x,u)+\min_{x\in S} h(x).
$$

**Claim.** The shortest word resetting $S$ has length $D(S)$.

To see what the minimum does, choose one token to supply the final $w$. It can travel to $w$ directly or reach $u$ and use $c$ once without a collision. All other initial tokens are charged their distance to $u$. Thus we minimise over the choice of one token charged $\min(d(x,w),d(x,u)+1)$ while each remaining token costs $d(x,u)$. Each cost is 1-Lipschitz along an edge. The whole expression is positive off singletons.

### The two directions of the Bellman equation

One swap moves at most one occupied site into a vacancy. Transport an optimal assignment back across that swap to obtain $D(S)\le 1+D(Sa)$. If $u$ is absent, $c$ fixes the set. If $u,w$ are both present, the minimum correction is $-k$ because of the triangle inequality, and it persists when $u$ disappears. The drop is one, including the last pair of cost one. On a nonsingleton containing only $u$ of the two, the distance sum increases by $k$ and the new correction is $-k$. The old correction was at most one. This proves the directed inequality for every letter. Telescoping proves the lower bound.

For descent, first suppose $w$ is occupied. If $u$ is occupied too, merge. Otherwise choose any other token $x$ and a shortest path from $u$ to $x$. Transfer the occupation of $x$ to $u$, restoring every internal site. In detail, list the occupied indices along the path as $i_1<\cdots<i_s$ and put $i_0=0$. Move the token at $i_j$ down to the now vacant $i_{j-1}$ in increasing order of $j$. The gaps are empty and the total is $i_s=d(x,u)$ swaps. This works even when $w$ is internal. Now merge. Repeating spends $|S|-1$ merges and precisely the sum of distances excluding $w$.

If $w$ is empty and the minimum correction is below one, choose a minimiser $x$ closest to $w$. At a vertex $y$ on a shortest path from $x$ towards $w$, the decrease in $d(\cdot,w)$ is at least the decrease in $d(\cdot,u)$. Thus $h(y)\le h(x)$, and the tie rule makes the path ahead empty. Slide $x$ to $w$. If instead the correction is one, take a token nearest $u$, slide it there along the vacant geodesic and use $c$ to supply $w$. A shortest route to $u$ in this case cannot pass through $w$, since that would give correction $-k$. Both constructions pay exactly the chosen destination cost. The occupied-$w$ argument finishes the reset.

Every step on a word of length $D(S)$ must use the full unit of allowed descent. Thus $D(S)=1+\min_a D(Sa)$ off the goal. This also explains why knowing a lower potential at all subsets and attaining it from $Q$ need not give equality everywhere for that particular potential.

### Where the path enters

For an edge merge the simpler potential $\Phi(S)=|S|-2+\sum_{x\in S}d(x,u)$ off singletons differs from $D$ by $1+\min h$ in the sense that $D-\Phi=1+\min h$. It is a valid lower potential, tight exactly when some occupied vertex has a geodesic to $u$ through $w$. On a star with centre $u$ and another leaf $v$, $\{u,v\}$ costs three and $\Phi$ gives one. On the path rooted at an endpoint with $w$ next, every nonsingleton qualifies. This recovers the formula with $d(x,u)=x$.

Sort the distances from $u$ as $d_0\le\cdots\le d_{n-1}$. Each $d_i\le i$ since a shortest path to depth $d_i$ has a vertex at every smaller depth. Equality in the sum forces exactly one vertex at each depth. Consecutive layers must be linked and no edge can skip a layer. This is precisely the path rooted at an endpoint, up to relabelling. At fixed $k$ the maximum is $n(n+1)/2-1-k$, attained there by taking the vertex at depth $k$. One can also write $\sigma(u)=\sum_{j\ge0}(n-|B_j(u)|)$ with closed metric balls.

### What changes when a permutation follows the merge?

Let $f$ have unique collision pair $p,q$ with image $r$. For a weight $a$ on vertices consider the trial potential

$$
P(S)=|S|-1+\sum_{x\in S}a(x)-a(p)-a(q)
$$

off singletons, and zero on singletons. This gives the last pair cost one. Edge-Lipschitz weights handle swaps. Set $\delta_x=a(x)-a(f(x))$. The remaining drop tests are exact.

* On a noncolliding nonsingleton the drop is $\sum_{x\in S}\delta_x$.
* On $S=\{p,q\}\cup E$ with $E$ nonempty and disjoint from the pair it is $1+a(p)+a(q)-a(r)+\sum_{x\in E}\delta_x$.

Either quantity above one rules out this dual certificate. On the path $0,1,2,3$ with $a(i)=i$, take $f=(2,2,3,1)$ in image notation. The set $\{0,1,3\}$ goes to $\{1,2\}$ and the potential drops by two. The upper-bound strategy can fail independently. For $f=(2,2,1,3)$ the post-compression set $\{2,3\}$ needs five letters to merge, exceeding the allowance of two holes plus two. Indeed its occupied index sum must fall from five to one before the last letter, at most one per step. Four swaps suffice. This set occurs by compressing $\{0,1,3\}$, reachable from the full set. Nevertheless the full threshold is eight.

**A non-idempotent all-size family.** Take a geodesic $u,w,r$ of length two. Send $u,w$ to $r$, send $r$ to $w$, and fix the other vertices. The reset threshold is $n-2+\sigma(u)$. In the drop tests put $p=u,q=w,a(x)=d(x,u)$. Away from the pair only $r$ contributes, by one. The two tests therefore both pass. For attainment start with $f$, keeping $w,r$ occupied. For each token outside these sites transfer it to $u$ by the gap procedure above, restore both sites and apply $f$. The occupied triple then returns to $\{w,r\}$ on those sites. Finally slide $w$ to $u$ and $r$ to $w$ and merge. There are $n-1$ merging letters and $\sigma(u)-3+2$ swaps. This proves sharpness on paths for a letter whose double image is outside the collision pair.

For comparison, if $f(p)=f(q)=q$, every chosen compression leaves $q$ occupied. With $h$ holes and $p$ empty, the radius-$h+1$ ball about $p$ has at least $h+2$ vertices while two or more tokens remain. It contains a token other than $q$. The same gap procedure restores $q$ and reaches $p$ in at most $h+1$ swaps. Including the first application gives at most $1+\sum_{h=1}^{n-2}(h+2)=n(n+1)/2-2$. This argument even allows further collisions. The four-state obstruction shows why its round budget cannot simply be carried over.

### Which generators really give clique moves?

An oriented 3-cycle changes a subset by at most one exchange in its support. Consequently the clique distance gives a lower bound. To use the same *upper* construction one needs the required exchanges. With both orientations available the nontrivial occupancy patterns have either a unique token or a unique vacancy. Either can be sent to either other site in one of the two orientations. The subset transitions, ignoring loops, are exactly those of the three transpositions. The entire distance formula therefore holds under inverse closure, including non-edge merges.

With just $(0\ 1\ 2)$ and $0\mapsto1$, the clique prediction is three. The first effective letter leaves $\{1,2\}$. One cycle gives $\{2,0\}$, a second gives $\{0,1\}$ and the merge finishes. The merge fixes the first pair and sends the second back. Thus four is minimal. Inverse closure is sufficient, and the exact issue is availability of descending moves. This example refutes the unconditional extension.

The file `BellmanCore.lean` isolates the implication used here. A natural-valued cost vanishes on goals and drops by at most one everywhere. In a specified invariant region, zero implies a goal and every positive cost admits a successor in the region of cost one less. Induction on a word bounds every reset from below. Induction on the cost constructs an attaining word. For the subset formula take the whole nonempty domain. For a restricted construction one can use the states on attaining runs. The graph and routing hypotheses are supplied by the arguments above. Only the abstract implication has been formalised. The file imports just `Init`, and the three axiom reports for `lower`, `attain` and `shortest` are empty.

### Finite coverage

The tree search decodes every labelled Prüfer string. At a root the sorted tuple of the child encodings determines the rooted tree by matching equal subtrees recursively. Minimising over roots gives an unrooted key. For each representative it checks every ordered pair and every nonempty subset by reverse breadth-first search. Multiplicities give labelled counts. The arbitrary rank search separately marks every edge-mask orbit under all vertex permutations, keeps connected graphs, picks the collision pair and injects its $n-1$ blocks into the vertices in all $n!$ ways. Each threshold here uses forward search.

| $n$ | Tree shapes | Labelled non-edge maps on trees | Subset comparisons, all targets on representatives | Connected graph shapes | Rank-$n-1$ searches | Maximum |
|---|---|---|---|---|---|---|
| 4 | 2 | 96 | 360 | 6 | 864 | 8 |
| 5 | 3 | 1,500 | 1,860 | 21 | 25,200 | 13 |
| 6 | 6 | 25,920 | 11,340 | 112 | 1,209,600 | 19 |
| 7 | 11 | 504,210 | 58,674 | separate tree reduction | see below | 26 |

At seven vertices the computation uses every singular map on each tree representative. For a partition into fibres and range $R$ of size $b$, define $e(S)$ as the least $d(i,p)+d(j,q)$ over distinct tokens $i,j$ and distinct inputs $p,q$ in a common fibre. This equals the cost to occupy a collision pair. Following the final two tokens back gives the lower bound. For the upper bound, by the triangle inequality an already occupied target can be assigned to itself without increasing cost. Leave unassigned tokens in place. Route the two assigned units along shortest paths. The resulting integral flow has divergence equal to initial minus desired occupancy. Whenever a surplus remains, a positive-flow path leads from a surplus to a deficit. Somewhere on it an occupied site precedes a vacancy. Swap there and subtract that unit of edge flow. This preserves the divergence equation and decreases total flow. Stop once the target occupancy is reached.

A bound independent of the block-to-range bijection is

$$
 b+\sum_{j=2}^{b}\max_{S\subseteq R,\ |S|=j}e(S).
$$

Apply the singular map first and then route to a collision before every further application. Every resulting image lies in $R$ and skipped sizes save cost. The program generates partitions in order of first appearance of their blocks. It counts all $b!$ bijections when the bound suffices and otherwise searches each map. Of $11(7^7-7!)=9,003,533$ cases, 8,935,853 pass by routing and 67,680 by search. The maximum is 26. Just 1,164,240 of the total have rank six. Adding edges cannot increase the threshold, so the tree reduction suffices for the maximum over connected transposition graphs. The unrestricted all-size upper bound for arbitrary singular letters remains open here.

Finally the cycle search uses every subfamily of transpositions and oriented 3-cycles on three and four vertices whose supports connect, with every ordered clique-edge merge. Of 162 and 189,792 cases respectively, 24 and 11,520 strictly exceed the clique prediction. All 66 and 10,464 inverse-closed cases attain it.

## What the projected sum remembers

### Three constants with different quantifiers

A ternary code $C$ of length $n\ge1$ is trifferent if each triple of distinct words has a coordinate with all three symbols. Embed the alphabet as the nonzero vectors of $\mathbb F_2^2$. On the product group use the sum $[x,v]$ of the coordinate determinants and let $|v|$ count nonzero blocks. For complex weights with $A=\sum_x |a_x|^2>0$, put $S(v)=\sum_x a_x(-1)^{[x,v]}$. At $t=1/2$ define

$$
 F(C,a)=\frac{\sum_v 2^{-|v|}|S(v)|^4}{3^n A^2}.
$$

**Result.** The best constant uniform in $n,C,a$ is $55/18$. For every $n\ge2$ the bound below gives $F<3$, and uniformly as $n$ grows it gives $F\le5/2+o(1)$. The exact asymptotic supremum is undetermined.

The line $C=\{0,1,2\}$ with unit weights has one Fourier value 3 and three of magnitude 1. Hence $(81+3/2)/27=55/18$. This alone precludes a uniform bound below three. The earlier estimate $9$ bounds the whole expression. The numbers $10/3$ and $28/9$ refer to the distinct-pair contribution before adding the diagonal. Treating them as estimates of the same finite-length quantity would leave a gap in the proof.

### The feasible point and the optimum

Let $M=|C|$, and let $A_i$ now denote the mean number of words at distance $i$ from a word, including $A_0=1$. Use the relaxation

$$
 A_i\ge0,\quad \sum_i A_i K_j(i)\ge0\quad(1\le j\le n),\quad
 \sum_{i\ge1} A_i 2^{-i}\le1,\qquad \max\sum_i A_i.
$$

Here $K_j(i)=[z^j](1+2z)^{n-i}(1-z)^i$. For actual codes the harmonic inequalities follow by summing $|\sum_{x\in C}\chi(x)|^2/M$ over characters of $(\mathbb Z/3)^n$ with support size $j$. At a coordinate the two nontrivial characters sum to 2 on a zero difference and to $-1$ otherwise. This gives the stated coefficient. The box inequality follows by averaging the pointwise bound in the next section.

Summing the generating function against $\binom ni2^i$ gives $(1+2z+2(1-z))^n=3^n$. Thus the choice $A_i=\binom ni2^i/(2^n-1)$ for $i>0$ gives every positive-degree sum $K_j(0)(1-1/(2^n-1))$. It saturates the box constraint at total mass

$$
 M_*=1+\frac{3^n-1}{2^n-1}.
$$

This is a feasible **lower bound on the LP optimum**, strictly smaller than that optimum in the four comparisons below. It prevents this relaxation from proving an exponential base below $3/2$. The assertion is confined to the displayed constraints. Extra inequalities derived from triples can still be written in pair variables.

There is an exact loss of information even for integer data. The two sets $\{000,110,220\}$ and $\{000,110,101\}$ have every pair at distance two. The former has a rainbow and the latter uses only two symbols. Even the full distance matrix, hence also $K_1,K_2$ and every higher distance harmonic, agrees.

### The sharp row recurrence

Let $R_b(x)=\sum_{y\ne x} b^{-d(x,y)}$ for Hamming distance $d$. Forbid one of the other two symbols independently in every coordinate of $x$. At most one further word survives, since three survivors would have no rainbow. This proves $R_2(x)\le1$. In particular $R_3(x)\le2/3$ and, without a distance-one neighbour, $R_3(x)\le4/9$.

When $M\ge4$, two distance-one neighbours would have to complete a ternary line with $x$ by trifference. No fourth word can be rainbow with every pair from the line. With a unique such neighbour $y$ at coordinate $i$, every remaining word has the third letter at $i$. Delete $y$ and puncture $i$. These remaining words cannot coincide with one another after puncturing, and coincidence with $x$ would have completed the line. No remaining triple could have used $i$ as a rainbow. Every remaining distance from $x$ drops by one.

Consequently $R_3(x)=(1+R_3(x'))/3$ in this branch, with the primed row taken in the punctured code. The exact maximum over lengths obeys

$$
 r_3=2/3,\qquad r_m=\max\{4/9,(1+r_{m-1})/3\}
 =1/2+\frac{1}{6\cdot3^{m-3}}\quad(m\ge4).
$$

Indeed prefix a distinguished word by 0, its copy by 1 and all the other words by 2. Triples containing the copies split in the prefix and all others inherit a rainbow. Starting from a line attains the recursive branch at every size. For $m=1,2$ take $r_m=(m-1)/3$. The analogous upper bounds used below for $R_5$ are $s_m=(m-1)/5$ through size three and $s_m=7/25$ thereafter. A close neighbour costs $1/5$ and leaves at most half the box budget at distances at least two, costing at most $(2/5)^2/2$. Without that neighbour the entire cost is at most $4/25$.

The successive coefficients $2(1+r_m)$ for $m=3,4,5,6$ are $10/3,28/9,82/27,244/81$. The fixed row is $1/2$ and the fixed coefficient is three. More steps of this scalar argument cannot take the limit below three. The next step changes the inequality applied *before* the row estimate.

### Retain the components of the projected graph

Scale to $A=1$ and put $p_x=|a_x|^2$. Keep coordinates $I$ independently with probability $1/2$, writing $k=n-|I|$. Put $B=\sum_x a_x^2$ and $R_v=\sum_{x\ne y,\ x_I+y_I=v}a_xa_y$ over ordered pairs. A frequency survives with probability $2^{-|v|}$. Squaring $S$, then applying character orthogonality on the retained product, gives

$$
 F=3^{-n}\mathbb E\,4^{|I|}\sum_v |R_v+\mathbf 1_{v=0}B|^2 .
$$

For fixed $v$, join distinct words with projected sum $v$, ignoring isolated vertices. At a nonzero retained block of $v$ all incident words use the same two possible letters. At a zero block the two ends of each edge agree. Thus any third incident word forms a rainbow with the edge on an omitted coordinate. For an edge choose a forbidden symbol on each omitted coordinate avoiding its endpoints. Every third incident word hits a forbidden symbol. The resulting avoidance column on incident words is exactly the edge incidence column.

Over $\mathbb F_2$ these columns come from the $k$-fold tensor power of the three-symbol inequality matrix, by selecting or repeating rows. This matrix has rank two because the three rows sum to zero and two are independent. A forest has independent incidence columns by deleting leaves. Hence for **each** $v$ the nontrivial components $H$ satisfy

$$
 \sum_H (|H|-1)\le2^k.
$$

The coarser consequence $\sum_H |H|\le 2^{k+1}$ leads by Cauchy over incident vertices to $\sum_v |R_v|^2\le 2^{k+1}(1+X)$, where $X=\sum_{x\ne y,\ x_I=y_I}|a_xa_y|$. Indeed for each $x$, grouping its neighbours by projected label gives a sum of squared absolute neighbour sums at most $\sum_z(\sum_{y_I=z}|a_y|)^2=1+X$. Averaging with $4^{|I|}2^k/3^n$ gives coefficient $2(1+r_M)$. Applying the triangle inequality for the diagonal gives $(\sqrt{2(1+r_M)}+(5/6)^{n/2})^2$. Replacing the row by one and the diagonal factor by one gives nine.

Instead keep the $|H|-1$ in Cauchy's inequality. If $T_H$ is the ordered contribution to $R_v$ from component $H$, then

$$
 2^{-k}|R_v|^2\le\sum_H \frac{|T_H|^2}{|H|-1}.
$$

Write $L_x$ for the size of the projection fibre of $x$. For $v\ne0$ each component is complete bipartite on two fibres of sizes $a,b$, since adding $v$ interchanges their labels. Cauchy on its $2ab$ ordered pairs gives coefficient $2ab/(a+b-1)$ on each $p_xp_y$. We have

$$
 \frac{2ab}{a+b-1}\le 2+\frac{a+b-2}{2},
$$

since clearing denominators leaves $(a-b)^2+a+b-2\ge0$. At zero the component is a clique on $l\ge2$ vertices. Cauchy on $l(l-1)$ ordered pairs gives coefficient $l$, **one less** than substituting $a=b=l$ on the right. Summing the component bounds gives

$$
 2^{-k}\sum_v |R_v|^2\le
 \sum_{x\ne y}p_xp_y\left(2+\frac{L_x+L_y-2}{2}-\mathbf 1_{x_I=y_I}\right). \tag{1}
$$

This is the point at which a third word enters the cost of a pair. The fibre size counts words sharing a projection with one endpoint. The forest estimate has already used the rainbow condition on an edge and a third incident word.

### Average twice, keeping the diagonal

The measure weighted by $4^{|I|}2^k/3^n$ has mass one and omission probability $1/3$ per coordinate. Under it $\mathbb E(L_x-1)=R_3(x)$ and $\Pr(x_I=y_I)=3^{-d(x,y)}$. Writing $H_2=\sum_x p_x^2$, the averaged right side of (1) becomes

$$
 2(1-H_2)+\sum_x p_x(1-p_x)R_3(x)
 -\sum_{x\ne y}p_xp_y3^{-d(x,y)}.
$$

For the diagonal and cross term use $|B|\le1$ and $|R_0|\le X$ **before** averaging. The weight $4^{|I|}/3^n$ now has mass $(5/6)^n$ and, after normalisation, omission probability $1/5$. The extra cost is at most

$$
 (5/6)^n\left(1+2\sum_{x\ne y}|a_xa_y|5^{-d(x,y)}\right)
 \le (5/6)^n(1+2s_M),
$$

using $2|a_xa_y|\le p_x+p_y$. Finally $H_2\ge1/M$ and $3^{-d(x,y)}\ge3^{-n}$. Thus for every complex weight vector,

$$
 \boxed{F\le (2+r_M-3^{-n})(1-1/M)+(5/6)^n(1+2s_M).} \tag{2}
$$

To check the small lengths without any assumption about optimal codes, discard the least frequent symbol at one position and puncture it. At least $\lceil2M/3\rceil$ words remain. When there are at least three, no two can coalesce since the position had only two symbols. This gives upper bounds $3,4,6,9,13,19,28$ by successive multiplication by $3/2$ and flooring. Maximising (2) over every integer size up to each bound gives the following exact values.

| Length | Maximising size for (2) | Majorant |
|---|---|---|
| 1 | 3 | $55/18$ |
| 2 | 3 | $319/108$ |
| 3 | 6 | $5755/1944$ |
| 4 | 9 | $933373/314928$ |
| 5 | 13 | $71993917/24564384$ |
| 6 | 19 | $50417866783/17448270912$ |
| 7 | 28 | $240036307752517/84352288228992$ |

For $M\ge3$, $M-1\le15\cdot3^{M-3}$ by induction, so $(2+r_M)(1-1/M)\le5/2$. This also holds for the two smaller sizes. As $s_M\le2/5$, the bound is at most $5/2+(9/5)(5/6)^n$, already $544685/186624<3$ at length eight and decreasing thereafter. Together with the line this proves the stated sharp uniform constant. The argument leaves the exponential normalisation $3^n$ unchanged.

### Exact triple constraints at finite length

The following comparison uses the actual forbidden triples. It solves a finite integer problem, without equating it to a relaxed three-point program.

| Length | Uniform feasible mass | Pair LP optimum | Maximum trifferent size | LP minus maximum |
|---|---|---|---|---|
| 3 | $33/7$ | $6$ | 6 | 0 |
| 4 | $19/3$ | $9$ | 9 | 0 |
| 5 | $273/31$ | $63/5$ | 10 | $13/5$ |
| 6 | $113/9$ | $423/23$ | 13 | $124/23$ |

The verifier eliminates $A_0$, writes the remaining inequalities as $Bx\le b$ with the negated harmonic rows first and the box last, and checks $x,y\ge0$, primal feasibility, $B^Ty\ge\mathbf 1$ and $\mathbf{1}^Tx=b^Ty$. Adding one recovers the optimum. The certificate includes both vectors and attaining codes for the integer problem.

For the triple search, first enumerate every nonempty code through length three by intersecting the allowed third-word masks for every new pair. The counts are 7, 102 and 4,770. To reconstruct a code of size $m$ one coordinate longer, split the retained punctured code into classes $A,D$ for two symbols. Add a smallest class $J$ of size $k$ for the third symbol. All three classes are nonempty at the sizes searched because the desired size exceeds the preceding length's upper bound. Enumerate every split with $k\le |A|\le |D|$, identifying complementary equal splits.

A new suffix must make a rainbow with each same-class pair from $A$ or $D$. Pairs across $A,D$ already separate from it in the added coordinate. Each further member of $J$ must also make a suffix rainbow with each pair involving a previous member of $J$. These are exactly the outstanding triples. Two words in $J$ cannot share a suffix. The search keeps increasing suffix indices inside $J$ and only identifies codes by row order, coordinate permutations and independent symbol relabellings. Any discarded representative can therefore be recovered by a symmetry of the extension problem.

* Retaining at least $\lceil2m/3\rceil$ words reduces sizes 7 through 9 at length four to sizes 5 and 6 at length three. The bound nine and a witness give equality.
* Eleven at length five would retain eight or nine. None of 428 splits extends. Ten retains seven through nine and yields five representatives.
* Fourteen at length six would retain exactly ten. None of 1,680 splits extends. Extending size ten also supplies a witness of size thirteen. For thirteen, size nine could also have been retained, so the witness search makes no classification claim.

Larger sizes are excluded by taking subsets. As a separate check on higher moments, in the ordered list $000,011,102,121,212,220$ indexed from zero the embedded sums satisfy $x_0+x_4+x_5=x_1+x_2+x_3$. Over all length-three codes there are 360 repeated sums beyond the first among unordered triples of distinct words, also 360 equal-sum pairs. Thus a sixth-moment argument assuming distinct triple sums is unavailable. Equation (1) needs no such assumption.

For an independent numerical identity check in exact arithmetic, the verifier expands both the character sum and all projected pair sums at unit and increasing positive integer weights on the small census and on the length-four through length-six witnesses. It checks 77,388 weighted projections, including forest sizes and (1). The argument for arbitrary complex weights is the proof above.

## Replay

Run `python3 -I -B verify_depth_two.py` in this directory. It writes [the exact certificate](DEPTH_TWO_CERT.json). The digest printed at the end covers the payload encoded as compact, key-sorted JSON. The manifest covers the entire file. Run `lean BellmanCore.lean` separately to inspect the axiom reports.
