# Uniform odd-girth bound 1152/577 and cut-row redundancy

## Findings and scope

Notation: $D_2(G)$ is the minimum number of edges whose deletion makes $G$ bipartite, and $N$ is the number of vertices. The proof in Section A works with probability weights and the quantity $F$, where $1/F$ plays the role of total mass. The five findings below are separate.

1. **Uniform bound (proved, N1).** For odd girth at least $2k+1$,
$$D_2(G)\le {1152\over577}\,{N^2\over k^2}.$$
The proof uses a degree threshold and reversal of a sampled pair. The same induction using the flip base alone gives the earlier constant $2$, that is $D_2(G)\le 2N^2/k^2$. The weakened base alone gives only the form $2/(k+4/5)^2$ discussed in Section A.
2. **Comparison with the peeling bound.** Komlós (Combinatorica 17, 1997) peels breadth-first balls and pays the whole interface. His proof gives the explicit coefficient $2e\approx5.4366$ in these units, with $e$ Euler's number. The present argument improves $2e\to2\to1152/577$. This reading of the source is from its Section 3 and was not re-derived here. No earlier all-$k$ coefficient was found in the sources checked, so the scope tag is N1, limited to those sources.
3. **Cut-row redundancy (exact).** In a cut system closed under parity replacement, the proposed ball rows are redundant: they are exact nonnegative combinations of the cut, conditional-price and stationarity rows already present.
4. **Five-colour certificate (reused control from [#311](https://github.com/Foundation-0/math0/pull/311)).** The pinned certificate copied into `data/` checks exactly at $1/121$ (1,359 orbits, 190 tight, 234 positive pivots). The original four-colour cut list and its claimed numerical optimum are not available, so that bracket stays unverified. An explicit restored cut, $5/686$ against $1/98$, defeats a restricted witness.
5. **Six-point and five-point probes (negative decisions).** A Clebsch-graph witness with $F=3/64$ blocks the targets $1/22$ and $2/47$ in the declared six-point LP. A padded five-point LP admits $2/75$ and so fails $1/60$.

No claim here settles either open graph problem or establishes priority. Every numerical statement is exact (integers and fractions); there is no floating-point sweep in this study. The sparse-half test (Section C) is an exhaustive check on circulants and generalized Petersen graphs plus a 384-graph sample, not a full enumeration.

## Stopping points

|Topic|Obstacle|Change of representation|Reversal or quotient|Checkable stopping point|
|---|---|---|---|---|
|Uniform constant|A scalar profile is feasible but omits the vertex flip constraint.|Sum the two interfaces of a sphere and charge the excess to its neighbours.|Reverse the two sampled vertices at a degree threshold.|The two-variable LP has matching primal and dual values below.|
|Colour cutoff|The legacy certificate header says four colours but uses five. No four-colour solve is available.|Positive walks put the root in colour 2. Use indicators of crossing the ball.|Average the two replacement cuts and eliminate stationarity.|Exact nonnegative row decomposition. A restricted witness at $1/98$ fails a restored cut at $5/686$.|
|Small sampled cost|A numerical search penalised excess density, skipped the lower endpoint and used random edge rejection.|Constrain ordered edge mass and keep its derivative.|Use a mixture of active cut gradients. Test its moments against an actual labelled distribution.|A diluted cycle beats the sample. A Clebsch distribution blocks both targets in the declared six-point LP.|
|Other tight cases|Parameter tuples can repeat a graph. Odd orders use a fractional last point.|Replace cardinality by mass and use a degree-dependent pad.|Collapse identical neighbourhoods. Rotate independent sets on the quotient.|75 tight tuples have cycle quotients. A geometric mean argument classifies equality in the cycle-mappable class. The padded LP admits $2/75$.|
|Irregular graphs|Equal cardinality need not balance incident degrees.|Balance degree volume or optimise a corrected half cost.|Exchange a half and its complement.|An exact signed correction and $C_7$ plus one isolate separate the claims.|

## A. From scalar growth to a two-root bound

Use probability weights $x$ on a finite simple graph. Edge costs count each edge once with weight $x_u x_v$. Maximise the minimum monochromatic cost $F$ over the simplex, and work on the positive support. Uniform weights give the desired comparison. Assume $F>0$. At the maximum, the projected gradients of the active quadratics have zero in their convex hull. Strict separation would give a common improving tangent direction, and the finitely many inactive cuts have slack. Hence a mixture of minimum cuts has expected same-side neighbour mass $2F$ at each vertex, by taking the weighted mean. Flipping a single vertex in each minimum cut gives degree at least twice its same-side mass. Thus every supported degree is at least $4F$.

An odd closed walk contains an odd cycle no longer than itself. Distance spheres below radius $k$ are independent. Recolour a ball of radius $i<k$ by distance parity in either orientation. Minimum cost implies its old touching monochromatic cost is at most half the boundary cost $e_i$. Its expected touching cost is $FW_i$ plus half the expected monochromatic boundary cost, by summing degrees inside. Hence $2FW_i\le e_i\le s_i s_{i+1}$.

### Why the old induction stops

In units of $F$, let $s_0=0$ formally and $s_{2m-1}=s_{2m}=2m$. Then $W_{2m}=2m(m+1)$ and $W_{2m-1}=2m^2$. Both products equal $2W_i$ at their respective interfaces. AM-GM is exact only on the equal pairs. The limiting normalisation is $k^2/2+O(k)$. The profile satisfies the weakened base $s_1\ge2$ and violates the flip base $s_1\ge4$.

With only the weakened base, $W_1\ge2$, $W_2\ge4$ suffice for $W_i\ge(i+4/5)^2/2$ for $i\ge1$, by $W_{i+1}\ge W_{i-1}+2\sqrt{2W_i}$. This gives $2/(k+4/5)^2$ for free. The flip base gives $W_1\ge4,W_2\ge6$ and hence $(i+1)^2/2$ by the same induction.

On a uniform cycle of length $g=2k+1$, a cheapest cut leaves one edge. The ball contains $2i+1$ vertices and has two boundary edges, giving ratio $(2i+1)/g$ and maximum $(2k-1)/g$. Between positive consecutive quotient distances there are two matched arms out of four possible pairs. This gives density $1/2$ for balanced quotient classes. A single vertex in a nontrivial blow-up has twins at distance two. Its first interface after the neighbourhood need not have density $1/2$. In the positive-walk convention with an entire twin class at distance two the density there is $4/6$. Arbitrary unequal class masses also change the ratio. There is no universal pointwise strict density bound, as a path of complete layers shows. The new invariant excludes simultaneous near saturation.

### The exact LP

Continue measuring masses and degrees in units of $F$, so total mass is $M=1/F$ and edge masses are in units of $F^2$. For this proof use **shortest positive walks**. The root moves from layer zero to layer two by backtracking, $s_0=0$, and the first ball is just the neighbourhood. It is independent and its boundary goes to layer two. Larger balls are unchanged. Thus the flip base and recurrence apply, including $W_2\ge6$.

At each root and $1\le i<k$, set
$$t=i+1/2,\quad a=s_i,\quad b=s_{i-1}+s_{i+1},\quad c_i=2a+b-4t.$$
All neighbours of layer $i$ lie in those two layers. Its summed degrees satisfy
$$ab\ge e_{i-1}+e_i\ge 2(W_{i-1}+W_i)\ge 2t^2.$$
Take $e_0=0$ and use $W_1\ge4$ separately at $i=1$. Thus $c_i\ge0$. Summation costs at most
$$\sum c_i\le4M-s_1-s_{k-1}-3s_k-2(k^2-1)\le4(M-M_0)=z,\qquad M_0=(k^2+k-1)/2,$$
since $s_{k-1}+s_k\ge2k$.

Call degrees above $k$ high and let $h$ be their fraction of total mass. Let $H_i$ be high mass in a layer. When $4t\le k$, any high point forces $b>k$, so $2H_i\le c_i$. Set $r=\lfloor(k-2)/4\rfloor$, $L=(r+1)^2/2$ for $r>0$, else $L=0$. Average over a probability root. Reversing the pair shows
$$z/2\ge\mathbb E\sum_{i\le r} H_i
=\sum_{v\text{ high}}x_v W_r(v)\ge hL.$$
The positive-walk distance is symmetric, including a repeated draw. This is where independent one-root profiles lose validity.

For $t\ge3k/4$ we have $H_i\ge t/2-4c_i$. It suffices to treat $c_i\le t/8$. Write $u=a/t,v=b/t$. Then $2u+v\le33/8$ and $uv\ge2$, implying $u<4/3$ by $u+1/u\le33/16$. Hence $v>4/3\ge k/t$. If $H_i<t/2$, the degree sum divided by $t^2$ is at most
$$4u/3+(v-4/3)/2\le u/3+4/3+1/16<2,$$
a contradiction. Sum over those outer layers with $T=\sum_{1\le i<k,\ 4t\ge3k}t$. Then $hM\ge T/2-4z$.

Relax $hz\le z$. Minimise $z$ over $0\le h\le1,z\ge0$ with
$$z\ge2Lh,\qquad 17z+4M_0h\ge2T.$$
Multiplication by $2M_0,L$ and addition gives $(2M_0+17L)z\ge2LT$. Equality holds at $h=T/(2M_0+17L),z=2Lh$. This solves the stated relaxation exactly. The bound is $F\le1/(M_0+z/4)$. The first output line lists $k^2$ times this bound for every $k=3$ through 20 in order. At 20 it is $2020800/1062769<199/100$.

For $k\ge10$, $L\ge k^2/50$, $M_0\le11k^2/20$ and $T\ge k^2/8$ since at least $k/4-1/2$ terms each contribute $3k/4$ or more. Hence $z\ge k^2/288$ and $M\ge577k^2/1152$. The verifier checks smaller $k\ge3$. For $k=1,2$ the random cut bound $F\le1/4$ suffices.

## B. Colour and density tests

### Four versus five colours

For cutoff $c$, use colours $1,\ldots,c$ and 0 for longer walks. Let $X,Y$ encode membership in the positive-walk ball around $u$ of sampled endpoints $x,y$. For every auxiliary colour $t$ on $uv$, the orbit column summed over all orders is
$$[uv:t]\big([xy\in E][X\ne Y]-4FX\big).$$
The expectation is four times the requested row with its flag. The verifier constructs 12 columns across 461 four-colour orbits and contracts them against all rooted cycle draws. It also checks 20 five-colour rows directly. At $C_{11}$ every sign passes, and reversing the $(1,1)$ row fails for both cutoffs. Radius zero is absent in this convention. Radius four is invisible to cutoff three. The fifth colour also distinguishes distance four from longer pairs in all cut decisions and Gram flags. The certificate checks 1,359 orbits, 190 tight, 234 positive pivots and 11 blocks. The imported certificate's ten mutation controls (`python3 -I -B data/five_colour_certificate_check.py`) all reject.

**Exact redundancy test.** Condition on any unlabelled root-pair colour. For each orientation use the competing cut equal to parity inside and the labelled cut outside. Subtract the conditioned minimum-cost identity, then average. This gives $e_i/2$ minus the old touching cost. Add half the monochromatic boundary mass and the stationarity equality for the degree sum over the ball divided by two, with the sign that adds half the degree sum minus $FW_i$. The result is exactly the ball row. In four points that equality uses the three-point unlabelled key $(u,v,x)$ and free neighbour $y$. The two cuts are deterministic functions of the flags. Therefore adding these rows changes **no feasible value** in any system already containing those cuts, conditional identities and stationarity. This identity does not require solving an SDP.

**Direct smaller test.** Use all compatible patterns, actual flag Gram positivity, conditional price identities by labelled root type, unlabelled stationarity, and replacement cuts based on the two distances of a point to the roots. For root colour 0 coarsen both decision distances to cutoff two. For other colours use cutoff three. Allow independent side biases $-1,0,1$ in each cell. Missing cells in a witness have zero weight. Hold the unlabelled marginal fixed to uniform $C_{14}$ and rotate the alternating word of period seven. Two old edges are monochromatic, so $F=1/98$. Every rotation has that cost and the expected degree is constant. The exact competitor minima by root colour are
$$11/686,\quad1/56,\quad5/294,\quad5/392.$$
These are exhaustive since a coordinate without a loop can be pushed to an endpoint. The ball cap is $1/98$, attained, so the augmented optimum on this fixed marginal is exactly $1/98$. Even with free marginals the subsystem cannot reach $1/102$. This is a pseudo-solution for the rows, since the graph itself is bipartite. Restoring cutoff three for distant roots gives $5/686$, rejecting this witness. Thus it is **not** a dual for the historical solve. No four-colour solve or exact four-colour row library is available. I cannot certify its numerical value or infer the reason for its precise bracket. The redundancy result suggests pricing missing cuts before spending on another radius.

### Density window and the six-point LP

Write $\rho=x^TAx$, $d=Ax$. The balanced pentagon has $\rho=2/5$. A numerical search of this kind is vulnerable to omission of isolates and to a penalty in place of a feasibility test. Put weight $8/45$ on each pentagon vertex and $5/45$ on an isolate. Now $F=64/2025>5/178$ and $\rho=128/405$ is strictly inside. One odd edge is necessary and sufficient. Thus the sampled level is already exceeded. This example identifies a missed direction without reconstructing the search that produced the sample.

At an attained maximum on the positive support, use the epigraph variable for the minimum price and the two closed bounds on $\rho$. With $\lambda$ the upper multiplier minus the lower one, the active cut mixture has expected same-side degree
$$m_v=2F+2\lambda(d_v-\rho).$$
Indeed the active price multipliers sum to one by differentiation in the price variable. Subtract $2\lambda d_v$ and use the simplex normal, then take the weighted mean. At a nonconstant degree vector the density derivative has a strict inward tangent at either endpoint, and decreasing the price handles all active cuts. At a constant degree vector on an active endpoint a normal multiplier is not automatic. The unconditional Fritz John form is
$$\sum_j p_j m_{j,v}=2\alpha F+2\lambda(d_v-\rho),\quad p_j\ge0,\quad\sum p_j=\alpha\ge0,$$
with a nonzero multiplier system and complementary slackness. Do not divide by zero. In the open window an attained local maximum has $\lambda=0$ and the usual normalisation. A supremum may lie on the boundary. In the normal case the left side of the ball bound gains $\lambda\sum_{v\in B}x_v(d_v-\rho)$. Importing the unconditional identity at a constrained endpoint would be unsound.

For fixed interior parameters the LP has a probability on ordered-cut orbits of six iid draws, with repetitions allowed in the underlying graph. The verifier enumerates 5,789 labelled triangle-free adjacency patterns and takes the label-preserving quotient, giving counts $38,111,231,271,231,111,38$. Impose density, one price normalisation, unlabelled stationarity against any flag on the distinguished vertex and up to four additional points, and radius-one ball rows with unlabelled auxiliary flags. Include these competing cuts, without copies of the old cut.

* For adjacent and nonadjacent root pairs separately, take all ternary biases based on the two adjacency bits.
* For four iid roots take every Boolean function of the four adjacency bits, averaged over roots. Complement symmetry leaves 32,768 tests. These rows genuinely use six points.

To test feasibility it suffices to exhibit a distribution and evaluate its moments by conditioning, without storing all its orbit probabilities. Use the graph on four-bit words joined by XOR in $\{1,2,4,8,15\}$. It is triangle-free and regular of degree five. Use the parity of the bits selected by mask 7 with probability $3/4$ and mask 1 otherwise, with an optional global label flip. These have one and three same-side neighbours respectively at every point. Thus $\rho=5/16$ and $F=3/64$. The ball has mass $5/16$ and boundary $(5/16)^2$. All conditional stationarity tests follow pointwise after mixing. Any ordinary flag squares also pass by iid sampling conditional on the labelled graph.

For a fixed edge in an $n$-point regular triangle-free model of degree $d$, one random root gives endpoint bits 10, 01, 00 with counts $d,d,n-2d$. Tensor four times for the Boolean tests. The exact minimum prices for nonedges, edges and four roots are $135/2816,27/512,215/4096$, all at least $3/64>1/22>2/47$. The unrestricted pentagon passes each family at $1/25$, rejecting $2/51$ before imposing the window. It then fails the density check.

**Gate.** Stop this six-point family. The Clebsch labelling mixes unequal prices. It is a feasible moment witness, not a mixture of genuine minimum cuts. An equality testing the variance of the labelled price would separate it. No full six-point SDP optimum is claimed.

## C. Halves and irregular graphs

For capacities $x$ minimise $\sum_{ij\in E}y_i y_j$ over $0\le y\le x$, $\sum y_i=1/2$. Call the result $H$. Moving mass between two fractional coordinates is concave along the feasible segment, so an endpoint minimises. Repeating leaves at most one partial point. Uniform even order is integral and rounding down at odd order only decreases cost.

The sparse-half replay counts 246 parameter tuples, including repetitions. It compares integers at each actual odd girth $g$ and finds 75 equalities for $2g^2H=1$. Each has $g$ equal open-neighbourhood classes of size $n/g$ and degree $2n/g$. Identical-neighbourhood classes are independent with complete or empty interfaces. Thus the quotient is 2-regular and contains an odd cycle of length at least $g$ on just $g$ classes. It is exactly $C_g$.

The additional sample of graphs starts from a seven-cycle, attaches trees and adds edges unless a walk of length two or four forbids them. An independent short-walk check precedes exact subset optimisation. Of 192 graph trials, 168 were irregular and 21 had discrete colour refinement, which certifies asymmetry. Uniform and positive integer weights give 384 tests through order 14. Maximum $1/98$, no violation. A triangle and the stricter $1/99$ fail. This is not an exhaustive graph enumeration.

### A structural equality lemma

Suppose the graph maps to $C_g$, $g=2k+1$. Write $x_i$ for the class masses. Take $A_i=\{i,i+2,\ldots,i+2k-2\}$ modulo $g$, of mass $a_i$. If any $a_i\ge1/2$, the optimum is zero. Otherwise let $b_i=1/2-a_i$. The sets $A_i,A_{i+1}$ partition all classes except $i-1$, hence $x_{i-1}=b_i+b_{i+1}$. Pad $A_i$ from class $i-1$ by $b_i$. Its only possible cost is against class $i$, so $H\le b_i x_i$. Now $\sum b_i=1/2$ and $\sum x_i=1$. Taking the geometric mean over rotations and applying AM-GM twice yields
$$H\le(\prod b_i x_i)^{1/g}\le1/(2g^2).$$
Equality requires uniform classes. A missing edge of positive mass gives strict improvement by padding proportionally at its interface. Conversely in a balanced complete blow-up the endpoint rule on the quotient selects $k$ full classes and one half class. Either two full classes touch or the partial class touches a full one. This proves equality. The argument also works at $k=2$ and leaves graphs outside the homomorphism class open. The Petersen comparison gives no classification for larger girth.

### Five-point rooted LP and the padding obstruction

Fix a maximum-degree root $r$ of degree mass $d$. If $d\ge1/2$ its neighbourhood suffices. Otherwise put $p=(1/2-d)/(1-d)$. Use the distribution of $(r,t,s,x,y)$ with the last four points iid. At fixed $d,H$ take nonnegative induced pattern probabilities with no triangles or pentagons, symmetric in the last four positions. Fix the one-root neighbour probability to $d$ and its two-draw product to $d^2$. Impose $e\le d/2$ on total edge mass and $e(N(r),V)\le d^2$ on outgoing mass. These follow from maximum degree.

Use $A=N(r)$ and, conditional on $rt,ts$ being edges, also $A=N(r)\cup N(s)$. The union is independent by the short odd walk condition. For $q\in\{p,1/2,1\}$ take $u_x=q+(1-q)[x\in A]$. Its mass $w\ge d+(1-d)p=1/2$. Include the linear row
$$\mathbb E\left[I\,u_x u_y\left([xy\in E]/2-4H\right)\right]\ge0,$$
where $I$ is the path indicator for the union and 1 for the single neighbourhood. Scaling by $1/(2w)$ proves the row pointwise in the roots. At smaller $w$ scaling can exceed capacities. The unpadded independent neighbourhood on the seven-cycle gives zero cost with $H>0$, an exact false row.

The single-neighbourhood row at $p$ has $w=1/2$ and gives
$$H\le p^2d/2+p(1-p)d^2={d(1-2d)\over8(1-d)^2}\le1/32.$$
The difference from $1/32$ is $(1-3d)^2/[32(1-d)^2]$. The single row is tight as an LP bound at the six-cycle. With all the union rows, the six-cycle still permits $H=2/75$ by direct evaluation over every rooted path. The seven-cycle control permits $3/112$ and hence its true $1/98$. Thus the full stated LP supremum lies in $[2/75,1/32]$. It fails even $1/60$. The six-cycle actually has a zero half. Uniform padding discards which vertices have no neighbours in the chosen set. Conditioning on the realised union size before padding would detect the full independent side.

### Irregular graphs and degree volume

For a half $S$ write $m=e(G)$ and $v(S)=\sum_{i\in S}d_i$. Subtract the two volume equations to obtain
$$e(S)+e(\bar S)=2e(S)+m-v(S).$$
The minimum of the right hand side over halves is exactly deletion to a balanced cut, hence an upper bound on unrestricted deletion. In regular even order the correction vanishes. For an optimal sparse half the positive correction is at most $\frac12\sum_i|d_i-2m/N|$. On $C_7$ plus an isolate an independent half exists while deletion costs one. Thus the uncorrected transfer is false.

Balancing degree volume at $m$ restores the factor two on irregular graphs. Allow fractional memberships if no subset has this volume. Colour independently with the membership probabilities. Expected monochromatic cost is exactly twice the fractional internal cost by the same identity. This gives a genuine degree-balanced bridge, with a different optimisation constraint. It does not transfer a cardinality-only theorem for free.

## Reproduction

Run `python3 -I -B verify_odd_girth_exact.py`, then the same with `-I -O -B` and `-I -B -W error`, from this directory. The script uses the standard library, the certificate and checker copied from #311, and GCC for `check_sym.c`. The exact local copy is needed for the runtime orbit-row comparisons before #311 merges; the verifier checks its SHA-256 against #311 commit `456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec`. This is a reused result, not an additional independent solve. The three outputs agree byte for byte; R4 denotes the SHA-256 of that stdout (see `README.md`). The checks establish arithmetic, finite enumerations and the displayed LP witnesses. The general inequalities are proved above in ordinary mathematics.
