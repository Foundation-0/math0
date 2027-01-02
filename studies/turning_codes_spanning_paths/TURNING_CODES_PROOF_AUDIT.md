# Turning codes of spanning paths -- independent proof audit

## Decisions

| Target | Verdict | Finding |
|---|---|---|
| Theorem A | **REPAIRED & VERIFIED** | The exponential base survives. The proof needs a new argument after flooring, control of both ends of every tour and an injective count of permutations. A three-component floored example refutes the unrestricted connectivity inference. |
| Theorem B | **CERTIFIED** | The six-point signed matching law, the factorial, both sharp ratios and both small-order conclusions hold. The independent census below supplies the upper bound on the number of types that the random search took as input. |
| Theorem C | **CERTIFIED** | The fixture is complete up to relabeling and global reflection. The 20 splits at each vertex are ordered. Both uniform ratio intervals are sharp at seven. |
| Barriers C05 | **REPAIRED & VERIFIED** | The prescribed-origin exponent survives. Exact periodicity and the displayed finite count are false. The center transfer result holds in the guaranteed language. The matched-bin improvement is strict, with a corrected decimal ceiling. |

Here certification means that the stated substantive law and its conventions passed independent verification. Repair means a false intermediate claim or missing construction required replacement. These are mathematical and exact-computation verdicts. No proof assistant was used.

**Scope matters.** [Antić et al., v1, Theorem 1.4 and Appendix A](https://arxiv.org/pdf/2612.11185v1#page=6) give a **lower** bound for the frequency of the all-left code on directed permutations. Edges may cross. [Section 4](https://arxiv.org/pdf/2612.11185v1#page=14) asks to lower the denominator base. Lemma 1.2 already gives realizability of every code. Thus the number of non-realizable codes here is zero. The improvement below is a counting result. Conjecture 4.1 asks for at least one zigzag to minimize frequency. Conjecture 4.2 asks for both constant codes to beat every other code strictly for $n\ge5$. The findings prove the applicable cases through seven. **Neither conjecture is settled for arbitrary $n$** by these arguments.

### Evidence and notation

The matching input files are staged alongside this audit in the same directory. All published hash prefixes agree. The local `raw/turning-codes-spanning-paths` paper is the separate Flowers work. I checked the statements against [the original paper](https://arxiv.org/abs/2612.11185v1). Line references below use **D** for the 61-line discovery note and **V** for the 1,618-line supplied verifier. Functions in monospace without V refer to the new oracle.

| Input | SHA-256 |
|---|---|
| `DEPTH2_TURNING_CODES_CONJ4_DISCOVERY.md` | `3047f806c95cc73e8e5ef3ab9417e752b8f5e8cd41cfe0bb081650225e746e07` |
| `verify_turning_codes_conj4.py` | `e52034da9e5fdb2c7c8c260af3cafd2d45f185a95d662d3ef1fb6cf9465c9d92` |
| `ots7_135_reps.json` | `e6321f2502ffcbb590b0ac854d78fc2e6dba409ab0c3f7b011500c1bf08a1070` |

## A. The all-left bound

Write $b=6/2^{1/4}$. A sufficient uniform statement, with a deliberately loose polynomial, is
$$
 F_S(L^{n-2})=F_S(R^{n-2})\ \ge\ n!\,b^{-n}(n+1)^{-2000}.
$$
Reversing the permutation exchanges the two constant codes. The polynomial contributes $o(1)$ to the denominator base. The oracle checks $5045378^4<648\cdot10^{24}<5045379^4$. D14–20 has the right base and direction. The gain describes exponential rates, with no promise of that exact factor at a given finite size.

### D23 • six wedges, ties, and remainders

The continuous equipartition used here is [Ceder, Theorem 3](https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf#page=3). The following justification includes the discrete losses, so no convention about points on a dividing line is needed.

1. Give each point a tiny closed disk of mass one with a continuous density. Use disjoint disks small enough that no line meets three. Such a radius exists because the finitely many triangles have positive minimum width. Add a positive Gaussian density of total mass one. Normalize by $n+1$.
2. For each oriented direction $\theta$ choose the unique parallel median line. Strict positivity gives uniqueness and continuous dependence by continuity of half-plane masses. Measure signed distance $s$ along this line from the projection of the coordinate origin. From the moving point, take ray angles in the upper half-plane relative to $\theta$, and in the lower relative to $\theta+\pi$. In each half take the rays cutting off mass $j/6$ counterclockwise from its initial ray, $j=1,2$.
3. For fixed $\theta$ each upper quantile angle increases strictly from 0 to $\pi$ as $s$ increases from $-\infty$ to $+\infty$. Every upper point's angle increases, and every nonempty difference wedge has positive mass. The lower angles decrease from $\pi$ to zero. Ray boundaries have zero mass, so the quantiles and the unique coincidence locations $s_j(\theta)$ vary continuously. Reversing direction swaps halves and negates $s$. Thus $s_1-s_2$ changes sign under a half-turn and vanishes somewhere. The two coincident pairs of opposite rays and the median line give six equal sectors.
4. At most six disks meet the three lines. Each sector contains at least $(n+1)/6-1-6$ untouched disks. Translate the entire pencil by an arbitrarily small vector preserving the untouched centers' memberships, avoiding every line through two input points for its new center $O$, and avoiding every input point on every translated boundary. These exclusions are a finite union of lines. This also handles an original center in $S$, collinear rays through the old center and arbitrarily flat configurations.
5. For $n\ge816$ take $m=\lfloor n/6\rfloor-8\ge128$ points per sector, leaving at least one per sector and $n-6m\le53$ outside the initial core. Smaller $n$ admit an all-left path by hull peeling as proved below, enough for the loose bound. No multiple-of-12 assumption enters.

Label sectors $S_0,\ldots,S_5$ counterclockwise. Reflect the opposite sector about $O$ into $S_j$ and sort the $2m$ rays **from the starting boundary of that wedge**. This avoids a coordinate branch cut. There are no ties. Cut strictly between ranks $m$ and $m+1$ and extend the ray across $O$. If $mp_j$ points of $S_j$ are in its later part then the four counts in $S_j,S_{j+3}$ are $m(1-p_j),mp_j,mp_j,m(1-p_j)$. Only these core points are split.

### D24–25, V618–724 • labels and flow

Let $P_{2j},P_{2j+1}$ denote the earlier and later parts. Boundary $a+6$ is antipodal to boundary $a$. For a forward difference of 1 through 5 any two rays in the respective parts are strictly less than $\pi$ apart in that order. For a containing cyclic triple with all three such steps, the steps sum to 12 and each is at least 2. Conversely the three steps in $\{2,3,4,5\}$ must sum to 12. All three cross products about $O$ are positive, implying strict containment and positive orientation, independently of radii. Subtracting the steps from 5 gives a composition of 3 into three nonnegative parts. This gives $12\binom52=120$ ordered **label** triples and 40 rotation classes. Empty parts make some guarantees vacuous. At a corner there are only 24 active ordered triples. The claim cannot mean 120 actual nonempty patterns for every $S$. At distance 6 the ray order is ambiguous.

For a rotation class $abc$ use the three arcs $(a,b)\to(b,c)\to(c,a)\to(a,b)$. The weight is **per arc**. In transformed coordinates $x=p_0,y=1-p_1,z=p_2$ a corner $h=(i,j,k)$ has active labels
$$
 (i,3-j,4+k,7-i,8+j,11-k).
$$
The independent `decompose` rule retains triples whose complement in these six labels is also legal. For 000 this is the Cartesian product of $\{11,0\},\{3,4\},\{7,8\}$ in cyclic order. For 010 it gives 027, 049, $(2,7,11),(4,9,11)$. Rotating the labels by 2 maps the corner to $(1-k,1-i,1-j)$ and generates both orbits. These are exactly the supports in V644–678. The eight sets partition all 40 classes.

For $g_h=8$ at the two constant transformed corners and 4 elsewhere, put $1/(3g_h)$ on each retained cycle. Each active label occurs in $g_h/2$ of them, giving $1/6$ per active label. Each arc's head has the matching next departure, hence exact pair balance. Mix with the independent Bernoulli corner probabilities $\lambda_h$ of parameters $x,y,z$. By linearity all identities hold identically on the closed cube, in particular the label vector $\pi$ is exactly the twelve counts divided by $N=6m$. Weights are everywhere nonnegative, strictly positive on the open cube, and can vanish on faces. Their cycle sum is $1/3$, their arc sum is one. This is a proof on the continuum, independent of the test grid.

### D26–28, V1114–1180 • symbolic entropy audit

Use natural logs, $L=\ln2$, $X=1-x,Y=1-y,Z=1-z$, $A=xyz+XYZ$, $h(t)=-t\ln t-(1-t)\ln(1-t)$ and $P(a,b)=(a+b)h(a/(a+b))$. Extend by continuity, including $P(0,0)=0$. Let $f_{abc}$ be arc masses and $d_{ab}=\sum_c f_{abc}$. Then
$$
 H_p=H(\pi)=\ln6+\tfrac13\sum h(x),\qquad
 H_{\rm path}=\sum_{abc} f_{abc}\ln(d_{ab}/f_{abc}),
$$
where zero terms are omitted and $\sum h(x)$ ranges over the three variables. V checks **60** interval overlaps, despite the comment saying 27. The largest enclosure span is $139/10^{12}$, printed as zero. Overlap cannot establish the identity.

Here is the exact row check. Scale each outgoing row by 12. Use the table under each of the three cyclic substitutions and their simultaneous complements. The 12 remaining singleton rows have zero conditional entropy. Write $a=xyz/2,\ b'=xYz,\ c=xyZ,\ d=xYZ$.

| Row | Copies per substitution | Entropy contribution per copy |
|---|---:|---|
| $a,a$ | 1 | $xyz L$ |
| $b',a,a$ | 2 | $xz h(y)+xyzL$ |
| $b',c,a,a$ | 1 | $xP(y,Yz)+xy h(z)+xyzL$ |
| $d,b'$ | 1 | $xY h(z)$ |
| $d,d,c,c$ | 1 | $2xZ(h(y)+L)$ |

`shannon` compares multisets of formal corner monomials and coefficients using units of $1/24$. The entries follow by grouping equal alternatives or first deciding the branch of mass $xy$. Thus
$$
 12H_{\rm path}=12R+3\sum h(x)+(4+8A)L,\qquad
 12R=\sum_{\rm cyc}\{xP(y,Yz)+XP(Y,yZ)\}.
$$
Indeed $\sum_{\rm cyc}(xZ+Xz)=2(1-A)$. Subtracting gives
$$
 12(H_p-H_{\rm path}-\ln b)=\Delta=\sum h(x)-(1+8A)L-12R .
$$
The chain rule $P(y,Yz)=h(y)+Yh(z)-h(YZ)$ follows by grouping the masses $y,Yz,YZ$ in two ways. Consequently
$$
 \Delta+(1+8A)L=\sum_{\rm cyc}\{x h(YZ)+X h(yz)-(xY+Xy)h(z)\}.
$$
Each sum is symmetric in the three variables and simultaneous complementation preserves it. Sorting and, if needed, complementing and reversing gives $F=\{0\le x\le y\le z\le1,\ x+z\le1\}$. This establishes the symmetry that the original cyclic display alone did not show.


### D29, V1182–1203 • the closed analytic box

Set $u=x,\ t=y=1/2+v,\ w=1-z$ and $\delta=1/16$. On $B_0$, $0\le u,w\le\delta,\ |v|\le\delta$. Define $K(a,b)=h(ab)-a h(b)$. For independent Bernoulli variables of parameters $a,b$, this is the mutual information of the first variable with their product. Revealing the second variable as well bounds it by $b h(a)$, since only a second bit of one reveals the first. Also, for fixed $w$ the function $a\mapsto K(a,w)$ is concave, zero at 1 and has derivative $\ln(1-w)$ there. Hence
$$
 K(1-u,w)\le-u\ln(1-w)\le uw(1+w)
$$
for $w\le1/2$, since the tail from the second power is at most $w^2/[2(1-w)]$. The zero cases follow by continuity.

For $D=1-u-w+2uw$ the exact symmetric expression above becomes
$$
\begin{aligned}
\Delta+(1+8A)L={}&uK(1-t,w)+wK(t,u)+tK(1-u,w)+(1-t)K(1-w,u)\\
 &+(1-u)h(t(1-w))+(1-w)h((1-t)(1-u))-D h(t).
\end{aligned}
$$
The first two terms are at most $2uw h(t)$. Combining with $-Dh(t)$ leaves $-(1-u-w)h(t)$. The next two are at most $(1+\delta)uw\le17(u+w)/512$.

Since $h''(s)=-1/[s(1-s)]\le-4$, integrate twice from $1/2$ to get $h(s)\le L-2(s-1/2)^2$ on the full closed interval. On $[7/16,9/16]$ one also has $h''\ge-256/63$, hence $h(t)\ge L-(25/12)v^2$. Only this last application is local. Its multiplier is nonpositive. The constant $L$ terms after substitution sum to exactly $L$, canceling the first $L$ on the left. The two negative squares are
$$
 -2(1-u)(v-tw)^2-2(1-w)(-v-(1-t)u)^2 .
$$
Dropping only nonpositive pure offset squares bounds this by
$-4(1-\delta)v^2+4\delta(1/2+\delta)(u+w)$.
Finally $A=ut(1-w)+(1-u)(1-t)w\ge(105/256)(u+w)$. Therefore
$$
 \boxed{\Delta\le
 (89/512-(105/32)\ln2)(u+w)-\tfrac53 v^2.}
$$
Here $17/512+9/64=89/512$ and $-4+4/16+25/12=-5/3$. The log penalty exceeds 13 times the positive coefficient. It is the **coefficient** of $v^2$ that is negative. No assertion that $v^2$ itself is negative is possible. All estimates include the faces. Equality requires $u=w=v=0$ and direct substitution gives it. The grid at V1192–1203 did not prove these inequalities.

### D30, V241–352, V727–799, V1205–1207 • exterior certificate

The source arithmetic passes with a comment correction. In V242 the first omitted term $2/(41\cdot3^{41})$ already exceeds $10^{-21}$. The tail is at most $9/8$ times that term, below $10^{-16}$, so adding one internal unit is sound. The mantissa in V271–301 gives $|r|\le1/5$, and its omitted absolute tail is at most $2|r|^{13}/[13(1-1/25)]<|r|^{13}/6$ for nonzero $r$. Floors and ceilings in the signed exponent cases go outward. The original raw result is **3,043 leaves, 0 failures, maximum $-5017989/10^{12}$**. The printed negative truncation is a valid weaker upper bound. V347–352 is a toward-zero formatter, which is unsafe as a general interval formatter.

The independent `mantissa`, `logpair`, `upper` and `intervals` use this separate certificate.

* For $a/b\ge1$, reduce to $2^k s$ with $1\le s<2$, put $r=(s-1)/(s+1)$ and use $2\sum_{j=0}^{19}r^{2j+1}/(2j+1)$. The tail is at most $18/(8\cdot41\cdot3^{41})<10^{-18}$. Floor each summand at scale $10^{18}$, then add 21 units for the upper endpoint. Use the same enclosure for $s=2$ and add $k$ copies. Only integers enter the log and interval routines.
* On a box the entropy maximum uses the point nearest $1/2$ on each interval. For $A$ multiply lower endpoints term by term, including the separate lower endpoints of the complements. For $P$ use coordinatewise lower bounds, since its derivatives in the interior are $\ln((a+b)/a)$ and $\ln((a+b)/b)$, both positive. Extend to the axes by continuity. Subtract lower bounds for the nonnegative costs. The final signed division rounds up.
* A sorted grid of side $1/16$ covers $F$, including coordinate ties. Closed children cover each parent. Prune only when the lower $x$ exceeds the upper $y$, lower $y$ exceeds upper $z$, the two lower extremes sum to more than one, or the box is inside $B_0$. Otherwise accept only a strictly negative upper bound or bisect the first longest axis. Exhausting resolution throws an error. No optimizer or approximate membership predicate is involved.

| Independent result | Value |
|---|---|
| Accepted exterior leaves | 3,043 |
| Unresolved leaves | 0 |
| Largest upper bound on $\Delta$ | $-5018097626676/10^{18}$ |
| Box giving that bound | $[1,2]\times[160,161]\times[255,256]$, all divided by 256 |

This proves the global maximum on $F$ is attained only at $(0,1/2,1)$. In particular $H_p-H_{\rm path}\le\ln b$ for every feasible set of core counts.

### D31 • the gap between a circulation and a spanning path

**Failure in the submitted reasoning.** V1209–1259 tests the positive real support at one point per stratum. This works before rounding because the positive monomials depend only on the zero, interior or one status of each coordinate. Each arc lies on a directed triangle, so weak components coincide with strongly connected components (SCCs). Of 27 supports, 15 have one SCC and 12 have two. The stated bridges exist on all 12. This does not describe the graph V960–977 actually builds.

Take $m=9,\ p=(0,5/9,4/9)$. The transformed corner numerators for 000, 001, 010, 011 are $25,20,20,16$ over 81. The unrounded multiplicities per cycle are $25/36,10/9,10/9,8/9$. The surviving 001 and 010 give **three** SCCs. One contains the triangles 049 and $(4,9,11)$, another $(3,7,10),(3,8,10)$, and the third contains the other four. These counts are realizable by the ray construction below. At $m=6,\ p=(1/2,1/2,1/2)$ all cycles disappear. Neither example disproves the large-$n$ bound.

V979–1007 correctly maps tours to occurrences and assigns distinct points. V1017–1037 may rotate a concatenation again when there are more than two components, although its wrap turns were never certified. V1043–1088 searches for hull connections after choosing a seam. It proves success only for completed examples. Neither a pairwise seam nor the existence of an Euler circuit proves that all the tours needed for the entropy count have compatible endpoints. The following argument supplies that step without assuming that the finite search always works.

#### Repair 1. Which corners survive

Let $d_h=g_h/2\in\{2,4\}$. Since cycle supports at different corners are disjoint, each whole group has common multiplicity
$$
 M_h=\lfloor m\lambda_h/d_h\rfloor .
$$
Fix a maximizing corner $h_*$ by taking the likelier bit in each coordinate and breaking ties deterministically. Then $\lambda_{h_*}\ge1/8$ and $M_{h_*}\ge\lfloor m/32\rfloor\ge4$. Let $Q$ be the set of surviving corners. For any other survivor $h$, flip toward $h_*$ the differing coordinate with largest odds ratio. All such ratios are at least one and their product is $\lambda_{h_*}/\lambda_h$. They are defined since $h$ has positive mass. With at most three factors the new probability is at least
$$
 (\lambda_h^2\lambda_{h_*})^{1/3}\ge(1/(2m^2))^{1/3}\ge 4/m
 \quad(m\ge128).
$$
The neighbor survives even if its divisor is 4. Iteration reaches $h_*$. Thus $Q$ is connected in the cube graph, which is weaker than being a face and is exactly what the next finite check needs.

#### Repair 2. Force both ends before counting

For a label $a$ set $s(a)=\lfloor a/2\rfloor$ and let $g(a,b)$ be the forward sector difference modulo 6. The oracle routines `components`, `connected`, `endpoints` and `supports` examine all 255 nonempty subsets of the eight corners, retaining all 167 connected ones. The graph in each case uses the union of their cycles on **ordered pair states**. This gives 155 single-component and 12 double-component cases. For each possible marked member $h_*$ the search tests the following conditions.

* Choose one rotated triangle of $h_*$ per component in an ordered list, one root pair in each distinct SCC. For the first triangle $abc$ and last triangle $def$, possibly identical when there is one component, require $g(a,b),g(e,f)\in\{2,3\}$ and $s(a),s(f)$ of opposite parity. Sector advances of legal edges are always 1, 2 or 3.
* With two components require $bcd,cde$ both legal. There are no inserted bridge labels. For example at the singleton transformed corner 010 use $(0,4,9),(2,7,11)$. The two seam triples are $(4,9,2),(9,2,7)$.
* All **728** connected-subset and marked-corner choices admit such a list. This is a finite certificate independent of $n$, including supports obtained by losing only some corners of a face.

**Direct check of the finite argument.** There is also a short way to see why the test always succeeds. At 000 the eight triples form one component, since one can change one member of a Cartesian triple at a time, keeping an ordered pair. At 010 the two components come from the pairs of triangles sharing states $(2,7)$ and $(4,9)$. Every cube edge is a rotation by an even label shift of either 000–010 or 010–011. The two components of 010 meet 000 respectively in states $\{(7,0),(7,11)\}$ and $\{(0,4),(11,4)\}$. At 011 the groups are $\{(0,5,9),(0,5,10)\}$ and $\{(2,7,9),(2,7,10)\}$. The former shares $(9,0)$ with the second 010 component and the latter shares $(2,7)$ with the first. Thus every component of either endpoint meets a component of the other. Add corners along a spanning tree of $Q$ starting at the marked one. Each new component attaches to an old one, so each final component contains a marked component. This gives at most two. For a single final component use $(3,7,0)$ at marked 000 or $(2,7,0)$ at marked 010. For two use the 010 pair above. Even label shifts preserve the sector gap tests and parity difference. These cases prove the required property independently of the enumeration.

Remove one copy of each selected triangle, meaning one copy of each of its three rotated arcs. Support and balance persist since the marked group had multiplicity at least four. In each SCC take **any** Euler tour of the remaining arcs starting at the designated pair, say $(a,b)$. On return, append the reserved three-arc circuit rooted there. Emit the first coordinate of the source state of each arc, once, omitting the final repeated state. The resulting cyclic word starts $ab$ and ends $abc$. Indeed consecutive states overlap in one coordinate and the last three sources are $(a,b),(b,c),(c,a)$. The cyclic triples recover the arcs including the wrap. Cutting here gives the desired first two and last two symbols. With two words their concatenation adds exactly the two tested seam triples. Every tour in the count now works.

#### Repair 3. Use each actual point exactly once

For label $j$ the word uses
$$
 k_j=\sum_{c\ni j}\lfloor Nw_c\rfloor\le N\pi_j=|P_j|.
$$
The loss $N-\sum k_j=3\sum_c\{Nw_c\}<120$ applies to the **initial core only**. Fix $k_j$ actual points of each part and use an arbitrary bijection to its $k_j$ occurrences. Repeated pair states do not repeat geometric points. The unused points and all initial reserves go to two sets by sector parity. Each set meets all three of its alternating sectors, has at least three points and contains $O$ in the interior of its hull. Any triple from the three sectors in cyclic order encloses $O$, by the same angular argument on six sectors.

A parity hull has a vertex in each of its three sectors. Otherwise its vertices lie in just two alternating sectors, contained in an open semicircle about $O$, a contradiction. Its counterclockwise hull order follows polar order about the interior point $O$. There is consequently a directed counterclockwise hull edge at each transition between successive occupied sectors.

Use the parity of the **first** label for the prefix and the other for the suffix. This allows the odd and even roles in D31 to interchange. For initial sector $s$, end the prefix with a counterclockwise hull edge from $s-4$ to $s-2$. For terminal sector $t$, start the suffix with one from $t+2$ to $t+4$. Indices are modulo six. At each joint the two new triples have sector gaps $2,2,2$ or a permutation of $2,3,1$, all strictly below a half-turn. Thus both turns are left on both sides.

To realize a prescribed counterclockwise first edge, follow it and delete its tail, then at each new hull vertex choose the outgoing counterclockwise hull edge on the remaining points. The previous edge put all possible next points strictly on its left. Deleting its tail keeps its head extreme. This proves the peeling rule by induction down to the final edge. To prescribe the last edge, reverse a clockwise peeling begun with the reversed edge. This gives disjoint prefix, core and suffix covering **all $n$ points**, hence $n-2$ turns, every one left. For small $n$ the same single peeling on $S$ suffices.

#### Repair 4. Multiplicities, decoding and a uniform cost

Let $m_e$ count the residual parallel arcs of type $e=abc$ after saving the closing triangles, and $D_v$ be the residual departure count at pair state $v$. In a component with root $r$, choose a directed spanning tree toward $r$, using distinguished arcs. For each nonroot put its tree arc last in the order of outgoing arcs. Order all others freely, including all root arcs. Following these orders uses every arc. Balance forces a stop at the root, and if any arcs remain, the balanced unused graph propagates a remaining departure along last exits up to the exhausted root, impossible. Different orders yield different distinguished tours. Forgetting identities of parallel arcs loses at most $\prod_e m_e!$. This proves the needed rooted BEST lower bound
$$
 \frac{D_r!\prod_{v\ne r}(D_v-1)!}{\prod_e m_e!}.
$$
No unproved large arborescence count is necessary.

Fix roots, selected triangles, component order, sets of used points and hull peelings once for the instance. From the output permutation strip the fixed prefix and suffix and split the core at its known component lengths. Read its labels, recover the cyclic triples in each word and discard the prescribed final excursion. This recovers the rooted arc-type sequences. The permutation also recovers each point assignment, contributing $\prod_j k_j!$ without overcounting. No rotation quotient or factorial for reusing a vertex is missing.

For explicit error control let $G(t)=t\ln t-t,\ G(0)=0$. Integral comparison gives $|\ln k!-G(k)|\le1+\ln(k+1)$. For $0\le u,v\le n$, integrating $\ln t$ gives $|G(u)-G(v)|\le1+|u-v|\ln(n+1)$, also across zero. The total absolute errors against $Nf_e,Nd_v,N\pi_j$ are less than $126,126,120$ respectively, including the at most six reserved arcs. There are at most $120+48+12=180$ terms. The nonroot factorial decrements cost at most $48\ln(n+1)$. For $n\ge3$ these losses together are bounded by $(3\cdot180+372+48)\ln(n+1)$. The main terms are
$$
 \sum_v G(Nd_v)-\sum_e G(Nf_e)=NH_{\rm path},\qquad
 \sum_jG(N\pi_j)=G(N)-NH_p .
$$
Replacing $G(N)$ by $\ln n!$ costs at most $55\ln(n+1)$. Thus the logarithm is at least $\ln n!-N\ln b-2000\ln(n+1)$. This estimate is uniform even along $n$-dependent sequences approaching a face. Since $N\le n$ it proves the announced bound. For $n<816$ its right side before taking logs is at most one.

#### Geometric regression tests

V843–958 and V1264–1268 check two actual integer instances. I reproduced the supplied runs separately. The new oracle independently counts $26,208$ and $41,472$ guaranteed point triples from the two bin profiles. The 84-point cores after flooring have **24** and **72** points respectively, with two tours each. V957 checks the orientation, without testing the three origin-side signs.

`live_cases` independently constructs 27 skewed instances for all support strata plus one near a face, covering all residues modulo 12. It uses points $\pm(k,k^2)$ with distinct successive $100n<k\le101n$, ordered first by antipodal bin then side, with the required paired capacities. The rays can be enclosed by the prescribed antipodal pencil since their slopes increase in this order. Each arc of the parabola is in general position. Two positive points with parameters $i,j$ could align with a negative point of parameter $k$ only if $k^2=(i+j)k+ij$, impossible in this range. The reversed case follows by negation. The oracle splices copies of triangles, forces the final excursions, tests each core edge against $O$, peels reserves by exhaustive tangent tests and checks the final permutation and **21,946** signed turns. The tests exercise the construction. The proof of its universal count is above.


## B and C. Walsh audit

### V52–234, V517–539 • a completeness proof independent of the claimed census

Exact determinants establish general position of every fixture row, with integer coordinates verified before any conversion. V176–209's containment groups are isomorphism invariants and exhaustive permutations within each group are legitimate. V221–234 stops once it finds the requested number, and V517–539 checks distinctness against a requested count. On their own these give lower bounds on the number of types. The following upper bound and equality test remove any reliance on a table or on the sampling seeds.

Take a hull point as 0, translate it to the origin, and rotate so $X_i>0$ for all other points. Order them by increasing $t_i=Y_i/X_i$. Every triple $0ij$ with $i<j$ has positive sign. Dividing the other homogeneous rows by $X_i$ gives $(1,t_i,1/X_i)$, preserving their orientation signs. Thus the remaining signs are those of a graph on increasing abscissae $t_i$.

For $i<j<k<l$ the signs in order $ijk,ijl,ikl,jkl$ change at most once. Indeed let $a,b,c$ be the three successive secant slopes. The four tests compare $b-a$, a weighted average of $b,c$ minus $a$, $c$ minus a weighted average of $a,b$, and $c-b$ with zero. Monotone slopes give constant signs. At a peak $a<b>c$, either $c\ge a$ forces the second sign positive or $c\le a$ forces the third negative. Negation handles a valley.

`upper_atlas` branches on every sign on the remaining triples and prunes only violations of this necessary test. `key` tries every pivot whose rays admit a transitive positive order. Such an order is unique by tournament ranks and is tested explicitly. It includes both possible global orientations by reversing the order and negating all signs. Every real set has a suitable pivot, and equivalent sign arrays give exactly the same set of normalized strings. Conversely a matching string reconstructs the complete array including all pivot triples. The surviving strings need no independent stretchability theorem. **Each canonical string in the upper enumeration has an integer realization supplied by the fixture or a deletion from it.**

| $n$ | Normalized sign strings before canonicalization | Upper enumeration after canonicalization | Realized classes | Word frequencies checked |
|---:|---:|---:|---:|---:|
| 5 | 8 | 3 | 3 | 24 |
| 6 | 62 | 16 | 16 | 256 |
| 7 | 908 | 135 | 135 | 4,320 |

The oracle compares the actual sets of keys and rejects duplicates at seven. Reflection exchanges all signs. It preserves even Walsh modes and the extremal questions, so this equivalence is sufficient. The number 135 is for this convention, without labeled copies or separate mirror images.

### D42–43, V359–386 • normalization and small masks

Use $[abc]$ for the sign of the oriented area, $L=+1,\ R=-1$ in this section, and $w_i=[p_i p_{i+1}p_{i+2}]$ for a permutation. Use the **unnormalized** transform $W_S(I)=\sum_{\pi}\prod_{i\in I}w_i(\pi)$. Expanding the exact indicator $\prod_i\big((1+w_i(\pi)w_i)/2\big)$, with the division by two per factor, gives
$$
 2^{n-2}F_S(w)=\sum_I W_S(I)\prod_{i\in I}w_i .
$$
V167–173 uses this sign convention with the first turn at the high bit. The new DP uses the first turn at the low bit. It packs the count vector in base $2^{\operatorname{bitlength}(n!)}$. Adding a point shifts the packed polynomial by the new bit's place. No partial coefficient or total exceeds $n!$, so there are no carries. The independent butterfly transform takes sum and left-minus-right at each bit.

Through length five, a nonempty mask with its first selected index isolated on the right cancels by swapping the first two positions in its first triple. The reverse-end argument applies symmetrically. A singleton cancels too. A surviving three-index mask must be consecutive and its five-point block reversal flips its sign. A five-index mask here fills the interval and cancels by reversal. A surviving pair must be consecutive. A surviving four-index mask consists of two adjacent pairs with start distance two or three. Thus the only possible nonconstant terms are $W_2,W_4,W_{22}$, including their translations. Translation invariance follows by assigning the relevant block first, then freely ordering the unused labels.

For an endpoint $v$ and an unordered triple $A$, let
$$
 \alpha(v;A)=\sum_{(a,b,c)\ {\rm ordering\ of}\ A}[abc][bcv].
$$
Each product is the sign of the barycentric coordinate of $v$ at $a$ in $abc$. Each coordinate occurs twice. With zero, one, or two negative coordinates the sums are $6,2,-2$, respectively. The first means $v$ inside. With one negative the positive coefficients give a crossing of opposite segments, so the four are convex. With two negative the sole positive triangle vertex is interior to the other three by rearranging the affine relation. This proves the cases in D51 without a sign convention ambiguity.

Summing over the final endpoint on four points gives $4\cdot2=8$ for a convex four-set and $6-3\cdot2=0$ otherwise. For the number ${\rm cr}(S)$ of convex four-subsets this gives
$$
 W_2(S)=8(n-4)!\,{\rm cr}(S).
$$
At five, the census gives ${\rm cr}=1,3,5$, hence
$8F_S(w)=120+8{\rm cr}(S)\,(w_0w_1+w_1w_2)$. Both gaps equal $2{\rm cr}$. The happy-ending theorem alone supplies existence of a convex four-set, while the census supplies the exact list. At three the only codes are the two zigzags. At four the same pair formula makes a zigzag minimal even when all frequencies tie.

### D44–47, V393–478 • middle-edge factor and sign

Fix six points $T$, middle **ordered** edge $u,v$, and write $s_a=[uva]$. On $a,b,u,v,c,d$, summing over the two left orders gives $[abu](s_b-s_a)$. The independent right sum is $[cdv](s_c-s_d)$. The reversal of the difference on the right is essential. Each nonzero pair straddles the line, so only a 2–2 split of the **other four points of $T$** contributes.

For one unordered matching $ab\mid cd$, sum both assignments to the ends and both orientations of the middle edge. The contribution is exactly
$$
 -2(s_a-s_b)(s_c-s_d)
    \big([abu][cdv]+[abv][cdu]\big).
$$
This accounts for $2\cdot2\cdot2^2=16$ permutations per matching. With three matchings and 15 middle edges this partitions all 720 permutations. It is invariant under either pair swap, interchange of the pairs and reversal of the middle edge. Orient the pairs from the left side to the right. Then the line through a pair meets the oriented line $uv$ before $u$, in the segment, or after $v$, according as its signs at $u,v$ are $++,-+,--$. The fourth possibility cannot occur because the signed area increases along $uv$ in these coordinates.

| Two intersection locations | Contribution divided by 16, denoted $\chi$ |
|---|---:|
| Both inside, or outside at opposite ends | 1 |
| Outside at the same end | −1 |
| Exactly one inside | 0 |

Thus $W_4(T)=16\sum_{\{u,v\}\ {\rm halving}}\sum_{ab\mid cd\ {\rm straddling}}\chi_{uv}(ab,cd)$. There are two straddling matchings per halving edge. V393–428 implements this table correctly. `halving` uses the unreduced signed expression, checks the table separately and tests cancellation even for non-halving edges. The compressed notation $\chi_{uv}$ must include the inner sum if written once per edge.

For six points the inversion reads
$$
 16F=720+W_2\sum_{j=0}^2 w_jw_{j+1}+W_4w_0w_1w_2w_3.
$$
The two endpoints of $W_4/W_2$ are $-3/4$ at $({\rm cr},W_2,W_4)=(4,64,-48)$ and $2/3$ at $(9,144,96)$. A competing nonconstant word loses at least $2W_2$ in the pair sum relative to a constant word, while it can gain at most $2|W_4|$. The same comparison from the alternating minimum is strict. Exact minimum gaps are given below.

### D48–51, V485–611 • the shared vertex and the lift

On a seven-point block $a,b,c,v,d,e,f$, the second factor for the separated pairs is $[vde][def]$. Reading the right block backward changes two signs, leaving its product unchanged. Conditioning on $v$ and the sets of points to its left and right therefore yields
$$
 W_{22}(S)=(n-7)!\sum_{T\subseteq S,\ |T|=7}\ 
 \sum_{v\in T}\ \sum_{\substack{A\subseteq T\setminus\{v\}\\ |A|=3}}
 \alpha(v;A)\,\alpha\big(v;T\setminus(A\cup\{v\})\big).
$$
This is the mask $\{i,i+1,i+3,i+4\}$. D50 needs the implicit triple sizes and **ordered** split convention explicit. V511–513 counts 20 choices at each vertex. The oracle instead fixes a distinguished remaining point on one side and doubles the ten partitions. The count $7\cdot20\cdot6^2=5040$ precludes a further factor of two. The seven-point nonconstant part of $32F$ is
$$
 W_2\sum_{j=0}^3w_jw_{j+1}
 +W_4\sum_{j=0}^1\prod_{k=j}^{j+3}w_k
 +W_{22}w_0w_1w_3w_4 .
$$
Its constant term is 5040. All 4,320 entries and every absent mode pass. The two eight-point checks give $3072,2560$. The negative values in one-based fixture order are row 100 at $-16$, 102 at $-16$, 104 at $-144$ and 106 at $-80$.

For any of the three masks with vertex span $r=4,6,7$, let $M$ denote the corresponding coefficient. At any valid location
$$
 M(S)=(n-r)!\sum_{|T|=r}M(T)
   =(n-k)!\sum_{|U|=k}M(U),\qquad r\le k\le n .
$$
In the second expression each $T$ occurs $\binom{n-r}{k-r}$ times with factor $(k-r)!$. Equivalently fix a containing $k$-block and order the complement in its fixed remaining slots. **There is no further choice of a starting location.** This proves $16(n-6)!\mid W_4(S)$. A globally non-halving edge may halve a six-subset. Applying the 2–2 test to the entire $n$-point set would be an error.

For the ratios use the same $k$ on numerator and denominator. Every $W_2(U)>0$ here. The global ratio is a weighted average of local ratios with weights $W_2(U)$. This proves both the uniform bounds and their sharpness over the indicated ranges.

| Range | Ratio | Lower | Upper | Witnesses at $n=7$ in fixture order |
|---|---|---:|---:|---|
| $n\ge6$ | $W_4/W_2$ | $-3/4$ | $2/3$ | attained at six as above |
| $n\ge7$ | $W_4/W_2$ | $-6/11$ | $32/69$ | 129 gives $-288/528$, 77 gives $512/1104$ |
| $n\ge7$ | $W_{22}/W_2$ | $-1/3$ | $17/33$ | 104 gives $-144/432$, 93 gives $272/528$ |

Sharpness for each fixed larger $n$ does not follow. Neither does control of the other Walsh modes at larger $n$.

| $n$ | Minimum nonzigzag frequency minus the smaller zigzag frequency, minimized over types | Constant frequency minus largest nonconstant frequency, minimized over types |
|---:|---:|---:|
| 5 | 2 | 2 |
| 6 | 6 | 2 |
| 7 | 12 | 12 |

Both zigzags tie through seven. The oracle tests the gaps directly on all codes as well as the inverse formulas. For $n=7$ the numerical inequalities on individual modes alone were not used as a substitute for this check.


## C05. What the three benchmarks prove

### D34, V1293–1315 • the fixed-origin obstruction

Fix the pencil and place $m$ points in each of six sufficiently small open clusters $A,B,C,D,E,F$ in parts $0,2,4,7,9,11$, respectively. The order of the cluster arcs and their antipodes is strict. One can use narrow arcs about the middles of these parts and perturb generically. No cluster has its antipode occupied. Two points from one cluster cannot participate in a strictly enclosing triangle since the opposite arc between their antipodes contains no point. Distinct-cluster gaps are decided by the part order. This realizes exactly the following eight triples and their rotations as left turns enclosing $O$.
$$
 ABD,\ ACD,\ ACE,\ BCE,\ BDE,\ BDF,\ CDF,\ CEF .
$$
After identifying $A,F$ with $U$, the rules are the rotations of $UBD,UCD,UCE,BCE,BDE$, and each $U$ can be either letter. V1308–1313 is correct that no triple contains two $U$'s and $EUB$ is forbidden.

**Counterexample to D34.** For $m=1$, $ACEBDF$ is legal. Its two $U$'s have positions 1 and 6. There are eight labeled paths, whereas the displayed count gives two. Requiring wrap triples would change the problem.

**Correct exact count.** Partition the linear word from the start into $2m$ disjoint blocks of length three. Each contains exactly one $U$ because there are $2m$ such letters and at most one per block. Every block containing $B$ also contains $D$, exhausting all $m$ copies of $D$. Thus $UCD$ and its rotations cannot be blocks. Checking both overlaps between consecutive blocks gives loops on every remaining state and exactly these nonloop arrows.
$$
 UBD\longrightarrow UCE\longrightarrow BDU\longrightarrow CEU,
 \qquad EUC\longrightarrow DUB .
$$
In the first chain write the repetition counts as $i,j,m-i,m-j$. The nonzero states must be consecutive along the chain. Exactly $0\le i<m,\ 1\le j\le m$, plus $(0,0),(m,m)$, work. The second chain gives the single pattern with $m$ blocks of each type. The total number of directed labeled paths with every turn enclosing the specified origin is therefore
$$
 \boxed{(m^2+3)(2m)!(m!)^4.}
$$
`clusters` checks the transition table, all permutations at one and the polynomial by a recurrence through 32. The proof above covers every $m\ge1$.

Stirling gives the limiting denominator base $\exp(\ln6-\tfrac13\ln2)=6/2^{1/3}$, between 4.762203 and 4.762204 by cubing. This is an obstruction to a bound required to work for **every prescribed admissible origin** using only those turns. Even a bounded number of exceptional turns does not change this exponent. In the disjoint block argument only boundedly many blocks can be illegal, so the total mismatch from one $U$ per block is bounded. Away from those blocks only boundedly many $UCD$ blocks can occur by the $B,D$ counts. Deleting the exceptional blocks and cutting at faulty seams leaves boundedly many chain runs, with polynomially many choices. The obstruction supplies no upper bound for all-left paths allowing arbitrary turns. It also does not rule out choosing a better origin for the input set. The logical statement with a worst prescribed $O$ differs from one quantifying over the best $O$ for each $S$.

### D35, V1317–1339 • center and balanced counts

On the 120 guaranteed triples write the successive steps as $d,e\in\{2,3,4,5\}$. A third closing step $12-d-e$ is allowed exactly when $d+e\ge7$. In increasing step order the matrix is
$$
 A_4=\begin{pmatrix}0&0&0&1\\0&0&1&1\\0&1&1&1\\1&1&1&1\end{pmatrix}.
$$
V's determinant interpolation is sufficient by degree. `hankel` reconstructs the matrix from angular tests and uses traces and Newton identities, giving $x^4-2x^3-3x^2+x+1=(x+1)(x^3-3x^2+1)$. Its square is strictly positive. The cubic is increasing above 2 with a unique root there, bracketed by 2.879385 and 2.879386. For $s=2\sin(\pi/18)$, triple angle gives $s^3-3s+1=0$ and $0<s<1/2$ (for instance $\sin u<u$). Thus the Perron root is $\rho=1/s$.

The transfer root first counts unrestricted step words. **Equal use of the 12 labels needs a lower bound too.** The number of length $12m$ words is at most a constant times $\rho^{12m}$ by the matrix bound and 12 choices of first label. For a matching lower bound take a positive unit Perron vector $v$, with $\sum v_d^2=1$. Set
$$
 B_{de}=A_{de}v_dv_e/\rho,\qquad J_{de}=\lfloor m B_{de}\rfloor .
$$
Add $m-\sum J_{de}$ to $J_{55}$. Symmetry and admissibility persist. For every initial label $a$ take $J_{de}$ arcs $(a,d)\to(a+d,e)$ modulo 12, representing successive steps. Symmetry gives balance and there are exactly $m$ emitted $a$'s. For sufficiently large $m$ the graph is strongly connected since every step reaches 5, repeated step 5 visits every residue, and then any step is possible. The conditional probabilities are $A_{de}v_e/(\rho v_d)$ with stationary masses $v_d^2$. The two log-vector terms cancel by stationarity and the entropy rate is $\ln\rho$. The rooted count above loses only a polynomial. Assigning $(m!)^{12}$ points gives the exact limiting base $12/\rho=24\sin(\pi/18)\in(4.167555,4.167557)$ **for the guaranteed language**. A particular geometric input can allow more triples, including some at distance 6. This value is independent of whether the eight-corner construction itself optimizes entropy at the center.

### D36, V1341–1396 • reconstructing the missing quantile circulation

Assume the first two opposite pairs have the strict angular order at $p_0=p_1=0$. Assume $C=S_2,F=S_5$ have $q=20$ common angular bins after antipodal identification, each containing the same number of points of each side. The other four clusters are $A,B,D,E$ in sectors $0,1,3,4$. These are **matched equal counts**, a special case of the proposed uniform model. Separately sorting each side into equinumerous bins need not produce the required comparisons.

Use ordered positions $A=0,B=2,C_i=4+i,D=h+1,E=h+3,F_j=h+4+j$ on a circle of $2h$ slots, $h=q+4$, with $0\le i,j<q$. Slots indicate angular order and antipodes, with no equal-angle assumption. A positive triple needs each cyclic step strictly between 0 and $h$. V lists entropy terms without specifying the flow that produces them. The following counts, in units of $1/57000$ **per rotation**, realize it for $\theta=12/25$.

| Cycles | Units each | Number of cycles |
|---|---:|---:|
| $ABD,BDE$ | 2,280 | 2 |
| $AC_iE,BDF_j$ | 247 | 40 |
| $AC_iF_j,\ i>j$ | 12 | 190 |
| $C_iEF_j,\ i<j$ | 12 | 190 |

The strict order is essential and no tied bin comparison is used. `quantiles` verifies all 422 cycles, 1,266 rotated transitions and 504 pair states. The four unsplit masses are each 9,500 and each smaller bin has mass 475. In particular a $C_i$ has $247+19\cdot12=475$ units. Pair balance is exact. There are two SCCs. End the first rooted cyclic word on $DA$ and begin the second with $C_0E$. The two triples $DAC_0,AC_0E$ pass. A tour rooted at $DA$ can place that pair last by a fixed cyclic shift of two letters, hence decoding is unchanged. Integral multiples give equal sectors. For any sufficiently large sector size divisible by 20, use whole multiples of 9,500 and distribute the bounded remainder equally by adding copies of $AC_iE,BDF_i$ for all $i$. This keeps the support and gives the same rate.

Compute the part entropy and conditional entropy directly from this graph. With $t_a$ the bin counts, $k_e$ arc counts and $D_v$ row totals, the log base is
$$
 \frac{\sum_a t_a\ln(57000/t_a)-\sum_{e} k_e\ln(D_{\mathrm{tail}(e)}/k_e)}{57000}.
$$
The independent integer bounds give
$$
 1.559668081294 < \ln b_{20} < 1.559668081295
 < 1.559669 < 1.560710 < \ln(6/2^{1/3}).
$$
V1381–1385 compares valid raw enclosures $1559668081598/10^{12}<1560710409040/10^{12}$. V1393 truncates the positive ceiling inward. **D36's literal $\ln b_{20}\le1.559668$ is false.** The improvement is genuine for these matched bins. It neither improves the worst prescribed-origin obstruction nor proves that the supremum equals that obstruction. Proving equality would require an upper bound for every allowed opposite-pair angular distribution. The evidence bounds the worst guaranteed denominator base between $6/2^{1/3}$ and $6/2^{1/4}$ in the corresponding model with bounded end exceptions.

### D36 parenthesis • full planar turns in six equal small clusters

V has no check for the figure 2.4006. Under the natural interpretation of six sufficiently tight equal clusters about general-position centers, the independent oracle verifies it. Keep all 60 positive ordered triples of **distinct** centers. Small neighborhoods preserve their signs. For each of the 16 six-point types `planar_six` constructs a positive integer circulation on that support with each letter mass 30,000. It checks the final weights, support connectivity, pair balance and exact marginal counts directly. Its search starts from uniform arc counts 3,000 and uses integer adjustments built from simple legal cycles. The final certificate is independent of search optimality.

The smallest certified conditional entropy lower bound over the 16 is $916514274098180189/10^{18}$, exceeding the upper bound $916040763118947733/10^{18}$ for $\ln(6/2.4006)$. Apply the rooted counting argument with uniform label entropy $\ln6$. Scale by whole multiples and fill any bounded common remainder with two complementary oriented triangles, one copy of each per extra point per cluster. This proves a base below 2.4006 under that cluster hypothesis. It does not turn a general six-wedge partition into six small clusters.


## Remaining claims and defect ledger

### D52–53, V1403–1511 • empirical tests

The two eight-point witnesses in V1450–1468 are checked over all codes. V1480–1510 tests only three maximum competitors and one near-zigzag for the other eight configurations. The audit instead enumerates **all** words for each by packed integer DP, checks the inferred modes at every valid shift against independent subset computations and verifies strict excess of the constant frequency over the mean. For the minimum column the comparator is the less frequent zigzag, as the conjecture requires.

| Input | $n$ | Convex four-sets | All-left | Minimum gap | Maximum gap |
|---|---:|---:|---:|---:|---:|
| Witness | 8 | 57 | 1,826 | 80 | 554 |
| Figure 2 | 8 | 53 | 1,666 | 104 | 472 |
| Pinwheel | 8 | 20 | 912 | 140 | 84 |
| Pinwheel | 9 | 36 | 4,437 | 522 | 423 |
| Pinwheel | 10 | 65 | 24,704 | 1,922 | 2,250 |
| Pinwheel | 11 | 106 | 151,003 | 7,102 | 17,089 |
| Horton input | 9 | 104 | 10,021 | 208 | 3,036 |
| Horton input | 10 | 160 | 56,024 | 790 | 16,106 |
| Double chain | 9 | 66 | 6,927 | 346 | 1,632 |
| Double chain | 10 | 110 | 40,850 | 1,590 | 9,750 |

The “minimal” description of the pinwheels is false at 8, 10 and 11. The [rectilinear crossing number survey, Table 1](https://www.ifisica.uaslp.mx/~gsalazar/RESEARCH/survey-rectilinear.pdf#page=10) gives minima $19,36,62,102$ respectively for orders 8 through 11. The GP and frequency findings concern the coordinates actually tested.

### Line coverage and repairs

The mathematical derivations above are part of this ledger. Adjacent lines implementing the same claim are grouped. Blank lines, imports, headings and output assembly have no separate mathematical force.

| Discovery / verifier lines | Audit and disposition |
|---|---|
| D1–10, V1–47 | The source fingerprints and reproducibility claims checked below agree. The timing is environment-dependent. The “unconditional” verdict needs the A proof repair. |
| D14–23, V843–943 | The generator enforces a specific equal-size fan and avoids through-origin ties. It does not implement a general partition algorithm. Use the continuous argument, perturbation and explicit reserve above. |
| D24–25, V618–724, V945–958, V1101–1112 | Correct angular implication and exact flow. Interpret the 120 patterns as label guarantees. For actual containment test all three signs about the origin. |
| D26–28, V1114–1180 | Replace numerical overlap and the incorrect sample count with the formal row identity, chain rule and symmetry proof. |
| D29, V1182–1203 | Coefficients correct. The supplied arithmetic and finite grid omit the global inequalities. The closed-box argument above supplies them. |
| D30, V241–346, V727–799, V1205–1207 | Correct directed enclosures. Repair the magnitude comment at V242. Independent max upper bound is strictly negative. |
| V347–352, V1275–1281, V1393–1394 | Toward-zero formatting erases a nonzero span and understates a positive upper bound. Use integer endpoints or round in the certified direction. |
| D31, V960–1008 | Triangle-wise flooring preserves balance and cannot overdraw a bin. It can empty the support or split it. The 120 allowance excludes initial reserves. Use the modal-corner proof. |
| D31, V1009–1037, V1209–1259 | Unrounded SCC and bridge tests pass. Repeated rotation of a joined linear path lacks a wrap guarantee. Use one reserved closing circuit per component and the connected-subset enumeration. |
| D31, V802–840, V1039–1098 | Tangent peeling and monotone hull construction are valid given extreme starts and GP. Searching over compatible edges on examples does not prove existence. The forced opposite parities and prescribed hull edges supply it. |
| D31, V1261–1285 | The fourth-power bracket is valid. Both demos pass. Rooted arc counting, division by parallel factorials, assignment and decoding are required in addition to the demos. |
| D34, V1293–1315 | The restrictions checked are true. Exact periodicity and the finite count fail. Insert the polynomial factor $m^2+3$ and state the fixed-origin quantifier. |
| D35, V1317–1339 | Characteristic polynomial and brackets pass. The balanced Markov construction is needed between the spectral calculation and the equal-population rate. |
| D36, V1341–1396 | The entropy comparison passes before formatting. The explicit feasible flow and boundary between the two SCCs are supplied above. Correct the upper decimal to 1.559669. Universal sharpness remains conjectural. |
| D36 final parenthesis | No corresponding source computation. The independent full-turn circulation verifies the small-cluster statement. |
| D40–43, V52–173, V359–386 | Determinant, convexity, counts, bit order and five-point formula pass. The single-word DP assumes its input consists of L and R, as its callers supply. |
| D44–47, V176–234, V393–478 | The location-sign test and the two matching multiplicities pass. The random collector is a witness finder. The exact upper census and common-block lift establish exhaustiveness and the factorial. |
| D48–51, V485–611 | The fixture passes integer, GP, distinctness and coverage checks. V534's integer conversion would be too permissive for general input. The pinned bytes contain integers. Interpret D50 as ordered complementary triples. |
| D52–53, V1403–1511 | Competitor sampling and the “minimal” qualifier are corrected above. These tests do not prove either conjecture for all larger orders. |
| D53, V1518–1576 | Collinearity rejection is sound. The added 3–1 contribution is an artificial corruption test. Negative $W_{22}$ is real. The entropy shortcut has positive excess at $10^{-4}$, a counterexample to that shortcut only. Corner corruption is detected. The distance-six determinant is $-630$. |
| D57–61 | Future proposals carry no proof weight. The prescribed-origin lower obstruction alone cannot establish necessity for every adaptive-origin method. A proof of an absolute-value inequality needs both signs, even if a proposed reduction bounds only the positive signed sum. Formalizability is prospective. |
| V1579–1618 | The original program writes its results JSON. It was replayed on temporary copies in the output directory to preserve the sources. The independent oracle writes only stdout. |

## Reproduction

The independent file is `verify_turning_codes_repaired.py`. It reads no source module, results payload or external table. It reads the coordinate fixture `ots7_135_reps.json` from the same directory, uses integer and `Fraction` arithmetic. Its alternative methods include the normalized slope census, packed polynomial DP, sign-product matching evaluation, formal corner row check, fixed-denominator box proof, directed state enumeration, forced closing excursions and direct quantile graph. All runs used CPU only. No repository publication or external artifacts were involved.

```sh
python3 -I -B verify_turning_codes_repaired.py
python3 -I -O -B verify_turning_codes_repaired.py
python3 -I -B -W error verify_turning_codes_repaired.py
```

A separate AST parse counted **0** `ast.Assert` nodes and **0** float or complex literals. The source has no absolute home paths or workspace identifiers. The checks raise explicit exceptions even under optimization.

| Mode | Exit | stdout bytes | stderr bytes | stdout SHA-256 |
|---|---:|---:|---:|---|
| `-I -B` | 0 | 1,795 | 0 | `8420815c4d09f46d31a90859a244586a3241089e9f9d92238624bdbe8e3d9b8b` |
| `-I -O -B` | 0 | 1,795 | 0 | `8420815c4d09f46d31a90859a244586a3241089e9f9d92238624bdbe8e3d9b8b` |
| `-I -B -W error` | 0 | 1,795 | 0 | `8420815c4d09f46d31a90859a244586a3241089e9f9d92238624bdbe8e3d9b8b` |

The raw byte strings were compared for equality across all three modes. SHA-256 of each empty stderr is `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.

**Ten negative controls** detect a corrupted corner, the false floor connectivity inference, a forbidden diameter step, a duplicated endpoint, a missing split factor, collinearity, a relabeled mirror duplicate, the false periodic count, reversed quantile order and the inward-rounded positive ceiling. A passing audit means the corrected laws pass and the recorded counterexamples are detected.

