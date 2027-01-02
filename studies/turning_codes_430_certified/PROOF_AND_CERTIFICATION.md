# Turning codes of spanning paths: certified $43/10 = 4.30$ all-left/all-right lower bound

## Certified headline theorem

For every set $S$ of $n \ge 3$ planar points in general position (no three collinear), let $f_S(w)$ count the permutations of $S$ whose consecutive triples have orientation signs $w$ (free start, every point used exactly once, nonadjacent edges may cross). Then

$$
f_S(L^{n-2}) = f_S(R^{n-2}) \;\ge\; n!\,\Bigl(\frac{10}{43}\Bigr)^{\!n}\,(n+1)^{-14421}.
$$

Consequently, for $C_n = \sup_{|S|=n} \bigl(n!/f_S(L^{n-2})\bigr)^{1/n}$,

$$
C_n \le \frac{43}{10}\,(n+1)^{14421/n},
\qquad
\limsup_{n\to\infty} C_n \le \frac{43}{10} = 4.30.
$$

This improves the earlier certified bound $227/50 = 4.54$ of [studies/turning_codes_sub454_audited](../turning_codes_sub454_audited/) by exactly $6/25 = 0.24$ in the base. Because $14421 < 17615 < 19000$, the sharpened polynomial factor guarantees strict pointwise improvement of the earlier finite-$n$ numerical bound for **every** $n$. (The whole-block argument alone gives the exponent $104180 < 105000$; Section 6 proves the smaller exponent $14421$ by a separate rounding rule. Both use the same geometric and interval certificates.)

**Corrected exact small-$n$ minima.** The exact global minima of $f_S(L^{n-2})$ over all general-position $n$-point sets are, for $n = 3,\dots,9$:

$$
3,\; 6,\; 17,\; 54,\; 201,\; 890,\; 4374.
$$

The previously claimed nine-point minimum was false: that example gives $4413$. The global minimum is $\mathbf{4374}$, attained at $(i, y_i)$ for $i = 0,\dots,8$ with

$$
(y_0,\dots,y_8) = (500,\,0,\,0,\,-6,\,10,\,20,\,-20,\,-36,\,-46).
$$

Section 7 proves all seven exact minima. This correction is independent of the large-$n$ argument. Notably $f_{\min}(7) = 201$ gives a seven-point base exceeding $\pi/2$ (Section 7.2).

## Release qualifications (retained in full)

1. **Fixed-centre benchmark qualification.** The $6/2^{1/3}$ comparison in arXiv:2612.11185v1 concerns paths whose consecutive triangles enclose a **specified** balanced centre. It is not an obstruction for the unrestricted problem, where non-enclosing triples are allowed; the present certificate permits non-enclosing triples.
2. **Both directions of the repaired middle-ray determinant argument** are proved across all $110 + 110$ geometric cycles (Section 2.3); the earlier containment argument had the direction wrong for two middle rays in each branch.
3. **Exact distinction between labelled keys and parameter points:** $57{,}229$ root-labelled cache keys versus $39{,}407$ distinct parameter points across $234$ knots and $18{,}096$ leaves, verified at both 44-bit and independent 96-bit precision, plus all $603{,}979{,}740$ labelled nonempty flooring subsets (of which exactly $12$ pure exceptional subsets use the two-word seam).
4. **Corrected exact small-$n$ minima** $3, 6, 17, 54, 201, 890, 4374$ for $n = 3..9$, highlighting the corrected $n=9$ global minimum $4374$ attained at $y = (500, 0, 0, -6, 10, 20, -20, -36, -46)$, and $f_{\min}(7) = 201$ exceeding $\pi/2$.

No claim of publication priority or worldwide record is made. The certified comparisons are exactly: (a) against $227/50 = 4.54$ of [studies/turning_codes_sub454_audited](../turning_codes_sub454_audited/), an improvement of $6/25 = 0.24$; and (b) against Theorem 1.4 (base $6$) of Antić et al., arXiv:2612.11185v1.

---

## 1. Scope and comparison

Write $[a,b,c] = \det(b-a, c-a)$, with positive sign for a left turn. The comparison is made against the earlier audited study [studies/turning_codes_sub454_audited](../turning_codes_sub454_audited/) in this repository, whose proof of its uniform bound and whose shipped verifier (including its separate census and run-law checks) were re-examined. The present result strengthens that uniform bound. It does not change the spectral or convex-run claims of that study. Under the convention used there, the start is free, each point occurs exactly once and nonadjacent edges may cross. Reversal reverses the order of turns and negates each, proving the equality of the all-left and all-right frequencies.

For $C_n = \sup_{|S|=n} (n!/f_S(L^{n-2}))^{1/n}$ the result gives $C_n \le (43/10)(n+1)^{14421/n}$ and $\limsup C_n \le 43/10$. The finite-$n$ bound includes its polynomial factor; it does not assert $f_S/n! \ge (10/43)^n$ without that factor. Since $2150 < 2270$, the base improves on $227/50$ by exactly $6/25$. The whole-block exponent $105000$ alone would not guarantee pointwise improvement of the numerical bound for every $n$; the new $14421 < 17615 < 19000$ does guarantee it.

The earlier study attributes base $6$ to Theorem 1.4 of Antić et al., arXiv:2612.11185v1. The $6/2^{1/3}$ comparison there concerns paths whose consecutive triangles enclose a **specified** balanced centre, with a cluster example counting $(m^2+3)(2m)!(m!)^4$ at $n = 6m$. Its cubed base is $108$, and $43^3 = 79507 < 108000$. That restricted obstruction is no lower bound for the unrestricted problem. The present certificate allows non-enclosing triples. Only the arithmetic and the theorem comparison are certified here; publication priority, any worldwide record, and exploratory optimization figures are explicitly not verified.

## 2. Geometry from an arbitrary set

### 2.1 Six sectors and a generic centre

Here is a direct six-partition argument making the geometric input explicit. Give each point a sufficiently small disk of unit mass with uniform density. Choose disjoint disks so that no line meets three, possible since the finitely many nondegenerate triples have positive minimum width. Add an everywhere positive smooth integrable density of total mass $1/2$, and normalize temporarily to a probability. Each directed angle $\theta$ has a unique parallel bisecting line. Signed offsets depend continuously on direction by strict increase of half-plane mass in the offset, continuity by dominated convergence, and tightness at infinity.

Use this directed median as the horizontal axis with origin the perpendicular foot from a fixed reference point. For $0 < \phi < \pi$ the right side of the median directed at $\theta+\phi$ has equation $X > b_\phi + Y\cot\phi$. Its mass in $Y>0$ increases strictly with $\phi$. For $\phi_2 > \phi_1$ the difference of the two right-hand sides decreases strictly with $Y$. If $b_2 \le b_1$ there is a strict gain above the axis. If $b_2 > b_1$ there is a strict loss below, hence a strict gain above since each right half has mass $1/2$. The limits are $0, 1/2$ as the directed median tends to the initial one or its reverse. Continuity gives unique continuously varying angles giving $1/6$ and $1/3$.

Upon replacing $\theta$ by $\theta+\pi$, both selected lines reverse in place, since opposite quadrants of two bisectors have equal mass. The signed difference between their intersections with the initial axis therefore changes sign. At a zero, the three lines concur. The two chosen masses give three equal upper sectors, and bisection gives three equal opposite sectors. In the original units each of the six sectors has mass $(n+1/2)/6$. At most six disks meet the lines. Thus each open sector has at least $(n+1/2)/6 - 1/2 - 6 > \lfloor n/6\rfloor - 7$ unspoiled centres, hence at least $\lfloor n/6\rfloor - 6$.

Move the common centre $O$ and directions slightly, preserving membership of the unspoiled centres. Avoid the finite exceptional incidences of a point on a line, $O$ on a point-pair line, or a line direction parallel to a point-pair difference. This removes angular coincidences modulo $\pi$ and same-side distance ties, including after relabelling. All original points, including those from spoiled disks, now belong to sectors.

In the large-size constructions put

$$
m = \lfloor n/6\rfloor - 8,\qquad N = 6m,\qquad 48 \le n - N \le 53.
$$

Select any $m$ points in each counterclockwise sector $S_0,\dots,S_5$, retaining at least two other points per sector. For each opposite pair order its $2m$ selected rays modulo $\pi$ and insert an antipodal divider strictly between ranks $m, m+1$. Avoid all remaining rays as well. The early and late bins $P_{2j}, P_{2j+1}$ have opposite bins six positions away. If $p_j$ is the late fraction in $S_j$, then $p_{j+3} = 1 - p_j$.

### 2.2 Reduction and the two rank cuts

Write $(x,y,z) = (p_0, 1-p_1, p_2)$. Rotating sector indices by two cycles these coordinates, shifting by three complements all of them, and reflecting $j \mapsto 5-j$ exchanges early and late and gives $(z,y,x)$. These generate all six permutations and their simultaneous complements. In reflected coordinates reverse the resulting permutation on pulling it back, preserving the lower count for $L$. Sort, complement when the median exceeds half, then sort again. This proves the full closed reduction

$$
0 \le x \le y \le z \le 1,\qquad y \le 1/2.
$$

Ties are harmless. The verifier checks the induced signed permutations symbolically.

Use the boundary between $S_5, S_0$ as the positive horizontal ray and $O$ as origin. The lower sectors have $Y < 0$. Put $d = |Y|$. In $P_7 \cup P_8$ the populations are $m(1-x), m(1-y)$. Choose the nearest $m(1-y)$ of their union by $d$, and call the number from $P_7$ $A_3$. In $P_9 \cup P_{10}$ the populations are $my, mz$. Choose the nearest $my$, with $A_4$ from $P_9$. Use strict separating thresholds $c_3, c_4$ in the rank gaps. When the selection is empty choose a positive threshold below all relevant distances, or any positive value for an empty union. All inner distances are strictly smaller than the appropriate threshold and all outer distances strictly greater. Either order of the thresholds works at equality. There is no assumption that the orders occur with equal frequency or that they order the normalized parameters.

Let $r_3 = A_3/(m(1-y))$ and $r_4 = A_4/(my)$, taking $r_4 = 0$ when $y = 0$. Write $h_3 = r_3(1-y)$, $h_4 = r_4 y$. Keep bins $0,\dots,6$ with their indices. Replace each of $7,8,9,10$ by its inner then outer part, giving bucket pairs $(7,8),(9,10),(11,12),(13,14)$. Bucket $15$ is bin $11$. Their normalized masses are

$$
6b = (1-x,\,x,\,y,\,1-y,\,1-z,\,z,\,x,\,h_3,\,1-x-h_3,\,1-y-h_3,\,h_3,\,h_4,\,y-h_4,\,y-h_4,\,z-y+h_4,\,1-z).
$$

The coordinates are nonnegative, $\sum b_i = 1$ and $Nb_i$ is the actual population. Both branches certify the whole parameter box, even combinations that cannot occur geometrically. Empty buckets cause zero flow by nonnegativity.

### 2.3 Complete determinant classification

Let $F(i)$ be the fine bin of bucket $i$, so $F = (0,1,2,3,4,5,6,7,7,8,8,9,9,10,10,11)$. Cycles are identified only under cyclic rotation. Each uses three distinct buckets. The independent generator tests every three-element subset of the 16 labels against the following rules. The resulting sorted oriented lists agree entry by entry with the originals.

* **Enclosing.** In cyclic order, three forward bin gaps all below six are necessarily between two and five. Antipodality makes all three actual angular gaps strictly smaller than $\pi$, since each point is in an open bin. All three cross products about $O$ are positive. Their sum is the orientation determinant, and $O$ is inside. This gives 84 cycles including all bucket copies.
* **Two lower, one upper.** Write the lower points in angular order as $U = (-at,-a)$, $V = (-bs,-b)$ with $a,b > 0$ and $t > s$. Write the upper one as $W = (cr,c)$ with $c > 0$. Here $X/Y$ strictly decreases in angle on either half-plane, with the same folded bin order. Then

$$
[U,V,W] = ab(t-s) + bc(r-s) + ac(t-r).
$$

If $a \le b$ and $r \ge s$, the last two terms equal $ac(t-s) + (b-a)c(r-s) > 0$. If $b \le a$ and $r \le t$, they equal $bc(t-s) + (a-b)c(t-r) > 0$. The first test is forced when $U$ is inner, $V$ outer, their thresholds are ordered accordingly and $F(W) < F(V)-6$. The second uses the opposite depth comparison and $F(W) > F(U)-6$. No condition on the other angular comparison is needed.
* **Three lower.** With endpoints $U,V$ as above, let the middle ray carry $M = (-cr,-c)$, $t > r > s$. Now

$$
[U,V,M] = b(a-c)(r-s) + a(b-c)(t-r).
$$

For $c < \min(a,b)$ this is positive, and $M$ is inside $\triangle OUV$. For $c > \max(a,b)$ it is negative, so **$[U,M,V] > 0$**. The point on the chord along the middle ray has depth between $a$ and $b$. In the second case the ray reaches the chord before $M$. This is the case the earlier containment explanation missed; **both directions of the middle-ray argument are required and proved**.

The following table specifies every extra cycle. For a displayed pair append any listed upper bucket as third point. Already counted enclosing cycles are removed. LE means $c_3 \le c_4$ and GE means $c_4 \le c_3$.

| Kind | LE | GE | New per side |
|---|---|---|---:|
| First cut | $(7,10):0,1$ and $(8,9):2,\dots,5$ | same | 6 |
| Second cut | $(11,14):0,\dots,3$ and $(12,13):4,5$ | same | 6 |
| Across cuts | $(7,12):0,1$ and $(7,14),(9,14):0,\dots,3$ | $(8,11):2,\dots,5$ and $(10,13),(8,13):4,5$ | 7 |
| Both in $S_4$ | $(9,12):0,1,2$ | $(10,11):3,4,5$ | 3 |
| Middle ray nearer | $(8,12,9),(8,14,9)$ | $(8,14,11),(10,14,11)$ | 2 |
| Middle ray farther | $(7,12,13),(9,12,13)$ | $(7,10,11),(7,10,13)$ | 2 |

For the $S_4$ pair the median strictly separates $P_8$ from $P_9$, giving $t > s$ even within one sector. The upper comparison is with the folded opposite median. For a concrete failure of the earlier containment explanation take $U = (-120,-60)$, $M = (-30,-150)$, $V = (16,-40)$ with thresholds $70, 100$. Folded $X/Y$ values $2, 1/5, -2/5$ fit bins $7, 9, 10$ with successive folded dividers $5/2, 1, 1/2, 0, -1/2$. They realize $(7,12,13)$. The chord depths are at most 60, but the middle depth is 150 and $[U,M,V] = 14040 > 0$.

Thus each list has $84+6+6+7+3+2+2 = 110$ cycles. The two lists intersect in 96. The sign arguments allow arbitrarily narrow bins and arbitrarily large depth ratios. Changing the relative order of points within any one open bin cannot defeat a test that compares different bins.

The function `geometry_check_points` accepts arbitrary integer representatives, origin, axis and thresholds in units of the absolute axis determinant. It checks all ranks, all point triples for general position, and the cycle signs. The stress tests use 2000 fans, 20 equal-threshold cases, 220000 positive determinants, and wrong-order counterexamples for all 28 branch-specific labels. Interchanging inner and outer labels separately invalidates all 52 non-enclosing entries across the branches. These fans can be extended to balanced populations by doubling each unsplit bin with nearby generic points, using $m = 4$ and all five fractions $1/2$. The determinant proof gives universality.

A positive three-cycle itself forms a nondegenerate triangle. Longer words can cross. For instance $(10,1),(-10,10),(-2,-10),(10,2)$ has both turns positive and the first and third edges intersect. Repeated bucket names below always use different labelled points. A requirement of noncrossing paths would change the theorem.

## 3. The five-dimensional rate certificate

### 3.1 The objective and the closed cover

For a cycle indexed by $c$ with one rotation $(i,j,k)$, give equal weight $w_c$ to its three transitions. The displayed rotation sends state $(i,j)$ to $(j,k)$. The checker finds 108 different directed states and 330 different transitions on each side. Write $f_e$ for total weight leaving state $e$. Balance follows cycle by cycle. Bucket mass is the sum of weights of cycles containing the bucket. Consequently $\sum w_c = 1/3$ and $\sum f_e = 1$. With natural logs, and $0\log 0 = 0$, define

$$
H(b) = -\sum_i b_i \log b_i,\qquad
G(w) = 3\sum_c w_c \log w_c - \sum_e f_e \log f_e,\qquad
J = H(b) + G(w).
$$

The conditional entropy of the next letter given the pair is $-G$. These are explicit feasible flows. No optimization or assumption of strong duality is required. Section 5 derives the sign and the frequency inequality.

Use $z = y + (1-y)t$ with $t \in [0,1]$. The inverse is defined everywhere since $1-y \ge 1/2$. In units of eighths the $(x,y)$ vertices numbered 0 through 6 are

$$
(0,0),\,(0,4),\,(4,4),\,(0,2),\,(2,4),\,(2,2),\,(1,1).
$$

Join the three midpoints $3,4,5$ of triangle $012$. In LE alone bisect $035$ along the segment from 3 to midpoint 6 of $05$. Thus the closed triangles in the table below tile the domain. Cross each with $[0,1]$ for $t$ and both closed halves of each $r$ interval independently. The 20 and 16 roots cover the entire region including all boundaries. Each branch has its own flows.

At each root take one barycentric weight and one weight from each of the three interval factors. More explicitly, for triangle weights $\alpha_i$ and local interval coordinates $t,u,v$ the 24 coefficients are

$$
\mu_{iabc} = \alpha_i\,T_a(t)T_b(u)T_c(v),\qquad T_0(s) = 1-s,\quad T_1(s) = s.
$$

Here $u = 2r_3 - s_3$, $v = 2r_4 - s_4$ for the half indices $s_3, s_4 \in \{0,1\}$. The coefficients are nonnegative and sum to one. With $D = 1440$, the integer row $A_j$ at each corner gives $w = \sum_j \mu_j A_j / D$. Rows are indexed by (vertex, $t$, $2r_3$, $2r_4$). All keys were checked for uniqueness, all stored indices for distinctness and range, and all values for positive integrality. The standalone checker contains dense data in lexicographic key order. Columns are regenerated by the geometric rules. There are $126 + 108$ rows, $5714 + 4841 = 10555$ positive entries, row sums $480$, and $2016 + 1728 = 3744$ exact bucket identities. All 16 masses in §2 are affine in the triangular variable with the other variables fixed, and separately affine in each interval variable. Hence the marginal equalities hold throughout the roots. The same interpolation identity holds on every subprism.

For a row of outgoing weights $a_i$ with sum $s$, the function $\sum_i a_i \log(a_i/s)$ is convex. On positive coordinates its second variation is $\sum h_i^2/a_i - (\sum h_i)^2/s \ge 0$ by Cauchy–Schwarz. Continuity includes zero entries and the zero row. Summing gives convexity of $G$. For $g(x) = -x\log x$ on the interval $[a,b']$ spanned by a bucket's corner masses, the chord lies below $g$. The average of the corner $g$ values therefore dominates that chord evaluated at the mean. The maximum vertical defect is bounded by

$$
\delta(a,b') = \min\Bigl\{\frac{(b'-a)^2}{8a},\ \frac{b'}{e}\Bigr\}.
$$

Use only the second expression at $a = 0$, and zero on a constant interval. The first bound follows by comparing the error with $(x-a)(b'-x)/(2a)$ via $|g''| \le 1/a$. The second follows from the lower chord over $[0,b']$, whose defect is $x\log(b'/x) \le b'/e$. Applying both inequalities with the **same** interpolation weights gives

$$
J(\text{any point}) \le \max_{\rm corners} J + \sum_{i=0}^{15} \delta_i.
$$

This is a continuous bound. Bounding $J$ at corners alone would be insufficient.

### 3.2 Signs, logarithms and outward rounding

At a corner write $B_i, C_c, F_e$ for bucket, cycle and state numerators with denominator $Q$. Direct cancellation gives

$$
QJ = Q\log Q - \sum_i B_i \log B_i + 3\sum_c C_c \log C_c - \sum_e F_e \log F_e.
$$

Positive coefficients take upper logs and negative coefficients take lower logs. Round the sum divided by $Q$ upward, including when negative. Subtract a **lower** log of $43/10$ obtained as lower log of 43 minus upper log of 10. The integer implementation uses the difference of endpoint logs for ratios. No logarithm of zero is requested.

**Source table.** For $1 \le p/q \le 2$ set $r = (p-q)/(p+q) \in [0,1/3]$. Use $\log(p/q) = 2\sum_{k\ge0} r^{2k+1}/(2k+1)$. In `_atanh_tight` the internal scale is $2^{64}$. Both endpoints of the scaled power enclose their target after every multiplication by $r^2$ with floor or ceiling, by monotonicity. The divisions by odd integers also round outward. The last retained exponent is 55. If $U$ bounds the scaled $2r^{55}$ from above, the remaining tail is at most

$$
\frac{U}{57}\,\frac{r^2}{1-r^2} \le \frac{U}{8\cdot 57}.
$$

The code adds $\lfloor U/(8\cdot 55)\rfloor + 2$, safely larger. For positive $r$ its upper power cannot round to zero, and $r = 0$ returns exactly zero. The 20-bit reduction uses floor and ceiling. The same proof covers $\log 2$ and all 129 endpoints for the 128 intervals.

**Residual.** For integer $k \ge 1$, $e_0 = \lfloor \log_2 k\rfloor$, let $l = \lfloor 128k/2^{e_0}\rfloor$, $m_0 = l\,2^{e_0}/128$. Both source shifts implement this normalization exactly. The residual argument $r = (k-m_0)/(k+m_0)$ is below $1/(2l+1) \le 1/257$. Three terms end at power 5. For an upper scaled fifth power $V$ including the factor 2, the tail is bounded by $V/[7(257^2-1)] < V/65536$ for $V > 0$. Thus $\lfloor V/65536\rfloor + 1$ covers it. Zero residual is exact. The reciprocal upper bound in the source uses $\sum_{j=0}^{22} 1/j! < e$ and rounds its reciprocal upward. For integer endpoints $a_0, b_0$ over $Q$, the two defect bounds before scaling are $(b_0-a_0)^2/(8a_0Q)$ and $b_0/(eQ)$. Both are rounded upward before taking their minimum.

**Independent check.** The second enclosure uses $2^{96}$ and $-\log(1-u) = \sum_{j\ge1} u^j/j$ with $u = 1 - 1/s$. A grid of 1024 intervals handles $s \in [1,2]$ with 104 terms at the endpoints. The residual uses 10 terms with $u < 1/1024$. The scaled powers computed downward lose less than two units by contraction ($u \le 1/2$), and each divided term loses less than three. The omitted tail is at most $2u^{k+1}/(k+1)$ after $k$ terms. The code checks by exact powers that it costs less than one scaled unit on every call, so adding $3k+1$ suffices. The degree-36 even alternating partial sum for $\exp(-1)$ independently rounds to the same 44-bit upper integer $6471803571004$.

The independent grid recovers the adjacent 44-bit endpoints for all 129 table arguments, with exact zero at one. The extracted table fingerprint agrees. In a separate comparison run all table entries, both sorted cycle lists, every dense knot entry and both 44-bit log endpoints at every used argument were matched directly against the source. The standalone replay also checks that the 96-bit bounds fit **inside** the 44-bit brackets for every one of 271399 distinct positive integer log arguments, and that the 96-bit upper excess never exceeds the rescaled 44-bit one. The proofs of the tails do not depend on a fingerprint or on the sampled input range.

### 3.3 Subdivision, receipts and controls

The program takes only the integer rows and a string of split choices as mathematical certificate data. A separate extraction run recorded the decisions of the supplied search. The checker does not call its search, split heuristic, geometry, log functions, or graph code. Reading the string in preorder, 0 terminates a node, 1–3 bisect triangle edges $01, 12, 02$, and 4–6 bisect $t, u, v$. Each edge split replaces one endpoint by the midpoint in one child and the other endpoint in the other child. These two triangles cover the parent, sharing the median segment. An interval split covers the parent with both closed halves. No open boundary is dropped. All roots must finish and the stream must be exhausted exactly.

The checker computes the barycentric determinant, inclusion, exact half-volumes and root volume sums. At depth $d$ the common numerator scale is $1440\cdot 2^d$. Reduced corner denominators divide it exactly. It evaluates all 24 corners of every node, checks interpolated marginals against the parameter formula by exact division, and checks agreement of normalized flows at coincident geometric points. It independently reconstructs each node's 44-bit corner maximum, all 16 gaps and the signed excess. Hashes of those values **with the node coordinates** match the instrumented extraction run. Each terminal excess must be strictly negative at both precisions. There are no capped or unresolved nodes.

| Branch and triangle | $s_3s_4=00$ | $01$ | $10$ | $11$ |
|---|---:|---:|---:|---:|
| LE 036 | 22 | 20 | 563 | 1415 |
| LE 635 | 58 | 52 | 528 | 1924 |
| LE 314 | 152 | 128 | 230 | 291 |
| LE 542 | 679 | 518 | 1400 | 1838 |
| LE 345 | 188 | 161 | 569 | 959 |
| GE 035 | 177 | 115 | 596 | 282 |
| GE 314 | 284 | 139 | 204 | 137 |
| GE 542 | 656 | 506 | 1187 | 1059 |
| GE 345 | 272 | 181 | 356 | 250 |

| Measurement | LE | GE |
|---|---:|---:|
| All nodes | 23370 | 12786 |
| Certified leaves | 11695 | 6401 |
| Maximum depth | 31 | 23 |
| Root-labelled corners | 36442 | 20787 |
| Distinct $(x,y,z,r_3,r_4)$ | 25547 | 13860 |
| Largest leaf upper excess, numerator over $2^{44}$ | $-5912137$ | $-17351628$ |
| Largest leaf upper excess, numerator over $2^{96}$ | $-26626169339065601031604$ | $-78144914053913060562036$ |

The worst upper bound over all leaves is strictly negative, proving $J < \log(43/10)$ everywhere. These bounds need not locate the maximum. Direct power comparison for each knot against $p/q$ uses

$$
(qD)^D \prod_c C_c^{3C_c}\ \mathrel{\lessgtr}\ p^D \prod_i B_i^{B_i} \prod_e F_e^{F_e},
$$

omitting zero terms. All knots pass $43/10$. Five LE and four GE rows exceed $17/4$, including the largest LE row $(6,1,2,2)$; those weights are ruled out at that target only. In addition to the source's one-unit increase, a second control moves a unit between columns while preserving the row sum, exposing a marginal failure on each side.

## 4. Integer paths after flooring

### 4.1 All subsets, including the exceptional support

Initially use the supplied rule. Set $\lambda_j = N\mu_j/D$, $M_j = \lfloor \lambda_j\rfloor$, and use $W_c = \sum_j M_j A_{jc}$ copies of each rotation of cycle $c$. The counts are entrywise at most the ideal $Nw_c$. They preserve pair balance, and the number $k_i$ of uses of bucket $i$ is at most $B_i = Nb_i$. The unused mass is

$$
L = N - 3\sum_c W_c = N - D\sum_j M_j < 24D.
$$

For $n \ge 69174 = 48D + 54$, $N \ge n - 53 \ge 48D + 1$, and $\max_j \lambda_j \ge N/(24D) > 2$. Thus some $M_j \ge 2$. In fact $N = 69126$ at the cutoff. This uses the 24 **root** rows even when the interval proof reached a very deep leaf. Replacing them by 24 interpolated leaf rows and silently retaining denominator 1440 would be invalid.

In the pair graph a positive cycle consists of three directed arcs on three states. Every incident state has in- and out-degree, and every arc has a directed return path. Unused states play no part. Each weak component is strong. The independent checker also searches forward and backward explicitly. For each branch exactly three rows have two strongly connected components, at $(0,1,2,r)$ for $r = 0,1,2$. All six actual rows coincide as weighted cycles, with components

$$
\begin{array}{ll}
A:& (0,5,7)\cdot 72,\ (0,5,10)\cdot 96,\ (0,7,10)\cdot 72,\\
B:& (3,5,14)\cdot 72,\ (3,7,14)\cdot 96,\ (3,10,14)\cdot 72.
\end{array}
$$

All other 228 rows are strongly connected on their active states. In each root every pair of ordinary rows shares an **ordered pair** state, and each ordinary row meets both exceptional components if present. Unions of strongly connected graphs with a common state are strongly connected. Consequently any nonempty union containing an ordinary row is strong, even in a mixed root. Pure exceptional unions have exactly the components displayed above. No third component or isolated active state can occur.

The code checks this argument and independently counts subsets by a union recurrence. Start with multiplicity one at the empty cycle support. For each row with support $P$, add the multiplicity at $U$ both to $U$ and to $U \cup P$ in the next table. This counts each **labelled subset** exactly once even for identical rows. For each resulting nonempty support run the directed component test, reusing answers only on exactly equal cycle masks within a branch.

| Side | Roots | Distinct supports | Supports counted per root then summed | One SCC | Two SCCs |
|---|---:|---:|---:|---:|---:|
| LE | 20 | 17497 | 29224 | 335544294 | 6 |
| GE | 16 | 3923 | 7956 | 268435434 | 6 |
| Total | 36 | — | 37180 | 603979728 | 12 |

Exactly 32 roots contain no exceptional copy, and four contain two each. Hence $4(2^2-1) = 12$ and $36(2^{24}-1) = 603979740$. This includes subsets that need not be realizable by flooring.

**Flooring control repair.** The four source triples have three components, but they do not result from the cited twelve-bin example. In particular bin 1 is empty there. For the old $m = 9$ case take $u,v \in \{0,1\}$ and labels $\{0, 3-u, 4+v, 7, 8+u, 11-v\}$. Weight this corner by $(5-u)(5-v)/81$. Split its six labels uniformly over complementary pairs of enclosing triples, and give both triples of each split nine times the corner weight divided by the number of splits. This has the populations $(9,0,4,5,5,4,0,9,5,4,4,5)$. The computed multiplicities are eight $25/36$, eight $10/9$, four $8/9$. Flooring the combined counts leaves eight cycles with three components of 5, 5 and 9 states. This reproduces the actual failure of unrestricted cycle flooring.

### 4.2 Opening and joining

An admissible opening $(a,b,c)$ is an enclosing rotation with successive coarse gaps $2,3$ in either order. Every row contains such a rotation of numerator at least **12**. The minimum, across rows, of the maximum eligible numerator is 12 in each branch. In one SCC choose a robust rotation from a surviving row, for example one with maximal $M_j$ **including exceptional rows**. Remove a single copy of each of its three rotated arcs. Balance and positive support persist. This also corrects the potential gap in using the first eligible triangle from the largest ordinary row in a mixed example. The largest ordinary multiplicity need not be two.

Take a residual Euler circuit rooted at $(a,b)$. Record the first bucket of each departing pair, then append $a,b,c$. Consecutive states overlap by one letter, and the circuit returns to $(a,b)$, so its last departures continue correctly into the appended letters. Cyclically the restored word has exactly the original arc counts. Linearly its first two labels are $a,b$ and last two $b,c$. The opening restores all three bucket occurrences. The outer sectors are of opposite parity.

For the exceptional union open $A$ with $(10,0,5)$ and $B$ with $(14,3,7)$. Both have multiplicity at least 96 before removal under the block rule. Form the two words as above and put $A$ first. The only cross-boundary windows are $(0,5,14)$ and $(5,14,3)$, both with gaps $(5,5,2)$ in fine bins. The initial pair has sector gap 2 and the final pair has gap 2. The outer sectors are 4 and 3. The seam joins **linear words** and the original graph still has two SCCs. In particular the construction needs no unsupported claim about a single Euler tour through that graph.

### 4.3 Reserves and injectivity

Fix $k_i$ selected points in each bucket in advance. Any bijection onto the word's occurrences works, by §2. Every unused selected point and every reserve goes into one of two pools according to sector parity. Each pool contains points in all three of its alternating sectors. Any such three points, one per sector, enclose $O$ by the strict angular gaps. Thus $O$ is interior to the pool hull. A pair of these sectors fits in an open half-plane through $O$, so each of the three supplies a hull vertex. Hull order around an interior point is angular order. The counterclockwise hull therefore has an edge from each sector to the next of that parity.

For first core sector $s$, make the last edge of the prefix a counterclockwise hull edge $s-4 \to s-2$. For last sector $d$, start the suffix with $d+2 \to d+4$, all indices modulo six. These are separate pools. Extend the suffix by deleting the previous point and taking the outgoing counterclockwise supporting edge at the current point of the remaining hull. The old supporting line puts all candidates strictly on the left. The current point remains extreme after deletion, and the final single candidate also turns left. Construct the prefix backwards by the clockwise version and reverse. This exhausts both pools without revisits.

Of the four windows across those joins, the ones using both endpoints of a pool edge have coarse gaps $(2,2,2)$. The others have either those gaps or cyclic gaps of sizes $2,3,1$. Any gap 3 is the already certified core pair with fine gap at most 5. All actual angles are strictly below $\pi$. The checker tests both fine-bin choices of each pool endpoint. This proves all four turns regardless of point assignments.

For counting, fix all choices of support, opening, root, actual used sets and deterministic pool paths before varying the circuits and assignments. The fixed pool lengths recover the labelled core. For the exceptional case the two lengths are also fixed by the component masses. Bucket labels are read from the points. Removing the appended triples recovers the residual departures, with the last transition determined by return to the specified root. Hence one recovers the rooted successor lists below and the point bijections uniquely. No cyclic-shift factor, parallel-edge labelling factor, or arbitrary endpoint assumption enters the count.

## 5. Uniform bound without Stirling's formula

Let $T^*$ be the ideal real transition matrix and $T'$ the integer matrix after removing the $s = 1$ or $2$ opening triangles. Then $T^* = T' + \Delta$ with $\Delta \ge 0$ and total removed mass $h = L + 3s$. For row sums $d_e$ put

$$
E(T) = \sum_e d_e \log d_e - \sum_{e,j} T_{ej} \log T_{ej}.
$$

Here $E(T^*) = -NG(w)$. Normalize the ideal counts by $N$ and reveal the indicator for membership in $\Delta$ before the successor is chosen. The chain rule for conditional entropy gives

$$
E(T^*) \le E(T') + h\log 16 + N H_2(h/N)
\le E(T') + h\log(16eN/h).
$$

Indeed conditioning on the state cannot increase the binary indicator entropy, the removed row has at most 16 next letters, and $-(1-p)\log(1-p) \le p$. This avoids differentiating near a zero flow. Since $h \ge 1$, $N \le n$ and $16e < 48 < n+1$, the loss is at most $2h\log(n+1)$.

For each residual component choose a directed spanning tree toward the specified root, possible by reverse breadth-first search. At each state order its multiset of successors, requiring the tree successor to be last at each nonroot. At least a fraction $1/d_e$ of all multiset orders there qualify. Start at the root and follow the lists. The first stop must be the root by balance. If an edge remained unused, the remaining graph would be balanced, and the unused last exit from any state with unused outgoing edges would force its parent to have unused outgoing edges too. Propagation to the exhausted root is impossible. Thus all lists are consumed and reconstructed by the walk.

For one row with positive counts $t_j$, sum $d$, support size $q$, the multinomial coefficient is at least $\exp(dH(t/d))/(d+1)^q$. Under probabilities $t_j/d$, the type $t$ is a mode. Moving one count from a surplus $i$ to a deficit $j$ at type $u$ increases probability by the factor $u_i t_j/((u_j+1)t_i) > 1$. There are at most $(d+1)^q$ types. This proves the bound by evaluating the modal probability. Multiply over all rows, skipping zeros. There are at most 330 supported transitions and 108 states **in total across the components**. The last-exit cost is at most one factor $n+1$ per state. This yields at least

$$
\exp E(T')\,(n+1)^{-330-108}
$$

rooted word choices.

Point assignments contribute

$$
\prod_i k_i! \;\ge\; \frac{\prod_i B_i!}{(n+1)^L}
\;\ge\; \frac{N!\exp(-NH(b))}{(n+1)^L}
\;\ge\; \frac{n!\exp(-NH(b))}{(n+1)^{L+53}}.
$$

For the middle inequality the multinomial probability at counts $B_i$ under probabilities $b_i$ is at most one. The two other steps bound each omitted factorial factor by $n+1$. Section 4 gives the injection for the product of these choices. It follows that

$$
f_S(L^{n-2}) \ge n!\exp(-NJ)(n+1)^{-(L+53+2h+330+108)}.
$$

Now $J < \log(43/10)$, hence $\exp(-NJ) \ge (10/43)^N \ge (10/43)^n$. For the whole-block rule

$$
L \le 24D - 1 = 34559,\quad h \le 34565,\quad
L + 53 + 2h + 330 + 108 \le 3(34559) + 503 = 104180 < 105000.
$$

The symbol $K_{\rm exact}$ is exact arithmetic for this chosen envelope. It is not a sharp loss. For instance $L$ is divisible by six under this rule.

For **every** $3 \le n < 69174$ use the supporting-edge procedure on the whole set. Start with any counterclockwise hull edge. Deleting the previous vertex and repeating, as in §4.3, gives a path by induction on the number of remaining points. For $n = 3$ the only remaining point is strictly left. The same induction handles $4, 5$ and larger sizes without any division by a core size. Since $n! \le n^n < (n+1)^{104180}$ in this range, one path suffices. The program also checks all $69171$ sizes by outward-rounded logs with $K = 105000$. The largest upper excess is $-2560780032594730007/2^{44}$ at $n = 3$. The large proof is a direct count at every $n$ above the cutoff, so no recurrence assumption across the cutoff is needed.

## 6. A tighter rounding rule for pointwise comparison with the earlier 227/50 bound

This is an additional certificate on the same rows. Keep $\lambda_j = N\mu_j/D$. Drop a row if $\lambda_j < 1/5$. Otherwise, **before summing the rows**, use $\lfloor \lambda_j A_{jc}\rfloor$ copies per rotation. The ideal counts still dominate entrywise. If $n \ge 6966 = 24D/5 + 54$, then $N \ge 6913$ and $\max_j \lambda_j \ge 1/5$. At least one row survives.

A retained row has the support of its entries $A_{jc} \ge \lceil 1/\lambda_j\rceil$, an integer level from 1 through 5. The directed checker verifies all five levels for every row. Each ordinary row stays strongly connected, and every exceptional row keeps both components. At level 5 the ordinary clique and both exceptional intersections still hold within every root. Every retained support contains its level-5 support, so these intersections persist when the levels differ. The five individual connectivity checks ensure extra states have not formed new components. Each row has an admissible opening of original weight at least 12, hence at least $\lfloor 12/5\rfloor = 2$ copies. The two exceptional openings have at least $\lfloor 96/5\rfloor = 19$. Section 4 applies unchanged to these surviving supports. This explains why the failure in §4.1 does not apply to this restricted, per-row operation.

If $q_j$ is the number of positive entries in row $j$, a dropped row loses strictly less than $D/5 = 288$ mass. A retained row loses strictly less than $3q_j$. The largest root sum $\sum_j \max(288, 3q_j)$ is 6963, including for example LE triangle $542$ with halves $01$. Hence $L \le 6962$ and $h \le 6968$. For $h \ge 48$, $16e < h$, so the finer entropy inequality in §5 loses at most $h\log(n+1)$. For $h < 48$ the old $2h \le 94$ fits under the same uniform cap 6968. Therefore

$$
K = 6962 + 53 + 6968 + 330 + 108 = \boxed{14421}.
$$

For $3 \le n < 6966$, $n < 14421$ and the same one-path argument suffices. This proves the stated pointwise improvement with no dependence on the validity of any previous bound.

## 7. Exact small-size minima

Write $m_n = \min_{|S|=n} f_S(L^{n-2})$. A point-set witness gives an **upper** bound on $m_n$ and a **lower** bound on $(n!/m_n)^{1/n}$. An earlier discovery code compared four examples at each size, so its extremal-min field could only make that witness claim. The following table separates the data from the extremal proof. The last column gives the integer $k$ such that $k/10000 \le (n!/m_n)^{1/n} < (k+1)/10000$.

| $n$ | Convex | Double chain | Nested | Previous best witness | Exact $m_n$ | $k$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 3 | 3 | 3 | **3** | 12599 |
| 4 | 8 | 8 | 6 | 6 | **6** | 14142 |
| 5 | 25 | 21 | 17 | 17 | **17** | 14782 |
| 6 | 96 | 78 | 54 | 54 | **54** | 15398 |
| 7 | 427 | 295 | 203 | 201 | **201** | 15844 |
| 8 | 2176 | 1408 | 912 | 890 | **890** | 16107 |
| 9 | 12465 | 6927 | 4437 | 4413 | **4374** | 16338 |

### 7.1 Why the finite enumeration covers every set

Choose an extreme point as label 0 and origin. Rotate so that every other point has $Y > 0$, using a strictly supporting line. Sort by $x = -X/Y$. These values are distinct by general position, and $[0,i,j] > 0$ for $0 < i < j$. The nonanchor signs are preserved by mapping to $(x, 1/Y)$ because $(X,Y,1) \mapsto (-X, 1, Y)$ has determinant $+1$ and each row is divided by positive $Y$.

On four increasing nonanchor indices $i < j < k < l$, let $A,B,C$ be the three consecutive slopes and $p,q,r$ the positive horizontal gaps. With $a = B-A$ and $b = C-B$, the four signs in order $ijk, ijl, ikl, jkl$ are those of

$$
a,\quad a + \frac{r}{q+r}b,\quad \frac{p}{p+q}a + b,\quad b.
$$

After positive normalization these are samples on the segment from $a$ to $b$ in order, so the signs change at most once. No zero occurs. This is a necessary condition. Enumerating all arrays satisfying it can include unrealizable arrays, which is safe for a lower bound.

Append the rightmost nonanchor $t$. Give each earlier pair $i < j$ the Boolean variable $p_{ij}$ for positivity of $ijt$. An old positive $ijk$ forces $p_{ij} \ge p_{ik} \ge p_{jk}$, and a negative one reverses both inequalities. These are precisely the constraints on new quadruples. Compute transitive closure of the implications for a positive variable. Branch on the first undecided variable by either excluding it or including its full positive closure if disjoint from the excluded set. Every closed set follows one unique branch at each step. Start with the empty nonanchor array and retain **all** parents for extension. For counting at each size one may fold the fan reflection $i \mapsto n-i$ on positive indices. Reversing the order of a triple changes sign and reflection changes it again. The relabelled reflected array has the same $L$ count by path reversal. The checker selects just one representative per such pair.

| $n$ | Generated arrays | Representatives counted |
|---:|---:|---:|
| 3 | 1 | 1 |
| 4 | 2 | 2 |
| 5 | 8 | 5 |
| 6 | 62 | 36 |
| 7 | 908 | 461 |
| 8 | 24698 | 12428 |
| 9 | 1232944 | 616637 |

### 7.2 Exact counting and attainment

For a subset $U$ containing distinct $a,b$, let $D(U,a,b)$ count the permitted orderings **starting** with $a,b$. The two-point value is one. Otherwise

$$
D(U,a,b) = \sum_{\substack{c \in U\setminus\{a,b\}\\ \det(b-a,\,c-a) > 0}} D(U\setminus\{a\}, b, c).
$$

The third point partitions the possibilities, giving the formula by induction. Sum over ordered starting pairs at the full set. The original forward DP with ending pairs computes the same object. The independent fan DP packs counts for different arrays into 16-bit lanes of arbitrary-precision integers. For a fixed start a lane never exceeds $7!$. At nine points all three disjoint consecutive triples in positions 1–3, 4–6 and 7–9 must be positive. Independent swaps of their first two entries partition permutations into orbits of eight, with at most one qualifying permutation per orbit. Thus the total is at most $9!/8 = 45360 < 65536$. For smaller sizes $8! < 65536$. All partial sums are nonnegative, so no carry can corrupt a different lane.

The minimum over this superset equals the displayed $m_n$ in every row, and each is attained. The checker independently evaluates integer point determinants on all ordered triples, rejects any zero, uses a separate recursion extending to the left, and directly enumerates all permutations for each attaining example and the old nine-point witness. The first six attaining sets are the source examples, with the new nine-point set given at the top. Convex counts agree with $n$ times the number of alternating permutations of $n-1$ letters, enumerated directly. Brackets use $m_n k^n \le n!\,10000^n < m_n(k+1)^n$. The old nine-point example still has floor 16322 on that scale.

For the comparison with $\pi$, the integer comparison $5040\cdot 20000^7 > 201\cdot 31416^7$ is strict. To justify the comparison with $\pi$, let $\alpha = \arctan(1/5)$ and $\beta = \arctan(1/239)$. Double-angle identities give $\tan(2\alpha) = 5/12$ and $\tan(4\alpha) = 120/119$, hence $4\alpha - \beta = \pi/4$ in the first quadrant. The first five alternating terms for $\alpha$ give an upper bound and the first two for $\beta$ a lower bound. Exact common-denominator comparison yields $\pi = 16\alpha - 4\beta < 31416/10000$. Thus the **seven-point** base exceeds $\pi/2$. A fixed-size example alone places no such lower bound on a limiting rate with a polynomial prefactor.

## 8. Executable verification and reproducibility

### 8.1 Live paths and negative controls

The five returned paths were checked against their lifted integer coordinates and bucket metadata. For the source lift $p'_i = M p_i + (i, i^2)$, reducing the determinant modulo $M$ gives $(j-i)(k-i)(k-j)$, of magnitude strictly between zero and $M$ for distinct indices since $M > n^3$. Primality is unnecessary. If the original determinant is nonzero its scaled leading term has magnitude at least $M^2$. With $A = \max(1, \max_i \|p_i\|_\infty)$, the absolute cross-term coefficient is at most $8An^2$ and the constant term at most $n^3$. Thus the chosen $M = 16(1+A)(n+1)^4$ preserves its sign. One control has determinant zero before lifting and nonzero residue after lifting. A separate 210-point slope check tests another sample.

The three original paths of length 2892 and two of length 3606 give $15878$ strict turns. They use two reserves per sector in examples smaller than the theorem's cutoff. Each has just one surviving row with $M_j = 2$, even though both prime-size examples use all 24 positive interpolation coefficients before flooring. The first path uses the seam. The five paths have crossing nonadjacent edges, for example zero-based edge pairs $(0,6),(0,5),(0,8),(0,417),(0,956)$ respectively.

The independent generator uses integer points with residues $(i^2, i)$ modulo $(n+1)^3$, the reversed Vandermonde argument. Signed heights put points in prescribed cut bands. Ordered $X/Y$ blocks separate folded rays, with distinct offsets within a block. It checks exact median counts and cut positions, walks the residual lists, restores the openings, assigns distinct labels and peels both pools. The seven full tests use $m = \lfloor n/6\rfloor - 8$ and total **362181** strictly positive turns.

| Test | $n$ | Used core | Unused core |
|---|---:|---:|---:|
| Pure exceptional seam at cutoff | 69174 | 69120 | 6 |
| LE eighth knot, $n \bmod 6 = 5$ | 69269 | 69120 | 96 |
| GE balanced | 69192 | 69120 | 24 |
| LE all 24 rows, whole blocks | 69744 | 69120 | 576 |
| GE all 24 rows, whole blocks | 69744 | 69120 | 576 |
| LE all 24 rows, refined | 7536 | 6282 | 1206 |
| GE all 24 rows, refined | 7536 | 6153 | 1335 |

The two mixed pairs use the barycentre of the first triangular cell, $t = 1/2, r_3 = 3/4, r_4 = 1/4$ and equal weights $1/24$. The checker also replays the extreme support levels 1 and 5 of every row. The supplied reversed-depth determinants are $-14300, -9598, -7720, -1710$ on one side and $-28400, -2800$ with the order reversed on the other. Sections 2–3 give the stronger independent controls. Section 4 reconstructs the flooring control and Section 7 proves the exact minima.

### 8.2 Reproduction

The source review covered the complete discovery program, including machine inspection of every literal knot entry. The standalone verifier `verify_turning_codes_430_certified.py` requires only Python's standard library. Its dense integer rows and preorder decisions are untrusted inputs, checked for feasibility and complete coverage. SHA-256 comparisons additionally identify the particular data and run. The mathematics above supplies the continuous, geometric and counting implications. This is a computer-assisted proof with an independent executable finite check.

Run from the directory containing the program. The tested interpreter was CPython 3.14.8.

```sh
python3 -I -B       verify_turning_codes_430_certified.py > run1.out 2> run1.err
python3 -I -O -B    verify_turning_codes_430_certified.py > run2.out 2> run2.err
python3 -I -B -W error verify_turning_codes_430_certified.py > run3.out 2> run3.err
cmp run1.out run2.out && cmp run1.out run3.out
wc -c run*.err        # all zero
sha256sum run1.out verify_turning_codes_430_certified.py
```

All three runs exit zero, produce byte-identical stdout and zero bytes of stderr in each mode. AST inspection finds zero bare assertions, zero floating literals, zero float or complex conversions and zero true divisions. Exact SHA-256 receipts and runtimes are recorded in `README.md`.

For trace comparison, traverse roots in reverse table order and within each triangle in reverse half-index order. For triangle splits visit the child replacing the smaller endpoint index first. For interval splits visit the upper half first. Each hashed record is Python's tuple representation followed by a line feed, with the triangle, two half indices, barycentric denominator and ordered numerator triples, the three local (denominator, low numerator, high numerator) groups flattened in order, 44-bit corner maximum, tuple of 16 rounded defects, and signed excess. The embedded hints need no heuristic to reproduce them. An incorrect hint, gap estimate, or missing subtree cannot be accepted merely by matching aggregate leaf counts.

**Release qualification.** The theorem, both finite-size estimates and the corrected exact minima are cleared on the stated permutation model. The four qualifications listed at the top — the fixed-centre benchmark scope, both directions of the middle-ray argument, the labelled-keys versus parameter-points distinction with the full flooring-subset census, and the corrected $n = 9$ row — are retained in full.
