# Line-all-even sets after removing the mirrored-cap restriction

The target is Problem 5.1 of Kalmanovich and Nivasch in the supplied upstream statement, which asks for a finite set S such that in every direction, an even number of parallel lines meet S.
The results below are mathematical arguments with deterministic finite checks in C++.
They leave the unrestricted least cardinality open. The 34-point set used as a positive control comes from the supplied Lean proof.

## Counting lines

For a nonzero real vector $u$, the quotient map by $\mathbb R u$ identifies points precisely when their difference is in $\mathbb R u$. Thus the upstream count is the number of distinct occupied parallel lines, including singletons. A generic direction gives the size $n$ of the finite set, so $n$ must be even. Only secant directions need further checks. For each direction use the **loss** $n-N(u)$, where $N$ is the line count. A fiber of size $k$ contributes $k-1$. A new point toggles the loss once for each distinct direction to the old set. Counting all parallel pairs instead would give the wrong result for triples.

All reductions here use invertible affine maps. A general projective map may move points at infinity to finite positions, destroying parallelism. Throughout the report, a spanning set has real affine dimension three.

## Results

1. In the original grid the minimum remains 34 with **independently chosen** nonempty outer layers. With heights $0,1,2$, take $A,C$ from $\{0,2,4,6\}\times\{0,2,4\}$ and $B$ from the integer points of $[-1,7]\times[-1,5]$. There are exactly two labeled spanning solutions at **any** size. Both have equal caps and size 34.
2. Consider two additional classes. Use either a $5\times4$ or a $6\times3$ rectangular array of sites of spacing one for each cap. Translate each cap to coordinate minima zero. This normalization uses a translation plus a shear linear in height, so the statement about the middle layer refers to its coordinates **after** normalization.
   * For heights $0,1,h$ with **any integer $h\ge3$**, there is no spanning example of any size even when $B$ is an arbitrary finite subset of the real plane.
   * For heights $0,1,2$, there is no spanning example through size 34 if the two caps have different ordered-difference parities, again for arbitrary finite real $B$. If the parities agree, take $B$ from the half-integer lattice in the common cap bounding rectangle enlarged by one unit on every side. In this combined class the minimum is 34. Every recorded minimizer is an affine copy of the control.
3. **No subset of the 125 sites in the integer cube $[0,4]^3$ spans and is line-all-even, at any size.** This also excludes any invertible affine image of that grid. In particular an integer spanning example must have a coordinate span of at least five in every unimodular basis. This is a restriction on geometry. The global least cardinality remains open.

## An obstruction without a lattice or size hypothesis

**Proposition.** A finite spanning line-all-even set cannot be centrally symmetric off a plane through the center. More precisely, let $H$ be a plane through $o$ and assume $S\setminus H$ is nonempty and invariant under reflection in $o$. Then $S$ fails the line-all-even condition.

Put $o=0$, $H=\{z=0\}$ and write $B=S\cap H$. We can assume $|S|$ even, hence $|B|$ even. If $B=-B$, the whole set is centrally symmetric and omits zero. In the direction of any point, the central line is occupied and all other occupied lines pair off. So assume $E=B\mathbin{\triangle}(-B)$ is nonempty. For a generic real linear functional $f$ in the plane, let $e$ uniquely maximize $f$ on $E$. We have $f(e)>0$.

Of the points $(p,z)$ with $z>0$, choose one minimizing $(f(p)-f(e))/z$. Set $w=(p-e)/z$. Project along $(w,1)$ to $H$. Every upper point has intercept $p'-z'w$ with functional value at least $f(e)$, and one hits $e$. The lower intercepts are their negatives. The combined outer image $U$ is centrally symmetric, omits zero, and meets $E$ exactly in $\{e,-e\}$. Exactly one of this pair belongs to $B$ and all other hits in $B$ come in pairs. Therefore $|U\cup B|$ is odd. This argument also works with more than five occupied heights.

Two nonempty parallel layers alone always fail. For a generic planar functional the pair from the minimum of the first to the maximum of the second gives a unique cross-layer displacement. Its direction has loss one.

## Three layers with real coordinates

Use planar sets $A,B,C$ at heights $0,1,h$, all nonempty, and put $q=h-1$. In any planar linear functional write $A_-,A_+$ for the extreme values, and likewise for other layers. The largest functional value of a slope from the first to the second layer is $B_+-A_-$, and from the second to the last it is $(C_+-B_-)/q$. The extreme first-to-last slope is their weighted average. If the first two values differ, their larger one comes from a unique pair for generic functionals, violating even loss. Apply this also to the negative functional and use continuity. We get
$$
 q B_+ + B_- = C_+ + q A_-,\qquad
 q B_- + B_+ = C_- + q A_+.
$$
In particular $w_C=q w_A+(q-1)w_B$ for widths in every direction.

For the parity calculation write a finite set $F$ as a polynomial $\sum_{p\in F} X^p$ over $\mathbb F_2$ with planar real exponents. Multiplication adds exponents. Use $F^*$ for negation of exponents and $F_{[q]}$ for dilation by $q$. Nonzero products are nonzero, since a generic functional exposes a unique extremal summand in each factor. Maxima on support add under multiplication, first for generic functionals, then for all by continuity.

For nonhorizontal directions, index slopes by $q$ times the planar displacement per unit height. Even losses in those directions give the identity
$$
 (A^*B)_{[q]} + C B^* = G,\qquad
 G=\sum_{a\in A,\ c\in C,\ (qa+c)/h\notin B} X^{q(c-a)/h}.
$$
Each adjacent-layer hit counts once. The remaining first-to-last hits count only if the intervening point is missing. This counts a triple twice. Horizontal directions are checked separately. For fixed outer sets the displayed equations are affine linear in the middle membership bits.

### Unequal heights

Scale planar coordinates by $h$, so the cap sites are in $h\mathbb Z^2$. We show that $B$ is integral in these coordinates. Let $R$ consist of the nonzero residue classes of middle points modulo $\mathbb Z^2$. For $r\in R$ write $B_r$ for that part of the middle. The product $C B_r^*$ is nonzero, lies in class $-r$, and cannot meet $G$. Cancellation requires a class $s\in R$ with $-qs=r$. Since $R$ is finite, the map $s\mapsto-qs$ permutes $R$ if it is nonempty. In particular no such class maps to zero. For consecutive classes around a cycle,
$$
 w_C + w_{B_r} = q(w_A+w_{B_s}).
$$
Subtract the full width identity. The deficit $w_B-w_{B_r}$ is $q$ times the next deficit. Since $q>1$, all deficits vanish. Thus every such class contains the unique maximum of a generic functional on $B$, and at most one class is possible.

To exclude coexistence with integral points even in the interior, note first that the integral part $B_0$ would have to satisfy the same nonhorizontal equations on its own, since all possible intervening points are integral. It cannot be empty, since a generic extremal cap pair then gives a nonzero term of $G$. For $B_0$ the same unique-pair argument gives the full width identity (it only uses even losses). Hence it too contains the unique maximum. This rules out every nonzero residue class.

In the original units write $a,c$ for the cap widths along one coordinate, with both minima zero. The minimum and maximum of the scaled middle are
$$
 (q^2 a-c)/(q-1),\qquad q(c-a)/(q-1).
$$
Consequently $c\ge qa$ and $c-a$ is divisible by $q-1$. The divisibility holds for every integral functional, by solving the two extrema equations with integral cap extrema before scaling. For $h\ge6$ the short side of each tested rectangle has width at most three. It forces $a=0$ and then $c=0$ along that coordinate, making spanning impossible. For $h=3,4,5$ the exact systems in the logs have zero solutions. No candidate cap pair was removed by the cost test in any of these six runs.

### Equal spacing

Here $q=1$ forces equal widths. Double the planar coordinates of the caps. Form $D=A A^*+C C^*$, which records the difference of ordered-difference parities. Multiplying the slope equation by $A$ and adding $C$ times its reversal gives
$$
 D B = A G + C G^*.
$$
When $D\ne0$, a nonintegral residue class of $B$ would give a nonzero part of the left side disjoint from the integral right side. Thus $B$ is integral in the doubled coordinates. If the undoubled common width in one coordinate is $L$, then $G$ is supported between $-L$ and $L$ there. Write $2d$ for the maximum of $D$ in that coordinate, with minimum $-2d$. The right side lies in $[-L,3L]$, so the middle is confined to $[2d-L,3L-2d]$. Apply independently to both coordinates. This justifies the real-middle claim even when the two cap sizes differ.

The following filters are used only where applicable.

* If $C$ is a central reflection of $A$, the proposition applies. If the caps are collinear, equal widths force parallel lines. Shear to put both on the $x$ axis. Every nonzero row $B_y$ forces a row $B_{-y}$ by the slope equation. Indeed, the extreme first-to-middle displacement in that row occurs once and needs a middle-to-last match. Parity of the horizontal line count then excludes $B_0$. An extreme first-to-last displacement along the axis now has loss one.
* A single middle point is impossible at equal spacing. Translate it to zero, and set $U=A^*$, $V=C$, $T=U\cap V$, $P=U\setminus T$, $Q=V\setminus T$. Squaring the slope equation yields $(U+V+T)^2=UV$, since the removed terms correspond to $T$. Hence $T(P+Q)=P^2+PQ+Q^2$. If $P+Q\ne0$, a generic functional with maximum $m$ on the disjoint union of $P,Q$ gives maximum $2m$ on the right. The left is either zero or has maximum $m+\max T$, different from $2m$. Thus $U=V$, which gives odd total size.
* If a coordinate of $B$ is fixed, exactly one line in the perpendicular planar direction meets $B$. The number of distinct values of that coordinate on the two caps must therefore sum to an odd number. For a singleton at unequal heights the total size must also be even.

## Checking the three-layer computations

The fixed-box build of [layers.cpp](layers.cpp) runs all $4095^2$ ordered pairs. It uses neither cap normalization nor any of the geometric filters. [The complete log](logs/fixed.log) includes both witnesses. Each equation is built by toggling middle coefficients for the two kinds of adjacent hits. A cap-to-cap pair toggles the constant and, when available, the coefficient of its interpolated site. An extra row fixes total parity. Eliminate at the lowest present variable. A pivot in the constant column alone is a contradiction. Back substitution with the augmented bit set gives a particular solution. Repeating with each free bit and augmented bit zero gives a basis. Branch on each basis vector. In the bounded runs a branch can be dropped if the cost already exceeds 34 on coordinates that none of the remaining vectors can change. The fixed-box build uses a cutoff of 88, above all 87 available sites. It checks horizontal parity on every one of the 110,824 linear solutions.

| Cap masks | Systems | Consistent | Linear solutions | All tests |
|---|---:|---:|---:|---:|
| Different | 16,764,930 | 382 | 100,832 | 0 |
| Equal | 4,095 | 78 | 9,992 | 2 |

The independent [Python audit](audit.py) forms the unions of outer intercepts directly and pivots in reverse order. It checks the original equal-cap count and an asymmetric 3-by-2 control. The C++ fixed-box computation covers all unequal masks of the full box.

In the larger runs enumerate all normalized nonempty masks. Every pair passing the width test is considered up to simultaneous coordinate reflections, axis interchange for square boxes, and exchange of the caps only at equal spacing. A reflection is followed by renormalization. At equal spacing the two cap rectangles coincide, so the margin is preserved. Primitive integral normals tested include both axes and the normals of all possible cap segments. Only necessity of these width tests is used. In the unequal case the height order is fixed and pairs with zero last-cap width on an axis would be planar.

| Cap grid | $h$ | Representatives after width and symmetry tests | Systems solved | Spanning hits |
|---|---:|---:|---:|---:|
| 5 by 4 | 2 | 1,338,640,034 | 56,439,582 | 3 at 34 |
| 6 by 3 | 2 | 100,069,298 | 2,677,370 | 2 at 34 |
| 5 by 4 | 3 | 6,526,653 | 3,625,881 | 0 |
| 5 by 4 | 4 | 35,196 | 3,018 | 0 |
| 5 by 4 | 5 | 20,291 | 17,031 | 0 |
| 6 by 3 | 3 | 1,497,301 | 1,429,964 | 0 |
| 6 by 3 | 4 | 9,862 | 9,749 | 0 |
| 6 by 3 | 5 | 0 | 0 | 0 |

Each [log](logs/) includes nullities and the number of linear solutions before cost pruning. The two rectangles overlap and the counts are not counts of affine equivalence classes. The [wide run](logs/wide.log) additionally takes the 4-by-3 cap array and enlarges the common rectangle by **two** units per side for the half-grid in the $D=0$ case. Only one representative survived, at size 34.

## The integer cube

[box.cpp](box.cpp) searches subsets of the integer cube $[0,4]^3$. There is no cap pattern or requirement that every height be occupied. No size cut is used. The reductions for the five-height case require using the shorter-span results as well.

Translate the occupied vertical range to $0,\ldots,g$. Span zero is planar and span one fails by the two-layer argument. For $g=2,3,4$ represent a layer by a mask of 25 bits. The two extreme masks $A,D$ are nonempty. Reduce by simultaneous symmetries of the square and reversal of heights. Primitive directions are written $(x,y,k)$ with $k>0$, $|x|,|y|\le4$. A collision has vertical gap a positive multiple of $k$.

1. For $k=g$ there is only the gap from $A$ to $D$. Fix $A$ and solve the parity equations on $D$, one per primitive displacement.
2. For $g\ge3$ and $k=g-1$, the only possible pairs have heights $(0,g-1)$ or $(1,g)$. The parity constraints are linear on the two inner masks $B,C$ at heights $1,g-1$. No line is counted twice since two such gaps cannot fit. For $g=3$ also impose total parity. Gray enumeration visits each solution exactly once.
3. For even $g$ a center mask is still unknown. For every remaining nonhorizontal direction, compute the loss without the center. The new loss toggles once at each selected central site hit from any other layer, regardless of multiplicity. The corresponding union of shifted masks gives a linear row. Solve all rows and total parity. Every candidate is checked for horizontal parity using precomputed direction losses on each layer. The remaining small-denominator slopes are rechecked by inserting layers in order. The earlier layers projected onto a later one are combined by union before counting hits.
4. At $g=4$ the first 56 remaining slopes have denominator two. Fixing $A,D$ fixes the coefficients of the center variables for these slopes. For displacement $t=(x,y)$, the constant is the parity of hits from $A$ to $D$ with shift $2t$ plus hits from $B$ to $C$ with shift $t$. Row dependencies on the center coefficients give cheap necessary tests on the constants. The code stores each dependency as a mask of the original rows. The full center solver remains the final test.

For the 25-site masks at spans three and four, the implementation also discards any outer four layers paired by one central reflection. The center can be displaced from the cube center. It is determined by matching the first occupied site on one extreme face to the last on the opposite face in lexicographic order. The code verifies both reflected masks, including that no point maps outside the box. The proposition applies with the plane halfway between the extreme heights. At span three the solver also tests integral shifts with maximum absolute component three before horizontal parity. Such a shift cannot occur twice along one line in this box, so the XOR of the three adjacent overlap parities must vanish.

### Why the special cube reduction is exhaustive

If any coordinate span is less than four, permute coordinates and use the shorter-span results. Otherwise all spans are four. If a pair of opposite faces fails to be swapped by reflection in the cube center, choose that axis as vertical. All such outer pairs are processed by the general solver. In the remaining case the boundary is centrally symmetric. Denote planar reflection in $(2,2)$ by $R$. Then $D=RA$ and write $C=RB\mathbin{\triangle}E$. The mask $E$ is contained in the inner 3-by-3 square by boundary symmetry. It is nonempty by the proposition, since otherwise all layers outside height two would pair off.

For denominator three, the $A$ to $RB$ terms cancel exactly with the $B$ to $RA$ terms under reflection. Thus solve first for $E$ using only the $A$ to $E$ terms. For denominator two, pairs from $B$ to $RB$ with displacement $t$ correspond to ordered pairs of points in $B$ with sum $(4,4)-t$. One component is odd, excluding diagonal pairs. Swapping the pair shows that this contribution is even. Hence only $B$ to $E$ remains in the inner part of the constant. Each dependency in step 4 is now linear in $B$. Solve these equations, recover $C$, then run the full center test. The code allows extra possibilities on the boundary where doing so only enlarges the test class.

### Cube counts

| Vertical span | Outer representatives | Combinations before final filters | Candidates tested horizontally | Horizontal survivors | Spanning solutions |
|---|---:|---:|---:|---:|---:|
| [2](logs/cube_2.log) | 4,262,073 | 4,262,073 | 0 | 0 | 0 |
| [3](logs/cube_3.log) | 188 | 9,053,671,116 | 8,550,983 | 18,756 | 0 |
| [4](logs/cube_4.log) | 50,330 + 4,211,743 | 881,581,528 | 8 | 0 | 0 |

In the last row the outer counts distinguish the general and reflected cases. The latter gave just 63 nonempty interior patterns paired with their first face before solving for $B$. The combinations column counts visits to the procedure that tests the assigned noncentral layers. At span four, 283,168,906 such visits were excluded by the symmetry proposition. Of the remainder 1,442,266 passed the row dependency tests, and six consistent center systems gave the eight candidates. At span three every horizontal survivor failed a remaining slope test. These counts and the two-layer argument cover every spanning subset of the cube.

### Four heights

[four.cpp](four.cpp) uses a second implementation on a 4-by-4 footprint. It enumerates the two outer masks with the same maximum-gap restriction and solves for the two inner layers. For heights $0,1,3,4$ the maximum gap gives the odd-component filter, and gap three gives the inner equations. The final test explicitly lists all pair edges per primitive direction and marks the later endpoint once. The [consecutive run](logs/cross_four.log) agrees with [the mask solver](logs/cross_box.log) on 967,638 candidates, 338,704 passing horizontal parity, and zero passing all directions. The [gapped run](logs/gap.log) found no solution among 112,228 candidates. These four-height runs require both extreme heights occupied, allow missing inner layers, and have no size cutoff.

## Orbit and repair experiments

[orbits.cpp](orbits.cpp) exhausts nonempty unions through 32 of the complete orbits generated in each of six finite tests. It starts with nonzero sites in the integer cube $[-5,5]^3$ under tetrahedral rotations, octahedral rotations and full tetrahedral symmetry. The generators are cyclic coordinate permutation and a two-sign flip, with a quarter turn or transposition added for the two larger groups. Two further tests use $x_i=a_i+b_i\varphi$ with both coefficients in $\{-1,0,1\}$ under tetrahedral and octahedral rotations, where $\varphi^2=1+\varphi$.

The final test adds the order-five rotation about $(0,1,\varphi)$ to the tetrahedral rotations. In this icosahedral family the seeds are multiples of $(0,1,\varphi)$, $(1,1,1)$ and $(1,0,0)$ by $2(a+b\varphi)$ with $|a|,|b|\le2$ and first nonzero coefficient positive. The code checks that each required halving is exact. For every field difference multiply all components by the conjugate of the first nonzero one, then divide all six integer coefficients by their common gcd and fix the sign. The first nonzero component becomes rational, so proportional vectors have identical keys even under irrational scaling. Every orbit used has even size, so adding the origin would force odd size.

The [orbit log](logs/orbits.log) records 850,295 union tests across these overlapping families. Every union failed an exact secant test. No assertion extends this to arbitrary radii or arbitrary subsets of the algebraic lattice.

[repair.cpp](repair.cpp) uses MT19937 seeded with 20261227 per domain. It chooses random spanning seeds of four or six sites and grows toward even targets from 12 through 32. At each step it selects the best admissible single-site flip in the desired size direction, breaks ties pseudorandomly and temporarily forbids undoing recent flips. It also starts from all 561 deletions of two points from the control. In that run it can add sites in the 385-site box $[-2,8]\times[-1,5]\times[-1,3]$, including points outside the original three heights.

The [repair log](logs/repair.log) covers integer cubes with maximum coordinate 4, 5 and 6, the FCC lattice (also called $D_3$), BCC, a hexagonal prism in lattice coordinates, a gapped four-layer grid and the deletion runs. The hexagonal basis can be carried to Cartesian coordinates by a linear map. There were 101,309,692 trial moves scored. The runs check even sizes in the target range for spanning hits. They do not enumerate all configurations. The [closest recorded seed repair](near12.txt) has 12 points and fails three directions, with 7, 9 and 11 occupied lines. Both verifiers reject it.

## Scope of the evidence

The calculations are replayable exhaustive enumerations for the stated finite classes, with written proofs for the reductions. The audit of the logs is a consistency check. Recomputing the large enumerations requires the full replay. There is no Lean formalization of the negative results. Neither a sub-34 witness nor the exact global least value was obtained, so no new Lean upper-bound file or fresh kernel-check claim is made.
