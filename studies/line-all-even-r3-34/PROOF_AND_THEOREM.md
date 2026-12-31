# A spanning line-all-even set with 34 points

**NEW_QUANTITATIVE_RECORD** relative to the public results located in [the audit](triage_log.md). The result for Problem 5.1 of [Kalmanovich and Nivasch](https://arxiv.org/abs/2612.11566) is an upper bound. The unrestricted minimum is open.

For a nonzero vector $u$ put $L_u=\mathbb R u$. Write $N_S(u)=|\{p+L_u\mid p\in S\}|$. Let $m_d$ be the least cardinality of a finite, nonempty, affinely spanning $S\subset\mathbb R^d$ for which all these counts are even. Call this parity property *line-all-even*. The counts are counts of occupied lines, including singletons.

**Theorems.**

1. $m_3\le34$. This improves the [36-point bound](https://github.com/octopus-sios/math-killer/blob/93fd87bac30e321f2a6ce8e2d5199244c09368e3/results/line-all-even-nonplanar-min/PROOF.md). [LineEven34.lean](LineEven34.lean) proves this assertion with the upstream quotient definition.
2. In the explicit three-layer grid of Section 3 the minimum is 34, with exactly two labeled configurations, interchanged by reflection.
3. For $d\ge3$,
   $$
   2d+2\le m_d\le\min(16d-14,\,8d+14).
   $$
   Thus the minimum has linear order. In dimension four the construction gives 46 points. In the repeated three-layer construction of Section 4 the coefficient 8 is optimal. [A separate argument](DIMENSION_LOWER_BOUND.md) proves the lower bound and improves it to $m_d\ge 56(d+1)/25-11$ for $d\ge1000$.

The second and third results are mathematical arguments with exact computational checks. Only the first is claimed as a Lean proof.

## 1. Coordinates and direct proof

Use the following two planar sets. Each row gives all first coordinates for its indicated second coordinate.

| $y$ | $A_y$ | $B_y$ |
|---|---|---|
| 0 | 0, 2, 4, 6 | −1, 0, 2, 4, 6, 7 |
| 1 | empty | −1, 7 |
| 2 | 2, 4 | empty |
| 3 | empty | −1, 1, 5, 7 |
| 4 | 0, 6 | −1, 0, 1, 5, 6, 7 |

Set
$$
 S=(A\times\{-1,1\})\cup (B\times\{0\}).
$$
There are $8+18+8=34$ distinct integer points. From $(0,0,-1)$ the differences to $(2,0,-1),(0,4,-1),(0,0,1)$ have determinant 16. Thus the affine span over the reals is all of $\mathbb R^3$. The Lean file translates every height up by 1, preserving all differences.

For a pair $a\ne b$ take $v=a-b$. To each point $p$ assign
$$
 K_v(p)=(v_1p_2-v_2p_1,\ v_1p_3-v_3p_1,\ v_2p_3-v_3p_2).
$$
The keys agree at $p,q$ exactly when $p-q\in L_v$. Indeed, pick $j$ with $v_j\ne0$. Vanishing of the minors of $v,p-q$ gives $p-q=((p_j-q_j)/v_j)v$, and the converse follows by substitution. Thus the number of distinct keys is the upstream line count.

The finite calculation in pseudocode works for negative coordinates and repeated lines of any size.

```text
D = empty set
for each unordered pair of distinct points a,b of S
    v = a-b
    divide v by the gcd of the absolute values of its coordinates
    negate if necessary to make its first nonzero entry positive
    insert v into D
for each v in D
    increment H[number of distinct K_v(p) for p in S]
```

| Occupied lines | 10 | 16 | 20 | 22 | 24 | 26 | 28 | 30 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Directions | 1 | 1 | 1 | 2 | 2 | 2 | 6 | 46 | 84 |

The [individual direction table](directions.tsv) also records losses by inserting the points in lexicographic order. For each direction, an insertion fails to create a new occupied line exactly if some earlier point has that direction from the inserted point. Count this once per inserted point regardless of the number of earlier points on the line. All 561 pairs are included, giving 145 unoriented directions. [The minor calculation](check_minors.py) also checks the number of pairs within the resulting fibers. [An independent calculation](verify_conjecture_result.py) divides each difference by its first nonzero coordinate in $\mathbb Q$, forms one graph per direction on all 34 vertices, and counts connected components. These components are exactly the line fibers since parallelism to a fixed one-dimensional subspace, allowing zero difference, is an equivalence relation.

If an arbitrary real $u\ne0$ identifies two distinct points, $u$ spans the same real line as a tested difference. Otherwise all 34 images are distinct. This covers every $u$, proving the assertion. The three occupied heights give an **odd** hyperplane count for the vertical normal. This witness cannot settle the separate all-even question.

## 2. Mechanism of the construction

For arbitrary finite planar sets $A,B$, use the same definition of $S$. Call the two equal outer layers the caps. In a horizontal direction the total count is twice the planar count on $A$, plus the count on $B$. Hence the horizontal test is precisely evenness of all planar counts on $B$. In particular $|B|$ must be even, by a direction avoiding the finitely many secants.

Each nonhorizontal direction has a unique representative $(w,1)$, $w\in\mathbb R^2$. Intersect each occupied line with height zero. Its intercept is $p-zw$ for a point $(p,z)$. Put $U_w=(A+w)\cup(A-w)$. Then
$$
 N_S((w,1))=|U_w|+|B\setminus U_w|.
$$
For fixed $A$ this is **affine linear modulo two in the membership bits of $B$**. The zero slope condition is $|A\cap B|\equiv|A|\pmod2$.

A different form is useful in the search. Put $f(w)=|\{(b,a)\in B\times A:b-a=w\}|$. For $w\ne0$ put
$$
 g(w)=|\{(a,a')\in A^2:a-a'=2w,\ (a+a')/2\notin B\}|.
$$
Under the necessary condition that $|B|$ is even, inclusion-exclusion for the three intercept sets gives, modulo two,
$$
 N_S((w,1))\equiv f(w)+f(-w)+g(w). \tag{1}
$$
Indeed the two middle-cap pair intersections yield the first two terms. A cap-cap coincidence at the midpoint cancels its triple-intersection contribution if that midpoint is occupied by $B$. All remaining cap-cap coincidences contribute once. The individual cardinalities sum to an even number.

For the displayed witness, $|A\cap B|=6$. Both $f(w)+f(-w)$ and $g(w)$ are odd exactly on
$$
 \{\pm1,\pm2,\pm3\}\times\{\pm2\}.
$$
These two lists can be reproduced by toggling the two differences for every middle-cap pair, then independently toggling half the ordered cap differences with missing midpoint. This cancellation allows many missing midpoints. For $B$ the planar secants give 4, 8, 12, 14 and 16 occupied lines in respectively 1, 1, 2, 6 and 30 directions. All other planar directions give 18. This gives a second small calculation in addition to the direct spatial proof.

## 3. Sharp finite result

Take identical caps $A\ne\varnothing$ and use precisely the allowed sites
$$
 A\subseteq\{0,2,4,6\}\times\{0,2,4\},\qquad
 B\subseteq([-1,7]\times[-1,5])\cap\mathbb Z^2.
$$
No symmetry is imposed within either planar set. The grid has 12 cap sites and 63 middle sites. Allow even the empty middle layer provisionally. Here are exhaustive proof details.

1. For each of the $2^{12}-1=4095$ nonempty caps form the equations of Section 2, including even $|B|$. Every relevant slope lies in the integral box $[-7,7]\times[-5,5]$, since a collision requires a middle-cap difference or half a cap-cap difference. Each half-difference is integral. Outside this list the intercept sets are disjoint, so there is no additional condition.
2. In [layers.py](layers.py) rows are grouped by twice the slope up to sign. A middle-cap difference toggles one variable. Each unordered cap pair toggles the constant and the midpoint variable if available. Zero slope is handled separately. Elimination by lowest set bit preserves the equations. A pivot in the augmented column alone rejects a system. Otherwise back-substitution with that column fixed to one gives a particular solution. Varying each free variable separately with augmented bit zero gives a basis. Gray code runs through all sums exactly once.
3. The nonempty affine solution spaces have the following dimensions.

| Dimension | 2 | 3 | 4 | 5 | 6 | 8 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Cap choices | 10 | 28 | 20 | 6 | 8 | 2 | 4 |

This gives 78 consistent systems and 9,992 middle layers counted with their caps. For every solution of cost $2|A|+|B|\le34$, check planar parity. For a primitive direction $(r,t)$ the lines are labeled by $tx-ry$. On lines with at least two points the number of incident points minus the number of distinct labels is the total loss from $|B|$. Singleton lines have zero loss.

4. The only survivors are the displayed configuration and its reflection $y\mapsto4-y$. Both span. The threshold 34 is justified by Section 1. A separate replay in [verify_conjecture_result.py](verify_conjecture_result.py) directly forms $U_w$, pivots from the high bit, fills each free bit in both ways, and checks all planar intercept counts for $0\le r\le8,\ |t|\le6,\ (r,t)\ne0$. These ranges include one representative of each possible planar secant. It reproduces the dimension table and both full point sets.

This establishes the two-minimizer claim in the stated box. No reduction of arbitrary real sets to this grid is asserted.

## 4. Reusing the middle layer in higher dimensions

Let the three-layer set in Section 2 be line-all-even and spanning. In $\mathbb R^2\oplus\mathbb R^s$, $s=d-2\ge1$, set
$$
 T_s=(B\times\{0\})\ \cup\
 \bigcup_{i=1}^s (A\times\{-e_i,e_i\}).
$$
It contains a spanning copy of the three-dimensional seed and its differences include $(0,2e_i)$ for every $i$. It spans, and its cardinality is $|B|+2s|A|$, even. Consider a direction $(w,v)\ne0$.

* If $v=0$, separate the layers. The contribution of $B$ is even and the $2s$ copies of $A$ contribute an even total.
* If $v$ has support $\{i\}$, the three layers with last components $0,\pm e_i$ give the seed count. Every point in the other $2(s-1)$ layers is alone on its line, since its last component cannot differ by a nonzero multiple of $e_i$ from another allowed last component. They add an even number.
* With two nonzero components, there are no collisions unless their absolute values agree. In the latter case rescale $v$ to $\epsilon e_i-\eta e_j$ with signs $\epsilon,\eta$. The only ordered pairs of last components with difference $v$ are $(\epsilon e_i,\eta e_j)$ and $(-\eta e_j,-\epsilon e_i)$. No other positive multiple is possible. The two pairs are disjoint, so all collisions are doubletons. For each ordered pair $(a,a')\in A^2$ with $a-a'=w$ there is one collision in each pair of layers. The total loss is even, including when $w=0$.
* Larger support cannot occur in a difference. Every line is then a singleton among the occupied lines.

Applying the construction to Section 1 gives $18+16(d-2)=16d-14$. For the smaller coefficient take the [published 38-point seed](https://github.com/patators-commits/line-all-even-r3-record-38/blob/e006342e049332748266f7b0e52d94326af371ec/LineAllEvenRecord38/Core.lean) with caps
$$
 A'=\{(0,0),(2,0),(0,2),(-2,-2)\}.
$$
Its 30 middle points are specified here for reproducibility.

| $x$ | allowed $y$ in $B'$ |
|---|---|
| −5 | −3 |
| −4 | −5 |
| −3 | −3, −2, −1, 0, 1 |
| −1 | −4, −2, −1, 0, 1, 4 |
| 0 | −3, −1, 1, 3 |
| 1 | −2, 0, 1, 3 |
| 2 | −1, 1, 3, 5 |
| 3 | −2, 0, 3 |
| 4 | 3 |
| 5 | 1 |

For this seed the same two independent checks give absolute tetrahedral determinant 8 and the following 136 directions.

| Lines | 16 | 22 | 28 | 32 | 34 | 36 |
|---|---:|---:|---:|---:|---:|---:|
| Directions | 3 | 3 | 6 | 24 | 25 | 75 |

The [source of this seed](https://doi.org/10.5281/zenodo.25633670) is credited for the three-dimensional example. The resulting size after repeating the caps is $30+8(d-2)=8d+14$. Both families are tested in dimensions 3 through 6. The support argument proves the result for all $d\ge3$.

## 5. Why a cap of four is sharp in this construction

Suppose that nonempty finite $A$ and finite $B$ in the real plane give a line-all-even three-layer seed. We prove $|A|\ge4$ without any lattice assumption.

**Collinear caps.** By an invertible affine change in the plane put $A$ on the horizontal axis. Write $B_y=\{x:(x,y)\in B\}$, and use $A_0$ similarly. For $y\ne0$, equation (1) gives $f(t,y)\equiv f(-t,-y)$ for every $t$, because $g(t,y)=0$. If $B_y\ne\varnothing$ take $t=\max B_y-\min A_0$. Then $f(t,y)=1$, proving $B_{-y}\ne\varnothing$. Thus the nonzero occupied heights pair off. Planar horizontal parity for $B$ forces $B_0=\varnothing$. If $|A|=1$ the vertical count $|A\cup B|$ is now odd. Otherwise take $w=((\max A_0-\min A_0)/2,0)$. The two shifted caps meet in exactly one point and neither meets $B$. This gives odd union size, again a contradiction.

**Triangular caps.** Normalize three noncollinear cap points to $(0,0),(2,0),(0,2)$. Vertical parity forces $f(0)=|A\cap B|$ odd. Sum (1) over one representative of each nonzero pair $\{w,-w\}$ where a term is nonzero. The sum of the two $f$-terms is $|A||B|-f(0)$, odd. The sum of the $g$-terms is the number of unordered cap pairs with midpoint outside $B$. Hence that number is odd.

Restrict (1) now to integral $w$, keeping **both** signs. Only $B\cap\mathbb Z^2$ contributes to $f$ at these arguments. Work in $\mathbb F_4=\mathbb F_2[t]/(1+t+t^2)$, and weight a term at $w=(i,j)$ by $\chi(w)=t^{i+2j}$. The zero slope can be included by setting $g(0)=0$, since the two $f(0)$ terms cancel. The weighted sum of $f(w)$ factors as
$$
 \left(\sum_{b\in B\cap\mathbb Z^2}\chi(b)\right)
 \left(\sum_{a\in A}\chi(-a)\right)=0,
$$
because the second sum is $1+t+t^2$. The opposite-sign sum also vanishes. Each missing midpoint contributes $\chi(w)+\chi(-w)=t+t^2=1$, since the three half-differences are, up to sign, $(1,0),(0,1),(1,-1)$. Thus the number of missing midpoints is even, a contradiction. The verifier also evaluates all eight midpoint patterns in this field.

Consequently every seed of this form costs at least eight additional points per subsequent dimension, attained by the 38-point seed. This sharp coefficient is specific to this operation.
