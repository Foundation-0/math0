# How fast the count grows

The count satisfies
$$
 n(n-1)\log 3-O(n\log^2 n)\ \le\ \log a(n)\ \le\ n(n-1)\log 3.
$$
In particular, $a(n)^{1/[n(n-1)]}$ tends to 3. The upper bound counts every assignment. For the lower bound we construct a family at one common score.

## A rectangle of fixtures

Let $u,v$ be positive multiples of three. In a rectangle with $u$ home teams and $v$ visitors, require each of the three outcomes to occur equally often in every row and column.

Build a strip of $u/3$ rows. Each row has at least $3^v/(v+1)^2$ balanced choices. The largest trinomial coefficient occurs at equal counts, since shifting one item from a larger part to a smaller one increases the coefficient when the gap exceeds one. There are at most $(v+1)^2$ possible counts.

A strip has at most $(u/3+1)^{2v}$ column profiles, recording counts of the first two symbols in each column. Keep the largest class with one profile. Pick three strips independently from it. Stack them after cyclically shifting the three outcome names by zero, one and two positions respectively.

Each column now has equal counts. Each row stays balanced, and undoing the shifts recovers all three choices. Thus the number of rectangles is at least
$$
 3^{uv}(v+1)^{-2u}(u/3+1)^{-6v}.
$$

## Covering the fixtures

Write $n=12m+r$, with $m\ge1$ and $0\le r<12$. Partition the first $12m$ teams into groups of 12. Split the list of groups as evenly as possible into two lists, repeating until each list has one group. At every split fill both directed rectangles independently by the construction above.

Every pair from different groups meets at exactly one split. Each team earns $8/3$ points per opposing team on average over these fixtures. Relative to drawing every game, its gain is $8(m-1)$ points.

## Reaching the same score for all teams

For every unfilled pair use two draws or split the wins in a fixed order. A split adds one point to both teams relative to two draws. Our target gain is $8m$. The remaining $r$ teams draw with one another.

Write $r=3a+b$ with $0\le b<3$. Number each group from 0 to 11. For each triple of remaining teams, assign them different residue classes modulo three. Each splits with the eight members outside its assigned class, in every group. Each of the last $b$ teams splits with the eight members of classes 0 and 1, called marked members.

Every remaining team gains $8m$. Every group member gains $2a$ from the triples. Marked members gain another $b$. The required degrees of the graph of internal splits are therefore $d=8-2a$ on unmarked members and $d-b$ on marked ones.

* Start with the cycle on 12 vertices and join all pairs at circular distance at most $d/2$. This gives degree $d$.
* For $b=1$, delete the four edges $\{3i,3i+1\}$ for $0\le i<4$.
* For $b=2$ and $d\ge4$, delete the cycle on the eight marked members in circular order. Consecutive marked members have distance at most two.
* For $b=2,d=2$, use only a cycle on the four unmarked members.

All teams finish on $2(n-1)+8m$ points. The tests check the degrees for every remainder.

## Counting the choices

The rectangles cover $12m(12m-12)=n(n-1)-O(n)$ fixtures. At each depth the sum of $u+v$ over both directions and all splits is at most $2n$. The loss in the logarithm from the two factors in the rectangle bound is therefore $O(n\log n)$ per depth. There are $O(\log n)$ depths, giving the stated bound.
