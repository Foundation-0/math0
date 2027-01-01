# Linear edit stability from qualitative degree concentration

Let $g\ge7$ be odd, $G$ a simple graph of order $N>0$ and odd girth at
least $g$. Write
$$
F=D_2(G)/N^2,\qquad \varepsilon=1-g^2 F,\qquad
V=\frac1N\sum_v(\deg(v)/N-2/g)^2 .
$$
Count edits as unordered edge insertions and deletions on the same vertices.
The target is a complete $C_g$ blow-up with class sizes differing by at most
one, allowing empty classes.

**Local lemma for every such $g$.** Put $h=1/(100g^3)$. If $V\le h^3$
and $\varepsilon\le1/2$, then $\varepsilon\ge0$ and at most
$8g^2\varepsilon N^2$ edits suffice. In particular any counterexample to
the sharp bound has $V>h^3$.

**Consequence for $g=7,9,11$.** There is a constant $K_g$ such that
$\mathrm{ed}(G)\le K_g\varepsilon N^2$ for all these graphs. Equality
$F=1/g^2$ forces the complete balanced blow-up with equal sizes. This
improves the exponents $1/3$ in [#310](https://github.com/Foundation-0/math0/pull/310)
and $1/2$ in [#314](https://github.com/Foundation-0/math0/pull/314) for
$7,9$, and also treats $11$.

The key is to charge the irregular vertices to their lost mass in the
conjectured bound. The degree estimate is needed only at a fixed threshold.

## 1. A dense cycle of classes

All vertex-set sizes below are divided by $N$, all edge counts by $N^2$.
Delete the vertices with $|\deg(v)/N-2/g|>h$. Their mass is at most $h$ by
the assumption on $V$. The induced graph $H$ has minimum degree at least
$(2/g-2h)N$. It cannot be bipartite since $F\ge 1/(2g^2)>h$.

Let $C$ be a shortest odd cycle in $H$, of length $\ell$. As in
[#310, Section 3](https://github.com/Foundation-0/math0/blob/433237f5e94cfcf996dc2a7d099ee195a2684ce3/studies/erdos23-odd-girth-9-and-stability/REPORT_GIRTH9_AND_STABILITY.md),
each vertex has at most two neighbours on $C$, and two such neighbours
differ by two positions. Indeed the odd arc plus the two incident edges
is an odd closed walk, so its length is at least $\ell$. The complementary
even arc must have length two, and three positions cannot pairwise differ
by $\pm2$ modulo $\ell\ge7$. The cycle is chordless by minimality.
Hence $\ell(2/g-2h)\le2$, forcing $\ell=g$ since $2/g-2h>2/(g+2)$.

This cycle is shortest in $G$ too. Summing its degrees in $G$ gives at
least $(2-gh)N$ incidences, so at most $ghN$ vertices have fewer than
two neighbours on $C$. Discard these as well. Write $U$ for **all**
discarded vertices and $u$ for their mass, at most $(g+1)h$.

Number the cycle vertices $c_i$ modulo $g$. Partition the remaining vertices
into classes $A_i$ according to the pair $c_{i-1},c_{i+1}$ of neighbours.
Each $c_i$ lies in $A_i$. Edges between classes $i,j$ yield walks of length
three between each choice of the two pairs of neighbours. Closing by the even
arc, of length zero for identical endpoints, forces $j-i,j-i\pm2$ all into
$\{\pm1,\pm3\}$. Hence $j-i=\pm1$, since $\pm5$ are outside this set.

Write $a_i$ for the mass of $A_i$. Then $q_i=a_{i-1}+a_{i+1}$ is exactly
the remaining relative degree of $c_i$. Thus $|q_i-2/g|\le h+u$ and
$$
2a_i=\sum_{r=0}^{g-1}(-1)^r q_{i+1+2r}.
$$
This telescopes, and step two visits each index once. So
$a_i\ge1/g-g(h+u)/2>1/(2g)$. Each remaining vertex misses mass at most
$2h+u$ in its two potential neighbouring classes, by using $q_i\le\deg_G(c_i)/N\le2/g+h$ and subtracting its
remaining relative degree from $q_i$. In particular each class has mass
greater than twice this loss.

## 2. Classify vertices again using the whole core

Every walk of length at least two on the class cycle lifts to a walk
between **any prescribed endpoints** in its endpoint classes. Walk greedily
up to the last two steps. In the intervening class the two prescribed
neighbourhoods intersect, by the loss estimate. Repeated vertices are fine.

Call a class a contact of $v$ if $v$ has a neighbour there. Any two distinct
contacts must differ by two positions. Otherwise their odd arc has length
at most $g-4$. If the arc has length one, lengthen it to three by a
backtrack, still at most $g-4$. Lift it between the neighbours of $v$.
Closing through $v$ gives a forbidden odd closed walk. Thus there are at
most two contacts.

Assign **every** vertex with two contacts $i-1,i+1$ to class $J_i$, including
vertices originally in $U$. This preserves $A_i\subseteq J_i$. An edge
between assigned vertices gives length-three walks between contacts.
Their even class arcs must have length at least $g-3$, since shorter
positive arcs lift. Identical contacts are impossible too, since a
two-step backtrack lifts and gives a closed walk of length five. As before
only consecutive $J_i$ can be joined. This is where $g\ge7$ matters.

Let $B$ be the still unassigned set of mass $b$. It lies in $U$.
Let $p_i$ be the mass of $J_i$ and $e_i$ the edge mass of the join from
$J_i$ to $J_{i+1}$. Colour the assigned classes alternately except across
the cheapest join. Colour each vertex of $B$ opposite its only contact
in the original core, arbitrarily if there is none. Any extra monochromatic
edge now goes from $B$ into $U$. Consequently
$$
F\le \min_i e_i+bu\le (1-b)^2/g^2+bu .
$$
Indeed $e_i\le p_i p_{i+1}$ and some consecutive sum is at most $2(1-b)/g$.
Since $b\le u\le(g+1)h$, we have
$$
\varepsilon\ge b(2-b-g^2u)\ge b .
$$
This proves the bound, including when the initial hypothesis allowed
negative $\varepsilon$.

## 3. Pay for the edits

Each $e_i\ge F-bu\ge(1-2\varepsilon)/g^2$. Therefore
$r_i=p_i+p_{i+1}-2/g\ge-4\varepsilon/g$, by AM-GM and
$\sqrt{1-2\varepsilon}\ge1-2\varepsilon$. The $r_i$ sum to $-2b\le0$,
so $\sum_i|r_i|\le8\varepsilon$. Alternating around the odd cycle now
gives $|p_i-1/g|\le4\varepsilon$ by telescoping adjacent sums. The missing
portion of each join is at most
$p_i p_{i+1}-e_i\le 8\varepsilon+2\varepsilon/g^2$ since $p_i\le1$.

Choose integral target sizes as equal as possible. If $g$ does not divide
$N$, each $p_i$ is at distance at least $1/(gN)$ from $1/g$, whence
$1/N\le4g\varepsilon$. Thus each target proportion differs from $p_i$
by at most $4(g+1)\varepsilon$, also true when $g$ divides $N$.
Keep as many assigned vertices as possible in their own classes. The total
deficit to fill using $B$ and surplus vertices is at most
$4g(g+1)\varepsilon$ in mass. Complete the original joins, then change
only pairs touching a moved or unassigned vertex. The total edit fraction
is at most
$$
(8g+2/g+4g(g+1))\varepsilon\le8g^2\varepsilon .
$$

The exponent one cannot improve uniformly. Delete a single edge from the
balanced blow-up on $N=g m$ vertices. The cost drops by at most one and
alternating except at that join shows it drops by exactly one.
The edit distance is one, while $\varepsilon=g^2/N^2$.

## 4. Apply the certificates

The [five-point check](Five.md) for $g=7,9$ and the
[four-point check](K5.md) for $g=11$ give $\varepsilon\ge0$ and
$V\le M_g\sqrt{\varepsilon}$ with
$M_7=650$, $M_9=2942$, $M_{11}=16\,000\,000$.
Set $\eta=(h^3/M_g)^2$. At $\varepsilon\le\eta$ apply the local lemma,
otherwise use at most $N^2/2$ edits. Hence one can take
$K_g=\max(8g^2,1/(2\eta))$. The constants are deliberately loose.

These estimates also imply $V=O_g(\varepsilon)$ for all three values.
Changing one edge alters the sum of absolute degree deviations from
a given target by at most two. In the target blow-up each degree differs
from $2N/g$ by at most two, and the deviation is zero if $g\mid N$.
For small $\varepsilon$ use the rounding bound above, and for larger
$\varepsilon$ use $V\le1$. The normalized squared deviations are at
most the absolute deviations.
