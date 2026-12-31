# A numerical criterion for triangles and low neighbors

**Example of the criterion.** In any connected graph with degrees in
$\{4,5,6\}$, write $n_6$ for the number of degree-six vertices. If
the triangles among degree-five vertices can all be hit by a set of
at most $n_6/11$ degree-five vertices, then $\Phi\le1$, strictly unless
the graph is 4-regular. No separation of the degree classes is required.
The merged companion [#361](https://github.com/Foundation-0/math0/pull/361) now proves the potential bound on the entire connected $\{4,5,6\}$ class except $K_6$, without this numerical condition. The theorem below retains its separate scope for connected graphs with low neighbors, including cases with $m\le 2n$.

## Statement

Let $G$ be finite, simple, nonempty and connected. Low means degree below
four. At each vertex of degree at least four let $c$ be its degree minus
four and $l$ its number of low neighbors. All these data are taken in $G$.
Use the following types and credits for vertices with $c>0$.

| Type | $(c,l)$ | Credit |
|---|---|---|
| O | $(1,0)$ | 0 |
| L | $(1,1)$ | 0 |
| B | $(2,0)$ | $1/25$ |
| C | all other positive allowances | $1/8+(c+l-3)/4$ |

In each connected component of the graph induced by O, use either rule
below. Sum the resulting costs over these components.

* Select any set meeting every triangle of the component. The cost is
  $11/25$ per selected vertex. Use the empty set if there are no triangles.
* Pay $1/4$ per vertex of the component.

In addition, for **each** degree-four vertex add the cost given below.
The placement of the other edges is unrestricted.

| $l$ | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| $\beta_l$ | 0 | $2/3$ | $5/7$ | $1/3$ | 0 |

**Theorem.** If total credits cover total costs, then $\Phi(G)\le1$.
Equality holds exactly for a singleton or a 4-regular graph. Thus for
$m\le2n$ one has $D_4\le i$, with equality exactly for 4-regular graphs.

## Changing the exponents in the weighted induction

Use the lemma and notation of [BRANCHING.md](BRANCHING.md), but remove
the triangle restriction on the original O vertices. For the first rule
relabel the selected vertices T. For the second relabel the component R.
The remaining O vertices induce a triangle-free graph, and no R vertex
has a neighbor of type O or T. Both properties persist in every induced
graph. Assign the following exponents instead of $c+l$.

| O | T | R | L | B | C |
|---|---|---|---|---|---|
| 1 | $36/25$ | $5/4$ | 2 | $49/25$ | $(6(c+l)+5)/8$ |

For a vertex $v$ call its entry $w_v$ and use $w(J)=\sum_{v\in J}w_v$.
These are precisely the old exponents plus the triangle costs minus
the credits. We prove

$$
 F_c(J)\le t^{w(J)}Z_J(2^{-l})
$$

with the same equality cases as in that lemma, namely disjoint unions
of L-L edges and O-O-L triangles, including the empty union.

**Base.** When only B, C and L of current degree at most one for L remain,
use the entropy proof in [WEIGHTED.md](WEIGHTED.md). Mark every B and C
center. For current degree $d$ put
$a=d+1-\log_2(2^d+\sum_{j=0}^c\binom dj)$ at such centers and zero for L.
The same neighborhood count and entropy chain rule apply with these
marks. The required scalar comparison is

$$
 1+((d-6)_+-a)/7
 \le w_v/4+\log_2(1+(d+1)2^{-l})/(d+1).
$$

For L this is unchanged. For B and C the companion checks all 479 rows
with $c+l\le12$ and $d+l\le c+4$, strictly, by exponentiating after
clearing denominators. For $z=c+l\ge13$ use $d\le z+4$ to obtain
$4+4(z-2)/7<(6z+5)/8$ by the value at 13 and the slopes.
Thus the base equality condition is unchanged.

**Pivots.** Always choose a T or R vertex first if present. When none
remain, use the original O and L pivot rules. Work in one connected
component at a time. In the pivot calculation set $b=t^{w_x}$,
$p=b-1$, $g=\sum_{u\in N}w_u$ and $s=t^{-g}$. No other change to
(4) and (5) of the branching proof is needed. All weights are at least
one, so the deductions $s t^{-e_u}q_u$ for neighbors of allowance one
still hold, including T and R. For the new pivots use only $e_u\ge0$.
For a T pivot count all T neighbors as O in bounding $s$, since their
activities and allowances are identical and their exponents are larger.
An R pivot has only R, L, B and C neighbors.

Inequality (6) still has the factor $t^2$, because the B neighbor
**changes** to an L vertex of exponent two. Its old exponent is already
included in $g$. Thus (7) still applies. This change creates no new O,
T or R vertex. For O and L pivots keep all the original estimates on
$e_u$ and all the same exceptional rows. The adjacent O-O-L calculation
is unchanged. In the adjacent O-O-B calculation the final target changes
by a factor $t^{-1/25}$. The companion checks

$$
 3+2t^2<6t^{-1/25},\qquad t^2<2t^{-1/25},
$$

which suffice for the constant term and the coefficient of $q$.

[verify_credits.py](verify_credits.py) verifies the ordinary rows
using exactly the same bounds as in [verify_branching.py](verify_branching.py)
with the indicated changes. It rounds every $t^{w}$ down to a multiple
of $10^{-5}$ by integer powers, using the minimum exponent $23/8$ for C.
In (7) the positive occurrences of $t^2$ and the denominator in $4/t^2$
instead use an upper bound on $t$. There are 126 rows for each of T, R
and O, and 52 for L, all strict. This proves the modified lemma,
including the equality cases.

## Returning to the graph

Perform the low-edge deletions and leaf splitting from
[REDUCTIONS.md](REDUCTIONS.md). Ignore isolates arising from low vertices.
Work on the union of the decorated components, so the cost comparison
need only hold globally. Let $P$ be the positive vertices and $Z$ the
zero vertices, meaning the original vertices of degree four.

Condition on an independent set of $Z$, forbid its neighbors and use the
modified lemma on the remaining positive vertices. Enlarge every exponent
to $w(P)$. Summing shows that $F_c$ is at most $t^{w(P)}$ times the
independent-set sum with the required weights $2^{-l}$ on $P$ and
weight one on $Z$. To replace the latter weights by $2^{-l}$ costs
a factor at most $2/(1+2^{-l})$ at each vertex, since the coefficient of
any one activity is at most its constant term by erasing the vertex.
For each $l=1,2,3,4$ the companion verifies

$$
 \frac{2}{1+2^{-l}} < t^{l+\beta_l}.
$$

Thus the final exponent is at most $\sum_v(c_v+l_v)$ by the stated
cost comparison. This proves the potential bound.

If there is any zero vertex with a leaf the comparison is strict.
Otherwise the empty choice on $Z$ gives strictness unless $P$ is a
disjoint union of the two equality types. When such a union is nonempty
each vertex in it has a neighbor in $Z$ by its original degree. Choosing
one such neighbor gives a strict exponent enlargement. The cases with
$P$ empty and no low-to-four edges are either all low or 4-regular by
connectivity. The all-low case was settled in [BRANCHING.md](BRANCHING.md).
This proves the equality claims.

Run `python3 -I -B -W error verify_credits.py` for the new exact checks.
