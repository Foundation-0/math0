# A square-root bound for signed cycle covers

Let $H$ be a finite signed graph, possibly with parallel edges,
with nonnegative edge costs $c_e$. A cycle is odd if it has an odd
number of negative edges. Write $\tau(c)$ for the minimum cost of
an edge set meeting every odd cycle, and $\tau^*(c)$ for its
fractional relaxation.

**Lemma.** For every nonnegative $x$ with $x(C)\ge1$ on every
odd cycle,
$$
  \sqrt{\tau(c)}\ \le\ \sum_e \sqrt{c_e}\,x_e.
$$
In particular $\tau(c)\le \tau^*(\sqrt c)^2$. The costs inside the fractional relaxation have changed. For example the
all-negative $K_5$ with unit costs has integral optimum four and
fractional optimum $10/3$, by counting triangles and using the
constant solution $1/3$.

## Switching at an optimum

Delete zero-cost edges, which can be added back to any cover for free.
Positive loops play no role. Every negative loop is forced and has
$x_e\ge1$, so it suffices to prove the bound without loops and then
use subadditivity of the square root. Truncate $x$ at one.

Switching reverses the signs on a cut, preserving the parity of each
cycle. The minimum total cost of the negative edges after
switching is $\tau(c)$. Indeed the negative edges are always a cover,
and after deleting any cover we can switch all remaining edges positive.
To see the latter claim, label vertices by the parity of a path from
their component root. This is well defined since all cycles are even.

Choose a switching minimizing the cost of the negative set $F$.
Let $P$ be the positive edges. Every cut $D$ satisfies
$$
     \sum_{e\in F\cap D} c_e\le \sum_{f\in P\cap D} c_f.
$$
In particular the endpoints of every negative edge lie in a common
component of $P$.

## Resistance as a sum of cut distances

On each positive component assign edge resistances $\lambda_f>0$
and conductances $b_f=1/\lambda_f$. Write $R(u,v)$ for the
effective resistance and $R(e)$ for the value at the ends of $e$.
For clarity, the resistance is a nonnegative combination of cuts. More precisely,
$$
 R(u,v)=
 \frac{\sum_{S}\left(\prod_{f\in S} b_f\right)
             {\bf1}_{S\text{ separates }u,v}}
      {\sum_T\prod_{f\in T} b_f}.
$$
Here $S$ ranges over spanning forests with exactly two components
and $T$ over spanning trees of this positive component.

Indeed ground a vertex, let $M$ be the resulting reduced conductance
Laplacian and let $a$ be the reduced signed incidence vector of
$uv$. Adding a new edge of conductance $z$ multiplies
$\det M$ by $1+z\,a^\mathsf T M^{-1}a=1+zR(u,v)$.
By the weighted matrix-tree theorem the coefficient of $z$ in the
new determinant counts just the two-component forests separating
$u,v$, with the indicated weights. Thus the cut inequalities imply
$$
    \sum_{e\in F}c_e R(e)\le\sum_{f\in P}c_f R(f)
       \le\sum_{f\in P}c_f\lambda_f .
$$
For the last inequality one can use the single edge $f$ as a
connection, or use the variational formula
$$
 R(u,v)=\sup_{\phi:\ \mathcal E(\phi)>0}
          \frac{(\phi(u)-\phi(v))^2}{\mathcal E(\phi)},\qquad
 \mathcal E(\phi)=\sum_{ij\in P}(\phi(i)-\phi(j))^2/\lambda_{ij}.
$$
The formula follows by Cauchy–Schwarz in the inner product given by
$M$, with equality for $M^{-1}a$.

## Testing distance potentials

Put $L=\sum_{f\in P}\sqrt{c_f}\,x_f$ and choose
$\lambda_f=x_f/\sqrt{c_f}+\varepsilon$, where $\varepsilon>0$.
For $e=uv\in F$, every positive $u,v$-path has $x$-length at
least $1-x_e$, since adding $e$ makes an odd cycle. Use as
potential the shortest $x$-distance from $u$ on this component.
The change on each positive edge $f$ is at most $x_f$, so its
energy is at most $\sum_{f\in P}x_f^2/\lambda_f\le L$.
Consequently $(1-x_e)^2\le L R(e)$, also when the potential is
constant. Combining the bounds and letting $\varepsilon\downarrow0$
gives
$$
    \sum_{e\in F} c_e(1-x_e)^2\le L^2 .
$$
The Euclidean triangle inequality now gives
$$
  \sqrt{\tau(c)}
   \le L+\sqrt{\sum_{e\in F}c_e x_e^2}
   \le L+\sum_{e\in F}\sqrt{c_e}\,x_e.
$$

## Subdivided graphs

If a graph of odd girth at least $g$ is formed by replacing the
edges of a multigraph by internally disjoint paths, sign each edge
negative exactly when its path length $\ell_e$ is odd. With vertex
masses $w_v$, let $c_e$ be the cheapest edge product $w_u w_v$
on the path. A signed odd cycle corresponds to an odd cycle of the
subdivision. To break its path it suffices to delete a cheapest edge,
so the integral optimum on the subdivision is exactly $\tau(c)$.
Applying the lemma with $x_e=\ell_e/g$ yields
$$
   \sqrt{\tau(c)}\le \frac1g\sum_e\ell_e\sqrt{c_e}.
$$
This proves the sharp target when the last sum is at most the total
vertex mass. Branch vertices can be shared, so that condition requires
separate justification.

## Long subdivisions

**Theorem.** Suppose each path replacing a core edge has length at
least six. Then the integral bipartization cost is at most $W^2/g^2$,
where $W$ is the total vertex mass and every odd cycle has length
at least $g$. There is no restriction on the core multigraph. A homomorphic preimage
inherits the bound by taking inverse-class masses and pulling back the
cut, as in [the packing argument](Packing.md). For instance, replacing
every edge of $K_5$ by nine edges gives odd girth 27 and retains an odd
$K_5$ signed minor.

Choose costs $0\le c'_e\le c_e$ minimizing their sum subject to
$\tau(c')=\tau(c)$. Such a choice exists by compactness and
continuity. For every cut $D$ containing $f$,
$$
    c'_f\le\sum_{e\in D\setminus\{f\}}c'_e.                 \tag{1}
$$
Indeed otherwise lower $c'_f$ to the right hand side. Any switching
making $f$ negative now has cost at least the original cost of the
switching obtained by additionally switching on $D$, since the latter
removes $f$ and adds at most the other costs on $D$. Switchings
making $f$ positive are unchanged, contradicting minimality.

Drop the zero-cost edges and work in one connected component of the
remaining core. An inequality $g\sqrt{\tau}\le W$ on each component
suffices by summation, since the retained subdivisions are disjoint.
Ignore components of zero optimum. Write
$a_e=\ell_e\sqrt{c'_e}$. Take an optimal switching, with negative
set $F$ and positive set $P$, and choose a maximum-weight spanning
tree $T$ in $P$ using weights $a$. This exists by the cut
condition. Let $e_*\in F$ maximize $a_e$. Write
$U=T\cup\{e_*\}$ and let $R$ be the other edges.

### Saving on the other edges

The resistance calculation gives the sharper estimate
$$
 g\sqrt{\tau(c')}
 \le
 \sqrt{\left(\sum_{f\in P}a_f\right)\left(\sum_{f\in T}a_f\right)}
       +\sqrt{\sum_{e\in F}a_e^2}
 \le \sum_{f\in U}a_f+\tfrac12\sum_{r\in R}a_r .          \tag{2}
$$
For the first inequality take $\lambda_f=\ell_f/\sqrt{c'_f}$.
Use positive-path distances with lengths $\ell_f$, so a negative
edge $e$ has endpoint distance at least $(g-\ell_e)_+$.
This holds also for a negative loop, whose length is at least $g$.
The energy is at most $\sum_{f\in P}a_f$, and
$$
  \sum_{f\in P}c'_f R(f)
       =\sum_{f\in P}a_f\,\mathbb P(f\in\mathcal T)
       \le\sum_{f\in T}a_f .
$$
Here $\mathcal T$ is a random spanning tree with probabilities
proportional to products of conductances. Indeed $R(f)/\lambda_f$
is its edge inclusion probability, by adding $f$ back to the
two-component forests in the formula above. Applying the Euclidean
triangle inequality to $g\le(g-\ell_e)_++\ell_e$ proves the first
inequality of (2). A single vertex with only negative loops satisfies
it directly. For the second use arithmetic–geometric means on the
first term. In the second term, adding an entry $b\le a_{e_*}$ to
a vector with norm $A\ge a_{e_*}$ increases its norm by at most
$(\sqrt2-1)b\le b/2$.

### Paying for the tree branches

The connected unicyclic graph $U$ consists of a cycle with attached
trees. Summing $ \sqrt{c'_e}\le(w_u+w_v)/2$ over the individual
steps $uv$ of the subdivided cycle pays its entire contribution
using its vertex masses once. Orient the trees away from the cycle.

Place a token of size $\sqrt{c'_r}$ at each endpoint of each
$r\in R$, using two tokens for a loop. For each vertex $v$ off
the cycle, let $B_v$ be the Euclidean norm of the list of token
sizes in its rooted subtree. For its incoming tree edge $f$, (1)
on the subtree cut gives $\sqrt{c'_f}\le B_v$, since every other
crossing edge belongs to $R$ and contributes one token there.

At each off-cycle vertex with children continue its incoming path
through a child with largest $B$. Start a new path at every other
child edge and at all edges leaving the cycle. On any such path the
values $B_v$ are nonincreasing. Put $B$ equal to the first value.
Set $\gamma=6-\sqrt{30}$ and
$\phi_B(z)=\min(z/2,\gamma B)$. On each core edge $f$ of the path
let $w_0,\ldots,w_\ell$ be the successive masses in this orientation
and put $t=\sqrt{c'_f}\le B$. We claim
$$
  \ell t\le \sum_{i=1}^{\ell} w_i+\phi_B(w_0)-\phi_B(w_\ell).
                                                               \tag{3}
$$
If $\phi_B(w_0)=w_0/2$, the right hand side is at least the sum of
the arithmetic means on consecutive pairs, proving (3). Otherwise it
is at least
$\gamma B+\sum_{i=1}^{\ell-1}w_i+w_\ell/2$.

For the last expression, give positions $1,\ldots,\ell$ coefficient
one except for coefficient $1/2$ at the last position. The odd and
even positions have total coefficients $\ell/2$ and $(\ell-1)/2$.
Choose a consecutive pair of positions, giving the pair $i,i+1$
probability $p_i$ for $1\le i\le \ell-1$, where
$$
 p_{2j-1}=\frac{2(\ell-j)}{\ell(\ell-1)},\qquad
 p_{2j}=\frac{2j}{\ell(\ell-1)}.
$$
Adding the probabilities incident to each position gives its
coefficient divided by its parity class total. Thus the masses
$X,Y$ at the odd and even positions of the pair satisfy
$$
 \sum_{i=1}^{\ell-1}w_i+w_\ell/2
 =\tfrac{\ell}{2}\mathbb E X+\tfrac{\ell-1}{2}\mathbb E Y
 \ge\sqrt{\ell(\ell-1)}\,\mathbb E\sqrt{XY}
 \ge\sqrt{\ell(\ell-1)}\,t .
$$
This proves (3) since
$\ell-\sqrt{\ell(\ell-1)}=1/(1+\sqrt{1-1/\ell})\le\gamma$
for $\ell\ge6$.

Telescoping (3) bounds the entire path contribution by its vertex
masses excluding the starting vertex, plus $\gamma B$. Each noncycle
vertex in the subdivision of $U$ is charged once.

The sum of the initial values $B$ is at most
$$
  \frac{1}{2-\sqrt2}\sum_{\rm tokens}\text{size}
           =(2+\sqrt2)\sum_{r\in R}\sqrt{c'_r}.             \tag{4}
$$
To see this, at each noncycle vertex list its child values $B_v$
and its local token sizes. Their norm is the incoming value. The sum
of a nonnegative list minus its norm is at least $2-\sqrt2$ times
the sum of all entries except a largest one, by adding entries in
decreasing order as above. This covers the values of all newly
started child paths, since one largest child is continued. At cycle
vertices use the whole sum of child values and local token sizes,
with no incoming value. Summing cancels all the child values against
incoming values, leaving only the total token size. This proves (4).

### Internal vertices on the other edges

For $r\in R$ with length $\ell$, the internal masses on the
corresponding path sum to at least
$$
       2\left\lfloor(\ell-1)/2\right\rfloor\sqrt{c'_r}
$$
by pairing consecutive internal vertices. When $\ell\ge7$ this coefficient is at least
$\ell/2+2$. When $\ell=6$, choose a consecutive pair of the five
internal positions with probabilities $(2,1,1,2)/6$ on their four
edges. This gives uniform marginals on the three odd and two even
positions, so the same arithmetic–geometric mean calculation gives
at least $\sqrt{24}\sqrt{c'_r}$ for their sum.

In either case the coefficient is at least
$\ell/2+\gamma(2+\sqrt2)$, since
$$
 \gamma(2+\sqrt2)<\tfrac{8}{15}\cdot\tfrac72
      =\tfrac{28}{15}<\sqrt{24}-3<2 .
$$
Thus the internal masses on $R$ pay both their half contribution
in (2) and the path charges bounded by $\gamma$ times (4). All
vertex masses used are disjoint across these estimates. This gives
$g\sqrt{\tau(c')}\le W$, as claimed.
