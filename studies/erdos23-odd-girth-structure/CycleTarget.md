# Sharp bipartization for graphs mapping to a shorter odd cycle

Let $k\ge9$, $m=2k-1$ and $g=m+2$. Suppose a finite simple graph $G$ admits
a homomorphism to $C_m$ and contains no $m$-cycle. These conditions imply
odd girth at least $g$, because a shorter odd cycle could not map into $C_m$.
Give each vertex a nonnegative weight, of total $W>0$. Let $D_w(G)$ be the
minimum, over all two-colorings, of the sum of endpoint weight products
on monochromatic edges. Then
$$
D_w(G)\le W^2/g^2.
$$
Equality holds precisely when the positive support is a complete blow-up of
$C_g$ with all class weights $W/g$.

The homomorphism is an extra hypothesis. This written proof extends
[the strict circular case](Circular.md) in the stated range. Placing the
classes of a $C_m$ homomorphism at positions $i(k-1)/m$ gives circular
distance at least $(k-1)/m$ across every edge. Conversely, rotate such a
placement off the boundaries of $m$ equal sectors. Every edge joins sectors
differing by $k-1$ or $k$ modulo $m$. Label the sector numbered $(k-1)i$
by $i$, giving a homomorphism to $C_m$.

The subdivided [$K_4$](Circular.md#a-graph-outside-the-hypothesis) shows
that allowing the weak threshold adds examples. Name its four length-two
paths $AB,BC,CD,DA$. Map $A,B$ to 0 and $C,D$ to 2 modulo $m$. Use two
steps on the cycle for each short path, with a backtrack as needed. On the
two remaining paths take $m-2$ backward steps from 0 to 2.

## Surplus and a choice of starting class

Remove zero-weight vertices, normalize $W=m+2$, and assume $D_w(G)\ge1$.
Write $V_i$ for the inverse classes modulo $m$, with masses $w_i$. Each
join $V_i,V_{i+1}$ has edge weight at least one by alternating the colors
except across that join. Thus $w_iw_{i+1}\ge1$ and
$$
s_i=w_i+w_{i+1}-2\ge0,\qquad \sum_i s_i=4.
$$
Let $T_i=s_{i-1}+s_i$, $\delta=59/125$ and $\gamma=2\sqrt2-2$.
Call a center $i$ light if $T_i<\delta$ and a join $j$ heavy if
$s_j\ge\gamma$. There are light centers since $\sum_i T_i=8<m\delta$.

This is where the cutoff enters. At $m=15$ the formal mass profile
$w_i=17/15$ meets all the initial product constraints with
$T_i=8/15>\delta$ at every center. It obstructs this averaging step
alone and supplies no graph counterexample.

For any light center relabel it 0. Write $r=w_0$. Pick $v\in V_0$ whose
neighbor mass is at least $2/r$, possible by averaging the two joins
incident to $V_0$. Put $L_1=N(v)\cap V_1$ and recursively set
$L_{i+1}=N(L_i)\cap V_{i+1}$ for $1\le i\le m-2$.
Write $E_i=V_i\setminus L_i$. No edge runs from $L_i$ to $E_{i+1}$
for $1\le i\le m-2$. Also $N(v)\cap V_{-1}\subseteq E_{-1}$,
as any exception closes an $m$-cycle through $v$.

Write $x,q,b,e$ for the masses of $E_{-1},L_{-1},L_1,E_1$ respectively.
Introduce
$$
\alpha=x+q-1/r,\quad \beta=b+e-1/r,\quad
h=\alpha+\beta,\quad A=r+1/r-2.
$$
All four are nonnegative and $T_0=h+2A$. As $x+b\ge2/r$,
$$
q+e\le h,\qquad x\ge1/r-\beta,\qquad b\ge1/r-\alpha .
$$
In particular $x,b>0$, since $A<1/4$ gives $r<2$, and $h<1/2$.

## Two exceptional joins

Put $V_0$ entirely in $E_0$ or entirely in $L_0$, switching the choice
as needed. Column $U_i$ consists of $E_i$ above $L_{i+1}$. Identify a
column with its two cell masses, and use vertical bars for total mass.
Every edge is a rung or a rail except possibly
$L_{-1}\to E_0$ and $L_0\to E_1$. Such an exceptional edge joins
opposite rows two columns apart.

For a seam between adjacent columns, alternate top colors except across
that seam, and color the lower row oppositely. An exceptional edge can
be monochromatic only if the seam is one of the two pairs it spans.
Use these six consecutive columns.
$$
P'=U_{-3},\quad P=U_{-2}=(p,q),\quad U_{-1},\quad U_0,\quad
C=U_1=(e,d),\quad D=U_2 .
$$
On the arc $C=U_1,\ldots,U_{m-2}=P$ every seam gives $U\cdot V\ge1$.
The seam $PU_{-1}$ gives $xp+rq\ge1$ by putting all of $V_0$ in $L_0$.
The seam $U_0 C$ gives $bd+re\ge1$ by putting it in $E_0$.
We have $p>q$, since otherwise
$$
1\le q(x+r)=q(2+s_{-1}-q)\le q(2+T_0-q)\le2T_0<1.
$$
Here $0\le q\le T_0<1/2$. Likewise $d>e$.

Write $S_{UV}=|U|+|V|-2$. The total around the columns is four. The
three pairs between $P$ and $C$ through $U_{-1},U_0$ have a fixed
surplus sum $B-q-e$, where
$$
B=p+d+2(x+q+b+e+r)-6.
$$
We claim $B\ge2$, with equality forcing $T_0=0$. Indeed,
$p\ge r-r\alpha/x$ and $d\ge r-r\beta/b$, so
$$
B\ge 2+2T_0-r^2\left(\frac\alpha{1-r\beta}+
\frac\beta{1-r\alpha}\right)
\ge 2+2T_0-\frac{r^2 h}{1-rh/2}.
$$
The second inequality uses concavity of $z/(1-rh+rz)$ for $z\ge0$.
If $T_0>0$, the ratio $r^2 h/(2T_0(1-rh/2))$ increases weakly with
$T_0$ for fixed $r$, since $h=T_0-2A$. Even at $T_0=1/2$ it is
strictly less than one. Equivalently
$$
(r^2+r/2)(1/2-2A)<1.
$$
For $r\le1$ the left side is at most $3/4$. For $r=1+t$ with
$t>0$, four times that side is $3+5t-10t^2-8t^3\le3+5/8<4$.
This proves the claim.

Because $p>q$ and $d>e$, the seams $P'P,CD$ give $p|P'|,d|D|\ge1$,
hence $S_{P'P}\ge q$ and $S_{CD}\ge e$. Thus the five consecutive
pairs from $P'$ through the starting class to $D$ cost at least $B\ge2$
in surplus.

## One change of row

On the arc from $C$ forward to $P$ vote for the heavier cell of each
column, breaking ties arbitrarily. There is at least one change from
bottom to top. Each pair has nonnegative surplus, and at a change
$2U\cdot V\le |U||V|$ by multiplying the opposite-signed differences
of cell weights. Thus each change costs at least $\gamma$ in surplus.
The arc has total surplus $4-B+q+e\le2+T_0<3\gamma$. It follows
that there is exactly one change. Call the center successful if the
bottom and top runs each contain at least four columns on this arc.

For a successful center the change has at least three columns in each
run even after removing $C,P$. Use five consecutive columns locally named
$H,X=(u,v'),Y=(a,b'),Z=(c,d'),J$. The change is at $XY$.
Reverse the order and exchange the rows if needed so that $u\ge v'$,
$b'\ge a$, $u\ge b'$ and $d'\ge c$. Put $z=v'+a$.
We have $u|H|,uz,b'|Z|,d'|J|\ge1$ by the four seam bounds. Flipping the
top cell of $Y$ at seam $XY$ gives $1\le b'z+ac\le z(b'+c)$.
Neither exceptional edge has an endpoint on this shorter arc.
AM-GM now gives five lower bounds of two, for the sums
$$
|H|+u,\quad u+z,\quad z+(b'+c),\quad b'+|Z|,\quad d'+|J|.
$$
Together these count $|H|+2|X|+2|Y|+2|Z|+|J|$, so the four surpluses
sum to at least two. This exhausts all four units.

## Why some light center succeeds

We count failures using the original $s_j$, which do not depend on the
choice of center. All subscripts in the next three paragraphs are
relative to the chosen center 0. Suppose the bottom run consists of
$U_1,\ldots,U_i$ with $1\le i\le3$. For any interior column $U_j$
with a bottom vote immediately before it and a top vote immediately
after it, the two seam bounds imply
$$
|L_j||U_j|\ge1,\qquad |E_{j+1}||U_j|\ge1.
$$
Hence $s_j=|L_j|+|U_j|+|E_{j+1}|-2\ge\gamma$.
Consequently $s_2$ is heavy if $i=1$, and $s_i,s_{i+1}$ are heavy
if $i=2,3$.

For $i=1$, the seam $CD$ gives $|E_2||C|\ge1$, so
$s_1=b+|C|+|E_2|-2\ge b\ge2/r+r-2-s_{-1}\ge\gamma-s_{-1}$.
In particular the shortfall $\delta-T_0$ is at most $s_1$.

For $i=3$ we also need an estimate on the neighboring joins.
Set $a_0=|U_i|$, $a_1=|U_{i+1}|$. We have $a_0a_1\ge2$ at the
change. The two preceding bottom votes give
$|L_{i-1}||U_{i-1}|\ge1$, hence $s_{i-1}\ge |E_i|$.
Symmetrically $s_{i+2}\ge |L_{i+2}|$. Adding these inequalities
to the expressions for $s_i,s_{i+1}$ yields
$$
\sum_{j=i-1}^{i+2}s_j\ge
2a_0+2a_1+1/a_0+1/a_1-4\ge5\sqrt2-4.
$$
The last step uses $4z+2/z\ge5\sqrt2$ for $z=\sqrt{a_0a_1}\ge\sqrt2$.

The same conclusions hold with subscripts reversed when the top run
is short. Reversing the sectors and exchanging $E,L$ sends $U_j$ to
the row swap of $U_{-j-1}$ and $s_j$ to $s_{-j-1}$. Only the established
mass and seam inequalities are used.

Return to global indices. If every light center failed, assign it to the
maximal consecutive run of heavy joins containing the heavy join or pair
identified above. Consider one such run $j,\ldots,j+a-1$. The centers
$j,\ldots,j+a$ all have $T\ge\gamma$, and these sets are disjoint for
different runs. Each assigned light center is among the three positions
immediately before or the three immediately after this set. The following
bounds show that the excess of the $T$'s in the set over $\delta$ per
center covers every assigned shortfall.

* If $a=1$, only the two positions $j-2,j+3$ are possible. Their
  shortfalls are at most $s_{j-1},s_{j+1}$ respectively by the $i=1$
  estimate, and $T_j+T_{j+1}=2s_j+s_{j-1}+s_{j+1}$.
* For $a\ge3$, the set has sum at least $2a\gamma>(a+7)\delta$.
* If $a=2$ and neither outermost position $j-3,j+a+3$ is assigned,
  there are at most four assigned centers and the sum is at least
  $4\gamma>7\delta$. If an outermost position is assigned, the $i=3$
  estimate applies with the heavy pair exactly this run. Thus the sum
  is at least $2\gamma+5\sqrt2-4>9\delta$.

There are at most four heavy joins, so none of these runs wraps a full
turn. Summing gives $8=\sum_i T_i\ge m\delta>8$, impossible.

## Equality

A successful center forces $B=2$ and hence $T_0=0$. The two adjacent
mass sums and products give $r=x=b=1$ and $q=e=0$. Also $p=d=1$.
Take $V_0=E_0$. Then no exceptional edge remains and the columns
$P,U_{-1},U_0,C$ are $(1,0),(1,0),(1,1),(0,1)$ respectively. The path
through the two unit cells of $U_0$ supplies one extra class compared
with a chain having one cell per column.

On the shorter arc from $D$ to $P'$ every pair outside the four-pair
calculation has zero surplus and consists of two pure unit columns in
the same row. In the local calculation equality gives $u=z=b'=1$, $c=0$,
$d'=1$ and $|H|=|J|=1$. The column $H$ is pure by the preceding
zero-surplus pair. The pair $ZJ$ also has zero surplus. The minority
cells of weights $v',a$ are independent in the completion and adjacent
only to the two voted cells of $X,Y$. Merge them into one class of mass
$z=1$ between the voted cells, accounting for the second extra class.

Completing the rail and rung pairs therefore gives a balanced complete
blow-up of $C_{m+2}$. Omitting any edge of positive weight allows a cut
of cost less than one by alternating except at its class pair. Thus the
positive support must equal this completion. The converse follows by the
random-representative argument in [Circular.md](Circular.md). The balanced
example maps to $C_m$ by taking one turn and inserting a backtrack.

## Linear edit stability on both classes of graphs

For fixed $k$, the unweighted graphs covered here, and those covered by
[Circular.md](Circular.md) for $k\ge6$, satisfy
$$
\mathrm{ed}(G)\le K_k\varepsilon N^2,\qquad
\varepsilon=1-g^2D_2(G)/N^2
$$
for some constant $K_k$, where $N>0$ and the target is a balanced $C_g$
blow-up as in [Stability.md](Stability.md).

It suffices to show that the degree error $V$ of the local lemma there
tends to zero when $\varepsilon$ does. Suppose otherwise and take a
sequence with $\varepsilon\to0$ and $V$ bounded below by a positive
constant. Give each vertex weight $g/N$, so the minimum cost tends to
one. All subsequent subsequences preserve this lower bound on $V$.

For the weak threshold, first pass to a subsequence along which every
class mass converges. In the limit we have the initial product inequalities
and the same total surplus. For each center that is light in the limit,
choose a vertex of maximum neighbor mass in that class in each sufficiently
late graph and form the sets $L_i,E_i$. There are only finitely many
centers and cells, so pass to one subsequence on which all these masses
converge. For each light center the limiting masses satisfy $x+b\ge2/r$
by averaging. They satisfy every seam and flip inequality used above,
since before taking limits each cut costs at least $1-\varepsilon$.
Choose the votes from the limiting masses. The calculation for light
centers and the count of failures now give a successful center with
the same unit classes and $e=q=0$ in the limit.

For the strict threshold, every sufficiently late graph is nonbipartite,
so choose the split of [Circular.md](Circular.md) in each and then pass
to a subsequence with constant votes and convergent cell masses. Its two long runs are obtained by applying the
surplus argument to the limit. A vote made before taking limits might
tie in the limit, but the argument uses only weak comparisons with the
other cell. Again the completed graph on cells of positive limiting mass
is exactly a cycle blow-up with unit class masses.

In both cases the finitely many cells of limiting mass zero have total
mass tending to zero. After discarding them the graphs are subgraphs of
the same type of cycle blow-up, with class masses tending to one. In the
weak case take $V_0=E_0$, so this discard removes every possible exceptional
edge. Each consecutive join has weight at least $1-o(1)$ by alternating
except there and extending arbitrarily over discarded vertices, while
its full weight is $1+o(1)$. Thus only $o(N^2)$ edges are missing. Outside
the discarded set the completed degrees are uniformly $(2/g+o(1))N$.
Adding or deleting one edge alters the sum of absolute degree errors by
at most two, and the discarded vertices contribute $o(N^2)$ total error.
This forces $V\to0$, a contradiction.

Consequently the local lemma applies for all sufficiently small
$\varepsilon$, with the threshold depending only on $k$. For larger
$\varepsilon$ use the trivial bound $N^2/2$ edits.

### Robustness under edge deletion

For each of the two ranges there is even a constant $\rho_k>0$ such
that the sharp bound, equality classification and linear edit estimate
hold for every graph of odd girth at least $g$ from which at most
$\rho_k N^2$ edge deletions suffice to reach the stated class.

It is enough to find $0<\rho_k\le1/2$ forcing $V\le h^3$ whenever
both the fraction of edges to delete (measured in units of $N^2$) and
$\varepsilon$ are at most $\rho_k$. Then the local lemma applies, and for
$\varepsilon>\rho_k$ the trivial $N^2/2$ edits suffice.

If no such threshold exists, for each integer $n\ge2$ take a graph with
$V>h^3$ and $\varepsilon\le1/n$ admitting at most $N^2/n$ deletions to
a spanning subgraph $H$ in the class. Since $D_2(G)\le D_2(H)+N^2/n$,
the sharp bound on $H$ puts its deficit between zero and $(1+g^2)/n$.
Its degree error therefore tends to zero. Restoring $o(N^2)$ edges
changes the mean squared relative degree error by $o(1)$, a contradiction.

## Arithmetic check

Run `python3 -I -B check_cycle_nine.py` to check the numerical margins,
the identities for concavity and the bound on the ratio, and the 36
possible positions of a failed center relative to its assigned run.
The calculation enumerates both orientations for run lengths one to
four. Translating the run to start at zero loses no positions because
all the indices in any one test have span below 17.

The local four-pair sum is checked over nonnegative integers in
`OddGirth.CycleWindow.turn` in [CycleWindow.lean](CycleWindow.lean).
The other three lemmas there give sufficient conditions when eleven
successive joins have $s_i\le9/40$, a stronger local hypothesis used
in a preliminary argument. The proof above does not assume that stretch.
Its starting-class estimate, count of failures, graph arguments, equality
and stability are written proofs.
