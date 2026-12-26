# Sharp bipartization for graphs mapping to a shorter odd cycle

Let $k\ge95$, $m=2k-1$ and $g=m+2$. Suppose a finite simple graph $G$ admits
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

The bound $k\ge95$ is sufficient for the counting argument below. The
homomorphism is an extra hypothesis. This written proof extends
[the strict circular case](Circular.md) in the stated range. Placing the classes of a $C_m$ homomorphism at positions
$i(k-1)/m$ gives circular distance at least $(k-1)/m$ across every edge.
Conversely, rotate such a placement off the boundaries of $m$ equal sectors.
Every edge joins sectors differing by $k-1$ or $k$ modulo $m$. Label the
sector numbered $(k-1)i$ by $i$, giving a homomorphism to $C_m$. The subdivided
[$K_4$](Circular.md#a-graph-outside-the-hypothesis) shows that allowing
the weak threshold adds examples.
Name its four length-two paths $AB,BC,CD,DA$. Map $A,B$ to 0 and $C,D$
to 2 modulo $m$. Use two steps on the cycle for each short path, with a
backtrack as needed. On the two remaining paths take $m-2$ backward steps
from 0 to 2.

## A stretch of dense joins

Remove zero-weight vertices, normalize $W=m+2$, and assume $D_w(G)\ge1$.
Write $V_i$ for the inverse classes modulo $m$, with masses $w_i$. Each
join $V_i,V_{i+1}$ has edge weight at least one by alternating the colors
except across that join. Thus $w_iw_{i+1}\ge1$ and
$$
s_i=w_i+w_{i+1}-2\ge0,\qquad \sum_i s_i=4.
$$
At most 17 of the $s_i$ exceed $9/40$. Since $m\ge189>11\cdot17$,
some eleven consecutive joins all have $s_i\le9/40$. Of the two central
classes of this stretch choose the lighter as $V_0$. Then $r=w_0\le89/80$,
and all ten joins from $V_{-5}$ through $V_5$ have endpoint mass sum
at most $89/40$.

Pick $v\in V_0$ whose neighbor mass is at least $2/r$, possible by
averaging the two joins incident to $V_0$. Set $L_1=N(v)\cap V_1$ and
recursively set $L_{i+1}=N(L_i)\cap V_{i+1}$ for $1\le i\le m-2$.
Write $E_i=V_i\setminus L_i$. No edge runs from $L_i$ to $E_{i+1}$
for $1\le i\le m-2$. Also $N(v)\cap V_{-1}\subseteq E_{-1}$,
as any exception closes an $m$-cycle through $v$.

Write $x,q,b,e$ for the masses of $E_{-1},L_{-1},L_1,E_1$ respectively.
We have $x+b\ge2/r$, so
$$
q+e\le2(89/40-r-1/r)\le9/20,\qquad
\min(x,b)\ge 2/r+r-89/40\ge2\sqrt2-89/40>3/5>r/2 .
$$

For $1\le i\le5$ the mass of $L_i$ exceeds $1/2$ and that of $E_i$ is
below $1/2$. Indeed if successive class masses are $u,z$ and the first
has late mass at least $1/2$, missing edges force the next early mass to
be at most $2(uz-1)<1/2$ since $(u+z)^2\le(89/40)^2<5$. Its late mass
is at least
$$
z-2(uz-1)=2-2z(u-1/2)\ge 2-(69/40)^2/2>1/2.
$$
Reading backwards with early and late exchanged gives the corresponding
statement for $E_{-i}$ and $L_{-i}$.

## Isolate the two joins at the starting class

Put $V_0$ entirely in $E_0$ or entirely in $L_0$, switching the choice
as needed. Column $U_i$ consists of $E_i$ above $L_{i+1}$. Identify a
column with its two cell masses, and write $|U|$ for their sum. Every
edge is a rung or a rail except possibly
$L_{-1}\to E_0$ and $L_0\to E_1$. Such an exceptional edge joins
opposite rows two columns apart.

For a seam between adjacent columns, alternate top colors except across
that seam, and color the lower row oppositely. An exceptional edge can
be monochromatic only if the seam is one of the two pairs it spans.
Use these six consecutive columns.
$$
P'=U_{-3},\quad P=U_{-2}=(p,q),\quad A=U_{-1},\quad B=U_0,\quad
C=U_1=(e,d),\quad D=U_2 .
$$
Every seam outside $PA,AB,BC$ therefore gives $U\cdot V\ge1$.
The seam $PA$ gives $xp+rq\ge1$ by putting all of $V_0$ in $L_0$.
The seam $BC$ gives $bd+re\ge1$ by putting it in $E_0$.

Define $S_{UV}=|U|+|V|-2$. The total is four, and the three exceptional
surpluses have a fixed sum because $|A|+|B|=x+b+r$. Since $p>q$
and $d>e$, the seams $P'P$ and $CD$ give $p|P'|,d|D|\ge1$.
Hence $S_{P'P}\ge q$ and $S_{CD}\ge e$. The five successive pairs cost
at least two in surplus. Indeed $x+q=w_{-1}\ge1/r$ and
$$
p+2(x+q)\ge r+2/r+(2-r/x)(x+q-1/r)\ge r+2/r
$$
by $xp+rq\ge1$ and $x>r/2$. The same holds with $(p,x,q)$ replaced
by $(d,b,e)$. Thus
$$
S_{P'P}+S_{PA}+S_{AB}+S_{BC}+S_{CD}
\ge p+d+2(x+q+b+e+r)-6\ge 4r+4/r-6\ge2 .
$$

## The remaining arc

On the arc $D=U_2,\ldots,U_{m-3}=P'$ every seam has dot product at
least one, hence nonnegative surplus. Vote for the heavier cell, breaking
ties in favor of the top. The first three votes are for the bottom row
and the final three for the top. Every change of vote costs at least
$2\sqrt2-2$ in surplus by the opposite-sign product in
[Circular.md](Circular.md). Three changes cost more than the available
two. So there is one change, with at least three columns in each run.

Use the four-pair calculation from [the circular proof](Circular.md) at
this change. For clarity, name its five consecutive columns locally as
$H,X=(u,v),Y=(a,b'),Z=(c,d'),J$. Reverse the order and exchange the rows
if needed so that $u\ge v$, $b'\ge a$, $u\ge b'$ and $d'\ge c$. Both
orientations fit because each run has at least three columns. Put $z=v+a$.
We have $u|H|,uz,b'|Z|,d'|J|\ge1$ by the four seam bounds. Flipping the
top cell of $Y$ at seam $XY$ gives $1\le b'z+ac\le z(b'+c)$.
Neither exceptional edge has an endpoint on this arc. Thus AM-GM gives
five lower bounds of two, for the sums
$$
|H|+u,\quad u+z,\quad z+(b'+c),\quad b'+|Z|,\quad d'+|J|.
$$
Together these count $|H|+2|X|+2|Y|+2|Z|+|J|$, so the four surpluses
sum to at least two.
This exhausts all four units, so both lower bounds are tight.

## Equality

At the starting class, $r=1$ and the strict positivity of $2-r/x$ and
$2-r/b$ forces $x+q=b+e=1$. Now $x+b\ge2/r$ implies $x=b=1$ and
$q=e=0$. Also $p=d=1$. Take $V_0=E_0$. No exceptional edge remains.
Then $P,A,B,C$ are $(1,0),(1,0),(1,1),(0,1)$ respectively. The path through the
two unit cells of $B$ supplies one extra class compared with a chain
having one cell per column.

Along the remaining arc every pair outside the four-pair calculation
has zero surplus and consists of two pure unit columns in the same row.
In the local calculation equality gives $u=z=b'=1$, $c=0$,
$d'=1$ and $|H|=|J|=1$. The column $H$ is pure by the preceding
zero-surplus pair, which exists because the first run has at least three
columns. The pair $ZJ$ also has zero surplus. The two minority cells
of weights $v,a$ are independent in the completion and adjacent only to
the two voted cells of $X,Y$. Merge them into one class of mass $z=1$
between the voted cells, accounting for the second extra class.

Completing the rail and rung pairs therefore gives a balanced complete
blow-up of $C_{m+2}$. Omitting any edge of positive weight allows a cut
of cost less than one by alternating except at its class pair. Thus the
positive support must equal this completion. The converse follows by the
random-representative argument in [Circular.md](Circular.md). The balanced
example does map to $C_m$ by taking one turn and inserting a backtrack.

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

For the weak threshold, pass to a subsequence along which each of the $m$
class masses converges. The limiting masses satisfy the initial product
bounds. Choose the stretch of eleven joins and the central class using
those limits. For each sufficiently late graph take a vertex of maximum
neighbor mass in that class, and construct its sets $L_i,E_i$ exactly as
above. Their masses converge along a further subsequence. In the limit,
the two joins at the central class give $x+b\ge2/r$ by averaging.
Every missing-rectangle bound and every fixed seam or flip bound used
above holds in the limit, since each join and each cut costs at least
$1-\varepsilon$ before taking limits. Apply the proof to these numbers,
choosing the votes on the remaining arc from the limiting masses.
This yields the same unit classes and $e=q=0$ in the limit.

For the strict threshold, every sufficiently late graph is nonbipartite,
so choose the split of [Circular.md](Circular.md) in each and then pass to a subsequence with constant votes and
convergent cell masses. Its two long runs are obtained by applying the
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

[CycleWindow.lean](CycleWindow.lean) checks four steps over nonnegative
integers after multiplying all masses by a common factor $t$, so that each
join bound is $t^2$. The statements cover the initial mass bounds,
propagation over one dense join, the five-pair lower bound and the local
four-pair inequality. The graph construction, remaining arc, equality, real weights
and stability are covered by written arguments.
Run `lean CycleWindow.lean` with Lean 4.33.1 and no external imports.
