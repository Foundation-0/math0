# Sign and four-cycle restrictions for a hypothetical colouring

Assume a proper colouring of the middle Johnson graph with exactly
$k+1$ colours, $k>2$. The arguments below need no symmetry of
the ground set. They constrain local algebraic models and leave general
colourings undecided.

For a block $B$ the array
$$L_B(x,z)=c(B-x+z)\qquad (x\in B,\ z\notin B)$$
is Latin of order $k$ on the colours other than $c(B)$. For a
$(k-2)$-set $T$, the edge colours $c(T+x+y)$ on the remaining
$n=k+2$ vertices give a one-factorization, so $k$ is even.
Add a fresh diagonal symbol to this edge array to make a symmetric
Latin square $Q_T$ of order $n$. Both facts follow from the
rainbow stars and tops. Fix orders on the columns and symbols of each
array. Whether two rows have equal sign is independent of these orders.

## 1. Cuts forced by permutations

For $B=T+x+y$ one has
$$\operatorname{sgn} Q_T[x]\operatorname{sgn} Q_T[y]
  =-\operatorname{sgn} L_B[x]\operatorname{sgn} L_B[y].$$
Indeed the permutation matching columns in row $x$ to columns
with the same symbol in row $y$ of $Q_T$ swaps $x,y$. Its
restriction to the other columns matches row $y$ to row $x$ of
$L_B$. These two disjoint actions give the formula.

* Among the $k$-subsets of **any** $(k+1)$-set, at most two
  can have all rows of $L_B$ of equal sign. Otherwise the three
  distinct omitted points $x,y,z$ leave a common $(k-2)$-set
  $T$. The signs of rows $x,y,z$ in $Q_T$ would be pairwise
  opposite. The global fraction of these centres is at most
  $2/(k+1)$ by averaging.
* Among the $(k-2)$-sets containing **any** $(k-3)$-set $A$,
  at most two can have all rows of $Q_T$ of equal sign. Otherwise,
  taking the three extensions by $x,y,z$ forces the signs of these
  rows of $L_{A+x+y+z}$ to be pairwise opposite. The global
  fraction of these links is at most $2/(k+3)$.

There is also a joint identity. Let $r_B$ and $s_T$ be the sums of
row signs of the respective arrays. Squaring and expanding both sums
makes all off-diagonal terms cancel by the displayed formula, since
$(B,\{x,y\})$ and $(B-\{x,y\},\{x,y\})$ correspond bijectively.
Consequently
$$\sum_B r_B^2+\sum_T s_T^2
 = k\binom{2k}k+(k+2)\binom{2k}{k-2}
 =\frac{2k^2}{k+1}\binom{2k}k .$$
For instance at $k=16$, even requiring at least 15 of the 16 Latin
rows to have the same sign can hold at most at a fraction
$128/833$ of centres, since $r_B^2\ge196$ there.

An intercalate is a two-by-two Latin subsquare. When each pair of rows
partitions all columns into intercalates, each relative permutation
consists of transpositions. For order divisible by four its sign is
positive. For order $2\bmod 4$ this property is impossible on three
rows, by the sign test. In particular the bounds above apply to arrays
isotopic to elementary abelian 2-group tables, allowing arbitrary
row, column and symbol permutations. At $k=16$ at most $2/17$ of
all $L_B$ can even have equal row signs.

## 2. Counting missing intercalates

Let $f_B$ be the fraction of choices of two distinct unordered rows
and a symbol of $L_B$ for which the two occurrences of the symbol
do not lie on the diagonal of an intercalate in those rows. Then
$$\frac{1}{\binom{2k}k}\sum_B f_B\ \ge \begin{cases}
 6/(k+2)&k\equiv0\pmod4,\\
 2(k-2)/(k(k-1))&k\equiv2\pmod4.
 \end{cases}$$

For the first bound, choose $T$ uniformly, then an unordered pair
of colours uniformly and a vertex uniformly in the factorization
on $n$ vertices. The probability that the vertex lies on an alternating
cycle longer than four in the two colours equals the displayed average.

To verify this, consider a path of length three in the union of the
two matchings, counted up to reversal. Write the vertices as
$z,x,y,w$ in order, so the first and last edges have colour $j$,
the middle one colour $i$. There is one such path per middle edge,
hence $n$ per choice of colour pair, and precisely the long
components give paths with $zw$ not of colour $i$. Equivalently
choose $B=T+x+y$, its row pair $x,y$, and a colour $j\ne c(B)$.
These choices parametrize the paths bijectively. In a failing path the
four cyclic edges $zx,xy,yw,wz$ have exactly one monochrome opposite
pair. Each such undirected four-cycle therefore counts twice, using
either edge of the other pair as middle. It also counts exactly twice
in the sum of failed intercalate tests, with either chord as centre
(adjoin its endpoints to $T$), its endpoints as rows, and $j$ as
symbol. Conversely any failed test recovers the unique four-cycle
formed by its four cells and the common $T$. This gives equal failure
counts and equal denominators. If $k\equiv0\pmod4$, then $n\equiv2\pmod4$,
so some alternating cycle has length at least six for every colour pair.

For $k\equiv2\pmod4$, a pair of rows of equal sign has a relative
derangement of positive sign. It cannot consist solely of transpositions,
and at least four positions are outside transpositions by parity of the
order. There are at least $k(k-2)/4$ equal-sign row pairs. Dividing
the resulting failures by $k\binom k2$ proves the second bound for
each individual $B$.

## 3. Every colour pair must fail on small derived designs

For any $2\le h\le k$, fix $k-h$ ground points and look at the
induced colouring on $h$-subsets of the remaining $k+h$ points.
Take two distinct colours $i,j$ and the induced bipartite Johnson graph
on just these colours. At a vertex $U$ each element of $U$ can be
exchanged uniquely to obtain the other colour, by the rainbow star.
The replacement elements are distinct by properness. Thus the exchanges
give a matching $M_U$ of size $h$ with one endpoint of each edge
in $U$.

Suppose every two exchanges from one vertex complete to an alternating
square by performing both exchanges. Then across any edge $UV$,
$M_U=M_V$. The exchange along the edge reverses, and each other
exchange remains possible by its square. Consequently each connected
component consists of all transversals of a fixed matching. Flipping
any subset of the pairs is possible and every move is such a flip.
There are $2^{h-1}$ vertices of each colour per component. A necessary
condition is therefore
$$2^{h-1}\mid \lambda_h,\qquad
  \lambda_h=\frac{1}{k+1}\binom{k+h}{h}.$$
Here the count follows by rainbow stars in the derived design.
A failed square gives an alternating cycle longer than four in a
$Q_T$ with $T$ extending the fixed points, by taking the original
block minus the two removed points. Thus whenever divisibility fails,
**every** such window and **each** pair of colours must encounter a
long cycle in some extension.

This obstruction always occurs at a small width. Write $r=v_2(k+2)$.
For $2\le h\le 2^r$,
$$v_2(\lambda_h)
 =r+v_2((h-2)!)-v_2(h!)=r-v_2(h(h-1)),$$
since $v_2(k+2+a)=v_2(a)$ for $0<a<2^r$.
Taking $h=r+1$ gives strictly less than $h-1$.
Indeed $r+1\le2^r$, and $r+1\le k$ since $k+2<2^k$
for $k\ge4$. For example at $k=30$, even $h=5$ works.
At $k=16$ the obstruction occurs at $h=2$ and the missing
intercalate fraction is at least one third on average.

This restriction concerns all pairs at once even if they are allowed
to use different matching structures in different windows. It does not
supply an upper bound on the number of long cycles that would contradict
the required lower bounds.

## 4. Fixing the removed points instead

Suppose $k$ is a power of two. Fix colours $i\ne j$ and points
$t\ne u$. Among colour-$i$ blocks containing $t,u$, at least
$k-1$ fail to complete the alternating square for the two exchanges
of $t,u$ to colour $j$. The failure set in fact contains an odd
cycle of blocks whose consecutive intersections are exactly
$\{t,u\}$.

To see this, recall that complements preserve colours. For completeness,
through any prescribed proper subset of a block the counts per colour
are equal by counting incident stars. Inclusion-exclusion over subsets
of a block $B$ therefore shows the colour indicator vector at $B^c$
equals a constant vector plus $(-1)^k$ times that at $B$. The
constant vanishes by summing over colours.

Starting from such an $i$-block $B$, take the unique exchanges
$$D=B-t+a\quad(j),\qquad H=D-u+b\quad(i),\qquad P(B)=H^c .$$
Here $b\ne t$ because otherwise $H$ would be adjacent to $B$.
Thus $a,b$ are distinct outside points, and $P(B)$ is an
$i$-block containing $t,u$ and no other points of $B$. This is
a permutation. Given $H$, recover $D$ as the unique $j$-block
inside $H+u$, then $B$ as the unique $i$-block inside $D+t$.

The square closes precisely if $B-u+b$ has colour $j$. This is
equivalent to $P^2(B)=B$. In fact a return in two steps must add
the same pair $a,b$ to $P(B)-t-u$. Adding $b$ first would
produce $B^c-a+u$, adjacent to the $j$-block $D^c$. Adding
$a$ first produces $(B-u+b)^c$, and if that is of colour $j$
the next exchange necessarily gives $B^c$.

There are $\binom{2k-2}{k-2}/(k+1)$ blocks in this permutation.
This is odd, since over $\mathbb F_2$
$(1+X)^{2k-2}=(1+X^k)(1+X)^{k-2}$.
Take an odd cycle of length $g$. On removing $t,u$, its cores
have size $k-2$ in a set of $2k-2$ and consecutive cores are
disjoint. Each ground point occurs in at most $(g-1)/2$ cores, so
$g(k-2)\le(k-1)(g-1)$, giving $g\ge k-1$.
The whole cycle consists of failures as claimed.

## 5. Even two complete classes cannot have the intercalate property

Call a centre good when all its row pairs in $L_B$ partition the
columns into intercalates. No two consecutive edges of an alternating
cycle of length at least six in a link can both represent good centres.
Indeed take five consecutive vertices $x_0,\ldots,x_4$. Goodness
at $T+x_1+x_2$, using the equal colours on $x_0x_1,x_2x_3$, forces
the chords $x_0x_2,x_1x_3$ to have equal colours in the link.
Goodness at $T+x_2+x_3$ would likewise equate the colours on
$x_1x_3,x_2x_4$, contradicting properness at $x_2$.

Section 3 therefore forces at least three bad centres in the union of any two
specified classes in every window of width $1+v_2(k+2)$.
In particular, at most one entire colour class can consist of good
centres, even if the Latin squares are allowed to differ across centres.
