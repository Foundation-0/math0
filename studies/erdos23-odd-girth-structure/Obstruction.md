# What the layer inequalities miss

In the ball-deletion induction, write $x_i$ for the number of vertices
at distance $i$, $S_i$ for the number at distance at most $i$, and $e_i$
for the number of edges crossing from layer $i$ to $i+1$. Write $g=2k+1$.
A sufficient test for the sharp bound is to find some $i<k$ with
$$
\frac{e_i}{2}\le \frac{S_i(2N-S_i)}{g^2}.
$$
Indeed the ball is bipartite, the outside costs at most $(N-S_i)^2/g^2$
by induction, and one orientation of the ball costs at most half its
boundary. This test uses the actual boundary, which can be smaller than
the product of the two layer sizes.

## A finite obstruction for every k at least six

The following **scalar relaxation** of the constraints on a rooted graph
does not force that test to succeed. Take $N=100g$ and $j=\lfloor(k-1)/2\rfloor$.
Give *every* root the same data. Set
$$
y_0=1,\quad y_1=198,\quad y_2=\dots=y_j=75,\quad
y_{j+1}=\dots=y_{k-1}=101,\qquad e_i=199y_i .
$$
Take $x_0=1$, $x_i=y_{i-1}+y_i$ for $1\le i<k$, and
$x_k=N-S_{k-1}=155+52j-2k$. In particular $x_1=199$ equals the proposed
common degree.

* Every interface satisfies $e_i\le x_i x_{i+1}$.
* The initial degree is $e_0=199$. Each interior layer satisfies the
  degree sum $e_{i-1}+e_i=199x_i$. The terminal layer can carry the
  integer count $(199x_k-e_{k-1})/2$ of internal edges without exceeding
  its scalar triangle-free bound $x_k^2/4$.
* For **every** $i<k$, $e_i N^2>20000 S_i(2N-S_i)$. At zero this follows
  from $S_0=1$ and $N\ge1300$. At $i=1$ and $i>j$ one has $e_i>20000$.
  In the remaining range $S_i=173+150i\le9N/20$, giving
  $20000 S_i(2N-S_i)/N^2\le13950<14925$.

[Lean](Profile.lean) checks these identities and inequalities for every
$k\ge6$. Using the same profile everywhere also makes reversal of
degree-distance pair counts automatic. The conclusion is precise. No
argument using **only** these constraints can force a successful ball
test. No graph realizing the data is asserted. For example, the degree
is $199$ while the minimum-degree condition of
[Lu and Wang, Theorem 1.2](https://arxiv.org/html/2607.04323v1) holds at
this order for $k\ge6$. That preprint combined with the
[ladder theorem](Ladder.md) would itself give the sharp cut for any
actual graph satisfying those assumptions. The obstruction also says
nothing against larger flag systems or alternative choices of cut.
