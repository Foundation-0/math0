# From a burning order to Riemann–Roch

Reduce an unwinnable divisor and list the vertices in the order they burn.
Each vertex now holds fewer chips than the number of edges leading back
to earlier vertices. Reversing the order gives the symmetry in the
[Baker–Norine theorem](https://arxiv.org/abs/math/0608360).

## Firing and degree

Let $G$ be a finite connected loopless multigraph with $n\ge 1$ vertices,
$m$ edges and genus $g=m-n+1$. Count every parallel edge separately.
Write $a_{uv}$ for the multiplicity of the edge between $u$ and $v$ and
$d_v=\sum_u a_{uv}$ for the valency of $v$. A divisor $D$ assigns an integer
to each vertex. Its degree is $\deg D=\sum_v D(v)$, and it is effective
when all its entries are non-negative. All divisor inequalities below
are coordinatewise.

An integer script $f$ sends $D$ to $D-Lf$, where

$$
(Lf)(v)=\sum_u a_{vu}\bigl(f(v)-f(u)\bigr).
$$

Each edge contributes opposite amounts at its endpoints. Thus $\deg Lf=0$
and firing preserves degree for every script, including negative entries
for borrowing. Divisors that differ by such a principal divisor $Lf$ are
linearly equivalent. A divisor is **winnable** if its class contains an
effective divisor. Intermediate debts are allowed. The canonical divisor
$K(v)=d_v-2$ has degree $2m-2n=2g-2$ by counting edge ends.

## What a burn certifies

Fix a vertex $q$. For $v\in A$ let $b_A(v)$ count edges from $v$ to the
complement of $A$. A divisor $R$ is **$q$-reduced** when it is effective
away from $q$ and every non-empty set $A$ avoiding $q$ contains some
$v$ with $R(v)<b_A(v)$. Indeed, firing all of $A$ once costs precisely
$b_A(v)$ chips at each $v\in A$ and can only add chips elsewhere.

Dhar's test starts with $q$ burnt. In each wave burn every remaining
vertex whose number of chips is strictly smaller than its number of
edges to already burnt vertices. If the process stalls, the unburnt set
$A$ has $R(v)\ge b_A(v)$ throughout, violating the definition. Conversely,
if every vertex burns, take a vertex of $A$ in the first wave to touch
$A$. All the edges that made it burn lead outside $A$, giving the
required strict inequality. This proves the equivalence under the
off-root effectivity hypothesis. Every non-empty wave consumes at least
one new vertex, so there are at most $n$ such waves including the root.
Finding a reduced representative may require several burns.

### Existence in every class

For $n=1$ the original divisor is already reduced. Otherwise ground the
Laplacian by deleting the row and column of $q$, obtaining $B$. Extend any
vector $x$ on the other vertices by $x(q)=0$. Then

$$
x_{\ne q}^{\mathsf T} B x_{\ne q}
=\sum_{uv\in E}(x(u)-x(v))^2.
$$

Only a constant vector can make the sum vanish, by connectivity, and the
grounded constant is zero. Hence $B$ is invertible. This gives an exact
test of equivalence for divisors $D,D'$ of equal degree. Solve
$Bx_{\ne q}=(D-D')_{\ne q}$ over the rationals. The missing equation at
$q$ follows from degree conservation. Since adding a constant to a
script leaves its Laplacian unchanged, every integer solution can be
normalised to vanish at $q$. Thus equivalence holds precisely when the
unique grounded solution is integral.

In particular, if solving $Bx_{\ne q}=D_{\ne q}$ gives an integral
solution, firing $x$ leaves every vertex off $q$ empty. Connectivity
then ensures a full burn.

In general, solve over the rationals for $x(q)=0$ and
$(Lx)(v)=D(v)-(d_v-1)$ at every $v\ne q$. Take $f=\lfloor x\rfloor$
coordinatewise and write $t=x-f$. Each $t(v)$ lies in $[0,1)$, so
each incident edge contributes strictly more than $-1$ to $(Lt)(v)$.
As $d_v>0$,

$$
R(v)=(D-Lf)(v)=d_v-1+(Lt)(v)>-1\qquad(v\ne q).
$$

Integrality makes $R$ effective off $q$. Whenever a burn stalls, fire
the entire unburnt set $A$. This preserves off-root effectivity.
Several firings of the same set can be taken together while the vertices
in $A$ can still pay the cost.

To see why this terminates, solve $By_{\ne q}=\mathbf 1$ with $y(q)=0$.
A minimum away from $q$ would give $(Ly)(v)\le 0$, contrary to the
equation. Clearing denominators gives an integer vector $h$, positive off
$q$ and zero at $q$, with $(Lh)(v)=c>0$ off $q$. Each firing of $A$
decreases the non-negative integer $h^{\mathsf T}R$ by

$$
h^{\mathsf T} L\mathbf 1_A=(Lh)^{\mathsf T}\mathbf 1_A=c|A|>0.
$$

Thus only finitely many such firings are possible. A complete burn ends
the construction, and the sum of the scripts witnesses equivalence.

### Uniqueness and the sign at the root

Suppose $R$ is reduced and $S=R-Lf$ is effective off $q$. Normalise
$f(q)=0$ by subtracting a constant. If $\max f>0$, the set $A$ of
maximisers avoids $q$. Integrality gives $(Lf)(v)\ge b_A(v)$ on $A$.
Reducedness supplies a vertex there with $R(v)<b_A(v)$, forcing
$S(v)<0$, a contradiction. Consequently $f\le 0$.

If $S$ is also reduced, interchange $R$ and $S$ and use $-f$. This gives
$f=0$ and proves uniqueness. Even without reducedness of $S$, the sign of
$f$ implies $(Lf)(q)\ge 0$, so $S(q)\le R(q)$. Thus a negative value at
the reduced root rules out every effective representative. If $R(q)\ge 0$,
$R$ itself wins. A script to $R$ and a full burn therefore decide the
game in either direction.

### A greedy rule that fails to terminate

Join two vertices by two parallel edges. Starting at $(-1,1)$, let the
unique debtor borrow one chip along each incident edge. This gives
$(1,-1)$, and the same rule returns to $(-1,1)$. There is no tie to break,
so the cycle repeats indefinitely. Burn instead from the first vertex.
The other holds one chip and sees two edges to the root, so it burns
immediately. The original divisor is reduced with root entry $-1$,
certifying that no script can win despite the total degree being zero.

## The sharp degree threshold

Order the vertices and orient every edge from its earlier to its later
endpoint. Write $\nu(v)=\operatorname{indeg}(v)-1$. Every acyclic
orientation arises this way by successively removing sources. A finite
non-empty acyclic graph always has a source, since following incoming
edges indefinitely would repeat a vertex.

There is one incoming end per edge, so $\deg\nu=m-n=g-1$.
For any integer script $f$, choose the earliest vertex $v$ where $f$
attains its maximum. Every earlier neighbour has a strictly smaller
value, and no neighbour has a larger one. Hence

$$
(Lf)(v)\ge\operatorname{indeg}(v),\qquad
(\nu-Lf)(v)\le -1.
$$

This proves that every such $\nu$ is unwinnable. Every divisor below
an unwinnable one is also unwinnable, since a winning script for the
smaller divisor would win for the larger.

Conversely, reduce any unwinnable $D$ to $R=D-Lf$ and list vertices in
burning order, breaking ties arbitrarily. The root comes first and has
$R(q)\le -1$. Each later vertex has strictly fewer chips than edges to
previous waves, hence at most its indegree minus one. Thus $R\le\nu$.
Taking degrees proves $\deg D\le g-1$. This proves that degree at least
$g$ always suffices, and the orientation divisors attain the last
possible losing degree.

## Rank and its certificates

Define the Baker–Norine rank by the least cost of making the game
unwinnable,

$$
r(D)+1=\min\{\deg E\mid E\ge 0,\ D-E\text{ is unwinnable}\}.
$$

The minimum exists because removing sufficiently many chips makes the
degree negative. A losing divisor has rank $-1$. For a proposed rank
$s\ge 0$, scripts winning $D-E$ for **every** effective $E$ of degree $s$
give the lower bound. Any smaller removal can be extended to degree $s$,
then the extra chips returned after using that script. A single effective
$E$ of degree $s+1$ with a negative reduced root for $D-E$ gives the upper
bound. For $s=-1$ only this upper bound is needed, with $E=0$.

## Riemann–Roch by order reversal

Let $\mathcal N$ consist of all $\nu+Lf$ for all orders and all integer
scripts. The two directions of the threshold argument give the stronger
statement that $F$ is unwinnable exactly when $F\le N$ for some
$N\in\mathcal N$. For a fixed $N$, the smallest effective removal making
$D-E\le N$ is $E=(D-N)^+$, where the positive part replaces each negative
entry by zero. Consequently

$$
r(D)+1=\min_{N\in\mathcal N}\deg (D-N)^+.
$$

Reversing an order replaces $\nu$ by $K-\nu$, since incoming and outgoing
edges exchange roles. Negating the script as well shows that $N\mapsto K-N$
permutes $\mathcal N$. Pair the terms for $D$ and $K-D$ using this map.
For each pair their difference is

$$
\deg (D-N)^+ - \deg\bigl((K-D)-(K-N)\bigr)^+
= \deg(D-N) = \deg D+1-g.
$$

The first equality uses $\max(t,0)-\max(-t,0)=t$ at each vertex. The
difference is constant over all pairs, so it survives taking minima.
This proves

$$
\boxed{r(D)-r(K-D)=\deg D+1-g}.
$$

## Clifford's inequality

The zero divisor has rank zero, since removing one chip makes its degree
negative. Riemann–Roch gives $r(K)=g-1$. If $a=r(D)$ and $b=r(K-D)$ are
both non-negative, split any effective removal of degree $a+b$ into two
parts of degrees $a$ and $b$. Add the two winning scripts for the
respective parts on $D$ and $K-D$. They win on $K$ after the full removal,
so $a+b\le g-1$. Adding $a-b=\deg D+1-g$ yields $2r(D)\le\deg D$.
