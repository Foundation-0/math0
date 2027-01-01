# A strict bound for the 5-regular case

**Theorem.** Let $G$ be a finite simple connected 5-regular graph with $n>0$
vertices, other than $K_6$. Then

$$
\frac1n\log\frac{D_4(G)}{i(G)}
\le \frac{414689}{2400000}<\frac14\log 2.
$$

Thus $\Phi(G)=4^n D_4(G)^2/(2^{|E|}i(G)^2)<1$ since $|E|=5n/2$.
This includes graphs with bridges. For $K_6$, the counts are
$1+6+15=22$ and $1+6=7$, giving $\Phi=121/98>1$. The two cases
exhaust the connected 5-regular graphs, so equality in $\Phi=1$ never
occurs in this class. A 5-regular graph itself lies outside the average-degree
hypothesis of the original comparison.

## Interpolate by the number of selected edges

A set $D$ is 4-dominating when every vertex outside it has at least four
neighbors in $D$. With degree five, this means precisely that $X=V\setminus D$
induces maximum degree at most one. Call such $X$ admissible. Put

$$
 F(x)=\sum_{X\text{ admissible}} x^{e(X)},\qquad
 e(X)=|E(G[X])|.
$$

The endpoints are $F(0)=i(G)$ and $F(1)=D_4(G)$. Write $p_v(X)=1$ if $v$
is an endpoint of a selected edge and zero otherwise. Since the selected edges
are a matching, $\sum_v p_v(X)=2e(X)$.

We use an antisymmetric correction on oriented edges. In a given $X$, the
state $a(v,u)$ at $v$ relative to an adjacent vertex $u$ uses the set
$L_{v,u}=X\cap(N(v)\setminus N[u])$, where $N[u]$ includes $u$.

| State | Condition |
|---|---|
| 0 | $v\notin X$ and $L_{v,u}=\varnothing$ |
| 1 | $v\notin X$ and $L_{v,u}\ne\varnothing$ |
| 2 | $v\in X$ and $p_v=0$ |
| 3 | $p_v=1$ and $L_{v,u}=\varnothing$ |
| 4 | $p_v=1$ and $L_{v,u}\ne\varnothing$ |

Set $c=|N(v)\cap N(u)|$. The tables `BOUND` and `FLOW` in
[`verify_five_regular.py`](verify_five_regular.py) define $h(x)$ and
$Y_{c,a,b}(x)$ for $a<b$. On the quarter $r/4\le x\le (r+1)/4$,
use entry $r\in\{0,1,2,3\}$ of each table. A triple $(A,B,C)$ means
$(A+Bq+Cq^2)/10^6$ with $q=4x-r$. At a shared endpoint use the same
quarter everywhere. Define $Y_{c,b,a}=-Y_{c,a,b}$ and $Y_{c,a,a}=0$.
Missing unequal pairs are never used, as checked by direct table lookup.
Write $Y_{vu}=Y_{c,a(v,u),a(u,v)}$.

**Local inequality.** For every vertex $v$ and $0<x\le1$,

$$
 \sum_{X\text{ admissible}} x^{e(X)}
 \left(h(x)+\sum_{u\sim v}Y_{vu}(x)-\frac{p_v(X)}{2x}\right)\ge0. \tag{1}
$$

Summing (1) over $v$ cancels both orientations of each edge for each $X$.
This leaves $nh(x)F(x)-F'(x)\ge0$. As $F\ge1$, integrating gives

$$
 \frac1n\log\frac{F(1)}{F(0)}
 \le \int_0^1 h(x)\,dx=\frac{414689}{2400000}
 <\frac{421}{2430}<\frac{\log 2}{4}.
$$

The last strict comparison uses the first three terms of
$\log(2)/4=\tfrac12\sum_{j\ge0}3^{-(2j+1)}/(2j+1)$, obtained by
integrating the geometric series for $1/(1-t^2)$ up to $1/3$.

## Finite verification of (1)

Fix the root $v$ and start with the induced graph on $N[v]$. Its five
neighbors induce a graph $T$. They cannot form $K_5$, since that would
exhaust the degrees of all six vertices and give a $K_6$ component.
All other labeled $T$ are considered up to permutation. For $T=K_5-e$,
enlarge the induced graph by adjoining the remaining neighbor of each
endpoint of the missing edge. Each has exactly one such neighbor, and
these two vertices may coincide, be distinct adjacent, or be distinct
nonadjacent. The other four vertices already have degree five. This gives
all three enlargements in `patches`. Denote the resulting vertex set by $U$.

Fix any admissible exterior $W=X\setminus U$. For each vertex in $U$ with
degree below five in $G[U]$, its interaction with $W$ is one of the following.

- **Free.** It has no neighbor in $W$.
- **Eligible.** It has just one neighbor in $W$, isolated in $G[W]$.
- **Blocked.** It has at least two neighbors in $W$, or one whose degree
  in $G[W]$ is one.

Vertices already of degree five are free. Partition the eligible vertices
by their unique neighbor in $W$. We enumerate all such colorings and
partitions, including any unrealizable ones. For fixed data, a completion
$S=X\cap U$ is legal precisely when

1. $G[S]$ has maximum degree at most one,
2. no blocked vertex belongs to $S$,
3. every selected eligible vertex is isolated in $G[S]$, and
4. at most one vertex in each eligible class is selected.

These conditions enforce the degree limit at both ends of every crossing
edge. The partition is needed because two crossing edges can have the
same exterior endpoint. All four tests appear in `induced_sets` and
`terms`. The exponent remaining after factoring out $x^{e(W)}$ is

$$
 m=e(S)+|S\cap\{\text{eligible vertices}\}|.
$$

The root has no exterior neighbors. For its neighbor $u$, every selected
exterior neighbor is outside $N[v]$, so the color determines whether the
exterior contributes to $L_{u,v}$. The induced graph and $S$ give all other
information for both states, including any pairing to an exterior vertex.

For each fixed patch and boundary, `contribution` and `verify` form the
following polynomial on each quarter, summed over all legal $S$,

$$
 P(x)=10^6\sum_S
 \left[x^m\left(h(x)+\sum_{u\sim v}Y_{vu}(x)\right)
 -\tfrac12 p_v(X)x^{m-1}\right].
$$

A zero $p_v$ contributes no second term. Otherwise $m\ge1$.
The checker verifies $m\le5$, so $P$ has degree at most seven.
For $k=2r,2r+1$ it checks that all coefficients of

$$
 8^7(1+t)^7 P\!\left(\frac{k+(k+1)t}{8(1+t)}\right)
$$

are nonnegative integers. This implies $P(x)\ge0$ throughout the
corresponding eighth of the unit interval, by $t\ge0$ and continuity at
the right endpoint. Multiplying by $x^{e(W)}/10^6$ and summing over
admissible exteriors proves (1).

The table was found by linear programming on the coefficient inequalities.
The proof uses only the displayed argument and the integer checks. It does
not require an optimizer, floating-point calculations or a bound on $n$.
The verification is computer-assisted and has no Lean formalization here.

## Replay

Use Python 3.10 or newer with only the standard library.

```sh
python3 -I -B verify_five_regular.py
```

```text
35 patches, 16656 boundary cases, 183705 completions
Integrated bound 414689/2400000 < 421/2430 < log(2)/4
```
