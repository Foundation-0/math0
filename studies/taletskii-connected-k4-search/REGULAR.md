# A local certificate for all 5-regular cores

**Claim.** For every finite connected simple 5-regular graph other than
$K_6$, the potential $\Phi=2^{2n-m}(D_4/i)^2$ is strictly less than one.
This argument uses an exhaustive integer certificate and elementary calculus.
It does not assume a bound on the order or on the edge connectivity.
It does require uniform degree five and leaves mixed degrees open.

From this directory run `python3 -I -B -W error regular.py` with Python 3.10+
and [regular.tsv](regular.tsv). No generator, LP solver or third-party packages
are needed. The author replay prints

```text
neighborhoods=33 views=16643 distinct rows=6480
intervals=16 coefficients=725760
integral <= 2769289/8000000 < 421/1215 < log(2)/2
```

## Interpolation

A subset $A$ is the complement of a 4-dominating set exactly when every
vertex in $A$ has at most one neighbor in $A$, since every degree is five. Call such an $A$ a dissociation set.
Write $e(A)$ for its number of induced edges. Put

$$
P(x)=\sum_{A\text{ dissociation}} x^{e(A)}.
$$

Then $P(0)=i$, $P(1)=D_4$. At $0<x\le1$, sample $A$ with probability
$x^{e(A)}/P(x)$ and choose an independent uniform root $v$.
Call the vertices of $A$ occupied. An occupied vertex is isolated or has a
unique occupied neighbor, its partner. Since there are $2e(A)$ matched vertices,

$$
\frac{2}{n}\frac{P'(x)}{P(x)}
=\frac{\Pr(v\text{ matched})}{x}.
$$

Because $m=5n/2$, integrating this last quantity to less than
$\log(2)/2$ implies $\log(D_4/i)<n\log(2)/4$, as required.

## Conditional configurations

Condition on $v$ and the occupied set outside $N[v]$. The five neighbors
induce a graph $H$ other than $K_5$, since a complete neighborhood would
give a whole component $K_6$. Of the $2^{10}-1$ possible labeled graphs the
checker keeps one representative per orbit of all 120 permutations.

For each neighbor use one label determined by the exterior.

* **Free** means no occupied exterior neighbor.
* **Blocked** means at least two occupied exterior neighbors, or one already
  matched in the exterior.
* **Positive label** names a unique occupied exterior neighbor isolated in
  the exterior. Equal labels refer to the same vertex.

A vertex with four neighbors in $H$ must be free. For the rest enumerate all
three possibilities and every partition of the positive labels. This can
include unrealizable views, which only strengthens the test.

Enumerate all choices on $N[v]$. Forbid occupied blocked vertices and
repeated occupied positive labels. Each occupied vertex in $N[v]$ must have
at most one partner, counting an exterior partner for a positive label.
These checks are sufficient because the only possible new violation outside
$N[v]$ would be matching a previously matched vertex or using a partner
twice. Give each valid choice weight $x^k$ for the number $k$ of induced
edges with an endpoint in $N[v]$. All exterior-only factors cancel.
Let $Z$ be the sum of these weights and let $f$ count the free neighbors.
The root is matched in exactly $f$ choices, each of weight $x$. Thus
$\Pr(v\text{ matched})/x=\mathbb E[f/Z]$ by conditioning.

## Identities from reversing each edge

For every oriented edge $v\to w$ let $t=|N(v)\cap N(w)|$. Its two exclusive
sides are $N(v)\setminus N[w]$ and $N(w)\setminus N[v]$. Give each side
state 0 if empty of occupied vertices, 1 if its only occupied vertex is
isolated **in the final occupied graph**, and 2 otherwise.
The first state can be read inside $N[v]$. For the second, free gives 0,
blocked gives 2, and a positive label gives 1 unless its partner has just
been used, in which case it gives 2. This last update matters for shared labels.

The following statistics change sign under reversal, by their definitions.
Omitted events have value zero.

* With both endpoints absent and unequal side states, use the sorted pair of
  states as category. Give sign $+1$ if the state on the $w$ side is smaller,
  and $-1$ otherwise.
* With just one endpoint occupied, record whether it is isolated, matched to
  a common neighbor, or matched to an exclusive neighbor. Also record the
  side state of the unoccupied endpoint. Give sign $+1$ if $w$ is occupied
  and $-1$ if $v$ is occupied. For either matched category divide the signed
  indicator by $x$. The weight has a factor of $x$ here.

Keep separate categories for each $t$. Let $R_j(x)$ be the conditional
weighted sum of statistic $j$ over the choices and the five outgoing edges.
Then $\mathbb E[R_j/Z]=0$. Indeed, for each fixed $A$ averaging over the
uniform root sums both directions of every edge, which cancel exactly.
All $R_j$ and $Z$ are polynomials of degree at most five. If the center is
absent, every new edge uses a distinct occupied neighbor. If the center is
present there is at most one new edge.

## Integer certificate

Use the 34 columns specified in `columns()` of [regular.py](regular.py).
For $t=0,1,2,3$ in order these are isolated states 1 and 2, exclusive
states 0 and 2, both-absent pairs 01, 02 and 12, and, for positive $t$,
common states 1 and 2. Every other multiplier is set to zero.

The file gives 16 consecutive pairs of rows. Divide every integer by
$10^6$. On $[a/16,(a+1)/16]$ linearly interpolate the two rows for
$a=0,\ldots,15$. Column zero is $B(x)$, followed by the 34 multipliers
$c_j(x)$. We allow separate values at shared endpoints.
The checker verifies for **every** view throughout each interval that

$$
B(x) Z(x)+\sum_j c_j(x)R_j(x)-f\ge0.
$$

To see why it suffices to check integers, substitute
$x=(a+(a+1)y)/(16(1+y))$ with $y\ge0$. The linear interpolation of
endpoint values $l,r$ becomes $(l+ry)/(1+y)$. Multiply by
$10^6\,16^5(1+y)^6$. In the resulting polynomial each coefficient is
nonnegative, verified by binomial expansion in `lift` and `verify`.
The limit as $y$ tends to infinity covers the right endpoint. Identical
integer polynomials and values of $f$ are checked only once.

Divide by $Z>0$ and take expectations. The reversal terms vanish, so
$\mathbb E[f/Z]\le B(x)$. Integrating a linear function averages its
endpoints times the interval length. Therefore

$$
\frac{2}{n}\log(D_4/i)\le
\frac{2769289}{8000000}<
\frac{421}{1215}=\frac13+\frac1{3\cdot3^3}+\frac1{5\cdot3^5}
<\tfrac12\log 2.
$$

The last inequality follows by integrating $1+t^2+t^4<1/(1-t^2)$
from zero to $1/3$ (strict in the interior). This proves the claimed bound
subject to the finite check.

The coefficients were found by numerical linear programming, minimizing
the sum of the two endpoint bounds independently on each interval subject
to the coefficient inequalities above. They were rounded to millionths
and the bound at each endpoint increased by ten millionths. Only the
integer verification enters the argument. This is a computer-assisted
result with author replay. It has no Lean formalization or external acceptance.

## Separate replay

Run `python3 -I -B independent_regular.py` for a second implementation
within this team. It generates neighborhoods by adding vertices,
constructs explicit occupied exterior contacts, and tests all 64 choices on
the closed neighborhood. It expands in powers of $u$ on $x=(a+u)/16$ and
converts to Bernstein coefficients using
$u^j=\sum_{i=j}^6\binom{i}{j}\binom{6}{j}^{-1}\binom{6}{i}u^i(1-u)^{6-i}$.
The minimum of the 725,760 coefficients is $17/10^6$. The two checks share
the mathematical argument and the table. Independent acceptance remains
outstanding.
