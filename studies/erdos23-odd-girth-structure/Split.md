# Necessary conditions on the four-point certificate for every k

Fix $k\ge3$ and $g=2k+1$. Consider the precise certificate shape of
[the four-point inequality (1)](K5.md#which-finite-inequality-is-checked)
with $k$ colors, $u=1/g^2$, and $2k$ root types. The pair colors are
positive walk lengths up to $k-1$, with zero for longer or absent
walks. Require nonpositive scores at $u$ on every admissible orbit,
positive semidefinite squares, nonnegative cut multipliers, and a
stationarity term depending only on the three *unlabelled* colors
and the monochromatic degree as in (1). The following are necessary
conditions on any such certificate.

## Split one class

Take a complete balanced blow-up of $C_g$ with class masses $1/g$.
Label the nonzero classes alternately. In class zero give a fraction
$\theta$ label zero and the rest label one, with $0<\theta<1$.
Two weighted vertices suffice in this class. The cut costs $u$, as
only the joins to this class can contribute. Sampling representatives
from all classes shows that $u$ is minimum. The coefficient $H(v)$
in the stationarity term is constant, since before labels the sampled
colors depend only on the classes and are invariant under rotation.
Thus the stationarity term vanishes by $\sum w_v m(v)=2u$.

Every term left in (1) is zero or nonnegative at $z=u$, so equality
holds. Three consequences follow.

1. Each orbit obtained by four samples with replacement from these
   labelled classes must have **zero score** at $u$. Otherwise its
   strictly negative score would make the average negative.
2. Every conditional flag histogram belongs to the kernel of its
   root square matrix. This follows by conditioning on each actual
   ordered pair of roots of positive weight. Both orientations of
   the pair histogram likewise belong to the pair kernel.
3. Every cut row with positive multiplier must achieve cost $u$
   conditionally at all matching roots. In particular its label
   probabilities, averaged within classes, must be deterministic
   on all but at most one class, alternating on the complementary
   path. Indeed, sample one vertex per class with the proposed random
   labels, independently. The expected number of monochromatic joins
   is one. Every labeling in the support therefore has a unique
   monochromatic join. A class free to change its label must be at
   one endpoint of this join. If both endpoints were free, changing
   both would produce three monochromatic joins. This proves the
   restriction, including the case of no free class.

These restrictions also apply to unsplit limits. The argument for the
first conclusion does not require every admissible orbit to be
realizable by a graph.

## Dimension of the forced root kernel

Given roots $a,b$ let $r$ be their color, $\beta$ the disagreement bit.
Index a flag by the disagreement of a third sample with $a$ and its
colors to the two roots. Let $n_{\beta,r}$ denote the dimension of
the span of the histograms in conclusion 2 over all splits and ordered
roots of this type. The dimension is
$$
 n_{\beta,r}=
 \begin{cases}
    3k & r=2,\ \beta=0,\\
    4 & r=2,\ \beta=1,\\
    s+2-2\mathbf1_{d=1,\ \beta=1} & r\ne2 ,
 \end{cases}
$$
where $d=r$ for $r>0$ and $d=k$ for $r=0$. Take $s$ to be the one
of $d,g-d$ of parity **opposite** to $\beta$. The maximum rank
allowed by these kernel conditions alone is the number of flags
minus $n_{\beta,r}$.

To prove this, first fix distinct root classes at true distance
$d\in[1,k]$, and orient labels relative to the first root. For each
class position $i$ let $P_i$ be its pair of colors to the roots.
Forget the label bit by adding the two coordinates for each color
pair. All histograms project to the same nonzero vector. Moving
one monochromatic join along the arc of length $s$ keeps the
relative root labels unchanged. Passing an interior position $i$
changes the histogram by the difference of its two flag coordinate
vectors divided by $g$, up to sign. Splitting a root class and varying
its proportions with the sampled label fixed gives the same difference
for an endpoint. This works by keeping the other classes alternating
and taking the unique join incident to the root on the chosen arc.

Conversely, for any splitting the complementary arc has fixed
alternation in its interior. Indeed, sample representatives using
the actual root labels. Every such labeling has one monochromatic
join and it must occur on the arc of length $s$. Hence the whole
span for these fixed root classes has dimension one plus the number
of distinct $P_i$ on that arc, **including both endpoints**. The
dimension is unchanged when all root placements of the same distance
are allowed, by the dihedral symmetry of the cycle.

True distance pairs distinguish positions. Equidistance to two
different positions of an odd cycle is possible at just one midpoint,
so it cannot hold at both roots. Color merges true distances zero
and two. Thus the only possible collisions involve a root position.
For $d=1$ each root collides with the position two away through the
other root. These two collisions occur on the arc only if $s=g-1$.
For $d=2$ the two roots collide with each other. For $d>2$ no
collision is possible. Indeed the position two away from one root
can have the same true distance to the other root only if that
other root is the intervening midpoint. This proves the last row
of the formula.

For $r=2$ there are two actual distances, two and zero, yielding
independent projected histograms since the latter has only diagonal
color pairs. For distance zero with $\beta=0$ the join may range
around the full cycle, and splitting the root class permits the
endpoint variation. This gives all $k$ diagonal coordinate differences.
For $\beta=1$ the common root class must split. The remaining classes
alternate and the two positions at each positive distance from that
class receive opposite labels. Only the difference at $(2,2)$ varies.
For distance two and $\beta=0$ the arc of length $g-2$ gives
$g-2$ distinct pairs after the endpoint collision. Its only diagonal
pair is $(2,2)$ since the intervening midpoint is absent. Hence the
total dimension is $2+k+(g-2)-1=3k$. For $\beta=1$ the arc of
length two gives just $(2,2),(1,1)$. Thus the dimension is $2+2=4$.

The pair histogram records the color of an independent ordered pair
and its number of labels one. The span has dimension three. Each
coordinate is quadratic in $\theta$, and reversing labels amounts
to replacing $\theta$ by $1-\theta$ and reflecting the cycle.
Total mass, expected number of ones, and the probability of two ones
with color two give a constant, a nonconstant affine polynomial and
a polynomial of degree two respectively. The quadratic term comes
from both samples landing in class zero.

## What this fixes at k = 6

[The exact checker](check_split.py) enumerates the orbit tests using
the triangle conditions of #311 extended to $k$ colors. For the rank
calculation it uses $\theta=1/4,1/2,3/4$. Every conditional histogram
is affine for fixed actual root classes and labels, and every pair
histogram quadratic, so these three interior points suffice.

| $k$ | Admissible orbits | Ordinary cycle | Including splits |
|---|---:|---:|---:|
| 5 | 1,359 | 157 | 190 |
| 6 | 3,126 | 248 | 295 |

In order $\beta=0,1$, and within each bit $r=0,\ldots,k-1$, the
rank caps on the root matrices are

* $k=5$ gives $(31,15,11,27,27)$ and $(30,8,22,22,30)$.
  The ten matrices in #311 attain all ten caps. The pair rank is
  11 out of a possible 12. This verifies the kernel restrictions
  directly on the bundled certificate.
* $k=6$ gives $(43,19,14,35,35,43)$ and $(44,10,28,28,40,40)$.
  The pair rank cap is 15. All 295 split orbits are forced equalities,
  leaving 2,831 other orbit scores to control at the sharp endpoint.

Run `python3 -I -B -W error check_split.py` to reproduce both orbit
counts and rational rank tests for $3\le k\le10$. The exploratory
floating-point search here produced no exact $k=6$ certificate.
These necessary restrictions do not determine feasibility.
