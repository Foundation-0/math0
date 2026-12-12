# Computing and interpreting the polynomial

For a matroid of rank $r$ on $E$, the rank expansion is

$$
T(x,y)=\sum_{S\subseteq E}(x-1)^{r-r(S)}(y-1)^{|S|-r(S)}.
$$

The two main paths have separate implementations and share no polynomial
recursion, exchange routine or contraction routine. They agree coefficient
by coefficient for all 18 examples and the relaxed Vámos control.

## Two computations

1. **Deletion and contraction.** Split the subsets by whether they contain
   a chosen element $e$. When $e$ is ordinary the answer is the sum for
   the deletion and contraction. For a loop multiply the deletion by $y$.
   For a coloop multiply the contraction by $x$. These last two minors
   coincide in either exceptional case. The empty matroid contributes 1.
   Python slices rank tables at the largest bit. C descends through
   intervals $[L,H]$ with $L$ contracted and $E\setminus H$ deleted,
   branching on the smallest available bit. The interval rank is
   $r(L\cup S)-r(L)$.
2. **Basis activities.** Fix a linear order. In a basis $B$, the fundamental
   cut of $e\in B$ consists of $e$ and the elements that can replace it.
   The fundamental circuit of $f\notin B$ consists of $f$ and the elements
   it can replace. Internal and external activities count the respective
   minima. The Cori–Las Vergnas expansion sums $x^i y^j$ over bases with
   these activity counts. In Python each valid swap makes the larger of
   the two labels inactive. C uses reverse order. For external activity it
   tests whether the outside element is spanned by the later basis
   elements, since the other members of its unique circuit must then be
   later. A loop is always externally active and a coloop internally active.

The activity path proves nonnegativity. The checks include $T(2,2)=2^{|E|}$,
duality by exchanging $x,y$ and multiplicativity for the Fano direct sum.
For every labeled matroid through four elements the tests also expand the
rank formula literally with signed binomial coefficients.

### Exactly one changed rank

Relaxing a circuit-hyperplane replaces one term $(x-1)(y-1)$ by 1.
In the three comparisons below the programs verify the unique rank change
and every coefficient of the common difference $x+y-xy$.

| Original | Changed mask | Basis count | Effect on representations |
|---|---:|---:|---|
| Fano | 56 | 28 to 29 | Switches from characteristic two to all other characteristics |
| Pappus | 448 | 75 to 76 | Loses every commutative field |
| Vámos | 15 | 65 to 66 | Gains a rational realization |

The same polynomial **difference** accompanies all three changes. The
examples make no claim that the full polynomials coincide.

## Connected graphs

Write $v$ for the vertex count, $m$ for the edge count, $r=v-1$ and
$h=m-r$. Use the graphic matroid, keeping parallel edges distinct.

$$
P_G(k)=(-1)^r k\,T(1-k,0),\qquad
F_G(k)=(-1)^h T(0,1-k).
$$

$P_G$ counts proper colorings. $F_G$ counts nowhere-zero flows in a
finite abelian group of order $k$ for a fixed edge orientation.
For $S\subseteq E$ with $c(S)$ spanning components, making the edges in
$S$ monochromatic leaves $k^{c(S)}$ colorings. Flows supported within $S$
have $|S|-v+c(S)$ freely specified chord values, with tree currents then
forced by conservation. Inclusion-exclusion gives the two polynomials
with signs $(-1)^{|S|}$ and $(-1)^{m-|S|}$ respectively.

Python recomputes these sums from graph components. C counts proper
colorings directly at $k=0,\ldots,v$ and enumerates nonzero cyclic chord
values at $k=1,\ldots,h+1$. The degree bounds $v$ and $h$ make these
evaluation checks conclusive. For $T(1,1)$ Python uses a Laplacian
cofactor and C enumerates connected sets of $v-1$ edges. For $T(2,0)$
both enumerate orientations. Python removes sources and C tests for
diagonal entries in the transitive closure.

| Graph | Trees | Acyclic orientations | Flow coefficients, constant first |
|---|---:|---:|---|
| Triangle | 3 | 6 | −1, 1 |
| Triangle with one doubled edge | 5 | 6 | 2, −3, 1 |
| $K_4$ | 16 | 24 | −6, 11, −6, 1 |
| $K_5$ | 125 | 120 | 51, −147, 175, −115, 45, −10, 1 |
| $K_{3,3}$ | 81 | 230 | 20, −42, 30, −9, 1 |

## Binary codes

For a full-row-rank binary generator of length $n$ and dimension $r$,
let $W(1,z)=\sum_c z^{\mathrm{wt}(c)}$. Greene's identity here takes
the denominator-free form

$$
W(1,z)=\sum_{i,j} [x^i y^j]T\,z^{n-r-j}(1-z)^{r-i}(1+z)^i .
$$

Indeed, expanding the product of $z+(1-z)\mathbf{1}_{c_e=0}$ over
coordinates gives one term for each $S$, with $2^{r-r(S)}$ words zero
on $S$. Substituting the rank expansion into the displayed identity
gives precisely this sum. The generator columns are all nonzero binary
triples in numeric order, a permutation of the Fano labels. The row
space and its orthogonal complement give

$$
W_{\rm simplex}=1+7z^4,\qquad
W_{\rm Hamming}=1+7z^3+7z^4+z^7.
$$

Python compares eight exact evaluations for degree at most seven.
C expands the linear factors and compares every coefficient to counts
from seven-bit words.

## Alternating knots

The input here includes a plane embedding and a crossing convention.
Number edges in the order given in [the matrix conventions](REPRESENTATIONS.md).
Darts $2e,2e+1$ belong to the lower and higher endpoint of edge $e$.
Use these cyclic vertex orders.

| Diagram | Vertex rotations | Writhe |
|---|---|---:|
| Trefoil | (0 2), (1 4), (3 5) | 3 |
| Figure-eight | (0 2 4), (3 1 6), (5 7) | 0 |

Dart $d$ has corners $2d,2d+1$ before and after it. Connect each after
corner to the next before corner at its vertex. At a crossing join before
to before over the after-to-after strand. Traversing the unique component,
count a positive crossing when both entering corners are on the same
dart. The sign convention fixes which trefoil is meant. In smoothing a
crossing, a present edge pairs each before corner with the opposite after
corner with weight $A$. An absent edge pairs within each dart with
weight $A^{-1}$.

The boundary of a spanning plane ribbon subgraph on edges $S$ has
$c(S)+|S|-r(S)$ circles by Euler's formula. Set $\delta=-A^2-A^{-2}$.
The bracket sums $A^{2|S|-m}\delta^{c(S)+|S|-r(S)-1}$ over states.
Collecting factors and applying the writhe correction gives

$$
V(t)=(-A^3)^{-w} A^{2r-m} T(-A^{-4},-A^4),\qquad t=A^{-4}.
$$

Python traces the actual smoothing circles, independently of the
component formula. C merges the labels of an explicit arc matching.
Both require every bracket coefficient to agree after normalization.
With unknot value 1 the answers are

$$
V_{3_1}(t)=t+t^3-t^4,\qquad
V_{4_1}(t)=t^{-2}-t^{-1}+1-t+t^2.
$$

Reflection sends $t$ to $t^{-1}$. The underlying abstract rank table
alone cannot specify crossing signs or the writhe.
