# Certificate format

The wire format uses printable ASCII with a single space between tokens and
one terminating LF. Each record has at most $2^{20}$ bytes including LF and
65,536 tokens. Integers have no leading zeros, leading plus or negative zero.
A nonintegral rational is `numerator/denominator` in lowest terms, with
denominator greater than 1. Each component has absolute value at most
$2^{127}-1$. The index of the first vertex, row, column, term or line is zero.
All matrices are row-major. In the grammar below, square brackets with a
superscript count denoted by `^` repeat a block. Vertical bars separate alternatives.

The first line of each grammar gives the instance consumed by `cert.py prove`.
The subsequent lines show the proof suffix appended on the **same** wire line.

## Directed graph

```text
GRAPH mode n m [i j weight]^m
MEAN value CYCLE length [vertex]^length POT [x]^n
CRITICAL k [i j]^k PERIOD g
DIVERGES | STAR [entry]^(n*n)
```

* `mode` is `max` or `min`. Use $1\le n\le64$. List up to $n^2$ distinct
  arcs in lexicographic order. Omitted arcs have weight $-\infty$ or
  $+\infty$ respectively. The first index is the tail.
* Give a simple cycle without repeating its starting vertex. Its closing arc
  returns to the first vertex. For `max` the potentials obey
  $w_{ij}+x_j\le\lambda+x_i$. Reverse the inequality for `min`. Weights,
  potentials, means and finite distances all use the input sign convention.
* `CRITICAL` lists precisely the arcs on extremal cycles in lexicographic
  order. The period is the lcm of the gcds of cycle lengths in the cyclic
  critical components.
* In an acyclic graph the mean token is `X`, the cycle is empty, and
  `POT` gives integer ranks in $[0,n-1]$ strictly increasing on arcs.
  Both the critical count and the period are zero.
* `STAR` includes the empty paths. `X` denotes an unreachable pair. A positive
  maximum mean or negative minimum mean instead requires `DIVERGES`. The
  displayed cycle refutes a finite closure, even if some pairs remain bounded.

## Tropical determinant

```text
ASSIGN n [M]^(n*n)
BEST value [column]^n [u]^n [v]^n
SINGLE | TIE [other_column]^n | GAP delta [other_column]^n [BAN bound [u']^n [v']^n]^n
```

For $1\le n\le32$, give a finite rational matrix. Both column lists must be
permutations. The first attains the displayed value. The prices satisfy
$u_i+v_j\ge M_{ij}$ with equality on every selected entry. Each stated dual
value equals its row and column price sum.

`SINGLE` applies only at order 1. `TIE` requires a distinct optimal permutation.
For `GAP` the distinct permutation must attain `value` minus the strictly
positive `delta`. In block $i$ of `BAN`, only entry $(i,\sigma(i))$ is exempt
from the price inequality. That block's price sum must be at most the rival's
score. All rivals avoid at least one chosen entry.

## Marked Newton subdivision

```text
NEWTON d m [[exponent]^d height]^m
CELLS k [mask [coordinate]^d volume]^k
DUAL e [i j]^e
```

Use $d=2$ or $3$ and $d+1\le m\le20$. Distinct exponent tuples in
$\{0,\ldots,10^6\}^d$ must affinely span the ambient space. Heights are
rational. Each cell is a maximal projected upper face. At its dual vertex
$x$, bit $i$ of `mask` is set exactly when $c_i+\langle\alpha_i,x\rangle$
is maximal. Include every marked point, even those interior to a face.
The set bits must have full affine rank. List cells by increasing mask.

For $d+1$ marked terms, `volume` is the absolute determinant of the
exponent differences, equal to $d!$ times Euclidean volume. With more marks
the token is the sentinel 0. Such a cell can still have a simplex as its
convex hull. `DUAL` lists all bounded edges between cell indices $i<j$ in
lexicographic order. Their common marked exponents have affine rank $d-1$.

For two planar supports append a third exponent 0 to the first color
and 1 to the second. The middle slice of the Cayley subdivision, scaled
by 2 in the original coordinates, gives the mixed subdivision. Read the
two summands directly from each certified mask.

## Planar ReLU sum

```text
RELU n [a b c w]^n
F f [A B C]^f G g [A B C]^g
LINES l [a' b' c' jump]^l
REGIONS t [mask x y A B C]^t
```

Each of $1\le n\le10$ units contributes $w\max(0,ax+by+c)$.
Each triple in `F` and `G` represents $Ax+By+C$. For `F` select positive
weights and for `G` select negative ones. Include all subset sums of
$|w|(a,b,c)$ for the corresponding selection in increasing subset mask
order. Bit zero selects the first included unit. Keep the empty sum,
duplicates and dominated forms. Each header gives the number of forms.
The output is the maximum in `F` minus the maximum in `G`.

For each nonconstant affine input, divide $(a,b,c)$ by its first nonzero
linear coefficient $p$. Group identical triples in first-occurrence order
and add their contributions $w|p|$. Keep exactly the groups with nonzero
total jump. Bit $i$ in a region mask marks the positive side of the
$i$th retained line. Each witness $(x,y)$ must be strictly off every such
line. The attached affine formula is checked on the entire chamber via
its active units. When a witness lies on a canceled line, take the signs
at the formal perturbation $(x+\epsilon,y+\epsilon^2)$ for positive
infinitesimal $\epsilon$. The effective signs stay fixed.

List one representative per maximal connected open affine region, by
increasing mask. An independently computed arrangement count must equal
the number of distinct, realizable masks supplied.
