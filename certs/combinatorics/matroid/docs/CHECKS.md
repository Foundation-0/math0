# Input and verification

Both commands accept the same three modes. The default `certify` computes
the catalogue, writing exact ASCII records to standard output. Use the
output only after a zero exit status. `verify` reconstructs the catalogue
and checks each byte from standard input including the final newline
and end of file. On success it prints `ACCEPT`. No stored example or
digest is consulted by either computation.

## Checking other instances

`check` takes independent claims on standard input, one per line. It
prints `ACCEPT` or `REJECT` for each, returning 1 if any failed. The empty
batch succeeds. Use single ASCII spaces, a final LF on each line and
at most 131072 bytes per line including LF. Use up to seven decimal
digits per integer, a minus sign only for negative numbers and no
leading zeros except the number 0.

Number the elements from zero. A subset is the sum of its element bits
$2^i$. In the grammar below, R means the entire list of $2^n$ ranks in
order of increasing mask. Dimensions satisfy $0\le n\le14$ except where
specified. Every claim containing R includes the full rank axiom check.

| Record | Meaning |
|---|---|
| rank n R | A normalized integer matroid rank table |
| matrix n R p h entries | Column ranks equal R on every subset. Field p is 2, 3, 5, 7 or 0 for rational arithmetic |
| minor n R C D S | Contract mask C, delete disjoint mask D. S is the entire smaller table after relabeling survivors in increasing order |
| tutte n R t triples | Exactly t nonzero terms. Each triple gives x exponent, y exponent, positive coefficient. Sort lexicographically by the exponent pair |
| tu h n entries | All square minors have determinant in $\{-1,0,1\}$ and every Eulerian square passes Camion's test |
| hinge coordinates | Exactly 24 entries in $\{-1,0,1\}$ in vertex order. The fixed double banana must attain bar rank 17 with seven independent kernel motions |

Matrix records and TU records take $1\le h\le5$ rows and $1\le n\le10$
columns in row-major order. Matrix entries have absolute value at most
64. TU signings use only zero and signed units. A rational matrix can
be supplied after clearing denominators by nonzero row scalings when
the resulting entries fit the bounds.

For example the first two claims below check the triangle. The third
contracts element zero, leaving a parallel pair. The last verifies
the triangle polynomial $x^2+x+y$.

~~~text
rank 3 0 1 1 2 1 2 2 2
matrix 3 0 1 1 2 1 2 2 2 2 2 1 0 1 0 1 1
minor 3 0 1 1 2 1 2 2 2 1 0 0 1 1 1
tutte 3 0 1 1 2 1 2 2 2 3 0 1 1 1 0 1 2 0 1
~~~

The claims are mathematical assertions about supplied data. For example,
rejecting a proposed matrix says nothing about the existence of a
different representation. The general rank check uses the equivalent
local squares proved in [the analysis](../WHY_ANALYSIS.md). The fixed
catalogue additionally checks basis and circuit families directly.

## Catalogue records

Every line starts with a unique key. Each remaining token is an integer.
Detail on fields and minors is in [Representations](REPRESENTATIONS.md).
The [rigidity](RIGIDITY.md) and [polynomial](TUTTE.md) notes give conventions
for placements, edge order, plane diagrams and normalization.

| Key or prefix | Contents |
|---|---|
| matroid | Element count, full rank, bases, circuits |
| rank | R |
| fields | Five existence bits in order 2, 3, 5, 7, rational |
| matrix, control.Vamos.Q | Height, width and row-major entries |
| tu | Nonempty square count, counts at −1, 0 and +1, Eulerian count |
| u24 | C, D and the 16 ranks of the minor |
| conflict | Two deletion masks retaining Fano and non-Fano, respectively |
| fano | Exceptional determinant modulo two and over the integers |
| pappus | Number of normalized pairs tried over fields of orders 2, 3, 5 followed by the two successful parameters |
| ingleton | Four masks, five left and five right ranks, both sums |
| rig | Framework inputs, count tests and determinantal witnesses |
| tutte | t followed by exponent and coefficient triples as above |
| values | $T(1,1),T(2,0),T(0,2),T(2,2)$ |
| graph | Vertices, edges, trees and acyclic orientations |
| chromatic, flow, weight | Coefficients from the constant term up, including zeros |
| relax | Changed mask, old and new ranks, old and new basis counts |
| jones | Writhe, term count and ordered exponent-coefficient pairs |

## Failure experiments

**Operator omissions.** On seven elements choose a pair $i,j$ and a
conditioning size $k\in\{0,\ldots,5\}$. Remove the local submodular test
for this pair at this size. There are $21\cdot6=126$ different omissions.
The test edits the actual Python source in memory. For C it extracts
the production rank loop and compiles a test-only conditional omission
with the pair and size as selectors, once for each build mode. The
production checkers have no mutation switch.

Start with uniform rank $k+1$, pick a $k$-set $S$ disjoint from the pair,
and lower only the ranks of $S+i$ and $S+j$ by one. All increments remain
zero or one. Only the square based at $S$ with these two sides has both
left ranks reduced. All other squares with a reduced left rank originally
had slack one. Every counterexample must be accepted by exactly its own
faulty checker, rejected by all other faulty checkers and rejected by the
unmodified one. Each build verifies the full response matrix, including
eight valid uniform controls. All 126 omissions are killed.

**Input changes.** A separate batch uses the ordinary public parsers.
Each of the following 339 distinct, well-formed false claims must be
rejected by all three isolated Python modes and both C builds.

| Changes | Count |
|---|---:|
| The single-square failures above | 126 |
| Replace a non-coloop column by zero or a parallel copy, keeping full rank | 114 |
| Flip one sign on a cycle in a proposed TU signing | 33 |
| Change a claimed minor to a different valid rank-two matroid | 8 |
| Alter a polynomial, including coefficient transfers that preserve basis count | 34 |
| Change the hinge points or flatten a lobe | 24 |

The suite also requires 115 distinct positive controls and separately
checks 22 malformed or out-of-domain inputs. These counts describe
specific fault families. They do not measure coverage of every possible
software defect.

## Limits and resources

The rank array and exponential searches are intentional for these
finite sizes. C uses integer expansion of determinants bounded by
$5!\,64^5$ on the matrix input domain. All Tutte coefficients are at
most the number of bases, bounded by $2^{14}$, and the general input
only uses evaluation points $(1,1),(2,2)$. The rigidity code checks
Hadamard bounds before arithmetic. The independent implementation uses
unbounded integers and rational elimination. No floating-point tolerance
enters a claim.

The replay test creates three fresh directories with only the executables
and package, launches from an empty working directory and compares output
to the example outside the directory. It exercises changed, shortened
and extended streams. Timings from the benchmark include process startup
and output capture. They use monotonic integer nanoseconds and report the
median of five fresh processes per engine. The memory figure uses Linux
child high-water RSS in KiB.
