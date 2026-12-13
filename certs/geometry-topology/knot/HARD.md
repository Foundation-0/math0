# Locked unknot diagrams

A diagram here is **locked** if it admits no decreasing move of type I or II
and no move of type III, even when the outer region is eligible. This is
stronger than simply having no immediate crossing reduction. The criterion
excludes every first step of a non-increasing simplification on the sphere.
Plane isotopy, changing a base point and moving the point at infinity leave
the face tests unchanged.

## Explicit certificates

The main corpus includes three nine-crossing and thirteen ten-crossing
diagrams. For each one, the first move increases the crossing count by
two. Every later step preserves or decreases it. The sixteen paths contain
16 inverse type II moves, 63 type I reductions, 63 type II reductions and
135 type III slides. No step exceeds twelve crossings.

Each word records a single traversal. The absolute value of a visit
identifies a crossing. A positive visit passes over and a negative one
passes under. A separate sign vector specifies the rotation system.
The edge after visit number \(i\) receives label \(i\), starting at one.
Crossing identities persist through moves.

Both checkers enumerate face boundaries from the crossing rotations and
edge pairings, testing the sphere condition at each nonempty step. A
local move uses a simple disk face with distinct vertices.

* A monogon can be removed.
* A bigon can be removed when one bounding arc passes over at both ends
  and the other passes under at both ends. Its two signs are opposite.
* A triangle permits a slide exactly when its three arcs can be ordered
  by height. There must be one over-over, one under-under and one mixed
  arc. A slide interchanges consecutive visits on each of these three
  arcs while preserving signs.

For a reduction, erase the visits of the removed crossings. To validate
an increase, perform the reverse reduction on the proposed larger diagram
and check that it gives the previous word. For all these operations the
exterior connections and rotations remain fixed. The empty word at the
end stands for a single circle. These paths establish triviality directly,
without assuming the Jones polynomial detects the unknot.

The data in `knotcert/hard.py` start with the enlarged word. Removing its
two highest labels recovers the locked diagram. Each following tuple names
a face by crossing labels. In the C input, five integers encode the two
zero-based offsets **in the enlarged word**, first inserted crossing sign,
whether the first inserted strand passes over, and whether the other
strand visits the crossings in reverse order. The remaining integers
encode the face sets with bit \(i-1\) for crossing \(i\).

## Least possible peak at nine and ten crossings

Run `python3 -I -B tests/peak.py` for a second set of paths. Starting
from each of the sixteen locked PDs, this search inserts one kink, then
uses only slides and reductions. It recovers each path and replays the
moves before printing it. The first integer after the name is the peak.
For a starting diagram with \(n\) crossings the peak is exactly \(n+1\),
optimal by the initial lock. The next tuple specifies the zero-based
insertion offset in the Gauss word returned by `inspect`, the signed first
visit of the kink (followed by its negative), and its crossing sign.
Subsequent tuples name faces as above. This extra search runs in Python.

## Independent census

Run `python3 -I -B tests/census.py` for nine and ten crossings or append
`--eleven` for the longer enumeration. The census starts from all closed
single-component projections at the requested sizes. Composite projections
are allowed. Its comparison forgets crossing names, choice of base point,
direction of traversal, reflection of the plane and global over-under
exchange.

1. In a planar Gauss word, the visits to a crossing have opposite parity.
   To see this, join the two subarcs separately at that crossing. The
   resulting closed curves have even intersection number modulo two.
   Every other crossing contributes either a pair of visits inside a
   subarc or one intersection. Enumerate all even-to-odd matchings,
   pruning adjacent pairs (monogons) and taking a lexicographically
   minimal cyclic gap sequence over starts and directions.
2. For two noninterlaced chords, take their disjoint subarcs and close
   each locally. They meet precisely at common interlacers, again an
   even number. This necessary parity check only prunes the search.
3. Make even-indexed visits over, indexing from zero. Enumerate all
   crossing rotations fixing one sign by plane reflection, keeping
   exactly those with \(n+2\) faces. Start from this alternating assignment
   and switch arbitrary crossings, also negating each switched sign.
   On a simple bigon or triangle every vertex must have the same switch
   bit to prevent a move. Equality constraints therefore reduce to groups
   of bits. Fix one group by global mirror symmetry.
4. Discard candidates whose absolute Fox cofactor differs from one or
   whose normalized Jones polynomial differs from one. These are necessary
   conditions. Compare the surviving classes as signed Gauss words with
   the full set of checked reduction paths. The set equality establishes
   both coverage and triviality at the enumerated sizes.

| Crossings | Gap representatives | Planar rotations | Unit determinant before deduplication | Locked unknot classes |
|---|---:|---:|---:|---:|
| 9 | 1,435 | 229 | 6 | 3 |
| 10 | 11,612 | 898 | 17 | 13 |
| 11 | 114,099 | 4,104 | 101 | 66 |

For a separate C replay run `make` followed by
`build/knot_cert --eleven tests/hard11.txt`. The C checker validates the
individual paths and tests the normalized Jones polynomial at each stage.
Python supplies the exhaustive comparison against all candidate classes.
The 66 additional paths contain 72 inverse type II moves, 310 type I
reductions, 280 type II reductions and 648 type III slides. They reach a
maximum of thirteen crossings.

The eleven-crossing paths in `tests/hard11.txt` start with 22
signed visits, then eleven crossing signs and a sequence of comma-separated
tuples. Tuples of length one through three are face sets. A five-entry
tuple specifies a type II increase using the two insertion offsets
**before** insertion, first crossing sign, over flag and reverse flag.
New crossings receive the next two unused labels. Six paths use a second
increase. Their witnesses bound the height of a simplification without
claiming optimality.

## Scope of historical names

The census covers any locked nine-, ten- or eleven-crossing presentation
under the stated equivalences. This includes a Culprit or Goeritz drawing
if it meets these hypotheses. No specific row is attributed to a
historical drawing without a matching source code or diagram. There is
no identification of Ochiai's example here. Diagrams with type III moves
that eventually force an increase are outside this local criterion.
