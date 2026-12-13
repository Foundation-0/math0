# Exhausting the small polynomial spectrum

Run `python3 -I -B tests/small.py`. This optional computation enumerates
the pairs $(V,\Delta)$ attainable by diagrams of knots through eight
crossings. Compare $V(t)$ and $V(t^{-1})$ as a single value. The
normalized $\Delta$ is already invariant under this reflection.

| Crossings | Indecomposable shadows | Switch assignments | Alternating pairs | New catalog pairs | Cumulative pairs | Cumulative Jones values |
| --- | --- | --- | --- | --- | --- | --- |
| 0–2 | 0 | 0 | 0 | 0 | 1 | 1 |
| 3 | 1 | 4 | 1 | 1 | 2 | 2 |
| 4 | 1 | 8 | 1 | 1 | 3 | 3 |
| 5 | 2 | 32 | 2 | 2 | 5 | 5 |
| 6 | 3 | 96 | 3 | 3 | 10 | 10 |
| 7 | 10 | 640 | 7 | 7 | 18 | 18 |
| 8 | 27 | 3456 | 18 | 21 | 44 | 43 |

## Why the search covers the spectrum

1. Number the encounters along a projection starting at one. The two
   visits to each crossing have opposite parity. Closing the two pieces
   locally at that crossing gives two closed curves on a sphere, whose
   mod-two intersection number vanishes. Hence the interval between the
   visits has even length. Enumerate all permutations matching odd to
   even encounters and keep a least representative over starting points
   and both traversal directions.
2. A proper nonempty interval containing both visits to each of its
   crossings gives a two-edge cut, including the case of a curl. The
   two connected pieces can be separated by a circle transverse to the
   cut edges. To see this, thicken one piece on the sphere and fill all
   complementary disks except the one containing the other piece. The
   resulting diagram is a connected sum of two smaller diagrams.
   At each size, include all products from every such split. Both
   normalized polynomials multiply, by gluing the distinguished state
   circles in the bracket and taking a block sum of Seifert forms.
   Include both relative mirror choices. Each product is realized by
   drawing the sum. A factor with the pair of the unknot contributes
   only a previously attained pair. The cumulative sets carry forward
   because a curl adds one crossing. No additivity assumption on minimal
   crossing number is used.
3. For the remaining matchings choose odd encounters to be underpasses.
   At each crossing the opposite half-edges are prescribed, leaving two
   cyclic orders. Enumerate every order, fixing the first by plane
   reflection. Retain exactly the spherical rotations with $n+2$ faces.
   This produces 44 shadow representatives. Check each is reduced and
   alternating in the initial assignment.
4. Switch every subset of crossings, omitting complementary choices
   related by global over-under exchange. This gives 4,236 assignments
   before any further symmetry reduction. For efficiency build a vector
   indexed by smoothing choices. Its entries are the loop factor raised
   to the number of state circles minus one. The two directions around
   each circle are cycles of the permutation that traverses one edge
   then follows the smoothing. At each crossing transform the paired
   entries $(x,y)$ into
   $(Ax+A^{-1}y,A^{-1}x+Ay)$. Applying this once for every bit gives the
   bracket for every switch pattern, since switching exchanges the two
   coefficients. Check the zero mask by the direct state sum. Use each
   assignment's own writhe and Seifert pairing.

## Consequences and limits

Each nonempty small catalog PD is matched **as a diagram** by normalizing
its Gauss visits and signs to the same choices of base point, direction,
plane reflection and global over-under exchange. The conventional names
refer to the specific inputs in `knotcert/catalog.py`. The calculation
does not infer names from a polynomial.

Each of the 35 nontrivial catalog pairs is absent at all smaller sizes,
and absent from all split products at its first size. In particular this
proves minimality for the three nonalternating eight-crossing inputs,
even when the Jones span bound alone leaves room. The remaining pairs
are the unknot and eight connected-sum values. There is exactly one
Jones collision among the 44 pairs. The knot $8_9$ has the same Jones
polynomial as $4_1\mathbin{\#}4_1$. Their Alexander spans are six and
four, respectively, which rules out isotopy.

The exhaustive statement is about polynomial values. Equal pairs alone
give no implication of isotopy. Primality and the interpretation of the
usual numbered table as a classification are separate topological facts.

## Covering all prime types by moves

Run `python3 -I -B tests/coverage.py` to check a stronger statement about
the diagrams themselves. Take a **minimal** diagram of any nontrivial prime
knot through eight crossings. A two-edge cut would yield a nontrivial
connected sum or give a smaller presentation by discarding a trivial
factor. Hence the diagram occurs among the indecomposable assignments.
The following search covers every such candidate by the listed diagrams
up to reflection and forgetting orientation. It uses no polynomial
comparison to infer an equivalence.

### Moving a bridge

Delete any consecutive nonempty run consisting entirely of overpasses,
including the other visit to each removed crossing. This leaves an open
arc. The deleted bridge has simple projection since a self-crossing would
have both kinds of visit. It can be lifted above the whole arc and
replaced by any other simple bridge there. An all-under run works the
same way below. This gives an exact test for rerouting a bridge even
when two diagrams differ in crossing number.

Encode the remaining arc by its signed Gauss word in endpoint order,
naming crossings by first occurrence. Use the status of the removed run
as the reference overpass and the first remaining crossing as the
reference sign. This permits global over-under exchange and plane
reflection. Record both directions. An equal code specifies the same
embedded arc diagram on the sphere up to these choices. Its edges
come from the visit order, including the two univalent endpoints, and
the crossing signs and overpasses determine every local rotation. The
connected rotation system determines the embedding on the sphere.
Reattaching the bridge proves equivalence. The empty arc code gives
the unknot.

### Moving a twist

A flype moves one crossing across a neighboring two-string tangle.
The checker enumerates vertex sets with exactly four outgoing edges.
Such a set and its complement are connected. Otherwise a component
would have at most two outgoing edges, excluded by indecomposability
and the even degrees. Walk the boundary of the regular neighborhood
and check all four ports occur together. Filling the other boundary
circles yields a disk.

Name the ports counterclockwise starting at the lower right, in order
$L,U,A,B$. The two right ports $U,L$ must attach to consecutive darts
in that order at an exterior crossing $X$. Neither remaining port
attaches to $X$. The enlarged piece including $X$ also has four
outgoing edges, so the same connectivity argument leaves its exterior
outside the flype disk. The two attaching edges bound the gap on the
right of the tangle. Rotate the tangle by a half-turn about its
horizontal axis, moving the twist from right to left. This is an
isotopy supported in the enlarged disk times a depth interval. The
two strands on one side untwist as the other side gains the same twist.

The half-turn exchanges over and under inside the tangle, preserving
signs because it also reflects the projection. Remove the two visits
to $X$ and insert them on the respective edges at $A,B$, inheriting
the overpass statuses from $U,L$. The two inputs on the left now cross
before entering the vertically flipped disk, preserving the original
connections. The sign of $X$ is unchanged since two of the disk's
boundary arrows enter and two leave, so the arrow products of the left
and right pairs agree. Recheck planarity and look up the transformed
diagram by its normalized Gauss data.

### Finite reduction

At each size union the assignments connected by bridge moves, mark
classes reaching a smaller diagram, and also mark classes with a checked
type I or II reduction. Join alternating diagrams related by the
verified flypes. The table gives the number of remaining classes after
each operation.

| Crossings | Bridge moves | Local reductions | Flypes |
| --- | --- | --- | --- |
| 3 | 1 | 1 | 1 |
| 4 | 1 | 1 | 1 |
| 5 | 2 | 2 | 2 |
| 6 | 3 | 3 | 3 |
| 7 | 10 | 10 | 7 |
| 8 | 32 | 30 | 21 |

The remaining classes must match the catalog representatives bijectively.
The common marker for smaller diagrams only records access to a
reduction. It asserts no equivalence among marked diagrams. Each
unmarked class contains one named input connected to its members by
explicit isotopies and the stated symmetries. A minimal prime diagram
cannot be marked. This proves coverage without assuming the polynomial
pair classifies knots, and leaves the historical naming and individual
primality of the representatives separate.
