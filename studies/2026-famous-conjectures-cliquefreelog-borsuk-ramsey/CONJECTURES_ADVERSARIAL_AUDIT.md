# Adversarial review of three proposed proofs

**One complete Lean target. Two open targets.** The graph theorem
`OAI.CliqueFreeLog.logarithmic_independence_bound` passes the exact
signature check. It has no extra hypotheses. The three written
arguments survived review. The Borsuk argument still needs
`LabelRigidity`, shown below to be equivalent to the no-cover
conclusion. The general Euclidean reverse implication still needs
a construction of `BalancedRows` from the field criterion. The audit
probes below show that this input is equivalent to `TwoScales` under
the original hypotheses.
These two gaps prevent an unconditional three-target lock and seal.

## Scope and source checks

I inspected the nine challenge files in the upstream challenge repository at revision
`a2bbc6fd79ca59f967fa6599169d1e688ca75185`. Paths in the following table
are relative to `lean/ComparatorChallenges/`. The independent script
fingerprints all nine original statements if the reference directory exists.
It compares the three definition blocks with the local Lean sources,
the three quoted signatures with the report and the proved graph
header with the original. This includes the universe of the graph
vertices and the placement of its type quantifier.
The source review considered earlier proof material before the originality
constraint was clarified. The verifier below is new code, with no imports or
calls to the other checker.

| Source | Adversarial test |
| --- | --- |
| BorsukNine.lean 7-29 | The matrix space uses the Euclidean norm on 16 entries. All ten pieces must lie in the projector set. Empty and nonclosed pieces are allowed. |
| BallPacking.lean 20-38 | The reverse direction would require embeddings on open neighborhoods, with disjoint closed images. |
| BallPackingNecessity.lean 21-40 | At dimension three, target capacity one and two capacities of one half, the sum of cubes is one fourth. The strict pair inequality fails. Volume alone cannot close this implication. |
| CycleCliqueRamsey.lean 12-26 | The exceptional pair of threes gives six. Substituting into the generic expression gives five. The threshold uses an infimum and the graph containment need not be induced. |
| CliqueFreeLog.lean 7-16 | Choose the positive constant after the forbidden size and before the graph. Retain average degree exactly two. The empty type has average zero. |
| EuclideanRamsey.lean 9-45 | A single dimension must work for every coloring with the given palette. Tensor evaluation vanishes before multiplication. The spatial block is constrained after multiplication. |
| ErdosReciprocal.lean 7-31 | The inverse at zero is zero. Divergence is required for the same set for which all lengths are concluded, with positive step. |
| HadwigerCounterexample.lean 38-52 | A single small example cannot handle arbitrary lower bounds on order. Both named conclusions matter. |
| ListHadwiger.lean 7-30 | The constant is uniform over nonempty finite graphs. The list definition quantifies over color types and lists. |

For the exceptional cycle case I enumerated all two-colorings of the edges
at each order from zero through six. A copy of the cycle of length three
is exactly a triangle. The numbers avoiding both monochromatic triangles
are 1, 1, 2, 6, 18, 12 and 0. This checks the least order, including zero,
and excludes the generic value five. It gives no bound for larger cycles.
The capacity example also passed exact rational checks.

## Projectors and the finite obstruction

For a nonzero integral vector x, the test uses the exact matrix xx^T/(x^T x).
It checks symmetry and trace one, then computes each squared distance entry
by entry. With unit representatives u,v, the answer is 2 minus twice the
square of their scalar product. This also covers opposite vectors and
orthogonal lines. Boundedness follows from compactness and containment.
It must precede the use of real diameter as an upper bound on distances.
A maximum of ten diameters strictly below the threshold gives a positive
uniform gap. A merely nonzero scalar product for each pair would not
supply that uniform gap.

The formal enlargement uses the sharp radius for the triangle inequality.
In units of the target diameter this radius is (1-d)/2. At a positive
weight the distance to the piece is strictly below the radius. For a
nonempty piece, this gives an actual point at strictly smaller distance,
even if the infimum is unattained. The two strict inequalities imply
distance less than one. An empty piece is assigned identically zero.
At the limiting radius a closed inequality would give only distance at
most one. I checked all 32 values d = k/32 for k from 0 through 31.
Adding 1/128 to the radius gives a triangle upper bound of 65/64.
The written choice of a quarter of the gap also works for closed bounds.

The following finite claim is conditional on support properties. Suppose
there is a nonempty family of four-element facets on ten labels. All
three-element faces of facets are triangles. Each triangle lies in at
least two facets. On the six labels outside each facet, exactly one
triple in each complementary pair is a triangle and each pair of labels
occurs twice.

* The link at label zero on a six-set has degree two at all five vertices.
  Choose five edges among the ten possible edges. Complements force every
  triangle missing zero. The 12 resulting systems pass all 15 pair counts
  and are distinct even on restriction to any fixed five labels.
  A second enumeration allows neither triple of a complementary pair
  to be present. The fifteen counts fit in base eight, since at most four
  triples contain a given pair. Of all 59,049 choices only twelve have
  counts at least two everywhere. Every count in these twelve is two.
* In the direct search a row selects a facet and one of these 12 systems.
  This requires its four faces and ten further triangles and forbids the
  ten opposite triples. There are 210 times 12 rows. Distinct choices on
  one facet conflict. After selecting a row, delete it and every row that
  contradicts a required or forbidden triple. For an unsatisfied triangle,
  every completion contains another owner among the remaining rows.
  Branch on the first such owner, excluding earlier alternatives. A count
  below the deficit proves impossibility even if some candidates share
  their facet. Each step removes a row. Relabel any initial facet to
  0,1,2,3 and test all 12 choices. No branch completes.
* An independent count tests the shorter argument. For each of the four
  labels v of a fixed facet choose a replacement p(v) giving a second facet
  on the opposite face. Exchanging v and p(v) identifies the two systems
  by agreement on their five common labels. A triangle in the original
  complementary six-set cannot extend within that six-set, since no
  four-set there has all four triples. If it extends by v and misses p(v),
  the three other faces pull back to the other three triples of its union
  with p(v), again impossible. Each triangle must therefore contain at
  least two partner occurrences. At an unused label the five incident
  triangles require ten hits and get exactly eight. Repetitions count
  separately. Weighting the 126 multiplicity profiles by ordered
  preimages gives minimum load zero in 6,912 cases and one in 8,640.

The search and the count are proofs of a finite impossibility under the
listed assumptions. The passage from a cover to these assumptions is a
separate mathematical obligation.

The formal version in `BorsukPartners.lean` starts from lower bounds on
incidence. The family must be nonempty, every facet must have size four,
and every triangular face must have two extensions. Every pair outside
a facet needs two distinct outside triangles containing it. No three
facets may cover all ten labels. On a complement, two opposite triangles
would cover the labels together with the original facet, using the two
facets witnessing those triangles. Pair incidence now forces equality by
the count above. Moreover, two disjoint facets leave two labels which
must occur together in a third facet. Thus all facets meet. An extension
of a complementary triangle meets the original facet only at its extending
label. Its intersection with the replacement facet must then contain the
replacement. This gives the same partner count without transporting the
link. The last input about three facets is proved for realized supports
using a linear map from four dimensions to three, whose kernel contains
a nonzero vector even for dependent witnesses.

## Graph proof

I checked the argument in [the graph proof](CLIQUE_FREE_LOG_PROOF.md).
The following are the points where changes in a sign, mass or quantifier
would affect the conclusion.

1. Coordinate clipping is valid one coordinate at a time, with all other
   weights nonnegative. At a maximizer the coordinate optimum is strictly
   positive, including at isolated vertices. The identity (2) retains the
   signed quadratic term. The special value zero for the optimum of the
   empty graph refers to zero vertices. An edgeless graph on n vertices
   has optimum n.
2. In the sparse subset recursion one cannot take r steps. The
   successively chosen vertices are mutually adjacent. The terminal
   mass estimate still allows the weaker factor exp(-4rx). The sets
   in the perturbation are disjoint after subtracting the sparse set
   from the target, even if the original two sets overlap.
3. The cross bound passes to projections because arcs project
   injectively and projected sets have no greater mass. On the
   original simple graph ordered edge and triangle counts are twice
   and six times the corresponding unordered counts. These factors
   apply throughout the actual construction, since splitting never
   creates loops. The auxiliary relations under `Good` need only
   symmetry when working directly with ordered counts.
4. Each late cut uses the original degrees inside the neighborhood.
   The residual singleton test is strict, as equality would give
   a permissible group. The seed has volume greater than 1/x^3.
   At most 1/x^8 can leak out of the next set. At x at least 128,
   growth over at least x^3 steps exceeds the allowed cap. The
   coefficient check in the dyadic induction below includes both
   the terminal bound and a strictly positive divisor x-6.
5. The deletion cost uses the original maximizing weights before any
   reoptimization. An edge contributes at both endpoints and at every
   common neighbor. For the weighted diamond with shared endpoints of
   weights 1 and 2, the four costs are 33, 33, 17, 21. Their weighted
   sum is 234, with summands 30, 46, 116, 42 in the expanded identity.
   These test weights need not be maximizing weights.
6. The fixed degree bound survives induction. Substitution of 2d for
   that bound together with the retained half of the vertices explains
   the denominator 32D. The constant is positive and depends only on r.
   The four-cycle passes at d = 2. Replacing the weak inequality with a
   strict one would lose this graph.

In the formal reduction the induction parameter is the independence
number. Removing the closed neighborhood decreases it by at least one
since its center can be inserted into every surviving independent set.
I checked this for every center in all 1,099 graphs. The induction
hypothesis applies to arbitrary weights in the cube, which is necessary
because the restricted maximizing weights need not maximize on the
smaller graph. A cube maximizer exists by continuity, and the clipping
argument in the written proof makes each such maximizer global on
nonnegative weights. The separate `PruningEstimate` hypothesis requires
the bound at some center for every cube maximizer. The two formal cut
inequalities alone do not establish it.

The stationarity module reduces this hypothesis further. It uses the
strict logarithm inequality for the positive coordinate case and evaluates
the zero case separately. The optimum update stays in the cube since the
neighborhood mass is nonnegative. Updating each coordinate above one
proves global maximality. The variation formula splits off zero trial
coordinates. Its nonnegativity uses the separate nonnegative trial premise.
For a deletion, the remaining potential agrees with that of the original
graph with zeros at deleted vertices, including all incident edge terms.
The weighted sum of directed edges in the neighborhoods is six times the
triangle mass. The right side of `TriangleEstimate` is three times B times
twice the edge mass. Thus the hypothesis is precisely T at most B times M.
The resulting pruning constant is 3 + 3B/2. A weighted average supplies a
vertex because the graph is nonempty and every maximizing weight is
strictly positive.

I checked the algebra of the variation identity on all 1,099 graphs by
clearing denominators and using oriented adjacency sums. The log ratios
are formal rational inputs here. This tests their coefficients and the
sign of the quadratic remainder. A separate test of 256 perturbations of
the diamond includes deletions of all subsets and trial weights above
one. Neither test assumes a rational vector solves the stationary equations.

I tested the degree cutoff on stars with one extra leaf edge, of orders
five through 39. The average is exactly two. At order five the center
has degree four and is retained. Thereafter it is removed. The disjoint
union of a complete bipartite graph with parts of size k and 2k+1 isolates
retains just the isolates. Here the average is 2k^2 / (4k+1). It reaches the permitted
range starting at k = 5. I checked k from 5 through 14. Replacing twice
the mean by the mean fails for a clique of order four with two isolates,
which has average two and can be used at forbidden size five.

### Direct splitting checks

The direct formal proof uses its own constants. The argument in
`CliquePerturb.lean` chooses C = 4r + 10. Its sparse subset recursion
takes fewer than r steps. Using the weaker bound for r steps gives
a lower mass bound exp(-(4r+2)x) and hence
log(1+k) at most (4r+6)x. The loss from removing the overlap with the
target set is at most one per unit mass. After raising the sparse set
and erasing the disjoint remainder, the strict cost contradiction
reduces to (4x-1)L^3 > L + L^2 for L = exp(x) > 1 and x at least one.
The maximizing hypothesis is essential. On the complete tripartite
graph with equal parts of size n and all weights one, the ratio of
triangle mass to edge mass is n/3 despite exclusion of a four-clique.

`CliqueGrowth.lean` handles a neighborhood of mass s at most 1/x by
the direct bound s^2 at most s/x. Otherwise, applying the cross
estimate to the exceptional set of mass b first gives
b x^10 at most C(9x^4)s + exp(-9x^4). Since C x^4 s is at least
one, b x^2 is at most 10 C s. A second application gives a bound
of (100 C^2 + 1)s/x, including its additive error. The incidence
exchange uses symmetry to put the bound at the correct endpoint.
There is no preliminary deletion. In `CliqueGroups.lean` the volume
at a neighbor z is its weight times the larger of its original
weighted degree in the neighborhood and 1/x. This still gives the
final cap exp(x) x^10. At termination each vertex left over forms
a singleton class. Such a vertex must be exceptional by the volume
growth contradiction. Each removed group's cut is charged in both
orientations. These charges use the original degrees, even late in
the recursion. Every class is within the mass cap since every
neighbor is in its own assigned set.

The separate graph test enumerates all 1,099 simple graphs again. At
center i, give neighbor j the class (i+1)j modulo three. Use weights
(i+1)/(n+1), clearing the common denominator in each homogeneous identity.
For every ordered arc, construct its two endpoints upstairs from their
respective classes. Check that projection of arcs is a bijection, the
lift is symmetric and each neighborhood projects injectively to a
single class. Recount the directed triangles on the lifted graph by
intersecting the two rows at each arc. Compare this count with the
weight of the old triples whose two neighbors agree at every center.
I also tested every symmetric relation on zero through three vertices,
including loops, since symmetry alone does not exclude them.

At each center the local loss counts ordered triples separated at
that center. A failed triple is charged at least once and at most
three times by cyclic rotation. If L is the total weighted local loss
and t and t' are the old and new directed triangle masses, this gives
L at most t minus t', and t minus t' at most 3L. For the diamond of
weights 1, 2, 3, 4, split only center zero, into classes {1,2} and {3}.
The edge mass remains 23. Just the triangle of weight eight disappears,
giving t = 84, t' = 36 and L = 16. The coefficient three is sharp.
The tests reject both a coefficient of two and a duplicate lift of
an arc. On the unit-weight complete graph of order four I checked all
625 choices of the five partitions at each of four centers. The
possible surviving directed counts are 0, 6, 12 and 24. Three surviving
unordered triangles would force the fourth by transitivity of the
partitions at the vertices they share.

To test the seed estimate for the direct cuts, take adjacent neighbors
v and z with weights 1/x^4 and 1/x^2 + 1/x^8 at x = 128, 130 and 256.
The cut out of the singleton v exceeds its volume divided by x, and
the volume of its neighbors exceeds 1/x^3. Removing the excess makes
the singleton cut eligible at equality. Omitting the floor of 1/x on
the weighted degrees breaks the seed inequality. This example tests
the singleton step alone, without assuming expansion of every subset.

In the direct argument use ordered triangle and edge masses F and E.
Let A = 9 + 300C^2. The two orientations of each group cut and three
centers per triangle give the bound (6F + AE)/x on the loss, since
3(2 + 100C^2 + 1) = A. This argument works with all edge masses
nonnegative, including zero. To see the uniformity of the resulting
constant, put H = 2(exp(128) + A) and b(x) = H - (6H + A)/x.
At scale 128, b(128) dominates exp(128). For x at least 256,

    (x-6)b(x) - x b(x/2) - A = 6(6H + A)/x.

This pays for the loss and permits the induction over different finite
vertex types at different stages. I tested the coefficients of exp(128)
and A separately for twelve dyadic scales. I also checked the identity
for x in {128, 130, 256}, r from 4 through 11 and formal ceiling
values 1, 25/3 and 10^12. These substitutions test the polynomial
identity only. Reducing the slope coefficient
from six to five fails. The induction length can depend on the original
graph. Its ceiling H, and hence the triangle constant H/3, cannot depend
on that length.

## Euclidean classification

I checked both directions in [the classification proof](EUCLIDEAN_RAMSEY_PROOF.md).

* For necessity the coordinate projections onto an F-basis of the reals
  must act on the products of basis elements in the multiplied block.
  Projecting both factors separately need not preserve those products.
  The rational separating functional needs no continuity. Polarization
  and full affine span give an isometry on all the original directions.
  The absolute error from the half-open color bins is strictly less than
  one, incompatible with the odd residue. The same palette works in
  every dimension.
* The intersection of the coset kernels is imposed before clearing
  denominators. The graded submodule is stable under multiplication by
  the graded ring because the diagonal copy of the quotient is a
  submodule. A degree bound b followed by degree b+3 suffices. This
  leaves all moments through order two intact. The factor one half in
  the logarithmic quadratic is required by the exponential expansion.
* In the smoothing step the quadratic form is positive definite on the
  image of the transpose of U. The large complementary diagonal block
  makes the Schur complement positive. Both terms in the derivative
  identity follow from twice the derivative of the fifth-power profile
  being the negative fourth-power profile. There is no boundary term.
  Uniform third derivative control gives the scaled error of order 1/n.
  Rational approximation changes the smoothing input before convolution.
  This preserves all coset cancellations. The strict trace bound allows
  the same positive completion on both sides.
* Products of arbitrary right fractions would require justification. The
  proof uses two specific operations. A one-coordinate correction can be
  conjugated through the denominator without increasing its cost.
  A correction on a pair uses a denominator made trivial on that pair.
  The projection is a group because both orders of a pair are available
  at a strictly positive distance. The derived-subgroup induction starts
  at depth zero for two labels. On a permutation orbit the cost factor
  per repetition is at most (h-1)/h for h greater than one. A singleton
  orbit already has zero difference. Common right factors cancel.
* Path weights multiply squared distances. Marking all switch points
  before finding the word line allows the actual number of variable
  positions to be used, including one. The prefix pigeonhole argument
  colors a prefix by the entire vector over suffixes. The suffix step
  therefore preserves the first toggle at every setting.
* The ultrafilter product uses continuity of right translations. Minimal
  compact left ideals give left inverses in the corner monoid, hence a
  group. Common columns require one simultaneous choice from a finite
  intersection. This keeps every row length aligned. Compactness at the
  end uses only finitely many copies at a time and supplies a positive
  dimension uniform over all colorings.
* In the two real embeddings of the quadratic field, the tensor channels
  send the right square root to opposite signs. Their joint map is
  injective. Moving a square root to the wrong factor can leave the
  multiplication channel unchanged while spoiling the other. For the
  rational line, a monic quadratic fits the endpoints but cannot vanish
  at the midpoint as well.

For a direct test of descent, first use the rational coefficient of a
product in the field generated by the square root of two. Half the
tensor square of this root has multiplied coefficient one. Projecting the
factors separately gives zero. Next take this quadratic field as K and
extend it by u with square three. For x = a + bu and y = c + du, the
bilinear descent map gives a ⊗ c + 3(b ⊗ d).
Its multiplication is ac + 3bd. I tested all 4,096 combinations of
four coefficients and two K-scalars from a four-element sample, checking
the left and right scalar actions in both tensor channels.

The signed lattice test assigns mass 1/32 to (0,4) and (0,-4), and
mass -1/32 to (4,0) and (-4,0). The two endpoint evaluations have zero
signed histograms. The second moment is diagonal with entries -1 and 1.
Convolution with three weighted translations preserves both cancellations
and scales the second moment by the total translating mass. Corrupting
either the mass at zero or the predicted scaling fails its own check.

In dimension one the three weights b-c, c-a and a-b have zero total
and zero first moment at a,b,c. The second moment is
(a-b)(b-c)(a-c). This excludes a common monic quadratic on distinct
nodes. For the coloring obstruction, divide each weighted squared norm
by this nonzero product, obtaining a sum of one on congruent copies and
zero at a common reference point. Equal bins for all three corresponding
residues would force their difference sum modulo two to lie within 6/7
of zero. I tested all 990 ordered triples of distinct nodes from the
eleven multiples of 1/3 from -5/3 to 5/3, using a translated embedding
with unit direction (3/5,4/5,0). Repeated nodes are rejected. A separate
plane check uses two perpendicular rational unit columns in three-space
and verifies all distances, their Gram matrix and an affine dependence.

I checked the group calculations with reduced words on distinct formal
generators. In the single-coordinate correction the numerator must use
the conjugate by the inverse denominator, and the combined denominator
is v followed by b. In the two-coordinate correction the extension
trivializes the denominator on the support. Outside the support the
correction is trivial, but the two denominator factors need not commute.
Reversing either denominator, dropping the conjugation or allowing a
noncommuting tail on the support fails the corresponding word identity.

## From covers to incidence

I checked [the projector proof](BORSUK_NINE_PROOF.md) separately from the
finite search.

1. The enlargement radius is one quarter of the gap to the target
   diameter. Two enlarged points have distance at most half the sum of
   the original diameter and the target. Empty pieces can stay empty.
   Compactness gives uniform mesh control for the open pullbacks.
   On the antipodal quotient a lifted largest face fixes the lifts of
   its chain, so the vertex labels define a simplicial map on the quotient.
2. In the parity calculation the product has dimension a minus one.
   A triangulation separating opposite vertices permits independent
   choices on every simplex. The intermediate time layer prevents a
   simplex from having fixed vertices on both ends. Full rank in the
   prism gives segments whose interior facet endpoints occur twice.
   Interior zeros occur in free pairs. For positive base dimension the
   comparison linear map avoids the ray. At dimension zero it gives
   one hit per point. The transfer to an actual sphere count uses
   invertibility only locally at the hits. Perturbing on a fixed finite
   mesh controls the affine error derivatives, which mere uniform
   convergence of changing meshes would not guarantee.
3. In the extension, density detects any positive label on the range.
   The spectral parts have orthogonal ranges and hence disjoint label
   supports. A kernel line needs a label in neither support. Thus an
   output with all coordinates nonzero forces nonsingularity. The
   dimension obstruction also applies on each subspace. A sign pattern
   with only two positive entries at equality forces positive rank one.
4. At a maximal support I, the fixed positive color masses cut each
   domain simplex into a product of simplices. Every nonempty such
   slice reaches a top slice, and codimension-one incidence comes from
   faces still using all colors. The retraction divides only by positive
   color masses. Projection of the reference perpendicular frame is
   invertible because the two lines share a label and cannot be
   orthogonal. A second positive direction would meet the reference
   perpendicular subspace and have no available label.
5. The chart for the regularized ray fiber has signature one positive
   and k minus one negative. For k at least three, its negative has
   a different signature. This permits the paired perturbation. The
   first block forces the color weights to be the prescribed ones at
   a hit. On this fiber the retraction is the identity. Compactness
   confines all hits to the patch where the cutoff is one. After
   normalization the radial derivative is discarded and the residual
   product derivative is invertible. The odd sphere count then excludes
   positive-dimensional fibers. Counting repeated colors twice gives
   even ridge incidence.
6. The restriction to the three-dimensional perpendicular space need
   not be simplicial in the original subdivision. The new subordinate
   simplicial labeling only contributes existing triangles, and the
   common perpendicular of three lines forbids the missing complements.
   This gives precisely the hypotheses of the finite check.

## Is the facet assumption weaker than the conclusion?

In the pinned environment I also proved the converse to the conditional
reduction. For a continuous labeling take, for each label, all unit vectors
where its weight is maximal among the ten, allowing ties. These ten compact
sets cover the sphere. The winning weight is strictly positive. Two
vectors winning the same label cannot be orthogonal. Their projector
images have distance strictly less than the target diameter. Each
nonempty compact image attains its diameter, so the inequality remains
strict for the entire piece. Empty images have diameter zero.

Consequently both `FacetExistence` and `LabelRigidity` are **equivalent**
to the no-cover conclusion.
If there is no cover then there are no such labelings, and the universal
implications defining both hypotheses hold vacuously. In particular the
slice case of `LabelRigidity` quantifies over weights satisfying
`OpenLabels` on the entire ambient sphere. It does not separately
require a result about all covers defined only on a hyperplane.
The reverse implications are the existing reductions. Neither
equivalence supplies the truth of the missing proposition.

In the reduction with the full palette, the normal is zero and
the refined labeling remains continuous and even. It has nonempty
positive support on the sphere and separates orthogonal unit vectors.
For a realized face, purity gives one extension. Even parity forces
a second one when the face has codimension one. The difference in
cardinalities makes each extension an insertion of one new label.
At a witness for a four-label facet, the normal has norm one. On
its perpendicular slice only the complementary six labels are
available. A specified pair there is realized, hence extends to
two distinct triangles by the same parity argument. Subordination
lifts their positive labels back to the global refinement, and purity
there places each in a global facet. No continuity of the secondary
refinement off the slice is used.

The following separate probe was elaborated in a temporary directory
with automatic implicit variables disabled. Its dependency check found
only the three standard axioms listed below. To reproduce, save the block
as `ScopeCheck.lean` outside the package and make the compiled package
modules available on the module search path.

```lean
import BorsukRigidity

namespace OAI.BorsukNine

theorem cover_from_labels (f : Vector4 → Fin 10 → ℝ) (hf : OpenLabels f) :
    HasTenSmallCover := by
  classical
  obtain ⟨hc, _, _, hit, sep⟩ := hf
  let S (i : Fin 10) := {u : Vector4 | ‖u‖ = 1} ∩ {u | ∀ j, f u j ≤ f u i}
  let C (i : Fin 10) := projector '' S i
  have hp : Continuous projector := by
    unfold projector
    fun_prop
  have compact (i : Fin 10) : IsCompact (C i) := by
    have hs : IsCompact {u : Vector4 | ‖u‖ = 1} := by
      simpa [Metric.sphere] using isCompact_sphere (0 : Vector4) (1 : ℝ)
    apply IsCompact.image _ hp
    apply hs.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (hc j) (hc i)
  refine ⟨C, fun i => Set.image_mono Set.inter_subset_left, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (f u) Finset.univ_nonempty
    exact Set.mem_iUnion.mpr ⟨i, u, ⟨hu, fun j => hi j (Finset.mem_univ _)⟩, rfl⟩
  intro i
  rcases (C i).eq_empty_or_nonempty with he | hn
  · rw [he, Metric.diam_empty]
    positivity
  obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, hmax⟩ := ((compact i).prod (compact i)).exists_isMaxOn
    (hn.prod hn) (continuous_fst.dist continuous_snd).continuousOn
  refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (dist_nonneg (x := x) (y := y))
    (fun a ha b hb => hmax (a := (a,b)) ⟨ha,hb⟩)) ?_
  change x ∈ C i at hx
  change y ∈ C i at hy
  obtain ⟨u, ⟨hu, hmu⟩, rfl⟩ := hx
  obtain ⟨v, ⟨hv, hmv⟩, rfl⟩ := hy
  obtain ⟨j,hj⟩ := hit u hu
  obtain ⟨k,hk⟩ := hit v hv
  have hz : (∑ j, u j * v j) ≠ 0 := fun h =>
    sep u v hu hv h i (hj.trans_le (hmu j)) (hk.trans_le (hmv k))
  apply Real.lt_sqrt_of_sq_lt
  rw [projector_sq_dist (u := u) (v := v) hu hv]
  linarith [sq_pos_of_ne_zero hz]

theorem facets_iff_no_cover : FacetExistence ↔ ¬ HasTenSmallCover :=
  ⟨fun h => (borsuk_of_facets h).2.2.2,
   fun h f hf => (h (cover_from_labels f hf)).elim⟩

theorem rigidity_iff_no_cover : LabelRigidity ↔ ¬ HasTenSmallCover :=
  ⟨fun h => (borsuk_of_rigidity h).2.2.2,
   fun h _ _ _ f _ _ hf _ => (h (cover_from_labels f hf)).elim⟩

end OAI.BorsukNine
```

## What the spectral extension proves

The formal extension uses a supremum over the unit sphere. For label i
extend its even weight by the radial function
`r_i(z) = ‖z‖ f_i(normalize z)`, taking value zero at zero. Compactness
bounds the weight on the sphere, proving continuity at the origin. The
supremum norm of the continuous function sending u to `r_i(Au)` varies
continuously with A. This treatment allows changes of rank. A positive
norm gives a unit vector with a nonzero image whose direction carries
label i. Conversely any labelled unit vector in the range has a nonzero
preimage. Normalizing the preimage rescales that unit vector by a strictly
positive number. On a unit projector the norm is the original weight
since the absolute inner product is bounded by one and attains it.

Functional calculus splits a self-adjoint matrix into positive and
negative parts with orthogonal ranges. The label supports are disjoint.
Their signed difference is continuous and odd, and vanishes as a vector
only for the zero matrix. A kernel direction is orthogonal to both
ranges, so a label carried there has zero output. Full support therefore
implies injectivity. If exactly two specified labels are positive,
interpolate the two witnesses in the positive range. Either one already
carries both, or evenness precludes an antipodal pair. The segment
then misses zero and an intermediate equality of radial weights must
be positive because no third label is available. This argument also
handles repeated indices. The key premise is the specified sign
pattern. The existence of an input with that pattern still needs proof.

The supremum formula need not sum to the trace. Its proved sign tests
do not by themselves give the mass coordinates used in the written
parity argument. One can normalize a nonzero positive block by its
positive sum and multiply by its trace. The resulting block is
continuous at zero by the trace bound. This operation would recover
the required total mass while preserving support. The local parity
and facet conclusions remain separate obligations.

For the 81 diagonal examples with entries in {-2,0,3}, squared input
coordinates reduce the nonzero sign vectors to fifteen masks. If p is
the squared image coordinate and r is the remaining squared length,
the squared value is the square of max(p-r, 0),
divided by (p+r) times the size of the mask. A zero image contributes
zero. The maximum occurs at an axis. I also conjugated diagonal
examples by a four by four Hadamard matrix divided by two and checked
orthogonality, signs and kernel labels. A strict cap about v meets a
range if the squared projection of a unit v exceeds one half. Making
this weak allows a label to appear on both sides of a split into two
planes. These test caps need not cover.

## Affine rows and the two scales

The new conditional endpoint is `ramsey_of_balanced_rows`.
`BalancedRows` asks for equal pointwise evaluation multiplicities, a
signed gradient Gram matrix equal to the identity, and arbitrarily
small negative trace. Clearing denominators of the signed lattice
measure in the written proof and normalizing by the square root of
the total scaling factor should give precisely this input, before
the common rows are added. This construction from `FieldCriterion`
is still missing in Lean.

The formal completion adds the same minors of the negative gradients
to both lists. For a gradient v and displacement z, summing the squares
of `v_i z_j - v_j z_i` over ordered pairs counts each unordered pair
twice. Division by the square root of two gives the contribution
`‖v‖² ‖z‖² - (v · z)²`. If the negative trace is t, the completed
squared scales are 1+t and t. Normalization gives ratio t/(1+t),
valid at t = 0. Fiber cardinalities yield a separate permutation at
each point, with no demand for one permutation common to all points.
I checked the 7,380 ternary vector pairs in dimensions one through
four using unordered minors. For the twelve box examples I reconstructed
the gradients with denominator squared 2n² at n equal to 1, 2 and
10,000. I also tested a common gradient with several nonzero coordinates,
which introduces mixed terms, and the zero gradient. Missing the factor
one half or squaring the normalizing divisor twice fails.

The correction argument uses dilated copies at their actual squared
cost. A fixed pair of distinct roles in an injective configuration
has positive source distance. Reflect the rescaled displacement onto
the target displacement, with identity allowed at a zero normal.
Coincident target letters use scale zero. The orthogonal reflection
tests cover 320 choices of roles, scales and coordinate shifts. They
reject a missing factor two and use of a linear scale as squared cost.
Reversing the chosen pair and inserting two common inverses realizes
the inverse on that pair. A single difference in either role is
obtained by appending a common inverse. Conjugation and multiplication
then give the whole normal closure. No minimum of a set of real costs
is necessary. Each budget certifies the existence of an expression
whose cost is at most its bound.

In the isolation induction only the selected coordinate and the current
finite set of other coordinates are controlled. Omitting two distinct
indices produces fractions whose commutator is trivial on the other
controlled coordinates. The earlier pair correction rule suffices for
each successive multiplication. The formal call uses depth s, which
is sufficient since s-1 is at most s+1. I tested
nested commutators with fresh noncommuting words in every uncontrolled
position for each center on two through seven labels. Repeating the
omitted index leaves an unwanted coordinate already on three labels.

Averaging uses all right translates in one fixed order. Normalize first
on the chosen row so the entries are in the current normal subgroup.
The products agree modulo its commutator subgroup, and any prior row
congruence survives. Omitting normalization can fail for two different
reflections in a coset of the rotation subgroup. During the budget
iteration the chosen row has entry bound B. A product over h translates
followed by the inverse of the reference entry has cost at most
(h-1)B, since the factors following that entry may be conjugated at no
extra cost. The degree multiplies by h. The case h = 1 gives zero.
Other rows retain their previous difference bounds per unit degree.

I checked all six translations for four rounds using the action on
three residues by affine maps of slope 1 or -1. Cancellation at word
boundaries verifies the product identity. The assigned cost divided by
degree equals (5/6) to the round number. Separately I used subgroups
of the symmetries of a square of orders 1, 2, 4 and 8. The cost on
a symmetry with integer charge is the minimum number of reflections
plus the absolute charge. I checked the product and conjugation laws,
the derived subgroup test, preservation of the other row bounds and
four rounds of savings. A constant row of charge one gives equality
in the single-step estimate. Omitting the inverse or saving two terms
fails. Using the forward permutation instead of its inverse breaks the
left action for a rotation and a reflection.

Finally the fraction must correct x to y by the entry `x⁻¹y`.
The available difference `xy⁻¹` gives it by inversion and conjugation.
The correction costs add over the s coordinates. With e = 1/(2n)
and δ = e/(s+1), the new weights m+t and qm+r satisfy
`t ≥ 0`, `t+r ≤ sδm`, `m > 0` and `q < e`. Their ratio is at most
q+sδ, strictly below 1/n. Giving each coordinate the full e can fail.
The two paths have the same endpoint, so the synchronization proof
applies unchanged.

## Checking the reverse implications

I proved both converse steps independently in Lean. Count each letter
by a homomorphism from the free group to the integers. For two paths to
the same endpoint, the histograms of their copy columns differ by an
amount independent of the label, since all the other factors are common.
Append the small copy columns at one fixed label to the large rows, and
the large copy columns at that label to the small rows. Histograms now
agree, and the added columns have zero distance across labels. Realize
the finitely many letters in one dimension large enough for all their
supports, flatten the blocks and divide by the square root of the large
weight. This proves `TwoScales` implies `PermutedCopies` for a nonempty
configuration. For two labels the independent test uses m = n+1 equal
steps on the unit interval, with common inverse letters at all interior
points. The paths have the same endpoint and weights 1 and 1/m. Dropping
an inverse breaks the endpoint. Changing the reference label on just one
side breaks histogram equality.

For a spanning configuration, choose squared ratio q below ε/(d+ε).
The two copies have affine realizations with spatial Gram matrices
I and qI. At q = 0 the second map is constant. After dividing both
realizations by the square root of 1-q, the signed Gram matrix is I
and the negative trace is dq/(1-q), strictly below ε. At the threshold
it equals ε. Thus for the original hypotheses `BalancedRows`,
`PermutedCopies` and `TwoScales` are equivalent. This identifies the
remaining construction precisely. It supplies no proof that the field
criterion yields any of the three.

The following standalone audit probe passed direct elaboration with the
same pins as the package. The equivalence depends only on the three
standard logical principles. Like the cover probe it is separate from
the package theorem count.


```lean
import RamseyPermutations
import RamseyGeometry

namespace OAI.EuclideanRamsey
noncomputable section
variable {s : ℕ} {shape : Fin s → Fin s → ℝ}

private abbrev Letter := ℕ →₀ ℝ

private def countMap (p : Letter → ℤ) (w : FreeGroup Letter) : ℤ :=
  (FreeGroup.lift (fun x => Multiplicative.ofAdd (p x)) w).toAdd

private theorem count_mul (p : Letter → ℤ) (w z : FreeGroup Letter) :
    countMap p (w*z) = countMap p w + countMap p z := by
  unfold countMap
  rw [map_mul]
  rfl

private theorem record_path {t : ℝ} {w : Fin s → FreeGroup Letter}
    (h : WeightedPath finiteSq shape w t) :
    0 ≤ t ∧ ∃ (I : Type) (_ : Fintype I) (x : Fin s → I → Letter),
      (∀ i j, (∑ k, finiteSq (x i k) (x j k)) = t * shape i j) ∧
      ∀ (p : Letter → ℤ) i j, (∑ k, p (x i k)) - (∑ k, p (x j k)) =
        countMap p (w i) - countMap p (w j) := by
  induction h with
  | common w =>
    exact ⟨le_rfl, Empty, inferInstance, fun _ => Empty.elim, by simp, by simp⟩
  | copy f t ht hf =>
    refine ⟨ht, Unit, inferInstance, fun i _ => f i, ?_, ?_⟩
    · simp [hf]
    · simp [countMap]
  | mul ha hb ih ig =>
    obtain ⟨ht,I,instI,x,hx,px⟩ := ih
    obtain ⟨hu,J,instJ,y,hy,py⟩ := ig
    refine ⟨add_nonneg ht hu, I ⊕ J, inferInstance, fun i => Sum.elim (x i) (y i), ?_, ?_⟩
    · simp [Fintype.sum_sum_type,hx,hy,add_mul]
    · intro p i j
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,count_mul]
      linarith only [px p i j,py p i j]

private theorem balanced_match {I : Type} [Fintype I] (f g : I → Letter)
    (h : ∀ p : Letter → ℤ, ∑ k, p (f k) = ∑ k, p (g k)) :
    ∃ e : Equiv.Perm I, ∀ k, f (e k) = g k := by
  classical
  have hc (z : Letter) : Fintype.card {i // g i = z} = Fintype.card {i // f i = z} := by
    have H := h (fun y => if y = z then 1 else 0)
    simp only [Finset.sum_boole] at H
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast H.symm
  let e := fun z => Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private def flat {I : Type} [Fintype I] {D : ℕ} (z : Letter → Space D)
    (c : ℝ) (f : I → Letter) : Space (Fintype.card (I × Fin D)) :=
  WithLp.toLp 2 fun j => let t := (Fintype.equivFin (I × Fin D)).symm j
                        c * z (f t.1) t.2

private theorem flat_cost {I : Type} [Fintype I] {D : ℕ} (z : Letter → Space D)
    (c : ℝ) (f g : I → Letter)
    (hz : ∀ k, dist (z (f k)) (z (g k)) ^ 2 = finiteSq (f k) (g k)) :
    dist (flat z c f) (flat z c g) ^ 2 = c^2 * ∑ k, finiteSq (f k) (g k) := by
  simp_rw [← hz, PiLp.dist_sq_eq_of_L2, Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun t : I × Fin D =>
    c^2 * dist (z (f t.1) t.2) (z (g t.1) t.2) ^ 2)]
  apply Fintype.sum_equiv (Fintype.equivFin (I × Fin D)).symm
  intro k
  simp only [flat,WithLp.ofLp_toLp,Real.dist_eq,sq_abs,← mul_sub,mul_pow]

private theorem flat_perm {I : Type} [Fintype I] {D : ℕ} (z : Letter → Space D)
    (c : ℝ) (f g : I → Letter) (e : Equiv.Perm I) (he : ∀ k, f (e k) = g k) :
    ∃ p : Equiv.Perm (Fin (Fintype.card (I × Fin D))),
        permuteSpace p (flat z c f) = flat z c g := by
  let u := e.prodCongr (Equiv.refl (Fin D))
  refine ⟨((Fintype.equivFin (I × Fin D)).permCongr u).symm, ?_⟩
  ext k
  rw [permuteSpace_apply, Equiv.symm_symm, Equiv.permCongr_apply]
  simp [flat,u,he]

theorem permuted_of_scales (i₀ : Fin s) (h : TwoScales shape) : PermutedCopies shape := by
  classical
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨w,a,b,ha,hr,hx,hy⟩ := h (n+1) (by omega)
  obtain ⟨_,I,instI,x,hx,px⟩ := record_path hx
  obtain ⟨hb,J,instJ,y,hy,py⟩ := record_path hy
  let f (i : Fin s) : I ⊕ J → Letter := Sum.elim (x i) (y i₀)
  let g (i : Fin s) : I ⊕ J → Letter := Sum.elim (x i₀) (y i)
  have matchrow (i : Fin s) (p : Letter → ℤ) : ∑ k, p (f i k) = ∑ k, p (g i k) := by
    simp only [f,g,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    linarith only [px p i i₀,py p i i₀]
  choose e he using fun i => balanced_match (f i) (g i) (matchrow i)
  let S := Finset.univ.image (fun t : Fin s × (I ⊕ J) => f t.1 t.2)
  obtain ⟨D,z,hz⟩ := finite_letters S
  have hf (i k) : f i k ∈ S := Finset.mem_image.mpr ⟨(i,k),Finset.mem_univ _,rfl⟩
  have hg (i k) : g i k ∈ S := (he i k) ▸ hf i (e i k)
  let c := Real.sqrt (1 / a)
  have hc : c ^ 2 = 1 / a := Real.sq_sqrt (by positivity)
  choose p hp using fun i => flat_perm z c (f i) (g i) (e i) (he i)
  refine ⟨_, fun i => flat z c (f i), p, b/a, div_nonneg hb ha.le,
    hr.trans (by simpa using hn), ?_, ?_⟩
  · intro i j
    rw [flat_cost z c _ _ (fun k => hz _ (hf i k) _ (hf j k)), hc]
    simp only [f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hx]
    have h0 (u : Letter) : finiteSq u u = 0 := by simp [finiteSq]
    simp only [h0,Finset.sum_const_zero,add_zero]
    field_simp
  · intro i j
    rw [hp, hp, flat_cost z c _ _ (fun k => hz _ (hg i k) _ (hg j k)), hc]
    simp only [g,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hy]
    have h0 (u : Letter) : finiteSq u u = 0 := by simp [finiteSq]
    simp only [h0,Finset.sum_const_zero,zero_add]
    ring

end
end OAI.EuclideanRamsey

namespace OAI.EuclideanRamsey
noncomputable section
variable {s d D : ℕ}

private theorem audit_fit (a : Fin s → Space d) (o : Fin s)
    (hs : affineSpan ℝ (Set.range a) = ⊤) (y : Fin s → Space D)
    {t : ℝ} (ht : 0 ≤ t)
    (hy : ∀ i j, dist (y i) (y j) ^ 2 = t * dist (a i) (a j) ^ 2) :
    ∃ (u : Fin D → Fin d → ℝ) (b : Fin D → ℝ),
      (∀ i r, rowValue (u r) (b r) (a i) = y i r) ∧
      ∀ k l, (∑ r, u r k * u r l) = if k = l then t else 0 := by
  rcases ht.eq_or_lt with h | h
  · subst t
    refine ⟨fun _ _ => 0, fun j => y o j, fun i r => ?_, by simp⟩
    have he : y i = y o := dist_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hy i o))
    simp [rowValue,he]
  let c := Real.sqrt t
  have hc : 0 < c := Real.sqrt_pos.mpr h
  have hc2 : c ^ 2 = t := Real.sq_sqrt h.le
  let x (i : Fin s) := c⁻¹ • y i
  have he : Congruent a x := by
    intro i j
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [show dist (x i) (x j) = ‖c⁻¹‖ * dist (y i) (y j) from dist_smul₀ _ _ _,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), mul_pow, inv_pow, hc2,hy,
      inv_mul_cancel_left₀ h.ne']
  obtain ⟨R,hr,hg⟩ := congruent_rows a x o hs he
  refine ⟨fun r k => c * R r (some k), fun r => c * R r none, ?_, ?_⟩
  · intro i r
    have hrow : R r none + ∑ k, R r (some k) * a i k = x i r := by
      have H := hr i r
      rw [Fintype.sum_option] at H
      simpa [augmented,coordinate,mul_comm] using H
    unfold rowValue
    simp only [mul_assoc,← Finset.mul_sum,← mul_add,hrow,x,PiLp.smul_apply,smul_eq_mul,
      mul_inv_cancel_left₀ hc.ne']
  · intro k l
    simp only [mul_mul_mul_comm c _ c, ← Finset.mul_sum, ← sq,hc2,hg]
    split <;> simp

theorem audit_rows_of_permutations (a : Fin s → Space d) (o : Fin s)
    (hs : affineSpan ℝ (Set.range a) = ⊤)
    (h : PermutedCopies (fun i j => dist (a i) (a j) ^ 2)) : BalancedRows a := by
  intro ε hε
  have hd : 0 < d + ε := by positivity
  obtain ⟨D,x,p,q,hq,hq',hx,hy⟩ := h (ε/(d+ε)) (by positivity)
  have hlt : 0 < 1-q := sub_pos.mpr (hq'.trans_le ((div_le_iff₀ hd).mpr (by simp)))
  let c := (Real.sqrt (1-q))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 = (1-q)⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt hlt.le]
  have hdil (z w : Space D) :
      dist (c • z) (c • w) ^ 2 = dist z w ^ 2 / (1-q) := by
    rw [dist_smul₀, Real.norm_eq_abs,abs_of_pos hc, mul_pow,hc2,div_eq_mul_inv,mul_comm]
  obtain ⟨u,b,hu,gu⟩ := audit_fit a o hs (fun i => c • x i)
    (show 0 ≤ 1/(1-q) by positivity) (fun i j => by rw [hdil,hx]; ring)
  obtain ⟨v,e,hv,gv⟩ := audit_fit a o hs (fun i => c • permuteSpace (p i) (x i))
    (show 0 ≤ q/(1-q) by positivity) (fun i j => by rw [hdil,hy]; ring)
  refine ⟨D,u,v,b,e,?_,?_,?_⟩
  · intro i t
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (p i)
    intro j
    simp only [hu,hv,PiLp.smul_apply,permuteSpace_apply,Equiv.symm_apply_apply]
  · intro k l
    rw [gu,gv]
    split
    · field_simp
    · simp
  · rw [Finset.sum_comm]
    simp only [sq,gv,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_div_assoc]
    apply (div_lt_iff₀ hlt).mpr
    nlinarith only [(lt_div_iff₀ hd).mp hq']

end
end OAI.EuclideanRamsey
namespace OAI.EuclideanRamsey
theorem audit_equivalence {s d : ℕ} (a : Fin s → Space d) (hs : 2 ≤ s)
    (ha : Function.Injective a) (hspan : affineSpan ℝ (Set.range a) = ⊤) :
    BalancedRows a ↔ TwoScales (fun i j => dist (a i) (a j) ^ 2) := by
  let o : Fin s := ⟨0, by omega⟩
  exact ⟨fun h => scales_of_permutations a ha (permutedCopies_of_rows a h),
    fun h => audit_rows_of_permutations a o hspan (permuted_of_scales o h)⟩
end OAI.EuclideanRamsey
```

## Formal coverage and stopping rule

Each module imports Mathlib directly or through other reviewed local
modules. The independent script requires an exact list of imports per
file, a topological order ending in Mathlib when following dependencies,
and a digest of every reviewed source. This rejects extra modules and
changes to declarations or proofs even when the text passes the keyword
screen.

I used Lean 4.34.1 with `autoImplicit=false` and cached Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`, the revision specified by
the challenge package. Outputs went to a separate temporary directory.
The final 32 modules elaborated without diagnostics. After the pair
proof was updated I rechecked its dependents. All 32 modules passed
kernel replay from their imports. For each of the 111 public theorems,
the dependency report listed only `propext`, `Classical.choice` and
`Quot.sound`. No project build or fresh replay of the Mathlib dependency
tree was performed.

| Module | Established scope | How it is used or what remains |
| --- | --- | --- |
| BorsukProjectors.lean | First three conjuncts and uniform gap given a cover | No construction of the required incidence data from the cover |
| BorsukIncidence.lean | The partner deficit in a twofold system | Uses the system and a proposed partner function |
| BorsukPartners.lean | No ten-label family meets the support conditions. Three realized facets miss a label | Need a nonempty family with size four, extension and pair conditions from a cover |
| BorsukLabeling.lean | Continuous even weights from a cover and a conditional proof of the four conjuncts | The family required by `FacetExistence` must still be constructed |
| BorsukRigidity.lean | Derivation of the facet family from parity and purity on two slices | The hypothesis `LabelRigidity` remains open in Lean |
| BorsukExtension.lean | A continuous odd spectral map with the range and kernel tests, projector values and a conditional pair witness | Realizing prescribed sign patterns, purity and parity are still required |
| CliqueFreeCuts.lean | Growth contradiction and a separate dyadic summation lemma | The direct argument uses the growth contradiction |
| CliqueFreeReduction.lean | Existence of a cube maximum, trial bound, induction and average-degree reduction | Takes the pruning estimate from the stationarity argument |
| CliqueFreeStationary.lean | Global maximality, stationarity, variation, deletion, mass bound and pruning | Uses the now proved triangle estimate |
| CliqueWeights.lean | Mass, directed edges, triangles, symmetry and the cross bound predicate | Fixes the counting conventions |
| CliquePerturb.lean | Every cube maximizer on the given graph satisfies the cross bound | Supplies the uniform parameter 4r + 10 |
| CliqueGrowth.lean | Enlargement and total exceptional incidence cost | Includes small and zero neighborhood masses |
| CliqueGroups.lean | Local group and loss bounds | Uses singleton groups in the final remainder |
| CliqueSplit.lean | Bounds on projected edges, lost triangles and neighborhood masses | Preserves the cross bound |
| CliqueDyadic.lean | Iteration over decreasing scales | Gives the uniform triangle constant |
| CliqueFreeLog.lean | Uniform triangle estimate and the exact graph theorem | Complete |
| EuclideanPairs.lean | Both predicates for pairs in arbitrary dimension | Does not treat larger configurations |
| LineColor.lean | Coloring and affine moment obstructions, spherical necessity for the field criterion, equivalence in dimension one | The moment obstruction alone does not give the tensor equations |
| RamseyGeometry.lean | Congruent copies of spanning configurations have affine rows with orthonormal spatial columns | This is the geometric input to the necessity direction |
| TensorProjection.lean | Product-preserving bilinear descent after projection, and the row evaluation identity | Requires a separate argument to obtain the full tensor matrix |
| RamseyNecessity.lean | The general implication from Ramsey to FieldCriterion | The converse is missing beyond the special cases |
| RamseyWords.lean | Definitions of weighted words, paths and simultaneous endpoints | Contains definitions only |
| RamseyEndpoints.lean | Monochromatic aligned words from simultaneous endpoints | Uses the group of the idempotent and a combinatorial line |
| RamseyCompact.lean | Equal word lengths, squared costs, finite realizations and compactness | Converts a word theorem into Ramsey |
| RamseyScales.lean | Simultaneous endpoints and Ramsey from `TwoScales` | Used by the argument from permuted copies |
| RamseyFit.lean | A scaled copy through any prescribed pair of letters in distinct roles | Uses source injectivity, permits coincident targets |
| RamseyCorrection.lean | Isolation by fractions on a finite set of coordinates | Requires two-coordinate projection and inverse properties |
| RamseyAverage.lean | Finite products raise the depth in the derived series | Gives finite costs on each row after correction |
| RamseyBudget.lean | Arbitrarily small relative bounds on row differences | Uses finite starting bounds and the conjugation rule |
| RamseyFractions.lean | The scaled paths supply the budget operations and permit simultaneous corrections | Uses a normal closure of differences |
| RamseyCompletion.lean | Equal evaluation counts and small negative trace give permuted copies | Needs balanced rows |
| RamseyPermutations.lean | Permuted copies give two scales. Balanced rows suffice for Ramsey | The field criterion still has to supply balanced rows |

The scale lemma uses a single free group endpoint for the large and
small paths. Although `TwoScales` omits an explicit nonnegativity
condition on the smaller weight, each path has nonnegative weight
by induction on its constructors. At ratio r below 1/n set
a(j) = (1/j - r)/(1-r). The induction starts with the identity
endpoint and zero weight. At stage m append an interval of length
a(m) - a(m+1). Each old choice uses the large weight. The new choice
extends the former last choice with the small weight. Finally add
a(n) to every choice. The result has weights 1/t on one endpoint,
including n = 1. I tested this recurrence for n from 1 through 19
at ratios zero, 1/(2n) and 1/n - 1/(100n^2). Using the larger path
for the new choice fails. The new reduction supplies
the original two paths given balanced rows.

In the word argument the path copy constructor requires nonnegative
scale. The word constructor only requires the distance identity, which
suffices for every use of the word cost. A common factor uses one
string for all rows by intersecting finitely many sets in the same
ultrafilter. Multiplication realizes the left block before selecting
the right block. The same endpoint must work for every possible
positive number of variable positions. A combinatorial line provides
at least one, and the ordered product uses one enumeration throughout.
For compactness the finite family of words is padded to its maximum
length. Even an empty support or zero block dimension gives positive
target dimension thanks to the extra zero coordinate. Rado selection
chooses one coloring of words whose restrictions are witnessed by
finite realizations. In particular the finite set of all chosen rows
fits in one such realization. Thus the final dimension precedes the
quantifier over colorings.

The general forward implication uses the quotient by the joint image of
evaluation and spatial multiplication. If the target pair (zero, identity)
lies outside that image, choose a rational functional on the quotient
with value one there. Its negative restriction to the evaluation block
is zero on evaluations with zero spatial block and one on evaluations
with identity spatial block. A matrix supported only at the constant
entry realizes every constant evaluation in the former case. Summing
the projected products of the affine rows realizes the point functions
in the latter case. The spatial entries reduce to the Kronecker delta
by the Gram identity and the projection of one. Decomposing the rational
functional over the finitely many coordinates gives exactly the two sums
required by the coloring obstruction. The sign change accounts for the
sum of one in Lean and minus one in the written argument. No injectivity
or positive dimension premise is required by this forward proof.

The lemma `gap_from_small_cover` chooses a label on vector
representatives. Its conclusion gives neither continuity nor invariance
under changing the sign of a representative. The separate theorem
`open_labels_of_cover` supplies both properties. On the unit sphere
the weights can be divided by their positive sum, or their open positive
sets used directly for a subordinate simplicial labeling. The remaining
topological step must produce realized facets, two extensions per
triangle and two outside triangles per outside pair. In the graph
proof, `triangle_estimate` supplies the bound at every cube maximizer
to `average_of_triangles`. Its constant depends only on r.

I imported the full set of modules into separate type checks. Lean
accepted the three projector conclusions, the fourth conditional on
either facet existence or rigidity, the unconditional graph conclusion,
the general forward classification, the equivalence on a line and the
implications from two scales and from balanced rows to Ramsey. In particular, I used lines 11-16
of the upstream graph statement as an example with proof
`exact logarithmic_independence_bound r hr`. Direct checks for
`OAI.BorsukNine.main_theorem` and `OAI.EuclideanRamsey.classification`
each reported an unknown identifier.
Inspection of the statements confirmed the missing implications.

The operational sieve in [the review procedure](REVIEW_PROCEDURE.md)
correctly separates four decisions. T1 fixes definitions and quantifiers.
T2 requires the missing implication to be proved in each argument.
T3 attacks signs, endpoints and quantifiers with discriminating tests.
T4 compares runs and checks formal scope. The full theorem gate fails
at T4 even if all package integrity tests pass. No complete theorem
seal is warranted.

## Executed checks

The independent script uses a degree-two link and a separate search over
2,520 incidence rows. A positive control still requires a second facet
on one face. Restricting that test to the first facet makes it fail.
Both outcomes were observed. The graph sweep grows adjacency matrices
one column at a time and clears the weight denominator cubed in the
deletion identity. It covers 1,099 labeled graphs of orders one through
five. The growth checks include 128, 130 and 256 and twelve dyadic
reductions. The two endpoint columns recover gradient energies 50 and
18, giving ratio 9/25. Further checks cover the 121 monic examples,
190 switch choices, and the two quadratic tensor channels.

Injected failures include an incorrect distance coefficient, a corrupted
six-label system, an incorrect triangle charge, loss of detailed balance,
a changed endpoint histogram, a tensor error invisible to multiplication,
an incorrect switch length, a weakened theorem statement and forbidden
Lean declarations or imports. The source checks bind every reviewed
module by digest. Source integrity and finite tests have no power to
certify a missing Lean argument.

For each script I ran the three modes in T4 twice, once in the reference
environment and once in an isolated directory containing the other
deliverables without the references or the companion script. All twelve
runs returned zero. Each group of three produced byte-identical standard
output, zero bytes of standard error and zero bytecode cache directories.
Only the reference status line changes when the reference directory is absent.
The primary script emitted 437 bytes with references and 445 without.
The independent script emitted 484 and 495 bytes respectively.
Both script syntax trees were free of assertion statements and floating
point literals. The checksum manifest is verified separately after the
reports are frozen, avoiding any circular dependence.
