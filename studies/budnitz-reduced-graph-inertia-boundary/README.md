# Exact incidence and deletion inertia at the boundary

This independent study checks examples from Jacob Budnitz's [reduced graphs attaining inertia equality](https://jacobbudnitz.com/mathematics/reduced-graphs-attaining-inertia-equality/). Budnitz's manuscript reports a Lean proof of its classification for k ≥ 6. The present work does not claim a new proof of that classification.

The Python checker builds the incidence/deletion adjacency matrix for 28 cases with k = 5, 6, 7, 8 and verifies its Schur complement using exact rational arithmetic. It checks permuted LDLᵀ identities with scalar and hyperbolic 2×2 pivots, inertia additivity, the five printed k = 6 inertias, and explicit negative-curvature vectors for a non-matching path. Tests include corrupted certificates and singular pivots. These checks establish only the listed finite cases.

For a matching with r edges, the unshifted quadratic form is a sum of squares over the edges and isolated vertices. Its nullity is r. When k ≥ 6, the positive rank-one term removes one dimension when r > 0, so the nullity becomes max(0,r−1). Consequently, among full or omit-one matching families, equality occurs at full r = 2 or omit-one r = 0,1 for k ≥ 6, and at full r = 1 or omit-one r = 0 for k = 5. Classification of non-matching deletions and reducedness at k = 5 remain OPEN_BOUNDARY.

The Pure-Init Lean package currently proves **only** the integer single-edge square identity, positivity and vanishing, a single-edge positive-shift lemma, a two-edge witness, and the equality-case arithmetic conditional on the nullity formulas. It does not yet formalize the arbitrary-size inverse, the matching kernel-dimension formula, or its rational formulation. These are open work, not consequences established by the Lean files.

Run from this directory:

```sh
python3 -I -B test_budnitz_inertia.py > normal.json
python3 -I -O -B test_budnitz_inertia.py > optimized.json
python3 -I -B -W error test_budnitz_inertia.py > warnings.json
sha256sum normal.json optimized.json warnings.json
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh BudnitzBoundary
```
