# Exact checks for intersecting triples and ball geometry

This bundle proves the sharp five-degree threshold for intersecting triples and checks three claims about the geometry of expanding ball centres. The proofs and exact witnesses are in [the manuscript](MANUSCRIPT.md).

The triple proof starts with the four triples on four points. Their common intersection is empty even though every three share a point. The geometry includes a five-centre expansion with a three-dimensional residual space, a wall whose radial measure is a point mass, and a cyclic polynomial identity that survives collinearity.

[The first verifier](verify_repairs.py) and [the independent oracle](independent_oracle.py) recompute [the certificates](CERTIFICATES.json) with integer and rational arithmetic. [The mutation harness](mutate_repairs.py) tests both engines. [The bundle checker](verify_bundle.py) checks the [receipt](BUNDLE_RECEIPT.json) and [checksums](SHA256SUMS.txt) against the nine files.
