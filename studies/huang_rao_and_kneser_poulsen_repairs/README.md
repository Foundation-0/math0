# Exact checks for intersecting triples and ball geometry

This bundle collects existing proofs and exact checks of the sharp five-degree threshold for intersecting triples and three geometry statements about expanding ball centres. The proofs and exact witnesses are in [the manuscript](MANUSCRIPT.md).

The triple proof starts with the four triples on four points. Their common intersection is empty even though every three share a point. The geometry includes a five-centre expansion with a three-dimensional residual space, a wall whose radial measure is a point mass, and a cyclic polynomial identity that survives collinearity.

## Attribution and contribution scope

Both preceding studies are open and unmerged at the pinned heads. These are sources of reuse, not externally accepted results or proof of worldwide priority. No identified source document for the false hypotheses is available; we state them as hypotheses tested here, not as errors attributed to named authors.

- [Math0 #514, pinned report](https://github.com/Foundation-0/math0/blob/0a58096492a5f303c17a8a7a744bff1446c8490f/studies/hr3519-all-ranks/HR3519_ALL_RANKS_REPORT.md): Appendix A contains the tetrahedron, minimal empty-intersection argument and pair-cover lemma; the main theorem at k=3 and Sections 2 and 9 give the sharp degree threshold including n=8 and the seven-point example. This paper restates those results. Its additions relative to the pinned head are fuller written rank-three arguments and the size-10 link-count table.
- [Math0 #516, pinned report](https://github.com/Foundation-0/math0/blob/29f3b405ce5790e1a055c1a6915881dd1300c627/studies/kp599-wall-local-criteria/KNESER_POULSEN_599_REPORT.md): Proposition C1 gives the residual criterion and linear-section proof (N0, citing Bezdek-Connelly Remark 1); Lemma 3.4 already includes the zero-dimensional point mass; Lemma B2 gives the cyclic identity, degenerate validity and noncollinear barycentric formula (likely classical). This paper restates those results. Its additions relative to that head are explicit five-point and two-ball counterexamples and collinear ownership examples.

This is a comparison against the two pinned studies, not a literature priority search.

[The first verifier](verify_repairs.py) and [the independent oracle](independent_oracle.py) recompute [the certificates](CERTIFICATES.json) with integer and rational arithmetic. [The mutation harness](mutate_repairs.py) tests both engines. [The bundle checker](verify_bundle.py) checks the [receipt](BUNDLE_RECEIPT.json) and [checksums](SHA256SUMS.txt) against the nine files.

Attribution-only revision: the mathematical source, certificate and historical receipt are unchanged. The two document hashes were refreshed and all eight original hashes verified; this edit did not rerun the mutation suite. A fresh `verify_bundle.py --check` is requested of the independent reviewer.
