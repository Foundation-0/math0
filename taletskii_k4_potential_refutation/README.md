# A counterexample to the proposed connected potential bound for the k = 4 Taletskii problem

Taletskii's original conjecture is the comparison D_k <= i for graphs with average degree at most k. This package refutes the stronger auxiliary potential inequality Phi <= 1 used as a proof route in [Math0 #354](https://github.com/Foundation-0/math0/pull/354), even for connected graphs at k = 4. It does not refute the connected case of the original comparison. The smallest counterexample to the auxiliary bound found here (not proved least) has 61 vertices, each of degree 1 or 4. An infinite family pushes Phi above any bound.

Whether the original connected inequality D4 <= i holds at surplus S <= 0 is still open. The separate n <= 9 search is outside this verifier and manifest; [Math0 #355](https://github.com/Foundation-0/math0/pull/355) reports a search through n <= 13 with no connected counterexample. The exhibited 61-vertex graph also refutes the sufficient leaf-weighted inequality (*) proposed in [#356](https://github.com/Foundation-0/math0/pull/356), while D4 < i remains true on it.

## Reproduce

    python3 -I -B verify_taletskii_k4_full.py
    sha256sum -c SHA256SUMS

Python 3 standard library only. The verifier reads the proof and findings files from its own directory. Three strict modes exit 0 with empty stderr and identical stdout.

## Files

- `PROOF_FULL_K4_TALETSKII.md`: full proof with lemmas, constructions, and exact counts
- `FINDINGS.md`: summary of results, limits, and novelty scope
- `verify_taletskii_k4_full.py`: exact verifier using integers and fractions only
- `SHA256SUMS`: checksums for the files above

## Scope and attribution

The conjecture is due to Taletskii. The disconnected counterexample K_{k+2} + K_2, which fails for every k >= 4, is described in M. A. Jalil's public repository. Connected counterexamples for k >= 5 appear in Foundation-0/math0 PR 354. A brief search found no earlier connected Phi > 1 example at k = 4 besides K6. No priority is claimed.

The connected case of D4 <= i at S <= 0 for k = 4 is not resolved here. The proof gives bounds in one direction and computational evidence in the other, but neither a proof nor a counterexample is known.

Not refereed or formalized.
