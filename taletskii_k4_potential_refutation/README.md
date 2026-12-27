# Taletskii k = 4: connected potential bound refuted

Taletskii's conjecture says a graph potential Phi stays at or below 1. This package proves the bound false for connected graphs at k = 4. The smallest counterexample has 61 vertices, each of degree 1 or 4. An infinite family pushes Phi above any bound.

Whether the stronger connected inequality D4 <= i holds at surplus S <= 0 is still open. No connected counterexample is known; none exists for n <= 9.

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
