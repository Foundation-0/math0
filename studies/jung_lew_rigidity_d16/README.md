# Jung-Lew rigidity through dimension 16

This bundle verifies generic rigidity for complete multipartite graphs through dimension 16. It includes a proof of the rigidity criterion for graphs with at most three parts in every dimension.

Jung and Lew posed the multipartite rigidity question in §7 of their work on graph blow-ups. The results here are the classification through dimension 16 and the three-part overlap proof for the generic rigidity rank. [Jung and Lew, 2025](https://arxiv.org/html/2504.01181v1#S7)

Bolker and Roth studied stresses in complete bipartite graphs. Whiteley's coning theorem supplies the singleton reduction. Kalai's work on the lower bound theorem and Whiteley's rigidity-matroid survey give the broader rank and stress background. [Study report and references](STUDY_REPORT.md#references)

## Relation to the preceding studies

The classification in dimensions 2–16 independently reproduces the already merged [Theorem 3 of #520](https://github.com/Foundation-0/math0/blob/b1a3955/studies/multipartite-d-rigidity/MANUSCRIPT.md), not a new classification. Its exception counts and digests agree in every dimension. That study's Theorem 1 already settles the case with a part of size at least d+1; the genuinely additional scope here is the three-part proof for all reduced dimensions, including all parts of size at most d when d ≥ 17, and the subset-maximum deficiency formula for arbitrary part counts. See also [#518](https://github.com/Foundation-0/math0/pull/518). The first member of the displayed flexible family passing the other three tests is (26,6,6,6) at d = 16 (j = 3); (17,8,6,5) is a different previously known exception. No external priority is claimed.

```sh
python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

The gate recomputes the finite classification with two separate programs and compares their counts and lists of exceptions. It runs both verifiers and the mutation suite in three Python modes, then checks the receipt and every file hash. The read-only check also works on a copy with write permissions removed.

Run `python3 -I -B verify_junglew_d16.py` for the primary verifier alone. Run `python3 -I -B independent_oracle.py` for a calculation that reads no certificate. Use `python3 -I -B verify_bundle.py --write` to regenerate the certificate, receipt and manifest after a change.

[Study report](STUDY_REPORT.md)
