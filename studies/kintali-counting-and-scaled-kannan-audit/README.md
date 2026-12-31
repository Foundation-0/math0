# Kintali counting and scaled Kannan audit

This study contains prose analyses of selected steps and three CPU-only finite check suites. It does not establish either complexity separation or an asymptotic running-time bound. The Lean material is an unchecked sketch in Markdown with 15 placeholders; no build target/axiom receipt is supplied.

## Original sources

- Shiva Kintali, [NEXP not contained in nonuniform TC⁰; NSUBEXP not contained in nonuniform NC¹](https://shivakintali.github.io/papers/NEXP.pdf), 25 December 2026, 44 pages (the audited source is identified in the original notes as hexagon:2612.08020v1). The manuscript claims the two separations in its title.
- [If P = NP then SUBEXP is not contained in P/poly: A scaled-down Kannan argument (proof sketch)](https://math.hawaii.edu/~bjoern/scaled-kannan.pdf), December 2026, 3 pages; hosted on Bjørn Kjos-Hanssen’s university site. The PDF names no author, so authorship is not asserted. Its conditional claim is that P = NP implies deterministic quasi-polynomial time contains a language outside P/poly, hence SUBEXP is not contained in P/poly.

Both PDFs were independently reacquired and SHA-256 verified during review: Kintali `d6938d963b8db01d96a4d746e9017d664ff852ce16d5da427641d7b8ef931bdc`; scaled Kannan `9a722a44bda9e2394ebf8bad954cd6225e8523a9f6eb03890f66505246250c97`. The local TeX line ranges and historical digest in the report are not independently reacquired here.

## Checks

Run `python3 -I -B run_all.py`, `python3 -I -O -B run_all.py`, `python3 -I -B -W error run_all.py` and `sha256sum -c SHA256SUMS`.

The finite suites test selected identities and controls, including 4,240 determinant evaluations, 98,440 matching assignments and 24,832 recursive table entries. They cannot verify the general counting algorithm or separations. See FINDINGS, AUDIT_REPORT and THEOREM_AND_LEAN_BLUEPRINT for the scoped prose arguments and remaining obligations.
