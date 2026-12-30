# Binary quantum codes, live bounds and priority ledger

Research snapshot taken 30 December 2026. All claims in this release are classified **N0**. The [report](QEC_TERWILLIGER_REPORT.md) gives exact mathematical statements, proofs and the record inventory. A table gap measures the retrieved web page. The literature can already close it.

## What was checked

* [Grassl's lookup form](https://www.codetables.de/QECC/index.html) and [the complete 1–25 rectangle](https://www.codetables.de/QECC/Tables_color.php?q=4&n0=1&n1=25&k0=0&k1=25) use the field size 4 for **binary additive** codes. The rectangle was fetched over HTTPS as `QECC/Tables_color.php?q=4&n0=1&n1=25&k0=0&k1=25`, HTTP 200. The raw HTML SHA-256 was `7df321d227a0f574154fc51fff19870dd86ba7ce2b8df5254680438e36dea85e`. The [frozen numerical data](grassl.json) store a list of distance intervals per length starting at k=0 and the explicit binary matrices from the detail pages. For example [14,3](https://www.codetables.de/QECC.php?q=4&n=14&k=3), [16,5](https://www.codetables.de/QECC.php?q=4&n=16&k=5), [17,6](https://www.codetables.de/QECC.php?q=4&n=17&k=6) and [17,3](https://www.codetables.de/QECC.php?q=4&n=17&k=3) are central targets. A snapshot pin authenticates our transcription relative to the checkers. It cannot authenticate the external server or future page content.
* Rains, [Quantum Weight Enumerators](https://arxiv.org/pdf/quant-ph/9612015), preprint dated 2 December 1996, published 1998, Thms 7–8 and unitary enumerators. Rains, [Quantum Shadow Enumerators](https://arxiv.org/pdf/quant-ph/9611001), v2 dated 19 February 1997, published 1999, Cor. 7 and Thms 8, 10 and 12. These give the subspace weight, distance and shadow constraints. The report derives the normalization in use here.
* Gijswijt, Schrijver and Tanaka, JCTA 113 (2006) 1719–1731, cited as [23] in [Anglès Munné, Nemec and Huber](https://arxiv.org/pdf/2408.10323). The latter paper was first posted 19 August 2024, v2 dated 10 September 2025. Thm 22, Eq. 141 gives the qubit reduction. Observations 24–25 and Appendix B concern a 7-site pure state and ranks 9 and 5 at lengths 8 and 10 respectively. Those three results are all in the earlier portfolio. The present work uses the real projector moment and explicit compressions. Its extra split equations come with a separate proof.
* Huber and Grassl, [Quantum Codes of Maximal Distance and Highly Entangled Subspaces](https://arxiv.org/pdf/1907.07733), v2 dated 17 June 2020, Quantum 4, 284. Theorems 8 and 10 concern QMDS codes. The maximal-length theorem gives $n\le D^2+d-2$ for QMDS distance at least three. It does not constrain every non-MDS cell that way. The two-copy swap tests below are the generalized shadow inequality. The direct method precedent for all 28 `ame2`, `ame3` and `ame4` generalized-shadow swap exclusions is Felix Huber, Christopher Eltschka, Jens Siewert and Otfried Gühne, *Bounds on absolutely maximally entangled states from shadow inequalities, and the quantum MacWilliams identity*, J. Phys. A: Math. Theor. 51, 175301 (2018), [arXiv:1708.06298](https://arxiv.org/abs/1708.06298); individual $(n, D)$ exclusions may already appear in that paper. The generalized shadow inequalities originate with Eric M. Rains, *Polynomial invariants of quantum codes*, IEEE Trans. Inform. Theory 46(1), 54–59 (2000). Qubit AME non-existence background: A. J. Scott, *Multipartite entanglement, quantum-error-correcting codes, and entangling power of quantum evolutions*, Phys. Rev. A 69, 052330 (2004). The [seven-qubit impossibility proof](https://arxiv.org/abs/1608.06228) predates the SDP.
* Anglès Munné and Huber, [SDP bounds on quantum codes, rational certificates](https://arxiv.org/pdf/2603.19901), v1 dated 20 March 2026. Sections 4.1–4.2, printed Table 1 and Eq. 40 supply exact earlier bounds through 19, including the three 2024 targets and the 13- and 19-qubit state exclusions. The paper uses algebraic certification over an extension allowing square roots. Its [archive](https://github.com/ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates) predates this integer-coordinate implementation. The table reports an upper bound of 249 at (19,5), so the first excluded dimension is 250.
* [Singh's 14-qubit result](https://doi.org/10.5281/zenodo.21874337), 10 August 2026, identified via [indexed abstract](https://globalresearchspace.com/space?star=W7202140708), already reports a proof including degeneracy. Lai, [Twisted Fourier Analysis of Quantum Weight Enumerators](https://arxiv.org/pdf/2610.37894), v1 dated 27 October 2026, Table II, Lemma 14 and Sections VII B–D report exclusions of [[14,3,5]] and [[17,6,5]], and surviving candidates at [[16,5,5]], [[17,3,6]] and [[18,4,6]]. Our 14-site proof uses the 47 integer spectra directly. The 16-site impure test uses a weight-four reference. We claim no priority for these tools or the purity restrictions.
* Sanchez, [Shadow packing and quotient hyperplanes for additive quantum stabilizer codes](https://pdfs.assets.alphaxiv.org/2612.shadow-quotient-quantum-boundsv2.pdf), December 2026, document version 1.1.0, §§3–7, treats related shadow collisions and geometric restrictions, with a different range of target lengths in Thm 5. Prior work on [the 13-site, five-logical-qubit stabilizer exclusion](https://arxiv.org/abs/0908.1348) is also relevant. This is a targeted prior-art review. It does not reproduce the external authors' machine runs.

Abstract-level recheck, 30 December 2026: the 2026 preprints `arXiv:2603.19901` (Anglès Munné and Huber) and `arXiv:2610.37894` (Lai) were confirmed to exist, and their abstracts confirm that both cover the overlapping code families. Only the abstracts were checked, not the full texts. All 350 records in this release remain tagged **N0** and no research priority is claimed.

## Comparison against the actual earlier study

The accessible [Foundation-0/math0 pull request 509](https://github.com/Foundation-0/math0/pull/509) was open at inspection. The head was [55cb41b8](https://github.com/Foundation-0/math0/blob/55cb41b855d23af0c30338d5c253f6edb6235f03/studies/qec-higher-distance-exact-sdp/REPORT.md), with portfolio digest `84711a5f68c4b8ec6580734efca88676bd677e46eea2f0346def9fefde05ccf6`. The PR diff and its master table, cross-checked against the 23 local predecessor filenames, determine the exclusion list. The separately named public mirror returned HTTP 404 via the GitHub integration. No assertion of byte identity with that mirror is made.

| Scope | D | Method | Earlier exclusions in (n,K,d) notation |
|---|---:|---|---|
| general_quantum | 2 | LP | (4,1,3), (5,3,3), (6,3,3), (7,4,3), (8,10,3), (9,14,3), (10,25,3), (11,54,3), (6,2,4), (7,2,4), (10,6,4), (11,8,4), (12,3,5) |
| general_quantum | 2 | SDP | (7,1,4), (8,9,3), (10,5,4) |
| general_quantum | 3 | LP | (3,4,2), (5,28,2), (4,2,3), (5,4,3), (6,10,3), (7,2,4), (9,16,4) |

All rank-one entries in this ledger require purity. The 23 exclusion tuples are disjoint from the present exclusions when indexed by $(D,n,K,d)$. Five earlier binary **positive control parameters** recur in the required lower endpoints, namely [[5,1,3]], [[6,1,3]], [[7,1,3]], [[8,3,3]] and [[6,0,4]]. These constructions were extracted from Grassl and validated afresh. The three earlier SDP exclusions were not self-dual stabilizer exclusions at lengths 8, 9 and 10. In fact those three lengths admit stabilizer states of distance four.

## Live table by threshold

For each d the endpoints are the greatest k whose displayed lower and upper distances respectively reach d. The dash means no such k. Zero is a self-dual state. The full array of individual distances is in `grassl.json`. All rows are binary. The range below includes the requested 8–22 interval.

| Scope | n | d=3 | d=4 | d=5 | d=6 | d=7 |
| --- | --- | --- | --- | --- | --- | --- |
| stabilizer | 1 | - | - | - | - | - |
| stabilizer | 2 | - | - | - | - | - |
| stabilizer | 3 | - | - | - | - | - |
| stabilizer | 4 | - | - | - | - | - |
| stabilizer | 5 | 1 | - | - | - | - |
| stabilizer | 6 | 1 | 0 | - | - | - |
| stabilizer | 7 | 1 | - | - | - | - |
| stabilizer | 8 | 3 | 0 | - | - | - |
| stabilizer | 9 | 3 | 0 | - | - | - |
| stabilizer | 10 | 4 | 2 | - | - | - |
| stabilizer | 11 | 5 | 2 | 1 | - | - |
| stabilizer | 12 | 6 | 4 | 1 | 0 | - |
| stabilizer | 13 | 7 | 4 | 1 | - | - |
| stabilizer | 14 | 8 | 6 | 2–3 | 0 | - |
| stabilizer | 15 | 9 | 6 | 3 | 0 | - |
| stabilizer | 16 | 10 | 7 | 4–5 | 2 | - |
| stabilizer | 17 | 11 | 9 | 4–6 | 2–3 | 1 |
| stabilizer | 18 | 11 | 9 | 6 | 2–4 | 1 |
| stabilizer | 19 | 12 | 9–10 | 6–7 | 2–5 | 1 |
| stabilizer | 20 | 13 | 10–11 | 6–8 | 4–6 | 1–3 |
| stabilizer | 21 | 15 | 11–12 | 7–9 | 5–7 | 1–4 |
| stabilizer | 22 | 15 | 12–13 | 8–10 | 6–8 | 2–5 |
| stabilizer | 23 | 16 | 13–14 | 8–11 | 6–9 | 2–6 |
| stabilizer | 24 | 17 | 14–15 | 10–12 | 6–10 | 3–7 |
| stabilizer | 25 | 18 | 15–16 | 11–13 | 6–11 | 5–8 |

## Every open distance cell

Each grouped row lists all k for which the lower distance is below d and the upper distance reaches d. This also handles a single page straddling two thresholds. Every listed k receives an exact two-point feasible vector and a CSS exclusion in the report. The CSS result applies only to stabilizers admitting a CSS presentation up to distance-preserving local Clifford operations and permutations.

| Scope | n | Threshold | Open k | Endpoint range |
| --- | --- | --- | --- | --- |
| stabilizer | 14 | 5 | 3 | 2–3 |
| stabilizer | 16 | 5 | 5 | 4–5 |
| stabilizer | 17 | 5 | 5, 6 | 4–6 |
| stabilizer | 17 | 6 | 3 | 2–3 |
| stabilizer | 18 | 6 | 3, 4 | 2–4 |
| stabilizer | 19 | 4 | 10 | 9–10 |
| stabilizer | 19 | 5 | 7 | 6–7 |
| stabilizer | 19 | 6 | 3, 4, 5 | 2–5 |
| stabilizer | 20 | 4 | 11 | 10–11 |
| stabilizer | 20 | 5 | 7, 8 | 6–8 |
| stabilizer | 20 | 6 | 5, 6 | 4–6 |
| stabilizer | 20 | 7 | 2, 3 | 1–3 |
| stabilizer | 21 | 4 | 12 | 11–12 |
| stabilizer | 21 | 5 | 8, 9 | 7–9 |
| stabilizer | 21 | 6 | 6, 7 | 5–7 |
| stabilizer | 21 | 7 | 2, 3, 4 | 1–4 |
| stabilizer | 22 | 4 | 13 | 12–13 |
| stabilizer | 22 | 5 | 9, 10 | 8–10 |
| stabilizer | 22 | 6 | 7, 8 | 6–8 |
| stabilizer | 22 | 7 | 3, 4, 5 | 2–5 |
| stabilizer | 23 | 4 | 14 | 13–14 |
| stabilizer | 23 | 5 | 9, 10, 11 | 8–11 |
| stabilizer | 23 | 6 | 7, 8, 9 | 6–9 |
| stabilizer | 23 | 7 | 3, 4, 5, 6 | 2–6 |
| stabilizer | 24 | 4 | 15 | 14–15 |
| stabilizer | 24 | 5 | 11, 12 | 10–12 |
| stabilizer | 24 | 6 | 7, 8, 9, 10 | 6–10 |
| stabilizer | 24 | 7 | 4, 5, 6, 7 | 3–7 |
| stabilizer | 25 | 4 | 16 | 15–16 |
| stabilizer | 25 | 5 | 12, 13 | 11–13 |
| stabilizer | 25 | 6 | 7, 8, 9, 10, 11 | 6–11 |
| stabilizer | 25 | 7 | 6, 7, 8 | 5–8 |

## Named examples

These are distance lookups at fixed (n,k), before applying any proofs from this release.

| Scope | n,k | d asked | Displayed distance | Reading |
| --- | --- | --- | --- | --- |
| stabilizer | [13,1](https://www.codetables.de/QECC.php?q=4&n=13&k=1) | 5 | 5 | achieved |
| stabilizer | [14,2](https://www.codetables.de/QECC.php?q=4&n=14&k=2) | 5 | 5 | achieved |
| stabilizer | [15,3](https://www.codetables.de/QECC.php?q=4&n=15&k=3) | 5 | 5 | achieved |
| stabilizer | [16,4](https://www.codetables.de/QECC.php?q=4&n=16&k=4) | 5 | 5 | achieved |
| stabilizer | [14,0](https://www.codetables.de/QECC.php?q=4&n=14&k=0) | 6 | 6 | achieved |
| stabilizer | [15,1](https://www.codetables.de/QECC.php?q=4&n=15&k=1) | 6 | 5 | table excludes |
| stabilizer | [16,2](https://www.codetables.de/QECC.php?q=4&n=16&k=2) | 6 | 6 | achieved |
| stabilizer | [17,3](https://www.codetables.de/QECC.php?q=4&n=17&k=3) | 6 | 5–6 | gap |
| stabilizer | [18,4](https://www.codetables.de/QECC.php?q=4&n=18&k=4) | 6 | 5–6 | gap |
| stabilizer | [19,5](https://www.codetables.de/QECC.php?q=4&n=19&k=5) | 6 | 5–6 | gap |
| stabilizer | [12,0](https://www.codetables.de/QECC.php?q=4&n=12&k=0) | 5 | 6 | achieved |
| stabilizer | [13,0](https://www.codetables.de/QECC.php?q=4&n=13&k=0) | 6 | 5 | table excludes |
| stabilizer | [14,1](https://www.codetables.de/QECC.php?q=4&n=14&k=1) | 6 | 5 | table excludes |
| stabilizer | [16,0](https://www.codetables.de/QECC.php?q=4&n=16&k=0) | 7 | 6 | table excludes |
| stabilizer | [17,1](https://www.codetables.de/QECC.php?q=4&n=17&k=1) | 7 | 7 | achieved |
| stabilizer | [18,2](https://www.codetables.de/QECC.php?q=4&n=18&k=2) | 7 | 6 | table excludes |
| stabilizer | [19,3](https://www.codetables.de/QECC.php?q=4&n=19&k=3) | 7 | 5–6 | table excludes |
| stabilizer | [20,4](https://www.codetables.de/QECC.php?q=4&n=20&k=4) | 7 | 6 | table excludes |

The shortest gapped additive target in the scan is the 14-site distance-five gap, already excluded in prior work. The general-code distance-five bound at length 17 is also strong enough to remove one power of two. Equality at the remaining upper endpoint is unresolved by the present proofs. For this reason and the exact 2026 precedents no N1 or N2 promotion is made.
