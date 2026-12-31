# Problem 5.1, line-all-even sets in three dimensions

**NEW_QUANTITATIVE_RECORD** relative to the located public prior art, checked 27 December 2026 UTC.

* Upstream `google-deepmind/formal-conjectures` at `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`.
* `FormalConjectures/Arxiv/2612.11566/LineAllEvenSets.lean`, `Arxiv.«2612.11566».smallest_non_planar_line_all_even`.
* The new unrestricted upper bound is **34**, improving the [36-point construction](https://github.com/octopus-sios/math-killer/blob/93fd87bac30e321f2a6ce8e2d5199244c09368e3/results/line-all-even-nonplanar-min/PROOF.md).
* With the [reported ten-point exclusion](https://github.com/the-omega-institute/trureturing/issues/42059), the current interval is **12 to 34**. The lower bound is external.
* Use `new` in [seeds.json](seeds.json). Place A at both heights −1 and 1 and B at height 0. The tetrahedral determinant is 16.
* Reading heights within each planar set by increasing y from 0 through 4, the x rows are
  * A = [[0,2,4,6],[],[2,4],[],[0,6]]
  * B = [[−1,0,2,4,6,7],[−1,7],[],[−1,1,5,7],[−1,0,1,5,6,7]]
* The 561 pairs give 145 secant directions, all even. Every nonsecant direction gives 34 lines.
* Integer minors and independent rational component counts agree. Lean 4.36.0 and `leanchecker --fresh` passed for the 34-point upper bound.
* Two independent enumerations give a sharp grid minimum of 34 with two minimizers among 4,095 cap choices and 9,992 surviving middle layers.
* Sharing one middle layer gives $m_d\le\min(16d-14,8d+14)$ for $d\ge3$. The second family uses the [known 38-point seed](https://doi.org/10.5281/zenodo.25633670). Both were tested through dimension six.
* The cap size lower bound of four is sharp for this repeated construction. The separate dimension bound gives $m_d\ge2d+2$, and $m_d\ge56(d+1)/25-11$ for $d\ge1000$.
* The grid and general dimension arguments are written proofs outside the Lean result. Global optimality and the separate hyperplane question remain open.
* No matching pending PR was found among 2,704 open PRs. See [triage](triage_log.md) for competing results, sources and limits of the priority check.
* Run `python3 -I -B run_all.py`. `SHA256SUMS` covers 26 files excluding itself.
