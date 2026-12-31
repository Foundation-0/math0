# Literature and bounds ledger

**Cutoff and access date · 30 December 2026.** The focus is the selected finite-length cells, neighboring live gaps and the techniques that bear on them. This is a search-based snapshot. No search can certify absence of competing work, especially for recent repository uploads. “Exact” describes an analytic argument, a finite construction or an author's stated exact certificate.

External Lean, SAT and SDP archives have not all been replayed. Rechecks performed here are identified explicitly. The [main report](REPORT.md) gives the proven upper bounds and the priority tally.

## Scope and source map

* General $((n,K,d))_q$ means a complex subspace of dimension $K$, allowing degeneracy. For additive $[[n,k,d]]_q$ the dimension is $q^k$. The self-dual $k=0$ and pure-state convention requires vanishing low-weight expectations. AME is $(d-1)$-uniform for $d=\lfloor n/2\rfloor+1$.

* [Grassl's home page](https://www.codetables.de/main.html) describes the 2024-05-24 extension to 256 qubits and 100 sites for local dimensions 3, 4, 5, 7 and 8. The [QECC form](https://www.codetables.de/QECC/index.html) takes **squared** field size in its URL. The detail pages explicitly give additive-code distances. I found no corresponding general arbitrary-$K$ Grassl table for $q=2,3,4$.

The [separate quantum-code table](https://huberfe.github.io/quantum-code-bounds/sdp.html) lists qubit dimensions through 19 and reflects the March evidence below. Its odd-length distance-two column misses later improvements.

* The [Huber-Wyderka AME table](https://huberfe.github.io/ame) and its [cell data](https://huberfe.github.io/table.html) provide a construction and exclusion index. Blank cells do not imply impossibility.

I cross-checked December updates against papers, [Open Quantum Problems E14](https://open-quantum-problems.vercel.app/p/E14), the [QIQCOP ququart entry](https://qiqc-op.com/problem/op_b08ad9d4371ed0cb/) and [Formal Conjectures problem 35](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/35.lean). I used these catalogs to locate primary evidence.

* Searches included arXiv, publisher pages, Zenodo metadata via DataCite, aiXiv, Hexagon, alphaXiv, public GitHub code and issue references.

In [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/tree/44384305b4e970d5fef5c0b8ed582c65a3b32404) I located the [seven-qubit problem](https://github.com/lefttosolve2/open-math-agents/blob/44384305b4e970d5fef5c0b8ed582c65a3b32404/content/physics/problems/maximum-seven-qubit-distance-two-code.json).

The same repository holds the [AME(8,4) reduction](https://github.com/lefttosolve2/open-math-agents/blob/44384305b4e970d5fef5c0b8ed582c65a3b32404/reductions/OpenQuantumProblem35.ame_8_4_open.R1.lean). No stronger finite odd-length bound was found there. Searches used both “distance two” and “distance-two”, “partial trace”, “odd length”, “impure”, “Terwilliger”, “rational”, target numbers and author names.

The [DataCite title search](https://api.datacite.org/dois?query=titles.title%3A%28%22distance-two%22%20AND%20%22quantum%22%29&sort=-created) identified the 27 December revision used here. The Zenodo REST endpoint returned HTTP 429 during this survey. DOI metadata and the full paper were available through other linked endpoints.

* **Decision.** The closest one-integer questions include $K=25$ at $(7,2)$, $K=3$ at $(7,3)$, $K=13$ at $(9,3)$, unrestricted AME$(11,3)$ and AME$(8,4)$. The seven-site distance-two and eight-ququart cases have documented relaxation barriers. The odd-length pure/general gap in the December work provided a concrete way to improve integer bounds on the general problem.

No priority claim rests on a floating-point infeasibility status.

## Additive table checks

The dates below are the “last modified” dates returned with the constructions. The distance intervals are page values. A later update is shown separately where applicable.

| $q$ | $[[n,k]]$ lookup | Distance | Date | Scope or use |
|---:|---|---:|---|---|
| 2 | [5,1](https://www.codetables.de/QECC.php?q=4&n=5&k=1) | 3 | 2005-06-24 | five-qubit perfect code |
| 2 | [6,0](https://www.codetables.de/QECC.php?q=4&n=6&k=0) | 4 | 2005-06-27 | AME$(6,2)$ |
| 2 | [7,1](https://www.codetables.de/QECC.php?q=4&n=7&k=1) | 3 | 2005-06-30 | gives $K=2$ |
| 2 | [8,3](https://www.codetables.de/QECC.php?q=4&n=8&k=3) | 3 | 2005-06-24 | gives $K=8$ |
| 2 | [9,3](https://www.codetables.de/QECC.php?q=4&n=9&k=3) | 3 | 2005-06-24 | $K=8$, surpassed by 12 |
| 2 | [10,4](https://www.codetables.de/QECC.php?q=4&n=10&k=4) | 3 | 2005-06-24 | $K=16$, surpassed by 24 |
| 3 | [8,0](https://www.codetables.de/QECC.php?q=9&n=8&k=0) | 4 | 2020-11-16 | 3-uniform |
| 3 | [10,0](https://www.codetables.de/QECC.php?q=9&n=10&k=0) | 6 | 2008-01-23 | AME$(10,3)$ |
| 3 | [11,0](https://www.codetables.de/QECC.php?q=9&n=11&k=0) | 5 | 2020-11-17 | additive 4-uniform |
| 3 | [11,2](https://www.codetables.de/QECC.php?q=9&n=11&k=2) | 4-5 | 2008-01-23 | Sanchez reports 4 exactly |
| 3 | [15,0](https://www.codetables.de/QECC.php?q=9&n=15&k=0) | 6-8 | 2008-01-23 | superseded by 7 |
| 4 | [7,1](https://www.codetables.de/QECC.php?q=16&n=7&k=1) | 3 | 2024-06-07 | unrestricted $((7,4,4))_4$ unresolved |
| 4 | [8,0](https://www.codetables.de/QECC.php?q=16&n=8&k=0) | 4 | 2024-06-07 | additive 3-uniform |
| 4 | [12,0](https://www.codetables.de/QECC.php?q=16&n=12&k=0) | 6 | 2010-05-11 | 5-uniform |

For odd binary length the best stabilizer dimension at distance two is $2^{n-3}$. Two independent checks saturating the Singleton ceiling would have to be independent on every site to detect all single-site Paulis, which gives an odd number of local anticommutations. A weight-one stabilizer would instead factor off a qubit and violate Singleton on the remainder.

The lower bound follows by adjoining a fixed qubit to the even-length code. See [Rigby et al., Section III A, discussion of Eq. 41](https://arxiv.org/pdf/1907.04537) for the odd-length ceiling. Neither this argument nor additive table interpolation caps a general nonadditive code.

## Binary dimensions before this work

**December comparison.** $R$ is the integer Rains ceiling after excluding equality where applicable. $X$ and $Q$ are Xiang's general cubic and pure quadratic ceilings. $T$ records a stronger pure three-copy bound only where supplied. The comparison script recomputes $X$ by integer arithmetic.

The $L$ column includes the extra word in the 2007 graphical family even where later tables print the smaller Smolin-Smith-Wehner number.

| $n$ | Best $L$ located | $R$ | $X$ general | $Q$ pure | $T$ pure |
|---:|---:|---:|---:|---:|---:|
| 9 | 100 | 111 | 109 | 109 | 108 |
| 11 | 416 | 460 | 450 | 449 | 446 |
| 13 | 1587 | 1877 | 1837 | 1836 | none |
| 15 | 6476 | 7606 | 7461 | 7457 | none |
| 17 | 26334 | 30719 | 30184 | 30174 | none |
| 19 | 106762 | 123790 | 121815 | 121789 | none |
| 21 | 431911 | 498073 | 490771 | 490698 | none |
| 23 | 1744436 | 2001826 | 1974718 | 1974502 | none |
| 25 | 7036531 | 8039082 | 7938031 | 7937377 | none |

Sources are [Rains, Thms. 2-4](https://arxiv.org/pdf/quant-ph/9704043), [Xiang v2, Table 2](https://aixiv.online/pdf/2612.03867), [Rigby et al.](https://arxiv.org/abs/1907.04537), [SSW](https://arxiv.org/abs/quant-ph/0701065) and [Yu et al., Fig. 1(c)](https://arxiv.org/pdf/0709.1780). For $n=2m+1$, $x=K/4^{m-1}\ge1$, Xiang's necessary general polynomial is

$$
 (12m^3-8m^2)x^3-(18m^4+33m^3-30m^2)x^2+
 (36m^4+12m^3-3m^2-18m+2)x-(36m^3-30m^2)\ge0 .
$$

Its pure counterpart is $4mx^2-(6m^2+15m-2)x+6m(2m+1)\ge0$. The report extends this latter obstruction to general codes near the ceiling, then strengthens it at selected fixed ranks.

After the December audit the strongest located general priors are 108 at $n=9$ (Physics Commons issue 4203 and Nie v2.0, ledger rows below), then 444, 1815, 7379, 29879 and 120669 at $n=11$ to $19$ (Nie v2.0), and the $X$ values at $n=21,23,25$.

The certificates in this study prove 108, 449, 1835, 7453, 30159, 121737, 490511, 1973833 and 7934974, so they improve the located prior only at $n=21,23,25$; at $n=9$ to $19$ they are independent proofs of equal or weaker bounds.

**Neighboring cells.** The following is the March 2026 [Anglès Munné-Huber Table 1](https://arxiv.org/pdf/2603.19901) baseline for $d\ge3$. Each range means construction-upper bound. Zero uses their self-dual convention. This table is a dated comparison. A complete refresh of lower bounds outside the target set was beyond the survey.

| $n$ | $d=3$ | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 2 | 1 | 0 | 0 | 0 | 0 |
| 7 | 2-3 | 0 | 0 | 0 | 0 | 0 |
| 8 | 8 | 1 | 0 | 0 | 0 | 0 |
| 9 | 12-13 | 1 | 0 | 0 | 0 | 0 |
| 10 | 24 | 4 | 0 | 0 | 0 | 0 |
| 11 | 32-42 | 4-7 | 2 | 0 | 0 | 0 |
| 12 | 64-89 | 16-20 | 2 | 1 | 0 | 0 |
| 13 | 128-204 | 20-40 | 2-3 | 0 | 0 | 0 |
| 14 | 256-295 | 64-102 | 4-9 | 1 | 0 | 0 |
| 15 | 512-580 | 64-138 | 8-18 | 1 | 0 | 0 |
| 16 | 1024-1170 | 128-256 | 32-42 | 4-6 | 0 | 0 |
| 17 | 2048-2145 | 512 | 32-59 | 4-8 | 2 | 0 |
| 18 | 2048-4096 | 512-921 | 64-113 | 16-22 | 2 | 1 |
| 19 | 4096-7420 | 1024-1804 | 128-249 | 32-47 | 2-3 | 0 |

Restricting to **pure** codes, Eq. (40) gives upper bounds $(n,d,U)$ of $(6,3,1),(11,3,41),(14,3,290),(14,5,8),(15,4,135),(17,5,57),(19,3,7314)$. In particular a six-qubit dimension-two distance-three code must be impure. The paper's prose calls $(19,249,5)$ an improved bound. Its table is an upper bound of 249, so the excluded dimension is 250. I used the table interpretation.

The [nine-qubit distance-three catalog entry](https://qiqc-op.com/problem/op_0d6ac674da115857/) also distinguishes the exhaustive CWS restriction from the unrestricted $12$-$13$ interval. The [distance-two entry](https://qiqc-op.com/problem/op_0af3e22238a42d74/) was edited 27 November and its upper bound 111 predates the December cubic.


## Primary results and archives

### Weight enumerators, constructions and finite binary bounds

| Date | Source | Result and scope |
|---|---|---|
| 1997 | [Knill-Laflamme](https://doi.org/10.1103/PhysRevA.55.900), [Shor-Laflamme](https://doi.org/10.1103/PhysRevLett.78.1600) | Exact subspace correction and detection conditions, two enumerators and the MacWilliams relation. No stabilizer assumption. |
| 1998-07 | [Rains, Quantum Weight Enumerators](https://arxiv.org/abs/quant-ph/9612015) | General enumerator and unitary-enumerator identities, including the distance test. [Calderbank, Rains, Shor and Sloane](https://doi.org/10.1109/18.681315) separately tabulate additive qubit codes. |
| 1999-01 | [Rains, Quantum codes of minimum distance two](https://doi.org/10.1109/18.746807) | Exact general $K\le4^{m-1}(2-1/m)$ at $n=2m+1$, excludes equality at $n=2^i+1$, $i\ge3$. Pure family $K=3\cdot2^{2m-3}$ for $m\ge2$. Even lengths attain $2^{n-2}$. |
| 1999-11 | [Rains, Quantum shadow enumerators](https://doi.org/10.1109/18.796376) and [preprint](https://arxiv.org/abs/quant-ph/9611001) | Exact binary spin-flip inequalities for general codes, including degenerate ones. |
| 2000 | [Rains, Polynomial invariants of quantum codes](https://arxiv.org/abs/quant-ph/9704042) | Permutations on copies and local-unitary invariant polynomials. |
| 1997 | [Rains, Hardin, Shor and Sloane](https://doi.org/10.1103/PhysRevLett.79.953) | Explicit $((5,6,2))_2$. Its upper bound is the $m=2$ Rains value. |
| 2007-03-20 v2 | Smolin, Smith and Wehner | Exact nonadditive single-erasure construction of dimension $(2^{2m}-\binom{2m}{m})/2$ for odd $2m+1$. |
| 2007-04-17, published 2008 | [Yu, Chen, Lai and Oh](https://doi.org/10.1103/PhysRevLett.101.090501) | Explicit $((9,12,3))_2$. General optimum could still be 13. |
| 2007-09-12 | [Yu, Chen and Oh, Graphical Quantum Error-Correcting Codes](https://arxiv.org/abs/0709.1780) | Three authors on this paper. Fig. 1(d) gives $((10,24,3))_2$, Fig. 1(c) and Eq. (6) improve the SSW dimension by one for $n=4j+1$. Exact construction. The optimality claim for dimension 24 is checked here by a dual at 25. |
| 2007-09-27 v4, published 2009 | [Cross, Smith, Smolin and Zeng](https://arxiv.org/abs/0708.1021) | CWS standard form and exact graph-basis translation. Eq. (24) gives the five-qubit words. The ten-qubit double-ring example in this paper has size 20. |
| 2009-01-10 | [Yen and Hsu](https://arxiv.org/abs/0901.1353) | Numerical graph-code searches for distance two including 5 and 7. No unrestricted exclusion of dimension 25 at seven sites follows. |
| 2019-10-05 v2 | [Rigby, Olivier and Jarvis](https://doi.org/10.1103/PhysRevA.100.062303), [source with ancillary data](https://arxiv.org/src/1907.04537) | Heuristic CWS search, explicit lower witnesses at $(9,100,2)$, $(11,416,2)$, $(13,20,4)$. The former two are independently verified here. Optimality is separate. |
| 2024-08-19, v2 2025-09-10 | [Anglès Munné, Nemec and Huber](https://arxiv.org/abs/2408.10323), [code](https://github.com/ganglesmunne/SDP_bounds_for_quantum_codes) | Complete state-polynomial hierarchy, Lovász relaxation, $H(n,4)$ Terwilliger reduction. Numerical high-precision exclusions of pure $(7,1,4)$ and unrestricted $(8,9,3),(10,5,4)$ in Appendix B. |
| 2026-03-20 | [Anglès Munné and Huber](https://arxiv.org/abs/2603.19901), [certificate repository](https://github.com/ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates) | Exact certificates for the preceding three exclusions and further bounds through 19, including impossibility of 5-uniform 13-qubit and 7-uniform 19-qubit states. Authors use [ClusteredLowRankSolver.jl](https://github.com/nanleij/ClusteredLowRankSolver.jl). These cells cannot justify N1 here. |
| 2026-12-09 | [C. Xiang, Zenodo 25004278](https://doi.org/10.5281/zenodo.25004278), [paper](https://aixiv.online/pdf/2612.03139), [Lean and certificate files](https://github.com/xccElephant/quantum-code-7-25-2-lean) | Excludes general $((7,26,2))_2$, leaving $24$-$25$. [Open Quantum Problems](https://open-quantum-problems.vercel.app/contributors) records a formal proof. |
| 2026-12-11, v2 2026-12-27 | [C. Xiang, Zenodo 25692229](https://doi.org/10.5281/zenodo.25692229), [concept DOI](https://doi.org/10.5281/zenodo.25102013), [Hexagon](https://hexagonmath.org/2612.01318v2), paper used (aiXiv 2612.03867), [code](https://github.com/xccElephant/odd-n-binary-quantum-codes) | Exact general cubic, pure quadratic and four exact rational pure three-copy exclusions, as tabulated above. At $q\ge3$ the paper supplies a feasible two-copy enumerator at the distance-two Singleton ceiling. Feasibility does not construct a code. |
| 2026-12-20 | [Physics Commons issue 4203](https://github.com/OpenRSI-Foundation/physics-commons/issues/4203), [pinned proof](https://github.com/DTitovAI/physics-commons-research/tree/5d6b27c1ee4f0d634443f31dbdf78986297a32c9/pc-90463-signed-complement) | Claims general $K_{\max}(9,2)_2\le108$ (impure and nonadditive included) by a signed partial-trace complement and 24 integer Gram factors. Unrefereed. Pre-empts detect09. |
| 2026-12-27 v2.0 | [Z. Nie, odd-distance-two-variance](https://github.com/GhoulRabbit/odd-distance-two-variance/tree/v2.0) | Claims general bounds 108, 444, 1815, 7379, 29879, 120669 at $n=9$ to $19$ (arbitrary one-qubit marginals, nonadditive allowed); no finite bound at $n\ge21$. Unrefereed. Pre-empts detect09 to detect19. |
| 2026-12-29 | [Physics Commons issue 12435](https://github.com/OpenRSI-Foundation/physics-commons/issues/12435) | Pure or low-bias nine-qubit codes: $K\le107$. States that the unrestricted bound remains 108. |
| 2026-12-15 | [G. Xiang, Zenodo 25237244](https://doi.org/10.5281/zenodo.25237244) | Lean structural restrictions and integer certificates for $((7,3,3))_2$. Existence left open. |
| 2026-12-18 v3 | [C. Xiang, Hexagon 2612.03946](https://hexagonmath.org/2612.03946v3) | Exact assignments at $K=25$ to several seven-qubit relaxations, both pure and biased. This establishes a barrier for those tests. Existence remains open. |
| 2026-12-24 | [A. Houlberg, aiXiv 2612.10211, Table 1](https://aixiv.online/pdf/2612.10211) | Reports rational Lean-verified general $K_{\max}(20,7)\le10$, $(20,4)\le3657$, $(22,5)\le1499$, $(22,3)\le53999$ and nonexistence of a **pure** $((25,1,10))_2$. Corresponding shadow LP ceilings 11, 4025, 1710, 56433. Primal numerical probes in this source are not code constructions. |

**Construction replay.** For the two Rigby witnesses, [audit_comparisons.py](audit_comparisons.py) uses the first records with graph6 strings `H@O__^M` and `J???_OCG~w?` in `anc/symCodes.txt`. Vertices are indexed from the least significant bit, reversing the source labels in their fixed width. Each set bit of the packed integer denotes one classical label.

The downloaded arXiv source archive had SHA-256 `f4dbc071bfa8e101bda72f41f776eaac09ae4cfdd273ddaca11b440fadc7ea68`. For Yu, Chen and Oh's Fig. 1(d), the four horizontal pairs from top to bottom are 0-1, 2-3, 4-5 and 6-7, with left and right hubs 8 and 9. The graph and labels enter the script as candidate witnesses only. Every allowed error shift is checked.

### Further scope checks

* [Hashimoto, Zenodo 24624905](https://doi.org/10.5281/zenodo.24624905), 2026-11-28, reports 397 pure stabilizer parents for $q\in\{2,3,4,5,7,8\}$, 1,654 improved lower entries and 18 closures.

[Kocupyr, Zenodo 25249416](https://doi.org/10.5281/zenodo.25249416), 2026-12-15, reports 399 exact duals giving 1,355 binary stabilizer upper-table improvements, including degenerate stabilizers, relative to the author's Grassl transcription. These deposits concern table entries with restricted scope.

* [Zhang and Chen](https://arxiv.org/abs/2611.35732), 2026-12-10 v2, give asymptotic spectral improvements to quantum LP bounds. [Rudd](https://doi.org/10.5281/zenodo.25442404), 2026-12-20, concerns physical gate paths for pure codes of distance at least five. [C.

Xiang](https://doi.org/10.5281/zenodo.25691774), 2026-12-27, concerns permutation-invariant codes. [Distcert](https://arxiv.org/abs/2612.45820), indexed 2026-12-30, concerns CSS distance certification. None of these is an unrestricted bound for the odd-length distance-two targets used here.


* Additional seven-site records include [DFR's omnibus](https://doi.org/10.5281/zenodo.24882451), 2026-12-05, and [standalone paper](https://doi.org/10.5281/zenodo.25634465), 2026-12-25, reporting the same general upper bound 25. [C.

Xiang's revised SOS archive](https://doi.org/10.5281/zenodo.25714809), 2026-12-28, still leaves 25 unresolved. [Tiwari](https://doi.org/10.5281/zenodo.24847230), 2026-12-05, gives 24 for pair-diagonal and 22 for a fixed nontrivial product-Pauli eigenspace. [Y.

Yu](https://doi.org/10.5281/zenodo.24628495), 2026-11-28, decodes Yen-Hsu's figure at 24, not 26. [Das on mixed spin support](https://doi.org/10.5281/zenodo.24754997) and [the isotropic branch](https://doi.org/10.5281/zenodo.24754613), 2026-12-02, constrain dimension three at distance three without excluding every subspace.

## AME and uniformity

**Exact two-copy replay.** Inside Scott's original necessary window (even $n\le 2q^2-2$, odd $n\le2q(q+1)-1$), a direct scan over the number of antisymmetric factors gives the following exclusions. See [comparisons.txt](comparisons.txt). Outside that window Scott already excludes AME.

| $q$ | Some negative swap product inside the window | Other conclusions |
|---:|---|---|
| 2 | 4, 9, 11 | Exists at 2, 3, 5, 6. The seven-party impossibility needs more than the averaged two-copy conditions. |
| 3 | 8, 12-14, 16, 17, 19, 21, 23 | Exists at 2-7, 9, 10. Fifteen excluded by the December three-copy proof. The only remaining general AME question located is 11. |
| 4 | 12, 16, 20, 24-26, 28-30, 33, 37, 39 | Exists at 2-7, 9, 10, 11. The unmarked cells of the Huber-Wyderka table inside Scott's window are 8, 13-15, 17-19, 21-23, 27, 31, 35. Their status may differ in later work. |

The closest uniformity intervals are $4\le k_{\max}(11,3)\le5$ and $3\le k_{\max}(8,4)\le4$. At $(15,3)$ the newer construction and general exclusion imply $k_{\max}=6$. At the control sites $(4,2),(8,3),(12,4)$ the maxima are 1, 3 and 5. A positive-size pure code of distance $d$ provides $(d-1)$-uniform codewords. A general impure code need not.

| Date | Source | Verified scope of the result used for comparison |
|---|---|---|
| 2004 | [Scott](https://doi.org/10.1103/PhysRevA.69.052330) | Analytic purity and weight bound, with original endpoints as above. |
| 2015 | [Grassl-Rötteler](https://arxiv.org/abs/1502.05267) | Small-field quantum MDS constructions, including the examples indexed for nine and ten ququarts. |
| 2017 | [Huber, Gühne and Siewert](https://arxiv.org/abs/1608.06228), [PRL](https://doi.org/10.1103/PhysRevLett.118.200502) | Analytic exclusion of arbitrary AME$(7,2)$ by marginal and Pauli consistency. |
| 2018 | [Huber, Eltschka, Siewert and Gühne](https://arxiv.org/abs/1708.06298), [journal](https://doi.org/10.1088/1751-8121/aaade5) | Local-unitary enumerators, generalized shadow identities and explicit AME tests in Eqs. (45)-(50), Fig. 2. The three AME certificates here are N0. |
| 2020-06-18 | [Huber and Grassl](https://quantum-journal.org/papers/q-2020-06-18-284/) | General quantum MDS codes are pure. Even-party AME is equivalent to the corresponding one-logical-qudit reduction. |
| 2023-11-29 v2 | [Shi, Ning, Zhao and Zhang](https://arxiv.org/abs/2310.06378) | Analytic and enumerator upper bounds. Table I gives qutrit $k\le3$ at 6-8, $\le4$ at 9, $\le5$ at 10-13, $\le6$ at 14, $\le7$ at 15-18. Table II gives ququart $k\le29$ at 60-63 and $\le75$ at 158-161. These are upper statements. |
| 2025-03-04 | [Ning, Shi, Luo and Zhang](https://arxiv.org/abs/2503.02222) | LP bounds for uniform states. At $q=4$ Tables I and III exclude defects 1 through 4 starting at even lengths 66, 100, 144, 190 and odd lengths 83, 125, 169, 215 respectively. Defect means $\lfloor n/2\rfloor-k$. Table IV's rounded asymptotic constants are not finite certificates. |
| 2026-03-23 v2 | [Cha](https://arxiv.org/abs/2603.13442) | Stabilizer AME factor reduction for composite dimensions. It cannot exclude arbitrary AME$(8,4)$. |
| 2026-06-01 | [Zeng and Zhang](https://arxiv.org/abs/2606.01943) | Theorem 1.3 gives analytic maximum lengths $2(l+1)q^2+2(l-1)$ for even lengths and $2(l+1)q^2+2(l+1)q+2l-1$ for odd lengths at defect $l$. |
| 2026-08-02 | [Shi, Zhang, Zhao and Li](https://arxiv.org/abs/2608.01011) | Seven-party AME exists precisely for local dimension at least three. This is an existence statement for states. |
| 2026-11-13 v2 | [Hontarenko and Życzkowski](https://arxiv.org/abs/2609.11796) | Stabilizer AME on 2 through $2q$ parties for odd prime powers $q$. |
| 2026-11-27, posted 2026-12-16 | [B. Sanchez](https://doi.org/10.5281/zenodo.24603361), [paper](https://www.alphaxiv.org/abs/2612.qutrit-stabilizer-codes-ame), [code](https://github.com/Brsanch/qutrit-stabilizer-ame/releases/tag/v1.0.1) | Reports $d_{\max}([[11,2]]_3)=4$ including impure stabilizers, a $[[15,0,7]]_3$ construction and no stabilizer AME$(15,3)$. The paper notes missing original clause-check details for two pure subcases. The accompanying floating SDP diagnostics do not settle the general-code questions. |
| 2026-12-01 to 02 | [Jung](https://www.transoperability.com/research/074/), [0xVora](https://doi.org/10.5281/zenodo.24740595) | Moment consistency and restricted obstructions at AME$(8,4)$, including the necessary weight vector $(1,0,0,0,0,840,4620,21000,39075)$. These tests do not supply a general exclusion. |
| 2026-12-19 | [Ning, Shi, Zhang and Ling](https://arxiv.org/abs/2612.31922) | Approximate uniformity. No approximate witness was substituted for an exact state. |
| 2026-12-22 | [Pandya](https://arxiv.org/abs/2612.37243), [full text, concurrent-work note](https://arxiv.org/pdf/2612.37243) | General AME$(15,3)$ impossible. Ordinary and partially transposed three-copy tests give $-775168/729$. The note credits a concurrent 18 December MathWorkbench/felayerlatos argument with the same value. Theorem 2 sharpens the odd ceiling to $2q(q+1)-3$ and, for $q>2$, the even ceiling to $2q^2-4$. |
| 2026-12-25 revision | [Mergen, Two- and Three-Copy Invariant Tests](https://www.gokhanmergen.com/agentic-information-theory/papers/ame-states-invariant-barriers.html) | Reports exact rational PSD feasibility over 190 blocks at AME$(8,4)$ for the stated invariant three-copy tests, including whole-copy transposes. A relaxation barrier does not prove AME existence. |
| 2026-12-28 v4 | [Wójcik, Makuta, Bruzda and Augusiak](https://arxiv.org/abs/2603.18193) | Canonical graph states over $\mathbb Z_q$ for even $q$ cannot be AME on $4j$ sites. This restriction does not cover all states or all possible finite-field graph conventions. |

**Reading rule.** Neither an empty search result, a solver timeout, a nonnegative enumerator, a positive semidefinite moment assignment nor a code search confined to one ansatz certifies an unrestricted optimum. Only the exact rank exclusions and independent construction checks in the companion report are new computations here.

