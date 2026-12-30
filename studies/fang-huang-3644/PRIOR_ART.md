# Fang-Huang 7.1 | source record and priority

## Primary text

The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/3644) was opened on 27 December 2026 and had zero comments when retrieved. Its body **already gives the prism-complement disproof**: for every \(m\ge7\) the graph \(H_m=\overline{C_m\square K_2}\) is connected and vertex-transitive, and the matching family beats the fixed-copy density because \(I_{14}=2\,390\,480>2^{21}\).

The issue body credits an unnamed claimant in that repository and describes its proof as awaiting independent review. This record relies on the public body itself.

I used [arXiv:2611.27793v1](https://arxiv.org/abs/2611.27793v1), Yijia Fang and Hao Huang, *Extremal Kₜ-intersecting graph families for large t*, 20 November 2026. Question 7.1 appears on printed page 21, with follow-up on page 22. The transcription below normalizes mathematical typography and line breaks.

> **Question 7.1.** For a connected graph \(H\), is it true that the maximum density of an \(H\)-intersecting family of graphs on vertex set \([n]\) for every \(n\ge |V(H)|\) is precisely \(2^{-e(H)}\), if and only if \(H\) is vertex-transitive?

The next paragraph singles out \(C_4\) and the possibility of a connected nontransitive example attaining equality. Question 7.2 concerns uniform hypergraphs. In §1 the general definition requires a copy in the common edges for every pair. There is no induced requirement or global common copy. The connectedness restriction belongs to 7.1.

Isolates in a target can always be added to an embedding when the host has enough vertices. The isolate invariance of the auxiliary function in §2 is a different condition.

* Conjecture 1.1 asks the clique bound for **all** integers \(n\ge t\ge2\). Theorem 1.2 supplies an absolute \(t_0\), then **all** \(n\ge t\ge t_0\), with equality only for a full fixed-clique family. The largeness condition concerns clique order.

* §§2-5 use a Fourier multiplier supported after transformation on clique-free graphs, a weighted contraction for \(t\le n\le t^{16}\), and interpolation of random quotients for larger orders. The complement of the symmetric difference includes the common edges. The quotient argument uses the fact that an image of a clique in a loopless graph preserves its order.

  Identifying two nonadjacent vertices can invalidate a direct extension to other targets. Theorem 6.1 gives density at most \(1/8\) for every odd-cycle-intersecting family for \(n\ge3\), with equality exactly at a fixed triangle. These results are background. The main counterexample uses none of their analytic estimates.

## What the other sources establish

Here \(N=\binom n2\) and \(\mu_p\) denotes independent edge inclusion with probability \(p\).

| Source and location | Result or limit of attribution |
|---|---|
| Simonovits-Sos, 1980 survey, §2 pp. 303-305 ([scan](https://real.mtak.hu/110466/1/simonovits1980.pdf)) | Their general structural convention drops isolates from intersections and tests membership in a specified graph class for distinct indices. Some problems there prescribe the entire intersection. Taking the upward class of triangle-containing graphs gives the containment convention for distinct pairs. The 1976 triangle question is attested by CFGS Conjecture 2, citing personal communication, and EFF §1. The [author bibliography](https://www.renyi.hu/~miki/download.html) identifies the Keszthely paper *Intersection theorems for graphs. II*, 1978, pp. 1017-1030. I did not authenticate a separate full text of that proceedings paper. |
| Chung-Frankl-Graham-Shearer, 1986 paper, pp. 34-36 ([author copy](https://mathweb.ucsd.edu/~ronspubs/86_03_intersection.pdf)) | Theorem 8 gives density at most \(2^{-n/2}\) if intersections have no isolated vertex on the full set, sharp for even \(n\). Theorem 9 bounds triangle intersection by \(2^{N-2}\) members. Conjectures 2 and 3 propose \(2^{N-3}\) for triangles and paths of **three edges**, respectively. The latter fails. The spanning condition matters for matchings. |
| Ellis-Filmus-Friedgut, [arXiv:1010.4909v4](https://arxiv.org/abs/1010.4909), JEMS 2012, Thms. 1.2, 1.4, §6.3 | All \(n\ge3\), triangle maximum \(2^{N-3}\), only full fixed-triangle families. Even odd-cycle intersection gives \(\mu_p\le p^3\) for \(0<p\le1/2\), with that equality case and a stability conclusion. Their agreement variant uses common present **or absent** edges. §6.3 reports Alon’s star-forest observation and Christofides’ density \(17/128\) on six vertices. Their \(P_3\) has three edges, called \(P_4\) here. |
| Berger-Zhao, [arXiv:2103.12671v2](https://arxiv.org/abs/2103.12671), JCTB 2023, Thm. 1.5 | For \(t=3,4\) and \(n\ge t\), cross-clique-intersecting families have product at most \(4^{N-\binom t2}\). Equality requires both to be the same full fixed-clique family. Stability bounds each symmetric difference by \(C_t\epsilon 2^N\) at relative loss \(\epsilon\). In particular the single-family \(K_4\) density is \(1/64\). |
| Mani-Zhang, [May 2025 manuscript](https://math.mit.edu/research/highschool/primes/materials/2024/Mani-Zhang.pdf), Thm. 1.8 and Appendix A | Despite the hypergraph title, Thm. 1.8 explicitly gives the graph \(K_5\) bound \(2^{N-10}\) and fixed-copy equality for all \(n\ge5\). I did not rerun its computations. |
| Keller-Lifshitz, [arXiv:1609.01884v2](https://arxiv.org/abs/1609.01884), Prop. 1.4 | For each fixed \(H\) and \(1/2<p<1\), there are families of measure at least \(1-\exp(-n^2/C(p,H))\) for large \(n\). This does not include \(p=1/2\). The [published record](https://doi.org/10.1137/18M1220765) and manuscript have two authors. I could not substantiate a Keller-Lifshitz-Xu attribution for the proposed result. Berger-Zhao also cite **Ellis**, Keller and Lifshitz for a stability transfer. |
| Alon-Spencer, *The Probabilistic Method*, 3rd ed. (2008), p. 271 per Han-Wang §1. Fang-Huang cite the 4th ed. (2016) without a page number | I verified the mathematical attribution indirectly through EFF §6.3, Fang-Huang p. 2 and Han-Wang pp. 1-3. I did not obtain the book page itself. For fixed star forests with an edge the optimal densities tend to \(1/2\). Alon conjectured an absolute gap from \(1/2\) otherwise. |
| Gillott, [arXiv:2606.30351v1](https://arxiv.org/abs/2606.30351), Thm. 3.2. Han-Wang, [arXiv:2609.13145v2](https://arxiv.org/abs/2609.13145), Thm. 1.1 and Construction 1 | Gillott gives a uniform positive gap for cycle intersection. Han-Wang give an absolute \(\epsilon>0\) for every \(n\) and every \(P_4\)-intersecting family, density at most \(1/2-\epsilon\). Their introduction explains the reduction and gives a star-forest construction. This asymptotic dichotomy concerns a different threshold. |
| Sason, [AIMS Mathematics 2025](https://doi.org/10.3934/math.2025290), Def. 2, Prop. 7 | For nonempty \(H\), the general upper bound is \(2^{-(\chi(H)-1)}\) in density. |
| Balogh-Linz, [arXiv:2104.00778v4](https://arxiv.org/abs/2104.00778), Thms. 11-12 and §6 | For complete multipartite targets with one part of size \(t\) and the rest totaling \(s\ge1\), the proof gives a strict improvement when \(t>2^{2s}-2s-1\), using \(t+3s\) vertices and thus every larger host. This includes \(K_{s,t}\). |
| Hamrick-Hu, [arXiv:2510.18064v2](https://arxiv.org/abs/2510.18064), Thms. 1.2, 2.1 and Prop. 2.3 | For the same multipartite notation, \(t\ge2^s\), every \(n\ge s+t+2\), the ratio to the fixed-copy density is at least \(((t+2)(2^s-1)+1)/2^{2s}>1\). Their general proposition counts certain unions of fixed-copy extensions. They record the six-vertex Christofides example. |

## Priority boundary

**N0** for the negative answer, including the family of all prism complements \(H_m=\overline{C_m\square K_2}\) for \(m\ge7\) with \(I_{14}=2\,390\,480>2^{21}\). Priority belongs to the public issue linked above, opened 27 December 2026, which predates this work. **N1_provisional** for the extensions and bounded results identified in the report.

Searches by title, author, transitivity, prism, paw and question number plus the issue repository did not establish priority for those refinements. This is no exhaustive novelty claim. The 1978 proceedings and the book limitations above concern historical attribution only.
