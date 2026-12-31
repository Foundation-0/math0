# Comparison and literature search

The comparison uses Stanisław Radziszowski, [Small Ramsey Numbers, revision 18](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf), dated 24 April 2026. The downloaded PDF has SHA-256 digest
`9519a676ee381f02f03269c22e3f101162b2fdcc9d432e4103cb1192fdff91bc`.

## Reading the two tables

In §3.1, Table IIIa on page 16, a top entry is a lower bound and a bottom entry an upper bound. The entries in the $J_5$ row under $J_8,J_9$ are 66 to 91 and 69 to 136. The $J_6,J_7$ entry is 66 to 124. Reading down the $J_5$ column gives 69 to 117 in the $K_8$ row and 75 to 169 in the $K_9$ row.

Section 6.3.3(a) on page 64 gives 52 to 66 for $R(C_4,K_4,K_4)$ and 87 to 177 for $R(C_4,C_4,K_4,K_4)$. The three-colour entry occurs again in §6.5(d) on page 68. It counts once.

## Earlier constructions

[Goedgebeur and Van Overberghe, Theorem 11 and Tables 1 and 2](https://arxiv.org/abs/2107.04460) identify the unique 64-vertex extremal graph for $R(J_5,J_7)$ and give several other bounds. [Van Overberghe, §3.4](https://libstore.ugent.be/fulltxt/RUG01/002/836/320/RUG01-002836320_2020_0001_AC.pdf#page=42) also discusses the consequences of reusing that graph.

[Xu, Shao and Radziszowski, Theorems 1 and 2](https://www.cs.rit.edu/~spr/PUBL/paper56.pdf) describe the product construction and a one-vertex extension of the 85-vertex graph. They give the two lower endpoints on page 64. [Boza and Radziszowski](https://arxiv.org/abs/2311.13582) give the two upper endpoints.

## Checks through 27 December 2026

The search covered the survey, indexed papers and preprints, with particular attention to 2024 through 2026. Queries used both $J_k$ and $K_k-e$, the five pairs of orders, complete graphs missing one edge, affine polar graphs, quadrilateral Ramsey numbers and the two explicit lists of square and clique targets. Separate searches covered the complete bipartite, book and wheel cases.

* [Wesley on small multicolour numbers](https://arxiv.org/abs/2509.03784) treats the nearby targets $(K_4,J_4,J_4)$ and $(K_3,K_4,C_4,C_4)$. Neither matches a target in the comparison.

* [Lidický, McKinley, Pfender and Van Overberghe](https://arxiv.org/abs/2407.07285), [Wesley on books](https://arxiv.org/abs/2410.03625) and [the 2026 paper on graphs with a centre](https://arxiv.org/abs/2604.13850) concern other families in the search.

* [D'Ambrosio and Vergeres](https://hexagonmath.org/pdf/2612.04604v1) report the exact value 66 for the diagonal $K_{2,17}$ problem. They also close the four exceptional cases in §3.3.2(i) for $n=30,40,44,48$. All five are excluded.

* [Lazebnik and Mubayi](https://homepages.math.uic.edu/~mubayi/papers/hypramsub.pdf) give the same-prime construction behind §6.6(b) on page 69. A [2024 preprint](https://arxiv.org/abs/2411.14364) was withdrawn in view of that result. At three colours the lower-bound hypothesis applies to $K_{2,4}$ but fails for $K_{2,3}$.

* The ordinary $K_{3,3}$ result in §6.6(l) on page 70 is asymptotic in the number of colours. [Tang and Zhao](https://arxiv.org/abs/2608.11554) distinguish the ordinary and multipartite settings. Similarly, [the 2024 quadrilateral paper](https://arxiv.org/abs/2402.16816) uses a multipartite host.

No matching or stronger published lower bound for the seven entries was located. The search may miss unindexed papers, unpublished constructions or consequences of general results. The formal proofs establish the inequalities independently of the literature comparison.
