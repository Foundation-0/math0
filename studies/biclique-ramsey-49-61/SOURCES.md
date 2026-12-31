# Which bounds the colourings improve

[Stanisław P. Radziszowski, Small Ramsey Numbers, revision 18](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=23), dated 24 April 2026, §3.3.1(k), p. 23, gives lower bounds for ordinary two-colour Ramsey numbers of complete bipartite graphs. The host is a complete graph. The four triples $(s,t,m)$ below mean $R(K_{s,t},K_{s,t})\geq m$.

| Survey triple | Survey upper bound in (k) | Order checked here | Result |
| --- | --- | ---: | ---: |
| (3, 8, 43) | None stated | 49 | ≥ 50 |
| (4, 5, 42) | None stated | 49 | ≥ 50 |
| (4, 6, 43) | None stated | 49 | ≥ 50 |
| (4, 7, 54) | None stated | 61 | ≥ 62 |

The reference in (k) is H. Harborth and S. Krause, *Distance Ramsey Numbers*, Utilitas Mathematica 70 (2006), 197–200. Item (j) points to [Lortz and Mengersen](https://doi.org/10.1007/BF03322761) for general bounds. It gives no numerical upper endpoints for the four triples. Only the abstract of that paper was available for this comparison.

The survey PDF has SHA-256 digest `9519a676ee381f02f03269c22e3f101162b2fdcc9d432e4103cb1192fdff91bc`. Other entries used for the multicolour screen are on pp. 56–57, 62–64 and 68. Section 6.3.3(a), p. 64, gives the interval 34 to 48 for three squares and a four-clique. The 37-vertex search contributes no bound to that entry.

## Priority check through 27 December 2026

Searches of arXiv and the wider web used the four graph names in plain and subscript notation, paired with “Ramsey”, “Paley”, “Peisert”, “ordinary”, “complete bipartite graphs”, “49”, “61”, and the authors of the survey references. No matching or stronger bound surfaced in the material checked. This search cannot establish publication priority.

The two graph families are classical. The [definition of the Peisert graph](https://arxiv.org/abs/2205.03928) uses two consecutive exponent classes modulo four. The quantities at issue here are the common-neighbour maxima and their consequences for the four survey entries.

| Source checked | Relevance |
| --- | --- |
| [Goedgebeur and Van Overberghe, Table 2](https://arxiv.org/pdf/2107.04460) | Lists smaller complete bipartite cases including the diagonal targets $K_{3,5}$ and $K_{4,4}$. |
| [Lidický, McKinley, Pfender and Van Overberghe, 2024](https://arxiv.org/abs/2407.07285) | Studies small books and wheels and uses block constructions. |
| [Wesley, 2025](https://arxiv.org/abs/2509.03784) | Gives multicolour bounds including 49 for a triangle, two squares and a four-clique. |
| [On Zero-sum Ramsey numbers of complete bipartite graphs, 2026](https://arxiv.org/abs/2606.29216) | Uses a different condition on edge labels. |
| [Murakami, 2026](https://aixiv.online/pdf/2611.00366) | Resolves two smaller asymmetric bipartite cases and three fan cases. |
| [D’Ambrosio and Vergeres, 2026](https://hexagonmath.org/pdf/2612.04604v1) | Resolves five pairs with a side of size two, including the diagonal target $K_{2,17}$. |
