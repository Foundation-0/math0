# The lower bound rises to 37

The 630 edges of \(K_{36}\) split into three square-free graphs with 84 edges each and a black graph with 378 edges and no \(K_4\). A square here means a cycle on four distinct vertices. Together with the published upper bound this gives

\[
37 \le R(C_4,C_4,C_4,K_4) \le 48.
\]

The new lower bound is one above the earlier 35-vertex construction and three above the survey entry. The exact value remains open.

## Evidence for the comparison

| Source | Witness order | Lower | Upper |
| --- | ---: | ---: | ---: |
| [Dybizbański and Dzido, Theorem 6 and Figure 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p154/pdf/#page=5) | 33 | 34 | 50 |
| [Lidický and Pfender, Theorem 8](https://arxiv.org/pdf/1704.03592#page=4) | 33 | 34 | 48 |
| [Radziszowski, DS1 revision 18, §6.3.3(a), p. 64](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=64) | 33 | 34 | 48 |
| Earlier local certificate | 35 | 36 | 48 |
| [Present certificate](colouring.txt) | 36 | 37 | 48 |

The [author's revision index](https://www.cs.rit.edu/~spr/ElJC/eline.html) dates revision 18 to 24 April 2026. The survey also gives \(R_4(C_4)=18\) on page 63. That entry has a square in every colour.

A search through 27 December 2026 found no public lower bound of 37 or higher for the mixed tuple. [Wesley's Theorem 2](https://arxiv.org/abs/2509.03784) gives 49 for \(R(K_3,K_4,C_4,C_4)\). Replacing the triangle target by a square changes the problem. A triangle-free graph can contain a square.

The [2024 multipartite paper](https://arxiv.org/abs/2402.16816) changes the host graph. The [December 2026 matching paper](https://arxiv.org/abs/2612.40025) lets matching edges serve any colour. The [citation snapshot](citations.json) records the queries and source versions. The comparison is limited to the material located.

## Scope

One numerical entry improves. The search also tested larger orders and adjacent clique targets without establishing another improvement. The proof of 37 depends only on the explicit colouring. The upper bound, literature comparison and structural search are separate from the kernel proof.

The same matrix gives a family by joining copies with black edges. The [construction report](REPORT.md) explains the general bound and why a further increase in the original entry requires changing the black graph.
