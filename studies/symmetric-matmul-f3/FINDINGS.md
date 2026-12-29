# Four fewer additions at 14 products

For the full product of two symmetric 3 × 3 matrices over F₃, the new circuit uses 47 binary additions or subtractions. Both earlier sets of linear maps need at least 51, even with unrestricted reuse of intermediate sums within each stage.

| Formula over F₃ | Products | Nonzeros in U, V, W | Total | Separate sums | Minimum with sharing |
| --- | ---: | --- | ---: | ---: | ---: |
| Khoruzhii, Gelß and Pokutta | 14 | 39, 39, 62 | 140 | 103 | 51 to 52 |
| Reed | 14 | 34, 41, 45 | 120 | 83 | 51 |
| New basis | 14 | 38, 34, 47 | 119 | 82 | 47 |

Separate sums count each term after the first in every form. All rows have 14 left forms, 14 right forms and nine output forms. The last column gives bounds computed here for the fixed maps in each row. The [search and proof](REPORT.md) allow cancellation as well as reuse. The sources provide the coefficients.

## What is optimal

[Table 3 of Khoruzhii, Gelß and Pokutta](https://arxiv.org/abs/2511.10786) lists 14 products over F₃. [Reed, Theorem 1.1](https://doi.org/10.5281/zenodo.25469924) gives the matching lower bound in odd characteristic. Product optimality relies on that preprint. The local Lean proof establishes the upper bound and the circuit identity.

Both published formulas lie in the same family under paired changes of basis, signs, permutations and exchange of the inputs with transposition of the output. Within that family, 47 additions and 119 nonzeros are simultaneous minima. The search covers 234 choices after removing equivalent bases. It does not classify all decompositions with 14 products.

This is the lowest count I found at 14 products in the sources checked on 27 December 2026. A different decomposition could improve it. The result is a candidate additive record over F₃. The coefficient identity uses reduction modulo three.

## Literature and cost conventions

[Arab's structured catalogue](https://doi.org/10.5281/zenodo.24783066), [his ring comparison](https://doi.org/10.5281/zenodo.24874614) and [Marszałek's catalogue](https://hipotures.github.io/machina-visualis/bilinear/live-catalog.html) give other structured products and sizes. I found no smaller schedule for the same pair of symmetric inputs there.

The [Lille database](https://fmm.univ-lille.fr/), [Kauers and Moosbauer](https://arxiv.org/abs/2212.01175), [Fawzi et al.](https://doi.org/10.1038/s41586-022-05172-4) and [Novikov et al.](https://arxiv.org/abs/2506.13131) also informed the comparison. Ordinary 3 × 3 multiplication has nine independent entries on each side. Its published costs do not transfer directly to this problem with six free entries per input.

Direct evaluation uses 27 product occurrences and 18 additions. Reuse of the three repeated off-diagonal input products leaves 24 distinct products and 18 additions. Against that implementation, the new circuit saves ten products at the cost of 29 extra additions. It wins this weighted count when a product costs more than 29/10 times an addition. No runtime advantage follows from the counts alone.
