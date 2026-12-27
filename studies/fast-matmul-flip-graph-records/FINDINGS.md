# Addition counts at 22 products

The new circuit uses 54 binary additions and subtractions. For the two earlier formulas below, even an optimal schedule for their fixed linear maps would need at least 11 and 5 more additions respectively. These are bounds on the cost of the published maps in their given coordinates.

| Integer formula | Products | Largest absolute coefficient | Nonzeros in U, V, W | Separate sums | Shared sums |
| --- | ---: | ---: | --- | ---: | ---: |
| Khoruzhii, Gelß and Pokutta | 22 | 2 | 54, 68, 133 | 195 | ≥65 |
| Arab, Appendix F | 22 | 1 | 60, 44, 99 | 143 | ≥59 |
| This circuit | 22 | 1 | 40, 49, 51 | 80 | 54 |

Separate sums count one addition for each term after the first in every nonempty form. This comparison gives the first row free scaling by 2. Shared sums count every binary gate, including doubling. In both columns a sign change or a copy is free.

The shared costs for the two references are lower bounds derived [here](REPORT.md#lower-bounds-for-the-earlier-formulas). The authors supplied the factors. They did not report these lower bounds. The new row reports the cost of an explicit program. Whether any integer formula with 22 products can use fewer than 54 additions remains open in this study.

## Scope of the comparison

[Khoruzhii, Gelß and Pokutta, Table 3](https://arxiv.org/abs/2511.10786) list 22 products over the integers, 21 over the binary field and 20 over the rationals for the full product of two alternating matrices of order four. Their integer formula starts the search.

[Arab, Theorem 2 and Appendix F](https://doi.org/10.5281/zenodo.24874614) gives matching rank lower bounds and a ternary integer witness from a restriction of a formula by Marszałek. The present proof establishes the upper bound over the integers. The assertion that 22 is minimal relies on that preprint. Ternary coefficients at this rank were already known.

The literature check on 27 December 2026 included [Marszałek's live catalogue](https://hipotures.github.io/machina-visualis/bilinear/live-catalog.html) and [Arab's structured catalogue](https://doi.org/10.5281/zenodo.24783066). Neither supplied a smaller addition count for this tensor. The live catalogue's first entry for two alternating inputs was order five.

The [Lille table](https://fmm.univ-lille.fr/algo_32.html) and [Perminov's addition table](https://github.com/dronperminov/FastMatrixMultiplication/blob/acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c/docs/additions.md) cover ordinary rectangular multiplication. A general 4 × 4 input has 16 free coordinates. Each input here has six.

The check also covered [Kauers and Moosbauer](https://arxiv.org/abs/2212.01175), [Moosbauer and Poole](https://arxiv.org/abs/2502.04514), [Fawzi et al.](https://doi.org/10.1038/s41586-022-05172-4) and [Novikov et al.](https://arxiv.org/abs/2506.13131). I found no comparable 22-product integer schedule with 54 or fewer additions there.

## Cost of using the circuit

Direct evaluation has 36 nonzero product occurrences and 20 additions. Reusing the six products shared by pairs of diagonal entries leaves 30 distinct products and 20 additions. At equal cost per operation, that is 50 operations against 76 here.

The circuit exchanges eight of those 30 products for 34 more additions. If a product costs more than $17/4$ additions, the circuit wins in this weighted arithmetic count. Loads, storage and parallelism can change elapsed time. This comparison gives no runtime measurement.
