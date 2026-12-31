# Single-cycle memory results

The [registered protocol](BENCHMARK.md) fixes one noisy cycle, an ideal closing syndrome, joint depolarizing faults, layered min-sum BP and order-zero OSD. All five codes used the same decoder settings. Every cell contains 131,072 shots. The full experiment contains 2,621,440 shots.

![Logical errors with Wilson intervals](results/benchmarks/curves.svg)

## Rates and uncertainty

Rates are in parts per million. Brackets give pointwise 95% Wilson intervals. The equivalent rate applies $g(f)=1-(1-f)^{1/k}$ to the block fraction and both endpoints. It summarizes the block rate under an equal, independent logical-qubit interpretation. Correlated logical errors can produce different marginal rates.

| Code | Physical p | Failed blocks | Block ppm [95% CI] | Equivalent ppm [95% CI] |
|---|---:|---:|---:|---:|
| N0 `[[144,12,12]]` | 0.001 | 1 | 7.629 [1.347, 43.22] | 0.6358 [0.1122, 3.602] |
| N1 `[[144,18,10]]` | 0.001 | 0 | 0 [0, 29.31] | 0 [0, 1.628] |
| N1 `[[132,2,14]]` | 0.001 | 0 | 0 [0, 29.31] | 0 [0, 14.65] |
| N1 `[[150,30,11]]` | 0.001 | 1 | 7.629 [1.347, 43.22] | 0.2543 [0.04489, 1.441] |
| N1 `[[160,32,10]]` | 0.001 | 1 | 7.629 [1.347, 43.22] | 0.2384 [0.04209, 1.351] |
| N0 `[[144,12,12]]` | 0.002 | 1 | 7.629 [1.347, 43.22] | 0.6358 [0.1122, 3.602] |
| N1 `[[144,18,10]]` | 0.002 | 7 | 53.41 [25.87, 110.2] | 2.967 [1.437, 6.125] |
| N1 `[[132,2,14]]` | 0.002 | 0 | 0 [0, 29.31] | 0 [0, 14.65] |
| N1 `[[150,30,11]]` | 0.002 | 19 | 145.0 [92.81, 226.4] | 4.832 [3.094, 7.548] |
| N1 `[[160,32,10]]` | 0.002 | 17 | 129.7 [80.98, 207.7] | 4.053 [2.531, 6.492] |
| N0 `[[144,12,12]]` | 0.003 | 5 | 38.15 [16.29, 89.30] | 3.179 [1.358, 7.442] |
| N1 `[[144,18,10]]` | 0.003 | 31 | 236.5 [166.6, 335.7] | 13.14 [9.258, 18.65] |
| N1 `[[132,2,14]]` | 0.003 | 0 | 0 [0, 29.31] | 0 [0, 14.65] |
| N1 `[[150,30,11]]` | 0.003 | 161 | 1,228 [1,053, 1,433] | 40.97 [35.11, 47.80] |
| N1 `[[160,32,10]]` | 0.003 | 151 | 1,152 [982.4, 1,351] | 36.02 [30.72, 42.24] |
| N0 `[[144,12,12]]` | 0.005 | 106 | 808.7 [668.8, 977.9] | 67.42 [55.75, 81.53] |
| N1 `[[144,18,10]]` | 0.005 | 351 | 2,678 [2,412, 2,973] | 149.0 [134.2, 165.4] |
| N1 `[[132,2,14]]` | 0.005 | 1 | 7.629 [1.347, 43.22] | 3.815 [0.6734, 21.61] |
| N1 `[[150,30,11]]` | 0.005 | 2,678 | 20,432 [19,680, 21,212] | 687.9 [662.3, 714.4] |
| N1 `[[160,32,10]]` | 0.005 | 1,797 | 13,710 [13,095, 14,354] | 431.3 [411.8, 451.7] |

## Comparisons with the control

* At 0.001 the control and the two largest blocks each failed once. The two remaining codes had zero observed failures. All intervals overlap. The normalized point estimates are lower than the control for all four candidates, with too few failures to resolve a ranking.
* At 0.002 and 0.003 the 132-qubit code had zero observed failures. Its block interval at 0.003 still overlaps the control. The other three candidates have higher point estimates in both metrics at both settings.
* At 0.005 the 132-qubit code failed once against 106 failures for the control. Its equivalent rate was 3.815 ppm against 67.42 ppm, with only two encoded qubits. The 144-qubit candidate encoded 18 qubits against 12. It failed 351 times and had 2.21 times the equivalent rate. The 150- and 160-qubit codes had higher rates in both metrics despite the normalization.

These are descriptive comparisons. The intervals have no multiple-comparison adjustment. A single noisy cycle with an ideal boundary does not establish a long-memory threshold or an asymptotic slope.

## Sampling and decoder audit

The [receipts](results/benchmarks/) store each seed, input digests, detector column counts, location and hit counts, sector failures, simultaneous failures, fallback counts and numerical interval endpoints. In each three-entry array for sites and hits, the order is preparation plus measurement, idle, then CNOT. Each two-entry array uses the X-error sector followed by the Z-error sector.

The independent [replay](audit_decoder.py) checked 138 distinct shots in both sectors. It regenerated the first four random shots per cell, and checked the recorded faults for the first fallback and first failure in each sector whenever observed. It propagated observables backward, combined channel marginals as exact fractions and repeated decoding with reversed pivot order. The [receipt checker](check_bench.py) verifies interval endpoints by bracketing both roots of the Wilson score polynomial with rational arithmetic at absolute tolerance $10^{-15}$. This sample audit does not regenerate every random trial.

Reproduce all samples with `python3 -I -B run_bench.py` using a C++17 compiler. Then run `python3 -I -B write_bench.py` to check the results and rebuild the figure and table. Sampling uses CPU only with `CUDA_VISIBLE_DEVICES=""`.
