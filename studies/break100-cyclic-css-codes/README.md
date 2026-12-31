# Five CSS codes that store more logical qubits

At distance 20, the 800-qubit code stores 204 logical qubits with checks of weight eight. It scores 102. At distance 19, the 792-qubit code stores 88 logical qubits with checks of weight six. The best earlier combination under those limits stores 40.

A CSS code uses separate checks for bit and phase errors. In the table, n counts physical qubits, k counts logical qubits and d is the smallest weight of an undetected error that changes the stored state. The heaviest check touches w qubits. Both sector distances equal d in every row.

| Code (n, k, d) | w | Board k | Earlier k | With peers | Gain | kd²/n |
|:--|--:|--:|--:|--:|--:|--:|
| [768, 64, 13](data/codes/768-64-13.json) | 5 | 22 | 60 | 60 | +4 | 169/12 |
| [792, 88, 19](data/codes/792-88-19.json) | 6 | 40 | 40 | 40 | +48 | 361/9 |
| [810, 162, 17](data/codes/810-162-17.json) | 7 | 112 | 136 | 136 | +26 | 289/5 |
| [800, 204, 20](data/codes/800-204-20.json) | 8 | 202 | 202 | 202 | +2 | 102 |
| [952, 242, 20](data/codes/952-242-20.json) | 8 | 238 | 238 | 238 | +4 | 12100/119 |

The [comparison](results/comparison.csv) allows repeated blocks, at most n physical qubits, checks of weight at most w and distance at least d.

The first pool contains all 8,910 CSS entries on the [QEC Challenge](https://qecchallenge.com/) on 27 December 2026. The second adds [121 earlier codes](data/prior.csv). The third also admits the other four rows. The gain measures the difference from this last pool.

These are capacity gains at fixed budgets. The board already lists an exact [912-qubit code](https://qecchallenge.com/codes/912-234-22.json) with a score of 124.18. The two weight-eight scores here exceed 100. Weight six exceeds 40. Weight five reaches 14.08 and weight seven reaches 57.8. The [bounds on the two families](LIMITS.md) explain why changing their cyclic shifts alone cannot reach 16 and 65.

## Verification

The [methods](METHODS.md) describe how to regenerate the matrices, reproduce both exhaustive searches and check the proofs. Every matrix file carries both minimum logical operators. The [Lean module](lean/CyclicChecks.lean) proves the algebra, witness properties, score comparisons and search rules. The numerical exclusions come from independent C++17 and Python programs.

Run `bash verify.sh audit` for the short checks or `bash verify.sh` for the full calculation. The [challenge export](results/export.txt) lists the five anonymous files in the separate ZIP archive. Each passed the public schema. No remote submission was made.
