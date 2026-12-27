# How many logical qubits fit?

At distance 9, the 158-qubit code increases the maximum from 34 to 44 logical qubits for checks of size at most eight. The nearest listed code that stores 44 at this distance needs 160 physical qubits. Removing two qubits from that code costs one unit of distance.

Each row compares against every listed CSS code using at most the stated number of qubits and check weight, with at least the stated distance. The best total from combining smaller codes equals the prior maximum in every row. Both error types have the indicated distance.

| Exact code | Max check weight | Prior k | Gain | Prior minimum n for this k | Exact kd²/n |
|---|---:|---:|---:|---:|---:|
| [116, 8, 11](data/codes/116-8-11.json) | 6 | 6 | 2 | 117 | 242/29 |
| [118, 10, 10](data/codes/118-10-10.json) | 6 | 8 | 2 | 119 | 500/59 |
| [138, 12, 11](data/codes/138-12-11.json) | 6 | 10 | 2 | 140 | 242/23 |
| [120, 12, 11](data/codes/120-12-11.json) | 7 | 10 | 2 | 121 | 121/10 |
| [152, 16, 11](data/codes/152-16-11.json) | 7 | 14 | 2 | 160 | 242/19 |
| [94, 26, 7](data/codes/94-26-7.json) | 8 | 24 | 2 | 96 | 637/47 |
| [96, 16, 9](data/codes/96-16-9.json) | 8 | 14 | 2 | 100 | 27/2 |
| [158, 44, 9](data/codes/158-44-9.json) | 8 | 34 | 10 | 160 | 1782/79 |

The 152-qubit code saves eight qubits against the prior minimum. Each check touches at most seven qubits. Relaxing this limit to eight changes the comparison. The 144-qubit entry with 24 logical qubits and distance 12 then fits.

The [comparison log](results/board.txt) names all entries tied for the prior maximum. The [saved data](data/board.csv) include distances backed only by upper bounds. Crediting those entries with their listed distance favours the prior codes. These gains apply to the snapshot and the stated budgets. They establish no global efficiency record or circuit performance claim.
