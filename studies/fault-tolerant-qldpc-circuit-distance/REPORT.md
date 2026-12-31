# Exact single-cycle fault distances for 15 CSS memories and the Gross control

**The 144-qubit candidate encodes 18 logical qubits in six CNOT layers and two planar layers. Its exact circuit distance is 8.** Gross encodes 12 in seven published CNOT layers with circuit distance 10. At minimum depth, no ordering of the candidate's checks preserves distance 10. The strongest distance result here is **12 in five CNOT layers** for the 132-qubit code, with exact thickness two and two logical qubits.

All 15 candidate schedules have certified minimum CNOT depth. All 32 circuit sector distances, including the control, have matching lower bounds and explicit physical witnesses. These are clean-start, single-cycle memory results with ideal closure. The calculations include hooks. No selected circuit preserves its full data distance.

## Engineering comparison

N1 marks a new schedule, certificate or experiment here for a supplied matrix. It makes no priority claim for the code or search algorithm. N0 marks the published Gross control under the common experimental protocol. Each code link gives both distance certificates. The input distance $d$ is exact in both sectors. $w,q$ are maximum row weight and combined data degree. $V$ includes one ancilla per row, even for redundant checks. $E$ counts CNOTs. $D$ counts CNOT ticks only. The pair $r_X,r_Z$ drops noisy readouts and retains the final syndrome. Each circuit distance denotes a singleton certified interval. Thickness intervals indicate unresolved optima.

| Tag | Code | w,q | V | E | D | rX,rZ | Circuit X | Circuit Z | Thickness |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| N0 | [144,12,12](results/distances/144-12-12.json) | 6,6 | 288 | 864 | 7 | 9,8 | 10 | 10 | 2 |
| N1 | [144,18,10](results/distances/144-18-10.json) | 6,6 | 272 | 768 | 6 | 7,7 | 8 | 8 | 2 |
| N1 | [132,2,14](results/distances/132-2-14.json) | 5,5 | 264 | 660 | 5 | 10,10 | 12 | 12 | 2 |
| N1 | [150,30,11](results/distances/150-30-11.json) | 8,7 | 270 | 960 | 8 | 8,8 | 9 | 9 | [2, 3] |
| N1 | [160,32,10](results/distances/160-32-10.json) | 7,6 | 288 | 896 | 7 | 6,7 | 8 | 8 | 2 |
| N1 | [63,13,8](results/distances/63-13-8.json) | 8,8 | 113 | 396 | 8 | 5,3 | 5 | 4 | [2, 3] |
| N1 | [78,2,10](results/distances/78-2-10.json) | 5,5 | 156 | 390 | 5 | 8,8 | 8 | 8 | 2 |
| N1 | [79,17,7](results/distances/79-17-7.json) | 7,7 | 141 | 430 | 7 | 4,4 | 5 | 5 | 2 |
| N1 | [90,2,11](results/distances/90-2-11.json) | 5,5 | 180 | 450 | 5 | 7,7 | 9 | 9 | 2 |
| N1 | [113,10,9](results/distances/113-10-9.json) | 6,6 | 216 | 593 | 7 | 5,5 | 6 | 6 | 2 |
| N1 | [118,10,11](results/distances/118-10-11.json) | 7,7 | 226 | 735 | 7 | 7,7 | 8 | 8 | [2, 3] |
| N1 | [120,2,13](results/distances/120-2-13.json) | 5,5 | 240 | 600 | 5 | 10,10 | 11 | 11 | 2 |
| N1 | [122,6,9](results/distances/122-6-9.json) | 5,5 | 238 | 572 | 5 | 7,7 | 8 | 7 | 2 |
| N1 | [128,32,8](results/distances/128-32-8.json) | 7,6 | 224 | 672 | 7 | 6,6 | 6 | 6 | 2 |
| N1 | [136,14,11](results/distances/136-14-11.json) | 7,7 | 258 | 846 | 7 | 7,7 | 8 | 8 | [2, 3] |
| N1 | [140,20,9](results/distances/140-20-9.json) | 6,6 | 260 | 720 | 6 | 6,6 | 7 | 7 | 2 |

## Circuit and optimality

The [input records](results/codes/) preserve row order and source digests for all 15 candidates. [Degree profiles](results/profiles.json) include each individual row and column. Gross uses the $12\times6$ torus, $A=x^3+y+y^2$, $B=y^3+x+x^2$, $H_X=[A\mid B]$ and $H_Z=[B^T\mid A^T]$. The seven layers follow [Bravyi et al., Table 5 and Eq. 9](https://arxiv.org/pdf/2308.07915#page=13). The paper pipelines preparation and measurement into an eight-tick period. Here all schedules use a synchronous preparation tick and a synchronous measurement tick around the CNOTs, giving $D+2$ noisy ticks. The control therefore has nine noisy ticks. We make no minimum-depth claim for Gross or comparison to its published repeated-cycle error rates.

The [synthesis](synthesize.py) assigns one time to every incidence, imposes a matching per tick and requires the same X/Z order at the two sites of each nonempty overlap. We explored translation-compatible orders, edited parent patterns and unrestricted edge colorings. We screened alternative orders with low-weight projected searches and tested which fault sets can evade the noisy readouts. The selected [schedules](results/schedules/) have zero parity violations. Both full Clifford transfer matrices reproduce the direct data and syndrome maps. Fourteen candidates attain the degree lower bound $D=\max(w,q)$.

* **OBSTRUCTION at 113 qubits.** [A resolution refutation](DEPTH.md) excludes every six-tick order. The exhibited seven-tick schedule is minimum.
* **OBSTRUCTION at 144 qubits.** [The boundary-hook proof](OBSTRUCTION.md) uses 560 weight-ten logical supports per sector. If an end pair in a check is contained in a logical, a single hook can replace both sites. Avoiding an undetected nine-fault logical forces conditions on the other gate times. The resulting formula is unsatisfiable, without a translation restriction. The best six-tick distance lies in **[8,9]**.
* **OBSTRUCTION at 132 qubits.** [Moving several singleton faults](OBSTRUCTION132.md) extends the same argument using 1,144 weight-fourteen supports per sector. The best five-tick distance lies in **[12,13]**. Full distance at six ticks remains open.

The obstructions assume one ancilla per supplied check and one CNOT per incidence. They leave additional flags, altered checks and deeper circuits open. The table certifies the selected order in each case. Global distance optimization across all minimum-depth orders remains open.

## Why the circuit distances are exact

Each preparation or measurement flips with probability $p$. Idles and CNOTs suffer a uniformly selected nonidentity Pauli with total probability $p$ per location. The initial state is clean. Detectors concatenate the noisy readout with its difference from the ideal closing syndrome. A logical fault has zero detectors and a final data action outside the stabilizer span. Its weight is the number of faulty locations.

The [proof and file conventions](PROOF.md) explain the C++17 search and independent integer replay. A projected syndrome fixes the data action modulo stabilizers, as verified on every elementary event. Every logical fault set contains a minimal projected logical part. For each tested sector, the witness weight $W$ satisfies $W-r\le2$. A cheaper failure could therefore have at most one additional fault outside this part. That fault would have zero projected syndrome and could change at most one readout. Exhaustion of the possible readouts rules out every such failure. For example, on the 132-qubit circuit the readouts raise the minimum from 10 to 12 in both sectors. The [detector summaries](results/dem/) bind all 179,303 elementary events across the 16 circuits.

## Routing

[Explicit rotation systems](results/planar/) certify edge-disjoint spherical embeddings by face walks and $V-E+F=2c$, counting isolated vertices separately. **OBSTRUCTION.** Every graph violates the bipartite one-layer bound $E\le2V-4$. Twelve achieve exact thickness two. The 150-qubit certificate uses 430, 488 and 42 edges. Its last layer is a forest of paths. A [quotient argument](PLANAR.md) excludes a bilayer preserving the full order-15 translation in both partition and rotations. Unrestricted thickness remains [2,3] there and at 63, 118 and 136 qubits. The embeddings certify graph thickness only. They do not fix a common geometric layout, wire lengths, vias or coupling fidelity.

## Matched memory experiment

The [local preregistration](BENCHMARK.md) fixed the grid, seeds, 131,072 shots per cell and decoder before sampling. Both CSS sectors share each sampled physical fault. Layered normalized min-sum BP runs up to 12 passes with order-zero ordered-statistics decoding on unresolved syndromes. The decoder uses marginal priors with an independence approximation across detector columns. Failure means either corrected sector acts logically. The [full table](BENCHMARK_RESULTS.md) gives both rates and both 95% Wilson intervals at every point. Here counts are ordered by $p$ and the last two columns are parts per million at $p=0.005$.

| Code | 0.001 | 0.002 | 0.003 | 0.005 | Block ppm [95%] | Equivalent ppm [95%] |
|---|---:|---:|---:|---:|---:|---:|
| Gross | 1 | 1 | 5 | 106 | 808.7 [668.8,977.9] | 67.42 [55.75,81.53] |
| 144,18,10 | 0 | 7 | 31 | 351 | 2678 [2412,2973] | 149.0 [134.2,165.4] |
| 132,2,14 | 0 | 0 | 0 | 1 | 7.629 [1.347,43.22] | 3.815 [0.6734,21.61] |
| 150,30,11 | 1 | 19 | 161 | 2678 | 20432 [19680,21212] | 687.9 [662.3,714.4] |
| 160,32,10 | 1 | 17 | 151 | 1797 | 13710 [13095,14354] | 431.3 [411.8,451.7] |

![Single-cycle block and equivalent logical-qubit rates](results/benchmarks/curves.svg)

The 144-qubit candidate gains 50% in logical capacity with 16 fewer ancillas and 96 fewer gates than Gross. At the highest tested noise its block and equivalent rates both lose to Gross. At that point the 132-qubit code wins on both measures, encoding two logical qubits. The two highest-rate candidates lose on both measures at the three higher noise settings. At $p=0.001$ the zero and one failure estimates have overlapping Wilson intervals. The equivalent rate $1-(1-p_L)^{1/k}$ transforms both interval endpoints and need not equal any measured marginal. The experiment cannot establish a repeated-round threshold or low-noise exponent.

## Verification and proof index

[Replay results](R4.txt) cover all certificates under the three requested isolated interpreter modes. Each mode rejects 144 distinct mutations, nine per code. They include collisions, order violations preserving tick matchings, corrupted checks, a positive-genus rotation, a corrupted event digest and trivial or detected fake witnesses in both sectors. The independent [decoder audit](audit_decoder.py) replays 138 sampled traces. All 2,621,440 trials were also run again with a second compilation, reproducing every counter.

[Pure Init formalization](lean/FaultTolerantCircuit.lean) compiled cleanly with Lean 4.37.1 and warnings treated as errors. See the [compilation receipt](results/lean.txt). The general theorems are separate from the finite numerical replays.

| Subject | Theorems |
|---|---|
| Binary Paulis and CNOT | `cnot_Xc`, `cnot_Zt`, `cnot_involutive`, `cnot_linear`, `cnot_symplectic` |
| Ancilla transfer and tick parity | `source_response`, `extracts_iff`, `css_ticks` |
| Hook support and weight | `hook_suffix`, `hook_weights`, `hook_bound`, `cnot_hook` |
| Fault equivalence and lower bounds | `class_sum`, `distance_mono`, `equivalent_bounds`, `hook_distance` |

[Reproduction instructions](REPLAY.md) cover verification, generation and the [file manifest](SHA256SUMS).
