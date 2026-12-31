# Quantum holonomy and circuit distance for bilayer qLDPC codes

This study certifies when a syndrome extraction circuit preserves the full distance of a quantum error-correcting code. Five explicit code families achieve zero distance loss: the circuit distance equals the code distance in both CSS sectors. All five have graph thickness exactly two and CNOT depth between five and seven.

The certificates combine three independent methods. A Lean 4 file proves the general algebra over binary words. A Python verifier replays every finite computation in three isolated interpreter modes and compares output bytes. SAT and resolution refutations exclude alternative schedules for specific codes.

## What the circuit distance means

A CSS code stores quantum information in the joint +1 eigenspace of X-type and Z-type checks. To read the error syndrome, each check is coupled to an ancilla qubit by CNOT gates. A schedule assigns each CNOT to a time tick.

Two things can go wrong. A single physical fault can spread to multiple data qubits through the CNOT network, creating a hook error. The timing order of gates can also cause an ancilla error to propagate to a different ancilla, corrupting the measured syndrome.

The circuit distance is the minimum number of physical faults that produces an undetected logical error after one extraction cycle. It is always at most the code distance, because a minimum-weight logical operator applied directly to data at the final idle tick is a valid fault configuration. The question is whether the circuit preserves the full distance or loses some of it to hooks and timing.

## The five zero-distance-loss constructions

Each construction is a cyclic product code. The check matrices are built from two circulant matrices over a product of two cyclic groups. One circulant acts on the first axis, the other on the second. This separate-axis structure makes the CSS orthogonality condition automatic and gives a contraction argument that lower-bounds the circuit distance by the minimum classical distance of the two factor kernels.

| Code | Factor lengths | Row weight | CNOT depth | Circuit distance | Thickness |
|---|---|---|---|---|---|
| [[672,12,12]] | 12, 28 | 6 | 6 | 12 | 2 |
| [[840,12,14]] | 14, 30 | 6 | 6 | 14 | 2 |
| [[1092,16,13]] | 13, 42 | 6 | 6 | 13 | 2 |
| [[1638,16,13]] | 13, 63 | 5 | 5 | 13 | 2 |
| [[882,18,12]] | 21, 21 | 6 | 7 | 12 | 2 |

The first four use a repetition code on the first axis (support {0,1}) paired with a second circulant whose kernel has the target distance. The fifth uses trinomial supports {0,1,3} on both axes. All five have connected Tanner graphs and exact thickness two, certified by explicit planar rotation systems on each of two edge-disjoint subgraphs.

The zero-distance-loss property is specific to this product family. For general CSS codes and general schedules, the circuit distance is strictly less than the code distance. A separate table in the verification output lists 16 memory codes where every tested schedule loses distance.

## The hook-holonomy criterion

The central algebraic result characterizes exact distance preservation. Split the physical fault locations into two disjoint banks. The code has circuit distance at least d if and only if, for every pair of fault words drawn from the two banks with total cost below d, equal detector signatures imply equal logical classes. This is an exact condition, not a bound.

The Lean file formalizes this as `hookHolonomyDistance`. The proof uses an inductive relation `Reach` that records which fault signatures are achievable at each cost. The key lemma `collision` reduces the failure condition to a detector-logical mismatch. The main theorem then splits any failing word across the two banks and derives a contradiction from the criterion.

A second criterion handles boundary obstructions. When a check row has a saturated end (two adjacent data qubits both in a minimum logical support), a single hook fault at that end can sometimes be completed to a full logical error by placing singleton faults on the remaining sites.

The Lean theorems `boundaryObstruction` and `exactBoundaryTest` formalize when such a completion exists. The Python timing program constructs explicit physical witnesses for every successful completion.

## The flagged copy-tree bound

A separate section studies whether syndrome extraction circuits can share computation across checks. When multiple check rows share a common set of data qubits, one might compute their shared parity once and copy the result. A flagged copy tree uses one additional flag ancilla to detect faults during the sharing.

The exact census finds that 14 of 16 studied codes have no shareable core: no two same-type check rows intersect in two or more data qubits that are also used by another row. For the two exceptions, the saving from sharing is nonpositive after accounting for the flag overhead.

The sharp lower bound of t+1 flag CNOTs for t outputs is proved in Lean (`flagLower`, `treeMinimum`) and confirmed by exhaustive single-fault enumeration on a synthetic positive control.

## The Lean formalization

`QuantumHolonomyCircuitLaw.lean` contains 40 theorems and imports only `Init`. It uses Boolean functions as binary words and lists as banks of physical locations. The main results:

| Theorem | Content |
|---|---|
| `hookHolonomyDistance` | Exact split of physical choices; preservation equivalent to absence of short conflicting detector matches |
| `boundaryObstruction`, `exactBoundaryTest` | One legal displacement per site; shorter witness when boundary moves are realizable |
| `distanceByContractions` | Preservation from a separating contraction with unit single-fault weight |
| `commutator`, `cutParity`, `flatCut` | Path transvection identity and parity split for ordered gate sequences |
| `bilayerEdgeColoring`, `bilayerPrisms` | Partition of matching labels; prism decomposition of the two-plane embedding |
| `flaggedCopy`, `treeSafety`, `treeMinimum` | Flag parity cancellation; single-fault safety; exact cost lower bound |
| `repairIff`, `prefixEqualsSuffix` | Set-sum test for boundary repair; prefix-suffix equivalence under zero full parity |

The file compiles under Lean 4.37.1 with warnings as errors. No `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` appears.

## Verification and reproduction

Run the full replay with:

```
python3 -I -B run_r4.py
```

This launches `verify_meta02_exact.py` three times: isolated mode, isolated with optimization, and isolated with warnings fatal. All three output streams must match byte for byte. The verifier checks 32 sector distance minima, 5 product constructions, 172 cost rows, and rejects 248 deliberate corruptions.

Run the supplementary checks with:

```
python3 -I -B check_supplement.py --manifest
```

This repeats the timing witness calculation and the expanded product checks in all three modes, then validates every file hash in `SHA256SUMS`.

Build the Lean file with:

```
lake build
```

The `evidence/` directory contains normalized integer data for 16 memory codes, two logical support lists, compressed SAT refutations, and synthesis cost data. The `products/` directory contains the five expanded product constructions with full check matrices, CNOT tick layers, rotation systems, and minimum logical witnesses.

## Scope and limits

The circuit distance certificates are exact for the stated model: one ancilla per check row, one CNOT per check-data incidence, clean start, ideal closing syndrome, and single-cycle extraction. They do not cover repeated rounds, alternative ancilla layouts, flag-based schedules, or routing constraints.

The zero-distance-loss result applies to the five cyclic product constructions. It does not extend to general CSS codes. The 16-code comparison table shows that every non-product code tested loses distance under its minimum-depth schedule.

The flagged copy-tree lower bound applies to one specific sharing architecture. It does not bound unrestricted Clifford networks or alternative flag schemes.

No Monte Carlo error-rate simulation is included for the five product codes. The distance certificates are algebraic, not statistical.
