# Exact fault distances for 15 CSS qLDPC circuit schedules

This study certifies the exact circuit-level fault distance of 15 CSS quantum low-density parity-check codes and the published Gross control code, each run on a minimum-depth CNOT schedule. It also gives bilayer planar embeddings, a matched memory benchmark and a compiled pure-Init Lean formalization.

A CSS code stores k logical qubits in n physical qubits and detects errors with X and Z checks. The circuit distance counts the fewest faulty locations in one noisy syndrome cycle that change the stored state without triggering any detector. The Gross control stores 12 logical qubits in 144 physical qubits with circuit distance 10 over seven CNOT layers. The best candidate here, a 132-qubit code storing 2 logical qubits, reaches circuit distance 12 in five CNOT layers.

## Key results

- All 15 candidate schedules have certified minimum CNOT depth, and 14 attain the degree lower bound.
- All 32 circuit sector distances (X and Z for 16 circuits) have matching lower bounds and explicit physical witnesses.
- The 144-qubit candidate stores 18 logical qubits with circuit distance 8 in six CNOT layers, using 16 fewer ancillas and 96 fewer gates than the Gross control.
- Obstruction proofs exclude distance 10 at minimum depth for the 144-qubit candidate and pin the best five-tick distance of the 132-qubit code to the interval [12,13].
- Twelve of the sixteen Tanner graphs achieve exact thickness two with explicit rotation systems, and every graph violates the bipartite one-layer bound.
- A preregistered BP+OSD benchmark with 131,072 shots per cell compares five circuits against the Gross control at four noise rates.

## Check the results

Run from this directory. The replay needs only standard-library Python. The Lean package imports only `Init` and pins Lean 4.37.1.

```bash
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B verify_ft_qldpc_exact.py
python3 -I -B run_r4_all.py
lean -DwarningAsError=true lean/FaultTolerantCircuit.lean
```

The verifier replays every certificate in exact integer arithmetic and rejects 144 deliberate mutations, nine per code. `run_r4_all.py` repeats the replay under three isolated interpreter modes and confirms byte-identical output, zero bare assertions and the Lean source binding. The recorded output is in [R4.txt](R4.txt).

The Lean package in [lean/](lean/) builds with `lake build` and replays in a fresh kernel with `lake env leanchecker --fresh FaultTolerantCircuit`. It proves 49 theorems about binary Pauli propagation, CSS tick parity, hook supports and distance lower bounds, with no `sorry`, `admit`, `axiom` or `native_decide`.

## Files

- [REPORT.md](REPORT.md) gives the full results table, methods and open questions.
- [PROOF.md](PROOF.md) explains the distance proof and file conventions. [DEPTH.md](DEPTH.md), [OBSTRUCTION.md](OBSTRUCTION.md) and [OBSTRUCTION132.md](OBSTRUCTION132.md) give the three obstruction proofs.
- [PLANAR.md](PLANAR.md) covers the bilayer embeddings. [BENCHMARK.md](BENCHMARK.md) and [BENCHMARK_RESULTS.md](BENCHMARK_RESULTS.md) cover the memory experiment.
- [REPLAY.md](REPLAY.md) gives reproduction and optional regeneration steps. [SHA256SUMS](SHA256SUMS) lists every released file.
- `results/` holds the input matrices, schedules, detector summaries, distance certificates, planar rotations, benchmark cells and proof traces.
