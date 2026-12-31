# Exact 90-T synthesis of the 36-wire qcla_adder_10 benchmark

Ahraz Arifuddin

This directory holds three Clifford+T circuits for the Feynman benchmark suite that use fewer T gates than every same-width published figure we located, plus a standalone verifier that proves each circuit exactly equal to its original benchmark on all inputs.

A T gate is the costly non-Clifford operation in fault-tolerant quantum computing, so the T-count is the main cost metric for these circuits. Everything here is self-contained: the reference gate sequences of the original benchmarks are embedded in the verifier, so checking the claims needs no network access.

## Results

| Circuit | Wires | Best located same-width figure | Certified T-count | Achieved T-depth |
|---|---:|---:|---:|---:|
| qcla_adder_10 | 36 | 131 | 90 | 25 |
| qcla_com_7 | 24 | 91 | 67 | 27 |
| mod5_4 | 5 | 7 | 7 | 3 |

All three circuits keep the original wire count, with zero additional qubits and zero measurements, and they preserve the behavior of every workspace wire under arbitrary initial states.

The 90-T adder also beats the 107-T figure we located for an expanded 61-wire configuration while using 25 fewer wires. The comparator result improves the same-width comparison but not the 59-T expanded figure, and mod5_4 is a certified tie.

## Where the savings come from

The QCLA adder and comparator are built from carry equations, and those equations simplify before phase-polynomial synthesis. Writing s_i = a_i XOR b_i, the majority identity a_i b_i XOR s_i r = a_i XOR (a_i XOR r) s_i turns a carry update containing two nonlinear products into a single product plus Clifford operations, and the lookahead structure cancels further terms.

For qcla_adder_10 the simplified carries need six single-product targets, three two-product targets and one three-product target, at exact synthesis costs of 7, 11 and 15 T gates: 6(7) + 3(11) + 15 = 90. For qcla_com_7 the compute and uncompute stages can use relative-phase implementations because their extra phases cancel exactly, giving 2[4(4) + 2(6)] + 11 = 67.

## What the verifier proves

`verify_tcount.py` uses only the Python standard library and integer arithmetic, with no bare assert statements. For each circuit it expands the OpenQASM gate definitions into physical operations, re-derives the signed parity columns from the CNOT networks, and checks every linear, quadratic and cubic phase coefficient modulo eight.

It then evaluates the local blocks with exact cyclotomic integer arithmetic and composes the complete original and replacement circuits symbolically over arbitrary inputs, including all residual phases and the outgoing linear map on every wire. For mod5_4 it additionally compares the full 32 by 32 unitary matrices.

Five deliberate corruptions (a wrong final target, a deleted input Hadamard, a forward block in place of its inverse, a flipped T-dagger sign, a corrupted CNOT basis change) are each rejected.

For widths above 12 the equivalence proof is the symbolic composition rather than a brute-force matrix comparison. The symbolic method is exact, but it is a different method, and we state the boundary rather than blur it.

## Reproducing

```bash
python3 -I -B verify_tcount.py
python3 -I -O -B verify_tcount.py
python3 -I -B -W error verify_tcount.py
gcc -std=c99 -O3 -Wall -Wextra tcount_search.c -lm -o tcount_search
./tcount_search
```

All three verifier runs print byte-identical output ending in `5/5 corruptions rejected | 32x32 OK | PASS`. The expected output and the SHA-256 hashes of every file are recorded in `SHA256SUMS`.

## Files

- `qcla_adder_10.qasm`, `qcla_com_7.qasm`, `mod5_4.qasm`: the certified circuits (OpenQASM 2.0).
- `verify_tcount.py`: the standalone verifier, original gate sequences embedded.
- `tcount_search.c`: the C99 engine for the small-block tensor search.
- `certificates.md`: parity-vector matrices, rank-23 masks, cycle certificates.
- `SHA256SUMS`: hashes of all files plus the expected verifier output.

## Related mathematical result

The same investigation produced an explicit ten-variable symmetric binary tensor of exact rank 23 with ancilla-free T-depth 3. The upper bound is the displayed 23-mask decomposition in `certificates.md`, split into three independent batches of binary ranks 8, 8 and 7.

The lower bound is a coding-theoretic argument: any decomposition with at most 22 columns would yield a self-dual code of length 22 and minimum distance at least 6, whose MacWilliams equations force 77 weight-six words, while the explicit tensor has only 15 nonzero directions of contraction rank at most 4.

The verifier checks the contraction histogram (15 directions of rank 4, 360 of rank 6, 648 of rank 8) by exact enumeration.

The MacWilliams step itself remains a prose argument, and no Lean formalization exists yet.

## Limits

We have not proved that 90 or 67 is the minimum achievable T-count for these circuits, nor that the achieved T-depths are minimal. Priority over unpublished or very recent work is unestablished.

The literature uses several inequivalent ancilla and measurement models, so cross-paper comparisons only hold within a stated model. The benchmark inputs were taken from the Feynman suite at pinned revision cbf70f6, in the `benchmarks/qc` directory of https://github.com/meamy/feynman.
