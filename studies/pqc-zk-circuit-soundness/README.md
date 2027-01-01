# Exact linear circuits and certified lazy reduction for Poseidon2 and ML-KEM

This study re-schedules two Poseidon2 hash blocks and the ML-KEM inverse NTT so they do less work along the critical path, and it checks every claim two independent ways. It is written for implementers of post-quantum cryptography and zero-knowledge proof systems who want exact, reproducible evidence.

## What it shows

- The Plonky3 Poseidon2 circulant block drops from depth 4 to 3, and the Horizen Labs block from 5 to 4. Both reach the proven lower bound for binary addition circuits, where each add, subtract or double costs one gate. The price is extra gates: 11 to 13 and 14 to 15 per block, growing to 29% and 20% more gates at width 24.
- The ML-KEM inverse NTT needs 48 Barrett reductions on the sum path instead of 896 in the reference loop. That is an 18.67x cut on that subset. Counting every reduction operation end to end, including the twiddle and final-scale Montgomery operations that remain, the ratio is 1.71x, or 1.78x for a widened 32-bit plan that removes all 896 sum reductions.
- The 16-bit plans never overflow a signed 16-bit sum lane for any input with absolute value at most 3,328, which covers the full FIPS 203 domain. Products and the Barrett quotient product run in 32-bit lanes; the quotient product reaches 33,290 and would overflow 16 bits.
- Outputs match the reference exactly modulo 3329, checked exhaustively over all 65,536 signed 16-bit inputs and against a direct DFT oracle on edge vectors.
- The reduction schedule is data-independent: cut positions are fixed public indices, not values.

## Limits

- No wall-time claims. Supplied native measurements found delayed-reduction wins in 12 of 28 comparisons.
- The depth lower bound holds in the binary-addition cost model. Unit-cost constant multipliers change the answer.
- Instruction-level constant-time was not audited. The claim is a data-independent schedule.
- A canonical Goldilocks residue can exceed the signed 64-bit maximum, so the Goldilocks external layer uses a two-limb fold, specified and checked here.
- The ML-DSA inverse already runs with zero intermediate sum reductions. There is nothing to cut there.

## Files

| File | Role |
|---|---|
| `REPORT.md` | Full technical report with schedules, bounds and proofs |
| `CryptoCircuitSoundness.lean` | 44 theorems, imports only `Init` |
| `verify_meta09_exact.py` | Independent exact replay; imports no synthesis code |
| `synthesize.py` | Regenerates the circuit and interval certificates |
| `run_r4.py` | Runs the checker in three isolated interpreter modes |
| `parameters.json`, `certificates.json` | Source integers and numerical certificates |
| `R4.txt` | Common receipt of the three parity runs |
| `proof_receipt.json` | Lean build receipt |
| `check_proof.sh` | Build and fresh kernel replay script |
| `lakefile.lean`, `lean-toolchain` | Lean 4.37.1 package pin |
| `SHA256SUMS` | Release manifest |

## Reproducing

```bash
cd studies/pqc-zk-circuit-soundness
python3 -I -B run_r4.py     # three modes, byte-identical output, 18,840 mutations rejected per run
sha256sum -c SHA256SUMS
./check_proof.sh            # Lean 4.37.1 build plus fresh kernel replay
```

## Evidence boundary

The Lean file proves the polynomial identities, reduction contracts and lane bounds with zero `sorry`, zero new axioms, zero `native_decide` and zero `unsafe`. Indexing all 256 wires, the 48-cut schedule and the finite searches are replayed outside the proof kernel by the independent checker. Not covered: compiler proof, machine-code verification, instruction-level constant-time audit, end-to-end permutation tests, protocol certification or security assessment.
