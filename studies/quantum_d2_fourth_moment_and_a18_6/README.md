# Exact bounds for quantum and classical codes

This bundle gives exact upper bounds for qubit codes that detect any one-qubit error and for binary codes of minimum distance six. The manuscript proves the bounds and explains how the two independent verifiers check the rational certificates. The symbol $D=4$ is the quantum fourth-moment norm bound used in the refinement.

| Code | Upper bound | First excluded size | Scaled quantum gap |
|---|---:|---:|---:|
| Quantum, length 19, distance 2 | 121735 | 121736 | 10468718 |
| Quantum, length 21, distance 2 | 490504 | 490505 | 1849697 |
| Quantum, length 23, distance 2 | 1973810 | 1973811 | 611144 |
| Quantum, length 25, distance 2 | 7934893 | 7934894 | 42876 |
| Classical $A(17,6)$ | 340 | 341 | |
| Classical $A(18,6)$ | 680 | 681 | |

The quantum gap column gives $\lfloor10^9G\rfloor$ at the excluded rank. A subspace of a detecting code inherits detection, so a contradiction at one rank excludes all larger ranks. At length 25 the original tangent gives a negative gap at rank $7934894$. The refinement uses $L=29/50$ and gives a positive gap there.

The endpoint checks require a defined exact gap $G\le0$ for the recorded multipliers. If a required tangent condition fails, the gap is unavailable and the verifier rejects the endpoint before computing its floor.

## Verify the seal

Run from this directory with Python 3.9 or newer.

```bash
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B run_r4.py --check
sha256sum -c SHA256SUMS.txt
```

The default invocation also checks the seal. Each component has a read-only default and `--check` mode that compares its stored receipt with a fresh computation. The orchestrator reconstructs all four receipts in memory and checks byte equality, the checksum inventory, and the component outputs in the three interpreter modes listed in the R4 receipt.

```bash
python3 -I -B verify_quantum_d4_and_a18_6.py --check
python3 -I -B independent_oracle.py --check
python3 -I -B mutate_records.py --check
python3 -I -B run_r4.py --write
```

The last command checks the certificates and regenerates the local receipts and checksums. The checksum inventory covers every shipped file except itself. The scanner checks a fixed set of host path and identifier patterns, and the inventory permits only the listed regular files and the real certificate directory.

## What the verifiers check

The verifiers read the same certificate format. Each implements its own parser, certificate checks and regression tests using the Python standard library.

- The primary constructs the Pauli and Terwilliger constraints with binomial sums and checks positive semidefiniteness by exact elimination.

- The oracle derives the quantum gap by eliminating coefficients from the reduced-projector inequalities. It uses a Krawtchouk recurrence, polynomial expansion for the signed-pair coefficients, and determinant and characteristic-coefficient PSD tests.

- Both routes check the full classical orbit and block inventories, all dual slacks, the spectral LP objectives and the odd-size dual. The spectral LP fixes the forbidden distances $x_1=\cdots=x_5=0$. The fiber argument in the manuscript gives the stronger length-18 result.

- The mutation suite applies 60 registered changes to certificate data. Both verifiers reject all 60. The length-19 gap mutation keeps the rational encoding canonical and requires both numerical comparisons to report a mismatch. Malformed-certificate probes and injected exceptions check input handling and crash classification.

The [manuscript](MANUSCRIPT.md) gives the operator proof, normalization, and prior-work comparisons. The quantum bounds are for general distance-two codes. The target at length 19 is weaker than Nie's preprint bound, and $A(18,6)\le680$ is weaker than the published four-point bound of 673.
