# hwb6 on seven arbitrary wires

The [source QASM](https://github.com/meamy/feynman/blob/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qasm/hwb6.qasm) at commit `cbf70f6ba1dd743c929f838cf1482f83407ee170` has SHA-256 `d25c212f08434476465b0e0534ee541574e6a0595b23914a04f46d9d7901a50d`. The local [QASM](hwb6.qasm) and [QC](hwb6.qc) implement the same unitary with **67 T, 102 CX and 42 H**. This saves 38 T against expanding the 15 CCX gates at seven T each. It is four above the [63 T comparison](../PRIOR_ART.md), so no public record is claimed.

## Synthesis trial

The source Hadamards occur in adjacent cancelling pairs. Its second and third CCX gates share controls and can toggle both targets using one CCX between CNOTs. Its tenth and eleventh CCX gates both target wire 5 with one control on wire 2. At the tenth gate the XOR of the two other control values, evaluated at their respective gate positions, is $q_1⊕q_3⊕q_4$. Using that parity fuses the two updates into one. An initial trial missing the $q_3$ term failed the exact matrix check on input 5 and was discarded.

For each of the resulting 13 CCX gates, [build.py](build.py) chooses the exact seven-T gate or a four-T variant with sign $(-1)^{abt}$ on incoming controls $a,b$ and target $t$. In the four-T gadget, retaining only the parity phases that contain the Fourier target drops the control exponent $2ab$ modulo eight. S inverse before the gadget and S after add $2[(t⊕ab)-t]$, leaving $-4abt$. For each sign, compute its 128-entry truth table. The Z and CZ signs available immediately before each CCX and at output span a dimension-69 binary space. Enumerating the subsets of exact gates in order of increasing cardinality and testing membership rules out all 1,093 subsets of size at most four. Five exact gates suffice, at zero-based positions 2, 6, 8, 10 and 12. The resulting count $5×7+8×4=67$ is minimal only in this fixed family of choices. Three hundred seeded changes of elimination order seek short Clifford corrections. [Trial log](trials.txt) lists the chosen corrections.

## Independent check

[check.py](check.py) reads the original QASM, including all H gates, checks that both emitted formats have the same gates and runs both unitaries on every one of the 128 basis inputs. It stores integer coefficients in the basis $1,ω,ω^2,ω^3$ for $ω=e^{iπ/4}$, using $ω^4=-1$ and a common denominator of $\sqrt{2}$ per Hadamard. Comparing all columns with denominators cleared verifies the entire unitary, including absolute phase and the behavior of wire 6 on either input. No synthesis code is imported.

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B build.py
python3 -I -B check.py
python3 -I -O -B check.py
python3 -I -B -W error check.py
sha256sum --check SHA256SUMS
```

All three modes passed. [Receipts](R4.txt) give the SHA-256 values in source, QC and QASM order.
