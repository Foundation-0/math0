# Independent verification of the two multiplier circuits

[check.py](check.py) uses only the Python standard library. It reads the Feynman OpenQASM files from [reference/qasm](../reference/qasm), checks their SHA-256 digests and compares their action with the [candidate QC files](circuits). A separate OpenQASM parser requires that each emitted QASM file specify the same ordered gate list as its QC partner. The two parsers check wire order, width, gate arity, operand ranges and gate names. All input wires are unrestricted.

| Benchmark | Wires | Interpolation points | T or T† | CX | H |
|---|---:|---:|---:|---:|---:|
| gf2^8_mult | 24 | 2,325 | 115 | 805 | 16 |
| gf2^16_mult | 48 | 18,473 | 267 | 3,915 | 32 |

## Why the comparison proves equality on every input

Let $C$ be the last third of the wires and $H_C$ the product of their Hadamards. The checker compares $H_C U H_C$ for both circuits. Conjugation by a common unitary is invertible. In particular, the incoming $C$ register remains arbitrary. Comparing the entire output bit map detects a change to its incoming linear contribution even if every zero-initialized output test would pass.

After processing a prefix $V$, the verifier maintains the exact identity

$$V H_C = H_F M,\qquad M|x\rangle=\exp(i\pi P(x)/4)|Lx\rangle.$$

Here $F$ is the current set of Hadamard wires, $L$ is a binary linear map, and $P$ is a multilinear polynomial over the integers modulo eight. Initially $F=C$, $L=I$ and $P=0$.

- H toggles its wire in $F$.
- A CNOT with both wires in $F$ reverses its direction when it moves past the Hadamards. A CNOT on two wires outside $F$ keeps its direction. Each changes one linear output by XOR. A mixed pair is rejected.
- A reference Toffoli is allowed only with its target in $F$ and both controls outside. Moving it past the target Hadamard produces a CCZ. It adds four times the product of the three current bits to $P$.
- T, T†, S, S† and Z on wires outside $F$ add $1,-1,2,-2,4$ times their current bit to $P$. The verifier rejects other cases.

At the end $F$ must equal $C$, hence $M=H_C U H_C$. No equality up to a global phase is used.

Every bit in $Lx$ is a parity. Its integer polynomial has coefficients $(-2)^{d-1}$ at degree $d$ on the subsets of its support. Consequently degrees above three vanish modulo eight. In the CCZ term, the factor of four means the three parities only need their degree-one expressions modulo two. Products reduce with $x_i^2=x_i$. Thus $P$ has degree at most three for both circuits, regardless of the number of gates.

On the indicator vector of any set $S$ of at most three input positions, the value of a multilinear polynomial equals the sum of all its coefficients indexed by subsets of $S$. Starting from the empty set, these values determine all coefficients by subtraction in increasing order of set size. This argument works modulo eight without division. The checker compares every output bit and the complete phase at every such point. This proves equality on all $2^{24}$ and $2^{48}$ basis inputs respectively, and on every state by linearity. The implementation processes all interpolation points simultaneously as Python integer bitsets and adds phase contributions with binary carries in three bit planes.

## Replay

From the project root with Python 3.10 or newer, run

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B field/check.py
python3 -I -O -B field/check.py
python3 -I -B -W error field/check.py
```

Each invocation also drops one T-family gate, reverses its sign and drops a CNOT in three separate in-memory tests per benchmark. All six corruptions must fail by a semantic mismatch. The output includes both candidate file hashes. No generator, precomputed circuit decomposition, solver, network connection or third-party simulator participates.
