# Multiplying two symmetric 3 × 3 matrices over F₃

This circuit computes all nine entries of $AB$ with **14 products and 47 additions**. The inputs are independent symmetric matrices over the field of three elements. The package gives an executable formula, an exact search and a Lean proof.

The left stage takes 13 additions, the right takes 12 and the output takes 22. Each binary sum or difference costs one. Wires may be copied or negated freely. The circuit uses no divisions. Its 119 nonzero coefficients are all 1 or −1.

Two earlier formulas at the same product count require at least 51 additions in their published coordinates. The [comparison](FINDINGS.md) distinguishes these bounds from the minimum over a family of changes of basis. Global additive optimality remains open.

## Reproduce the result

Run `./verify.sh` in this directory. It needs Bash, standard Unix utilities, a C++17 compiler supporting the supplied flags, Python 3.10 or later and Lean 4.37.1 with the matching checker in the user’s local bin directory. The tools work offline once installed. The script uses a temporary sibling directory and deletes it on exit.

The script checks [SHA256SUMS](SHA256SUMS), regenerates the factors and circuit, and compares the Lean data byte for byte. It runs both Python oracles in three modes and checks the basis search independently. It then builds and replays [Symmetric.lean](Symmetric.lean) and checks all ten axiom reports. Any failed check returns a nonzero status.

## Use the circuit

Pack each input by rows of its upper triangle in the order $00,01,02,11,12,22$. Read the result by rows. The product can have different entries on opposite sides of the diagonal.

In [factors.txt](factors.txt) each line after the header specifies six left coefficients, six right coefficients and nine output weights for one product. [circuit.txt](circuit.txt) shares partial sums. Its wire format and the proof of the comparison bounds are in the [report](REPORT.md).
