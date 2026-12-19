# Local residue tests and the four-height identity

These checks concern two specific steps in the paper proofs. They cannot decide whether an orbit survives infinitely many steps.

- The 48 positive `local` records prescribe increments $b,c,c$ and an odd prime $p$ coprime to $bc(b+c)$. Two flags record whether the three increments can occur modulo $p$ starting at height $-b$ and at height $-b-c$; the first flag is the change test, the second the test at the next equal increment ([RISES.md](../RISES.md), Section 3). All four flag pairs occur. The 48 paired negative records flip one or both flags.
- The 24 positive `height` records prescribe $u,v,w,z$ and a rational number, and check the four-height formula for $\delta_n$ in [RECURSIONS.md](../RECURSIONS.md), including the $u^2$ divisor of its numerator. The 24 negative records change the claimed numerator. Some changes preserve the divisor condition, so a divisibility test alone would accept them.

[enumerate.py](enumerate.py) exhausts the possible clearing denominators and multipliers in $\mathbb F_p$ through the actual state update, and computes the height expression from three rational ratios. [characters.py](characters.py) uses Euler's criterion on the product and the two discriminants, and a direct expression in the four integers. They share only [the input cases](cases.txt) and the output format; neither imports the other. Both print identical output, and [../replay.sh](../replay.sh) compares them byte for byte in three interpreter modes: 144 records, 72 negative controls, all rejected.

[graph.py](graph.py) recomputes the three digit-triple tables of [BACKWARD.md](../BACKWARD.md), which [../lean/Backward.lean](../lean/Backward.lean) also checks by kernel evaluation.
