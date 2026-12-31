# Boolean resynthesis on unrestricted work registers

These five constructions use only the named original wires. These are intermediate costs. The final pass lowers Hamming high from 919 to 749 T and uses a separate public seed for the 28-wire modular adder. See [final costs](../metrics.tsv). The isolated verifier takes no code from this directory.

```sh
python3 -I -B special/hwb.py
python3 -I -B special/medium.py
python3 -I -B special/hamming.py
python3 -I -B special/adders.py
python3 -I -B verify.py --circuits special/out --splits special/splits hwb6 ham15-med ham15-high mod_adder_1024 mod_adder_1048576
```

## Shared identity

Write $a+b$ for XOR of bits. With $y$ the Fourier bit of a target wire, four signed phase terms give

$$y-(y+a)-(y+b)+(y+a+b)=4aby-2ab\pmod8.$$

They implement a Toffoli with a residual exponent $-2ab$. Conjugation by $S^\dagger$ before and $S$ after changes this to the sign $(-1)^{abt}$, where $t$ is the incoming target. A sign in the binary span of intermediate wire values and their pairwise products can be canceled with Z and CZ gates. For residual signs outside that span, one can supply the missing $2ab$ with three further phase terms. Replacing each parity in the three-term correction by its XOR with an offset $w$ and subtracting $w$ changes this correction by the sign $(-1)^{abw}$. A product computed and later exactly uncomputed also permits omission of both corrections if the controls agree between visits and the two orientations are opposite.

## Seven-wire hidden weighted bit

The search in [hwb.py](hwb.py) works in the space of Boolean functions on seven bits. Store each wire as a full 128-bit column. Constants and changes of linear basis are free for this search. A product edge replaces one independent coordinate $t$ by $t+ab$, retaining both $a$ and $b$. Its intersection dimension with a fixed goal can rise by at most one. The search visits edges attaining that increment in two small windows. In each candidate control plane, it enumerates hyperplanes containing the plane and the current intersection with the goal. A product and the chosen replacement coordinate must differ by an element of the goal.

Two adjacent pairs of updates in the original each span one edge. The resulting thirteen-edge path provides the endpoints of the two windows. Their 10 and 56 paths give 560 combinations to test. Gaussian elimination followed by a subset search leaves three corrections on the selected path. The remaining seven T gates after offset cancellations supplement the $13\times4$ core, for 59 T. This search imposes a particular path length and specific intermediate endpoints.

## Hamming medium

The first segment of the reference maps six controls through a permutation while adding functions of the controls to eleven arbitrary outputs. The final CNOT network is retained. The path in [medium.py](medium.py) shortens the earlier pattern by deleting a seven-product excursion whose endpoint map is identity on the controls, then factoring adjacent products on wire 0. The hard part is recovering the output contributions lost by those deletions.

Collect every control wire immediately after each nonlinear step in the new 24-step path. Together with the constant they have rank 22 over the 64 input assignments. Including the eleven desired output functions raises the rank to 31. To generate the missing directions, search for products of pairs of linear combinations of the six wires in each available frame, keeping those inside the desired span. Eight independent directions are obtained. For the ninth direction, search for $(t+ab)c$ in the same quotient. At step 13, replacing $m$ temporarily by $m+(l+n+u_0)u_1$ makes it available. Here $u_0,u_1$ denote the current values of the wires named 0 and 1. The masks in `PRODUCTS` encode these selected factors. Gaussian elimination reconstructs every output function.

The eleven targets stay in the Fourier basis for this segment. Each new product affects a parity of those Fourier bits. Translating its eight-term cubic phase expansion by the running XOR of earlier target masks cancels boundary terms. The resulting phase expansion costs 49 T. The 24 control updates and two temporary updates add 104 T. The control sign space has rank 53. The isolated verifier independently sums the paths including every combination of the eleven initial output bits.

## Hamming high

In the first 71 compute/use/uncompute groups the wire $o$ is unchanged and each nonlinear payload is conditional on it. Group the expressions by their action at $o=1$. For instance, let $u_j$ denote the incoming value of digit wire $j$. The first seven reference updates to $b$ reduce to

$$b\mathrel{+}=o\left(u_0+n\left(u_1+m\left(u_2+l\left(ku_4+fjk+fj+j\right)+c(f+j+1)+j\right)\right)\right).$$

The first call to `apply` in [hamming.py](hamming.py) computes this expression. The two products adding wire 3 times $l$ to wire 2 cancel the initial value of wire 3. In later groups, repeated factors allow a single product to be fanned out, or a change in one control to be used as an offset in another. All temporary writes are undone even on the $o=0$ branch. The tail retains the reference ladder structure with two common-product fanouts.

For sign correction, until the last nonlinear update every tested function is affine in the seven wires a, b, d, e, g, h, i. Evaluate each of the $2^{13}$ control assignments with the payload vector zero or a unit vector. These $8\times2^{13}$ assignments determine every affine payload function. Pair products of two distinct payload wires are excluded. The resulting Clifford sign basis has rank 1,601. Fifteen remaining exact corrections share repeated controls. The total is 221 four-T updates and 35 further T gates. The independent verifier checks all $2^{20}$ inputs.

## Modular adders

[adders.py](adders.py) keeps the dirty terms arising from each compute/use/uncompute ladder. At each adjacent transition, the previous top product restores its digit while the same product is written to the new top digit. In the Fourier frame those two updates use one parity of target bits. Alternating orientations cancel all but at most one control correction per stage. Lower digits stay in the Fourier frame from undoing one update until the following update. Translating successive exact output cubes by the parity of earlier open outputs cancels one pair at each join. The final CNOT in each stage closes the independently certified slice.

The 58-wire source repeatedly uses the literal wire 8 as a control, including a repeated-operand diagonal gate. Under the Boolean monomial interpretation, $(-1)^{x_8 x_j x_8}=(-1)^{x_8 x_j}$. Hadamards turn this into a CNOT. Higher-index digit updates that never feed the next update cancel against their inverses. This identity concerns the supplied text and does not infer a correction to the intended adder. These are reductions over the source costs. The ten-bit result falls short of the stronger public count.
