# Exact shifted four-variable Rado threshold

## Statement

Let $k,s\geq6$ be integers and let $D(k,s)$ be the least integer $N$ for which every two-colouring of $[s,N]\cap\mathbb Z$ contains a monochromatic quadruple of pairwise distinct integers satisfying $x+y+kz=w$. Then

$$
D(k,s)=(k^2+5k+5)s+3k+10.
$$

Put $A=(k+2)s+3$, $B=(k+2)A+3$ and $d=(k+1)s+1$, so that $D(k,s)=B+d$. A colouring attaining the lower bound is red on $[s,A-1]\cup[B,D(k,s)-1]$ and blue on $[A,B-1]$.

## Proof

In the avoiding colouring, the minimum weighted sum of three distinct inputs all at least $s$ is $A$. Three blue inputs have weighted sum at least $B$. For a monochromatic red quadruple, the output would therefore have to be at least $B$. Any input in the final red interval forces the output to exceed $D(k,s)-1$, while three inputs below $A$ have weighted sum at most $(k+2)(A-1)<B$.

For the upper bound, suppose the interval through $D(k,s)$ admits an avoiding colouring. Among five consecutive integers starting at the least even integer at least $s$, one can find a monochromatic triple with the gap and divisibility conditions used in `Shift.clash`. Each such triple forces all of $[s,2s+4]$ to have its colour, because an opposite-coloured point would yield overlapping translations that preserve colour while forcing a colour change on the same progression.

Call the resulting colour red. The weighted sums of distinct red inputs force $A,A+1,A+2,A+2+d$ blue. These blue inputs in turn force $B$ and $B+d$ red. But the red inputs $s,s+1,B$, with coefficient $k$ on $s$, have weighted sum $B+d$, forcing that same point blue.

## Verification

- `FourVariableRadoThreshold.lean` formalises both bounds as `Shift.lower` and `Shift.upper` in Lean 4.36.0 with `Init` alone. `Shift.formula` identifies the threshold with the polynomial above. All four theorems compile with warnings treated as errors and pass ordinary and fresh kernel replay, with axiom dependencies confined to `propext`, `Classical.choice` and `Quot.sound`.
- `verify.py` checks the avoiding colouring at $D(k,s)-1$ and the boundary at $D(k,s)$ for all nine pairs from $k\in\{6,7,10\}$ and $s\in\{6,7,9\}$. It also checks the independent finite colour-forcing argument at both endpoints. All three isolated execution modes produce identical output.
