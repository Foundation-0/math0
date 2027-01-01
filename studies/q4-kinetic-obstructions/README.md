# Continuous-Kinetic Numerical Obstructions: Hurwitz Shells, Burgers ALE, and Phase Warps

The Lean module contains 25 public declarations and two private helpers. It checks arithmetic identities motivated by kinetic and moving-chart methods; it does not formalize the dynamical interpretations.

- Shells: `r4Shell5` is defined using the cited Jacobi four-square formula. Lean proves the geometric sum, recurrence and sample values, not the cardinality of lattice shells. The Python verifier brute-forces the counts through k=4. Other Lean results check identity-gap arithmetic and the odd-power-of-5 nonsquare descent.
- Cayley/RNS: Lean checks an integer cancellation, the modulus-5 arithmetic witness and 4^T≤5^T. No rotor iteration or denominator-growth invariant is defined. The RNS capacity thresholds are exact arithmetic witnesses; they are not a theorem establishing aliasing in a concrete reduced representation.
- Moving charts: the Burgers ratio comparisons, zero-velocity arithmetic, shear normal-spacing inequality, N⁴ scaling equality and cubic divisibility are algebraic checks of supplied formulas. No characteristic map, derivative extrema, condition number, Jacobian, area form, CFL bound or PDE stability theorem is formalized.
- Phase warps: Lean proves discrete telescoping and the arithmetic budget/pigeonhole assertions for the stated sums and hypotheses.
- The exact-rational Python verifier checks finite examples and algebraic formulas. Neither engine claims an implemented shell-snap solver or general long-context method. The historical declaration names are not endorsements of the unformalized physical interpretations.

## Verification

Compiled and verified under Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o Q4KineticObstructions.olean Q4KineticObstructions.lean
LEAN_PATH=. leanchecker --fresh Q4KineticObstructions
LEAN_PATH=. lean check_axioms.lean
```

All 25 public theorems passed `#print axioms`: 5 depend on no axioms, and 20 depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Python engine run across all three isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, byte-identical stdout, empty stderr):

- `q4_kinetic_obstructions_r4.py`: stdout SHA-256 `3f404ff92bca` (body SHA-256 `cbf4daa89d1b4b14`, `Q4_KINETIC_OBSTRUCTIONS_R4_PASS`).
