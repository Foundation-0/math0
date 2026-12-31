# Findings from Papers 2 and 8

- **P2 · THEOREM_PROVED relative to the paper's inputs.** P2:863–866,9477–9486 leaves a triangle constant undetermined by unary deletion.
- For $A,B,C$ on $12,13,23$, use P2's energy roots $a,b,c$ and balanced packet matrices at each zero, counted with multiplicity.
- Put $T=\sum_\xi\operatorname{Re}\operatorname{tr}(C_\xi^*B_\xi A_\xi^*)$ and $L=\mu A\,\mu C\,\nu B+\mu B\,\nu A\,\nu C$.
- The full twist has $\chi=\lambda(\mathfrak m-T)$ and $\chi-\lambda\det M=-\lambda(2abc+T)$.
- Its sharp range at fixed positive roots and $\lambda>0$ is $(-4\lambda abc,0)$ for compact edges. Smooth noncompact seams attain the endpoints.
- The triple slot has $S=\lambda(L-T)$. The literal $S-\lambda\det M$ is unbounded under unary variation.
- A separating guard forces $S=0$. At zero widths the slot gap is then $-2\lambda abc$ and the twist gap is $-\lambda(L+2abc)$.
- A guard count and contact pattern cannot replace the trace. Even equal masses and roots allow different values.
- The proof bounds the slot by a localized pin, then uses positive interpolation at signed bases to get equality.
- **P8 · RESOLVED_IN_TEXT.** P8:8754–8779,9436–9482 covers horizontal primes at two and integral generation on each parity quotient.
- **GENUINE_OBSTRUCTION.** In one common basis the reduced generators must agree in $\mathbb F_2[[U]]$. Their actual equality remains open.
- Exactly 32 of 64 ordered unit pairs lift over $(\mathbb Z/4)[U]/U^2$. Each compatible pair has four preimages there.
- **THEOREM_PROVED.** On $N=2^k$ fixed signs the obstruction is a normalized coboundary, with $N-k-1$ independent bits. Exactly $2N$ words lift.
- The first fixed-sign obstruction is one square XOR at four. P8:14530–14568 normalizes modulo four first, moving the next test to eight.
- General integer words require higher divisibilities. P8:14399–14410 already gives the Smith factors for its point lattice.
- CPU-only verification passed 959,306 checks and 37 negative controls in three byte-identical modes. Lean checked 24 algebraic declarations with fresh replay.
- The geometric and analytic deductions are written proofs. No arithmetic gluing congruence is presumed.

See the [full report](PAPER2_PAPER8_SEAMS_REPORT.md) and [reproduction steps](README.md).
