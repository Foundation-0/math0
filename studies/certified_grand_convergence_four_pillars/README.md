# Certified Grand Convergence: Four Pillars

Independent exact verification and full symbolic proofs for four repaired
theorem families:

1. Hopf-Witt operator relations and the impossibility of a full Witt
   coefficient extension for the proposed matrices.
2. All-index Selberg-Jacobi-Rosati Hankel determinant products and the 3D
   Ising zero-temperature specialization `Pal_n(0)`.
3. Predictive-coding Hessian conjugacy to the Catalan Jacobi matrix, exact
   spectrum, condition number, and the all-depth stability threshold.
4. Quartic chord weight systems and Vogel Casimir traces, including the
   `B_3`/`C_3` split and the refutation of the `E_8` termination claim.

## Contents

- `verify_grand_convergence_certified.py` - self-contained stdlib-only exact
  verifier (integer and `Fraction` arithmetic, zero bare `assert` statements,
  zero float literals, checked fraction-free determinant elimination).
- `PROOF_AND_AUDIT_REPORT.md` - complete all-index symbolic proofs, explicit
  counterexamples, and exact repairs for all four pillars.

## Pillar verdicts

| Pillar | Original claim | Verdict | Exact repair |
|---|---|---|---|
| 1. Hopf-Witt | Faithful 4x4 matrix realization of the absolute algebra | Falsified | Column two carries residual `b_3 + eta*b_2`. A 2x2 characteristic-two model satisfies the five relations exactly; the Witt coefficient identity `VXF - V^2XF^2 = VF` makes any full coefficient extension impossible. |
| 2. Hankel / Ising | All-size determinant products from finite grids | Certified | Closed product formula proved for all `d,m >= 0` via monic Jacobi norms and an evaluated Selberg ratio; `Pal_n(0) = binom(2n-1, n-1)` proved for all `n >= 1` from the finite-volume trace. |
| 3. Predictive coding | Endpoint determinant alone gives spectrum and condition number | Falsified | Full spectrum from the conjugacy `H = S R J_L R S`; `kappa_2 = cos^2(theta)/sin^2(theta/2)` with `theta = pi/(2L+1)`; simultaneous strict descent at every finite depth holds exactly for `0 < alpha <= 1/2`. |
| 4. Chords / Vogel | Universal `z_4` and `E_8` termination | Repaired | All defining `sl_N` chord weights vanish after deframing; `B_3` and `C_3` split at `T_4 = 34227/125` vs `8793/32`; continued `E_8` value `Y_4(beta) = -3875` refutes termination after cancellation. |

## Verification

Run from this directory:

```text
python3 -I -B verify_grand_convergence_certified.py
python3 -I -O -B verify_grand_convergence_certified.py
python3 -I -B -W error verify_grand_convergence_certified.py
```

All three modes exit 0, produce zero bytes on stderr, and produce
byte-identical stdout (verified with `cmp`).

## Receipts

- Verifier SHA-256 (36949 bytes):
  `177fa18816e21f7644d5a1731c350bc79922ee07c1d307a2f77aae0b029982cd`
- Stdout SHA-256 (615 bytes, identical in all three modes):
  `3b7f95cd978fbce234965c0e43983408610c21ada130fdc1db09410091a43f96`

Expected stdout:

```text
PASS 1a  Full matrices, nilpotence, original failure, Witt obstruction
PASS 1b  p-typical ghosts and sharp commutator order, i=0..8
PASS 2a  Catalan Gram, Hankel products and doubling, d=0..14 m=0..12
PASS 2b  Ising boxes, zero-temperature traces and shifted minors
PASS 3a  Jacobi conjugacy, characteristic polynomials and energy, L=1..24
PASS 3b  Projector gates, Eisenstein form and characteristic two
PASS 4a  Symbolic defining weights, deframing and symplectic signs
PASS 4b  33 root spectra, exceptional traces and 14 Deligne samples
PASS repaired statements and countermodels | B3/C3 T4 = 34227/125, 8793/32
```
