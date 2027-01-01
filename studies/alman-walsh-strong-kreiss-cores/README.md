# Modular Walsh-Hadamard and Hilbert-Space Kreiss Algebraic Cores

This study packages a standalone Lean 4.37.1 proof file (42 public theorems, zero external imports) and an exact Python standard library verifier. Together they check integer Walsh-Hadamard three-pass identities, modular discrete Fourier transform (DFT) invertibility rules, and Hilbert-space Strong-Kreiss identities with finite shift counterexamples.

## Contents

- `AlmanKreissCore.lean`: 42 public theorems, Lean 4.37.1 `Init` prelude only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

- Integral three-pass and Walsh-Hadamard core (14 theorems): proves the 1-bit block rule (`one_bit_three_pass_block`), rise cancellation (`one_bit_rise_cancel`), scalar subset alternating sums (`walsh_integral_factorization`), Chebyshev-band convexity (`chebyshev_band_convex`), product of scalar bit coefficients (`multiBitThreePass_eq_delta`), and unprojected base cases a=1..4 (all states in the band) and the first nontrivial projected test a=5 (weights 0 and 5 excluded).

- Modular obstructions and cyclic DFT core (12 theorems): proves `k ∣ k!` (`self_dvd_fact`), the byte-prime cutoff `u(459) = 250 < 251 = u(460)` (`byte_prime_cutoff_251`), the 2x2 shear normalization over `{2, 3, 5}` (`eq63_shear_exact`), cyclic DFT invertibility mod `17, 25, 49, 121, 257`, the mod `9` obstruction, the divisor rule, and odd signed-shift units.

- Kreiss algebra and two-power rescue core (9 theorems): proves cleared-denominator Kreiss identities (`kreiss_param_K_d`, `kreiss_param_b_D`, `kreiss_param_two_sub_b_mul_d`), second-variation curvatures (`constrained_hessian_gp`, `constrained_hessian_g2_sub_gp`), Strong-Kreiss variance and resolvent rules, a polynomial inequality relevant to `||(I + Q_0)/2||_2 < K` conditional on an unproved norm formula, and pointwise exceedance at `c = d/2`.

- Finite Gram, shift witness, and gap core (7 theorems): proves 1D tent-kernel Gram samples (`tent_pair_indicator_count`, `tent_gram_exact_sample1`, `tent_gram_exact_sample2`), two finite Strong-Kreiss shift violations at `K = 13/12` and `K = 5/4` (`shift_strong_kreiss_violation_K13_12`, `shift_strong_kreiss_violation_K5_4`), and two exact gap certificates (`K = 5/4`, `K = 5/3`).

- `check_axioms.lean`: runs `#print axioms` on all 42 public theorems in `AlmanKreissCore`.

- `verify_alman_kreiss.py`: exact integer and `fractions.Fraction` verifier using only the Python standard library, with zero bare `assert` statements. Checks projected bands for `a = 1` to `8` (77,604 pairs, 5,460 Walsh entries), modular DFT cases (54 byte primes, 363-bit lcm), six shift witnesses, and seven Kreiss parameter sets.

- `SHA256SUMS.txt`: SHA-256 checksums for the four verified files in this directory.

## Scope Limits

This study verifies exact integer, cleared-denominator rational, modular, and finite-witness algebraic identities. It does not formalize matrix/operator compositions for the scalar Walsh identities, the operator-norm formula used in the Kreiss interpretation, infinite-dimensional Hilbert-space limits, or asymptotic circuit bounds. No external source fidelity has been established. The prime-factor reduction for a prime-power modulus is not proved by the modular lemma.

## Verification

Compiled and checked in this directory with Lean 4.37.1 and `leanchecker` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o AlmanKreissCore.olean AlmanKreissCore.lean
LEAN_PATH=. leanchecker --fresh AlmanKreissCore
LEAN_PATH=. lean -DwarningAsError=true check_axioms.lean
```

All 42 public theorems passed `#print axioms`: 16 depend on no axioms, and 26 depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Python verifier checked across three isolated modes (byte-identical 2,429-byte JSON output, empty stderr):

```bash
python3 -I -B verify_alman_kreiss.py
python3 -I -O -B verify_alman_kreiss.py
python3 -I -B -W error verify_alman_kreiss.py
```

Output SHA-256 across all three modes: `3bbc9a783aef603d57f97fa82a44eee0e40ad2ac75ee6117816bfbf77d89e827`.
