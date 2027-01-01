# Characteristic-p Walsh Divided-Power Obstruction and 2-Adic LTE Theorem

This study provides a standalone Lean 4.37.1 proof file (38 public theorems, zero external imports) and an exact Python standard library verifier. The Lean file proves two universal results; the Python verifier performs finite independent arithmetic checks: no rational number satisfies `(y + 1)^k - y^k = 2^(k - 1)` for `k >= 3`, and no polynomial in the summed deletion operator `D_-` can compute the degree-`p` divided-power pass modulo `p^e`.

## Contents

- `CharPWalshSftLte.lean`: 1,630 lines, 38 public theorems using only Lean 4.37.1 `Init`, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

- Universal 2-adic Lifting the Exponent (LTE) core (14 theorems): proves `d | k` (`sft_denom_dvd_k`), `2 | d` (`sft_denom_even`), and `0 < n < d` for even `k` (`sft_even_k_bounds`), establishes 2-adic LTE (`lte_two_even`), and proves `(n + d)^k - n^k != 2^(k - 1) * d^k` for all `k >= 3` and `d > 0` (`sft_no_rational_solution`), plus the `k = 3` golden-ratio reduction.

- Exact integer threshold core (3 theorems): characterizes `u(a) = min(a, floor(a / 2 + sqrt(a)))` without floating point (`uBand_ge_iff`) and proves for every `p >= 1` that `a_p = 2p + 2 - isqrt(8p + 4)` satisfies `u(a_p) >= p` and `u(a_p - 1) < p` (`first_obstruction_threshold_exact`), including `a_3 = 3`, `a_5 = 6`, `a_7 = 9`, `a_11 = 15`, and `a_251 = 460`.

- Concrete deletion algebra and divided-power obstruction (10 theorems): proves `B_i^2 = 0`, `B_i B_j = B_j B_i`, `D_-(a)^k = k! * D_-^{[k]}(a)`, `p | D_-(a)^k` for all `k >= p`, non-vanishing `D_-^{[p]}(eTop a)(dropFirst p) = 1` for every `a >= p`, and that no integer polynomial `P(D_-)` matches `D_-^{[p]}` or the projected exponential `E_+(D_-; u(a))` modulo `p^e` (`p >= 2`, `e >= 1`).

- Prime factorials, CRT lifting, and Lucas congruence (11 theorems): proves Euclid's lemma (`prime_dvd_mul`), `p | u! <-> p <= u` (`prime_dvd_fact_iff`), non-invertibility of `u!` mod `p^e` (`fact_not_unit_mod_prime_pow`), Vandermonde (`vandermonde`), universal `choose a p % p = (a / p) % p` (`lucas_choose_prime_mod`), `p | choose a p <-> a % (p * p) < p`, and `p = 3` witnesses (`a = 3, 10`).

- `check_axioms.lean`: 40 lines, prints `#print axioms` for all 38 public theorems in `CharPWalshSftLte`.

- `verify_charp_sft_lte.py`: 349 lines, exact integer and `fractions.Fraction` verifier using only the Python standard library, with zero bare `assert` statements. Checks 500 integer thresholds, 768 full `2^a` matrix identities, 800 Legendre valuations, 2,400 prime-power factorial checks, 3,000 2-adic LTE identities, and 33,840 signed rational pairs on the finite grid k=3..14, d=1..30 and n=-3d..3d (including non-coprime pairs). The general result is proved by Lean, not inferred from this finite grid.

  The Python verifier also contains an ancillary audit-errata suite: an exact qutrit rational inequality and a finite weighted-shift Kreiss witness norm-versus-squared-norm check. Those are retained for reproducibility of the archived receipt; they concern separate studies and are not evidence for either headline result here.

- `SHA256SUMS.txt`: SHA-256 checksums for the four verified files in this directory.

## Scope Limits

The threshold theorem proves the stated formula reaches the threshold and its predecessor does not. Monotonicity of u is not separately formalized in this file, so the theorem name alone does not establish global firstness.

The characteristic-`p` obstruction proves that no polynomial in the summed operator `D_-` (including Frobenius powers, Lucas reweightings, or lifts to `Z / p^e Z`) computes `D_-^{[p]}` or `E_+(D_-; u(a))` once `u(a) >= p`. It does not rule out arbitrary `F_p`-linear circuits for the Walsh-Hadamard transform `H_n`; whether fixed odd characteristic admits `o(N log N)` `F_p`-linear circuits stays open.

## Verification

Compiled and checked in this directory with Lean 4.37.1 and `leanchecker` (zero errors, zero warnings):

```bash
lean -M 2048 -j 1 -DwarningAsError=true --root=. -o CharPWalshSftLte.olean CharPWalshSftLte.lean
LEAN_PATH=. leanchecker --fresh CharPWalshSftLte
LEAN_PATH=. lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
```

All 38 public theorems passed `#print axioms` with zero custom or non-standard axioms: 1 depends only on `propext`, 1 depends only on `Quot.sound` and `propext`, and 36 depend only on standard Lean axioms (`Classical.choice`, `Quot.sound`, `propext`).

Python verifier checked across three isolated modes (byte-identical 2,126-byte JSON output, empty stderr):

```bash
python3 -I -B verify_charp_sft_lte.py
python3 -I -O -B verify_charp_sft_lte.py
python3 -I -B -W error verify_charp_sft_lte.py
```

Output SHA-256 across all three modes: `ec181b83ba0a5ae0baae307614dad29c9dae0ad9e01806d8169194f1c794145d`.
