# Pal_n Lorentzian Obstructions, 3D Ising Char-2 Hasse-Frobenius Bridge, AKLT Finite-L Laws, and Tangent-Hankel Wallis Brackets

This standalone study formalizes four groups of algebraic, combinatorial, and number-theoretic theorems in pure-`Init` Lean 4.37.1 alongside an exact zero-float Python verifier. Every result uses exact integers and rational arithmetic with zero floating-point operations and zero Mathlib imports.

## Contents

- `PalLorentzianAkltHankelCfCore.lean`: 95 public pure-`Init` Lean 4.37.1 theorems (1,855 lines; zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero `set_option` overrides).

- `check_axioms.lean`: `#print axioms` audit covering all 95 public theorems (14 zero-axiom, 9 `[propext, Classical.choice]`, 72 `[propext, Classical.choice, Quot.sound]`, zero custom or compiler axioms).

- `verify_pal_lorentzian_aklt_hankel_cf.py`: self-contained Python 3 standard-library verifier using `int` and `fractions.Fraction` across 11 checks (1,334 lines; zero floats, zero bare `assert` statements).

- `SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## How to Replay

Run the exact Python verifier across all three isolated interpreter modes. All three runs exit 0 with empty stderr, byte-identical stdout SHA-256 `f4f4f495e40d79f2fff06a85614cdc1b9fb9e2cc16f989b51493195209ae4a66`, and payload SHA-256 `aacd5f1b6ce872fa920a5f8abae2f9694e51418a33b6652edc320613b31fcb7b`:

```bash
python3 -I -B verify_pal_lorentzian_aklt_hankel_cf.py > out_ib.json
python3 -I -O -B verify_pal_lorentzian_aklt_hankel_cf.py > out_iob.json
python3 -I -B -W error verify_pal_lorentzian_aklt_hankel_cf.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `PalLorentzianAkltHankelCfCore.lean` with warnings treated as errors, run the fresh kernel checker, verify all axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/PalLorentzianAkltHankelCfCore.olean" PalLorentzianAkltHankelCfCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh PalLorentzianAkltHankelCfCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/PalLorentzianAkltHankelCfCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Pillar | Certified theorems and witnesses |
|---|---|
| Pillar 1: `Pal_n` Lorentzianity and general-graph log-concavity dichotomy (21 theorems) | Proves universal ultra-log-concavity (ULC) failure on every `2d`-regular graph with `|V| >= n + 2` at ratio `(n + 1) / (n + 3)` for `d = 2, n >= 2` (`pal_ulc_d2_fails_all`) and `((d - 1)n - 1) / ((d - 1)(n + 1))` for `d >= 3, n >= 1` (`pal_ulc_d_ge_3_fails_all`), plus the finite-volume complement shift on `K_5` at `n = 4` (`a_2: 294 -> 290`, ratio `21 / 29 < 1`). Proves the universal `n = 1` degree-tail survival telescope (`pal1_survival_telescope`) and degree-gap refutation of ordinary log-concavity (`degree_gap_breaks_lc`), witnessed by `Windmill W_3` (`1 / 7`), `K_{2,6}` (`1 / 4`), weighted `K_3(1,1,5)` (`2 / 3`, recovering at `n = 2`), and stars `K_{1,m}` (`m >= 3`), contrasted with gapless controls `Bowtie W_2` and `K_{2,4}`. Proves the universal `n = 2` regular-graph division identity (`pal2_reg_div_identity`) and strict log-concavity margins `+9`, `+(12d - 3)`, and `+1` (`pal2_reg_strict_lc_all`). |
| Pillar 2: 3D Ising low-temperature isoperimetry and char-2 Hasse-Frobenius tower (20 theorems) | Proves universal `d(m) = floor(m^2 / 4)` rectangle-area maximality (`rect_area_le_lowTd`), unique even extremal square (`rect_extremal_even_iff`) vs two odd extremal rectangles (`rect_extremal_odd_iff`), strict superadditivity (`lowTd_strict_superadditive`), linear jump `floor(N / 2)` (`lowTd_step_diff`), and mod-2 Jacobi-theta parity. Proves universal char-2 Frobenius-4 Hasse-jet silence for `4 \nmid j` (`hasseF2_frob4_silent`) and intertwining `partial^{[4j]}(f^4) = (partial^{[j]} f)^4` (`hasseF2_frob4_commute`). Verifies 3D cubic closed walks `u_2..u_{12}`, integrality of `cubicPhi` through `t^16`, level-3 eta identity `(1 + Z(s)) E(s)^9 = E(s^3)^3`, walk-to-modular identity `(1 + Z(s)^2)^3 Phi_bar(Z(s) / (1 + Z(s)^2)) = J(s)^8` in `F_2[[s]] / (s^17)`, weighted-span dimension transport (`W_U`, `W_J`, `W_G`), and universal 3-adic odometer lifting `3^(n+1) | 2^(2 * 3^n) - 1` (`sft_thm18_3adic_odometer_universal`). |
| Pillar 3: Open spin-chain AKLT finite-`L` laws and Marshall no-go (25 theorems) | Proves universal AKLT finite-`L` triplet magnetization sum conservation (`aklt_mag_sum_eq_one_universal`) and reflection symmetry (`aklt_mag_palindromic`), matching exact `L = 2, 3, 4` ground-state profiles and singlet/triplet end-to-end correlators (`aklt_end_to_end_corr_L2_L3_L4`). Proves the universal triplet sign flip from `-1` at `L = 2` to strictly positive for all `L >= 3` (`aklt_triplet_sign_flip_universal`) and closed-form `O(3^(-L))` deviations from `-4 / 3` and `+4 / 9`. Proves the universal Marshall/stoquastic no-go `|S + 2kS| >= S` (`marshall_stoquastic_nogo`), universal 1-site screening impossibility (`one_site_never_screens_universal`), unique 2-site singlet channel iff `S` is even (`two_site_screens_iff_even_universal`), Ogata pi-rotation commutators (`-I_2` for `s = 1/2`, `+I_3` for `s = 1`), universal dimer-gap rational floor `> 8 / 17` via sum of squares (`cor78_dimer_gap_gt_8_17_universal`), and Halmos Pythagorean dilation (`cor85_halmos_dilation_norm_identity`). |
| Pillar 4: Pickett-Coleman Tangent S-fraction, 2-adic Hankel valuations, and Wallis brackets (29 theorems) | Proves the universal binary carry identity `s2(m + 1) + v2(m + 1) = s2(m) + 1` (`binary_carry_law`), multiplicativity of `v2`, universal Legendre factorial law `v2(n!) + s2(n) = n` (`legendre_v2_fact_universal`), universal Kummer central-binomial law `v2(C(2m, m)) = s2(m)` (`kummer_v2_central_binom_universal`), and universal reduced Wallis valuation `v2(W_{2m}) = 4m - 2 s2(m) >= 2m` (`wallis_even_v2_universal`). Verifies Tangent numbers `T_1..T_{13}`, `gcd(P_6, Q_6) = 9`, Tangent Hankel determinants (`H_1..H_4`) and valuations `v2(H_n^(0)) = [0, 2, 8, 16, 30, 46]` and `v2(H_n^(1)) = [1, 5, 12, 23, 38, 56]`, universal mod-2 singularity for all `n >= 2` (`tangent_hankel_mod2_singular_universal`), and polynomial-certified `O(1/m^2)` Wallis envelopes (`wallis_U_monotone_poly_identity`, `wallis_L_monotone_poly_identity`, `wallis_bracket_speedup_gt_16m`) achieving `> 16m`-fold width collapse for all `m >= 1`. |

## Scope and Limits

The Lean theorems certify universal algebraic, arithmetic, and combinatorial statements alongside concrete finite-order kernel checks.

In `verify_pal_lorentzian_aklt_hankel_cf.py`, the 3D cubic-walk mod-2 bridge is checked through degree 48, weighted-span dimensions `W_U`, `W_J`, and `W_G` are checked for `N = 0..8` at truncation 160, exact AKLT rational nullspaces are solved for `L = 2, 3, 4`, and Tangent Hankel determinants are verified for `n = 1..6`.
