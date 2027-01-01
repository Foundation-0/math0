# Kreiss Tridiagonal Resonance, Rudd Descent, Exceptional-Group Obstructions, and Laver Rigidity

This standalone study formalizes four groups of algebraic, number-theoretic, and combinatorial theorems in pure-`Init` Lean 4.37.1 alongside an independent Python verifier. It gives machine-checked proofs for rational matrix recurrences, finite-field transforms, root-system orbits, and self-distributive tables without Mathlib or floating-point arithmetic.

## Contents

- `KreissRuddExceptionalLaverCore.lean`: 72 public pure-`Init` Lean 4.37.1 theorems (9 shared 2-adic and range lemmas, 17 Pillar 1, 16 Pillar 2, 15 Pillar 3, 15 Pillar 4; zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero `set_option` overrides).

- `check_axioms.lean`: `#print axioms` audit covering all 72 public theorems (28 zero-axiom, 2 `[propext]`, 6 `[propext, Classical.choice]`, 36 `[propext, Classical.choice, Quot.sound]`, zero custom or compiler axioms).

- `verify_kreiss_rudd_exceptional_laver.py`: self-contained Python 3 standard-library verifier using `int` and `fractions.Fraction` across all four pillars (zero floats, zero bare `assert` statements).

- `SHA256SUMS.txt`: SHA-256 manifest sealing the four study files.

## Statement and attribution scope

The source documents behind the legacy labels Kreiss, Rudd, `paper01`, `paper02`, `paper05`, `paper09`, and the Laver/Ore comparison are not identified by author, title, revision or URL in the supplied artifact. Their precise antecedents and historical priority are unknown. These are local calculations and formalizations of the displayed statements, not claims of new results over verified literature. No external source or novelty search was performed in this editorial revision.

## Certified Results

| Section | Certified theorems and finite witnesses |
|---|---|
| Shared 2-adic and range core (9 theorems) | Universal range soundness (`allRange_sound`), block count splitting (`countRangeAux_split`), and universal 2-adic valuation uniqueness, multiplicativity, and strict ultrametric subtraction (`hasV2_sub_strict`). |
| Pillar 1: Kreiss tridiagonal 2-adic resonance wall, continuum Volterra `L_b`, and sharp norm separation (17 theorems) | Lean proves the integer recurrence and valuations for `A_n`; Python alone checks the link `A_n = 48^n n! D_n` for n <= 40 (`b = 2/3, d = 1/2, s = 1/2`): `A_n > 0` and `v_2(D_n) = -4n` for all `1 <= n <= 31`, the resonance break at `n = 32` (`147 * 32 + 32 = 128 * 37`, shifting `v_2(D_32)` from `-128` to `-126`), and post-resonance stabilization (`v_2(D_n) = -4n + 4` for `n = 33..35`), the D_n and Hilbert-Hankel determinants are Python comparisons (Lean checks the five supplied integer valuations only). Proves universal cleared-denominator 1D-Hardy square identities for `L_b = 1 + d/dy - b/(2y)`, the universal critical `b = 1/2` Legendre-Pochhammer gap `1`, the universal supercritical step threshold, and the `b = 8/9` comparison at k=5 versus k=6 (first exceedance checked only by Python). Proves universally via a 4-term binomial lower bound that `K_0(n) = 4(n/(n+1))^(n+1) < 3/2` for all `n >= 1`, alongside the Hilbert golden bracket `beta(3/2) in (0.854, 0.855)` and continuous-time gap `e(n - 1/2 - 1/(16n)) < C*(n)` for `n = 2..6`. |
| Pillar 2: Rudd adjacent-odd descent, `PG(2, 37)` geometry, chess tournaments, and two-coin mixing (16 theorems) | Certifies the Teichmuller-Radon identity `R S = S R = p I (mod p^2)` on `P^1(F_p)` for `(p, k) = (5, 1), (7, 1), (7, 2)` and the elementary sum of p ones, not a universal matrix identity. Certifies the full `S_5` pentagon ordered-pair Smith Normal Form `[1^6, 2^3, 10^3]` via explicit unimodular dual matrices (`V * V_inv = I_12`, `B_12 * M_20 * V = D`, `M_20 * V = Q_20 * D`, and `Ann_10 * M_20 = 10 I_12`), mod-2/5/10 sharpness obstructions, and the `a = 1` edge-only rank-6 free kernel (`M_a1 * K_a1 = 0`, `L_a1 * K_a1 = I_6`). Proves universally that `q % 5 = 2` implies `|PGL_3(F_q)| % 5 = 3` (barring order-5 collineations in `PG(2, 37)`), non-collinearity of all 20 triples of the octahedral `S_4` 6-arc, and literal sums 900 and 46; Python alone enumerates 900 legal seventh points and the 46 actual orbits. Proves the universal chess separation between transfer monotonicity (`d >= 1/3`) and edge Lorentzianity (`d >= 1/2`) plus `n = 3` witnesses on `[1/3, 1/2)`. Proves universally that the two-coin Markov matrix `8P` has characteristic polynomial `t^3 (t - 8)`, exact two-step mixing `(8P)^2 = 16 J_4`, 3:1 flux asymmetry, and a nonzero index-2 nilpotent Jordan block. |
| Pillar 3: Exceptional-group obstructions across `I_2(6)`, `G_2`, `E_7`, and 4D symplectic quotients (15 theorems) | Certifies the `I_2(6) = W(G_2)` reflection relations (`r_0 = [[-1, 0], [-1, 1]]` commuting with `s_2` and negating `(2, 1)`), the `K_{3,3}` induced Euler operator `Omega_c` (`Omega_c^3 = 9 Omega_c`, explicit integer diagonalization to `diag(3, -3, 0, 0, 0, 0)`, Casimir `9 != 0`), and conditional equal-dimension arithmetic with the numeral inequality `280 < 512`; no E7 representation, involution trace, or cuspidal-character exclusion has been established. Checks divisibility on 33 listed cases; the base counts are (24,6,3), with +3 and +6 literal additions unsupported by group data. Neither Lean nor Python certifies a 42-group partition; the verifier's `paper02_groups: 42` is a historical constant, not a computed result. Checks the cyclotomic factorization `Phi_120(X) * Q_28(X) = X^60 + 1`, and binary polyhedral coincidence checks. Certifies the 56-element `E_7` minuscule orbit (pairwise distinct and closed under all 7 simple reflections), dominant 8-step minuscule Littelmann path for `(3 omega_2 + 3 omega_7, 2 omega_1 + omega_4, 2 omega_1 + omega_4)`, and all 63 simple reflections chained in three 21-step blocks to `w_0 = -I_7`. Certifies the `G_2` 12-root centralizer dimensions (`8` long vs `6` short, defect `2`) and Kac `(0, 1, 0)` grading. |
| Pillar 4: Laver table `A_1..A_4` disintegration rigidity and non-absorbing Ore mirage break (15 theorems) | Certifies left-distributivity and generator axioms for all four Laver tables `A_1..A_4` (`2, 4, 8, 16`), surjective LD-homomorphisms `p_n: A_{n+1} -> A_n`, and exhaustive unique upper-half LD-section rigidity across all `4`, `16`, and `256` sections (`count = 1`, unique mask `2^N - 1`). Proves universally that no fixed-point-free involution admits an equivariant section on an inhabited base, paired with the `0 / 16` symmetric 2-sheeted cover check on `Z/8Z -> Z/4Z`. Proves bitmask soundness on `A_4` and certifies the exact non-absorbing Ore failure sequence `3 = 3^1` (`A_1`), `9 = 3^2` (`A_2`), `27 = 3^3` (`A_3`), breaking to `89 != 81 = 3^4` (`+8` excess) at `A_4` alongside the period plateau `1, 2, 4, 4`. |

## How to Replay

Run the Python verifier across all three isolated interpreter modes. All three runs exit 0 with empty stderr, byte-identical stdout SHA-256 `5ffdf742eb412ecafc61b0bd77b132f85e0a10acfd6df3f25474db92cefa2b26`, and payload SHA-256 `c71b2fa7c950bec6aa764cacdf6f4932474d4a1ab91e2dabeb00369b5633f959`:

```bash
python3 -I -B verify_kreiss_rudd_exceptional_laver.py > out_ib.json
python3 -I -O -B verify_kreiss_rudd_exceptional_laver.py > out_iob.json
python3 -I -B -W error verify_kreiss_rudd_exceptional_laver.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `KreissRuddExceptionalLaverCore.lean` with warnings treated as errors, run the fresh kernel checker, verify all axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/KreissRuddExceptionalLaverCore.olean" KreissRuddExceptionalLaverCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh KreissRuddExceptionalLaverCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/KreissRuddExceptionalLaverCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Scope Limits

This module certifies finite algebraic, modular, cleared-denominator rational, root-orbit, and combinatorial theorems. Analytic continuum limits on infinite-dimensional Hilbert spaces, global Galois cohomology over number fields, infinite-dimensional set-theoretic forcing constructions, and exhaustive 33.8-million-triple Horn-cone enumeration remain outside this standalone pure-`Init` file.
