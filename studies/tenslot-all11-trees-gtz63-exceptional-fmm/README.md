# Arbitrary-Tree Ten-Slot Hodge, GTZ-6-3 Layer-2, Exceptional Cases (03, 04, 06), and Integral Rank-Jump Study

This study packages 66 standalone Lean 4.37.1 theorems (using only the core `Init` library, with no Mathlib, no `Std`, no `sorry`, and no `native_decide`) together with an independent zero-float Python verifier across four connected problems in integral algebra and representation theory.

## Contents

- `TenSlotAllTreesGtz63ExceptionalFmmCore.lean`: pure-`Init` Lean 4.37.1 formalization covering all four pillars below.

- `check_axioms.lean`: prints the exact axiom dependency of all 66 public theorems.

- `verify_tenslot_all11_gtz63_exceptional_fmm.py`: standalone Python verifier using only the standard library (`int` and `fractions.Fraction`), zero floats, zero bare `assert` statements, and built-in mutation traps.

- `SHA256SUMS.txt`: SHA-256 manifest for the study files.

## What Is Proven

| Section | Certified Results |
| --- | --- |
| Section 0: Pure-`Init` algebraic helpers (`10` theorems) | Proves range-quantifier soundness (`allRange_sound`), block splitting (`countRangeAux_split`), identity determinant checks, ring commutativity, associativity, and left distributivity for `Z[sqrt 5]`, linearity of the `Sym_3(Z[sqrt 5])` Frobenius inner product, and the universal 6-dimensional Gram-kernel lemma (`sym3_gram_row_kernel_universal`). |
| Pillar 1: Arbitrary-tree `prob:ten-slots` (`m = 5`, `C_5 = 42`, `20` theorems) | Proves universally for all `m >= 2` and `1 <= k < m` that product saturation caps at `(k - 1) + (m - k - 1) = m - 2 < m - 1`. Proves symbolically for all integers `p, a_0, a_1, a_2, a_3` that the degree-1 Veronese class vanishes on the weight-0 word and equals `p * (a_2 - a_1) * (a_3 - a_1) * (a_3 - a_2)` on the slot-0 weight-1 word. Evaluates the 6-slot, 64-word twisted conic `alpha_(nu_2)` at `p = 7` from scratch, proving exact vanishing below weight 2, divisibility by `49`, and non-divisibility by `343`. Certifies all 11 non-isomorphic unrooted 10-leaf binary trees (`OEIS A000672(10) = 11`) embedded in `T_2` plus 7 non-binary, star, dumbbell, and stretched trees (`T_3`, `p = 5`, `p = 11`, gap-8, depth-10): pairwise Bruhat-Tits distance-profile non-isomorphism (`55/55` pairs), strict-leaf validity on all `18/18` trees versus failure on all `4/4` degeneracy boundaries (one doubled leaf, one interior root, all equal), nonzero mod-`p` cokernel, absence of `p^2`-torsion (`H_p / Pi_p ~= Z / p Z`), closure by a single incoming-ray twisted quartic on `18/18` trees, and failure of the standard Veronese class on `11/11` binary `T_2` trees (`0/11` pass) and `6/7` other strict-leaf trees (passing only on the `p = 11` star). |
| Pillar 2: GTZ-6-3 exact Layer-2 cuts, Somos-4 `E/F_53`, and 5-adic Newton hull (`13` theorems) | Proves exact rational `det G_7(trine, v_7) = 256 / 729 = 2^8 / 3^6 > 0` via the cleared integer matrix `M_7 = 9 G_7`, scaled inverse `M_7 * Adj_36 = 36 I_7`, and invertible `S_3 x S_3 x Z_2` block diagonalization `M_7 * P_7 = P_7 * B_7` (`det M_7 = 6^4 * 12 * (18 * 9 - 3 * 18) = 1,679,616`). Constructs the exact `Z[sqrt 5]` linear dependence expressing `160 * v_7 v_7^T` in terms of the six icosahedral rank-1 projectors, proving every row of the `7 x 7` icosahedral Gram matrix annihilates the dependence vector (`det G_7(ico, v_7) = 0`). Exhaustively enumerates all `53 x 53 = 2,809` affine pairs for the Somos-4 spectral curve `y^2 + xy + y = x^3 - x^2 (mod 53)` to certify `55` projective points, the unique singular node `(41, 32)`, universal shifted tangent cone `v^2 + uv + 37u^2 - u^3 (mod 53)`, non-quadratic-residue discriminant `12` (non-split torus order `54`), and Laurent integrality through `n = 28` with first divisibility `53 | a_28`. Certifies the 5-adic Newton hull `[(0, 0), (3, 1), (4, 4)]` and the Whitney umbrella polar splitting (`chi = 2`). |
| Pillar 3: Exceptional-Cases Papers 03, 04, and 06 (`12` theorems) | Verifies zero residuals across all 20 elliptic conjugacy-class columns of `W(E_8)` for both Paper 03 virtual-character relations and bad-prime cuspidal counts (`10, 8, 5` for `E_8`). Verifies Paper 04 short-chord inequalities (`0 < p_1 / m_1 < p_2 / m_2 < 1`) on all `G_2` (2) and `E_6` (7) refuted tuples plus the 5-type total `4,617`. Certifies bare-Cartan positive-root tables (`36`, `63`, and `120` strictly lex-sorted positive roots with `r^T C r = 2`) for `E_6 / P_2`, `E_7 / P_1`, and `E_8 / P_8`, proving coadjoint dimensions `21, 33, 57`, Heisenberg gradings `{1: 20, 2: 1}`, `{1: 32, 2: 1}`, `{1: 56, 2: 1}`, Weyl quotients `72, 126, 240`, half-Coxeter periods `6, 9, 15`, and the universal identity `n + n (h^v - 1) = n h^v`. |
| Pillar 4: Fast-matrix-multiplication unimodular dilation and local-socle rank jumps (`11` theorems) | Proves unimodularity and explicit integer inverses for both `M_2, M_2 - I_2` (`det = -1`) and `M_3, M_3 - I_3` (`det = 1`), the universal Frobenius coin decomposition `d = 2a + 3b` for all `d >= 2`, the integral rank bound `48 * 7 = 336 < 343 = 7^3`, and lattice-clearing determinants `11` and `5`. Certifies the exact `d = 2` (`s = 3, p = 3`, gap `3/2`) and `d = 3` (`s = 25, p = 5`, gap `5/3`) integral-vs-field rank-jump matrices (`G C = D G`, nilpotency mod `p`, and first detecting moduli `9` and `125`). Proves universally for all `p, b` that `N_b = [[0, 1], [0, p^b]]` satisfies `N_b^2 = p^b N_b`, diagonalizes with eigenbasis determinant `p^b`, yields a 1-dimensional mod-`p` socle when `p >= 2` and `b >= 1`, and satisfies the 1D-socle rank-jump inequality `2d - 1 <= d + e` and grouped power identity `2^q + (2^q - 1) = 2^(q+1) - 1`. |

## How to Replay

Run the Python verifier across all three isolated interpreter modes. All three runs exit 0 with empty stderr and byte-identical stdout SHA-256 `3840fab4c85cbf4728ae083021c68bd0903a87739c22fd8091813b744ef7346e`:

```bash
python3 -I -B verify_tenslot_all11_gtz63_exceptional_fmm.py > out_ib.json
python3 -I -O -B verify_tenslot_all11_gtz63_exceptional_fmm.py > out_iob.json
python3 -I -B -W error verify_tenslot_all11_gtz63_exceptional_fmm.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `TenSlotAllTreesGtz63ExceptionalFmmCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/TenSlotAllTreesGtz63ExceptionalFmmCore.olean" TenSlotAllTreesGtz63ExceptionalFmmCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh TenSlotAllTreesGtz63ExceptionalFmmCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/TenSlotAllTreesGtz63ExceptionalFmmCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Scope Limits

For `m = 2` (symbolic over all integers) and `m = 3` (64 words at `p = 7`), Bruhat-Tits vanishing orders are evaluated directly inside Lean. For `m = 5` (1,024 words, rank 42), Lean certifies the 11-tree `OEIS A000672` distinctness, strict-leaf versus degeneracy predicates, pairwise distance profiles, and mod-`p` / mod-`p^2` cokernel and twisted-quartic closure certificates.

The standalone Python verifier independently constructs every 42 x 1,024 saturation basis and 2,730-generator product matrix from scratch. The open real-vs-complex `GtzWeighted(6, 3)` inequality and a general-`m` algebraic proof of arbitrary-tree internal-edge absorption remain open.
