# SL(2) Characteristic-2 Hochschild Cocycle, Engel Nilpotency Wall, and GCL Bounds

This study provides 65 standalone Lean 4.37.1 theorems (`Init` only) and an exact Python verifier. It covers four units: the universal characteristic-2 cocycle obstruction for `SL(2)`, the sharp Engel nilpotency wall on `gl_2` and `Mat3`, the Killing form characteristic-2 collapse on `sl_2`, and graph-canonical-labeling combinatorial bounds over `Nat`.

## What is proved

| Unit | Key Lean theorems (`Sl2Char2HochschildEngelCore.lean`) | Independent Python verifier (`verify_sl2_char2_hochschild_engel.py`) |
| --- | --- | --- |
| **1. Mat2 ring and universal char-2 cocycle (18 theorems)** | `mul_assoc`, `det_mul`, `cayley_hamilton`, `adj_mul`, `sq_mul_entrywise`, `act_mul_mod2`, `z_mul_universal` (headliner), `z_cocycle_mod2`, `z_cocycle_char2`, `z_obstruction_nonzero_witness`, `not_dvd_two_of_gt_two` | Replays the universal identity `z(gh) = det(h)*z(g) + act(g)(z(h)) + 2*h.b*h.c*z(g)` on 500 random integer matrix pairs, verifies the mod-2 collapse, and checks the explicit char-neq-2 witness `g=[[1,1],[0,1]]`, `h=[[2,1],[1,1]]` with obstruction `(2,0)` |
| **2. Engel nilpotency wall (27 theorems)** | `br_antisymm`, `br_self`, `br_jacobi`, `tr_br`, `nilpotent_sq_eq_zero`, `adIter3_nilpotent_eq_zero`, `adE_sq_F_ne_zero`, `adE_sq_mod2_eq_zero`, `adIter3_5_eq_zero`, `adIter3_4_ne_zero_witness`, `adIter3_4_E31_exact`, `adIter3_4_mod2_eq_zero`, `adIter3_4_mod3_eq_zero` | Verifies universal Jacobi identity on 300 random triples, `(ad N)^3 = 0` for 200 random nilpotent `2x2` matrices, sharp witness `(ad E)^2(F) = -2E != 0`, char-2 collapse, and the `Mat3` wall `(ad X)^5 = 0` vs `(ad X)^4(E31) = 6*E13 != 0` for `X = E12+E23` |
| **3. Killing form char-2 collapse (18 theorems)** | `bracket_e_f`, `bracket_h_e`, `bracket_h_f`, `h_central_mod2`, `killing_ee` through `killing_ff`, `killing_det`, `killing_mod2_collapse`, `killing_sl2_simp` | Checks all 9 Killing matrix entries on the `sl_2` basis `{e,h,f}`, determinant `-128`, universal mod-2 vanishing on 100 random traceless pairs, and `[h,e] = 2e`, `[h,f] = -2f` center collapse mod 2 |
| **4. GCL combinatorial bounds (7 theorems)** | `fact_pos`, `fact_ge_n`, `fact_le_pow`, `branch_degree_bound`, `branch_degree_sharp`, `partition_bound`, `aut_generator_bound` | Verifies factorial positivity, `n <= n!`, `n! <= n^n` for `n=1..10`, branch-degree bounds, and the `(n+1)^2` automorphism generator bound |

In addition, the module defines the `Mat2`, `Vec`, and `Mat3` structures with their ring operations (not counted as theorems).

## Scope and boundaries

In Unit 1, the headliner `z_mul_universal` proves the exact identity `z(gh) = det(h)*z(g) + act(g)(z(h)) + 2*h.b*h.c*z(g)` over ALL integer matrices `g`, `h`.

The term `2*h.b*h.c*z(g)` is the characteristic-2 obstruction: modulo 2 it vanishes, turning `z` into an exact 1-cocycle `z(gh) = det(h)*z(g) + act(g)(z(h))` (mod 2). When `det h = 1` and `2 = 0`, this reduces to the `SL_2` cocycle `z(gh) = z(g) + act(g)(z(h))`.

The witness `z_obstruction_nonzero_witness` exhibits `g`, `h` with `det g = det h = 1` where the obstruction equals `(2,0) != 0`, proving the collapse is sharp in every characteristic `> 2`.

In Unit 2, `adIter3_nilpotent_eq_zero` proves `(ad N)^3 = 0` for ALL `Y` when `N` is nilpotent (`tr N = 0`, `det N = 0`). The bound `3 = 2*2-1` is sharp: `adE_sq_F_ne_zero` shows `(ad E)^2(F) = -2E != 0`.

For the regular nilpotent `3x3` matrix `X = E12+E23`, `adIter3_5_eq_zero` proves `(ad X)^5 = 0` on all `Mat3` while `adIter3_4_ne_zero_witness` shows `(ad X)^4(E31) = 6*E13 != 0`, confirming the sharp Engel bound `2n-1 = 5` for `n = 3`.

In Unit 3, the Killing form `K(X,Y) = 4*tr(XY) - 2*tr(X)*tr(Y)` on `sl_2` has matrix `[[0,0,4],[0,8,0],[4,0,0]]` with determinant `-128`. All entries are even, so the form degenerates completely modulo 2. The center collapse `[h,e] = 2e`, `[h,f] = -2f` shows `h` becomes central in `sl_2(F_2)`.

In Unit 4, the combinatorial bounds are stated over `Nat` as universal inequalities. They capture the bare arithmetic content of branch-degree and automorphism-generator bounds without formalizing the full graph-theoretic definitions.

## Files

| File | Purpose |
| --- | --- |
| `lean/Sl2Char2HochschildEngelCore.lean` | 65 public theorems using Lean 4.37.1 `Init` only (zero Mathlib, zero `sorry`, zero `native_decide`, zero `set_option`) |
| `lean/check_axioms.lean` | Prints `#print axioms` for all 65 public theorems |
| `verify_sl2_char2_hochschild_engel.py` | Independent standard-library Python verifier using exact `int` (9,361 checks, zero floats, zero bare `assert`, 8 mutation traps) |
| `lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
| `SHA256SUMS.txt` | SHA-256 checksums for the study files |

## Reproducing verification

Run the exact Python verifier in three strict isolated modes (all three exit 0 with byte-identical stdout):

```bash
python3 -I -B verify_sl2_char2_hochschild_engel.py > out1.txt
python3 -I -O -B verify_sl2_char2_hochschild_engel.py > out2.txt
python3 -I -B -W error verify_sl2_char2_hochschild_engel.py > out3.txt
diff -q out1.txt out2.txt && diff -q out1.txt out3.txt
rm -f out1.txt out2.txt out3.txt
```

Compile the Lean file with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
cd lean
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/Sl2Char2HochschildEngelCore.olean" Sl2Char2HochschildEngelCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh Sl2Char2HochschildEngelCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/Sl2Char2HochschildEngelCore.olean" && rmdir "$TMPD"
cd ..
sha256sum -c SHA256SUMS.txt
```
