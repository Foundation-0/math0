# Hadwiger-Nelson Finite Cores and Cyclic Axiom Closure

This study provides standalone Lean 4.37.1 proofs (`Init` only, 46 theorems) and a pure standard-library Python verifier. It covers four finite results from the Hadwiger-Nelson plane coloring problem and multi-kernel proof auditing.

## What is proved

| Component | Lean theorems (`Chromatic7FiniteCore.lean`) | Python verifier (`verify_chromatic7_becker.py`) |
| --- | --- | --- |
| **Triangulated curvature ceiling** | `prop446_center_le_twelve`, `prop446_valence10_bound` (`V <= 72`), `prop446_valence11_bound` (`V <= 84`) | 6 exact rational spherical cosine brackets (Machin pi and alternating Taylor enclosures) and local boundary depth bounds (`<= 10`, center `<= 9`) |
| **Sparse icosahedral orbit spectrum** | `orbit_euler_counts`, `ico_const_face_sums_eq`, `orbit_odd_degree_dichotomy`, `orbit_degree_six_impossible`, `orbit_sparse_spectrum` (`d in {1, 2, 4, 7}`, orbit sizes `{60, 120, 240, 420}`) | Feasible branch-vector counts `{1:1, 2:36, 3:0, 4:210, 5:0, 6:36, 7:1}`, explicit surface construction and BFS diameters for all 6 isomorphism classes (max diameter 6 at `d = 7`, `V = 72`), and all 10 `V = 84` valence-11 variants |
| **Two-region Fejer edge bound (`<= 245,622`)** | `region_cap_sound`, `fejerWeightedSq_mono`, `fejer_leaf_contradiction`, `interval_partition_covers`, `a7_effective_edge_threshold`, `a7_native_degree_bounds`, `a7_all_49_leaves_certified` | Independent check of all 49 interval margins (8 + 18 + 23 leaves covering `[0, 11720]`, `[0, 11387]`, `[0, 10006]`), all 7,840 integer cap values in `a7_49leaf_witness.json`, all 6 exact native-degree fractions (`d = 24..29`), and `245622 * eff < 1 <= 245623 * eff` |
| **Isbell separation and cyclic axiom closure** | `isbell_norm_mod_three`, `isbell_norm_ne_two`, `isbell_voronoi_separation`, `b3_premature_cache_drops_choice`, `fixpoint_axiom_closure_sound` | Exact Eisenstein-lattice separation (`|v - p|^2 = 7/4`, max off-vertex supporting dot `-1/4`) and exhaustive 32,768 labeled 3-node graph check (13,368 premature-cache DFS failures vs 0 uncached fixed-point failures) |

## Scope and boundaries

The 245,622-edge six-colorability lower bound improves the 245,510-edge baseline by 112 edges. It takes the pinned wave profile and height-slice quadrature bound `p_E <= 2038573446989 / 500000000000000000` (`charlieoneill11/maths-releases` at `df499d7f102b99d02b0d596fc01eeff966f0b902`) as its geometric input.

The two-region 160-frequency Fejer split, all 49 interval covers, all 7,840 integer cap values, and the exact final edge margin are checked directly here.

The cyclic axiom closure proof explains why premature DFS memoization drops transitive axioms on mutual or nested inductive cycles. This matches the 118 and 121 incomplete cached masks in `SerafimBatzoglou/ordinal-determinacy` (`945131d4bd17d50454a94099e61a6e927960883f`), including 4 roots omitting `Classical.choice`.

Passing `--upstream-b3-dir` to `verify_chromatic7_becker.py` replays those upstream TSV tables directly when present.

## Files

| File | Purpose |
| --- | --- |
| `Chromatic7FiniteCore.lean` | 46 theorems using Lean 4.37.1 `Init` only (zero `sorry`, zero custom axioms, zero `native_decide`) |
| `check_axioms.lean` | Prints `#print axioms` for 20 headline theorems (3 zero-axiom, 1 `[propext]`, 16 standard axioms only) |
| `verify_chromatic7_becker.py` | Pure standard-library Python verifier using `fractions.Fraction` and exact integers (zero bare `assert`s) |
| `a7_49leaf_witness.json` | Exact witness storing the 49 leaf intervals, 7,840 frequency caps, weighted sums of squares, and slacks |
| `SHA256SUMS.txt` | SHA-256 checksums for the five files in this study |

## Reproducing verification

```bash
# 1. Exact Python verifier in three strict modes (byte-identical output)
python3 -I -B verify_chromatic7_becker.py > out1.json
python3 -I -O -B verify_chromatic7_becker.py > out2.json
python3 -I -B -W error verify_chromatic7_becker.py > out3.json
diff -u out1.json out2.json && diff -u out1.json out3.json

# 2. Standalone Lean 4.37.1 compile, fresh kernel check, and axiom audit
lean -M 2048 -j 1 -DwarningAsError=true -o Chromatic7FiniteCore.olean Chromatic7FiniteCore.lean
LEAN_PATH=. leanchecker --fresh Chromatic7FiniteCore
LEAN_PATH=. lean -M 2048 -j 1 check_axioms.lean

# 3. File integrity check
sha256sum -c SHA256SUMS.txt
```
