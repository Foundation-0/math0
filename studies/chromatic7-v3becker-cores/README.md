# Hadwiger-Nelson Finite Cores and Cyclic Axiom Closure

This study provides standalone Lean 4.37.1 proofs (`Init` only, 46 theorems) and a pure standard-library Python verifier. It covers finite arithmetic implications, supplied-table consistency, selected constructions and a toy bit-propagation audit.

## What is proved

| Component | Lean theorems (`Chromatic7FiniteCore.lean`) | Python verifier (`verify_chromatic7_becker.py`) |
| --- | --- | --- |
| **Triangulated curvature ceiling** | `prop446_center_le_twelve`, `prop446_valence10_bound` (`V <= 72`), `prop446_valence11_bound` (`V <= 84`) | 6 exact rational spherical cosine brackets (Machin pi and alternating Taylor enclosures) and local boundary depth bounds (`<= 10`, center `<= 9`) |
| **Conditional icosahedral orbit arithmetic** | Euler and face-sum identities; the spectrum d in {1,2,4,7} assumes an extra degree-6 triangle hypothesis not derived from the cover data | Feasible vector counts {1:1,2:36,3:0,4:210,5:0,6:36,7:1}; selected surface constructions and BFS diameters, largest checked diameter 6 at d=7. No completeness or isomorphism classification. |
| **Conditional Fejer threshold** | General arithmetic cap/monotonicity lemmas, supplied margin table arithmetic, and final integer comparison | 49 interval covers, consistency/range checks of 7,840 supplied caps and comparisons of supplied native-degree fractions. No derivation of caps or graph-level composition. |
| **Isbell separation and cyclic closure** | Exact lattice identities, three-node fixture fixed point, conditional fixed-point closure soundness | 512 directed graphs × 64 own-bit assignments = 32,768 cases; 13,368 premature-cache differences and 0 fixed-point differences against BFS. The DFS itself is executed only in Python. |

## Scope and boundaries

The 245,622 arithmetic threshold is explicitly conditional on the geometric wave profile, height-slice quadrature bound p_E, regional cap validity, supplied native-degree fractions and the correspondence to the target graph. None of those inputs or the reported 245,510 baseline has been independently established here. The JSON caps are range-checked and checked against stored weighted sums and slacks, not certified bounds on actual power sums. The Lean 49-leaf theorem checks stored margin values, not the caps; it does not conclude six-colorability of graphs. No record claim is made.

The d=6 branch-vector feasibility count is 36. The additional triangle hypothesis in the Lean theorem is unproved for covers; no complete classification or degree-6 obstruction is established. The three-node DFS example is not minimal; Lean proves only the supplied fixture's fixed-point result and a conditional reachability implication, and Python executes the DFS. No upstream mask result is claimed from the default replay; optional --upstream-b3-dir compares supplied tables only.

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
