# Audit Findings: Paper 7 Adaptive Erasure

**Verdict: CONFIRMED_RESOLVED** (2026-12-27, independent cross-family audit, zero shared code)

## Raw .tex (all line citations verified exact)
- L2454-2456: "All estimates below are uniform in vertices and edge selections."

- L2488-2505: part (2) proves rank bound for "any set A_y": selection-independent error.

- L2865-2868: width limit "applies to all subsets at once since X is fixed."

- L2972-2997 (`rg:joint`): kernel bound with "absolute constant C", independent of |A|.

- L3287-3294: mesh removal "with the graph fixed" completes the proof.

- L5170-5174: "Keep the marginals from the original activation order."

- L5458-5460: bound applied "for every realized order" before expectation.

Quantifier order: one absolute C -> all large X -> one diagram -> all y, all A. Adaptive choice substitutes pointwise into a deterministic inequality. No extra factor.

## Independent verifier (audit_paper7.py, pure stdlib, no floats/asserts)
- **(a)** m=1..4: fixed_max <= eps=1/(4m) (exact values match receipt: 5/36, 2813/31752, ...). Adaptive max = 1/2 exactly, ratio = 2m. c-copy repair: max = 1/(2c); c=2m sharp (=eps), c=2m-1 fails (>eps).

- **(b)** Visibility gap > 0 iff W nonaffine on [1-b/F, 1]. Affine (z, 2z+1): gap=0. Convex (z^2, z^3): gap>0. Hinge corner inside interval: gap>0; outside: gap=0. All values match receipt.

- **(c)** F_5: 25 fibers of size 5 (all 20 params). Triples (125): 25@3/2, 100@4/3. Quadruples (625): 25@3/2, 400@43/32, 200@4/3. Examples: zero->3/2 (K=3), t^2->4/3 (K=2), t->3/2 (K=3). Energy formula cross-validated against independent LCM computation for all 750 assignments.

- **4 negative controls all rejected:** duplicate point, fixed-as-uniform, undersized repair, affine-as-independent.

- **3-flag parity:** byte-identical output under `-I -B`, `-I -O -B`, `-I -B -W error` (sha256: 158ca190...).

## Deliverable integrity
- `sha256sum -c SHA256SUMS`: all 15 files OK.
- `./check.sh`: PASS (AST clean, 3-flag byte-parity with receipt, mutation rejected).
- `verify_paper7_seam.py` + `independent_check.py`: pass under all 3 flags.

## Lean (Paper7Seam.lean)
- No `sorry`/`axiom`/`native_decide`/`admit`/`unsafe`. 9 theorems + 1 def.
- Replayed under Lean 4.34.1 (project fc-pr-fixes): all 9 theorems compile, depend only on [propext, Classical.choice, Quot.sound]. Matches lean_replay.txt.
- Scope: `leanchecker --fresh` step exceeded 60s timeout here; core compilation + axiom check confirmed directly.

## Remaining subtleties (none blocking)
- Verdict covers the selection/erasure step only; cited arithmetic inputs (companion papers I-IV, RH) not re-verified.
- The uniformity is conditional on those inputs; the selection step itself is fully resolved in text.
