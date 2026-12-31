# Cross-Family Independent Audit: Paper 7 Adaptive-Erasure Resolution

**Verdict: CONFIRMED_RESOLVED**

Auditor: independent cross-family mathematical audit (CPU-only, zero shared code with deliverable).
Date: 2026-12-27.

## 1. Raw .tex Verification

All cited line ranges inspected directly in the raw source
(`The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026.tex`).
Every line-number citation in the deliverable matches the raw text **exactly**:

| Claim | Lines | Raw text confirms |
|---|---|---|
| Uniformity convention | 2454–2456 | "All estimates below are uniform in vertices and edge selections." |
| Any-set selection (part 2) | 2488–2505 | "At each source y choose **any** set A_y of outgoing edges" |
| All subsets at once | 2865–2868 | "This applies to **all subsets at once** since X is fixed." |
| Absolute constant C | 2972–2997 | Lemma `rg:joint`: "with an **absolute constant** C" |
| Mesh removal, graph fixed | 3287–3294 | "letting the mesh tend to zero **with the graph fixed**" |
| Keep original marginals | 5170–5174 | "**Keep the marginals** from the original activation order." |
| Bound before expectation | 5458–5460 | "For **every realized order** and set of observations, (rg:marginal) bounds..." |
| Energy gap proposition | 4630–4640 | `rg:positive-gap`: E_0 - E_1 >= sigma(1/(N-gamma/sigma) - 1/N) - o_*(1) |
| Square from integral | 3575–3580 | Scalar identity 2*integral = x^2 |

**Quantifier order confirmed:** one absolute constant C, then all sufficiently large X, one diagram at that X, then all vertices y and all edge subsets A. The bound (1) in the report holds pointwise for every realized selection before any expectation is taken. The adaptive choice adds no factor.

**Remaining subtleties (none blocking):**
- The uniformity is conditional on the cited arithmetic inputs (companion papers I–IV, RH for elliptic curves). The audit verifies the *selection step* only, not those inputs.
- The `leanchecker --fresh` step in `replay_lean.sh` exceeded 60s in this environment; the core `lean` compilation and `#print axioms` checks passed (see Section 3).

## 2. Independent Zero-Shared-Code Verifier (`audit_paper7.py')

Pure stdlib (`fractions.Fraction`, `int`), zero floats, zero bare `assert`s, stdlib-only imports (AST-verified). Uses completely different algorithms from both deliverable scripts:

| Check | Deliverable method | This audit's method |
|---|---|---|
| Fixed-cut expectation | Pairwise sum with comb weights | Direct hypergeometric PMF summation |
| Adaptive maximum | `defect()` formula | Brute-force over all (r,b) in [0,2k]^2 |
| F_5 rank | Rational row reduction / bit masks | Gaussian elimination mod 5 |
| Collinear subset K | Projective plane geometry (31 lines/planes) | Subset enumeration + mod-5 rank <= 2 |
| Energy | Envelope integration / hull pooling | LCM via LP vertex enumeration + Eq.(8) cross-check |
| Visibility gap | Secant + Jensen + hinge basis | Direct phi/S computation + affine sampling |

### (a) Fixed-cut expectation and adaptive blowup: PASS

For m = 1,2,3,4 (k = m^2+1):

| m | k | eps=1/(4m) | fixed_max | adaptive_max | ratio | c=2m | c=2m-1 |
|---|---|---|---|---|---|---|---|
| 1 | 2 | 1/4 | 5/36 | 1/2 | 2 | 1/4 (=eps, sharp) | 1/2 (>eps, fails) |
| 2 | 5 | 1/8 | 2813/31752 | 1/2 | 4 | 1/8 (=eps, sharp) | 1/6 (>eps, fails) |
| 3 | 10 | 1/12 | 7491455/119352376 | 1/2 | 6 | 1/12 (=eps, sharp) | 1/10 (>eps, fails) |
| 4 | 17 | 1/16 | 92143044146953/1910778242113224 | 1/2 | 8 | 1/16 (=eps, sharp) | 1/14 (>eps, fails) |

All `fixed_max` values match the deliverable's `receipt.json` **exactly**. The adaptive maximum is exactly 1/2 (achieved at all-red or all-blue cut), giving blowup ratio 2m. The c-copy repair gives exact bound 1/(2c); c=2m is sharp (equality with eps), c=2m-1 fails.

### (b) Convex visibility-weight gap: PASS

Tested at (n,b,N,F) = (4,2,3,5), (8,4,4,12), (10,3,5,11), (2,1,3,2):

| W | Interval [1-b/F, 1] | Affine on interval? | Gap |
|---|---|---|---|
| z (affine) | all | yes | 0 |
| 2z+1 (affine) | all | yes | 0 |
| z^2 (strictly convex) | all | no | >0 (e.g. 1/30 at (4,2,3,5)) |
| z^3 (strictly convex) | all | no | >0 (e.g. 17/225 at (4,2,3,5)) |
| (3/4-z)_+ (corner inside) | [3/5,1] | no | 1/16 > 0 |
| (1/4-z)_+ (corner outside) | [3/5,1] | yes | 0 |

The iff condition holds: gap > 0 exactly when W is nonaffine on [1-b/F, 1]. The secant condition y*(phi(x)-phi(0)) > x*(phi(y)-phi(0)) is equivalent to gap > 0 for all tested laws. All gap values match the deliverable's receipt.

### (c) F_5 brute-force enumeration: PASS

**Fiber structure:** For all 20 nonzero (t,w) pairs in F_5 x F_5, the observation map (v,x,y) -> ((x-v/t) mod 5, (y-w*v/t) mod 5) has exactly 25 fibers of size 5 each. Confirmed.

**Triples (125 total, labels t=(1,4,2)):**

| Energy | Count | Expected |
|---|---|---|
| 3/2 | 25 | 25 |
| 4/3 | 100 | 100 |

Specific examples: zero label (w=(0,0,0)): K=3, energy=3/2. Quadratic label (w=(1,1,4)): K=2, energy=4/3. Linear label (w=(1,4,2)): K=3, energy=3/2. All match.

**Quadruples (625 total, labels t=(1,4,2,3)):**

| Energy | Count | Expected |
|---|---|---|
| 3/2 | 25 | 25 |
| 43/32 | 400 | 400 |
| 4/3 | 200 | 200 |

The energy formula E = 4/3 + (3/2)*max(0, K/n - 2/3)^2 was cross-validated against an independent LCM (least concave majorant) computation for every one of the 750 total assignments. All agree.

**Four tampered negative controls: all correctly REJECTED:**
1. `duplicate_evaluation_point`: duplicate rows drop mod-5 rank below 3
2. `fixed_mean_passed_off_as_uniform`: adaptive max (1/2) exceeds fixed-cut eps
3. `undersized_repair`: c=2m-1 copies give max defect > eps
4. `affine_labels_passed_off_as_independent`: linear label gives energy 3/2, not 4/3

### 3-flag parity

```
python3 -I -B       audit_paper7.py  -> RC=0, sha256: 158ca190...
python3 -I -O -B    audit_paper7.py  -> RC=0, sha256: 158ca190... (byte-identical)
python3 -I -B -W error audit_paper7.py -> RC=0, sha256: 158ca190... (byte-identical)
```

## 3. Deliverable Integrity & Lean Check

### SHA256SUMS

```
$ cd deliverable && sha256sum -c SHA256SUMS
FINDINGS.md: OK
PAPER7_ADAPTIVE_ERASURE_REPORT.md: OK
README.md: OK
extract_source.py: OK
independent_check.py: OK
verify_paper7_seam.py: OK
Paper7Seam.lean: OK
checks.txt: OK
lean_replay.txt: OK
prose_checks.txt: OK
source_lines.txt: OK
references.tsv: OK
check.sh: OK
replay_lean.sh: OK
receipt.json: OK
```
All 15 files pass.

### Deliverable scripts under 3-flag parity

`./check.sh` passes: source AST checks (no asserts, no floats, stdlib only), `verify_paper7_seam.py` byte-identical to `receipt.json` under all 3 flag settings (sha256 `38797da7...`), `independent_check.py` passes under all 3 settings, altered-receipt negative control rejected.

Individual runs confirmed:
- `verify_paper7_seam.py`: byte-identical output under `-I -B`, `-I -O -B`, `-I -B -W error`, all matching `receipt.json` (sha256 `38797da7e8db...`)
- `independent_check.py`: "PASS: exact receipt matches independent calculations, 4 mutations rejected" under all 3 flags

### Paper7Seam.lean inspection

- **No `sorry`, `axiom`, `native_decide`, `admit`, or `unsafe`** found (grep over entire file). The only matches for "axiom" are the 9 `#print axioms` diagnostic commands.

- 9 theorems + 1 `noncomputable def`: `remove_mesh`, `adaptive_bound`, `all_selectors_iff`, `two_lists`, `quadratic_defect`, `slope`, `slope_test`, `affine_zero`, `quadratic_gap`, `surplus`.

- No vacuously-true statements detected; each theorem has nontrivial hypotheses and conclusions.

### Lean replay

Resolved using a local Lake project (lean-toolchain `leanprover/lean4:v4.34.1`, prebuilt Mathlib):

```
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d00...)
'Paper7Seam.remove_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper7Seam.adaptive_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper7Seam.all_selectors_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper7Seam.two_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper7Seam.quadratic_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper7Seam.slope_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper7Seam.affine_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper7Seam.quadratic_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper7Seam.surplus' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All 9 theorems compile under Lean 4.34.1 and depend only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No additional axioms. This matches `lean_replay.txt` exactly.

**Scope limitation:** The `leanchecker --fresh -v Paper7Seam` step (an additional independent checker) exceeded the 60s timeout in this environment (RC=124). The core `lean` compilation and axiom printing completed successfully.

The original `lean_replay.txt` records `RC=0` for the full pipeline including leanchecker, obtained in the deliverable's build environment. This audit confirms the compilation and axiom scope directly; the leanchecker step is noted as not re-verified here due to time constraints.

## 4. Verdict

**CONFIRMED_RESOLVED.** The deliverable's claim `RESOLVED_IN_TEXT` is 100% faithful to the raw TeX source. Paper 7 genuinely establishes uniform erasure across all subset/edge selections before taking expectation:

1. **Line 2456** states the uniformity convention explicitly.

2. **Lines 2488–2505** (part 2 of `rg:diagram`) prove the rank estimate for "any set A_y" with error O(eps_H) independent of the selection.

3. **Lines 2865–2868** confirm the width limit applies to "all subsets at once" at fixed X.

4. **Lines 2972–2997** (`rg:joint`) provide the kernel bound with an "absolute constant C" independent of the number of edges.

5. **Lines 3287–3294** complete the proof by mesh removal "with the graph fixed."

6. **Lines 5170–5174** preserve original marginals through the median split.

7. **Lines 5458–5460** apply the bound "for every realized order" before expectation.

The quantifier order is: one absolute constant, then all large X, one diagram, then all vertices and all subsets. Adaptive selection substitutes A = A_y(omega) pointwise into a deterministic inequality; no union bound or strategy-count factor enters.

The independent finite computations (fixed-cut expectation, adaptive blowup, convex visibility gap, F_5 enumeration) all reproduce the deliverable's claimed values exactly, and all four tampered negative controls are correctly rejected.

The verdict is limited to the selection/erasure step, conditional on the cited arithmetic inputs from companion papers. Those inputs are not re-verified by this audit.
