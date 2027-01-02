# Integer matrix identities and finite arithmetic certificates

122 public pure-Init Lean 4.37.1 theorems and a separate exact Python verifier (561 checks, 6/6 mutation traps on the original head).

## Scope

- **Foundation and Part 1:** classical integer cancellation, rational-representation identities, quadratic norm multiplicativity, symmetric integer 3×3 adjugate/cross-product and determinant factorizations, one nonsymmetric numerical example and proof that 1476 is not a rational square; scalar substitutions and comparisons, null-vector matrix algebra, an integer quadratic-form sufficient bound, integer square nonnegativity and weighted AM-GM/Young on lists (paired product truncated to the shorter list). No metric, PPN, Lovelock, birefringence, PPT, or CKN norm theorem is formalized.
- **Part 2:** symbolic n=2 tuple transposition and separate affine endpoint lemma; for n=3,4,5 checks are on one fixed matrix each at k=0 and 1/3 (odd parity only at 1/3). The scaled cubic trace is the single value 24·27·32; the symmetric control checks four column-zero entries at two tilts. Finite matrix and polynomial routine outputs include seven reported degree patterns and three literal subset-sum lists; these are certificates for an external argument, not a formally proved Q-irreducibility or Galois group result. Weak LP duality; e=1..4 adaptive-survey primal/dual checks; e=5 path/edge and index-based arithmetic only (not primal marginals or negative mass). The full path has 2^(e+1) edges (diameters 4,8,16,32,64); 3,7,15,31,63 are chosen endpoint distances, despite the legacy Python key named adaptive_surveys_e1_to_e5_diameters. Finite coefficient and cone checks concern the stated inputs only.
- **Part 3:** integer identities for points satisfying the stated integer congruent-number equation. The integer H,q,U,A,B factorization hypotheses force Hq=0 for U≠0 and A=B=0 for U=0; no distinct four-horizon or arbitrary rational-point bridge follows. A separate RatQ example checks specified roots at H=180/1681. Remaining skew-determinant, PSD, trace and quartic checks concern stated hypotheses and finite inputs; prime trace census and quartic exclusion are bounded by 97. The final comparison is simply 40/29 < 169/108, not a source refutation.

The unchanged verifier retains legacy output labels `t5_deg16_3prime_irred`, `q5_s5_all_7_cycle_types`, `relay_2pn_beta_ppn_invariant` and `e5_kottler_horizons`, and its module docstring says “E_5 -> Kottler”. These labels do not assert irreducibility, a Galois group, a PPN result or physical horizons; the checks are confined to the arithmetic described above.

## Attribution

Classical antecedents include adjugate and cross-product matrix identities, LP weak duality, weighted AM-GM/Young, Hasse bounds and CM supersingular traces, congruent-number curves and square arithmetic progressions. Legacy identifiers mentioning Rudd/tavisrudd, grqc0304, relay, Herbert TeX line labels, Peel B and machines-never-certain retain historical names for compatibility. Exact external source versions are not identified by the supplied artifacts; these labels are not verified external attribution. No priority, refutation of those sources or physical interpretation is claimed.

## File layout

| File | Role |
|---|---|
| `PlebanskiHalfSpinFarkasE5Core.lean` | Standalone pure-`Init` Lean 4.37.1 proof module (`122` public theorems) |
| `check_axioms.lean` | Prints axiom dependencies for all `122` public theorems |
| `verify_plebanski_halfspin_farkas_e5.py` | Separate exact Python stdlib verifier (`561` checks, `6/6` mutation traps) |
| `lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
| `SHA256SUMS.txt` | SHA-256 manifest for the study files |

## Reproducibility

```sh
TMPD=$(mktemp -d)
lean -DwarningAsError=true -M 2048 -j 1 -o "$TMPD/PlebanskiHalfSpinFarkasE5Core.olean" PlebanskiHalfSpinFarkasE5Core.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh PlebanskiHalfSpinFarkasE5Core
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -f "$TMPD/PlebanskiHalfSpinFarkasE5Core.olean" && rmdir "$TMPD"

python3 -I -B verify_plebanski_halfspin_farkas_e5.py
python3 -I -O -B verify_plebanski_halfspin_farkas_e5.py
python3 -I -B -W error verify_plebanski_halfspin_farkas_e5.py
sha256sum -c SHA256SUMS.txt
```

## Original-head verification summary (26311480)

Independent review reproduced compile, checker, axiom output, Python and original manifest. The uncached audit below is author-reported only (script not supplied). This documentation revision does not change executable mathematics or rerun those checks.

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -M 2048 -j 1` | Exit `0` (`48.2s`, `0` warnings) |
| `leanchecker --fresh PlebanskiHalfSpinFarkasE5Core` | Exit `0` (`64.7s`) |
| `check_axioms.lean` (`122/122` public theorems) | `16` zero-axiom, `9` `[propext]`, `22` `[propext, Classical.choice]`, `75` standard three, `0` unsafe |
| Uncached kernel axiom closure (`683` roots, `3,143` exact / `3,259` hardened nodes) | `0` policy violations, `0` cache underreports, `0` kernel closure extras |
| Python verifier (3 isolated modes) | Byte-identical stdout (`4a8ee1fef893`), payload `a4833c9aaf40`, `561` checks, `6/6` mutation traps, `0` floats, `0` bare asserts |
