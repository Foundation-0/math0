# Algebraic identities, rational inequalities and finite divisibility checks

This standalone study checks exact algebraic identities, spectral inequalities, finite witness tables, and divisibility reductions in Lean 4.37.1 (`Init` only) and standard-library Python. Physical and model names in identifiers label algebraic formulas; no continuous physical theory, field equation, or PDE theorem is established.

## Contents

- `TweedieKottlerE8FugledeCore.lean`: 165 public `import Init` Lean 4.37.1 theorems (53 algebraic foundation lemmas and 112 pillar theorems across five sections), with zero Mathlib, zero Std, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `ofReduceBool`, and zero heartbeat or recursion overrides.

- `check_axioms.lean`: `#print axioms` audit over all 165 public theorems (24 zero-axiom, 16 `[propext]`, 1 `[propext, Quot.sound]`, 124 standard `[propext, Classical.choice, Quot.sound]`, zero custom or forbidden axioms).

- `lean-toolchain`: pins `leanprover/lean4:v4.37.1`.

- `verify_tweedie_kottler_e8_fuglede.py`: standalone Python verifier using exact integers and `fractions.Fraction` across all five pillars, with zero floats and zero bare `assert` statements.

- `sub_580662.json` and `sup_580666.json`: exact rational subsolution (`290331/500000`) and supersolution (`290333/500000`) piecewise certificate grids for the folded-seam transfer check.

- `SHA256SUMS.txt`: SHA-256 manifest covering the seven files in this study.

## How to Replay

Run the exact Python verifier across three strict interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `9d6774f88d231402d8d1e05dc2b2dc171a131caecf765625bee928fc39b8ceae` and report SHA-256 `faa4f9aa17ef55cacfd7e14a74d41a9b952ef50256a5c256d690f579423440ec`:

```bash
python3 -I -B verify_tweedie_kottler_e8_fuglede.py > out_ib.json
python3 -I -O -B verify_tweedie_kottler_e8_fuglede.py > out_iob.json
python3 -I -B -W error verify_tweedie_kottler_e8_fuglede.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `TweedieKottlerE8FugledeCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and verify the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/TweedieKottlerE8FugledeCore.olean" TweedieKottlerE8FugledeCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh TweedieKottlerE8FugledeCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/TweedieKottlerE8FugledeCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Mathematical Statements

- **Tweedie reciprocal resolvents (35 theorems):** Cleared-denominator square identity and universal three-point reciprocal chord nonnegativity for all finite positive rational mixtures. Covers isotropic zero and anisotropic positive witnesses, strict convexity at integer points on `2 delta_1 - delta_3` (`Delta_3(0,1,2) = -8/105`), Pick-Cauchy Gram determinants, and a 2x2 SPD gap (`det = 1323/7964800`).

- **Lukewarm charged Kottler (17 theorems):** Commutative-ring and integer quartic factorization `r^2 f(r) = -(Hr^2 - r + q)(Hr^2 + r - q)` at `M = q`, equal-and-opposite surface-gravity sum `f'(r_+) + f'(r_c) = 0`, squared magnitude `4H^2(1 - 4Hq)`, radial mass derivative, cubic discriminant `4H^2(1 - 27H^2 M^2)`, rational witness (`H = 1/5, M = q = 4/5`), and `P_mod * beta_bar = 2`.

- **E8 Coxeter and GatedDeltaNet-2 (27 theorems):** Spinor norm equivalence (`n = 8`), E8 lattice and norm preservation on all `2 E_8`, exact cube law `(4 M_flip)^3` equal to `64` times the `(0, 1)` swap (order 6, `det = -1`) versus order 3 (`det = +1`) for `C_swap = R_8 S_{01}`, cyclotomic trace classification, and 2x2 Schur contractivity on `(0, 2) x (0, 1)` with `beta = 2` unitary corner.

- **Abstract positive-operator induction and rational comparisons:** Abstract one- and three-step induction, finite identities and matrix witness. Lean checks rational series-expression inequalities against the stated constants. C_4c and C_lim are not defined; no real logarithm enclosure or prefactor derivation is formalized, nor any transfer theorem. The earlier C_4c bound is withdrawn.
- **Divisibility and finite predicates:** Divisibility/exponent implications under stated hypotheses and finite counts for the encoded Boolean predicates: four flagged reduced ratios below 49 in the specified divisor domain, 16 true entries in the specified list and 106/120 true over the evaluated range. No Fuglede, spectral or tiling statement is defined. Any correspondence would be conditional on external lemmas not shipped or cited; no closure theorem is claimed.

## Scope and Limits

Pillar 1 formalizes finite positive rational mixtures in Lean; no continuous measure-theoretic Stieltjes or Pick representation theorem is proved. Pillar 2 proves algebraic polynomial, derivative, and rational scaling identities; no Einstein-Maxwell field-equation derivation or quantum thermal derivation is claimed.

Pillar 4 proves abstract positive-operator induction, finite folded-seam algebraic identities, and rational log brackets in Lean, while knot-wise replay of both JSON tables (3,526 knots, 3,525 adjacent cells per table) and a negative corruption check run in exact rational Python; no continuous transfer-operator existence or bound is claimed. The folded-seam source and version v1.1.1 are unpinned; no correspondence is established.

Pillar 5 checks divisibility arithmetic and finite Boolean counts only; the three external Fuglede lemmas and #4014 reference are unpinned, not stated or established here. No classification or closure of actual cyclic Fuglede cases follows. The full uncached axiom audit was author-reported; its script is not shipped. Classical algebraic identities carry no novelty or priority claim.
