# Apollonian Lorentz, Hopf Instanton, Hurwitz-Jordan, and Horizon Inertia Study

This standalone study checks exact arithmetic, commutative-ring identities and finite examples in Lean 4.37.1 and Python. Physical terms in identifiers are labels for algebraic expressions; no physical theory, field equation, or physical no-go theorem is established.

## Contents

- `RgbvApollonianJordanHorizonCore.lean`: 35 public `import Init` Lean 4.37.1 theorems across four pillars, with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero `maxHeartbeats` overrides.

- `check_axioms.lean`: `#print axioms` audit over all 35 public theorems (5 zero-axiom, 1 `[propext]`, 29 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_rgbv_apollonian_jordan.py`: standalone Python verifier using exact integers, `fractions.Fraction`, and quadratic-field arithmetic across all four suites, with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest covering the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `b4d49f137111d33e67baeab33c6521e2eebcb9919e1224d9d0e2ae98ee7c851c`:

```bash
python3 -I -B verify_rgbv_apollonian_jordan.py > out_ib.json
python3 -I -O -B verify_rgbv_apollonian_jordan.py > out_iob.json
python3 -I -B -W error verify_rgbv_apollonian_jordan.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `RgbvApollonianJordanHorizonCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/RgbvApollonianJordanHorizonCore.olean" RgbvApollonianJordanHorizonCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh RgbvApollonianJordanHorizonCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/RgbvApollonianJordanHorizonCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified mathematical statements

- Ring identities conditional on delta² = s delta + 1 and a scaled Lorentz-form preservation identity with multiplier (ad-bc)². No boost determinant or trace 2+s² theorem and no SO⁺ component membership theorem are asserted. The integer parity criterion and index-three result for the theta subgroup are stated separately. For even s, A_s and A_s² satisfy the parity criterion; for odd s, neither A_s nor A_s² does, whereas A_s³ does. The golden trace witness is 17. The Hadamard-Descartes quadratic-form identity, reflection conjugation, D4 image criterion and finite Gaussian witnesses are algebraic results.
- Non-squareness of s²+4 and the quartic rational irreducibility results for positive integer s; ring square reduction, strict positivity of its coefficient and nonexistence of rational solutions of the specified quadratic in x². This is not a formal theorem of irrationality of physical instanton actions. Rational Pythagorean witnesses are finite arithmetic examples only.
- The stated dimensions and quaternion associativity, octonion left alternativity and norm identities; the finite D=2 check has 0/16 uniform products, with absolute profiles (2,0) or (0,2). D=4 has the stated 128:128 split; D=8 parity and axis claims have their finite sign-vector domain. The odd-prime quadratic-residue pigeonhole theorem supplies a witness. The quaternion matrix map has conjugation, determinant, multiplicativity modulo p and a quadric identity under its divisibility hypothesis: no bijectivity, rank-collapse or characteristic-two isomorphism theorem is proved.
- Taylor and finite Hankel computations: the Python verifier checks H_n = product over j<n of j! (j+1)! for n<=6. The Lean file checks specific determinant values and the first eight S-fraction coefficients through degree eight. Unweighted finite integer Cauchy-Schwarz has equality iff n r_j = sum r for every j; the weighted version has nonnegative integer weights and no equality characterization. The degree-two identity, rational 4/9 witness, and constrained positive-rational algebraic system B²/A=q²/(q+p)² (A=B and A=1 cannot simultaneously hold) are separate arithmetic facts. The final momentum bookkeeping identity assumes F1V+F2V=0 and defines the field contribution as the negative of the two conformal terms.

## Scope and limits

There is no formal complete-monotonicity or continuous Laplace-transform theorem, positive-measure equality characterization, physical horizon-law uniqueness, static-metric theorem about rotation curves, PPN or light deflection, AQUAL action or Noether derivation. The physical interpretation is not assessed. The Apollonian form and reflection identities, quaternion and octonion identities, and moment identities are classical mathematical background; no novelty or priority is asserted. Literature attribution has not been independently researched for this study.
