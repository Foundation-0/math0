# Characteristic-p PGL_n Rigidity, Hurwitz Hopf Metallic Locks, and Conformal Inertia Obstructions

This standalone study packages finite integer identities, commutative-ring polynomial identities, conditional arithmetic inequalities, and exact finite fixtures. It does not establish geometric representation theory or a physical model.

## Contents

- `CllcRigidityHurwitzHopfCore.lean`: 59 public `import Init` Lean 4.37.1 theorems (44 study theorems across three pillars and 15 commutative-ring helper lemmas, with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, and zero `maxHeartbeats`).

- `check_axioms.lean`: `#print axioms` audit over all 59 public theorems (17 zero-axiom, 2 `[propext]`, 40 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_cllc_hurwitz_mihsc.py`: standard-library Python verifier using exact integers, `fractions.Fraction`, and quadratic-field arithmetic across three suites, with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest covering the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes and compare stdout hashes:

```bash
python3 -I -B verify_cllc_hurwitz_mihsc.py > out_ib.json
python3 -I -O -B verify_cllc_hurwitz_mihsc.py > out_iob.json
python3 -I -B -W error verify_cllc_hurwitz_mihsc.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `CllcRigidityHurwitzHopfCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/CllcRigidityHurwitzHopfCore.olean" CllcRigidityHurwitzHopfCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh CllcRigidityHurwitzHopfCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/CllcRigidityHurwitzHopfCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Mathematical scope

| Collection | What the artifacts establish |
|---|---|
| Integer congruences and matrices | Odd-modulus divisibility, integer-matrix cocycle telescoping and trace identity, arithmetic n²-2=n iff n=2 for n>=2, stated integer commutator obstructions, and four mod-2 entries of (M-sI)² under the trace/determinant hypotheses. No conjugation formula. Binomial divisibility p divides C(p,k) for prime p and 0<k<p; no cone/codimension theorem. 2-adic arithmetic thresholds; q=17 and 193 divisibility examples in Lean, finite prime search only in Python. |
| Ring identities and conditional integer bounds | Polynomial RGBV/null-cone identities, integer inequalities under displayed hypotheses (including S_R>=D*s assumed, equality when S_R=D*s), separate pair inequality, integer coefficient identities for the four listed radical expressions and quaternionic polynomial identity. The universal scale ratio and multicomponent AM-GM composition are not formalized. The Gell-Mann polynomial identity is over the ring interface CR; zero-factor implication is over Int only. Other integer-coordinate witnesses and finite quadratic-field samples are separate checks. |
| Cleared arithmetic | Rational-comparison remainder and strict positivity with p,q>0; supplied exponent numerator comparison in Nat, not a rotation-curve or mass-law theorem. Conditional product non-equalities on positive natural-number inputs, with square restriction in the second theorem; no extension to all positive real values. The final ring cancellation is xy+y(-x)=0, not a dynamical energy-conservation theorem. |

The legacy filenames and declaration names refer to motivating drafts. No identifiable primary source for CLLC, Lemma 4.1, MiHsC or conformal Gordon was supplied, so no external attribution, physical interpretation, empirical scaling law or geometric claim is asserted. The shipped default verifier only checks its explicit finite arithmetic fixtures; it neither audits external sources nor validates a model. The previously reported external uncached axiom-walk tool is not included; the reproducible audit here is check_axioms.lean.
