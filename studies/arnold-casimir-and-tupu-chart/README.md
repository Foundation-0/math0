# Arnold Energy-Casimir Inertia and Quadratic Chart Obstructions

This study packages 131 Lean declarations and two Python checks. The Lean results are finite algebraic statements, not a general dynamical or analytic proof.

- `ArnoldCasimirDss.lean` proves skew-bracket/Casimir identities, cleared LDL and Schur positivity and congruence identities in dimensions 2–4, a fiber metriplectic identity and Routh-Hurwitz sign inequalities. The declaration `schur2_inertia_add` only unfolds scalar sign counts; it does not identify matrix inertia. The ambient-family lemma checks selected coordinate values, not positivity for every nonzero fiber vector. The leaf-breaking lemma evaluates diagonal damping at a coordinate vector, not a general J,D,N counterexample.
- `TupuChartSchwarzian.lean` proves cleared fractional-linear cross-ratio identities, a concrete quadratic chart obstruction, Cayley orthogonality/determinant polynomials and denominator coercivity. Its Schwarzian identities take supplied derivative values as input; no derivative operator is formalized. The fractional fourth-power declaration is a commutation identity, not a fractional-power desingularization. The polar secant declarations check integer numerator identities/inequalities; neither defines a secant or proves an unboundedness or uniform bound over a function. For the analytical interpretation, Q(x)=sqrt(1-x²) has squared secant at x=1 equal to (2-h)/h for a positive step h; after x=1-u² the squared quotient is 2-u². Those interpretations are not Lean theorems in this package.
- `arnold_casimir_schur_engine.py` runs 218 exact arithmetic checks. `chart_comparison_r4.py` checks rational identities, with float64 Chebyshev benchmark evidence only; the latter is not a proof of convergence rates.
- The pullback changes enclosure remainder, not the range of Q on a fixed interval.
- `check_axioms_arnold.lean` and `check_axioms_tupu.lean` audit declarations; `SHA256SUMS.txt` seals the files.

The retained historical declaration names are identifiers, not claims of an analytic proof.

## Verification

Both Lean modules compiled and verified under Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o ArnoldCasimirDss.olean ArnoldCasimirDss.lean
LEAN_PATH=. leanchecker --fresh ArnoldCasimirDss
LEAN_PATH=. lean check_axioms_arnold.lean

lean -DwarningAsError=true --root=. -o TupuChartSchwarzian.olean TupuChartSchwarzian.lean
LEAN_PATH=. leanchecker --fresh TupuChartSchwarzian
LEAN_PATH=. lean check_axioms_tupu.lean
```

Axiom totals: `ArnoldCasimirDss.lean` has 1 zero-axiom and 98 standard-only theorems; `TupuChartSchwarzian.lean` has 4 zero-axiom and 28 standard-only theorems (`propext`, `Classical.choice`, `Quot.sound` only).

Python engines run across all three isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, byte-identical stdout, empty stderr):

- `arnold_casimir_schur_engine.py`: stdout SHA-256 `4f360aeb334b` (218 PASS, 0 FAIL).
- `chart_comparison_r4.py`: stdout SHA-256 `71c8f1124e4d` (body SHA-256 `8fb6601c2a0dd425`, `CHART_COMPARISON_R4_PASS`).
