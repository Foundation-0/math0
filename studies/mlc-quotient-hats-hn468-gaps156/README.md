# Modular doubling, finite combinatorics, numerical inequalities and rational interpolation

This standalone Lean 4.37.1 module contains 85 public theorems and 7 private helper lemmas. It uses only core Init. The exact Python verifier checks finite computations. The legacy folder and theorem identifiers are retained, not evidence of the interpretations implied by their names.

## Scope and results

| Part | What is checked | What is not established |
|---|---|---|
| 1 | Modular doubling enumeration `parentOk <-> childStrict` for n=2..12 (2,047 cases), modular quotient/tie identities, continued-fraction `-2/5` impossibility by all-depth induction, arithmetic period-2 comparison, fixed-precision interval-evaluated orbit sign computations, finite satellite-gap sample n=2..5 and q=3..5, and `B >= 3 -> B+2 > 4`. | No Mandelbrot local connectivity, external-ray or parameter-space correspondence. No interval multiplication enclosure theorem or root existence/uniqueness for the Period-3 results; `invrad` and `dist` lack a formal geometric interpretation. The Python satellite sample is separately finite and larger. |
| 2 | Local finite guessing model, parity/XOR code, averaging and pigeonhole arguments, count-formula floor/ceil and conservation statements, octet and cofactor checks, two numeric bracket inequalities labelled t2 and t3. | No bridge proving `countModHits` counts hits of a geometric tiling; `202*180=180*202` is tautological. No Schanuel tower, recurrence, t0/t1 theorem or four-floor claim. Python's `schanuel_floors` field is literal historical output. |
| 3 | Integer tangent identity and conditional degree-sum inequality; arithmetic comparisons at 467/468 and n=3..86, given finite numerical inputs; Bernstein-coefficient expressions, shifted Legendre identities and literal margin comparison; abstract transition implications under `UniqueHaltGate`, Laver recurrence uniqueness and finite table checks. | No graph, planarity or K_{2,3}-free hypothesis is defined or linked to the assumed degree count. The 467/468 comparison uses constants including the Python DP result 228807, not derived in Lean from prices; hn-87 and gaps156 margins are arithmetic conditional on unidentified inputs. No concrete machines or shared gate (44,0) are proved: the named theorem is only numeral comparisons, as is the size hierarchy. |

The interpolation numbers 13/4, 2047/378, 1373761/161700 equal **1 plus the sum of the maximum absolute Bernstein coefficients** of the respective Lagrange basis polynomials on [0,1]. They are not exact Lebesgue constants. The Bernstein convex-hull estimate relates this expression to an upper bound on 1 + the Lebesgue function on that interval; the symmetry step to [-1,1] is not formalized. For nodes {-1,0,1}, the actual Lebesgue constant is 5/4, not 13/4 (reviewer observation, not a new replay). Legacy declaration and JSON names containing `lebesgue`, `schanuel`, `halt gate` and `mlc` are retained unchanged for replay compatibility; their semantics are limited by this document.

## Attribution

The supplied artifact does not identify exact source documents or revisions behind mlc-audit, E01, E12, Kap25, T14, RI29, astra-6-3-math, hn-468, hn-87, gaps156, LT164, R225 or hnt3. They are legacy labels and their source mapping is unknown. No primary-source provenance or priority search is claimed. Classical antecedents include pigeonhole/averaging, parity codes, Kővári–Sós–Turán-type degree counting (the graph counting step is absent here), Bernstein coefficient bounds, Legendre derivative formulas and Laver tables. The two q=2 quotient statements are elementary modular arithmetic formalizations; no novelty is claimed.

## Files

- `MlcQuotientHatsHn468Gaps156Core.lean`: Pure-`Init` Lean 4.37.1 proof module (85 public theorems, 7 private lemmas).

- `check_axioms.lean`: Axiom printout covering all 85 public theorems in declaration order.

- `verify_mlc_quotient_hats_hn468_gaps156.py`: Standalone Python 3 exact integer and `fractions.Fraction` verifier (zero floats, zero bare `assert` statements, zero true-division operators) with 5 negative mutation checks.

- `lean-toolchain`: Pins `leanprover/lean4:v4.37.1`.

- `SHA256SUMS.txt`: SHA-256 manifest covering all 5 study files except the manifest itself.

## Reproduction and Verification

Compile and replay with Lean 4.37.1:

```bash
mkdir -p /tmp/mlc_build
lean -DwarningAsError=true -M 2048 -j 1 -o /tmp/mlc_build/MlcQuotientHatsHn468Gaps156Core.olean MlcQuotientHatsHn468Gaps156Core.lean
LEAN_PATH=/tmp/mlc_build leanchecker --fresh MlcQuotientHatsHn468Gaps156Core
LEAN_PATH=/tmp/mlc_build lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
```

Run the standalone exact Python verifier across three interpreter modes and check file hashes:

```bash
python3 -I -B verify_mlc_quotient_hats_hn468_gaps156.py
python3 -I -O -B verify_mlc_quotient_hats_hn468_gaps156.py
python3 -I -B -W error verify_mlc_quotient_hats_hn468_gaps156.py
sha256sum -c SHA256SUMS.txt
```

## Verification Summary

Independent reviewer replay at 93f60cbffe3fb30ad7b615810db3060bd1270f5c passed all listed ordinary checks. The closure audit was not independently replayed. This documentation-only revision preserves all executable code, theorem statements and historical output; no fresh runtime replay is claimed.

| Check | Outcome |
| :--- | :--- |
| `lean -DwarningAsError=true -M 2048 -j 1` | Exit 0, zero warnings (29.97s user) |
| `leanchecker --fresh MlcQuotientHatsHn468Gaps156Core` | Exit 0 (49.95s user) |
| `check_axioms.lean` (85 of 85 public theorems) | 31 zero-axiom, 2 `[propext]`, 14 `[propext, Classical.choice]`, 38 `[propext, Classical.choice, Quot.sound]`, 0 bad |
| Author-reported uncached axiom closure audit (not independently replayed) | 501 roots audited, 0 policy violations, 0 cache underreports, 0 kernel closure extras |
| Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`) | Exit 0 across all 3 modes, 0 bytes stderr, identical stdout SHA-256 `d58de0bdab49c243e0c5e9810bb7b2bca0b850a00e98a720122fb895d49acbbf`, 5 of 5 negative mutation checks caught |
