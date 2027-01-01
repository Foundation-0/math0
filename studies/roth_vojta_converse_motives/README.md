# Stepanov-Wronskian Height Bounds and Elliptic-Motive Converse

This study proves exact polynomial height bounds and finite algebraic converse results in Lean 4.37.1. It is for readers who want kernel-checked proofs and independent exact-arithmetic checks.

The module covers rational Wronskians, function-field Stepanov-Osgood bounds, Gaussian CM traces on `E_5`, cyclotomic character orthogonality, and an explicit off-line zero witness. General number-field Roth, Vojta, Mordell, the Generalised Riemann Hypothesis, and the Birch and Swinnerton-Dyer conjecture are not claimed.

## Files

- `RothVojtaConverseMotivesEngine.lean` contains 268 theorems with `import Std` only. It has zero `sorry`, zero custom axioms, zero `admit`, and zero `native_decide`. Its 54 `#print axioms` commands use only the standard kernel foundations or no axioms.

- `ROTH_VOJTA_CONVERSE_MOTIVES_MONOGRAPH.md` gives the theorem inventory, proof architecture, verification summary, and scope boundary.

- `verify_roth_vojta_converse.py` checks dense rational polynomials, Gaussian integer pairs, finite-field point counts, and cyclotomic character tables.

- `independent_oracle_roth_vojta.py` repeats the checks with sparse polynomials, matrix determinants, companion matrices, and Legendre character sums. It shares no helper code with the primary verifier.

- `SHA256SUMS.txt` seals every other file in this directory.

Both verifiers use exact arithmetic, contain zero bare `assert` statements and zero float or complex literals, and kill 11 of 11 negative controls. Their standard output is byte-identical across the three interpreter modes below.

## Run the checks

```sh
export PYTHONDONTWRITEBYTECODE=1
lean -o RothVojtaConverseMotivesEngine.olean RothVojtaConverseMotivesEngine.lean
LEAN_PATH="." leanchecker --fresh RothVojtaConverseMotivesEngine
python3 -I -B verify_roth_vojta_converse.py
python3 -I -O -B verify_roth_vojta_converse.py
python3 -I -B -W error verify_roth_vojta_converse.py
python3 -I -B independent_oracle_roth_vojta.py
python3 -I -O -B independent_oracle_roth_vojta.py
python3 -I -B -W error independent_oracle_roth_vojta.py
sha256sum -c SHA256SUMS.txt
```

## Scope boundary

The kernel proofs cover exact rational polynomial identities, function-field height bounds, finite-field CM certificates, finite cyclotomic character sums, and algebraic quartet obstructions.

They do not establish effective number-field Roth or Subspace theorems, an effective Mordell or Faltings bound over the rationals, the integer `abc` conjecture, analytic continuation of infinite `L`-series, the Generalised Riemann Hypothesis, or the Birch and Swinnerton-Dyer conjecture.
