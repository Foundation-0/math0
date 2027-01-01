# Finite graph examples, characteristic-two identities, spin-motivated arithmetic, and Wallis formulas

This standalone study contains 95 Lean declarations and finite exact Python checks. It proves arithmetic identities and conditional inequalities, not the corresponding physical or general graph theorems.

## Contents

- `PalLorentzianAkltHankelCfCore.lean`: 95 public pure-`Init` Lean 4.37.1 theorems (zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero `set_option` overrides).

- `check_axioms.lean`: `#print axioms` audit covering all 95 public theorems (14 zero-axiom, 9 `[propext, Classical.choice]`, 72 `[propext, Classical.choice, Quot.sound]`, zero custom or compiler axioms).

- `verify_pal_lorentzian_aklt_hankel_cf.py`: self-contained Python 3 standard-library verifier using `int` and `fractions.Fraction` across 11 checks (1,334 lines; zero floats, zero bare `assert` statements).

- `SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## How to Replay

Run the exact Python verifier across all three isolated interpreter modes. All three runs exit 0 with empty stderr, byte-identical stdout SHA-256 `f4f4f495e40d79f2fff06a85614cdc1b9fb9e2cc16f989b51493195209ae4a66`, and payload SHA-256 `aacd5f1b6ce872fa920a5f8abae2f9694e51418a33b6652edc320613b31fcb7b`:

```bash
python3 -I -B verify_pal_lorentzian_aklt_hankel_cf.py > out_ib.json
python3 -I -O -B verify_pal_lorentzian_aklt_hankel_cf.py > out_iob.json
python3 -I -B -W error verify_pal_lorentzian_aklt_hankel_cf.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `PalLorentzianAkltHankelCfCore.lean` with warnings treated as errors, run the fresh kernel checker, verify all axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/PalLorentzianAkltHankelCfCore.olean" PalLorentzianAkltHankelCfCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh PalLorentzianAkltHankelCfCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/PalLorentzianAkltHankelCfCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Results and scope

- Graph-motivated arithmetic: conditional coefficient inequalities and ramp/degree-tail identities. General graph-to-coefficient reduction and Lorentzian-polynomial theorem are not proved. Python evaluates selected graph examples (including W3, K2,6 and weighted K3); no minimality or general graph classification is established.
- Rectangle and characteristic-two arithmetic: rectangle maximality, parity and superadditivity; Hasse–Frobenius identities; finite degree-16 series comparisons in Lean and degree-48 in Python. The weighted-span Lean statement compares literal lists; finite rank computations in Python at truncation 160 and N=0..8 supply the numbers, not a universal span or transport theorem. The 3-adic divisibility identity is arithmetic, not an Ising theorem.
- Spin-motivated arithmetic: identities and sign bounds for defined closed forms, not Hamiltonian or ground-state theorems. The Python nullspace checks cover L=2,3,4 only. The absolute-value inequality, parity conditions, matrix identities and square-completion inequalities do not prove Marshall/stoquastic, screening, degeneracy, spectral-gap or operator-dilation results. All-L physical correspondence is unproved.
- Classical 2-adic arithmetic (Legendre factorial and Kummer binomial valuations), finite Hankel determinant evaluations and Wallis bracket identities. The general lower bounds are on defined closed-form valuation functions, with no general determinant correspondence proved. Lean evaluates determinants only at finite orders; Python checks n=1..6. Continued-fraction comparison is finite Python only, not a Lean general continued-fraction identity.

## Attribution

The study uses classical Legendre, Kummer and Wallis arithmetic, not a claim of priority. Other names and identifiers in the original material (including Brändén–Huh, Paper I, SFT, kernels#134, Ogata, Pickett–Coleman and numbered corollaries) are not independently sourced here. They are withdrawn as attributions or verified external statements; legacy declaration identifiers may remain. This release claims only the stated arithmetic and finite tests. No Ising, Lorentzian-polynomial, physical spin-chain or spectral-gap theorem is formalized.
