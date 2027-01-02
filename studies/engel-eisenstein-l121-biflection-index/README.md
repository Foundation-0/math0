# Engel Eisenstein biflection index study

This study contains a Lean proof file and a Python checker for calculations with Eisenstein integers. Eisenstein integers have the form `a + bω`, where `ω² + ω + 1 = 0`.
The Lean file proves 47 theorems about arithmetic, conjugation, norms, units, and the element `θ = 1 + 2ω`.
The Python checker runs 494,116 exact checks on ring calculations, concrete reflection examples, a lattice model, and integer identities.

## Files

- `EngelEisensteinBiflectionCore.lean` contains the proofs and imports only `Init`.
- `check_axioms.lean` prints the assumptions used by each public theorem.
- `verify_engel_eisenstein_l121.py` is the independent Python checker. It uses integers and fractions, with no floating-point calculations.
- `lean-toolchain` selects Lean 4.37.1.
- `SHA256SUMS.txt` records hashes for the five source and documentation files.

## Validation

The Lean file compiles with warnings treated as errors. A fresh kernel replay checks the proofs again with the Lean kernel. A separate assumption audit also passes. The assumption report covers all 47 theorems.

The Python checker passes in all three test modes. All three runs produce byte-identical output with SHA256 `459701e9229e44105b436727807cb2ea3087039ad64514c0b2f59fd1f970868d`.

Run the Python checker from this directory:

```text
python3 -I -B verify_engel_eisenstein_l121.py
```

The expected final line is:

```text
PASS checks=494116
```
