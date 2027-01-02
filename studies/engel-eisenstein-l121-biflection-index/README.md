# Eisenstein integer arithmetic and finite examples

This study contains a Lean proof file and a Python checker for calculations with Eisenstein integers. Eisenstein integers have the form `a + bω`, where `ω² + ω + 1 = 0`.
The Lean file proves 47 theorems about arithmetic, conjugation, norms, units, and the element `θ = 1 + 2ω`.
The Python checker runs 494,116 exact numerical checks, including finite reflection and braid samples in a two-dimensional model, fixed lattice-model examples in E^13, and elementary integer identities. These are not universal reflection, braid, Hermitian module, lattice, group-index or coset theorems. In particular, 3^13, binomial coefficients C(14,2) and C(7,2), and 21−9 are arithmetic checks only; no trace determinant, geometric relation count, Grassmannian dimension or quotient theorem is computed.

## Attribution and legacy labels

The Lean results concern classical Eisenstein integer arithmetic. The supplied artifacts do not identify a specific Engel work, source version or statement; the prior name is retained only in filenames, the namespace and Python output for compatibility. No claim concerning Engel's results, a particular externally sourced lattice, a Figure-1 count, index 6 versus 18, or novelty is made. The finite examples are supplied in this study, with external provenance not established.

## Files

- `EngelEisensteinBiflectionCore.lean` contains the proofs and imports only `Init`.
- `check_axioms.lean` prints the assumptions used by each public theorem.
- `verify_engel_eisenstein_l121.py` is the independent Python checker. It uses integers and fractions, with no floating-point calculations.
- `lean-toolchain` selects Lean 4.37.1.
- `SHA256SUMS.txt` records hashes for the five source and documentation files.

## Validation

An independent review of original head afcd9c0f reproduced the warnings-as-errors Lean build, fresh kernel checker and assumption report for all 47 theorems. The separate uncached audit and prose gate were author-reported, not independently replayed. This documentation-only revision does not change proof or executable logic.

The Python checker passes in all three test modes. All three runs produce byte-identical output with SHA256 `459701e9229e44105b436727807cb2ea3087039ad64514c0b2f59fd1f970868d`.

Run the Python checker from this directory:

```text
python3 -I -B verify_engel_eisenstein_l121.py
```

The expected final line is:

```text
PASS checks=494116
```
