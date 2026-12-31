# Exact Obstructions for Weyl-Heisenberg SICs and Butson Matrices

This bundle contains exact mathematical certificates for several results about
symmetric informationally complete measurements (SICs), mutually unbiased bases,
and complex Hadamard matrices. Every certificate is verified by two independent
Python programs using only exact integer and rational arithmetic.

## What is here

The bundle proves six things. In dimension six, an explicit Weyl-Heisenberg SIC
fiducial passes all 35 nonidentity overlap equations, each giving squared
overlap exactly 1/7. One coordinate of that fiducial has minimal polynomial of
degree 24, computed exactly.

A rational elimination of rank 201 (restricted rank 134 in degrees at most 16)
proves that every dimension-six WH SIC fiducial has a rigid Schmidt structure,
without assuming any Zauner symmetry. The Tao Butson matrix in dimension six
admits exactly 1,440 dephased equivalents forming one equivalence class.

Modulo 11, there are 90 candidate common unbiased rays and zero orthogonal
pairs, which excludes a third basis over the twelfth cyclotomic field. Zauner
multiplicities are certified for all dimensions 2 through 15.

## Files

| File | Purpose |
|---|---|
| `README.md` | This file |
| `MANUSCRIPT.md` | Full mathematical proofs |
| `CERTIFICATES.json` | Machine-readable certificate data |
| `verify_welch_sic_butson.py` | Main exact verifier |
| `independent_oracle.py` | Independent verifier sharing zero code |
| `mutate_welch_sic_butson.py` | Paired semantic mutation suite |
| `verify_bundle.py` | Bundle integrity checker |
| `BUNDLE_RECEIPT.json` | Verification receipt |
| `SHA256SUMS.txt` | SHA-256 checksums of the other 8 files |

## How to verify

Run the main verifier:

```
python3 -I -B verify_welch_sic_butson.py
```

Run the independent oracle:

```
python3 -I -B independent_oracle.py
```

Run the mutation suite:

```
python3 -I -B mutate_welch_sic_butson.py
```

Check the whole bundle:

```
python3 -I -B verify_bundle.py --root . --check
```

Check file integrity:

```
sha256sum -c SHA256SUMS.txt
```

## Requirements

Python 3 with no third-party packages. All arithmetic uses only `int` and
`Fraction` from the standard library. There are no floating-point operations,
no complex number literals, and no `assert` statements anywhere in the
verifiers. Every failed check raises `RuntimeError` with a descriptive label.

## Independence

The main verifier and the independent oracle share zero code. The oracle
recomputes the Zauner multiplicities using modular arithmetic in finite fields
instead of cyclotomic polynomial towers. It classifies Butson matrices by
brute-force enumeration instead of recursive backtracking.

It verifies the Tao mod-11 obstruction using direct quotient ring arithmetic.
It computes the d=6 minimal polynomial as a characteristic polynomial via
Newton's identities instead of linear dependence of powers.

## Mutation testing

The mutation suite applies 15 paired semantic mutants to the verifier: 10 that
change program behaviour (all detected) and 5 that are semantically equivalent
(all survive). A mutant that crashes with a Python error does not count as
killed. The scorer is checked against expectations for every mutant.
