# Teloscope Truncated-Factor Monoid and Reverse-Complement Burnside Orbits

This study formalizes combinatorial results about truncated-factor scoring
monoids on integer grids and reverse-complement orbit counting for DNA
k-mers. All proofs are written in Lean 4.37.1 using only the Init library,
with no external dependencies.

## Contents

The development contains 103 public theorems organized into four units.
Unit one covers the clipped-prefix truncated-factor scoring monoid on the
integer grid, including associativity, identity, closure under composition,
and an exact cleared-denominator cardinality law.

Unit two covers the four-letter DNA alphabet with the Watson-Crick complement
involution, the reverse-complement involution on lists, the absence of
odd-length reverse-complement palindromes, and exact Burnside orbit counts
for the two-element group acting on all k-mers.

Unit three covers Lipschitz and monotonicity bounds for clamped-shift and
flat-rise-flat maps. Unit four covers validity bounds and bridge theorems
connecting the clamped-shift and flat-rise-flat parametrizations.

## Key Results

The cardinality of the truncated-factor monoid on the grid with M+1 points
satisfies 6 * monCount M = M * (M + 1) * (2 * M + 1) + 6 * M + 6 for all
natural numbers M.

The number of reverse-complement palindromes of even length 2m is exactly
4^m, and odd-length palindromes do not exist.

Burnside's lemma for the two-element group gives
2 * orbitCount k = 4^k + rcFixed k for all k.

## Verification

An independent Python verifier checks all units using exact integer
arithmetic with no floating point. The verifier runs in under eight seconds
and includes twelve negative mutation traps that confirm the theorems would
fail under common perturbations. All Lean proofs are checked with the kernel
and pass a fresh re-verification with zero policy violations.

## Files

The file lean/TeloscopeTfMonoidBurnsideCore.lean contains all definitions
and theorems. The file lean/check_axioms.lean prints the axiom dependencies
of every public theorem. The file verify_teloscope_tfmonoid_burnside.py
provides independent computational verification.
