# Findings

This document states what the proof library proves, what the sieve covered, and
what remains open. Every claim here is either a machine-checked theorem or a
number taken from a receipt file in `data/`.

## The question

Fix a prime p and a cancelling tuple of rank-one tensors: their sum is zero
mod p. Lift the entries to integers, sum them, and divide by p. Reduced mod p,
the result is the Witt carry class of the tuple.

Two loci are in play. The lifting locus L collects every carry class that
actually occurs. The border locus B collects the degree-one tangent directions
at cancelling tuples. The carry class always lies in B when it is zero. The
question is whether L and B can ever differ, which happens exactly when some
cancelling tuple has a nonzero carry class.

## Proved: order-2 universal collapse (matrices)

For every prime p, every matrix shape n1 x n2, and every length Delta, every
cancelling matrix tuple has trivial Witt carry.

- `matrix_witt_carry_trivial`: a cancelling matrix tuple always admits a
  tangent correction that kills the carry, so the carry class is zero.

- `matrix_reach_iff_border`: the lifting locus equals the border locus for
  matrices, L_Delta(p) = B_Delta(p), at every Delta, prime, and shape.

This is a complete answer for order 2. There is no matrix counterexample at
any length.

## Proved: order-3 universal collapse at lengths 2 and 3

For every prime p and every shape n1 x n2 x n3:

- `carry_trivial_two`: every cancelling order-3 tuple of length 2 has trivial
  carry.

- `carry_trivial_three`: every cancelling order-3 tuple of length 3 has
  trivial carry.

- `reach_iff_border_two` and `reach_iff_border_three`: consequently
  L_2(p) = B_2(p) and L_3(p) = B_3(p) for every prime and every shape.

The proofs proceed by a case split on each term being degenerate or
nondegenerate, using the swap and kill lemmas in `Reduction.lean` and the
classification in `OrderThree.lean`.

## Proved: the dual singular-locus quadratic-form sieve

The sieve inverts the search. Instead of enumerating tuples, fix a dual tensor
L and compute its singular locus: the points where every contraction of L
vanishes. Any cancelling combination supported on the singular locus has L in
its tangent perp, so the carry pairing with L is well defined. The library
proves the pairing is an exact quadratic form on the relation space, and gives
a cheap decision criterion.

- `quadratic_soundness`: for 0/1 lifts, the carry pairing equals the quadratic
  form Q_L on the relation space, mod 2.

- `quadratic_additive`: Q_L respects the XOR combination of two 0/1 vectors,
  so it is a genuine quadratic form.

- `quadratic_basis_criterion`: Q_L vanishes on the whole relation space exactly
  when it vanishes on each basis vector. That is m checks, not m squared.

## Proved: multiset reduction and pairing lemmas

- `multiset_reduction`: appending p copies of a singular point adds that
  point's rank-one tensor to the carry but adds zero to the pairing. For p = 2
  this says duplicating a term changes nothing, so subsets already cover all
  multisets.

- `pairing_carry_eq_sum` and `pairing_carry_of_perp`: when L is perpendicular
  to the tangent space, the carry pairing is a sum of independent per-term
  contributions.

- `carry_pairing_linear`, `phi_congr`, `phi_combination`: the pairing is
  linear in the multiplicity vector and respects congruence mod p.

- `pairing_basis_criterion`: if the pairing vanishes on a spanning set of the
  relation space, it vanishes on every cancelling multiplicity vector of any
  size. No pairwise checks are needed.

- `perpTangent_iff_singular`: the perp-tangent condition is exactly the
  singular-locus condition.

## Axiom audit

All 93 public theorems across the 7 modules were printed with `#print axioms`.
Every one has an axiom set that is a subset of {propext, Classical.choice,
Quot.sound} or is empty.

None uses sorryAx, ofReduceBool, trustCompiler, unsafe, extern,
implemented_by, or native_decide. See `data/lean_axioms_receipt.txt`.

## Sieve coverage

The dual sieve tested 2,064,755 dual tensors in total, across order-3 shapes
2x2x2, 2x2x3, 2x3x3, 3x3x3, 3x4x4, 4x4x4, 4x4x5, 5x5x5 and order-4 shapes
2x2x2x2, 2x2x2x3, 2x2x3x3, 3x3x3x3, at primes p = 2, 3, 5.

Every shape was exhaustive for the small cases and structured or slice-sampled
for the large ones. The number of separations (nonzero carry pairings) found
was 0. See `data/sieve_receipt.txt` for the per-shape counts.

## The exotic kernel discovery

The relation space K(L) on a singular locus can be strictly larger than the
subspace R(L) spanned by fibre relations (relations among points that share
every factor but one). On fibre relations the carry pairing always vanishes,
so any separation must come from an exotic relation in K(L) outside R(L).

Such exotic relations exist. In shape 2x2x2x2 at p = 2, the dual tensor
L = 0000000001101011 has singular locus of size 9, relation space dimension 2,
and fibre-relation dimension 0.

The kernel is strictly larger than the fibre span, yet the carry pairing still
vanishes on it: 0 hits. A second witness in 2x2x3x3 at p = 2 has |S| = 81,
dim K = 59, dim R = 55, and again 0 hits. Exotic relations exist, but none of
them separated the carry in any tested case.

## Independent verification

`src/verify.py` shares no code with the sieve. It re-derives the singular
locus, the relation space, and the carry pairing from scratch using a
different lift convention, and reproduces the sieve counts.

On the primal side it enumerates every cancelling multiset of distinct
nonzero rank-one tensors exactly once, with no sampling. Each tensor appears
exactly once through canonical representatives: projective factors (first
nonzero coordinate 1) in every mode but the last, and all nonzero vectors in
the last mode.

For each length the first terms are chosen in non-decreasing order and the
final tensor is forced to be the negative of their sum, found by dictionary
lookup, so the enumeration is exhaustive over distinct tensors.

It runs byte-identically under `-I -B`, `-I -O -B`, and `-I -B -W error`,
exiting 0 in all three modes. See `data/verify_receipt.txt`.

## What remains open

- Order-3 universal collapse at length Delta >= 4. Lengths 2 and 3 are proved;
  length 4 and beyond are not.

- Order-4 and higher universal collapse at any length. The sieve tested order-4
  shapes and found no separation, but no proof covers order 4.

- Whether the quadratic form Q_L vanishes on K(L) as an algebraic identity for
  all order-3 tensors, or whether a separation lives at some specific higher
  dimension or order that the sieve did not reach.

The sieve evidence is consistent with universal collapse everywhere tested,
but consistency is not a proof. The open cases above are genuine open
problems.
