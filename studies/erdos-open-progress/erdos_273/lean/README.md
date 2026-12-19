# Conditional lifting in Lean 4.36.0

[Lift.lean](Lift.lean) verifies the construction rule on all integers. It does not certify a successful full covering or any analytic bound.

* `selectChild` selects one of the Chinese remainder classes modulo \(rD\).
* `singleLift` constructs canonical residues for an injective list of \(r\) eligible divisors of \(D\). It proves admissibility, distinctness, freshness against the base, and coverage of the designated class.
* `distinctRoots` separates one-level pools for distinct fresh primes over a common base.
* `partialLift` allows each branch to use a compatible row now or be covered by a subtree at the enlarged period.
* `Tree.sound` proves the induction for finite trees of unrestricted depth. All leaves refer to a common table with one residue and one parity per half-modulus. Repeated references can only use the same row.
* `forest` turns designated classes covering the two parities into a finite ordinary system with distinct admissible moduli. Existence of such a table and trees remains a hypothesis.

Run `bash check.sh` in this directory. It uses the same Mathlib package path as the half-cover in ../half, overridable with PACKAGES. The author reports that the axiom reports list only propext, Classical.choice and Quot.sound. No transcript (`check.log`) is committed; `check.sh` prints the fresh output and compares it only if that file is added.
