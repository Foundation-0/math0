# Paper reconstruction of second-order arithmetic, assuming Drápal's threshold

The Laver table A_m is the set 1..2^m with one operation * satisfying a*(b*c) = (a*b)*(a*c) and a*1 = a+1. The inverse limit of these tables is the 2-adic integers carrying a single binary operation, and the written reconstruction argues that the operation alone interprets second-order arithmetic, conditional on the cited threshold. The number i is coded by the thread −2^i, and every element doubles as a set code, the mask of its binary digits.

Parameter-free first-order formulas in the language {*} define zero, one, order, addition, multiplication and membership. Addition is ordinary binary addition with an explicit carry set. Multiplication rests on divisibility. No large cardinal and no unbounded-period hypothesis is used anywhere.

## Argued on paper and checked finitely

The written theorem gives explicit formulas and argues their correctness under the listed inputs; see [RECONSTRUCTION.md](RECONSTRUCTION.md). The same formulas, unchanged, are exact in every finite A_m, truncated to numbers below m.

Consequences include rigidity (every elementary self-embedding of the limit is the identity), separation from the countable subalgebra of finite masks, and many-one equivalence of the theory of the limit with true second-order arithmetic, so that theory is not definable in second-order arithmetic itself.

## Scope

Every step is proved from standard facts about Laver tables (Biane, arXiv:1810.00548) except one published theorem that is cited, not proved: Drápal's homomorphism threshold.

It says the scaling map x ↦ 2^c x is a homomorphism from A_s into A_{c+s} exactly when s ≤ 2^{v(c)+1}, where v(c) is the exponent of 2 in c. The verifier checks the threshold for all 91 pairs c, s ≥ 1 with c+s ≤ 14.

A self-contained proof remains open; Lemma 5 in the reconstruction reduces it to the case c = 2^a.

## Companion to the compiled development

The [merged study #427](../laver-inverse-limit-second-order-arithmetic/README.md) contains compiled Init-only proofs for left distributivity, reduction maps, coding of naturals and sets, order, membership, addition and rigidity (see its scope table). Those results are not new claims here. The present companion supplies the paper multiplication reconstruction using Drápal's threshold, finite exhaustive checks of the formulas and threshold, and a text-only sketch of remaining formal obligations. It does not supply an additional kernel-checked proof of the full interpretation.

## Uncompiled blueprint text

[LaverSecondOrderBlueprint.lean.txt](LaverSecondOrderBlueprint.lean.txt) is uncompiled: it has never been run through Lean, and it is a blueprint, not a formalization. It is retained as text to avoid suggesting kernel verification. It declares 28 custom axioms, including table existence and uniqueness; consistency and elaboration have not been checked. Every unproved statement is an explicit axiom, tagged lit_* for imported published results and ob_* for obligations proved on paper in the reconstruction. A finished formalization must replace every axiom with a theorem.

## Verification

verify_laver_arith.py is a pure-integer exact verifier with no floats and no bare asserts; every check raises on failure. It evaluates each formula by exhaustive quantification over the whole table: 7,487 predicate instances across A_1..A_6, extension runs for A_7..A_10, and all reduction homomorphisms up to A_10 → A_9.

Negative controls all reject: 496 corrupted tables, orders that are not powers of 2, incoherent masks, non-maximal masks, a wrong period, a wrong mask convention.

Three runs under -I -B, -I -O -B and -I -B -W error produce byte-identical stdout with SHA-256 7c146cbd13362ff9db7af2788e238741c991f7a4eac53be8f9b0e36e07a0d457.

## Reproduce

Run from this directory with Python 3 and the standard library only. The verifier takes a few minutes because the A_10 table has 1024 elements.

```sh
set -euo pipefail
sha256sum -c SHA256SUMS
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $mode verify_laver_arith.py | sha256sum
done
```

All three runs print the same hash and the run ends with ALL CHECKS PASSED.
