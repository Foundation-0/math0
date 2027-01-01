# Totient weights and a local ring of dimension three

This study proves a conditional vanishing criterion for totient weights and constructs a complete, integrally closed local ring of dimension three. It contains written proofs, two formal source files and two independent finite verifiers.

## Contents

* `CROWN_NUMBER_PACKING_SOLVES.md` gives the universal arguments and the scope of the finite checks.

* `RECURSIVE_WHY_PEEL_CROWN_NUMBER_PACKING.md` explains each reduction.

* `CROWN_NUMBER_PACKING_RECEIPT.md` records the evidence boundary and reproduction results.

* `CROWN_NUMBER_PACKING_ADVERSARIAL_AUDIT.md` records the independent review.

* The two `.lean` files retain `uncompiled_source` status. Direct elaboration from standard input does not amount to a project build.

* The two verifiers use exact arithmetic and deliberate errors to check their finite tests.

## Verification

Both verifiers pass all three isolated modes recorded in the receipt. Each mode returns zero, writes no standard error and produces byte-identical standard output. The checksum manifest covers every other file in this folder. Finite computations support the arguments but do not prove universal statements.
