# Transversal gates, conference spectra and radical collisions

This study checks how a six site conference matrix yields quantum codes and logical gate groups. It also audits the spectrum proof and finite counts of primitive sums with equal radicals.

## Contents

- [Synthesis](TAVISRUDD_QEC_SPECTRAL_ABC_SYNTHESIS.md): mathematical arguments and their limits.

- [Four tests](RECURSIVE_WHY_PEEL_TAVISRUDD_SYNTHESIS.md): examples, changes of representation, obstructions and warranted conclusions.

- [Adversarial audit](TAVISRUDD_SYNTHESIS_ADVERSARIAL_AUDIT.md): independent constructions and source checks.

- [Verification receipt](TAVISRUDD_SYNTHESIS_RECEIPT.md): reproduction steps, output hashes and reconciled results.

- [Primary verifier](verify_tavisrudd_synthesis.py) and [independent verifier](verify_tavisrudd_synthesis_independent.py): exact arithmetic checks.

- [Lean source](TransversalConferenceDichotomy.lean): the formal statements and proofs.

## Verification

Both verifiers ran from this directory without a reference directory. Each passed the standard, optimised and warnings as errors modes. All exit codes were zero, standard error was empty, output was identical across modes for each verifier, and no cache files were created.

[SHA256SUMS.txt](SHA256SUMS.txt) covers every delivery file except itself.

## Lean scope

The Lean source is unchanged and labelled `uncompiled_source`. Its five theorems cover the normalised conductor dichotomy, the conditional determinant dichotomy, the order six cut polynomial, scalar contraction and the rational exponent gap.

The reductions to these statements, the stabiliser argument, the proof for all orders and the counting estimates remain outside the module. No compilation command was run for this shipment.
