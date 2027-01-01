# Comparator: eight proofs with two independent verifiers

This directory proves eight mathematical statements and checks them with two Python programs that share no code. The results cover a combinatorial game called Snaky, reconstruction on three-state trees, and a cancellation identity for complex Hadamard matrices.

All Lean 4 blueprints carry the tag `uncompiled_source`. No kernel compilation is claimed.

## What is proved

**Snaky in 35 moves.** Maker claims one cell per turn on the infinite integer plane. Breaker replies with one cell per turn. Maker wins by completing a translated, rotated copy of a fixed six-cell shape. The proof replays a 610-entry table of fork constructions, then adds a reversed opening fork at the origin. The result is a legal policy that wins within 35 turns against every reply sequence.

**Snaky in 21 moves.** A separate numeric certificate gives a shorter win. The proof parses 722 lines of literal card data, reconstructs 728 numbered cards with 898 inline forks, and verifies the root card has an empty required set at height 21. The input file `snaky21.txt` is the unchanged certificate from [openai/math](https://github.com/openai/math), included under `LICENSE.openai-math`.

**Three-state reconstruction above the KS threshold.** On a Galton-Watson tree with three spin states, an observer sees the leaf multiset at each depth. When the offspring mean times the channel eigenvalue squared exceeds one, the posterior advantage stays bounded below by a positive constant. The proof gives a decreasing sequence with a uniform positive floor, for both regular and Poisson offspring.

**Hadamard cube fibre cancellation.** For a 6 by 6 complex Hadamard matrix whose entrywise square is also Hadamard, the row ratios satisfy two moment identities. When each ratio cube takes one of two values, the sum over either fibre vanishes. The proof uses the row Gram equations and the identity `z^3 * conj(z)^2 = z` on the unit circle.

## Files

- `COMPARATOR_WAVE4_FULL_SOLVES.md` gives the full proofs with verbatim Lean statement quotes.
- `RECURSIVE_WHY_PEEL_COMPARATOR_WAVE4.md` audits each implication with four recursive tests: exact target, necessity, independent check, and transfer scope.
- `COMPARATOR_WAVE4_ADVERSARIAL_AUDIT.md` records an independent adversarial pass over all eight statements.

- `COMPARATOR_WAVE4_RECEIPT.md` summarises the results and reproduction steps.
- `verify_comparator_wave4.py` is the primary verifier. It replays both Snaky tables, checks the tree moment bounds, and enumerates all 46656 scalar sixth-root words for the Hadamard fibre.
- `verify_comparator_wave4_independent.py` is the independent verifier. 

It uses a different card representation, a different table parser, and a different policy construction. It shares only the input data and the expected digests.

- `snaky21.txt` is the 21-move numeric certificate.
- `LICENSE.openai-math` is the upstream license for the 21-move data.
- `SHA256SUMS.txt` pins every file in this directory.

## Run the verifiers

```sh
python3 -I -B verify_comparator_wave4.py
python3 -I -B verify_comparator_wave4_independent.py
```

Both print PASS and exit zero. The 35-move row digest is `a3fbd4d4ac58b69a377ea458d579f0b79fd157d5dd06806ee7042fea6169a8a2`. The 21-move row digest is `1d7a93f8cc222b5b8d3a5200cd13563c4f2d1bb4762486c5669a67f22bbeed94`. Both verifiers agree on these digests and on all 63745 local reply classes.

Run under three interpreter modes to confirm parity:

```sh
python3 -I -B verify_comparator_wave4.py
python3 -I -O -B verify_comparator_wave4.py
python3 -I -B -W error verify_comparator_wave4.py
```

All three modes produce byte-identical stdout, empty stderr, and no bytecode cache. The same holds for the independent verifier.

Verify file integrity:

```sh
sha256sum -c SHA256SUMS.txt
```

## Scope

`NO_FORCED_LINK` applies outside the eight exact statements. Nothing here claims optimal move counts, formal acceptance by a proof assistant, reconstruction at or below the critical threshold, or a classification of Hadamard matrices.
