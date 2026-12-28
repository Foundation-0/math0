# Witt carry vs border rank: a dual singular-locus sieve

This is a self-contained study of a question about tensors over finite fields.
Take a tuple of rank-one tensors whose sum is zero mod p (a cancelling tuple).
Lift its entries to integers and divide the sum by p. The result, reduced mod p,
is the Witt carry class. The question: can this carry class ever be nonzero, or
does it always collapse to zero?

The study answers this in two ways. A proof library proves the carry is always
zero for matrices (order 2) at every length, and for order-3 tensors at lengths
2 and 3, for every prime and every shape. A separate exact sieve tests over two
million dual tensors across many shapes and primes and finds zero separations.

Everything here is CPU-only, exact integer arithmetic, standard library only.

## What is in here

- `lean/` holds the proof library. It builds with `lake build` on the pinned
  toolchain in `lean/lean-toolchain` and has zero external dependencies.

- `lean/PrintAxioms.lean` prints the axiom set of every public theorem.

- `src/dual_sieve.py` is the dual singular-locus sieve that produced the
  coverage receipt.

- `src/exotic.py` compares the full relation space on a singular locus against
  the subspace spanned by fibre relations, to hunt for exotic separations.

- `src/verify.py` is an independent verifier. It shares no code with the sieve,
  re-derives the key counts from scratch, and enumerates every cancelling
  multiset of distinct nonzero rank-one tensors exactly once, with no sampling.

- `data/sieve_receipt.txt` is the full sieve coverage receipt.

- `data/lean_axioms_receipt.txt` is the axiom audit for all 93 theorems.

- `data/verify_receipt.txt` is the three-mode verifier receipt.

- `FINDINGS.md` states every proved theorem and the exact sieve numbers.

- `SHA256SUMS` seals every file in this directory.

## How to reproduce

Build and check the proofs:

```
cd lean
lake build --wfail
lake env lean PrintAxioms.lean
```

Run the independent verifier (identical output in all three modes):

```
cd src
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

Check the seal:

```
sha256sum -c SHA256SUMS
```

## The short version of the result

For matrices the carry always collapses, at every length, for every prime. For
order-3 tensors it collapses at lengths 2 and 3, for every prime and every
shape. The sieve found no counterexample anywhere it looked. Whether the
collapse holds at length 4 and beyond, and for order-4 tensors, is still open.
See `FINDINGS.md` for the exact statements and the honest scope limits.
