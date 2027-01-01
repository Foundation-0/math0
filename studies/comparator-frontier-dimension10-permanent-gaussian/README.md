# Comparator frontier: dimension ten pair, four-row permanent, atomic Gaussian

Three exact finite results drawn from paired Lean challenge sources in
`openai/math`. Two are complete mathematical proofs with reproducible
finite computations. The third certifies a fixed operator and two linear
systems inside a larger analytic construction. All Lean reductions are
`uncompiled_source`.

## Results

**DimensionTenPair.** Two prescribed maps on ten-dimensional space satisfy
the stated pair condition. The Choi range is exactly an 80-dimensional
intersection of 20 explicit hyperplanes.

Keeping any 19 hyperplanes gives a product-free space of largest possible
dimension 81. Keeping any 18 gives precisely 48,620 projective product
points.

A trace-preserving PPT channel on 16 dimensions has a square that fails to
be entanglement breaking. The proof uses exact integer Kraus certificates,
modular rank computations, and a Galois group action certified at three
primes.

**FourRowPermanent.** A four-row inequality holds at exponent 79/40 for
total variation at most 1/2000, with normalized gap at least 3D/2000.

The proof uses exact finite identities checked on interpolation grids, a
tangent factorization with positive coefficients, and matched deletion
controls showing each hypothesis is necessary.

**AtomicGaussian.** A fixed 20-by-20 matrix has 19 eigenvalues inside
radius 7/10 and one simple positive eigenvalue in
(905528145901, 905528145902)/10^12.

Both inverse systems are certified with determinant and inverse floors at
10^-12 cell width. Spectral separation uses two Graeffe squarings. Every
diagonal weighted maximum contraction fails.

NO_FORCED_LINK applies to the full Gaussian minorant: the finite systems
do not settle the infinite tail, Fourier positivity, contact, or pointwise
minorization.

## Files

- `COMPARATOR_FRONTIER_THEOREMS.md` gives the full proofs with exact
  coordinates, certificates, and scope boundaries. Includes 425 verbatim
  Lean lines quoted from the upstream sources.

- `verify_comparator_frontier.py` replays the finite calculations using
  exact integer and rational arithmetic. Self-contained: the 96 integer
  block entries are embedded as constants.

- `COMPARATOR_ADVERSARIAL_AUDIT.md` records an independent reconstruction
  of each argument, matched deletion controls, and the T1 to T4 review
  that challenges each shortcut.

- `verify_comparator_independent.py` re-derives every result from separate
  code using only stdlib `int` and `Fraction`. Shares no code with the
  frontier verifier. Embedded constants replace the upstream Lean files.

- `RECURSIVE_WHY_PEEL_COMPARATOR.md` records four challenge tests (T1
  through T4) showing what survives when a plausible shortcut is peeled
  away.

- `COMPARATOR_FRONTIER_RECEIPT.md` summarises the verified counts and
  stdout digests.

- `SHA256SUMS.txt` seals all files in this directory.

## Run the checks

```sh
python3 -I -B verify_comparator_frontier.py
python3 -I -O -B verify_comparator_frontier.py
python3 -I -B -W error verify_comparator_frontier.py
python3 -I -B verify_comparator_independent.py
python3 -I -O -B verify_comparator_independent.py
python3 -I -B -W error verify_comparator_independent.py
sha256sum -c SHA256SUMS.txt
```

All six runs exit zero with empty stderr and no bytecode cache. stdout is
byte-identical across the three interpreter modes for each program.

The corpus census (504 paired sources, 686 theorem names, 5,362,435 Lean
bytes) and the Lean citation cross-check require the upstream
`refs/ComparatorChallenges/` directory from `openai/math`, which is not
bundled here.

Both verifiers skip those checks with a clear message when the directory
is absent. All mathematical verification runs regardless.

## Scope

- The DimensionTenPair and FourRowPermanent arguments are complete
  mathematical proofs in their stated settings.

- The AtomicGaussian result covers the finite matrix and coefficient
  constraints only. NO_FORCED_LINK applies to the full Gaussian minorant.

- All Lean snippets are `uncompiled_source`. No machine-checked Lean
  claim is made.

- Upstream provenance: `openai/math` supplied 504 paired sources,
  686 advertised theorem names, and 425 verbatim lines across the three
  selected files.
