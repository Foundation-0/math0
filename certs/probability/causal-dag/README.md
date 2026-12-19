# causal-dag-certs

Two independent programs verify the same 43 certificates about binary causal
models. A certificate can prove that a path is active, that an adjustment
recovers an intervention, or that the data leave several causal effects
possible. The witnesses and all probability tables are in
[`certs/corpus.txt`](certs/corpus.txt).

## Run the verifiers

From the repository root, run either verifier directly. Python uses the
standard library and needs a version of Python 3 with `zip(strict=True)`.
The C11 program needs a compiler with `__int128` and checked arithmetic
builtins. It has its own SHA-256 implementation.

```sh
python3 -I -B python/verify.py
mkdir -p .build
gcc -std=c11 -O3 -Wall -Wextra -Werror c/verify.c -o .build/verify
.build/verify
```

Both commands accept an optional path to a complete corpus. Success prints
one SHA-256 line covering exactly the accepted bytes, including line feeds.
Rejection gives a diagnostic on standard error and a nonzero exit status.
The checked-in corpus yields

```text
f1d149cf03ec468731584d5ffe3ea5f8b0d9700aaa057b04e4640040dd59b17f
```

The programs check each statement and witness before reporting the digest.
They accept alternative valid proofs. The digest fingerprints a particular
encoding, so it changes when a valid witness changes.

## Results

All risks below refer to `Y=1`. Each comparison with an intervention uses
a new joint law obtained by replacing the intervened node's mechanism.

| Example | Verified result |
| --- | --- |
| Chain and fork | Conditioning on the middle variable gives independence in both strata. |
| Collider | The marginal independence residual is zero. It becomes `-9/98` given the collider and `-82/1089` given its descendant, each set to one. |
| Simpson reversal | The crude risk difference is `-7/25`. Both stratum differences and the causal difference are `1/5`. |
| M-bias | The empty adjustment gives `3/5` at treatment one. Adjusting for the pretreatment collider gives `879/1505`. |
| Front-door | The two observational risks are `9/50` and `41/50`. The formula and intervention both give `19/50` and `31/50`. |
| Napkin | Both choices of the intermediate intervention give risks `3/10` and `13/20`. |
| Bow arc | Identical observed cells permit average causal effects of `-1/5` and `4/5`. |
| Manski | Sharp risk intervals are `[1/10, 7/10]` at zero and `[1/2, 9/10]` at one. |
| Binary IV | Sharp effect intervals are `[-1/5, 1/4]`, `[3/10, 3/5]`, and `[1/4, 1/4]`. Four further tables have Farkas pairings of `-1/4`. |

The examples use synthetic rational mechanisms. The graph arguments explain
identification under the stated assumptions. Agreement on a numerical
example alone would only establish the equality for that model.

## What a record proves

* [25 graph records](docs/graphs.md) include two directed cycles, 15
  separations and eight active paths. Ancestral moralization and Bayes ball
  must agree. Each collider on a path needs a directed witness to an observation.
* [Eight factorizations and three twin records](docs/models.md) give all
  joint cells, adjustment and do-calculus calculations, or pairs of latent
  response laws with identical observations.
* [Seven IV records](docs/iv.md) supply primal and dual LP witnesses for
  sharp bounds or separating vectors for impossible data. Only generation
  requires a basis search.

Each line begins with its family and case name. The fixed inventory and
order prevent omissions, duplications and substitutions. This is a verifier
for those named queries. To add a new query, specify its claim in both
implementations and extend the generator and tests.

## Reproduce the audit

Use Linux with GCC, GNU Make, the address and undefined behavior sanitizers,
Git and the usual GNU checksum utilities. No packages or network access
are needed.

```sh
make check
make bench
sha256sum -c SHA256SUMS
```

`make verify` regenerates the corpus in `.build`, compares bytes, and checks
all four isolated Python modes and both C builds. `make check` also runs
the [exhaustive, boundary and mutation checks](docs/audit.md).
`make bench` compares whole-process verification times and enforces a peak
resident memory limit of 250 MiB.

Python computes with arbitrary-precision integers and fractions. The C
program rejects any intermediate outside its checked symmetric signed
128-bit range. An otherwise valid larger example can exceed this limit.
Both languages reject out-of-range wire integers and noncanonical fractions.

## Scope and license

`WEIGHTS=0`. Law-4 novelty tag — N0 causal theory, N1 engineering candidate for independent cross-language exact certification.

[MIT](LICENSE) © 2026 Foundation-0 Contributors.
