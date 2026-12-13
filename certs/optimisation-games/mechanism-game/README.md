# mechanism-game-certs

Two independent verifiers check rational certificates for finite games, auctions,
matching and social choice. The [example corpus](corpus/examples.cert) contains
34 records. Each record carries the instance and a proposed witness or case
table. Both verifiers recompute the relevant conditions before emitting a
SHA-256 digest of the accepted bytes.

## Run

Use Python 3 with `int.bit_count` support and a C11 compiler with signed
`__int128` and checked overflow builtins. The reference build uses GCC on
Linux. Verification uses the Python standard library or the standalone C
executable. Neither needs a solver, third-party library or network access.

```sh
make check
python3 -I -B python/verify.py corpus/examples.cert
build/verify corpus/examples.cert
make audit
make bench
sha256sum -c SHA256SUMS
```

The two direct commands should each print this line.

```text
4074a4b12f95f74bbe0a907de4e8bd25a0f27f659ebfe76006aa2ba500c6994e
```

An invalid certificate fails with a diagnostic on standard error and no
digest. The digest identifies the input, so compare it with the expected
value when the identity of the examples matters. Removing a valid record
can leave a valid smaller corpus with a different digest.

## What is certified

| Family | Records | Selected results |
| --- | ---: | --- |
| [Minimax](docs/games.md#zero-sum-games) | 6 | Exact primal and dual bounds, including all 21 actions in five-unit Colonel Blotto and twelve binding inequalities in a skewed six-action game. |
| [Bimatrix](docs/games.md#nash-and-dominance) | 9 | Complete finite Nash sets, strict dominance, a Farkas obstruction and two correlated equilibria. Chicken welfare is 10 under correlation versus at most 28/3 at Nash. |
| [Cooperative](docs/coalitions.md#transferable-utility) | 8 | Shapley values and core tests on three to five players. Balanced collections give 3/2, 5/3 and 5/4 against grand worth 1. |
| [Auctions](docs/markets.md#package-bids) | 4 | The VCG allocation earns welfare 41/2. All 125 allocations and 76 unilateral reports are checked. Pay-your-bid shading gains 47/32. Two uniform-value examples verify revenue equivalence. |
| [Matching](docs/markets.md#deferred-acceptance-and-the-roth-obstruction) | 3 | Deferred acceptance, stability, men-optimality and profitable unilateral reports at sizes 3, 6 and 8. Each possible stable choice at the original profile permits manipulation. |
| [Social choice](docs/coalitions.md#three-alternatives) | 4 | Condorcet cycle, Borda reversal and exhaustive Arrow proofs. Only the dictators survive among 64 rules on 36 profiles and 262144 rules on 216 profiles. |

The ordinary balanced glove game has binding cross-pair constraints throughout
its core. Its equal split is in the relative interior. A separate game with a
grand-coalition bonus has strictly positive slack on every proper nonempty
coalition. The irrational Nash example uses a segment with rational endpoints.
An isolated equilibrium in a rational bimatrix game has rational coordinates.

The auction checks assume quasilinear utility. The grid tests finitely many
misreports. The [pivot identity](docs/markets.md#vcg) explains why welfare
maximization also implies dominant-strategy truthfulness for arbitrary reports.
The revenue calculation assumes independent uniform private values and no reserve.

## File format and bounds

A file contains one or more ASCII lines, each at most 65536 bytes including
the final LF. Separate fields with single spaces. Each line starts with
`kind name`, both matching `[a-z][a-z0-9-]{0,62}`. Names must increase in
ASCII order. The linked family notes specify the remaining fields. For
example, this complete file proves a value of zero in Matching Pennies.

```text
minimax matching-pennies 2 2 1 -1 -1 1 1/2 1/2 1/2 1/2 0
```

Numbers are canonical integers or reduced fractions with positive denominator
greater than one. Use `0` for zero, no leading plus or leading zeros. Numerator
magnitudes and denominators are bounded by 2^127 − 1. Python uses unbounded
integer intermediates and `fractions.Fraction`. C cancels common factors before
multiplication, checks sums and products, and compares large fractions by
continued fractions if cross products overflow. C rejects out-of-range
intermediates even if reduction would make a result fit. For example, adding
two halves of the largest allowed odd integer can exceed the bound before
cancellation. The supplied examples fit both verifiers.

## Reproduction and audit

- `make check` regenerates the examples in memory and compares their bytes.
  It runs Python with `-I -B`, with and without each of `-O` and `-W error`,
  plus a C build at `-O3` and an AddressSanitizer/UndefinedBehaviorSanitizer
  build. All six outputs must equal the reference hash followed by LF.
- `make audit` also checks arithmetic boundaries and the complete set of
  binary-payoff two-by-two games. It challenges all six modes with invalid
  records and compiles or runs single-edit source variants in temporary
  directories. [Audit details](docs/audit.md) explain what counts as a kill.
- `make bench` times whole verifier processes on Linux, including startup and
  input. It measures three runs after a warmup, compares median wall times
  and checks peak RSS below 250 MiB. It sets `OMP_NUM_THREADS=1` and
  `CUDA_VISIBLE_DEVICES=""`.
- `make regenerate` replaces the example file. After staging intended changes,
  `make manifest` hashes all tracked files except `SHA256SUMS` itself.

The implementations share a file format and examples. C has its own parser,
arithmetic, proof checks and SHA-256 implementation. Python uses rational
elimination for Nash support systems, explicit permutations for Shapley
values and integer bitsets for Arrow profiles. C uses intersections of
planes, predecessor counts and direct searches for cycles.

## Scope and license

WEIGHTS=0

Law-4 novelty tag — N0 mathematics/economics, N1 engineering candidate for independent cross-language exact certification.

[MIT](LICENSE) © 2026 Foundation-0 Contributors.
