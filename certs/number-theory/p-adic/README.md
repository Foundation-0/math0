# p-adic-certs

Two independent programs check finite witnesses for results about
$\mathbb Q_p$, quadratic forms over $\mathbb Q$ and exact linear systems.
Python generates a [reference corpus](data/certificates.jsonl) of 3,010
records. Python and C each parse the same bytes, recompute the claims
and emit one SHA-256 digest after the entire stream passes.

The mathematics is classical. The [catalogue](docs/results.md) lists
20 results used by the certificates. The verifiers check particular
instances and the hypotheses of the cited theorems.

## Reproduce the checks

Use Linux, Python 3.10 or later, GNU Make, a C11 compiler with signed
`__int128` and checked overflow builtins, and `sha256sum`. The diagnostic
build needs the address and undefined behaviour sanitizers. Neither
verifier requires third-party packages or network access.

```sh
make test
make audit
sha256sum -c SHA256SUMS
make bench
make demo
```

`make check` runs the first three steps. `make test` rebuilds the corpus
in `build/`, compares its bytes, runs the six verifier configurations
and executes 2,066 further mathematical cross-checks. `make regen`
replaces the reference corpus. To check one file directly, run

```sh
python3 -I -B python/verify.py data/certificates.jsonl
build/verify data/certificates.jsonl
```

Both commands should print

```text
528c105cdf24651923d5f613b3cd6821c3c2c6b99f606bb43e0fcca047b47b5b
```

## What the certificates establish

| Guide | Tags and record counts | Checks |
| --- | --- | --- |
| [Rational geometry](docs/format.md) | 10 × 1,359 · 11 × 294 · 12 × 672 | Valuations including zero, longest sides and ball relations |
| [Product formula and primes](docs/format.md) | 13 × 150 · 14 × 33 | Complete signed factorisations, 21 primes and 12 nonprimes |
| [Newton polygons](docs/polygons.md) | 20 × 119 | 155 edges, 53 Eisenstein successes including 29 translates, 71 Dumas successes |
| [Strassmann bounds](docs/polygons.md) | 21 × 90 | 78 sharp bounds including 66 with positive root counts |
| [Hensel lifting](docs/lifting.md) | 30 × 102 · 31 × 5 | 358 Newton transitions and five modular obstructions |
| [Teichmüller units](docs/lifting.md) | 32 × 52 | 1,156 representatives and 58,596 ordered products |
| [Hilbert reciprocity](docs/local.md) | 40 × 96 | 301 local symbols, including every ordered pair of dyadic square classes |
| [Quadratic forms](docs/local.md) | 41 × 22 | 75 places, 11 primitive solutions and 11 locally obstructed forms |
| [Dixon lifting](docs/lifting.md) | 50 × 11 · 51 × 5 | 163 digit vectors, rational reconstruction and exact residuals |

A few examples illustrate where precision or a local hypothesis matters.

* For $X^2-17$ at 2 the seed 3 gives residual valuation 3 and derivative
  valuation 1. The certified precisions are $2,3,5,9,17,33$. The excess
  over the derivative valuation doubles. For $X^2-5$ at 2 equality in the
  Hensel threshold occurs at 1 and there is no root modulo 8.
* The series $1+tX/(1-pX)$ has Strassmann bound zero for $t=p$.
  At $t=p-1$ the first two coefficients tie and the series vanishes at 1.
  Every series record specifies its continuation.
* The ternary form $3x^2+4y^2-5z^2$ is obstructed at 3 and 5 and passes
  at 2. The quaternary form with coefficients $(1,1,-7,-7)$ is
  obstructed at 2 and 7. Adding a fifth square gives a primitive zero
  $(1,2,1,1,3)$.
* For an integer multiple of the $13\times13$ Hilbert matrix, nine
  base-107 digits reconstruct a solution with common denominator 396
  and zero residual. The isolated [binary64 demo](scripts/binary64.py)
  found about 29% relative forward error with partial pivoting. The
  logarithmic digit estimate in the guide applies to this family.
  General reconstruction depends on solution height.

## Verification and limits

The [wire format](docs/format.md) uses only arrays and integers of
magnitude below $2^{62}$. Shared lifting moduli obey the same bound.
The Python library also supports unbounded precision for lifts.
The only floating-point computation is in the non-verifying demo.

Python uses `int` and `Fraction`. C checks potentially wide sums and
products before using them. The implementations share no verification
code. For example, Python constructs the lower hull while C checks
supporting lines. Python computes Dixon corrections while C substitutes
every prefix into the original system.

The [audit guide](docs/audit.md) describes the six modes, the scope of
mutation testing and the timing protocol.

MIT licence · Foundation-0 Contributors · `WEIGHTS=0`

Law-4 novelty tag — `N0` mathematics, `N1` engineering candidate for independent cross-language exact certification.
