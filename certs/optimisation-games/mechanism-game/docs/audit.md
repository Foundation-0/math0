# Verification audit

Run `make audit` from the repository root. It rebuilds the C programs when
their sources change and checks byte-for-byte regeneration of the corpus.
It then compares each verifier's standard output to the SHA-256 from Python's
standard library. The C programs implement SHA-256 internally.

## Mutation tests

The tests define one change at a time. Every listed input mutation must be
rejected by **each** of the four Python modes and both C builds. Each source
mutation must change a verdict on a known input.

| Suite | Invalid inputs | Python source edits | C source edits |
| --- | ---: | ---: | ---: |
| [Two-player games](../tests/games_cases.py) | 20 | 5 | 5 |
| [Cooperative games and social choice](../tests/coalitions_cases.py) | 21 | 7 | 7 |
| [Auctions and matching](../tests/markets_cases.py) | 23 | 6 | 6 |
| [Parsing and bounds](../tests/edges.py) | 40 | 5 | 5 |
| Total | 104 | 23 | 23 |

For example, one mutation gives an unused action a payoff precisely
1/10000000 above the value. Another removes the mixed equilibrium of Battle
of the Sexes but leaves two genuine pure equilibria. The balance tests
include a collection that covers each player exactly once with **zero**
excess over grand worth. These cases expose permissive inequalities and
incomplete enumeration.

The harness copies sources under `build/`, requires exactly one occurrence
of the target text and applies a single replacement. It runs Python mutants
under `-I -O -B -W error` and recompiles C mutants with both sanitizers.
A source mutant is killed if it rejects a valid input or accepts an invalid
one. The harness prints the edit and a distinguishing input. A compiler
failure, crash, unexpected diagnostic or wrong digest fails the audit.
A clean run accounts for 150 of 150 targeted mutations. This count covers
the edits in the four test modules.

## Independent checks

- [Arithmetic](../tests/arithmetic.c) compares 5175 reduced results and
  ordering decisions with a Python rational oracle and checks ten specific
  error exits, including the asymmetric lower endpoint of signed arithmetic,
  a sum that would fit after reduction and division by zero.
- The 71 valid boundary inputs cover both extremes of the allowed signed
  range, maximum game dimensions, the longest legal line and all 64 possible
  SHA-256 final block lengths. An extra byte on an otherwise valid maximum
  line must cause rejection.
- [Binary games](../tests/binary_games.py) enumerates all 256 pairs of two
  by two matrices with entries in {0,1}. Each pure payoff difference is
  affine in the other player's mixing probability, with endpoint values
  in {−1,0,1}. Its only possible isolated interior zero is 1/2. Testing
  0, 1/4, 1/2, 3/4 and 1 on each axis therefore samples every interval
  and breakpoint. An equilibrium at either open-interval sample implies a
  continuum because best-reply signs and supports are constant throughout
  that interval. There are 48 finite sets and 208 continua. For the latter
  the oracle lists one genuine equilibrium per feasible support pair. Both
  verifiers must reject the finite-list claim specifically for infinitude.

## Benchmark method

`make bench` uses a [small C launcher](../tests/measure.c) so a Python parent
does not inflate the verifier's starting memory footprint. It measures from
immediately before `fork` through `wait4`, using Linux monotonic nanosecond
timestamps and per-child peak resident memory. The verifier digest is checked
on every invocation. The median of the three measured Python durations
divided by the median of the three measured optimized C durations gives the
speedup. A separate initial run of each warms the filesystem caches. The RSS
limit also covers both warmups. Compilation, example generation and mutation
tests are excluded from these measurements.
