# transport-certs

A feasible transport plan is an upper bound. Two vectors of prices can
give a matching lower bound. Put the three in a file with the problem
itself and a reader can certify the optimum without running the solver.

The witnesses cover Kantorovich transport with signed rational costs,
one-dimensional Wasserstein distances, discrete Brenier maps,
Birkhoff–von Neumann decompositions and Sinkhorn self-bias.
This repository constructs them over the rationals in Python and
checks them independently in Python and standalone C11. Neither checker
uses a tolerance, an external optimiser or a table of expected answers.
The [18 certificates](certificates/) include a case where **every
two-pair exchange gets worse but a three-pair exchange saves one full
unit**.

## Reproduce

Use Python 3.10 or later, a C11 compiler with signed `__int128` and
checked arithmetic builtins, and a shell. The full test suite also
needs the address and undefined behaviour sanitizers. No downloads
or package installation are part of the build.

```sh
sha256sum -c SHA256SUMS
make verify
make replay
make bench
```

To use only the C checker, compile the single translation unit and
pass it one or more files.

```sh
mkdir -p build
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/transport_cert.c -o build/transport_cert
build/transport_cert certificates/general.ot certificates/brenier.ot
```

```text
OK general 5893/37800
OK brenier 19/15
```

The equivalent Python command is
`python3 -I -B run.py verify certificates/general.ot certificates/brenier.ot`.
Success prints the kind and exact optimum, or the term count for a
decomposition. Exit status 1 means rejection and 2 indicates a usage
or input/output error. A rejection can also indicate that a C
intermediate exceeded the arithmetic range.

## What the examples establish

| Problem | Exact result |
| --- | --- |
| [Signed rectangular cost](certificates/general.ot) | Primal = dual = 5893/37800 |
| [Null atoms and ties](certificates/sparse.ot) | Cost 0, with constraints checked even on unused pairs |
| [Absolute distance](certificates/line1.ot) $W_1$ and [squared distance](certificates/line2.ot) $W_2^2$ | Quantile and LP costs coincide at 67/72 and 431/432 respectively |
| [Square root of distance](certificates/concave.ot) | Quantile 7/2, optimum 5/2 |
| [Two](certificates/cycle2.ot) and [three](certificates/cycle3.ot) pairs | Strict decreases 4 and 1, ending at zero |
| [Planar squared distance](certificates/brenier.ot) | Cost 19/15, map (0,0,1,1,2), minimum off-cell Fenchel slack 1/2, no proper transverse crossing |
| [Doubly stochastic matrices](certificates/birkhoff8.ot) of orders 3 through 8 | The constructor returns 5, 10, 17, 26, 37 and 50 terms. Each attains the size bound for that order. The checker makes no minimality claim. |
| [No Monge map](certificates/impossible.ot) | Zero feasible maps, fractional optimum 1/6 |
| [Feasible Monge maps](certificates/gap.ot) | Both maps cost 3/2, fractional optimum 1/2, gap 1 |
| [Two](certificates/sinkhorn2.ot) and [three](certificates/sinkhorn3.ot) equal atoms | Linear Gibbs excess 1/4 and 1/2, exponential factors for the regularised self-cost 3/2 and 2, self-divergence 0 in both |

The last row uses relative entropy against the product measure. The
linear cost of the regularised plan and the regularised objective are
different quantities. [Why the certificates work](WHY_ANALYSIS.md)
derives both and explains precisely which bias cancels.

## Construct a witness

From the repository root in a Python session, pass lists or tuples of
integers and fractions. The constructors also accept signed costs,
rectangular arrays and zero marginal entries.

```python
from fractions import Fraction as Q
from pathlib import Path
from transport_certs import solve, verify
from transport_certs.generate import general

mu, nu = [Q(1, 2)] * 2, [Q(1, 3), Q(2, 3)]
cost = [[0, 1], [1, 0]]
plan, f, g = solve(mu, nu, cost)
data = general(mu, nu, cost)
print(verify(data))                 # OK general 1/6
Path("example.ot").write_bytes(data)
```

`quantile(mu, nu)` assumes the atoms are already ordered.
`decompose(matrix)` returns positive weight and permutation pairs for
any rational doubly stochastic matrix of order 3 through 8.
`transport_certs.generate.decomposition(matrix)` serialises that result.
`python3 -I -B run.py generate build/examples` regenerates the corpus.

The in-memory solver uses arbitrary precision. The [file format](FORMAT.md)
limits each dimension to 32, each integer component to 18 digits and
each document to 65,536 bytes. The deterministic map comparison enumerates
at most 6⁶ assignments. The C checker reduces fractions and rejects
intermediates outside the symmetric signed 128-bit range. Large common
denominators can therefore cause a valid Python witness to exceed the
C domain. The two implementations share data and a specification only.

## Test design

[The protocol](PROTOCOL.md) gives predictions and falsifiers.
`make check` runs the suite in one interpreter. `make replay` copies
the programs and examples to fresh directories and repeats it under
`-I -B`, `-I -O -B` and `-I -B -W error`. Each run rebuilds both C
executables, compares regenerated bytes with every published file
and checks success output across languages. The three reports must
match byte for byte. Timing and memory measurements are separate.
The [reference report](VERIFICATION.txt) contains the deterministic
output of one complete run. To compare a fresh run, use

```sh
mkdir -p build
python3 -I -B run.py check > build/actual.txt
cmp build/actual.txt VERIFICATION.txt
```

* Independent unit assignments check 144 small rational problems.
  All 512 binary 3×3 cost matrices and all six permutations per
  matrix test cycle detection against exhaustive minimisation.
* The two checkers also accept 28 positive controls including changed
  dual gauges, reordered mixtures, an alternative optimum and a
  large-integer example.
* [295 distinct corrupted files](tests/mutations.py) test malformed
  encodings, missing claims, invalid geometry and algebraic changes
  which preserve other constraints. A crash or diagnostic fails the run.
* [177 matched source mutants](tests/source_mutants.py) suppress one
  indexed constraint apiece in temporary verifier copies. They comprise
  81 mass signs, 72 off-support dual inequalities and 24 line costs.
  A selector chooses the omitted constraint in the instrumented copy.
  For a kill the original must reject the corresponding probe, the
  mutant must accept it and the mutant must still reject another
  probe in the family. The count refers to distinct omitted constraints
  across four families, with no claim of exhaustive source coverage.

`make bench` times three batches of 100 passes over the corpus including
file reads, excluding compilation. It reports the median wall time and
documents per second. The C process prints its results on the first pass
of each batch. Python checks the returned strings on every pass.

The mathematical claims are classical (N0). The construction, format
and paired tests are a local engineering contribution. No priority
claim is made. Released under the [MIT licence](LICENSE).
