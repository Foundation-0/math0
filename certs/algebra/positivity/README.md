# positivity-certs

Exact rational certificates for polynomial sums of squares, obstructions
to sums of squares, and forward dispersion bounds. A Python implementation
uses `fractions.Fraction`. An independent C11 checker uses checked
`__int128` arithmetic. Both consume the same text records. Neither uses
floating-point arithmetic or a numerical solver.

The [34 examples](examples/certificates.txt) include 22 accepted records
and 12 deliberate failures. The [exact results](examples/report.json)
give the same cases in order, with rational pivots, determinant values
and linear witnesses for rejected spectral data.

| Nonnegative polynomial | $\ell(p)$ | Moment rank out of 10 | Norm exponent | Weighted squares |
| --- | ---: | ---: | ---: | ---: |
| Motzkin | −1 | 7 | 1 | 5 |
| Robinson | −3 | 7 | 1 | 6 |
| Choi–Lam | −1 | 6 | 1 | 10 |

Each negative pairing rules out a real polynomial SOS. Each positive
identity $(1+\sum x_i^2)p=\sum_i c_i q_i^2$ proves nonnegativity and
gives a rational-function SOS. Both implementations also check a Gram
representation of each lifted target. See [the identities](PROOFS.md)
and [why these certificates work](WHY_ANALYSIS.md).

## Run locally

Python 3.11 or later suffices for the rational engine. Building C needs
a C11 compiler with signed 128-bit integers and checked arithmetic
builtins. The complete checks additionally use Make, `sha256sum` and
the address and undefined-behavior sanitizer runtimes on Linux.

```sh
python3 -I -B cert.py
python3 -I -B cert.py report
make
printf '%s\n' 'E 8 4 1 1 1 1 1 2 0 2 0 2' | build/positivity_cert
printf '%s\n' 'D 2 -1 0 1 1 0' | python3 -I -B cert.py verify
make check
make replay
make bench
make clean
```

The first command reproduces the expected verdicts, including the
intentional failures. `examples` emits the input records. `report`
emits JSON. For a mixed stream the C process reports success if it
finished reading and writing. Inspect every verdict. `OVERFLOW` is
inconclusive. See [the record format](FORMAT.md) for all commands,
bounds and exit codes.

## Use the Python API

From a Python interpreter with this source directory on its import path,

```python
from fractions import Fraction as Q
from positivity import gram, wilson
from positivity.classics import classics
from positivity import separator, lift

p, moments, r, squares = classics()["motzkin"]
print(separator(2, 3, p, moments))                # True
print(lift(2, p, r, squares))                      # True
print(gram(1, {(2,): Q(1, 3)}, [(1,)], [[Q(1, 3)]]))  # True

g = (64, 32, 8, 4, 2)
a = (128, 0, 16, 0, 4)
result = wilson(1, g, a)
print(result.ok, result.determinants[0])          # False -512
for witness in result.violations:
    print(witness.test, witness.right, witness.crossed, witness.value)
```

A sparse polynomial maps exponent tuples to nonzero integers or
`Fraction` values. The zero polynomial is `{}`. `preordering` checks
weighted squares times products of polynomial constraints. `ldl` returns
the rational pivots, columns and permutation on success or a rational
negative direction on failure. These routines verify supplied proofs.
They do not search for a general SOS decomposition.

## Forward dispersion

For a squared mass gap $B=M^2$, `wilson(B, g, a, grid)` takes the
right-cut Taylor coefficients $g_2,\ldots,g_6$ and the full crossed
coefficients of the same orders. They are unscaled. The lower-level
`check_moments` takes the scaled vectors $h_i=B^ig_{i+2}$ and
$a_i=(1+(-1)^i)h_i$. The right-cut slope is bounded by
$0\le g_3/g_2\le1/B$ when $g_2>0$. The full crossing-even amplitude
has zero odd coefficients.

The engine checks total nonnegativity, including non-principal minors,
the shifted Hankel and gap matrices, exact crossing, and optionally
the full and even-projected cyclic-polytope facets of a finite grid.
`stieltjes` handles longer rational sequences by enumerating all minors
of the two maximal square sections. That enumeration grows combinatorially.
The fixed five-moment tests describe a forward section of the EFThedron.
They make no claim of a full ultraviolet completion.

[Physical examples](SPECTRA.md) cover scalar exchange, a spinning
Regge tower, a finite Veneziano pole spectrum, continuum and boundary
measures, and eleven counterexamples. The negative examples distinguish
a crossed-coefficient error, failure of a dispersion inequality and
incompatibility with a particular grid.

## What the checks establish

| Command | Checks |
| --- | --- |
| `make unit` | 20 tests in four isolated Python modes, including cofactor checks of all 3,069 principal minors of the three dual matrices. |
| `make gates` | Reproduce both example files in four modes. Compare 841 verdicts per build under `-O3` and `-fsanitize=address,undefined`. Check ten separate range failures and recovery. Exercise both mutation suites. |
| `make check` | Verify `SHA256SUMS` and run both groups above. |
| `make replay` | Copy only manifest files into three fresh directories, rebuild, rerun the checks and compare full output bytes, including regenerated records, JSON and C verdicts. |
| `make bench` | Measure median elapsed time over five batches of 34,816 checks, with repeated stream parsing and with cached input records. Report the C process resident high-water mark on Linux. |

The Python matrix routine eliminates the largest positive diagonal
and reconstructs the original rational matrix. C selects the smallest
positive diagonal and uses fraction-free Schur complements. For
determinants, C uses row-pivoted Bareiss elimination. Singular matrices
and zero residual diagonals are tested explicitly. The grid algorithms
also differ, using adjacent pairs in Python and exhaustive root subsets
in C.

The tests execute 100 single-edit Python source mutations and 60
individually compiled C mutations, including removal of overflow
guards. They also reject 266 distinct well-formed corrupted certificates
in both languages. A compile failure or a crashed checker fails the suite.
The reported kill rate applies to these selected faults. The deterministic
differential probes use seed 731. Machine-dependent times, memory and
executable bytes are excluded from the replay digest.

Licensed under [Apache-2.0](LICENSE).
