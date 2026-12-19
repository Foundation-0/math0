# Exact bond and site percolation certificates

Exactly 16,777,216 of the 33,554,432 bond configurations of the reduced
$4\times5$ square grid cross from left to right. Each remaining configuration
has a closed dual crossing from top to bottom. The [crossing tables](data/crossings.jsonl)
give the entire probability polynomial and the contribution of each edge
to its derivative.

| Rows × columns | Bonds | States | Single-edge comparisons | $f_n(1/2)$ | $f'_n(1/2)$ |
|---|---:|---:|---:|---:|---:|
| 1 × 2 | 1 | 2 | 1 | 1/2 | 1 |
| 2 × 3 | 5 | 32 | 80 | 1/2 | 13/8 |
| 3 × 4 | 13 | 8,192 | 53,248 | 1/2 | 4541/2048 |
| 4 × 5 | 25 | 33,554,432 | 419,430,400 | 1/2 | 11600549/4194304 |

The dimensions count vertices. Vertical bonds on the two terminal sides
cannot change a left-to-right crossing. Removing them leaves
$n^2+(n-1)^2$ bonds. The largest case has 25 bonds, with 24 others held
fixed in each pivotal test. The one-bond event has $f_1(p)=p$. The
slopes increase strictly over these four sizes.

## Run

On Linux, use Python 3.10 or newer with its standard library, Make,
`sha256sum`, `cmp` and a C11 compiler supporting per-function targets,
CPU feature detection, AddressSanitizer and UndefinedBehaviorSanitizer.

```sh
make check
make bench
```

`make check` sets `OMP_NUM_THREADS=1`, checks the source and data manifest,
rebuilds all 205 records in memory and compares the bytes. It runs the
generator and independent reader under `-I -B`, `-I -O -B` and
`-I -B -W error`. It also compares the optimised and sanitised native
outputs, including their 28 histograms. A failed identity, an undetected
test mutation or a changed record stops the run.

`make regen` rewrites the four JSONL files and `SHA256SUMS`.
`make manifest` refreshes the checksums alone. Neither command runs
during verification.

## What the certificates prove

- **Square bonds.** Union–find and two breadth-first searches classify
  every configuration. A separate simple-path calculation recovers each
  truth table's digest, crossing coefficients and per-edge pivotal counts.
  The coefficient residuals for $f_n(p)+f_n(1-p)=1$ and Russo's formula
  vanish identically.
- **Site crossings.** The [triangular rhombi](data/rhombi.jsonl) cover
  every colouring for side sizes 1 through 4. Exactly one colour crosses
  between its assigned sides.
- **Correlations.** The [event records](data/events.jsonl) cover four
  increasing events on seven graphs under bond and site trials. All 140
  unordered pairs, including repetitions, satisfy Harris–FKG and BK.
  The 28 bond-minus-site polynomials are strictly positive on $(0,1)$.
  Sites include both endpoints.
- **Thresholds and obstructions.** The [algebraic records](data/thresholds.jsonl)
  include all five labelled terminal partitions of the star and triangle,
  complementary Sturm brackets of width $2^{-56}$, branching polynomials
  for degrees 2 through 6, a line-crossing bound, a parity counterexample
  and two binary32 failures.

The infinite bond thresholds are $1/2$ on the square lattice,
$2\sin(\pi/18)$ on the triangular lattice and $1-2\sin(\pi/18)$ on the
hexagonal lattice. The identification of criticality uses
[the critical-surface theorem, Theorem 1.1](https://arxiv.org/pdf/1105.5535#page=5).
Finite crossing symmetry alone does not establish that step. The triangular
site threshold is [also $1/2$](https://www.unige.ch/~duminil/publi/2013lecture_notes_percolation.pdf).
The square and hexagonal site results here are finite comparisons.

See [Proofs and data conventions](PROOFS.md) for the all-size planar
argument, coefficient tests, exact thresholds and limitations.

## Native verifier

The C11 executable uses runtime feature detection to run the scalar
implementation and every supported AVX2 or AVX-512F implementation.
Each lane carries 64 configurations in the crossing kernel. The arithmetic
kernel evaluates integer numerators and signed residuals for 1,840 duality
cases and 984 cases each of Harris–FKG and BK. An independent scalar
calculation checks each output.

`make bench` reports the median CPU time of five runs of 4,096 batches
per backend and speed relative to scalar. One planar batch covers the full
reduced $3\times4$ grid. One arithmetic batch combines 243 crossing
evaluations and 151 left–right versus top–bottom correlation evaluations.
Input preparation and certificate generation are outside the timed loops.

[Apache License 2.0](LICENSE)
