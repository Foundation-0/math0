# Verifying and reproducing a witness

Verification asks whether the mathematical assertions in a record
hold. Reproduction also fixes the example set, search choices, names
and exact bytes. For example, replacing a primitive root in a Pratt
node by its inverse is allowed in verification. Reproduction will
report that the record changed.

## Reader contract

Each `.cert` file is one ASCII line of at most 65,536 bytes including
a final LF. Fields are separated by one space. A family name is
followed by signed decimal integers of magnitude less than $2^{127}$.
The only encoding of zero is `0`. Positive signs, leading zeros,
tabs, embedded NULs, trailing fields and extra lines are rejected.
Large discriminants have a multi-field encoding. The four layouts and
domain limits are given in the notes on [quadratics](docs/quadratic.md),
[lattices](docs/lattice.md), [ABC triples](docs/abc.md) and
[torsion](docs/torsion.md).

For example, [the smallest Pell record](certs/pell-2.cert) reads

```text
quadratic 1 2 1 1 2 -1 1 1 1 3 2
```

Type 1 gives $D=2$, initial digit 1, period length 1 and period
digit 2. The last six integers are two triples $(\text{norm},x,y)$,
namely $(-1,1,1)$ and $(1,3,2)$.

The file readers accept regular files and refuse final symlinks.
They bound reads and check the observed size. Each prints one
`verified` or `rejected` per file and returns a failure status if any
file failed. The C option `--batch` reads one record per line of standard
input. In this mode the individual verdicts are authoritative. A normal
exit means the stream was processed, and can include rejections.

## Independent arithmetic

| Operation | Python | Standalone C11 |
|---|---|---|
| Pell | Quotient inequalities and backward evaluation | Forward continuants and multi-limb norm |
| Legendre | Two finite expansions of the candidate rational | Exact expansion of the quadratic irrational |
| Markov triples | Discriminant and integer square root | Exhaustive ordered triples |
| LLL | Fraction projections and row pivots | Bordered Gram minors and column pivots |
| Relations | Horner evaluation in a four-element basis | Explicit power coordinates |
| Prime trees | Product reconstruction and modular powers | Strip valuations and use binary modular exponentiation |
| Frey curve | Conductor cases by residue | Component counts from translated coefficients |
| Torsion | Rational affine addition and residue multiplicities | Cleared line equations and enumeration of point pairs |

The [C entry point](c/main.c) uses a bounded cursor. Checked arithmetic
refuses overflow, and the remaining fixed-width operations use the
bounds in each family specification. The [multi-limb code](c/natural.c)
uses up to 6144 base-$2^{64}$ limbs. A product plus a carry and a
previous limb fits an unsigned 128-bit word. Binary powering performs
only multiplications within the input budget. Exceeding a bound is a
rejection. The C checker imports no generated data or Python code.

## Tests

* `make test` builds the release and sanitized readers. Four separate
  Python interpreters run in fresh working directories with flags
  `-I -B`, `-I -O -B`, `-I -B -W error` and `-I -O -B -W error`.
  Each rebuilds the corpus, compares every byte to disk and emits
  labelled positive and negative records. The parent compares these
  streams byte for byte before sending the identical records to C.
* [Certificate mutations](tests/conformance.py) are canonical records.
  Distinct bytes are required. They include a valid nonfundamental
  Pell unit, a false sign, a determinant-two transformation preserving
  $R=UB$, a change in $\delta$ that breaks only Lovász, an
  order-deficient prime witness, a preserved sum with a common divisor,
  shifted power intervals and a complete proper torsion subgroup
  masquerading as the full group. Malformed wire and file tests are
  separate. They earn no mutation credit.
* A further 1,140 positive checks include all nonsquare $D\le1000$,
  numerators on either side of a surd, small coprime triples,
  an alternative Pratt witness, a direct denominator-10000 power test
  and fresh bases. These checks can overlap the named examples.
* `make mutations` runs [paired source mutation tests](tests/source_mutants.py).
  Each Python change is compiled from fresh source. For C the test
  generator wraps the edited expressions in conditional operators in
  a separate build tree. Selection zero must accept the entire corpus.
  Every other selection activates one change. The production binaries
  have no selector. For each pair a **common valid record** must be
  rejected by both changed implementations. The two C profiles must
  agree on all rejection sets. Crashes, timeouts and sanitizer reports
  fail the test. Run `python3 -I -B tests/source_mutants.py --details`
  after building for the list of detecting records.
* The 120 pairs are selected arithmetic and boundary faults. They test
  sensitivity to rejecting correct results. The 522 corrupt inputs
  test acceptance of false results. Neither count is a claim of complete
  coverage of all possible implementation errors.

| Family | Valid files | Rejected mutations per reader | Source pairs detected |
|---|---:|---:|---:|
| Quadratic | 26 | 84 | 30 |
| Lattice | 11 | 53 | 30 |
| ABC | 19 | 291 | 30 |
| Torsion | 15 | 94 | 30 |
| Total | 71 | 522 | 120 |

## Reproducibility and resources

```sh
sha256sum -c SHA256SUMS
python3 -I -B tests/measure.py clean check bench
```

The manifest covers all distribution files except itself. Timings and
build products are excluded. The measurement wrapper checks the Linux
peak resident set of the largest process, including compiler children,
against 250 MiB. Make serializes the builds. The benchmark takes the
median of five runs of 710 records in memory. Each C run includes
one process startup, stream I/O and verification of every verdict.
Python runs in process. These timings depend on the machine and load.

To build the independent checker alone, use a compiler with the required
integer and overflow extensions and the usual POSIX file operations.

```sh
mkdir -p build
cc -std=c11 -O3 -Wall -Wextra -Werror c/*.c -o build/check
build/check certs/*.cert
```
