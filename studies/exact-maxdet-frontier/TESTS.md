# Independent reader tests

Run `python -I -B mutants.py ./check` with the compiled verifier. Repeat
under `-I -O -B` and `-I -B -W error`. The harness passes the current
optimization and warning settings to fresh isolated Python readers.
It invokes each reader through standard input in a separate process,
without importing either reader or the spectrum generator.

Before rejection tests, both readers must validate eight Gram records
and twenty sign matrices. The sign controls include transposition and
whole-row negation at all six orders. Two more controls change just the
first entry at orders 22 and 34, where that flip preserves the determinant.
The harness checks exit code zero,
exact counts on stdout, and empty stderr.

| Input | Distinct rejected cases | Main checks |
|---|---:|---|
| Gram | 184 | framing, omissions, order, partition, edit ordering, parity, positivity, determinant, prime support, local signs, verdict |
| Sign | 84 | framing, omissions, alphabet, shape, signed integer spelling, scaling, entry flips, duplicate rows |

The harness detects duplicate inputs by mode and bytes. Each rejection
requires exit code one, no stdout and a single reader diagnostic.
A signal, timeout, exception traceback, warning or sanitizer report fails
the run. The sanitizer build uses the same harness.

* The parity tests include an odd column sign switch and an even
  permutation exchanging two parity classes' members. Both preserve the
  determinant and local signs while violating the stated normalization.
* At order 15 the partitions $(6,3,2,2,2)$ and $(4,4,4,3)$ have identical
  determinant and prime support. Exchanging the local sign and verdict
  fields in either direction must fail. Further mutations keep the set
  of negative places even and supported on actual primes.
* The positivity test uses an indefinite order-11 matrix of positive
  determinant. Other tests include a composite replacing a prime factor,
  edits with negative zero, and an invalid record after a valid prefix.

These are input mutations. Completeness of a whole catalogue is tested
separately by regeneration and by the bound reducers. Acceptance of an
individual valid record makes no claim about omitted records or about
the existence of a sign realization.

## Checking that individual guards matter

Run `python -I -B guards.py`. It uses temporary copies of each reader.
For ten matched guard sites it constructs one invalid example at a time
and weakens the corresponding condition. The original must reject that
example. The copy must accept both it and the original positive control.
The faults concern integer spelling, witness scaling, partition order,
unchanged edits, parity, Gram determinant, missing primes, location of
negative Hilbert symbols, verdict and edit ordering. Each of the ten
paired tests runs with a separately compiled C copy and all three Python
modes. This targeted source test is separate from the 268 negative input
tests. It does not claim mutation coverage of every line of source.

## Audit boundaries

The producers, the expanded Python oracle and the expanded C oracle
share no arithmetic or parsing code. They implement the same mathematical
specification. This is implementation independence, with shared proof
lemmas and fixtures. The separate Python row-pair implementation used
binary intersection counts after part of the C verifier had been seen.
There was no blind external review. The even coverage inequalities are
a mathematical argument with a Python case generator. The independent C
calculation validates each retained matrix and each dual obstruction.
It does not independently discover the even graph cover.
