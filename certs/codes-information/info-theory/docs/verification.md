# Verification protocol

## File format

An ITC1 file is ASCII with LF at the end of **every** line. The header
is `ITC1 N`, where the decimal count is between 1 and 99999 without
leading zeros. The next N lines each have a kind, a name, and one or
more exact numbers. Separate tokens by one space. There is no comment,
padding, blank line, or trailer. The maximum length is 262144 bytes
per line including LF, with at most 8192 numbers per record.

Kind and name match `[a-z][a-z0-9_]{0,62}`. Pairs of (kind, name) must
increase strictly in ASCII lexicographic order. Graph names select a
fixed graph or a specific bound. Elsewhere names label the instances
and the numeric fields determine their claims. The format supports
single-record files as well as complete suites.

Integers are canonical signed decimal with no plus sign, negative zero
or redundant leading zeros. The only other representation is a reduced
fraction `n/d` with denominator greater than one. Numerator magnitude
and denominator must each be less than 2^127. For example, a two-variable
point with $H(A)=1/3$, $H(B)=1/2$ and $H(AB)=2/3$ has this entire file

```text
ITC1 1
shannon custom 2 0 1/3 1/2 2/3 1/6 1/3 1/6
```

The payload specifications are in [cones](cones.md), [coding](coding.md),
[channels](channels.md) and [graphs](graphs.md). The two programs share
the specification and certificate bytes. They have separate parsers,
arithmetic, mathematical checks and hash implementations. C builds its
coefficient vectors by signed accumulation. Python evaluates each form
on basis vectors. Other independent checks include binary elimination
versus counting projected fibers and replaying minimum extractions
versus checking the global sibling order.

On success a verifier prints the lowercase SHA-256 of the exact input
bytes and LF. On failure it exits nonzero and supplies no digest. The
digest identifies a checked file. It does not by itself require any
particular inventory. The parity test pins the reference digest, kind
counts and deterministic regeneration, so that omitting or replacing a
record cannot silently change the reference suite.

## Arithmetic limits

Python uses integers and reduced fractions. C uses signed `__int128`
with the minimum value excluded to make sign reversal safe. It checks
addition and multiplication with compiler overflow builtins, cancels
common factors before multiplication, and checks division and integer
conversions. Small native indices are bounded before shifts or indexing.
SHA-256 uses unsigned modular arithmetic.

The C implementation rejects an out-of-range intermediate even when a
different order of operations could make the final result fit. Python
can therefore certify additional inputs. An overflow rejection conveys
no mathematical verdict about the underlying inequality.

## Reproducible checks

`make verify` builds C with `-std=c11 -O3 -Wall -Wextra -Werror` and
also builds with the same language and warning flags at `-O1` with
`-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer`.
It compares both outputs with those of Python under all four flag sets

```text
-I -B
-I -O -B
-I -B -W error
-I -O -B -W error
```

The test also checks two custom files and two rejected generator inputs.
It rejects Python assertion statements or floating-point literals in
the engine and test suite. The binary64 example is isolated in the
demo directory. `make generate` regenerates the reference file after a
Python verification pass.

`make audit` runs the parity test, a sanitizer arithmetic probe and
[the mutation harness](../tests/mutations.py). There are nine explicit
arithmetic rejection paths including division by zero, signed overflow
and the excluded negative endpoint. These are separate from the mutants.

| Mutation class | Count |
| --- | ---: |
| One truncation and one altered field for every reference record | 124 |
| Targeted invalid inputs paired with source changes | 16 |
| Additional mathematical and field corruptions | 21 |
| Number syntax and magnitude | 14 |
| Framing, ordering, limits and count | 18 |
| Arithmetic overflow inside a parsed record | 2 |
| Python source predicates | 16 |
| C source predicates | 16 |
| Total | 227 |

Each of the 195 distinct input mutants must be rejected by Python and
both C builds. The harness then edits only disposable source copies under
`build/`, one predicate at a time. Each modified program must accept
the good corpus and incorrectly accept the associated invalid input.
This difference in verdict kills the mutant. For example, removing
nonnegativity admits a signed conic null relation. Removing the PSD sign
test admits a rank-four factorization with zero residual and a negative
pivot. A third case has the right Kraft sum, tree, cost and entropy but
a suboptimal sibling order. C mutants are rebuilt at `-O0` with both
sanitizers. A compilation failure, diagnostic, crash or unexpected
digest fails the audit. The kill rate applies to this defined suite.

`make test` adds three checks.

* [Regular covers](../tests/covers.py) enumerates all families of
  distinct nonempty masks on two through four points. All 3, 19 and
  879 regular covers respectively get fresh conic certificates. Both
  C builds and the Python verifier must reproduce the input hash.
* [Logarithms](../tests/logs.py) uses an independent 96-term series for
  $-\ln(1-t)$ and a geometric remainder to check enclosure and width on
  1538 base-two and 102 natural-log cases. C and Python must agree at
  both endpoints.
* [The binary64 demo](../demo/binary64.py) adds 56 terms sequentially.
  Rounding turns a strict excess of $2^{-54}$ into apparent equality.

## Benchmark method

`make benchmark` first verifies parity. With `OMP_NUM_THREADS=1` and
`CUDA_VISIBLE_DEVICES=""`, it runs one unmeasured warmup per executable
and then alternates three measured full-corpus runs per executable.
Wall time goes from process launch through exit, including interpreter
startup, parsing, proof checks and SHA-256. Each output must equal the
pinned digest. The speedup is the ratio of the two median times, rounded
to hundredths using integers. Linux `wait4` reports the maximum resident
set size in KiB for each child, including launch overhead. The maximum
over measured runs and warmup must be below 250 MiB. These figures depend
on the host and do not isolate arithmetic throughput.
