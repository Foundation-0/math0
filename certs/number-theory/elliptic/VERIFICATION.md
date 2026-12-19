# Verification contract

## Replay and measurements

```sh
sha256sum -c SHA256SUMS
make clean
python3 -I -B tests/measure.py check bench
```

The last command includes the full test suite. It reports the largest
process high-water mark from Linux `getrusage`, including compiler
descendants, in KiB. It fails at or above 250 MiB. This measures peak
RSS per process. The Makefile serializes builds and sets
`CUDA_VISIBLE_DEVICES` to the empty string, `OMP_NUM_THREADS=1`
and `WEIGHTS=0`. The benchmark reports the median of seven new
processes per reader, including startup, recomputation and file I/O.
Timing and memory measurements are excluded from the certificate.

The manifest lists every distributed file except itself. The
[transcript](certificates/elliptic.cert) is 22,357 bytes of ASCII,
one space between tokens and a single LF after each of 514 lines.
No arguments are needed to regenerate it.

```sh
make
python3 -I -B run.py > build/python.cert
build/verify > build/c.cert
cmp certificates/elliptic.cert build/python.cert
cmp build/python.cert build/c.cert
```

## What a verdict means

Both readers reconstruct a canonical ordered transcript from fixed
mathematical inputs. They check the proof conditions as they go,
then compare at most the expected length plus one byte from each
named file. A valid alternative basis, a reordered row and a changed
answer all fail this strict reproduction contract. Verification
checks the whole catalogue at once. There is no input language for
choosing new curves or arbitrary primes.

| Records | Count | Independent paths |
|---|---:|---|
| `model` | 8 | Expanded $b_8$ and discriminant polynomial versus exact divisions |
| `cm` | 13 | Eisenstein quotient versus infinite product with certified remainders |
| `finite` | 350 | Euler criterion versus reciprocity, long versus short group law, two collision searches |
| `tate` | 50 | Repeated-root formulas versus direct residue searches and translations |
| `lutz`, `class`, `height`, `small`, `basis` | 38 | Affine fractions versus projective addition, elimination versus dual character count, different height meshes |
| `quartic`, `descent`, `triangle` | 55 | Local projective charts versus all primitive pairs, rational slopes versus homogeneous doubling |

The [Python modules](elliptic/) use integers and `Fraction`. The
[standalone C program](csrc/elliptic_cert.c) uses fixed arrays,
signed integers up to 128 bits and the C standard library. Neither
implementation calls the other or reads the expected transcript to
generate answers. They share mathematical instances, theorem inputs,
ordering conventions and a file format. The C size bounds apply to
the finite catalogue. Changing the domain requires revisiting
intermediate bounds, especially for quartics, products and translations.

## Positive and negative controls

`make replay` builds both C profiles. It runs three reconstructions
in fresh directories containing just the Python package and entry
point, with the following interpreter options.

```text
python3 -I -B
python3 -I -O -B
python3 -I -B -W error
```

For each run the two C programs and that Python interpreter must
reproduce every byte, accept the original and reject all **526**
distinct corruptions. One numeric token changes in each of 514
copies. Twelve further cases cover truncation, extra data, order,
encoding, labels and length. Mixed batches also test the exit status.

`make test` adds public result checks, recomposition of the CM
factorizations and composition of the isogenies on all three triangle
points. The tests also enumerate all affine pairs for 1,658 further
good reductions and check 10,560 changes of variables at primes of
local reduction.

## Source mutation

`make mutations` exercises **128 distinct paired source changes**.
Each pair changes corresponding logic in the two implementations.

| Invariants | CM | Finite fields | Local reduction | Rational bases | Isogenies |
|---:|---:|---:|---:|---:|---:|
| 12 | 8 | 30 | 30 | 16 | 32 |

The [harness](tests/mutate.py) checks that every target is unique and
each substituted source is distinct. It compiles each changed Python
module in isolation and compares its section against the verified
baseline. In a temporary C source tree, conditional expressions
select one mutation at a time. The unchanged selection must first
accept the certificate. Overlapping expression spans are forbidden
except for separate alternatives at the same site. Production code
contains no mutation selector.

Both C profiles use `-std=c11 -Wall -Wextra -Werror`. One adds `-O3`.
The other uses `-O1 -fsanitize=address,undefined`, disables recovery,
retains frame pointers and uses a non-PIE executable. Each mutant must
cause a mathematical check to fail or a different transcript in
**all three** implementations under test. A signal, unexpected
exception, build failure, timeout or sanitizer diagnostic fails the
suite. Run `python3 -I -B tests/mutate.py --verbose` after building
the instrumented programs to list individual outcomes.

The score covers the listed faults. It gives no probability of
correctness for untested inputs or common errors in the underlying
mathematical arguments.
