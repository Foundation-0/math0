# Polynomial root and stability certificates

Exact rational Sturm chains isolate every real root of 56 square-free polynomials.
The verifier checks 495 open brackets and 10,511 dyadic splits, including
Chebyshev and Legendre polynomials of every degree from 2 through 20.

Wilkinson's polynomial gives a conditioning test with an exact answer.

| Polynomial | $V(0)$ | $V(21)$ | Real roots in $(0,21)$ | Nonreal pairs |
|---|---:|---:|---:|---:|
| $W_{20}(x)=\prod_{k=1}^{20}(x-k)$ | 20 | 0 | 20 | 0 |
| $W_{20}(x)-2^{-23}x^{19}$ | 15 | 5 | 10 | 5 |

The relative change to the coefficient of $x^{19}$ is $1/1761607680$.
Variations at infinity give the same totals. Neither endpoint is a root.
All root counts use integer or rational arithmetic.

## Run

Use Python 3.10 or later, Make, `sha256sum` and an x86-64 Linux C11 compiler
with target attributes, CPU feature builtins, ASan and UBSan. Python needs
only the standard library.

```sh
make check
```

The target sets `OMP_NUM_THREADS=1`, checks the hashes, regenerates the
fixtures in memory and replays all proofs in three isolated Python modes.
It runs the native verifier under both sanitizers, then benchmarks each
available instruction set. Unsupported SIMD paths are skipped.

| Command | Action |
|---|---|
| `make python-check` | Verify with `-I -B`, `-I -O -B` and `-I -B -W error` |
| `make sanitize` | Run the checked native build with fault injection |
| `make bench` | Compare all result bits and report time per point and speedup |
| `make generate` | Rewrite the deterministic JSONL files and `data/SHA256SUMS`, then verify them |

## Use the arithmetic

Coefficients are in ascending order. Use integers or `fractions.Fraction`.
From the repository root, run this example with `python3 -B`.

```python
from certify import isolate
from exact import square_free_part, sturm, variation
from stability import certificate

p = [-2, 0, 1]
chain = sturm(p)
print(variation(chain, -2) - variation(chain, 2))  # 2
print(isolate(p, bits=32))                       # two rational brackets
part, gcd = square_free_part([2, -3, 0, 1])     # (x-1)^2 (x+2)
print(isolate(part))
print(certificate([1, 2, 4])["unit_disk"])     # True
```

`isolate` accepts nonconstant square-free polynomials and returns sorted
disjoint open intervals of width at most $2^{-\mathrm{bits}}$. For repeated
roots, first take the square-free part. Nine examples show the raw and
reduced signs, including an endpoint where the raw variation difference is
negative.

## Coverage

- A separate checker reconstructs the polynomial division identities and
  evaluates signs by integer power sums. It checks every recorded split,
  Descartes parity for both signs, and Cauchy and Fujiwara radii.
- The stability suite covers 36 polynomials, including roots exactly on the
  imaginary axis or unit circle. It checks 251 Hurwitz minors, 251 Schur–Cohn
  minors and 242 Jury margins against independent calculations.
- In degrees 6, 8 and 10, two distinct real roots of $x^n-(ax-1)^2$ round to
  one binary32 value for each of two parameter choices. The strict gap
  $<a^{-(n/2+1)}$ holds for a rational parameter near tangency. At $a=1024$,
  the pair straddling $1/a$ has a gap between two and three times that scale.
- The independent C11 verifier checks 48 chains, 9,090 grid points and
  46,294 scaled Horner values. It also checks 2,048 different degree-20
  polynomials in a batch. The native domain requires all intermediate
  magnitudes to fit in signed 64 bits. Python handles larger cases such as
  $W_{20}$.

[Certificate definitions, proof checks and benchmark protocol](CERTIFICATES.md)
describe the data and the limits of each experiment.

Licensed under [Apache-2.0](LICENSE).
