# modular-certs

Exact integer and rational certificates for the full modular group,
positive binary quadratic forms and classical Fourier series. A single
[16,430-byte certificate](certs/modular.txt) contains matrix words,
class representatives, reduction witnesses and 751 arithmetic records.
Python and standalone C11 check the same evidence independently.

One useful test is the coefficient of $q^{40}$ in $T_7\Delta$.
Computing it directly requires $\tau(280)$. The two Python expansions
and the C recurrence all give **−6,832,194,969,600**. The same calculation
checks the lower-index correction wherever 7 divides the index.

## Quick verification

Use Python 3.10 or newer and a C11 compiler with signed `__int128` support.
The two verifiers need only their respective standard libraries. From the
repository root, run either one or both.

```sh
python3 -I -B verify.py
mkdir -p build
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/modular_cert.c -o build/modular_cert
build/modular_cert certs/modular.txt
python3 -I -B verify.py --generate | build/modular_cert -
```

Each successful verification prints `verified 832 records`. Both commands
take a file path or `-` for standard input. Invalid evidence returns status 1.
The [format specification](FORMAT.md) gives the complete grammar and bounds.

## What is checked

| Object | Finite coverage and result |
|---|---|
| $SL_2(\mathbb Z)$ | Eight word products and the central relations $S^2=(ST)^3=-I$ |
| Primitive classes | 20 representatives and 40 proper reductions for 12 discriminants |
| Eisenstein series | $E_4^2=E_8$, $E_4E_6=E_{10}$, $E_4^3-E_6^2=1728\Delta$ and $691E_{12}=441E_4^3+250E_6^2$ through degree 60 |
| Delta | Coefficients 1…280 by the binomial product, Jacobi's triangular sum to the eighth power and a logarithmic derivative |
| Hecke action | 160 coefficient equations for $p=2,3,5,7$, all 1,183 ordered coprime pairs with product at most 280 and 16 prime-power recurrences |
| Prime bound | $\tau(p)^2\le4p^{11}$ for all 12 primes through 37 |
| Laurent expansion | $j$ from degree −1 through 40, with $j\Delta=E_4^3$ through 41 |
| Congruence modulo 691 | $\tau(n)\equiv\sigma_{11}(n)$ for $1\le n\le60$ |
| Partitions | $p(0)$ through $p(150)=40{,}853{,}235{,}313$ by the pentagonal recurrence, also checked by counting with bounded parts |

The nine discriminants $-3,-4,-7,-8,-11,-19,-43,-67,-163$ each have
class number 1. The remaining counts are $h(-23)=3$, $h(-31)=3$ and
$h(-47)=5$. The class count uses primitive forms and determinant-one
substitutions, with the signs fixed on the boundary.

The Laurent series begins
$j=q^{-1}+744+196884q+21493760q^2+864299970q^3+\cdots$.
The coefficient at degree 40 is `1452689254439362169794355429376000`.
The C verifier uses checked base-$10^9$ limbs for division and multiplication
back. Python computes the Bernoulli normalization over the rationals and
uses unbounded integers for the integral products.

| Progression | Tests through 150 | Result |
|---|---:|---|
| $5k+4$ | 30 | All divisible by 5 |
| $7k+5$ | 21 | All divisible by 7 |
| $11k+6$ | 14 | All divisible by 11 |
| $13k+r$, each $0\le r<13$ | 13 least witnesses | $p(r)$ already has nonzero remainder for every $r$ |

[Why the coefficients are forced](WHY_ANALYSIS.md) derives the identities,
explains the two-dimensional weight-12 space and separates finite evidence
from the classical theorems used in the argument. The positive progression
checks have a finite cutoff. One counterexample per residue suffices to
exclude any universal progression of the displayed form modulo 13.

## Use the Python package

From a Python session at the repository root, use row-major matrix tuples
and forms `(a,b,c)` representing $ax^2+bxy+cy^2$.

```python
from modular_certs import (
    decompose, replay, reduce_form, transform, reduced_forms,
    delta_product, delta_jacobi, eisenstein, j_invariant, partitions,
)

matrix = (89, 55, 55, 34)
word = decompose(matrix)
print(replay(word))                  # (89, 55, 55, 34)

source = (9, 29, 24)
reduced, change = reduce_form(source)
print(reduced, transform(source, change))  # (2, -1, 3) (2, -1, 3)
print(reduced_forms(-23))            # ((1, 1, 6), (2, -1, 3), (2, 1, 3))

print(delta_product(280) == delta_jacobi(280))
print(eisenstein(12, 1)[1])         # 65520/691
print(j_invariant(3))               # (1, 744, 196884, 21493760, 864299970)
print(partitions(150)[-1])          # 40853235313
```

The Python APIs accept arbitrary-size integers for matrix decomposition and
positive-definite form reduction, including imprimitive forms. Enumeration
counts primitive representatives. Series limits are inclusive. The first
element is the constant term except for `j_invariant`, which starts at $q^{-1}$.
The C executable checks the fixed certificate profile.

## Reproduction and fault tests

On Linux, the full suite also requires Make, `sha256sum` and the address
and undefined behavior sanitizer runtimes. All commands run offline.

```sh
sha256sum -c SHA256SUMS
make check
make bench
```

The [release runner](tools/check.py) regenerates the evidence in three
fresh directories under `-I -B`, `-I -O -B` and `-I -B -W error`.
It compares complete bytes and reports, runs 24 unit tests and checks both
C builds. `make bench` adds an 11-process median for each command, including
startup, and the largest per-process RSS in the run, including compilation.
Measurements go to standard error.

The [predictions](PROTOCOL.md) specify 152 arithmetic mutations. The
[mutation tests](tests/adversarial.py) alter one computed coefficient by
one before the relevant check in temporary source copies. Python compiles
each variant. C compiles the indexed edits together and activates one per
process. Each test must observe exactly one change and the expected failure
on **valid** evidence. The [six guard tests](tests/guards.py) each remove
one check. A mutant must accept its matching forgery, reject the five
others and still accept the original. Crashes and sanitizer diagnostics
fail the suite.

All 158 specified mutants are detected in each configuration. Separately,
seven valid controls pass and 1,064 invalid documents fail, including
each of the 832 single-record deletions. These counts describe the tested
faults only. The [reference report](certs/checks.txt) records the deterministic
results. See the [MIT license](LICENSE) for reuse.
