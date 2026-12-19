# Exact primality certificates and pseudoprime obstructions

This repository contains 166 integer certificates and counterexamples, an
independent Python verifier, and a C11 batch engine. The largest Pratt root
is the 128-bit prime $2^{128}-159$. All 19 composite Mersenne numbers with
odd prime exponents through 127 have **complete** factorizations, with
recursive primality proofs for all 48 factors.

## Reproduce the checks

```sh
make check
```

Use x86-64 Linux, Python 3.9 or later, `make`, `diff`, and a C compiler
with x86 intrinsics, `__uint128_t`, target attributes, CPU feature builtins,
ASan and UBSan. No Python packages or network access are needed.
The build sets `OMP_NUM_THREADS=1`. Unsupported vector backends are skipped
and the executable reports the features it found.

The command regenerates the data under `build/`, compares every byte, and
verifies the committed files. It runs the constructor, verifier and mutation
suites with `python3 -I -B`, `python3 -I -O -B` and
`python3 -I -B -W error`. It runs optimized and sanitized C checks,
including four exhaustive witness-bound searches, then benchmarks each
available backend. The build uses `-std=c11 -Wall -Wextra -Werror -Wpedantic`.

| Command | Purpose |
| --- | --- |
| `python3 -I -B verify.py` | Check the certificates and manifest with Python alone |
| `python3 -I -B mutate.py` | Inject structural and arithmetic faults into the proofs |
| `(cd data && sha256sum -c SHA256SUMS)` | Check the seven file digests |
| `make regenerate` | Replace the committed corpus and manifest |
| `make bench` | Compare CPU time per lane with the scalar baseline |
| `make clean` | Remove the build directory |

## What the data prove

| JSONL file in [data](data) | Rows | Verified scope |
| --- | ---: | --- |
| [pratt](data/pratt.jsonl) | 12 | Complete primitive-root trees from 2 through $2^{64}-59$, $2^{127}-1$ and $2^{128}-159$ |
| [pocklington](data/pocklington.jsonl) | 4 | Partial $N-1=FR$ proofs up to 128 bits, each with $R>1$ |
| [pepin](data/pepin.jsonl) | 5 | $F_1$ through $F_4$ prime, $F_5=641\cdot6700417$ with residue 10324303 |
| [mersenne](data/mersenne.jsonl) | 30 | 1,688 Lucas–Lehmer states, 11 Mersenne primes and even perfect numbers, 19 composites |
| [exponents](data/exponents.jsonl) | 95 | A proper divisor and geometric quotient for every composite exponent through 127 |
| [carmichael](data/carmichael.jsonl) | 16 | All Carmichael numbers below 100,000, all 316,664 coprime classes, and a strong witness per number |
| [pseudoprime](data/pseudoprime.jsonl) | 4 | First simultaneous strong pseudoprimes to the first one, two, three and four prime bases |

For example, $561=3\cdot11\cdot17$ passes Fermat for all 320 units.
Base 2 gives $2^{35}\equiv263$, then $263^2\equiv166$,
$166^2\equiv67$ and $67^2\equiv1$ modulo 561. Since $67\ne\pm1$
modulo 561, this chain proves compositeness. Three Carmichael numbers in
the range pass strong base 2. Base 3 supplies the nontrivial root for
15841, 29341 and 52633.

The [proof notes](PROOFS.md) give the order arguments,
Lucas–Lehmer equivalence, Korselt criterion and witness-bound search.
The twelve-base decision for all unsigned 64-bit inputs uses the
[published bound of Sorenson and Webster, Theorem 1.1](https://arxiv.org/pdf/1509.00864).

## Independence and representation

[generate.py](generate.py) uses deterministic factor search, recursive
primitive-root construction, modular powering and scalar Lucas–Lehmer
iteration. A strong probable-prime test guides factor search. Each proposed
prime factor still needs a proof.

[verify.py](verify.py) imports no constructor code. It checks exact schemas,
integer types, ordering, case coverage, digests and mathematical premises.
It recomputes powers by binary expansion, verifies each of the 1,653 Pratt
node occurrences, derives the Lucas–Lehmer trace in a quadratic ring, and
sieves the Carmichael range using least common multiples.

Each line is one compact JSON object with sorted keys and a final LF.
Read numbers as arbitrary-precision integers. A Pratt node has fields
`n`, `a` and `factors`. Each factor entry is a pair
`[multiplicity, child]` in increasing prime order. The unique base case
is `{"a":0,"factors":[],"n":2}`. Pocklington records add `f` and `r`.
Mersenne records carry the entire `residues` array, one Pratt node per
prime factor for composites, and `perfect` and `sigma` for prime cases.
Composite records use zero for both perfect-number fields.

## Native engine

[engine.h](native/engine.h) provides batch power and single-base strong tests
on odd 32- and 64-bit moduli, plus 64-bit Pocklington split checks and
Korselt divisor checks. [prime.h](native/prime.h) provides `prime64` over
the entire unsigned range. Pass `fastest()` for runtime dispatch or select
an available backend explicitly. The routines are variable-time.

The packed kernels process four AVX2 or eight AVX-512F lanes. Modular
arithmetic uses integer Montgomery reduction. A 64-bit product is split
into 32-bit limb products. Conversion uses exact scalar division and the
scalar backend handles short tails. Pocklington checks use full products
and binary gcd. Korselt checks reduce two divisibility conditions to one.

The Python verifier exports 1,481 machine-width checks to
`build/vectors.txt`. [check.c](native/check.c) replays them using separate
reference arithmetic, compares every output word, tests boundary and
mixed batches, and injects faults. [test_prime.c](native/test_prime.c)
checks the deterministic decision against a sieve through 99,999 and
against large primes and strong pseudoprimes. Benchmarks take the median
of seven CPU-time samples on 16,384 lanes, including conversion and
dispatch. Speedups depend on the host and input mix.

Licensed under [Apache-2.0](LICENSE).
