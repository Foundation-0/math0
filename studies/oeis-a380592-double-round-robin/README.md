# Counting double round robins that finish level

This package counts how many assignments of match results leave every team on the same points. It gives exact counts through 12 teams for readers checking [OEIS A380592](https://oeis.org/A380592).

The teams have labels. Each pair meets twice, once at each venue. A win earns three points, a draw one and a loss zero. Two teams can finish level in three ways. They can draw both games, both win at home or both win away.

[Results and proofs](RESULTS.md) give the counts, the two algorithms and independent checks. [Growth bound](BOUND.md) gives a construction for arbitrary league sizes.

## Provenance of the counts

The OEIS record lists eight terms, through eight teams. The values for nine and ten teams were announced independently outside this package, on X and in the OEIS A380592 discussion.

This package verified both values with two separate C++ algorithms and a five-prime Chinese remainder reconstruction. The values for eleven and twelve teams are newly computed here.

The twelve-team value is verified by a deterministic multi-limb GMP C++ run, 60 modular rotation checks, prime congruence checks and no-draw checks. It is not a full multi-prime CRT reconstruction, and CRT uniqueness is claimed only through ten teams.

## Reproduce the checks

Use a 64-bit Linux system with Python 3.10 or later, GCC with C++20 and unsigned 128-bit integers, and the GMP development libraries including the C++ interface. Python uses only its standard library.

From the package directory run

```sh
sha256sum -c SHA256SUMS
python3 -I -B tests/check.py
python3 -I -O -B tests/check.py
python3 -I -B -W error tests/check.py
```

Each run checks the stored counts, reconstructs 55 coefficients from residues, checks 300 rotation counts and recomputes the endpoint formulas. It builds both programs in a temporary directory. By default it reruns the direct count through nine teams and the independent count through eight.

To regenerate all counts and compare every row, run

```sh
python3 -I -B tests/check.py --full --threads 3
```

The full test uses more than 4 GiB of memory. The direct program accepts one to four threads and defaults to one. Workers share the main cache. They may print scores out of order. The forward program uses one thread.

## Run the counters separately

```sh
g++ -std=c++20 -O3 -march=native -pthread src/count.cpp -lgmpxx -lgmp -o count
g++ -std=c++20 -O3 -march=native src/forward.cpp -o forward
./count 11 3
./count 12 3
./forward
python3 -I -B src/rotations.py
python3 -I -B src/endpoints.py
```

The files in `receipts` use decimal integers separated by spaces. The reference 12-team run also used GCC's x86 option `-mprefer-vector-width=512`. The packaged source omits unused rows and columns from its binomial table. Every lookup stays within rows 0 to 41 and columns 0 to 9.

| File | Columns |
| --- | --- |
| `1.txt` through `12.txt` | Team count, common score, assignments. The final row uses `all` for the sum. |
| `residues.txt` | Team count, score, five residues in the prime order given in the results. |
| `rotations.txt` | Team count, prime, score, assignments fixed by the chosen rotations. |
| `endpoints.txt` | Team count, count one point above all draws, count with no draws. |

The direct program writes cache statistics to standard error. Each line gives the original team count, remaining team count, computed requests and cache hits. With multiple workers, two threads can compute the same request before either publishes its value.

## Optional Lean check

With Lean 4.37.1 installed, run `lean src/Blocks.lean`. The file imports only `Init`. It proves the internal score formula and the criterion for two blocks to finish level given the lists of orbit results. The orbit argument and the numerical computations are separate from this formal proof.

The file is standalone, not a full Lake package. Direct `lean` invocation gives zero warnings, zero `sorryAx` and zero `Classical.choice`, and `#print` confirms both theorems are non-vacuous. No `leanchecker` oleans exist yet because there is no Lake build.

## Lean package in `lean/`

The `lean/` subdirectory holds `A380592Congruence`, a standalone Lake package.
It gives an unconditional `Init`-only Lean 4.37.1 proof of `prime_congruence`
for all primes `p` and `k >= 1`, with a closed-form `card_fixed` count.

Edge cases cover `p = 2`, `p = 3` and `k = 1`, plus a non-prime failure at `p = 4`.
In-kernel checks confirm `a 0` through `a 4` equal `1, 1, 3, 27, 1083`.

The package builds clean with `lake build --wfail` and `leanchecker --fresh`.
Its theorems use only `[propext, Quot.sound]`, with zero `Classical.choice`,
`sorryAx` or `ofReduceBool`. See [lean/README.md](lean/README.md).
