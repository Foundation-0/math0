# Exact information theory certificates

This repository contains 62 machine-checkable records covering 17 theorem
families. A standard-library Python program and a standalone C11 program
independently verify the same [certificate file](data/certificates.itc).
Each prints its SHA-256 only after every check succeeds.

Three examples illustrate what the certificates establish.

* The Vámos vector passes all 28 elemental Shannon inequalities. Fourteen
  slacks vanish and fourteen are one. Its Zhang–Yeung slack is **−1**.
  A separate five-variable proof copies $A$ over $C,D$ and checks an
  identity with 11 elemental terms and five signed equalities. This
  separates the vector from the closure of the entropic region.
* A common-information certificate proves Ingleton for linear ranks.
  Independent fair bits $C,D$ with $A=C\land D$ and $B=C\lor D$ give an
  entropic counterexample. The exponential of four times the slack in
  base two is exactly $729/1024$.
* Five distinguishable words in the strong square of the pentagon give
  a lower bound. A rank-two positive semidefinite slack over
  $\mathbb Q(\sqrt5)$ proves the matching upper bound
  $\Theta(C_5)=\sqrt5$. The verifier checks every entry of $tK-J=LDL^\top$.

## Run

Use Linux, Python 3.10 or later, Make and GCC with `__int128`, checked
arithmetic builtins and the AddressSanitizer and UndefinedBehaviorSanitizer
runtimes. Verification requires no third-party Python packages, numerical
libraries, external solvers, or network access.

```sh
make verify
make test
make benchmark
sha256sum -c SHA256SUMS
```

`make verify` regenerates the bytes in memory, checks the inventory, and
compares four Python modes and two C builds. `make test` also runs the
mutation audit, exhaustive regular-cover test, independent interval
checks and binary64 demo. To run just the two primary verifiers, use

```sh
python3 -I -B python/verify.py data/certificates.itc
make build/verify
build/verify data/certificates.itc
```

The expected output of each verifier is

```text
562a69830fa0930ab171e9fd0fd45c80732818616107eacb6c42fbf2cb4a67aa
```

## Certify a new vector or cover

Masks use $A=1,B=2,C=4,D=8$. Supply the nonempty entropy coordinates in
increasing mask order, or supply a list of nonempty masks in a regular
cover. These examples check a rational point in $\Gamma_2$ and produce a
Shearer decomposition for the three pairs on three variables.

```sh
make build/verify
python3 -I -B python/generate.py shannon 2 1/3 1/2 2/3 > build/point.itc
python3 -I -B python/generate.py cover 3 3 5 6 > build/pairs.itc
build/verify build/point.itc
build/verify build/pairs.itc
```

The generator accepts two to four variables and permits repeated masks.
It checks the certificate before writing it. See the
[format and verification protocol](docs/verification.md) for the exact
grammar, limits and test procedures.

## Scope and record inventory

Each row counts one theorem family. Each record is counted once under its
primary purpose. The suite uses 16 serialized record kinds. Conic identities
are checked coefficient by coefficient. Finite witnesses certify the
specified inputs. The linked notes explain the general mathematical
arguments, including the copy construction and the tensor-power bound.

| Family | Records | What is checked |
| --- | ---: | --- |
| [Elemental Shannon inequalities](docs/cones.md) | 9 | A rational point, two negative controls and six binary linear images including Hamming and MDS codes |
| [Chain rule](docs/cones.md#covers-and-projections) | 3 | Telescoping coefficients and the zero conic sum |
| Subadditivity | 3 | Bipartition certificates |
| Han | 3 | Normalized single-deletion sums |
| Shearer | 5 | Regular covers, multiplicities and nonnegative weights |
| Loomis–Whitney | 3 | Projection forms and equality for independent bits |
| [Zhang–Yeung](docs/cones.md#zhangyeung-and-the-four-variable-gap) | 2 | Copy proof and Vámos separation |
| [Ingleton](docs/cones.md#the-scope-of-ingletons-inequality) | 2 | Intersection proof and nonlinear violation |
| [Kraft–McMillan](docs/coding.md) | 5 | Three prefix trees and two impossibility proofs |
| [Huffman](docs/coding.md#huffman-optimality-and-redundancy) | 4 | Optimal sibling traces, exact gaps of 0 and 1/6 bit, and two positive intervals |
| Ahlswede–Daykin | 2 | All local hypotheses and both totals on Boolean lattices |
| [Fano](docs/channels.md#fano-and-pinsker-witnesses) | 3 | Two equality cases and one strict comparison by integer powers |
| Pinsker | 4 | KL products, rational logarithm bounds and the base-two constant |
| [Data processing](docs/channels.md#two-consecutive-data-processing-steps) | 2 | Exact losses of total variation, chi-square and squared Hellinger over two transitions |
| [Zero-error sandwich](docs/graphs.md) | 4 | Independent sets and clique partitions for two cycles and two complete bipartite graphs |
| [Pentagon capacity](docs/graphs.md#two-lovász-bounds) | 3 | Strong product words, exact dual and rational outer dual |
| [Discrete memoryless channel capacity](docs/channels.md#finite-channel-duality) | 5 | BSC, BEC, noiseless binary and two Z-channels |

A rational probability law can have irrational entropy. The verifiers use
exact products, rational enclosures, or uniform-fiber counts, according
to the claim. In particular, the Z-channel with crossover $1/3$ has a
verified capacity interval of width $1/12884901888$ bit. C rejects any
out-of-range arithmetic intermediate. Python can handle larger
intermediates. Floating point appears only in [the isolated example](demo/binary64.py)
where the Kraft sum $1+2^{-54}$ rounds to one.

## Validation

The reference run killed **227 of 227** defined mutants, including 195
input corruptions and 16 source changes per language, with zero sanitizer
errors. The separate cover test verified all 901 simple regular covers
on two through four points. A second logarithm series checked 1,538
base-two and 102 natural-log enclosures.

On Linux with Python 3.14.8 and GCC 16.2.1, the full process timings
after one warmup were as follows. Peak RSS includes launch overhead.

| Program | Three wall times in ns | Median in ns | Peak RSS in KiB |
| --- | --- | ---: | ---: |
| Python isolated | 84827007, 129230722, 91308953 | 91308953 | 18460 |
| C11 optimized | 1159393, 1999590, 1704682 | 1704682 | 17160 |

The median ratio was **53.56×** on this host. The
[benchmark method](docs/verification.md#benchmark-method) includes parsing,
startup and hashing. The largest observed child RSS during regeneration
and six-mode verification was 25,208 KiB, below the 250 MiB limit.

## License and novelty

[MIT](LICENSE) · Foundation-0 Contributors · 2026

`WEIGHTS=0`

Law-4 novelty tag — N0 mathematics, N1 engineering candidate for independent cross-language exact certification.
