# Combinatorial design certificates

Replay 43 certificates for Hadamard and conference matrices, block designs, finite planes and strongly regular graphs. Each record carries a concrete witness or an arithmetic reason for nonexistence. The Python verifier uses integers, rational numbers and integer square roots. Independent C11 kernels check matrix identities and apply three Paley transforms.

## Run the checks

The exact verifier needs Python 3.10 or newer and the standard library. The full suite also needs a C11 compiler, Make and the usual Linux command-line tools. No packages, downloads or generated tables are required.

```sh
python3 -I -B certify.py
make check
make bench
```

- `make verify` builds the native libraries, checks the catalog and prints the binary64 comparison.
- `make check` checks the manifest and runs the verifier and tests under `-I -B`, `-I -O -B` and `-I -B -W error`. Their reports must match byte for byte.
- `make data` regenerates [the catalog](data/certificates.jsonl). To check a separate copy, run `python3 -I -B certify.py --input candidate.jsonl`.
- `make clean` removes build products. After staging intentional changes, `make manifest` hashes every tracked file except the manifest itself.

Each JSON line has a unique name and a kind. The verifier checks the supplied evidence, the named construction and the order and completeness of the catalog. It rejects duplicate keys, extra fields, non-integer numeric tokens and boolean substitutions. Points and vertices start at zero. General checks for relabelled inputs are available as `check_matrix`, `check_design` and `check_srg` in [src](src).

## Orthogonal sign matrices

The verifier checks the alphabet and every entry of $H^T H = nI$. Fraction-free Bareiss elimination with row pivoting computes the signed determinant, checking every division. All ten examples attain the bound $|\det H| = n^{n/2}$.

| Order | Construction | Absolute determinant |
|---:|---|---:|
| 4 | Sylvester | 16 |
| 8 | Sylvester | 4,096 |
| 12 | Paley I and II | 2,985,984 |
| 16 | Sylvester | 4,294,967,296 |
| 20 | Paley I | 10,240,000,000,000 |
| 24 | Paley I | 36,520,347,436,056,576 |
| 28 | Paley I and II | 182,059,119,829,942,534,144 |
| 36 | Paley II | 10,314,424,798,490,535,546,171,949,056 |

Conference matrices have a zero diagonal, signed off-diagonal entries and $C^T C=(n-1)I$. The symmetric orders are 6, 10, 14 and 18. The skew orders are 12, 20, 24 and 28. Quadratic characters over fields of orders 9 and 27 use polynomial arithmetic modulo $T^2+1$ and $T^3-T-1$ over the field of three elements.

For Paley I, $H=I+C$ with skew $C$. For Paley II, let $P=C+I$ and $Q=C-I$ with symmetric $C$. The two block rows are $[P,Q]$ and $[Q,-P]$.

**Divisibility.** Normalize the first Hadamard row to all pluses. For $n>2$ the next two rows each have $n/2$ pluses. If they share $a$ pluses, they share $a$ minuses too. Their inner product is $4a-n$. This excludes Hadamard orders 6 and 10 and, via $I+C$, skew conference orders 6, 10, 14 and 18.

**Roundoff.** Neither large example overflows binary64. The order-28 bound has 40 significant binary digits and converts exactly. The order-36 bound has 58. The diagnostic reports the computed magnitude minus the exact integer, separating conversion from Gaussian elimination with partial pivoting. Floating point plays no part in certification.

| Matrix | Direct conversion error | Elimination error |
|---|---:|---:|
| Paley I, 28 | 0 | −196,608 |
| Paley II, 28 | 0 | −163,840 |
| Paley II, 36 | +1,030,792,151,040 | −7,765,300,871,168 |

## Designs and finite planes

For the point-by-block matrix $N$, the checks cover block sizes, both counting equations, Fisher's inequality $b\ge v$ and every entry of $NN^T=(r-\lambda_2)I+\lambda_2 J$. Here $J$ is the all-ones matrix.

| Design | Points $v$ | Blocks $b$ | Replication $r$ | Block size $k$ | $\lambda_2$ |
|---|---:|---:|---:|---:|---:|
| Fano plane PG(2,2), S(2,3,7) | 7 | 7 | 3 | 3 | 1 |
| AG(2,3), S(2,3,9) | 9 | 12 | 4 | 3 | 1 |
| PG(2,3) | 13 | 13 | 4 | 4 | 1 |
| PG(2,4) | 21 | 21 | 5 | 5 | 1 |
| PG(2,5) | 31 | 31 | 6 | 6 | 1 |
| Fano complements | 7 | 7 | 4 | 4 | 2 |
| Cyclic biplane | 11 | 11 | 5 | 5 | 2 |
| S(3,4,8) | 8 | 14 | 7 | 4 | 3 |

The quadruple system consists of the four-element subsets with XOR zero. Every one of the 56 triples occurs once. A test changes the blocks while preserving every pair count and checks that the triple test catches it.

**Fisher obstruction.** The proposed parameters $(16,8,3,6,1)$ pass both counting equations. The required Gram matrix has determinant 589,824, so its rank would be 16. An incidence matrix with eight columns cannot have that rank.

**Bruck–Ryser–Chowla obstruction.** For orders congruent to 1 or 2 modulo 4, the [projective-plane theorem](https://doi.org/10.4153/CJM-1949-009-2) supplies a necessary sum-of-two-squares condition. The code checks its hypotheses and the arithmetic witness. It takes the theorem as a premise.

| Order $n$ | Squarefree part | Prime $p$ | Exponent in $n$ | Squares modulo $p$ |
|---:|---:|---:|---:|---|
| 6 | 6 | 3 | 1 | 0, 1 |
| 14 | 14 | 7 | 1 | 0, 1, 2, 4 |

Since $-1$ is a nonsquare, $p$ dividing $x^2+y^2$ forces both coordinates to be multiples of $p$. Repeating shows that a nonzero sum of two squares has even valuation at $p$. But $nz^2$ has odd valuation for $z\ne0$. Thus $x^2+y^2=nz^2$ has only the zero solution in each case.

## Strongly regular graphs

Each adjacency matrix is simple, symmetric and regular. The verifier checks $A^2=(k-\mu)I+(\lambda-\mu)A+\mu J$. On the subspace perpendicular to the constant vector, the resulting quadratic gives the restricted eigenvalues. Their multiplicities follow from the dimension and zero trace. Exponents in the table are multiplicities.

| Graph | $(v,k,\lambda,\mu)$ | Spectrum |
|---|---|---|
| Petersen | (10,3,0,1) | $3^1, 1^5, (-2)^4$ |
| Paley-13 | (13,6,2,3) | $6^1$, both $(-1\pm\sqrt{13})/2$ with multiplicity 6 |
| Clebsch | (16,5,0,2) | $5^1, 1^{10}, (-3)^5$ |
| Shrikhande | (16,6,2,2) | $6^1, 2^6, (-2)^9$ |
| 4 × 4 rook | (16,6,2,2) | $6^1, 2^6, (-2)^9$ |

The last two graphs are isospectral. At **every vertex**, the induced neighborhood is 2-regular. Counting its connected components gives one 6-cycle in Shrikhande and two disjoint triangles in the rook graph. An isomorphism must preserve these components.

Both obstruction records pass $k(k-\lambda-1)=\mu(v-k-1)$. For $(21,8,1,4)$, the multiplicities would be $72/5$ and $28/5$. For $(28,9,0,4)$ they are 21 and 6, but the entrywise square of the projector onto the $-5$ eigenspace has eigenvalue $-1/63$ there. This violates positive semidefiniteness. The stored `krein` values are the two projector-square eigenvalues, equal to the corresponding [Krein parameters](https://aeb.win.tue.nl/2WF02/spectra.pdf) divided by $v$. These tests give necessary conditions. Passing them alone cannot certify existence.

## Native checks and timings

[The C API](csrc/kernels.h) uses row-major signed 64-bit buffers. Matrix dimensions are at most 128. The Gram kernels validate the input alphabet before multiplying. The transform constructs its Paley signs independently and checks $|x_i|\le\lfloor(2^{63}-1)/n\rfloor$ before writing any output. This bounds every partial sum. Python handles determinants, triple coverage and spectral and nonexistence proofs.

On supported x86 builds, runtime feature checks guard each SIMD path. Other builds use scalar C. The tests also compile and exercise a scalar-only library. Each available path matched Python on 31 matrices and 275 vectors, with zero differing bits across 15,204 signed outputs per path.

One single-thread x86-64 Linux run with Python 3.14.8 and `-O3 -std=c11 -Wall -Wextra -Werror -pedantic` gave the following medians in nanoseconds per vector or matrix. Peak benchmark RSS was 17,064 KiB. The last two columns compare AVX-512F with each baseline.

| Operation | Python | Scalar C | AVX2 | AVX-512F | vs Python | vs scalar |
|---|---:|---:|---:|---:|---:|---:|
| Paley-12 Hx | 13,318.4 | 98.4 | 28.3 | 21.7 | 612.38× | 4.52× |
| Paley-20 Hx | 29,843.0 | 247.9 | 47.6 | 45.5 | 655.64× | 5.45× |
| Paley-24 Hx | 43,910.9 | 376.7 | 66.1 | 51.1 | 859.94× | 7.38× |
| Hadamard-36 Gram | 2,669,393.2 | 16,503.5 | 5,715.8 | 5,808.8 | 459.54× | 2.84× |
| Conference-18 Gram | 416,905.8 | 1,993.7 | 1,327.9 | 1,257.5 | 331.53× | 1.59× |
| PG(2,5) Gram | 1,826,826.5 | 10,131.3 | 3,941.8 | 3,631.3 | 503.08× | 2.79× |
| Shrikhande square | 314,611.6 | 1,645.9 | 812.2 | 819.0 | 384.16× | 2.01× |

[The benchmark](benchmark.py) warms each kernel, then takes seven samples. Transforms use batches of 256 vectors. C matrix calls repeat 512 times per batch. Timing includes the native validation and call overhead, with buffer preparation and output comparison outside the timer. Python computes full products. C checks one triangle and mirrors it. Speedups describe these implementations and vary with hardware and load.

## Adversarial tests

The suite runs 43 unit tests. [Mutation testing](tests/mutate.py) changes one arithmetic or comparison operator at a time in the Python verification routines and runs the unchanged domain tests. All 183 selected mutants failed. [Record testing](tests/corrupt.py) separately rejected 1,018 distinct corruptions, including 735 that passed structural parsing. These counts describe the checked cases and give no guarantee against every possible fault.

[MIT license](LICENSE)
