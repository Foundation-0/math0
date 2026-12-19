# Verification notes

## Inputs and encoding

[The proof file](data/proof.txt) contains 204 ASCII lines with one space between tokens, a final LF and no trailing data. Integers have canonical decimal spelling. Coefficients include the leading term and start at degree zero. The size cap is 16,384 bytes.

The immutable input in each implementation consists of the 19 named problems and 55 witness primes counted with repetitions across problems. Every polynomial, prime and required row position is fixed independently of the submitted bytes. A different valid choice of primes would require a new certificate version.

| Record | Interpretation |
|---|---|
| GALOIS | Format version 1 |
| POLY | Identifier, degree, coefficients |
| DISC | Signed discriminant, floor square root of its absolute value, square indicator for the signed integer |
| MOD | Prime followed by a factor list. Factors are monic and sorted by degree then coefficient vector |
| RES3, ZFACT | Quartic resolvent coefficients, then integral factor list with linear factors in increasing root order |
| BLOCK | Squared block character generator, or zero when the resolvent lacks a unique rational root |
| CAYLEY, ROOTS | Sextic coefficients, then number and increasing list of rational roots |
| REAL11 | Coefficients of the cleared real cyclotomic substitution |
| RADICAL | Radicand, radical degree, cyclotomic degree, compositum degree |
| GROUP | Transitive group and solvability indicator |
| WANTZEL | Construction identifier, degree, odd part of degree |
| PHI | Order, degree, cyclotomic coefficients |
| PERIOD | Terms per period, degree, minimal polynomial coefficients |
| SPLIT | Child size $t$, parent index $j$, sibling product coordinates |
| END | Last line, no other fields |

A factor list is a count followed by a degree and exactly degree plus one coefficients per factor. In a modular product the original leading coefficient multiplies the listed monic factors. A sibling product with $m=8/t$ parents uses the basis $1,P_{2t,0},\ldots,P_{2t,m-2}$, eliminating the last period with the relation that their sum is $-1$. With one parent the basis is just $1$.

## Independent computations

Python generates the unique expected rows by exact arithmetic and compares each complete row. C parses and checks the proof in order. It compiles from one translation unit with local source includes. It never calls Python or loads a reference proof. Only bounded modular factor counts, degrees and residues from the file enter its arithmetic.

| Quantity | Python | C |
|---|---|---|
| Sylvester determinant | Fraction-free elimination with row swaps | Signed minor expansion on column subsets |
| Quartic irreducibility | Square tests at all rational resolvent roots | Enumerate constant-term divisors and eliminate the linear coefficient |
| Finite factors | Split Frobenius gcd blocks by exhaustive trial, check products and Rabin conditions | Read factors, test Rabin, recompute degree blocks, compare products |
| Cayley sextic | Orbit moments and Newton identities over integers | Split primes and Chinese remaindering with a coefficient bound |
| Sextic separation | Nonzero integer discriminant | Coprime to the derivative modulo 7 |
| Period polynomials | Newton sums in the basis $1,z,\ldots,z^{15}$ | Multiply conjugate linear factors in the basis $z,\ldots,z^{16}$ |
| Cyclotomics | Divide by the product of proper factors, compute Möbius values recursively | Divide successively, compute Möbius values by prime factorisation |

For the quintic moments, expand the $2k$-th power of the edge difference, with $1\le k\le6$. Sort monomial exponents before summing over the 120 bijections with the roots. The sum on injective tuples is the unrestricted last power sum times the preceding injective sum, less the disjoint cases in which the last index repeats a preceding index. This reduces all terms to ordinary power sums of order at most 24. Divide by 20 to get each power sum of the six classes. Both divisions in this procedure and the Newton divisions must be exact.

C searches for primes below 100,000 at which the quintic divides $X^p-X$, and evaluates the six products after explicitly finding all five roots. Each class has a unique ordering with the first two labels fixed to 0 and 1. The positive integer $R\le3$ satisfying $R^5>\sum_{i<5}|a_i|R^i$ bounds every root in modulus, so $|\theta|<B=100R^4$. Each sextic coefficient has magnitude at most $(1+B)^6$. Reconstruction stops when the modulus exceeds twice that bound. Monicity and the same root bound make the subsequent integer root scan exhaustive.

## Arithmetic boundaries

The C code uses signed 128-bit integers for characteristic-zero arithmetic. The final CRT modulus is bounded by $2\cdot8101^6\cdot10^5$, and Horner prefixes for the sextic by $(2\cdot8100)^6$ via the binomial coefficient bounds. The largest Sylvester minor is bounded by $9!\,300^9$. All fit. Modular CRT products use 64-bit temporaries. Small witness primes are at most 251. The degree-30 cyclotomic checks have total divisor degree at most 72, with at most eight binomial factors. The period computations involve at most 16 periods with at most eight terms each. Intermediate coefficients are bounded by counting the products in the conjugate expansion. Input bytes cannot increase these bounds.

## What the tests measure

The permutation tests grow all subgroups from the identity by adjoining coset representatives. They recover 6, 30 and 156 subgroups in degrees 3, 4 and 5, respectively, and test all 31 transitive actions. They also check simplicity of $A_5$ by comparing cosets of every candidate normal subgroup. C independently closes commutators inside its quintic permutation groups. The finite-field tests build all 420 monic polynomials in degrees 2 through 5 over the fields of orders 2 and 3 by multiplication and compare factorisations on all 270 squarefree inputs.

The mutation suite runs in isolated Python with bytecode writing disabled, again with optimisation and again with warnings as errors. The C modes use level-three optimisation and combined address and undefined-behaviour instrumentation.

* **6,983 distinct malformed proofs** exercise every token substitution, single-token and row omissions, duplicates, noncanonical spellings on valid and already invalid inputs, reordered factors, reducible factors preserving products, false group assignments and framing errors. Repeated byte strings are counted once. The suite compares counts and a digest of the ordered corpus across modes.
* **204 verifier mutants** remove one row's value comparison at a time. The harness edits temporary source copies and selects one deletion per three probes. Python bypasses the selected row equality. C bypasses expected-token comparison on that row while retaining its structural and modular checks. For a modular row the test alters the pinned prime. Each unmodified verifier must accept the original and reject both the targeted corruption and a neighbouring corruption. Each mutant must now accept the targeted corruption alone in addition to the original. A crash, missing verdict or sanitizer diagnostic fails the run.

These are all row positions in this format. The mutation score covers those deletions and the declared evidence corpus. It makes no claim of exhaustively mutating every arithmetic expression or internal consistency check.

Three isolated rebuilds compare the transcript and digests of all build outputs, including both verifier binaries, the instrumented copies, the regenerated proof and the mutation reports. Peak RSS is the Linux child-process high-water mark across the builds, including compilation. The replay digest excludes timing and memory measurements.
