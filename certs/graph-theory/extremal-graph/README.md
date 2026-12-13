# Extremal graph certificates

In `Foundation-0/extremal-graph-certs`, two independent verifiers check the same [165-record certificate](certs/extremal.txt).
The Python verifier uses integers and rational arithmetic from the standard
library. The C11 verifier includes its own decimal reader, checked signed
128-bit arithmetic, rational operations and SHA-256 implementation. Neither
verifier runs the other.

## Run the checks

From the repository root on Linux, use Python 3 with `int.bit_count`, GNU Make
and a C11 compiler with `__int128` and checked arithmetic builtins. The audit
also uses AddressSanitizer and UndefinedBehaviorSanitizer. No packages,
network access or downloaded data are needed.

```sh
python3 -I -B python/verify.py certs/extremal.txt
make
build/verify certs/extremal.txt
```

On success each program prints just the SHA-256 of the verified bytes and
a newline. The expected output is

```text
9466aba925a9aba9ad18157ed3437fa7272f48fe78aeca775e2c71da7d1549f6
```

| Command | Coverage |
| --- | --- |
| `make check` | Byte-exact regeneration, four Python modes, both C builds, 77 boundary tests and 1,099 small graphs |
| `make audit` | 181 record mutations, 26 malformed inputs and 17 source mutations in each language |
| `make checksums` | Verify the tracked files against `SHA256SUMS` |
| `make test` | Run all three checks above |
| `make bench` | Measure full-process wall time and peak resident memory |
| `make regenerate` | Replace the corpus with the deterministic Python output |

## What the certificates establish

### Ramsey numbers

| Number | Avoiding red graph | Red subsets checked | Blue subsets checked | Upper bound |
| --- | --- | ---: | ---: | --- |
| R(3,3) = 6 | 5-cycle | 10 | 10 | 3 + 3 |
| R(3,4) = 9 | C₈(1,4) | 56 | 70 | 4 + 6 − 1 |
| R(3,5) = 14 | C₁₃(1,5) | 286 | 1,287 | 5 + 9 |
| R(4,4) = 18 | Paley-17 | 2,380 | 2,380 | 9 + 9 |

Blue edges are the complementary pairs. All eight forbidden-clique counts
are zero. The upper bounds use the Erdős–Szekeres recurrence. At order
nine, avoidance would force red degree three at each vertex, an
impossible degree sum of 27. The degree-four graph on 13 vertices uses
differences ±1 and ±5. The Paley graph of order 13 has degree six and
contains triangles.

Multiplication by three modulo 17 exchanges the colours. Every one of
the 136 single-pair recolourings creates three forbidden cliques, and
every one of the 131,072 extensions by one vertex creates at least one.
Four antipodal flips on eight vertices preserve avoidance.
[Ramsey proofs and finite Turán certificates](docs/ramsey.md) give the
witnesses, induction and record layouts.

### Flag squares and finite bounds

The [certificates](docs/flags.md) use Razborov’s flag algebra with
independent uniform vertex draws with replacement. Write $e=2|E|/n^2$, $t=6\#K_3/n^3$ and $k=24\#K_4/n^4$.
These densities give exact finite identities and agree with the usual
distinct-vertex densities in the limit. Four rational Gram matrices are
checked by $LDL^\top$ and reconstruction. Both implementations enumerate
the four triple types and eleven quadruple types and require zero residual
on every coordinate.

* The **Mantel** certificate uses $1/2-e+t$. Replacing $t$ by $t/2$
  gives $-1/18$ on three equal parts, so that proposed inequality fails.
* In **Goodman’s inequality**, $t-e(2e-1)$ equals twice the variance of normalized degree
  plus one third of the one-edge triple probability. Equal multipartite
  graphs give equality, including every balanced complete bipartite graph.
  The bound need not be sharp at intervening densities.
* In the **Turán** proof, a vertex square, an edge-rooted square and nonnegative slacks
  sum to $2/3-e+3k/2$. For arbitrary $r$, clique degree averaging and
  deletion give the exact finite $K_{r+1}$-free edge bound. All 40 balanced
  examples with $6\le n\le15$ and $2\le r\le5$ pass exhaustive clique tests.
  Every one of the 561 missing-edge insertions creates a forbidden clique.

### Moore, strongly regular and friendship graphs

The [matrix certificates](docs/srg.md) verify the cycle, Petersen,
Hoffman–Singleton, Clebsch and Schläfli graphs. The order-50 graph uses five
pentagons and five pentagrams and has 175 edges. All 2,500 entries obey $A^2+A-6I=J$. The cubic and four
traces give the spectrum $7^1,2^{28},(-3)^{21}$, and an explicit pentagon
certifies girth five. Adding edge 0–2 creates a triangle. Deleting 0–1
also breaks the matrix identity, though a deletion cannot create a cycle.

The Moore trace equation has numerator $d(d-2)$. Its divisibility
obstruction leaves $2,3,7,57$ for diameter two. The degree-57 record
checks spectral feasibility only. In the regular case of the
Erdős–Rényi–Sós friendship theorem the nonprincipal roots are $\pm\sqrt{d-1}$. Their trace condition forces $d-1$ to divide
one, leaving just the triangle in the regular case. A commutation
argument yields a universal vertex in the nonregular case.

## Scope and reproducibility

These are fixed certificates. The checkers recompute designated examples,
identities and proof steps, and reject other encodings, even alternative
valid witnesses. The linked proofs supply the general mathematical
arguments, including why the finite algebraic checks suffice. The
[verification notes](docs/verification.md) describe the trust boundary,
mutation criteria and measurement protocol.

MIT license. `WEIGHTS=0`.

Law-4 novelty tag — N0 mathematics, N1 engineering candidate for independent cross-language exact certification.
