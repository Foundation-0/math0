# matroid-certs

Two independent exact verifiers for small matroids, graph polynomials
and bar frameworks. Python uses integers and rational arithmetic. The
standalone C11 program uses integer arithmetic with `__int128`. Both
construct the same [183-record catalogue](examples/catalogue.txt)
without reading a reference file. Both can also check new instances.

**One rank change, three different outcomes.** Relax a single
circuit-hyperplane in each of Fano, Pappus and Vámos. The change to each Tutte
polynomial is $x+y-xy$. Fano switches characteristics. Pappus loses
every commutative field. Vámos gains a rational representation.
[Why the outcomes differ](WHY_ANALYSIS.md) explains the information
that the common polynomial difference leaves out.

## Run locally

Use Python 3.11 or later and a C11 compiler with signed 128-bit integer
support. The programs require only their standard libraries. The complete
test target uses Linux, Make, `sha256sum` and compiler support for address
and undefined-behavior sanitizers. No downloads are needed.

~~~sh
python3 -I -B cert.py > catalogue.txt
make
build/matroid_cert verify < catalogue.txt
build/matroid_cert | python3 -I -B cert.py verify
make check
make bench
~~~

To compile directly, run

~~~sh
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/matroid_cert.c -o matroid_cert
~~~

The default mode writes the complete catalogue. `verify` checks that
specific stream. Use `check` for other rank tables, matrix witnesses,
minors, signings, Tutte coefficients and double-banana placements.
For instance, the following row gives the eight subset ranks of a
triangle and a binary matrix with two rows.

~~~sh
printf '%s\n' 'matrix 3 0 1 1 2 1 2 2 2 2 2 1 0 1 0 1 1' | build/matroid_cert check
~~~

A zero status means that all claims passed. See [Formats and limits](docs/CHECKS.md)
for the grammar and negative tests. The pure Python package also
exposes functions from a source checkout.

~~~python
from matroid_certs import certify_axioms, column_ranks, dual, minor, polynomial

ranks = column_ranks(((1, 0, 1), (0, 1, 1)), 2)
print(certify_axioms(ranks))       # (3 bases, 1 circuit)
print(minor(ranks, contract=1))   # (0, 1, 1, 1)
print(dual(ranks))                # (0, 1, 1, 1, 1, 1, 1, 1)
print(polynomial(ranks))          # x^2 + x + y as an exponent-pair dictionary
~~~

## Results

### Rank and fields

The catalogue tests 18 labeled matroids and their dual axioms. Every
primal and dual undergoes rank, basis-exchange and circuit-elimination
checks. Every single deletion and contraction is compared with the dual
operation. Eight explicit minor witnesses recover $U_{2,4}$.

For the grid of 18 examples and five fields there are **57 positive
cases**, with **18,360** column-rank comparisons per implementation.
Each positive case includes every subset. The 33 exclusions use
projective line size, forced incidence, characteristic or Ingleton.
See [Representations and proofs](docs/REPRESENTATIONS.md) for labels,
matrices and obstruction arguments.

| Matroids | Admitting fields within the grid |
|---|---|
| $U_{2,4}$ | $\mathbb F_3,\mathbb F_5,\mathbb F_7,\mathbb Q$ |
| $U_{2,5},U_{3,5}$ | $\mathbb F_5,\mathbb F_7,\mathbb Q$ |
| Fano and its dual | $\mathbb F_2$ |
| Non-Fano and its dual | $\mathbb F_3,\mathbb F_5,\mathbb F_7,\mathbb Q$ |
| Pappus | $\mathbb F_7,\mathbb Q$ |
| Graphic $K_3,K_4,K_5,K_{3,3}$, doubled-edge triangle, cographic $K_{3,3}$, $R_{10}$ | All five |
| Non-Pappus, Vámos, Fano $\oplus$ non-Fano | None |

The last three exclusions hold over **every commutative field**.
Vámos has rank four, 65 bases and five circuit-hyperplanes on eight
elements. Its Ingleton certificate is $2+2+4+4+4=16>15=3+3+3+3+3$.
A separate rational control changes only the rank of mask 15 and
checks another 256 subsets.

The signed matrices for $K_4,K_5,R_{10}$ pass Camion's condition on
159 Eulerian squares. All 83, 1,000 and 3,002 nonempty square minors
respectively lie in $\{-1,0,1\}$. Thus the signings certify regularity.

### Rigidity

The planar ranks for the triangle, $K_4$, $K_{3,3}$, triangular prism
and Desargues graph $G(10,3)$ are **3, 5, 9, 9 and 30**. The complete
$K_4$ has one redundant bar. The 30 bars of $G(10,3)$ are independent
but fall short of the 37 required for minimal rigidity.

In three dimensions the double banana passes all 247 induced counts
and has 18 bars on eight vertices. A nonzero minor and seven independent
polynomial motions pin its generic rank to **17**. Moving one bar
restores rank **18** at the same coordinates.
See [Rigidity witnesses](docs/RIGIDITY.md) for the upper and lower bounds.

### Tutte polynomials

Deletion–contraction and internal/external basis activities agree
coefficient by coefficient. The checks include duality, direct sums,
binary code weights, chromatic and flow polynomials, and direct counts
of trees and orientations. For $K_4,K_5,K_{3,3}$ the pairs
$(T(1,1),T(2,0))$ are $(16,24),(125,120),(81,230)$.

The plane Tait specialization and direct smoothing states give
$t+t^3-t^4$ for the chosen trefoil and $t^{-2}-t^{-1}+1-t+t^2$ for the
figure-eight. See [Tutte computations](docs/TUTTE.md) for the diagrams
and normalization.

## Reproduction and scope

`make check` runs three isolated replays using `python3 -I -B`,
`python3 -I -O -B` and `python3 -I -B -W error`, plus optimized and
sanitized C. It exercises **126 distinct algorithm omissions** and
**339 corrupted certificates** with positive controls, exhausts all
92 labeled matroids through four elements and 729 small integer matrices,
then checks `SHA256SUMS`. The two mutation counts describe separate
experiments. The [test design](docs/CHECKS.md) specifies exactly what
each measures.

The catalogue is finite. The general checker verifies supplied witnesses
within its documented bounds. It does not decide arbitrary field
representability, recognize knots or solve general spatial rigidity.
The mathematics is classical (N0). The implementation and reproducible
comparisons are engineering contributions (N1).

[MIT license](LICENSE)
