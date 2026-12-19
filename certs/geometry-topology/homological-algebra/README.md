# Homological algebra certificates

Compute exact homology and check the matrices behind each answer. The proof
bank includes integral torsion, a simplicial retraction, cup products, and
persistence over $\mathbb F_2$ and $\mathbb Q$. Python uses integers and
`fractions.Fraction`. Independent C11 routines check integer products and
verify and reduce packed binary boundaries.

## Run locally

Use Linux, Python 3.10 or later, a C11 compiler, Make and `sha256sum`.
The suite runs offline with the standard library. The Makefile sets
`OMP_NUM_THREADS=1` and `WEIGHTS=0`.

```sh
make verify      # compile the shared library and verify the checked-in bank
make check       # check file hashes, proofs and tests in three Python modes
make parity      # run each Python file separately and compare standard output
make bench       # print timing and memory measurements as JSON
```

`make generate` rewrites [the 47 records](data/certificates.jsonl)
deterministically. `python3 -I -B verify.py --file copy.jsonl` checks another
copy after the library is built. Each line has a unique `id`, fixed `input`
and a `proof`. The verifier binds inputs to the catalog and checks referenced
proofs first. It accepts alternate valid witnesses. The regeneration test
also checks that the bundled witnesses match the current producers.

## Integral results

Betti numbers start in degree zero. All torsion in this table lies in
degree one. Here $m$ ranges over 3, 5 and 6, and $N$ ranges over
$2^{55}, 2^{80}, 2^{120}$.

| Complex | Betti numbers | Torsion factors | Euler characteristic |
| --- | --- | --- | ---: |
| Tetrahedral sphere | (1, 0, 1) | none | 2 |
| Triangulated torus | (1, 2, 1) | none | 0 |
| Sphere wedged with two circles | (1, 2, 1) | none | 0 |
| Real projective plane | (1, 0, 0) | 2 | 1 |
| Klein bottle | (1, 1, 0) | 2 | 0 |
| Dunce hat | (1, 0, 0) | none | 1 |
| Connected sum of three projective planes | (1, 2, 0) | 2 | −1 |
| Projective plane disjoint from a circle | (2, 1, 0) | 2 | 1 |
| Moore space $M(\mathbb Z/m,1)$ | (1, 0, 0) | $m$ | 1 |
| Lens space $L(m,1)$ | (1, 0, 0, 1) | $m$ | 0 |
| Attaching degrees 4 and 6 | (1, 0, 0) | 2, 12 | 1 |
| Large two-face boundaries | (1, 0, 0) | $2,N$ | 1 |

For example, the two-cell attaching word $aba^{-1}b$ gives the Klein bottle.

```python
from src import integral

ranks, differentials = integral.cellular(2, [[1, 2, -1, 2]])
proof = integral.certify(ranks, differentials)
integral.verify(ranks, differentials, proof)
print(proof["betti"], proof["torsion"][1])  # [1, 1, 0] [2]
```

[Integral chains](src/integral.py) use row-major matrices ordered
$d_1,d_2,\ldots$ with columns indexed by source cells. For each $A=d_k$,
the checker verifies $d_{k-1}d_k=0$ where defined, $UAV=D$,
$UU^{-1}=I$ and $VV^{-1}=I$ over the integers. The inverse identities
force both determinants to be units. The stored diagonal omits trailing
zeros and its positive entries form a divisibility chain.

The quotient $C_k/\operatorname{im}d_{k+1}$ maps onto the free group
$\operatorname{im}d_k$ with kernel $H_k$. Thus $H_k$ inherits the quotient's
torsion and has free rank
$\operatorname{rank} C_k-\operatorname{rank}d_k-\operatorname{rank}d_{k+1}$.
The verifier compares the alternating sums of chain ranks and free ranks.
[A second implementation](csrc/product.c) checks the integer matrix
identities with signed base-$2^{32}$ arithmetic.

**Changing coefficients.** For every even Smith factor the proof supplies
$z,c$ with $dc=2z$ and checks that $[z]$ has order two in Smith coordinates.
For the projective plane, $H_1(\mathbb Z)=\mathbb Z/2$. Its tensor product
with $\mathbb F_2$ accounts for the degree-one Betti number rising from zero
over $\mathbb Q$ to one over $\mathbb F_2$. The Tor term from that same
$H_1$ contributes in **degree two**, represented by $c\bmod 2$. Direct
binary ranks confirm the resulting Betti numbers $(1,1,1)$.

## Chain maps and cup products

[The geometric checks](src/geometry.py) fold a filled triangle attached to
one edge of a circle onto that edge. They verify the chain maps $i,p$,
$pi=1$ and $1-ip=ds+sd$ in every degree. On the dunce hat the word
$aaa^{-1}$ gives $d_2=[1]$. A separate homotopy contracts the reduced chains.
These checks establish algebraic identities. Deciding topological
contractibility or the existence of a simplicial collapse is outside their scope.

The torus and the wedge have identical Betti numbers. For ordered
triangles the Alexander–Whitney cochain takes the value
$a([u,v])b([v,w])$ on $[u,v,w]$. The certificates give integral cycles,
dual cocycles, a fundamental cycle and lattice bases, so the pairings
cover all degree-one classes. Evaluating on the fundamental cycle gives

| Space | Integral pairing | Pairing modulo two |
| --- | --- | --- |
| Torus | `[[0,1],[-1,0]]` | `[[0,1],[1,0]]` |
| Wedge | `[[0,0],[0,0]]` | `[[0,0],[0,0]]` |

## Persistence and stability

[The sparse reducer](src/persistence.py) accepts ordered `Cell` objects
with exact times and signed, labelled faces. The verifier checks grading,
face order, $d^2=0$, the unit upper triangular basis $V$, $R=dV$ and unique
pivots. A column is a sorted list of `[row, "coefficient"]` entries.
`low` is the largest occupied row or −1. Bars store degree, birth index,
death index and both times, using zero-based indices and `null` for infinity.
Equal-time pairs remain in the record.

Both fields give the following positive-length degree-one intervals.

| Filtration | Original | Perturbed | Bottleneck distance | Sup norm |
| --- | --- | --- | ---: | ---: |
| Full Vietoris–Rips complex of four points in the ℓ¹ plane | [1, 2) | [9/8, 2) | 1/8 | 1/8 |
| Cubical lower stars on a 3 × 3 vertex grid | [1, 4) | [9/8, 31/8) | 1/8 | 1/8 |

[Stability witnesses](src/stability.py) compare the same labelled complex
under two filtrations. The matching respects degrees, pairs essential bars
with essential bars and permits finite intervals to match the diagonal at
half their length. A set of rows with too few neighbors at strictly smaller
cost proves optimality by Hall's condition. The verifier also checks the
distance against the largest change of a cell time.

**A binary64 obstruction.** Take two loops and two faces with
$d_2=((N,N),(N,N+2))$ in row notation. The determinant is $2N$.
After conversion to binary64, $N+2$ rounds to $N$ in all three cases.
[The two-by-two singular-value formula and Givens QR](src/contrasts.py)
both give numerical rank one at a cutoff of twice machine epsilon times
the largest singular value. This produces spurious free classes in degrees
one and two. Exact rational reduction leaves a second pivot of −2 and
pairs cells $(2,3)$ and $(1,4)$. Binary64 loses the latter pair.
The integral proof recovers both torsion factors. Even an accurate field
rank alone cannot determine integer torsion.

## Native reductions and benchmarks

The [C11 interface](csrc/reduce.h) stores each column in 64-bit words.
Reduction visits dimensions in descending order and clears known births.
Within a dimension it preserves filtration order. The scalar loop is always
available. On supported x86 builds runtime feature checks enable AVX2 and
AVX-512F. An independent C pass checks a supplied binary $V,R$ and pivots.

One single-thread run gave these medians of three reductions in milliseconds.
The end-to-end native times include packing, validation, allocation, clearing
and conversion back to Python integers. The Python baseline starts with
integer columns. Input construction and barcode comparison are outside the
timed region. Peak benchmark RSS was 42.94 MiB.

| Input | Cells | Finite pairs | Essential | Python | Scalar | AVX2 | AVX-512F |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Dense attaching maps | 6,145 | 3,070 | 5 | 318.13 | 67.76 | 51.75 | 47.95 |
| Cubical grid | 6,561 | 3,280 | 1 | 3.52 | 13.00 | 13.12 | 12.33 |

On dense input AVX-512F ran 6.64× as fast as Python and 1.41× as fast
as scalar C. On the sparse grid Python finished first. Converting dense
buffers dominated the native time there. `make bench` also reports timings
for prepacked input. Results depend on the machine.

The native binary limit is 32,768 cells, or 128 MiB per dense matrix.
The C integer checker limits each matrix dimension to 512, each magnitude
to 16,384 bits, packed input to 32 MiB per product and the estimated limb
multiplications to $2^{28}$. Python Smith reduction can incur large
intermediate coefficients. Full Rips construction is exponential in the
number of points. The rational reducer targets small exact examples.

## Verification coverage

The bank contains 18 integral, four geometric, 18 persistence, four
stability and three floating-point contrast records. The 68 tests include

- independent determinantal divisors for 729 small matrices and direct row
  elimination for 6,216 inclusion ranks across all filtration prefixes
- zero differing reduced bits, pivots and interval indices across the
  Python integer oracle and each available C path, with clearing on and off
- 132 [executable mutations](tests/test_mutations.py) killed, covering 79
  producer changes, 37 checker changes and 16 weakened guards
- 640 distinct [corrupt proofs](tests/test_bank.py) rejected, plus explicit
  nonzero boundary squares, determinant-two forgeries, false homotopies and
  duplicate pivots

The three modes use `python3 -I -B`, `python3 -I -O -B` and
`python3 -I -B -W error`. Timing and memory diagnostics go to standard
error during parity checks. `SHA256SUMS` covers every tracked file except
itself. After staging intentional edits, run `make hashes` and stage the
updated manifest.

[MIT license](LICENSE)
