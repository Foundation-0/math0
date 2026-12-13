# Matroid greedy and intersection certificates

This repository verifies 335 certificates for 47 labeled matroids. It includes
a greedy proof for every rational weight order on each example, eight tight
two-matroid intersection bounds, and a three-matroid counterexample with
optimum 1 and bound 2.

Python reconstructs every instance with integers and exact fractions. A separate
C11 program checks the rank tables and intersection witnesses. Batched C kernels
compute binary linear and graphic ranks and maximum-weight bases.

## Reproduce the results

Use Python 3.10 or later, Make, a C11 compiler with address and undefined
behavior sanitizers, and `sha256sum`. The build targets Linux. The Python
verifier uses only the standard library and runs without a compiler.

```sh
python3 -I -B verify.py
make check
make bench
```

`make check` verifies the file manifest, rebuilds the certificates, runs the
independent C checker, executes the tests in three Python modes, then exercises
the native code under sanitizers and in a scalar-only build. The Makefile sets
`OMP_NUM_THREADS=1` and `WEIGHTS=0`. The kernels run on one thread.

To inspect a fresh copy or test a modified file, use

```sh
mkdir -p build
python3 -I -B verify.py --emit > build/copy.jsonl
python3 -I -B verify.py --check build/copy.jsonl
```

[The corpus](data/certificates.jsonl) has one canonical JSON object per line.
The verifier regenerates the expected records from [labeled inputs](src/matroid/corpus.py)
and compares bounded lines byte for byte, including order and the final newline.
Input files supply no executable code, dimensions or loop bounds. Even a
different valid optimum fails this fixed-corpus comparison. The mathematical
checks take place during regeneration and in the independent native checker.

## What the certificates cover

| Record type | Count | Contents |
|---|---:|---|
| Matroid | 47 | Definitions, all 6,577 restriction ranks, 427 circuits and check counts |
| Greedy | 235 | Five weight vectors per example, basis masks, exact values and tie counts |
| Duality | 2 | Complementary bases of the tetrahedron and the Fano plane |
| Intersection | 9 | Common sets, optimal partitions and each rank term |
| Obstruction | 6 | Exchange failure, four representation obstructions and rank collapse |
| Minor | 36 | Totally unimodular matrices for each deletion and contraction |

Ground elements start at zero. Bit $i$ in an integer mask selects element $i$.
Edges follow the listed order. Each matrix is an array of columns. The field
parameter $p=0$ selects $\mathbb Q$. Weights and objective values are reduced
rational strings. In a transversal presentation, each slot mask lists the
right vertices available to one left vertex.

### Rank and circuit checks

The inputs include all $U_{k,n}$ for $0\le k\le n\le6$, plus $U_{4,8}$,
three graphic examples, the cographic dual of $K_4$, two transversal and six
partition matroids, five linear examples and Non-Pappus.

| Example | Elements | Rank | Independent sets | Bases | Circuits |
|---|---:|---:|---:|---:|---:|
| $U_{4,8}$ | 8 | 4 | 163 | 70 | 56 |
| $M(K_4)$ | 6 | 3 | 38 | 16 | 7 |
| $M(K_5)$ | 10 | 4 | 291 | 125 | 37 |
| $M(K_{3,3})$ | 9 | 5 | 328 | 81 | 15 |
| $M^*(K_4)$ | 6 | 3 | 38 | 16 | 7 |
| Transversal T9 | 9 | 5 | 280 | 55 | 10 |
| $F_7$ | 7 | 3 | 57 | 28 | 14 |
| $F_7^*$ | 7 | 4 | 92 | 28 | 7 |
| Non-Pappus | 9 | 3 | 122 | 76 | 86 |

[The exact checker](src/matroid/core.py) recovers each restriction rank from
its independent subsets. It checks the empty set, 22,813 hereditary pairs,
132,142 augmentation pairs and all 4,133,177 ordered pairs for
$r(A)+r(B)\ge r(A\cup B)+r(A\cap B)$. For every distinct unordered circuit
pair and every common element, it finds a circuit inside the union with that
element removed. This gives 13,715 elimination checks.

Cographic independence means that deleting the selected edges preserves
connectivity. The verifier compares this construction with
$r^*(S)=|S|+r(E\setminus S)-r(E)$ on all 64 subsets of $K_4$. The tests also
identify its circuits with the minimal cuts and check the isomorphism that
maps every edge to its opposite.

### Why greedy works for arbitrary rational weights

Sort elements by decreasing weight, breaking ties by smaller index. Let $P_i$
be the first $i$ elements and $G$ the resulting greedy basis. The verifier
checks $|G\cap P_i|=r(P_i)$ at each step for **every ordering**. It groups
orders by the processed set and the selected set, since these determine the
next decision. In total, 30,111 states account for 12,049,425 orders. The path
counts for each instance must sum to $n!$.

For any competing basis $B$, equal cardinalities cancel the last weight.
Summation by parts gives

$$
w(G)-w(B)=\sum_{i=1}^{n-1}(w_i-w_{i+1})\bigl(r(P_i)-|B\cap P_i|\bigr)\ge0.
$$

Each factor is nonnegative. The empty case is immediate. This proves the
Rado–Edmonds guarantee on every certified instance, including ties and negative
weights. Independently, the five explicit weight cases compare greedy with
every basis, totaling 3,685 basis evaluations. They include positive weights
separated by less than $2^{-70}$.

The objective is a **basis** of maximum weight. For a hereditary system whose
maximal sets are $\{0\}$ and $\{1,2\}$, neither 1 nor 2 augments $\{0\}$.
With weights $(3,2,2)$ greedy returns value 3 and the best independent set
has value 4. The same system violates submodularity on masks 3 and 5.

### Intersection and the three-matroid gap

For two matroids every common independent set satisfies
$|I|\le r_1(U)+r_2(E\setminus U)$. The verifier maximizes over all subsets
and minimizes over all labeled partitions, including empty parts. These
witnesses attain both extrema. The table gives decimal masks.

| Matroids in order | $I^*$ | $U^*$ | Rank sum | Optimum |
|---|---:|---:|---:|---:|
| $K_4$ and colors4 | 7 | 63 | 3 + 0 | 3 |
| $K_5$ and colors5 | 15 | 1023 | 4 + 0 | 4 |
| $K_5$ and bottleneck | 7 | 19 | 2 + 1 | 3 |
| T6 and $K_4$ | 13 | 0 | 0 + 3 | 3 |
| T9 and $K_{3,3}$ | 171 | 511 | 5 + 0 | 5 |
| $F_7$ and $F_7^*$ | 7 | 127 | 3 + 0 | 3 |
| L3 over $\mathbb F_3$ and LQ over $\mathbb Q$ | 17 | 15 | 1 + 1 | 2 |
| $F_7$ and L5 over $\mathbb F_5$ | 7 | 127 | 3 + 0 | 3 |

The first two witnesses are rainbow spanning trees. In the third row, mask
19 is the triangle on vertices 0, 1 and 2. Its complement has only one color.
Both input matroids have rank 4, yet this partition limits the answer to 3.

For three matroids take the four triples 000, 011, 101 and 110. In coordinate
$i$, allow at most one triple per coordinate value. Every two triples agree in
one coordinate, so the largest common independent set is a singleton. A
partition with two nonempty parts costs at least 2. Putting everything in one
part also costs 2. All 81 assignments confirm a strict gap. Across all nine
examples the checker examines 3,153 rank partitions.

The gap disproves the direct three-way extension of Edmonds' equality.
Hardness is a separate statement. Given any three-dimensional matching
instance, use its triples as elements and impose the same capacity-one rule
in each coordinate. The common independent sets are exactly the matchings.
This reduction transfers [the hardness of three-dimensional matching](https://arxiv.org/abs/2412.02217)
to the general problem.

## Field and arithmetic obstructions

[The field witnesses](src/matroid/obstructions.py) use projective
normalization and determinant identities. A projective frame of four points
with no three collinear can be sent to the three coordinate points and
$(1,1,1)$ by choosing a basis and rescaling the axes.

* **$U_{2,4}$.** Any rank-two realization has coordinates in its two-dimensional
  span. Enumerating all labeled two-by-four matrices gives 0 of 256 over
  $\mathbb F_2$ and 384 of 6,561 over $\mathbb F_3$. Four distinct directions
  are needed and the binary plane has only three. The columns $(1,0),(0,1),
  (1,1),(1,-1)$ work over both $\mathbb F_3$ and $\mathbb Q$.
* **$F_7$ and $F_7^*$.** The seven nonzero binary triples give exactly seven
  three-element circuits. Normalize points 0, 1, 2 and 6 as a frame. Six
  incidences force points 3, 4 and 5 to be $(1,1,0),(1,0,1),(0,1,1)$ up to
  scaling. Their determinant is $-2$, so the seventh line requires $2=0$.
  This excludes $\mathbb F_3$, $\mathbb F_5$ and $\mathbb Q$. An annihilator
  matrix realizes the dual over the same field. Taking the annihilator twice
  gives the converse. The binary matrices agree on all 128 complementary ranks.
* **Proper minors.** For each of the 36 single-element deletions and
  contractions of these three matroids, [the minor checker](src/matroid/minors.py)
  finds a signed matrix with the desired binary ranks. All 2,862 nonempty
  square subdeterminants lie in $\{0,1,-1\}$. Every restriction therefore
  has the same rank over every field. Further deletion and contraction
  preserve representability. These are explicit instances of
  [excluded-minor results](https://www-users.cse.umn.edu/~reiner/Talks/Vienna05/Lectures.pdf#page=29).
* **Non-Pappus.** The matroid declares eight three-point lines and makes
  $\{6,7,8\}$ a basis. Normalize 0, 1, 3 and 4 as a frame. The two remaining
  base points have coordinates $(1,x,0)$ and $(1,1,y)$. Distinctness from
  points 1 and 3 permits these scalings. The six cross-lines force their
  intersections to be $(0,1,1),(1,x,xy),(1,x+y-xy,y)$. Each has a unit
  coordinate. Their determinant vanishes identically, contradicting the
  declared basis. Each triple determinant has degree at most three in each
  variable. Evaluating all 84 triples on a four-by-four integer grid proves
  the identities over $\mathbb Q$ by interpolation. Their integer coefficients
  vanish, so the contradiction holds over every commutative field.
* **Binary32.** The columns $(8192,8191),(8193,8192)$ are exactly representable.
  Their determinant is 1. The exact second pivot is $1/8192$. Rounding the
  product before subtraction gives a zero pivot and rank 1 instead of 2.
  This example specifies separate operations. Fused arithmetic can differ.

## Native checks and performance

[The C API](csrc/matroid.h) processes up to 32 elements per instance. A
linear column packs 32 binary coordinates in one unsigned word. A graph has
1–32 vertices and may include loops and parallel edges. Instances share a
signed 32-bit weight vector. Only the order and ties matter, so rational
weights can be replaced by their sorted distinct indices. Each result
contains a rank and a basis mask. Rank equal to the element count certifies
independence of the full input.

The scalar path uses a pivot table and path-compressed union-find. The SIMD
paths perform unsigned XOR reduction and merge component labels on remaining
endpoints across eight or sixteen instances at once. Incomplete blocks run
on the scalar path. Automatic dispatch selects AVX-512F, AVX2 or scalar at
runtime. The build needs no global ISA flags.

[The standalone C verifier](csrc/check.c) accepts the complete small rank
tables, with at most ten elements each. It independently checks the axioms,
circuit elimination, every maximal independent set of every restriction,
and the primal and dual optima. Python supplies the rank tables and performs
the field-specific proofs. The batched kernels are tested separately against
Python row elimination, graph traversal and exhaustive basis comparisons.

One single-thread run on x86-64 gave the following throughput in instances
per second. Speedups use the scalar implementation of the same task.

| Kernel | Elements | Scalar | AVX2 | AVX-512F |
|---|---:|---:|---:|---:|
| Binary linear | 8 | 14,064,258 | 220,532,287 (15.68×) | 328,922,556 (23.39×) |
| Binary linear | 24 | 1,766,503 | 49,522,292 (28.03×) | 96,501,372 (54.63×) |
| Binary linear | 32 | 1,056,495 | 30,399,113 (28.77×) | 58,565,475 (55.43×) |
| Graphic | 8 | 18,680,178 | 101,248,066 (5.42×) | 132,163,722 (7.08×) |
| Graphic | 24 | 4,757,454 | 19,880,393 (4.18×) | 35,730,552 (7.51×) |
| Graphic | 32 | 3,465,412 | 11,904,439 (3.44×) | 23,076,995 (6.66×) |

`make bench` takes the median of five trials on prepacked batches of 1,024
instances after calibrating the repetition count. Timing includes the call
boundary, dispatch, validation, sorting and both outputs. Packing and Python
reference computations are outside the timed region. Throughput depends on
the processor, compiler, data and batch size.

## Verification limits and negative tests

Exhaustive checks grow exponentially. The corpus stops at ten elements.
The two-matroid results certify the listed inputs. The determinant arguments
apply to every field satisfying their stated hypotheses.

* `make r4` compares freshly generated bytes and runs 35 tests per mode with
  `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
* [Mutation tests](tests/test_mutations.py) kill 128 of 128 selected single-site
  changes in 23 Python functions. A different answer or certificate verdict
  counts as a kill. Unexpected exceptions fail the test.
* [Replay tests](tests/test_replay.py) reject 1,005 edited claims, 18 framing
  or encoding corruptions, and 20 invalid binary streams.
* [Native tests](tests/test_native.py) compare 19,814 rank and basis pairs per
  path. Scalar, AVX2, AVX-512F and automatic dispatch yielded zero differing
  bits in 79,256 comparisons. Unsupported paths are omitted on other machines.
* `make sanitize` builds and exercises both C programs with address and
  undefined behavior checks. All builds use `-std=c11 -O3 -Wall -Wextra -Werror`.

`make sums` checks [SHA256SUMS](SHA256SUMS). After intentional edits, stage
the files and run `make manifest` to hash every tracked file except the
manifest itself. The optional `make audit` runs a locally installed audit
tool across all Python files.

Licensed under [Apache-2.0](LICENSE).
