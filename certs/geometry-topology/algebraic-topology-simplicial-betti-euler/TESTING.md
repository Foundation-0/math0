# Reproducing the checks

From the repository root, run

```sh
OMP_NUM_THREADS=1 make check
```

The build uses Python 3.10 or later with its standard library, GNU Make,
`sha256sum` and a C11 compiler on x86-64 Linux. The compiler must support
per-function instruction targets, processor feature detection, ASan and
UBSan. No packages or data are fetched. Runtime detection selects every
supported path. A three-way comparison requires both AVX2 and AVX-512F.
The replay prints the paths it actually used.

| Target | Work |
|---|---|
| `make python` | Check [SHA256SUMS](SHA256SUMS), regenerate in memory, verify the stored files and run the mutation suite |
| `make native` | Build with strict C11 diagnostics and replay the covers and corruptions |
| `make sanitize` | Repeat the replay and rejection tests with address and undefined behaviour checks |
| `make bench` | Report CPU-time medians and ratios to scalar for three workloads |
| `make generate` | Explicitly rewrite the three JSON Lines files and their manifest |
| `make clean` | Remove the generated test stream and executables |

The full check removes its build products on success. Run an individual
target to retain them. The three interpreter modes are `-I -B`, `-I -O -B`
and `-I -B -W error`. Every mode runs the generator in comparison mode,
the independent verifier and the negative controls. The proof calculations
use integers and `fractions.Fraction` throughout. Only the benchmark uses
floating-point arithmetic for timing and ratios.

## Reading a certificate

[generate.py](generate.py) takes the downward closure of the maximal
facets in [spaces.py](spaces.py). Within a degree the simplices are in
lexicographic order, each oriented by increasing vertex number. Column
`j` is the boundary of simplex `j`. Deleting the vertex in position `i`
contributes $(-1)^i$, starting at zero. In the product of consecutive
boundaries each pair of deleted vertices occurs in the two possible
orders with opposite signs.

[verify.py](verify.py) checks the data inventory, canonical serialisation
and digests. It recovers the closure by successive deletions and computes
each incidence from the missing vertex. [algebra.py](algebra.py) multiplies
the stored matrices and checks both determinants without invoking
[smith.py](smith.py). Of the 67 maps, 35 have non-empty domain and
codomain bases. The 51 consecutive products include 20 with both factors
interior. Empty matrices have their shapes fixed by the chain dimensions.
The determinant of the empty identity is one.

In a Smith certificate `left` and `right` store $U$ and $V$. The list
`diagonal` stores the strictly positive prefix. For a pivot $q>1$ at
index $j$, column $j$ of $V$ is the filling and row $j$ of $U$ is the
functional. The verifier tests these vectors against the original
boundary. The arrays `rank_q`, `rank_mod2` and `rank_mod3` start at
$\partial_0$ and stop at the top degree. The zero map above it is explicit
in `maps`. The `betti_` arrays use the same degree order.

The surface constructions use the classical [seven-vertex
torus](https://www.or.uni-bonn.de/`hougardy/paper/SurfaceRealization.pdf)
and the [dunce hat attaching convention](https://arxiv.org/abs/0912.3723).
The latter is triangulated here with a nine-edge inner collar and a central
vertex. The attaching word distinguishes it from the degree-three example,
which has exactly the same face counts.

## The rank threshold

For each $q\in\{2,3,6\}$ take the verified Smith matrix of $\partial_2$
for the degree-$q$ attachment. Its dimensions are $m=12q+3$ and $n=9q$.
Add $M$ times the penultimate column to the last column, then add $c$
times the final pivot row to the first zero row. Both operations have
integral inverses. In chain coordinates the adjacent maps transform by
the corresponding inverse changes of basis. The only non-trivial block is

$$
B=\begin{pmatrix}1&M\\0&q\\0&qc\end{pmatrix}.
$$

Its entries are exactly representable in binary32. The other $n-2$
singular values are one. The two positive singular values of $B$ are
roots of $P(x)=x^4-Tx^2+D$, where $D=q^2(1+c^2)$ and $T=1+M^2+D$.
Since $P(1)=-M^2$, one root is below one and the other above it.

Let $r=\max(m,n)2^{-23}$ and let $R$ round to the nearest binary32
value with ties to even. The test retains a singular value when

$$
R(\sigma)>R\bigl(r\,R(\sigma_{\max})\bigr).
$$

For $s=\sigma_{\min}/\sigma_{\max}$ the function $s+1/s$ decreases
strictly on $(0,1)$. Its value is $T/\sqrt D$. The integer or rational
inequality $T^2<D(r+1/r)^2$ proves $s>r$ before rounding.

[spectral.py](spectral.py) searches the ordered words of positive normal
binary32 numbers. [verify_spectral.py](verify_spectral.py) independently
forms the changed matrix and evaluates its Gram determinant at the two
rational midpoints bounding each proposed rounding cell. Strict changes
of sign isolate the roots. A further pair of strict inequalities verifies
the rounded tolerance. Equality of the resulting words then proves the
loss of one rank, or equivalently an increase in nullity from zero to one.
This argument assumes correctly rounded singular values and specifies the
threshold arithmetic independently of any particular numerical library.

## Cover and filtration tests

[corpus.py](corpus.py) generates 256 filtrations with 16 stages each and
two wider filtrations with four stages each. An integer seed and vertex
tuple determine the order and membership of each facet by SHA-256.
Prefixes give nested subcomplexes. Each face inherits the union of its
cofaces' membership bits. The 4,104 stages plus the 16 certificate
examples are pairwise distinct as labelled facet sets after closing gaps
in vertex numbering. Several may be homeomorphic or isomorphic.

For $K=A\cup B$ and $I=A\cap B$, let $\delta_k$ denote the rank of the
connecting map $H_k(K)\to H_{k-1}(I)$ over $\mathbb F_2$. The two
implementations compute it in different ways.

* The Python calculation splits each union cycle as $a+b$ and records
  $\partial a$ modulo boundaries of $I$. A companion column tracks the
  boundary of the part in $A$ throughout binary elimination.
* The C calculation finds the four ranks $r_k(X)$ of $\partial_k$ by
  packing boundary columns in 64-bit words. The connecting image consists
  of the common boundaries in $A$ and $B$ modulo the boundaries in $I$.
  The sum of the boundary spaces is the boundary space of $K$. Hence
  $\delta_k=r_k(A)+r_k(B)-r_k(K)-r_k(I)$.

The native verifier checks all inclusions and the two identities

$$
\beta_k(K)=\beta_k(A)+\beta_k(B)-\beta_k(I)+\delta_k+\delta_{k+1},
\qquad \chi(K)=\chi(A)+\chi(B)-\chi(I).
$$

The generated stream contains a case count, followed for each case by
the number of levels and one row per degree with seven integers
$(f_k(K),r_k(K),\beta_k(K),f_k(A),f_k(B),f_k(I),\delta_k)$.
Next come the four Euler characteristics in order $K,A,B,I$ and a
membership mask for each simplex (1 for left, 2 for right, 3 for both).
Each positive-degree column then uses $k+1$ signed, one-based row numbers
in deletion order. The stream is an interface for replaying generated
incidences. The full facet recognition checks live in the Python verifier.

The parser bounds each level by 2,048 simplices and each complex by six
levels. A product coefficient sums at most six signed units. Absolute
Euler sums are bounded by 12,288. The scalar build disables automatic
vectorisation with `-fno-tree-vectorize`. Explicit intrinsics implement
the two vector paths. Every path checks all integer residuals against
zero and compares the four reduced binary matrices byte for byte with
the scalar results. Guarded vectors of lengths 1 to 32 exercise non-zero
products and partial final vectors.

## Negative controls and timings

[mutate.py](mutate.py) injects changes after decoding so digest checks
cannot hide a missed mathematical error. The suite counts individual
injections, including 6,414 facet changes, 1,207 incidence signs,
1,350 entries in the sign table, 243 Smith changes, 112 homology changes,
25 cycle fields, 51 spectral fields and 28 encoding or schema faults.
Each run must reject all 9,430. The native replay requires the predicted
failure category for 20 faults per path. [reject.py](reject.py) supplies
a valid triangle followed by 26 corrupt streams in separate processes.
A crash or a sanitiser diagnostic fails the test.

[bench.c](native/bench.c) warms each path once and rotates their order
over seven CPU-time trials with `OMP_NUM_THREADS=1`. It checks results
inside the timed loops and reports median microseconds per batch. The
chain product and Euler membership workloads use a fan with face counts
$(1025,2047,1023)$. The Euler timing covers the four alternating sums.
The binary rank workload uses a path on 1,537 vertices with 512 additional
chords and includes the copy that restores the input before elimination.
Ratios divide the scalar median by the corresponding vector median.
They depend on the processor and workload.
