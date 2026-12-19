# Reproducing the certificates

From the repository root run

~~~sh
OMP_NUM_THREADS=1 make check
~~~

The full run needs an x86-64 system, Python 3.10 or later, a C11 compiler
with x86 target attributes, address and undefined behaviour sanitisers,
and the usual build and checksum utilities. Python uses only the standard
library. No package installation or network access is needed during the
checks. The executable tests CPU support at run time and reports any
unavailable path. Reproducing all three measurements requires both AVX2
and AVX-512F.

| Target | Work |
| --- | --- |
| `make python` | Regenerate in isolation, compare every byte, replay the cuts and spectra and run the Python fault tests |
| `make native` | Verify the integer table and binary32 trace and reject invalid inputs |
| `make sanitize` | Repeat with ASan and UBSan, stopping on the first error |
| `make mutations` | Compile and test each native fault in both builds |
| `make bench` | Verify the data and time the available paths |
| `make regenerate` | Replace the checked-in certificates and manifest |
| `make clean` | Remove generated tables and binaries |

The three interpreter modes are `-I -B`, `-I -O -B` and `-I -B -W error`.
Each mode generates [graphs.json](certs/graphs.json),
[examples.json](certs/examples.json), the [binary table digest](certs/batch.sha256)
and [SHA256SUMS](SHA256SUMS) in the build directory. Each must
agree byte for byte with its committed counterpart. The 11,163,108-byte
table is regenerated locally. The two standalone checks can also be run
directly from a clean checkout.

~~~sh
python3 -I -B -W error oracle.py
python3 -I -B -W error crosscheck.py
~~~

The graph records use zero-based adjacency lists. Vertices of the two
cliques occupy consecutive blocks with the bridge from $m-1$ to $m$.
Cube labels are bit strings. The Petersen graph uses an outer pentagon,
an inner star and the matching between corresponding vertices.
The graph file includes the stationary law, the first minimising mask
and number of ties, energy, variance, spectral brackets with multiplicity,
relaxation times, TV traces from vertex zero and a uniform contraction
factor. All rational strings use reduced fractions or integers.

## Integer batch

The [native constructors](src/graphs.c) receive no edges, degrees, cut
ratios or spectral data from the oracle. The stream begins with the eight
ASCII bytes MCWALK01. Each of 32 graphs in certificate order has three
unsigned little-endian 32-bit words giving the zero-based index, vertex
count and $2^n-2$ rows. The reader checks these against its own dimensions
before allocating storage. Rows follow the masks in ascending order from one.
Each row contains ten signed little-endian 32-bit words.

Let $s_i$ be the membership bit, $d_i$ the degree, $W=\sum_i d_i$,
$v=\sum_i d_i s_i$, $h_i=\sum_{j\sim i}s_j$, $b=\sum_i s_i(d_i-h_i)$
and $f_i=(2s_i-1)(i+1)$. Write $\Phi=p/q$ in lowest terms and enclose
the gap in $[\ell/D,u/D]$ as described below.

| Word | Quantity | Interpretation |
| ---: | --- | --- |
| 0 | $v$ | Stationary mass times $W$ |
| 1 | $b$ | Outgoing flow times $W$ |
| 2 | $v(W-v)$ | Indicator variance times $W^2$ |
| 3 | $qb-pv$ | Signed comparison with the minimum |
| 4 | $\sum_i\lvert Wh_i-vd_i\rvert$ | Simple TV after one step times $2vW$ |
| 5 | $\sum_i\lvert W(h_i+d_i s_i)-2vd_i\rvert$ | Lazy TV after one step times $4vW$ |
| 6 | $\sum_{\{i,j\}\in E}(f_i-f_j)^2$ | Dirichlet energy times $W$ |
| 7 | $W\sum_i d_i f_i^2-(\sum_i d_i f_i)^2$ | Variance times $W^2$ |
| 8 | $2\ell v^2-Db^2$ | Lower Cheeger comparison at a minimiser |
| 9 | $DbW-uv(W-v)$ | Upper gap comparison with the cut quotient |

Conditioning stationarity on the mask gives mass $s_i d_i/v$ at vertex
$i$. The initial TV distance is $(W-v)/W$. Words 4 and 5 must therefore
be at most twice and four times word 2 respectively. Word 3 must be
non-negative for every eligible cut and vanish for at least one.
Word 8 is tested for non-negativity on those eligible ties. Word 9 must
be non-negative everywhere. The oracle also compares the Rayleigh
quotients of the indicator and $f$ with the full Sturm enclosure.
The native energy calculation uses the adjacency product and the second
moment, whereas the oracle sums squares over unordered edges.

### Independent gap calculation

The oracle rounds its Sturm intervals outwards onto a small grid for
the two integer comparisons. Native code works from the graph family.

* For $K_n$ the orthogonal complement of the constant space has eigenvalue
  $-1/(n-1)$, so the gap is $n/(n-1)$. On a cube a character of weight $j$ changes sign
  on $j$ of the $d$ possible flips. Its eigenvalue is $1-2j/d$, hence gap $2/d$.
  Petersen adjacency satisfies $A^2=2I-A+J$ with $J$ all ones.
  Its non-trivial eigenvalues are $1,-2$ and its walk gap is $2/3$.
  These three families use denominators $n-1,d,3$ respectively.
* On $C_n$ the Fourier modes give $1-\cos(2\pi j/n)$ for the eigenvalues
  of $I-P$. With $x=1-g$, the smallest positive gap is the first root
  in increasing $g$ of $U_{k-1}(x)$ for $n=2k$, or
  $U_k(x)+U_{k-1}(x)$ for $n=2k+1$. Here
  $U_j(\cos\theta)=\sin((j+1)\theta)/\sin\theta$.
  Clearing powers of $D=120$ gives the recurrence
  $u_j=2(D-t)u_{j-1}-D^2u_{j-2}$ at $g=t/D$,
  starting with $u_{-1}=0,u_0=1$. The first non-positive sample
  brackets the first root. The polynomials for $n=3,4$ are linear.
  For $5\le n\le16$ the first two distinct positive cycle gaps differ
  by $2\sin(3\pi/n)\sin(\pi/n)>1/120$.
* On two bridged cliques, consider a function antisymmetric under
  exchange of the cliques. Give the ordinary vertices of one clique
  value $a$ and its bridge endpoint value $b$. The eigenvalue equation
  gives $b=(1-(m-1)g)a$ and $(m+1-mg)b=(m-1)a$. The resulting
  polynomial $2-(m^2+m-1)g+m(m-1)g^2$ has exactly one root between
  zero and one. The symmetric space contributes $0$ and
  $1+1/(m(m-1))$. Interior zero-sum modes, when present, contribute
  $1+1/(m-1)$. The same grid of denominator 120 isolates the gap.

A zero on the grid produces a singleton. On the cycle grid
$|U_j(x)|\le j+1$ and $j\le7$, so the recurrence intermediates are
bounded by $20\cdot120^7<2^{63}$. Within the batch, $W\le240$,
$d_i\le15$, $|f_i|\le16$, $D\le120$ and $u\le240$.
The variance terms are at most $240^2\cdot16^2$. The two lower-bound
products are each at most $480\cdot240^2$. The upper-bound products
and all TV, flow and energy accumulators are smaller. Signed 32-bit
lanes suffice for the entire batch.

### Rounding, tails and mutations

The stream ends with 39 binary32 words. Each of steps one to four
contributes three rounded masses then three rounded exits, followed
by the nine entries at time four in row order and the three left and
three right sums at time five. [The hardware replay](src/rounding.c)
uses separately rounded products and sums. The oracle builds the
corresponding bits directly from integers. A truncated or extended
stream fails verification.

The verifier transposes the integer reference into columns. SIMD lanes
represent independent masks. Unaligned, masked loads and stores handle
the last partial vector. Each path checks the complete table and
additional non-sequential batches of lengths 0–47, 63–78, 255–270 and
1,021–1,036 on every graph. The arrays start one word into the allocation
and end at its boundary. In total each path compares 323,919,360 bits.

[Python fault tests](tests/mutate_python.py) kill 49 oracle and 6
independent checker source edits, plus 64 changes to certificates and
digests. A further 21 invalid inputs must be rejected. [Native fault
tests](tests/mutants.py) generate 12 distinct source edits for each
integer implementation and four for the rounding calculation. The
optimised and sanitised builds each kill 40/40 and reject [28 malformed
fixtures](tests/invalid.py). A compiler error, unexpected exception or
crash fails the test. These counts describe the injected faults only.

## Single-thread measurements

Each trial runs all 279,064 masks eight times. Timing uses process CPU
time and rotates the first implementation over seven trials. Parsing,
allocation, transposition, rounding and result comparison sit outside the
timed region. Every trial checks its final output against the reference.
The scalar build has automatic vectorisation disabled. Both vector
paths use explicit intrinsics, with no wider instruction set required
by the AVX-512F path.

| Path | Median CPU seconds | ns per subset | Speed relative to scalar |
| --- | ---: | ---: | ---: |
| Scalar C11 | 0.171042 | 76.614 | 1.000× |
| AVX2 | 0.029915 | 13.400 | 5.718× |
| AVX-512F | 0.017641 | 7.902 | 9.696× |

These are measurements from one local run. The timings depend on
processor frequency, memory traffic and other work on the machine.
