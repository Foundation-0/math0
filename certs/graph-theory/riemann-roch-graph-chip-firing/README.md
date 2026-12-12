# Baker–Norine Riemann–Roch and chip-firing on finite graphs

On the Petersen graph, **704 of the 2,000 divisor classes of degree five**
lose the dollar game. At degree six every class wins. A short certificate
explains each outcome. An integer firing script takes the position to its
unique $q$-reduced divisor. A burning order certifies the reduction, and
the sign at the root $q$ decides the game.

The [proofs](PROOFS.md) cover every finite connected loopless multigraph,
including a single vertex. They derive the sharp genus threshold,
Riemann–Roch and Clifford's inequality from the burning criterion. The
[certificates](certificates) give reproducible finite examples. All proof
arithmetic uses integers or exact fractions.

## Reproduce the checks

Run the `check` target in the [top-level build](Makefile).

The full run needs x86-64 with AVX2 and AVX-512F, Python 3.10 or later,
standard Unix build utilities and a C11 compiler supporting the flags in
the [native build](native/Makefile), ASan and UBSan. The Python code uses
only the standard library. No network access is needed.

The build sets `OMP_NUM_THREADS=1`. Three isolated Python runs regenerate
the seven files and [their SHA-256 manifest](SHA256SUMS) in memory, then
compare every byte with the checkout. They run with bytecode writes
disabled, with optimisation enabled, and with warnings treated as errors.
Both optimised and sanitised native builds check the kernels. The last
step times the optimised versions.

The `exact` target runs the mathematical tests on its own. The `regenerate`
target rewrites the certificates and manifest. The `bench` target repeats
the benchmark, and `clean` removes the native build directory.

## How to read a rank certificate

Number vertices from zero. Firing a script $f$ changes $D$ into $D-Lf$.
Each edge transfers $f(u)-f(v)$ chips from $u$ to $v$, so total degree is
preserved. Parallel edges count separately. The genus is $g=|E|-|V|+1$
and the canonical divisor is $K(v)=\deg(v)-2$.

Each [rank record](certificates/ranks.jsonl) gives separate proofs for
$D$ and $K-D$. The [search](oracle.py) computes both ranks before the
[verifier](checker.py) tests the identity

$$
r(D)-r(K-D)=\deg D+1-g.
$$

For rank $s\ge 0$, each entry of `wins` pairs a sorted list of $s$ vertex
indices with a winning script after removing one chip at each listed
index. Repetitions are allowed. The verifier checks strict ordering of
the lists and counts $\binom{n+s-1}{s}$ distinct removals. The `blocker`
gives one removal of size $s+1$ and a reduction with a negative root.
For rank $-1$ the blocker removes nothing and the winning list is empty.

**Example on $K_4$.** Start with $(3,0,0,0)$. After removing a chip at
vertex 0, the position is effective. After removing one anywhere else,
fire vertex 0 once. This proves rank at least one. Removing at both 0 and
1 leaves $(2,-1,0,0)$. From root 1, vertices 2 and 3 burn together, then
vertex 0 burns. The negative root proves rank exactly one. The dual
$(-2,1,1,1)$ has rank zero. The rank difference is $1=3+1-3$.

## The degree threshold

The [catalogue](certificates/graphs.jsonl) has 18 graphs. The class counts
below apply separately at each degree. The last column counts the losses
one chip below the threshold. There are **no losses at degree $g$**.

| Graphs | Genus | Rank pairs | Classes | Losses at $g-1$ |
| --- | ---: | ---: | ---: | ---: |
| Point, path, star and fork | 0 | 42 | 4 | 4 |
| $C_3$ through $C_8$ | 1 | 84 | 33 | 27 |
| Two parallel edges | 1 | 12 | 2 | 1 |
| Three theta graphs | 2 | 48 | 26 | 14 |
| $K_4$ | 3 | 18 | 16 | 6 |
| $K_{3,3}$ | 4 | 21 | 81 | 31 |
| Triangular prism | 4 | 21 | 75 | 26 |
| Petersen | 6 | 25 | 2,000 | 704 |
| **Total** | | **271** | **2,237** | **813** |

The [class file](certificates/classes.jsonl) lists reduced divisors of
degree $g$ rooted at 0. Singleton cuts force $0\le D(v)<\deg(v)$ away
from the root. The generator enumerates this entire box by burning.
The verifier independently tests all non-empty subsets away from 0 for
legal set firings and compares the count with a grounded Laplacian
determinant. Lowering the root by one leaves every burning wave intact.
When that change creates a debt, the burning order recovers an acyclic
orientation with divisor $\operatorname{indeg}-1$. A separate
[orientation file](certificates/orientations.jsonl) gives 93 explicit
obstructions, one for each choice of first vertex.

Across 542 ranks the verifier replays 12,882 winning scripts and 542
blockers. Both ranks are non-negative in 77 pairs, where it checks
Clifford's inequality $2r(D)\le\deg D$ on each side.
[Further tests](small.py) cover all 647 connected labelled graphs on one
to four vertices with edge multiplicities zero to two. They check 10,244
reductions under large signed translations. For up to three vertices,
a separate search through effective divisors uses residues of the
grounded adjugate to check 3,908 ranks.

## Two ways to get the wrong answer

**Greedy borrowing can run forever.** With two parallel edges, borrowing
at the unique debtor exchanges $(-1,1)$ and $(1,-1)$ indefinitely. In the
[first state](certificates/greedy.jsonl), burning from 0 finishes in two
waves and certifies a loss. A single Dhar test takes at most $|V|$
non-empty waves. Finding the reduced representative can take several tests.

**Rounding can leave a debt.** Join 0 to 1 once and 1 to 2 with 8,192
edges. Grounding 0 gives the system

$$
\begin{pmatrix}8193&-8192\\-8192&8192\end{pmatrix}
\begin{pmatrix}f(1)\\f(2)\end{pmatrix}
=\begin{pmatrix}8192\\0\end{pmatrix}.
$$

The infinity-norm condition number is $16385^2/8192$. All inputs are
exactly representable in binary32. Rounding each operation to nearest,
with ties to even, changes the first multiplier from $-8192/8193$ to
$-8191/8192$. The second pivot becomes $1$ and back substitution gives
the integer script $(0,8191,8191)$.
It leaves $(-1,1,0)$ from the starting position $(-8192,8192,0)$.
Exact elimination and reduction both give $(0,8192,8192)$ and clear every
debt. The [nine binary32 words](certificates/rounding.jsonl) are generated
with rational significand rounding and [checked](rounding.py) against
both adjacent representable numbers at every step.

## Native checks and timing

The [kernels](native/kernel.c) process independent scripts on the same
rooted graph in groups of one, eight or sixteen. The scalar build disables
automatic vectorisation. Each path returns the final divisor, both degree
sums, effectivity, reducedness and simultaneous burn times. The root burns
at time zero and unburnt vertices have time $-1$. Debt away from the root
invalidates the test and leaves only the root marked.

The [interface](native/engine.h) allows up to 64 vertices, 1,024 edges and
256 scripts per batch, with input and script magnitudes at most 100,000.
In a partial degree sum the transfers on internal edges cancel. Only
crossing edges remain, so $(64+2\cdot1024)\cdot100000$ bounds the magnitude
of every partial sum and fits in a signed 32-bit lane.

The [native verifier](native/verify.c) uses 64-bit row sums and a queue.
It compares every output bit, including guards around partial vectors,
on 24,640 generated inputs and 4,751 [certified inputs](certificates/native.txt).
The latter file begins with the case count. Each row gives $n,m,q$, then
$m$ endpoint pairs and four length-$n$ arrays for $D,f,D-Lf$ and burn times.
All three implementations agree with **zero differing bits**.

The negative tests reject all 17,393 [certificate mutations](mutations.py),
including every single-bit change to the rounding trace. They also detect
all nine [Python source changes](test_mutants.py) and all 18
[native source changes](native/mutate.sh). These counts describe the
injected faults only.

Each trial processes 300 batches of 256 scripts on a fixed graph with
32 vertices and 64 edges. The three paths rotate running order. Each
reported speed-up divides the scalar median by the corresponding median
over seven process CPU-time measurements. Timings vary with the machine.

## Licence

[Apache-2.0](LICENSE). The checkout contains source, documentation and
plain-text certificates (`WEIGHTS=0`).
