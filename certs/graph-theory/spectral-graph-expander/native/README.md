# Integer kernels

Run the verifier from the repository root with `build/native data/kernels.txt`.
Use `build/native --bench` for timings. The dispatch table includes scalar
code on every build. On supported x86 builds it queries CPU and operating
system support at runtime and runs every available AVX2 and AVX-512F path.
The vector functions have individual target attributes. No global instruction
set flag is needed.

## Input and checks

`data/kernels.txt` contains whitespace-separated decimal integers. The first
integer is the number of records. Each record contains

1. Vertex count `n` and degree `d`.
2. The `n` rows of the neighbor list in vertex order, each with `d` strictly
   increasing zero-based indices.
3. Five exact values in order, $\operatorname{tr}(A^4)$, $v^T A v$,
   $\|A v\|_2^2$, $e(S,T)$ and $((dI+A)^4)_{00}$. Here
   $v_i=(i\bmod 7)-3$, $S$ contains the even indices and $T$ the multiples of
   three. An edge contributes once for each orientation from $S$ to $T$.

The reader rejects loops, asymmetry, malformed integers, missing values and
extra tokens. A scalar oracle traverses the lower triangle and scatters both
directions of each edge. For the scaled lazy walk it adds the sum of the two
endpoint states to both endpoints. The oracle counts cuts directly from
ordered edges.

The verifier compares each implementation with the oracle byte for byte
using dense binary rows and compressed sparse rows. It checks every entry of
$A^j$ and $(dI+A)^j X$ for $1\le j\le4$, plus $A V$, the 35 quadratic forms
and squared norms, $A T$ and the $35\times35$ matrix $S^T A T$. Columns are
contiguous within a vertex row. The odd batch width exercises unaligned
loads and scalar tails. Each lazy step scales the transition by $2d$.

The comparison count includes a 19-vertex circulant tested before injecting
faults. For each engine and storage format, the suite flips bits in a full
vector block and in the tail of each of seven results. It requires rejection
at the affected stage. It also corrupts each reference field, checks five
invalid graph structures and rejects ten malformed records.

## Arithmetic bounds

The reader enforces $n\le512$, $1\le d\le128$ and $d<n$. The driver fixes
the input ranges and number of steps. Bounds on absolute sums cover all
partial sums, including signed intermediate states.

| Quantity | Upper bound |
| --- | --- |
| Power entries and trace through step four | $d^4$ and $nd^4$ |
| Cut entries | $nd$ |
| Quadratic forms and squared norms with $\|v\|_\infty<2^{17}$ | $nd^2 2^{34}\le2^{57}$ |
| Lazy states with $\|x\|_\infty<2^{29}$ | $(2d)^4 2^{29}\le2^{61}$ |

The SIMD multiplication uses the low 32-bit product and two cross products
shifted by 32. This reconstructs the signed result modulo $2^{64}$ using
only the required instruction sets. The bounds make the signed result
unique. Callers of the internal kernels must preserve these bounds and
supply disjoint buffers.

## Benchmark

The benchmark uses the circulant on 128 vertices with offsets
$\pm1,\ldots,\pm4$ and 128 columns. Dense and CSR powers start at the
identity. The Rayleigh and cut timings include the CSR multiply. The lazy
timing includes four CSR steps. Each reported time is the median per job
over seven batches measured with the C process clock. The driver adapts
repetition counts to the timer and checks the final outputs against scalar
results. The release build disables automatic vectorization for the scalar
baseline. Ratios divide the scalar time by the candidate time.
