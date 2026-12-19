# Native arithmetic and measurement

The engine stores batches of 64 cases as separate signed 64-bit coordinate
arrays. The baseline code probes CPU features at runtime. On x86, target
attributes isolate the AVX2 and AVX-512F functions. Each available path
runs on identical data. A machine without those features runs the scalar
path. There are four lanes per AVX2 vector and eight per AVX-512F vector.

## Bounds

The driver checks every input component before entering a kernel. These
bounds are part of the kernel contract. The standalone determinant accepts
magnitudes through $10^6$. Its first cross product has magnitude at most
$2\cdot10^{12}$ per coordinate. The absolute sum of its three determinant
terms is at most $6\cdot10^{18}$.

All other inputs, including matrix entries, have magnitude at most $B=18$.
The triangle and hexagon kernels construct six sides and three opposite
meets, then take a determinant. The dual computation exchanges points
and lines. The following bounds apply even to corrupted input within
the checked range.

| Quantity | Absolute bound |
| --- | ---: |
| Side coordinate | $2B^2$ |
| Meet coordinate | $8B^4$ |
| Determinant of meets | $6(8B^4)^3=3072B^{12}$ |
| Transformed point coordinate | $3B^2$ |
| Source and image brackets | $2B^2$ and $18B^4$ |
| Difference of cross products of ratio pairs | $2(2B^2)^2(18B^4)^2=2592B^{12}$ |

The last determinant and ratio bounds are both below $2^{63}-1$. They
bound the sum of absolute terms, including intermediate signed sums.
The native ratio kernel selects the first nonzero component of $B_0\times C$
in the order $z,x,y$, where $B_0$ is the second point. It uses that
component for all brackets on the line. The image gets its own choice.
Boundary tests cover all nine chart pairs. Given the pairs $(n,d)$ and
$(u,v)$, the residual is $nv-ud$. Valid cases require nonzero denominators
and a nonsingular map.

Operands of the short packed products fit signed 32 bits. The instructions
widen the products to 64 bits. For the final determinant terms and ratio
comparisons, split each operand into unsigned low and high words. Modulo
$2^{64}$ the product is

$$
a_0b_0 + 2^{32}(a_0b_1+a_1b_0).
$$

The range proof makes this bit pattern the unique signed result. This
uses only instructions in the declared target sets. The independent
scalar code uses signed 64-bit arithmetic throughout.

## Checks and timings

Each valid batch is compared byte for byte against scalar output. In
the first batch the driver also constructs strict negative controls
with large positive and negative residuals. It compares alternating
valid and corrupted lanes to test mask placement. The result comparator
must detect a bit flip in each word. A Python verifier replays the
`--samples` stream of valid cases and negative controls using unbounded
integers. Separate tests compile and run damaged scalar kernels.

`make bench` times only the arithmetic on a prevalidated batch. The
build disables automatic vectorization while keeping explicit intrinsics.
The test warms each path, rotates the order across seven rounds, and runs
4,096 batch evaluations per round using process CPU time. Each batch
contains 64 instances of each of six families. Throughput counts one
instance of one family as a case. The speedup is the scalar median time
divided by the corresponding engine median. Input generation, validation
and result comparison are outside the timing window.
