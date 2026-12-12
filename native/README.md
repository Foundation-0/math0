# Integer kernels

Compile `verify.c` as a single C11 translation unit. On x86 the compiler
CPU feature queries gate each target-specific function. The scalar path
runs everywhere. A machine with both vector extensions checks all three
paths. AVX2 processes four signed 64-bit lanes and AVX-512F processes eight.
The last three rows use the scalar tail in either case.

| Option | Result |
| --- | --- |
| `--check` (default) | Check all 32,771 rows, injected faults and exact backend agreement |
| `--bench` | Check, then time all available kernels |
| `--dump` | Check, then print the first 257 rows from the widest available backend |
| `--dump-all` | Check, then print every row from that backend |

The benchmark rotates the backend order across seven trials. One warm-up
pass precedes each timed batch of 64 full passes. The reported time is
the median per row on a monotonic clock. Speedup divides scalar time by
the corresponding backend time. Each batch is checked against the scalar
arrays after timing. The measurement includes stores of all 14 outputs
and excludes data generation, validation and printing.

## Row format

A dump contains one row of 26 space-separated decimal integers per line.

```text
x y t d q p bi bj aij aji rij rji e_be e_mid e_radau e_gauss disk_fe disk_rk4 q_num p_num den energy_before energy_after m0 m1 flags
```

The first 12 fields are inputs. The grid covers every pair of integers
in $[-16,16]^2$. The first ten rows exercise fixed cases including
$z=-3$ and signed range endpoints. The other steps and initial values
come from a fixed 32-bit linear congruential sequence in `generate`.

Set $z=(x+iy)/4$ and $E(v)=|Q(iv)|^2-|P(iv)|^2$. The first six outputs
are the following signed margins. A nonnegative value passes the test.

| Field | Cleared expression | Method |
| --- | --- | --- |
| `e_be` | $4^2 E(y/4)=y^2$ | Backward Euler |
| `e_mid` | $8^2 E(y/4)=0$ | Midpoint and trapezoid |
| `e_radau` | $96^2 E(y/4)=y^4$ | Two-stage Radau IIA |
| `e_gauss` | $192^2 E(y/4)=0$ | Two-stage Gauss and three-stage Lobatto IIIA |
| `disk_fe` | $4^2(1-\lvert R(z)\rvert^2)$ | Forward Euler |
| `disk_rk4` | $6144^2(1-\lvert R(z)\rvert^2)$ | Classical RK4 |

For the implicit midpoint oscillator step $h=t/d$, set $D=4d^2+t^2$,
$u=4d^2-t^2$ and $v=4dt$. The fields `q_num p_num den` are
$uq+vp$, $up-vq$ and $D$. The two energies are scaled by $D^2$.

For the matrix test, $b_i=\mathtt{bi}/12$ and
$a_{ij}=(\mathtt{aij}+\mathtt{rij}\sqrt{3})/12$, with the same scaling
for exchanged indices. The outputs satisfy
$144 M_{ij}=\mathtt{m0}+\mathtt{m1}\sqrt{3}$. Each 128-row cycle covers all
index pairs for forward and backward Euler, implicit midpoint, trapezoid,
two-stage Radau IIA, two-stage Gauss and RK4. The last block changes the
coefficient of $\sqrt{3}$ in the upper off-diagonal Gauss entry from
$-2/12$ to $-1/12$. Both off-diagonal residuals then have zero rational
part and nonzero radical part.

Bits 0 through 5 of `flags` indicate nonnegative margins in column order.
Bit 6 indicates equal energies. Bit 7 requires both matrix residual
coordinates to vanish.

## Exactness and validation

The vector multiplication instruction forms a signed 64-bit product from
the low signed 32-bit halves of each lane. The generated domain bounds
every factor.

* With $w=x+iy$, $|w|<23$. The RK4 polynomial is
  $6144+1536w+192w^2+16w^3+w^4$ after scaling. Its magnitude and those
  of all Horner intermediates are below 620,000. Even the sum of two
  squared components is below $2^{40}$.
* The sequence has $|t|\le1024$, $1\le d\le1024$ and
  $|q|,|p|\le128$. Hence $|u|,|v|\le2^{22}$ and $D\le5\cdot2^{20}$.
  Both step numerators and both scaled initial coordinates have absolute
  value at most $2^{30}$. Energy sums are at most $2^{61}$.
* All scaled tableau coordinates have absolute value at most 12.
  The two matrix residual coordinates are bounded by 432.

The scalar RK4 calculation uses an expanded real and imaginary polynomial.
The vector kernels use complex Horner evaluation. The untimed verifier
accumulates complex powers, checks the simplified boundary polynomials,
substitutes the new coordinates into both implicit midpoint equations and
compares matrix entries to a separate table. It flips each of 64 bits in
each output at rows 0, 7 and 32,770, restoring the original word after
each trial. All 2,688 faults per backend must fail the row identities.
The verifier then compares all output columns byte for byte. The
[Python cross-check](../tests/native.py) evaluates the dump against the
rational certificates in the repository.
