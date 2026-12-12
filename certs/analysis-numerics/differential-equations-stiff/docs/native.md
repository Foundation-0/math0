# Fixed-point batch arithmetic

[The C11 interface](../csrc/stiff.h) processes independent real modes of
a diagonal system. A lane stores an amplitude `u / S`, where the caller
chooses a positive fixed scale `S`. The input `x = -h λ` is an integer
between 0 and 32767. Each step truncates the following expression toward
zero in units of `1 / S`.

| Method | Expression before truncation |
| --- | --- |
| Backward Euler | $u/(1+x)$ |
| Crank–Nicolson | $(2-x)u/(2+x)$ |
| Two-stage Radau IIA | $(6-2x)u/(6+4x+x^2)$ |
| Constant-step BDF2 | $(4u-v)/(3+2x)$ |

BDF2 requires a supplied preceding value `v`. It sets `v` to the old
`u` at each step. All other methods ignore the history pointer. Exact
agreement means identical signed integers after **each** truncation.
The quantized trajectory may reach zero earlier than the rational one.

## Call contract

Pass distinct, nonoverlapping arrays of `n` valid `int64_t` elements.
Ordinary element alignment suffices. Empty calls permit null pointers.
The implementation checks the inputs even for zero steps, before writing
any output. Invalid arguments, unavailable instruction sets and range
errors have distinct return codes. Callers must provide sufficient storage.

```c
#include "stiff.h"

int example(void)
{
    const int64_t x[] = {0, 1000};
    int64_t state[] = {501, 501};
    int rc = stiff_step(STIFF_AUTO, STIFF_CN, 2, 1, x, state, NULL);
    return rc == STIFF_OK && state[0] == 501 && state[1] == -499;
}
```

The input bound is $L=2^{40}-1$ on both absolute amplitudes.
All three one-step factors have magnitude at most one. BDF2 with
$x\ge1$ has denominator at least five, so both amplitudes stay within
$L$. At $x=0$, define $w=(3u-v)/2$. Initially $|w|\le2L$.
For a truncated update $u'$, let $w'=(3u'-u)/2$.
Since $u'$ lies between zero and $(4u-v)/3$, $w'$ lies between
$-u/2$ and $w$. Thus $|w'|\le2L$ and $|u'|=|(2w'+u)/3|\le2L$ by
induction. Either BDF2 output may exceed the bound for starting a fresh
call. Use one multi-step call or allow headroom in the scale.

## Why vector division is exact

Scalar lanes use signed integer division. Vector lanes use the high half
of an unsigned product assembled from four 32-bit limb products with
carries. Let $a$ denote $|u|$ for a one-step method and $|4u-v|$ for
BDF2. Write $p/q$ for the absolute one-step factor or $1/(3+2x)$
for BDF2. The vector kernel computes

$$
k=\begin{cases}64 & q\le2^{24}\\72 & q>2^{24},\end{cases}
\qquad m=\left\lceil 2^k p/q\right\rceil,
\qquad d=\left\lfloor am/2^k\right\rfloor .
$$

Identity lanes bypass the multiplier. For $k=72$ only Radau can occur,
and $2^8p<2^{24}<q$. Thus $m$ fits in 64 bits for all remaining lanes.
Two base-$2^{32}$ division steps suffice to construct it. The scalar
products $ap$ also fit in signed 64 bits.

For one-step methods $a<2^{40}$ and $q<2^{31}$. For BDF2,
$a\le10L<2^{44}$ and $q<2^{17}$. In each case $aq<2^k$, so rounding
the multiplier up introduces an error strictly below $1/q$ in the
pre-truncation result. The next larger integer is at least $1/q$ away.
Hence $d=\lfloor ap/q\rfloor$. The sign follows from step parity for
a constant one-step factor and from the numerator at each BDF2 step.

## Stability margins and timing

`stiff_margin` evaluates $E(y)=|Q(iy)|^2-|P(iy)|^2$ on integer
$|y|\le127$. It clears denominators by squaring the common scale of
$P,Q$. With $t=y^2$, the signed outputs in enum order are
$t,0,t^2,-t,t^3(8-t)$, with scales $1,1,36,1,576$. In the last product,
$t^2$ and $t(8-t)$ each fit in signed 32 bits. Their product fits in
signed 64 bits. `stiff_nonnegative` checks the resulting batch.
A finite batch alone cannot certify a half-plane.

Automatic dispatch selects AVX-512F, AVX2 or scalar in that order.
The vector paths handle eight or four lanes and use scalar tails.
Compile with `-DSTIFF_SCALAR_ONLY` to omit the vector paths.
The benchmark uses a permutation of all 32768 rates and either one
step or 128 steps. It also times 128 complete evaluations of the RK4 margin.
It includes dispatch, validation and multiplier construction,
excludes initialization, and takes the median of seven process CPU
timings after one warmup. It
checks final output checksums across paths. Many stiff lanes truncate
to zero during this run. Every lane still executes every update.
For a single step, scalar division can beat both vector paths because
the multiplier setup cost applies to just one update.
