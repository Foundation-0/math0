# Stochastic martingale certificates

Check a discrete process one information set at a time. The Python verifier uses
integers and reduced fractions throughout. It checks 163 worked examples, including
cases where looking one step ahead or rounding a probability reverses the conclusion.
The C11 kernels compute path sums, maxima, crossing counts and predictable increments
on fixed-point trees.

## Run the checks

Python 3.10 or later suffices for the rational verifier. The native targets use
a Linux C11 toolchain, make and the address and undefined-behavior sanitizers.
The checksum target uses `sha256sum`. No packages or downloads are required.
The build sets `OMP_NUM_THREADS=1`. `WEIGHTS=0`.

```sh
python3 -I -B verify.py                         # bundled certificates
python3 -I -B verify.py data/certificates.jsonl # explicit input
make check                                     # checksums, three test modes, sanitizers
make bench                                     # single-thread throughput
```

`make check` runs 60 unit tests in each of `-I -B`, `-I -O -B` and `-I -B -W error`.
Each pass also reproduces the data byte for byte, rejects **1,065/1,065** distinct
corruptions and kills **154/154** source mutations. The mutation runner loads one
changed module at a time and runs its unit tests. A stale edit, failed import or
failing baseline aborts the run. The corruption suite changes well-formed records
and requires a verification error. Separate tests cover malformed input.

## A four-leaf example

Run from the repository root. At time one the first two leaves have reached 2,
so they stop. The other two continue to the horizon.

```sh
python3 -I -B - <<'PY'
import sys
from fractions import Fraction as Q
sys.path.insert(0, "src")
from martingale.finite import Filtration

tree = Filtration([Q(1, 4)] * 4, [[0]*4, [0,0,1,1], [0,1,2,3]])
x = [[1]*4, [2,2,0,0], [4,0,0,0]]
tree.check(x)
m, a = tree.decompose(x)
tree.check_decomposition(x, m, a)
print(tree.optional(x, [1,1,2,2]))  # 1
print(tree.ville(x, 2))             # (1/2, 1, 1) as fractions
PY
```

Each row is a time and each column an outcome. Equal labels in a row form an
atom. The partitions must refine a single initial atom. Leaf masses are positive
and sum to one. A process must be constant on each current atom. The verifier
compares its value with the mass-weighted mean at the next time on that atom.
Use `tree.check(x, "submartingale")` or `"supermartingale"` for a one-sided test.

## Exact results

| Example | Verified result |
|---|---|
| Fair tree above, first crossing of 2 | $E[X_\tau]=X_0=1$. Both Doob and Ville attain $2P(\max X_t\ge2)=1$. |
| Same tree, quadratic maximum | $E[(\max X_t)^2]=11/2\le 4E[X_T^2]=16$ |
| Two-step submartingale starting at 4 | $A_1=1/6$ and $A_2=(1/3,1/3,1/2,1/2)$. The terminal mean is $53/12$. |
| Fair ruin walk starting at 2 with barriers 0 and 5 | Upper hit probability $2/5$, mean duration $6$, mean duration censored at 6 steps $137/32$ |
| Six fair unit increments | $P(X_6-X_0\ge3)=7/64\le e^{-3/4}\le128/269$ |
| Even-money wager with $p=2/3$ | $f^*=1/3$, $g(f^*)-g(1/2)\ge1/64$, $f_{\rm zero}=(\sqrt5-1)/2$ |

**Decomposition and stopping.** Conditioning the identity $X=X_0+M+A$ forces
$\Delta A_t=E[\Delta X_t\mid\mathcal F_{t-1}]$. This fixes both components
uniquely when $M_0=A_0=0$. The verifier checks predictability, reconstruction and
fairness separately. It checks every event $\{\tau=t\}$ and rechecks the whole
stopped process. Generic stopping times must lie in the supplied finite horizon.

**Ruin and doubling.** For the fair walk from $a$ to 0 or $N$, the stopped
linear and quadratic martingales give $NP(\text{upper})=a$ and
$N^2P(\text{upper})-E[\tau]=a^2$. A block of $N$ up steps forces absorption,
so $P(\tau>kN)\le(1-2^{-N})^k$. This justifies the limit and gives
$E[\tau]=a(N-a)$. The code also checks the first-step equations and finite
stopped moments. In contrast, doubling until the first win earns 1 except on
the all-loss prefix of probability $2^{-n}$, where it earns $1-2^n$. Each
truncated mean is zero. For any fixed cutoff above 1, the absolute tail
expectation eventually equals $1-2^{-n}$. Uniform integrability fails and the
almost-sure limit has mean 1.

**Maxima and concentration.** Doob and Ville require nonnegativity and a positive
threshold. The quadratic check uses $Y=\max X_t$ and $E[Y^2]\le2E[YX_T]$
for nonnegative submartingales. Only the zero process attains the factor 4 on
a finite tree. For a nonzero process the integrated crossing inequality is strict
near threshold zero. A test approaches the sharp constant by raising each live
peak $x$ to $rx$ with probability $1/(2r-1)$ and freezing at $x/2$ otherwise.
For $r>1$ the second-moment ratio tends to $2(r+1)/(2r-1)$ as the horizon
grows, then to 4 as $r$ decreases to 1.

For a supermartingale with $|\Delta X_t|\le b_t$, the one-sided Azuma–Hoeffding
check counts $X_T-X_0\ge d$ and bounds $e^{-u}$ with
$u=d^2/(2\sum b_t^2)$. It sums positive terms of $e^u$, bounds the remainder
by a geometric series and takes reciprocals. For $u>T/2$ the event is impossible
by Cauchy–Schwarz. The simple enclosure $[0,1/(1+u)]$ then suffices.

**Kelly growth.** For $1/2<p<1$ and $0\le f<1$,
$g(f)=p\log(1+f)+(1-p)\log(1-f)$ is strictly concave.
Its derivative $(2p-1-f)/(1-f^2)$ gives the unique optimum and an integrated
lower bound on the loss from overbetting. Odd powers of $(x-1)/(x+1)$ with
a geometric tail enclose each log after range reduction.
For $p=m/n$ the positive break-even point is the unique root above $f^*$ of
$(1+f)^m(1-f)^{n-m}=1$. Each record isolates it between adjacent multiples
of $2^{-24}$. It cannot be a rational $b/d$ in lowest terms with $0<b<d$,
since both $d+b$ and $d-b$ are coprime to $d$. The polynomial and interval
specify the zero exactly.

## Failure witnesses

On a fair one-step walk from 0 to $-1$ or $1$, stopping at 0 on the losing
leaf and at 1 on the winning leaf fabricates a mean of $1/2$. The initial atom
cannot distinguish the leaves. Transferring the same walk to $A$ while
setting $M=0$ preserves the sum but fails predictability.

The rounding examples use a rare gain $R$ and an ordinary loss of 1. They round
each mass, each product and the final sum to nearest with ties to even. The
last column adds ten rounded tenths at the same precision.

| Format | $R$ | Exact mean | Rounded mean | Ten tenths |
|---|---:|---:|---:|---:|
| binary32 | 11337728 | $2^{-32}$ | $-2^{-24}$ | $8388609/8388608$ |
| bf16 | 172 | $2^{-16}$ | $-2^{-8}$ | $129/128$ |

The simulator handles zero and the common normal exponent range. It excludes
subnormals, infinities and NaNs.

## Native scope and measurements

[The C interface](csrc/kernel.h) uses time-major signed 64-bit increments,
a common fixed-point scale and equal-mass leaves. Rational laws can be expanded
by multiplicity when their common denominator is manageable. `mc_paths` includes
time zero in the peak and returns the terminal sum and crossing count. It rejects
overflow of any prefix or the final sum. `mc_drift` checks sorted, refining parent
labels, adapted increments and the claimed mean on each parent. The scale must
represent every drift exactly. Two-limb reductions preserve cancellation.

The build uses `-std=c11 -O3 -Wall -Wextra -Werror`. On supported x86 builds
runtime dispatch selects AVX-512F, AVX2 or scalar. The Python oracle uses
unbounded integers and fractions and shares no kernel code. On a machine with
both vector paths, 389 path cases and 207 drift cases across four selectors
(including automatic dispatch) gave **2,384 comparisons with zero bit differences**
per test mode. These include overflow and rejection checks and all 51 tree records.

One run of `make bench` on 16,384 paths of 14 fair steps produced 4,944 crossings
of level 4. Each entry is the median of nine batches. Rates include the native
call and exclude allocation and input preparation. Results vary by machine.

| Path through the kernel | Sums and maxima, Mpaths/s | Speedup | Drift, Mpaths/s | Speedup |
|---|---:|---:|---:|---:|
| Scalar | 25.46 | 1.00× | 31.50 | 1.00× |
| AVX2 | 172.08 | 6.76× | 40.75 | 1.29× |
| AVX-512F | 304.32 | 11.95× | 39.86 | 1.27× |

## Record format and integrity

[The corpus](data/certificates.jsonl) contains 51 trees, 16 concentration
examples, 54 ruin walks, 13 doubling horizons, 24 Kelly comparisons, two rounding
examples and three anticipation witnesses. Each line is a JSON object with a
`kind`. Rational fields are reduced strings such as `"0"` or `"-3/5"`. Labels
and times are integers. The reader rejects duplicate keys, unknown fields and
floating-point tokens. It limits a line to 65,536 bytes, a rational component
to 100 digits and an explicit tree to 256 leaves and 64 steps. The Python
library can also be used directly for larger examples.

`generate.py` constructs the examples independently of the verifier. Run
`make generate` to replace the data intentionally. `SHA256SUMS` covers every
tracked file except itself. Stage new paths before running `make manifest`.
The [Apache 2.0 license](LICENSE) applies throughout.
