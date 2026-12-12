# Integer kernels

The verifier exhausts the declared grids. Each point occupies one signed
64-bit lane. The scalar, four-lane and eight-lane kernels share the arithmetic
in [kernels.h](kernels.h). Runtime CPU checks in [backends.h](backends.h)
select the supported paths. A partial SIMD block uses the scalar kernel.

## Chebyshev scaling

Use $x=t/d$ for every integer $-d\le t\le d$. Test $d=3$ through degree 16
and $d=4$ through degree 15, starting at degree 1. The forward recurrences
for $F_k=d^k T_k(x)$ and $H_k=d^{k-1} U_{k-1}(x)$ both use
$V_{k+1}=2tV_k-d^2V_{k-1}$ with seeds $(1,t)$ and $(0,1)$.
The fourth output is the Pell residual

$$
F_n^2 - ((t^2-d^2)H_n)H_n - d^{2n}.
$$

The product order matters at $t=\pm4$ and $n=15$ where $H_n^2$ exceeds
the signed range. The first multiplication gives zero there. All Pell
terms have magnitude at most $d^{2n}\le 2^{60}$.

Let $c_k=k+1$ for $3\mid k$ and $c_k=-(k+1)$ otherwise.
Starting with $b_{n+1}=b_{n+2}=0$, sweep down from $n$ to 1 using

$$
b_k=c_k d^{n-k}+2t b_{k+1}-d^2 b_{k+2}.
$$

The third output $c_0 d^n+t b_1-d^2 b_2$ equals $d^n\sum c_k T_k(x)$.
The independent reference expands $(t+z)^k$ with $z^2=t^2-d^2$ and
sums the even part directly. The odd part divided formally by $z$ gives
$H_k$, including at the endpoints.

## Legendre and Jacobi scaling

Take $d=4$ and all 81 ordered pairs $(t/d,u/d)$ on the same grid.
Write $G_k(t)=S_k P_k(t/d)$, with $P_k$ from the specified family.
For $G_{-1}=0$ and $G_0=1$ use

$$
G_{k+1}(t)=(A_k t+B)G_k(t)-C_k G_{k-1}(t).
$$

| Family | Kernel degrees $n$ | $S_k$ | $A_k$ | $B$ | $C_k$ |
|---|---|---|---|---|---|
| Legendre | 0–7 | $d^k k!$ | $2k+1$ | 0 | $k^2d^2$ |
| Jacobi $(1,0)$ or $(0,1)$ | 0–4 | $d^k(k+1)!(2k-1)!!$ | $(2k+1)(2k+3)$ | $+d$ or $-d$ | $k(k+1)(2k-1)(2k+3)d^2$ |

The first four outputs give $G_n$ and $G_{n+1}$ at both inputs.
With $R_k=S_n/S_k$, the fifth is $K=\sum_{k=0}^n w_k G_k(t)G_k(u)$.
The weights are $(2k+1)R_k^2$ for Legendre and
$(k+1)(2n+1)(2n+3)R_k^2/(n+1)$ for either Jacobi family.
In both cases $w_n=A_n$ and $w_k=A_k \prod_{j=k+1}^n C_j$.
The three-term recurrence thus telescopes to give zero in the last output

$$
(t-u)K-G_{n+1}(t)G_n(u)+G_{n+1}(u)G_n(t).
$$

The independent reference computes $G$ by the Jacobi binomial expansion
and divides the determinant by $t-u$ exactly. On the diagonal it
differentiates the expansion in $t$ and evaluates
$G'_{n+1}G_n-G'_n G_{n+1}$. This checks the kernel even when the residual
vanishes trivially.

## Arithmetic and measurement

Each narrow multiply widens signed 32-bit inputs into 64-bit lanes.
For Chebyshev the largest input bounds follow from
$|F_k|\le d^k$ and $|H_k|\le k d^{k-1}$, with $k<n$ on the narrow
$H$ path. For the two CD grids, the largest $|G_k|$ entering a narrow
multiply for $k\le n$ is 82,575,360 for Legendre and 16,128,000 for
Jacobi. The last step can exceed 32 bits. Full products combine three
32-bit limb products modulo $2^{64}$ and need no extension beyond AVX-512F.

The largest absolute kernel on these grids is 436,396,165,064,294,400.
Multiplying by $|t-u|\le 8$ stays within signed 64 bits.
The sanitizer build checks each scalar operation on the complete input
set, including reference intermediates and fault cases. Defining
`CHECK_RANGES` checks both inputs to every scalar narrow multiply as well.
The bounds and plans apply only to these grids, degrees and coefficients.

Each plan runs with tails of length 0 through 7 and a guard past the
last output. The comparison covers every output bit. Fault tests flip one
bit per output column and independently change two plan entries per
backend and plan. The benchmark reports the median of seven rounds in
rotating backend order. Each timing covers 64 batches of 4,099 points
after a warmup. Plan construction and reference checks run outside the
timed interval. Speedups divide the scalar median by each SIMD median.
