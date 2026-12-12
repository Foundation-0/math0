# Cut rank and modular quantization

Run from this directory with Python 3.11+ (standard library) and a C11 compiler.

```sh
export CUDA_VISIBLE_DEVICES="" WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1
export ENGINE_BIN="$(mktemp -d)"
cc -std=c11 -O3 -Wall -Wextra -Werror tensor.c -o "$ENGINE_BIN/tensor" -lm
python3 -I -B test.py
python3 -I -B oracle.py 32 4 1/16 16
python3 -I -B coding.py --budget 2080
```

## Certified shared-index cuts

OpenAI, [*Arithmetic tensor geometry*, December 11, 2026, Theorem 2.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L473),
`thm:robust-cut-rank` (verbatim LaTeX).

```tex
\begin{theorem}[Rank under a norm error and a divisible error]
\label{thm:robust-cut-rank}
Let \(Y\) be a product of shared indices. Suppose
\[
 Y=Z+G+E,\qquad Z\in 2^{-b}\Z\ \text{entrywise},\quad
 G\in 2^q\Z\ \text{entrywise},\quad
 \|E\|_F\le \epsilon\|Y\|_F
\]
for integers \(b\ge0\), \(q\ge1\) and \(0\le\epsilon<1\).
Fix a cut and let \(r\) be the rank of the flattening of \(Y\).
Then the rank \(R\) of the flattening of \(Z\) satisfies
\[
 R\ \ge\
 (1-\epsilon^2)r\,
 \frac{q-\log_2\bigl(1+\epsilon/\sqrt{1-\epsilon^2}\bigr)}{q+b}.
\]
\end{theorem}
```

For a cut, multiply the dimensions of the crossing shared indices to obtain
`r`. The nonzero part of its flattening consists of identical blocks of
`I_r`. The same rank and relative norm error apply when a witness is repeated
on those blocks. The theorem concerns these products only.

`oracle.py r q epsilon max_b` accepts an exact rational tolerance and reports
changes in either bound as the denominator budget increases. The Python API
`lower_rank(r,b,q,error2)` takes **squared** relative error. It encloses the
logarithm by integer square root and repeated squaring with outward rounding,
increasing precision until both endpoints imply the same integer ceiling.
It also applies the observation after the theorem that rank is at least one.
The C command `tensor bound r b q epsilon_num epsilon_den` returns the raw
real expression in long double for screening. Use Python for certification.

The witness uses the paper's $A_{ij}=L^{i-j}$ example after
`modular:thm:diagonals`. Take $L=2^q$, split a retained prefix into contiguous
blocks of width $1+\lfloor b/q\rfloor$ (possibly a shorter last block), and
put $A$ on each diagonal block of $Z$. Cancel its strictly lower triangle
with $G$. The upper triangle contributes squared error
$\sum_{d=1}^{h-1}(h-d)2^{-2qd}$ per block of length $h$. Each dropped
diagonal contributes one. Each retained block costs one rank.
`frontier` keeps the cheapest feasible rank from all such widths and prefixes.
`witness(r,witness_b,q,keep)` materializes the reported $Z,G,E$ as fractions.
`tensor witness r witness_b q keep` independently emits $2^b Z$ as integers
for $1\le r\le256$, $0\le b\le30$, $1\le q\le30$.

At $r=32$, $q=4$, $\epsilon=1/16$, the lower and achieved ranks coincide.

| Fractional bits $b$ | Certified minimum rank | Witness relative error squared |
| ---: | ---: | ---: |
| 0 | 32 | 0 |
| 4 | 16 | 1/512 |
| 8 | 11 | 2693/1048576 |
| 12 | 8 | 197121/67108864 |
| 16 | 7 | 210306563/68719476736 |

At $b=6$ the lower bound is 13 and this construction needs 16. An open
gap makes no optimality claim. Large powers in $Z$ and $G$ can make sharp
rank witnesses expensive to store. The denominator exponent alone omits
magnitude, signs and wrap positions.

## Empirical codec for general matrices

`tensor encode m n f b q rank modular` reads exactly $mn$ signed integer
samples $X$ in row order on standard input. The target is $Y=2^{-f}X$.
For each rank term it writes an integer column $u$ and row $v$ on two
successive lines, then writes $m$ rows of wrap counts $W$. Decode as
$2^{-b}\sum uv^T+2^qW$. The Python interface is
`coding.encode(samples, f, b, q, rank, modular=True)`. Use dimensions
1–256, samples with magnitude at most $2^{26}$, $0\le b\le f\le12$,
$1\le q\le10$, rank from zero to $\min(m,n)$ and modular flag 0 or 1.

```sh
printf '1024 512 256 128\n' | "$ENGINE_BIN/tensor" encode 2 2 10 6 4 1 1
python3 -I -B coding.py --spikes 0 --budget 4128
python3 -I -B coding.py --jitter 2048 --budget 7200
python3 -I -B coding.py > sweep.csv
```

Center the residual modulo $2^q$ before and after each term when wraps are
enabled. Seed with the row containing its largest absolute value. Alternate
five bounded integer least-squares updates per factor pair, rounding ties
away from zero. Rank is a factor budget. The number of independent terms
may be smaller. Both versions use exact integer arithmetic.

The CSV sweep fixes $f=10$, tests $q=2,3,4,5$, $b=4,6,8,10$ and ranks
0, 1, 2, 4, 8, with and without wraps. It also tests signed symmetric
uniform quantization at 2–16 bits and every positive truncation rank of
a one-sided Jacobi SVD. SVD fitting uses floating point. For every method
the decoded squared relative Frobenius error is evaluated as a fraction.
`--budget` returns the best observed point per method within a cap in bits.

The payload model assumes known dimensions, input scale and method.
Uniform stores its exact integer peak in 32 bits. SVD stores $U\Sigma$ and
$V$ as binary32 plus a 32-bit header. Integer factors use a 32-bit header
and $1+\lceil(b+q)/2\rceil$ bits per coefficient. For a nonempty wrap list,
add 17 count bits, 6 width bits, and per nonzero
$\lceil\log_2(mn)\rceil$ position bits plus a sign and the maximum magnitude
bit length. These are packed bit counts. Text I/O is for inspection.

With seed 41 the structured source is a rank-two sum of integer outer
products plus bounded noise. The dense source uses independent random signs,
mantissas and a capped geometric distribution of binary exponents. Both
receive 16 signed spikes of magnitudes 8, 16, 32 or 64 at distinct positions,
favoring aligned wraps. `--jitter` perturbs these spikes by up to the specified
number of input units. All matrices are synthetic $32\times32$ examples.
No shared-index bound or inference about trained weights applies here.

| Source | Bit cap | Wrap $(b,q,R)$ | Wrap bits | Relative error | Uniform | SVD32 | Factors without wraps |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| Structured | 2080 | (10,2,2) | 1207 | 0.002566 | 0.631011 | 0.859174 | 0.477660 |
| Dense heavy tail | 6176 | (10,2,8) | 4487 | 0.095183 | 0.127390 | 0.510571 | 0.260090 |
| Dense heavy tail | 7200 | (10,2,8) | 4487 | 0.095183 | 0.087502 | 0.510571 | 0.260090 |
| Structured, no spikes | 4128 | (10,2,8) | 3616 | 0.005056 | 0.138596 | 0.004817 | 0.005056 |

At two scalar bits the structured example strongly favors wraps. On the dense
sample uniform overtakes this rank-limited search at seven bits. With no
spikes, rank-two SVD wins the last comparison and both integer methods
choose zero wraps. These crossovers depend on the rank grid and header model.
