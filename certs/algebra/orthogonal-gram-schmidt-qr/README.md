# Orthogonalisation, QR and least squares

The Läuchli matrix has rank three for every nonzero $\varepsilon$. At $\varepsilon=2^{-13}$ in binary32 and $2^{-27}$ in binary64, the Gram matrix in the normal equations rounds to nine ones. Cholesky stops at the second pivot. Classical Gram–Schmidt (CGS) on the original columns produces second and third columns with inner product nearly $1/2$.

This repository gives exact rational certificates for the underlying identities and replays the floating-point failures one operation at a time. Each verifier implements its arithmetic independently of the corresponding generator.

## Reproduce

```sh
make check
```

Use Python 3.10 or later with its standard library, Make, `cmp`, `sha256sum` and a C11 compiler with address and undefined-behaviour sanitizers. On x86 the compiler must support per-function instruction targets and runtime CPU feature checks. The scalar path runs on every build.

`make check` sets `OMP_NUM_THREADS=1`, checks `SHA256SUMS`, regenerates the records under `build/` and compares every byte. It runs the Python producers and checks with `-I -B`, `-I -O -B` and `-I -B -W error`, tests the native kernels with and without sanitizers, injects faults and benchmarks all available backends. `make regenerate` explicitly replaces the datasets and their hashes. `make bench` repeats the native checks and timings.

| Dataset | Rows | Contents |
| --- | ---: | --- |
| [exact.jsonl](data/exact.jsonl) | 152 | 72 Gram–Schmidt and least-squares problems, 32 reflections, 24 pairs of QR factorisations |
| [obstructions.jsonl](data/obstructions.jsonl) | 59 | Two Läuchli cases and 57 three-column problems with increasing condition number |
| [kernels.jsonl](data/kernels.jsonl) | 4,099 | Eight-dimensional integer vectors, three basis columns and 20 signed outputs per problem |

Exact rational matrices use rows and reduced fraction strings. Cleared coefficients are integers. Floating-point matrices and native input bases use columns. The floating-point records encode each value in hexadecimal.

## Rational certificates

[generate.py](generate.py) computes classical and modified Gram–Schmidt (MGS) separately. CGS projects the input column $a_j$ onto each $q_i$. MGS updates all remaining columns after each projection. Their coefficients agree over $\mathbb Q$ because

$$
q_i^\top\left(a_j-\sum_{k<i}q_k r_{kj}\right)=q_i^\top a_j.
$$

For full column rank, each squared length $d_i=q_i^\top q_i$ is positive. Dividing the identity by $d_i$ and proceeding by induction gives the same $Q$ and unit upper triangular $R$ without square roots. [verify.py](verify.py) checks both recurrences, $A=QR$, $Q^\top Q=D=\operatorname{diag}(d_i)$ and exact agreement. With $s$ the least common denominator, $B=sA$, $U=sQ$ and $V=sR$, it also checks $UV=sB$ and $U^\top U=s(sD)$ in integers.

Since $\det R=1$, $\det(A^\top A)=\prod_j d_j$. The verifier independently expands the determinant by permutations. Each squared column length is $d_j+\sum_{i<j}d_i r_{ij}^2$, so multiplying gives Hadamard’s bound $\det(A^\top A)\le\prod_j\|a_j\|_2^2$. Equality forces every off-diagonal coefficient to vanish, precisely the mutually orthogonal case. Twelve cases attain equality and 60 are strict.

For least squares, triangular substitution solves $Rx^*=D^{-1}Q^\top b$. The verifier checks $A^\top(b-Ax^*)=0$. The cross term therefore vanishes for **every** $x$ in

$$
\|Ax-b\|_2^2=\|Ax^*-b\|_2^2+\|A(x-x^*)\|_2^2.
$$

Full rank makes the minimiser unique. Each record also supplies a trial $x$ and the exact squared error.

### Reflections and rotations

For $v\ne0$, $H=I-2vv^\top/(v^\top v)$ negates $v$ and fixes its orthogonal complement. The checks cover $H^2=H^\top H=I$, $\det H=-1$ and squared norm preservation.

An arbitrary rational column can have irrational length. The paired QR problems start with triangular columns whose partial lengths are rational. Appending an entry of magnitude $Lu/v$ to a vector of length $L$ gives length $Lw/v$ when $u^2+v^2=w^2$. Undoing rational plane rotations produces the inputs. Both the original columns and the active vectors used in elimination have rational lengths.

* Householder QR uses the active column $z$ and normal $z+\operatorname{sign}(z_1)\|z\|_2e_1$, taking the positive sign at zero.
* Givens QR uses the block $\left(\begin{smallmatrix}c&s\\-s&c\end{smallmatrix}\right)$ with $(c,s)=(x,y)/\sqrt{x^2+y^2}$. Its determinant is $+1$ and its second output is zero.

The verifier checks all 84 reflectors and 189 rotations in order, the eliminated entries, the full orthogonal factor and the upper trapezoidal factor. It compares the two thin factorisations up to diagonal signs. Every exact residual in these identities is zero.

## IEEE 754 rounding obstructions

For $A_\varepsilon=\begin{pmatrix}\mathbf 1^\top\\\varepsilon I_3\end{pmatrix}$, $A_\varepsilon^\top A_\varepsilon=\mathbf 1\mathbf 1^\top+\varepsilon^2 I_3$. The eigenvalues are $3+\varepsilon^2,\varepsilon^2,\varepsilon^2$. The verifier also certifies the degree-six polynomial identity $\det(A_\varepsilon^\top A_\varepsilon)=\varepsilon^4(3+\varepsilon^2)$ by exact evaluation at seven distinct integers.

Write $u=2^{-p}$ for unit roundoff with $p=24$ or $53$. At the two stated inputs, $0<\varepsilon^2<u$. The next number above one is $1+2u$, so round-to-nearest gives $1+\varepsilon^2\mapsto1$. The computed Gram matrix has rank one, determinant zero and Cholesky radicands $1,0$.

For computed columns $\widehat Q$, define $E=\max_{ij}|(\widehat Q^\top\widehat Q-I)_{ij}|$. All defects are evaluated **exactly** on the rounded columns. Entries below are rounded for display.

| Läuchli | CGS absolute inner product 2,3 | MGS absolute inner product 2,3 | MGS $E$ | CGS2 $E$ | Householder $E$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| binary32 | 0.499999983 | 2.10734e-8 | 8.63167e-5 | 9.50674e-8 | 1.92401e-7 |
| binary64 | 0.500000000 | 1.17757e-16 | 5.26836e-9 | 1.94782e-16 | 4.63565e-16 |

CGS leaves the same component $-\varepsilon$ in both unnormalised residuals. MGS projects the updated third column against the second. Its error in that pair falls below $2u$, while its largest error remains between $\varepsilon/2$ and $\varepsilon$.

### Separating MGS from a second pass

$$
A_d=\begin{pmatrix}1&2&0\\2&4+d&0\\0&0&1\end{pmatrix},
\qquad d=2^{-k}.
$$

The leading block has characteristic polynomial $t^2-(5+d)t+d$. Evaluating at $5$ and $5+d$ places its larger root $L$ between them. The other root is $d/L<1$, so $\kappa_2(A_d)=L^2/d$. For $4\le k\le17$ in binary32 and $4\le k\le46$ in binary64, the verifier checks

$$
\frac{(5+d)^2u}{8d}<E_{\rm MGS}<\frac{25u}{d},
\qquad E_{\rm CGS2}<2u,\qquad E_{\rm Householder}<8u.
$$

Thus the measured MGS loss lies between $\kappa_2u/8$ and $\kappa_2u$ throughout this sweep. At the last exponent in each format it is about 0.031235. These are bounds for these inputs and this operation order.

[obstructions.py](obstructions.py) rounds each multiply, add, subtract, divide and square root separately. Dot products accumulate from zero in index order. CGS2 (“twice is enough”) makes two classical passes before normalisation. Householder QR applies the stored reflectors in reverse order to the first three identity columns.

[verify_ieee.py](verify_ieee.py) replays 26,753 results using rational neighbours, exact midpoint comparisons and ties to even. For square roots it squares the midpoint before comparison. Each record includes a SHA-256 digest of the ordered results, one hexadecimal value per line with both signs of zero encoded as positive zero. All nonzero results are finite and normal. The verifier rejects a different trace even when the final columns agree.

## Integer kernels

For $d=v^\top v$ the [native engine](native/kernels.c) computes $y=dx-2(v^\top x)v$, $Q^\top Q$ and the projection inner products $Q^\top x$. For nonzero orthogonal columns the projection coefficients follow by dividing each inner product by its squared column length. The [C oracle](native/verify.c) materialises $dI-2vv^\top$, checks $\|y\|_2^2=d^2\|x\|_2^2$ and obtains inner products by polarisation. Python independently checks every row using unbounded integers.

Inputs satisfy $0<\|v\|_\infty\le127$, $\|x\|_\infty\le8192$ and $|Q_{ij}|\le2^{24}$. Every multiplication in the kernels has signed 32-bit factors. In particular $d\le129032$ and $2|v^\top x|\le16646144$. Products and sums use signed 64-bit lanes. The maximum scaled squared norm is $8\,938\,501\,802\,597\,285\,888<2^{63}$.

Runtime feature checks select scalar, AVX2 or AVX-512F. Each vector lane handles an independent case. Every available path must agree bit for bit with the oracle, including batches of lengths 0 through 15 and a 4,099-case batch with a scalar tail. The benchmark reports median process CPU time per case across seven samples of 2,048 calls on batches of 256. It rotates backend order and disables automatic vectorisation in the optimised build. Speedups compare each median with the scalar median on the same host.

Corruption tests cover every record and every output field. C flips each of 64 bits at a representative location for each of 20 output coordinates per backend and rejects four invalid inputs. [faults.py](faults.py) also injects eight Python faults and changes three kernels per available backend in temporary source copies. Each executable fault must be detected by the intended verifier.

[Apache-2.0](LICENSE)
