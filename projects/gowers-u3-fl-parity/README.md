# What a character test misses

Take the four values $(1,1,1,-1)$ on the binary square. Every three-dimensional cube has product one. The four Walsh coefficients, after division by four, are $(1,1,1,-1)/2$. Their eighth powers add to $1/64$.

A linear character gives one on both sides. Testing every character would still miss the error.

## The cube and the spectrum

Write $N=2^d$, let $W$ be the unnormalized Walsh transform, and let $U_2$ and $U_3$ count the weighted squares and cubes with all base points and directions included. For every integer-valued function in every dimension,

$$
\sum_s W_f(s)^4=N U_2(f),\qquad
\sum_{h,s} W_{\Delta_h f}(s)^4=N U_3(f).
$$

The factor is easy to check. The normalized fourth moment divides by $N^4$ and the square average divides by $N^3$. One power of $N$ remains.

A quadratic phase has constant second derivatives, so each third derivative is one. For the phase with exponent $x_1x_2+\cdots+x_{2m-1}x_{2m}$, splitting off the first pair gives $W_f=2^m f$. This gives the whole table without listing the cubes.

| Dimension | $\|f\|_{U^2}^4$ | $\|f\|_{U^3}^8$ | Walsh eighth moment | Ratio |
| --- | ---: | ---: | ---: | ---: |
| 2 | 1/4 | 1 | 1/64 | 64 |
| 4 | 1/16 | 1 | 1/4096 | 4096 |
| 6 | 1/64 | 1 | 1/262144 | 262144 |

## Which sign goes where?

For integer matrices of orders two through four, expand $\det(tI+uS)$ in the two variables. The coefficient of $t^{d-k}u^k$ is $e_k$. The trace formulas compute $k!e_k$, so no integer division enters the proof.

For $I+\lambda S$, start at $B_0=I$ and take $B_k=e_k I-SB_{k-1}$. The interior coefficients telescope and the last one is $SB_{d-1}=\det(S)I$. For $\lambda I-S$, put $M_k=(-1)^kB_k$. Then

$$
M_k=SM_{k-1}+(-1)^k e_k I,\qquad M_d=0.
$$

Subtracting every coefficient already fails on the two by two identity. It gives $-2I$ at the second step.

## What survives modulo two?

Write the even and odd permutation sums as $E$ and $O$. The permanent is $E+O$ and the determinant is $E-O$. Their difference is exactly $2O$. The same permutation tables serve both matrix arguments.

The order-two Hadamard matrix has permanent zero and determinant $-2$. The all-ones matrix reverses which value vanishes. In order three, putting twos on the diagonal and ones elsewhere gives 16 and 4. For every positive binary dimension the Walsh matrix has Gram matrix $2^d I$, which reduces to zero modulo two.

## Checking the proofs

The standalone module uses only the initial library in version 4.36.0. The integer arithmetic and polynomial normalizer are adapted from the Coxeter 600-cell study’s `Poly.lean` (Git blob `efbc08f13a3669febd8becc8aa48bab2f9ec9add`). The companion file checks the axiom dependencies of every theorem.

The independent verifier regenerates the adjacent certificate with integer and rational arithmetic. It checks both matrix products, sums the eight vertices directly through dimension four, and checks constant second derivatives through dimension six. The certificate records the incorrect formulas that the examples reject.
