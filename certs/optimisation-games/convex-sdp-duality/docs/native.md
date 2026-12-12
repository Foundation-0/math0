# Integer batch kernels

The public C interface is in [kernels.h](../csrc/kernels.h). Each batch contains
one or more instances of the same order $1\le n\le 10$. Allocate separate
input and output buffers of signed 64-bit words. A plane contains one word
per instance. Entry $i,j$ of matrix $m$ in instance $b$ has zero-based input
offset `(m*n*n + i*n + j)*count + b`. Use the same layout within output
matrices. The caller owns the buffers and must provide their full capacity.

| Input | Planes | Requirements |
| --- | ---: | --- |
| $X,S,C$ in sequence | $3n^2$ | Symmetric, full storage |
| $T$ | $n^2$ | Any square matrix |

All entries must lie in $[-8192,8192]$. To use fixed point, interpret each
input as a numerator divided by $D=2^f$. Each output is an integer numerator
with the following implicit denominator. No rounding or shifting takes place.

| Output in storage order | Planes | Denominator |
| --- | ---: | --- |
| $TXT^\top$ | $n^2$ | $D^3$ |
| $XS$ | $n^2$ | $D^2$ |
| $\langle C,X\rangle$ | 1 | $D^2$ |
| Leading determinants of $X$, then its PSD flag | $n+1$ | $D^k$ for order $k$, flag unscaled |
| Leading determinants of $S$, then its PSD flag | $n+1$ | $D^k$ for order $k$, flag unscaled |

A flag of one certifies PSD. Complementarity requires the entire $XS$
block to vanish. The caller can use $C=S$ to obtain the trace of that product.

Only `SDP_OK` licenses use of the output. The kernel rejects invalid sizes,
null pointers, unsupported paths, out-of-range entries, asymmetric inputs and
overflow. Discard the whole batch on error. In particular the entry bound
guarantees safe products, but a minor can still exceed the 64-bit range.
For example, $8192I_5$ has determinant $2^{65}$.

## Semidefinite boundary

Strictly positive leading principal minors certify positive definiteness.
Nonnegative leading minors alone are insufficient for PSD. For instance
$\operatorname{diag}(1,0,-1)$ has leading minors $1,0,0$.

For each nonzero pivot $p$ the fraction-free Bareiss update of the trailing
block is $(p a_{ij}-a_{ik}a_{jk})/q$, where $q$ is the previous nonzero
pivot or one at the start. The determinantal identity for bordered minors
makes the division exact. The numerator uses signed 128-bit arithmetic.
Each quotient must fit a signed 64-bit word before use as another operand.

Until rejection the trailing block is a positive multiple of the Schur
complement. A negative pivot rules out PSD. A zero pivot with a nonzero
off-diagonal entry gives a negative two-by-two minor of that block.
The code then uses row pivoting to recover any remaining leading determinants.
A zero residual row instead permits deletion of its row and column.
All later leading determinants of the original matrix vanish, and the
remaining block must still be tested.

## Dispatch and verification

On x86-64, compilers with the required intrinsics and target attributes build
three implementations. `SDP_AUTO` checks CPU support and selects AVX-512F,
AVX2 or scalar, in that order. Other platforms need a C11 compiler with
`__int128` and use the scalar implementation. Define `SDP_SCALAR_ONLY` to
exclude both vector paths. Explicitly requesting an unavailable path returns
`SDP_UNAVAILABLE`.

SIMD lanes handle eight or four independent instances. The product kernels
and the first Bareiss step use signed 32-by-32 multiplies into 64-bit lanes.
Every factor is either an input or an entry of $TX$, bounded by
$10\cdot8192^2<2^{31}$. Even the triple product sums are smaller than
$2^{46}$ in magnitude. Subsequent pivot decisions, wide divisions and the
last incomplete group of instances use scalar arithmetic.

After building, run

```sh
OMP_NUM_THREADS=1 python3 -I -B src/native.py --bench
```

The independent Python oracle uses unbounded integers, cofactor expansion
and the all-principal-minors criterion. It compares 47,374 output words on
1,290 deterministic problems per supported path, including automatic
dispatch. It writes the bitwise complement of each expected word before
every call so a missed store also fails. The unit tests independently
exercise all 729 symmetric ternary matrices of order three, pivot
degeneracy, fixed-point scaling, large intermediates and invalid inputs.

The optional benchmark checks a second batch of 2,049 order-four problems
before timing. It reports median wall time across five samples. Each
sample evaluates the Python batch once or calls a native path 50 times
and divides by 50. Native times include input validation, dispatch and
the foreign-function call. Both sides exclude input generation and
comparison. Native buffers are prepacked and reused. Python constructs
fresh results and checks additional principal minors. Ratios against
Python measure these two implementations of the same output contract.
Ratios against scalar C isolate the effect of SIMD more closely. Peak
resident memory covers the full harness process including validation.

## Rational certificate checker

The [pair checker](../csrc/pair.c) is a separate C11 implementation with
no dependence on the batch code. It receives a flat vector of signed
64-bit numerators and a common positive denominator $D$. Both $D$ and
the absolute value of each numerator are limited to $10^7$. Orders range
from 1 to 16 with at most 160 equality constraints. The layout is
$A_1,\ldots,A_m,b,C,X,y,L_X,d_X,L_S,d_S,p,d$ in row order.
The final scalars are the claimed primal and dual objectives.

The C implementation recomputes the affine constraints, constructs the
slack, checks both unit lower factors and their diagonal weights, and
verifies both objectives. It compares the factor reconstructions after
scaling by $D^3$ and the objective equations by $D^2$. In optimality mode
it also computes the full complementary product and checks zero gap.
All accumulated quantities have magnitude at most
$16^2(160+1)(10^7)^3<2^{86}$, within signed 128-bit range.

[The adapter](../src/crosscheck.py) translates already parsed records into
these minimization problems.

* The three ordinary SDPs and the compressed problem use optimality mode.
  The gap pair and the strict interior point paired with the limiting
  dual in the unattained example use feasibility mode.
* The five rational graph programs negate their maximizing objectives and
  multipliers. The theta program has one equality per edge in addition
  to its trace constraint.
* Six Gram identities use one equality per coefficient and zero cost.
  For the Motzkin separator the matrix is the full moment matrix.
  The constraints fix its diagonal and a diagonal cost evaluates the
  moment pairing using the even exponents of the polynomial.

The C layer consumes matrices. Python parses JSON, identifies the problem
and checks the symbolic reductions. A valid alternative
rational witness may exceed the native size limits. The Python verifier
can be used alone for such a record.
