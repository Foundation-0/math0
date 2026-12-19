# Certificate definitions

Each JSONL record occupies one line. Rationals use reduced strings with
positive denominators. A polynomial lists its constant term first. The
native fixture uses only integers. The hashes in [SHA256SUMS](data/SHA256SUMS)
use paths relative to the repository root.

## Real roots

In [roots.jsonl](data/roots.jsonl), `chain` begins with $p,p'$. Each
subsequent entry is the negative Euclidean remainder over the rationals.
The producer computes the monic gcd separately. The checker reconstructs
each quotient by formal division from the leading end and checks the full
coefficient identity

$$p_{i-1}+p_{i+1}=q_i p_i,\qquad \deg p_{i+1}<\deg p_i.$$

The final divisor divides its predecessor. Its monic associate must be 1.
An integer calculation also eliminates leading terms by positive multiples
and compares primitive signed rows. For Chebyshev and Legendre inputs,
the checker substitutes the coefficients in the corresponding differential
equation and checks $p(1)=1$.

### Why the split counts work

Let $V(x)$ count changes in the nonzero signs of the chain. Adjacent
members cannot vanish together, since the recurrence would propagate
a zero to the terminal constant. At an interior zero of the chain the
two neighbors have opposite signs, so the local contribution stays one.
At a root of $p$, the derivative is nonzero. The first two signs change
from opposite to equal. Omitting the zero gives the right-hand value.
Thus $V(a)-V(b)$ counts the roots in $(a,b]$.

The initial interval is $(-R,R]$ with a power of two $R$ strictly larger
than the smaller verified bound. Its endpoint variations must match
`infinity`, computed from leading signs and degree parity. Each entry
`[x,V(x)]` in `cuts` bisects two currently adjacent endpoints. The checker
locates them by ordered insertion, evaluates all signs by integer power
sums, and requires both child counts to be nonnegative. They telescope
to the parent count.

The producer joins two adjacent leaves around an exact midpoint root.
The checker requires sorted, disjoint brackets with endpoints on the
verified grid, opposite nonzero signs, the requested width, and a variation
drop of one. Their total number must equal the drop from minus to plus
infinity. This last check excludes missing roots.

### Multiplicity and Descartes counts

For $p=(x-r)^m$, $m>1$, the raw chain has two entries. Its signs on the
left, at the root and on the right are

$$((-1)^m,(-1)^{m-1}),\quad (0,0),\quad (+,+).$$

The drop across the root is one even for even $m$, when $p$ has no
sign change. Away from repeated endpoints the raw chain can still count
distinct roots. A common factor can make **every** entry zero at an
endpoint, breaking the half-open convention.

| $p=(x-1)^2(x-2)$ | $0$ | $1$ | $3/2$ | $2$ | $3$ |
|---|---:|---:|---:|---:|---:|
| Raw $V$ | 2 | 0 | 1 | 0 | 0 |
| $V$ after dividing by $x-1$ | 2 | 1 | 1 | 0 | 0 |

The raw count on $(1,3/2]$ is $-1$. Division by $\gcd(p,p')$ leaves
each root once, so the half-open convention and sign-changing brackets
apply uniformly to the quotient. [Multiplicity records](data/multiplicity.jsonl)
store both chains and sign tables.

For $p(x)$ and $p(-x)$, `descartes` stores the coefficient variation and
the corresponding number of positive roots, counting multiplicity. The
checker requires the difference to be nonnegative and even. For a
square-free chain the positive count is $V(0)-V(+\infty)$ and the negative
count is $V(-\infty)-V(0)-[p(0)=0]$. Repeated-root fixtures use the
known linear factors, including repetitions. Zero roots contribute to
neither count.

### Bounds

Clear denominators and set $A=|a_n|$. The Cauchy radius is
$C=1+\max_{i<n}|a_i|/A$. For $t=|z|>C$ the lower terms have sum of
magnitudes at most $A(C-1)(t^n-1)/(t-1)<At^n$.

The Fujiwara radius is rounded **up** to the least nonnegative multiple
$F$ of $2^{-12}$ satisfying

$$AF^{n-i}\ge 2^{n-i}|a_i|\quad(0<i<n),\qquad AF^n\ge 2^{n-1}|a_0|.$$

The checker clears all denominators and tests the previous grid point
when $F>0$. For $t>F$ the lower terms divided by $At^n$ sum in magnitude
to less than $\sum_{j=1}^{n-1}2^{-j}+2^{1-n}=1$. Both bounds include
complex roots.

## Conditioning

[Obstructions](data/obstructions.jsonl) refer to the isolation records by
name. The Wilkinson check evaluates the two monic polynomials at all twenty
integers, checks the single coefficient change and compares variations at
0 and 21 with those at infinity. The perturbed degree-20 polynomial is
square-free with exactly ten real roots. Conjugation accounts for the
other ten as five pairs.

For $n=2m$, write $p=x^{2m}-(ax-1)^2$. The `pair` indices are zero-based.
If the brackets are $(l,u),(v,r)$ then their gap lies in $(v-u,r-l)$.
Each experiment bounds both brackets inside one round-to-nearest binary32
cell using the exact predecessor and successor. All nonzero rounding
operands in these tests are in the normal range. Every operation uses
rational arithmetic, with ties to even.

**Near tangency.** The factor $x^m-ax+1$ has a positive double root at
$x_*=(m-1)^{-1/m}$ when $a_*^m=m^m/(m-1)^{m-1}$. Choose the first
multiple of $2^{-96}$ strictly above $a_*$. Integer powers check this
choice. The two roots to the right of $1/a$ have gap below $a^{-(m+1)}$.
Each exact polynomial has four real roots. Rounding each expanded
coefficient separately gives the following exact Sturm counts.

| $n$ | Common binary32 word | Rounded $p$ | Rounded $11p$ |
|---|---|---:|---:|
| 6 | `0x3f4b2ff5` | 2 | 2 |
| 8 | `0x3f428497` | 2 | 2 |
| 10 | `0x3f420300` | 4 | 2 |

Multiplication by 11 preserves the exact roots. The final column exposes
the effect of scaling before coefficient rounding.

**Large integer parameter.** For the central pair $s<1/a<t$ at $a=1024$,
$a(t-s)=t^m+s^m$ and $a(t+s)=2+t^m-s^m>2$. Strict convexity gives
$t-s>2a^{-(m+1)}$. The brackets also prove $t-s<3a^{-(m+1)}$.
Both roots round to $1/1024$. At that point the exact values of $p,p'$
are $x^{2m},2m x^{2m-1}$. Horner evaluation with a binary32 rounding after
each multiplication and addition returns two zeros. The small leading
contributions disappear at the negative coefficient, creating a false
double-root test.

## Strict stability

[Stability records](data/stability.jsonl) use primitive integer coefficients
with positive leading term for the determinants. Write
$b_j=a_{n-j}$ and use zeros outside the coefficient range. Indices start at 0.

- The [Routh–Hurwitz criterion](https://academicweb.nd.edu/~jhauenst/preprints/cdghEcologyLandscapes.pdf#page=21)
  puts every root in the open left half-plane exactly when all leading
  principal minors of $H_{ij}=b_{2j+1-i}$ are positive.
- The [Schur–Cohn criterion](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5AB9F1B5788EC10C3C510CB2218B26FE/S0013091500004806a.pdf/schurcohn_theorem_for_matrix_polynomials.pdf)
  tests the open unit disk by positive definiteness of $AA^T-BB^T$.
  The lower triangular Toeplitz matrices have first columns
  $(a_n,\ldots,a_1)$ and $(a_0,\ldots,a_{n-1})$. Strict positivity of every
  leading principal minor is equivalent.
- The Schur reduction checks the Jury margin $a_n^2-a_0^2>0$, then takes
  the primitive part of $(a_n p(z)-a_0 z^n p(1/z))/z$. Each successful
  step lowers the degree. Zero or a negative margin fails the strict test.
  Applying the disk test to $(z+1)^n p((z-1)/(z+1))$ double-checks the
  half-plane result. Degree loss implies $p(1)=0$ and fails this test.

Pivoted fraction-free elimination produces the minors. Replay constructs
the matrices from shifted rows and a bivariate coefficient identity,
computes each determinant via characteristic polynomial borders, and
uses monic reflection coefficients for the margins. Known linear and
irreducible quadratic factors provide exact classifications independently.

## Native verifier and timing

Each [native row](data/native.jsonl) is a flat integer array in this order.

1. Dyadic denominator $D$, chain length $K$, point count $N$.
2. For each primitive signed chain member, degree $d$ and $d+1$ coefficients.
3. Coefficient variations for $p(x)$ and $p(-x)$.
4. For each point, numerator $X$, variation, inclusive Cauchy membership
   and the $K$ scaled values $D^{d_j}p_j(X/D)$.

The C verifier checks the derivative and signed remainders up to positive
scale using content cancellation. It rejects out-of-range intermediate
values before kernel execution. The cleared bound test is
$|X||a_n|\le D(|a_n|+\max_{i<n}|a_i|)$. A separate reference uses integer
division. Scalar, AVX2 and AVX-512F compute the same outputs. The packed
products use 32-bit limbs to obtain the low 64 bits. The range check makes
those bits exact. Tails use copies of a validated point.

The verifier compares every output byte and injects single-bit faults,
invalid chains, malformed fields and overflow cases. Python separately
mutates proofs, input contracts and manifests, including rehashed changes.

The benchmark times only the kernels. Horner and variation use the grid
with the greatest sum of degrees among those with at least 128 points.
The coefficient benchmark uses 2,048 distinct degree-20 polynomials.
Results are median process CPU nanoseconds per point from three samples
of at least 20 ms each. Speedup is scalar time divided by kernel time.
