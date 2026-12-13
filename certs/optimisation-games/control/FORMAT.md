# Certificate records

Each input line stands alone. Separate tokens with exactly one ASCII space
and terminate with LF. The body is at most 16,384 printable ASCII bytes.
There are no headers, blank lines, comments or trailing fields. Both
verifiers consume standard input. A rejected record does not suppress
checks of later records.

Integers use decimal digits with an optional minus, no leading zeros,
no negative zero. Fractions use a reduced numerator and positive
denominator greater than one, separated by a slash. A denominator of
one is omitted. Each absolute numerator and denominator on the wire
is at most $2^{127}-1$. C requires all intermediate magnitudes to fit the
same bound and reports checked rejection otherwise. There is no implicit
tolerance. A bit is exactly 0 or 1.

## Polynomials

In the grammar below an array name means its entries in order, without
brackets. An unqualified polynomial has $n+1$ coefficients
$a_0,\ldots,a_n$ with $a_n\ne0$. The strict verdict bit is 1 for all roots
in the stated open domain and 0 otherwise. Negative leading sign is
allowed for individual polynomials.

| Record | Meaning |
|---|---|
| `CT n a bit` | Degree 1–10, left half-plane |
| `DT n a bit` | Degree 1–10, unit disk |
| `BOX n lo hi b1 b2 b3 b4 count index w2` | Degree 1–8, independent positive intervals |
| `SEG lo hi minimum b1 b2 b3 b4` | Positive cubic segment, stable with a failing enclosing box |
| `DIP lo hi minimum b1 b2 b3 b4` | Positive cubic segment with stable endpoints and a strictly negative interior minimum |
| `EDGE d a rounded bit` | Four coefficients each for the original and rounded cubics |
| `FLIP c x q before after D N` | Strict precision reversal with two significand witnesses |

For `BOX`, `SEG` and `DIP`, both endpoint vectors have length $n+1$,
with $0<l_i\le u_i$. The four bits use the repeating patterns
`LLHH`, `HHLL`, `HLLH`, `LHHL`, starting at degree zero.
`count` counts strict successes among all $2^{n+1}$ binary endpoint
choices, including repeated vertices in degenerate boxes. A positive
one-based `index` requires both parts of $K_{index}(i\sqrt{w2})$
to vanish with $w2>0$. Use `0 0` for no crossing claim. The affine
tests take $a(t)=l+t(u-l)$, $0\le t\le1$ and report the minimum of
$a_1a_2-a_0a_3$. The four bits always concern the enclosing box.

For `EDGE`, $d=\pm2^{-39}$ and the cubic is
$(s+2^{16})(s^2+ds+2^{32})$. The bit describes the original cubic.
For `FLIP`, the constant is 4 or 5, the quadratic coefficient is 3,
the leading coefficient is 1 and $q$ is the nearest binary64 value
to $x$. Supply the second Hurwitz determinants before and after
rounding and the positive integers encoding the rounded derivative
$D/2^{52}$ and step magnitude $N/2^{108}$.
The determinants must have opposite signs and absolute values 2⁻⁵⁵
and 2⁻⁵², respectively. See [the exact rounding argument](WHY_ANALYSIS.md#what-can-rounding-change).

## State space

All dimensions are integers in 1–5. Matrices are flattened row by row.
Use $A:n\times n$, $B:n\times m$, $C:p\times n$, $P,Q:n\times n$,
$R:m\times m$, $K:m\times n$. Each pivot list has length $n$
in the given state order, using unit lower triangular factors without
pivoting. Feedback is $u=-Kx$.

| Record | Claims checked |
|---|---|
| `SYS n m p A B C roots rc ro pairs` | Exactly n roots including multiplicities, two Kalman ranks, then n interleaved pairs of input and output PBH ranks in root order |
| `OBSTRUCT n m A B lambda v` | Nonnegative continuous-time eigenvalue and nonzero left eigenvector of length n annihilating B |
| `PLACE n A B target K` | Single input, monic target of length n+1 in ascending order and feedback row of length n |
| `CARE n m A B Q R P K pivots` | Continuous regulator, pivots of P |
| `DARE n m A B Q R P K pivots` | Discrete regulator, pivots of P |
| `BRL n m p A B C gamma P pivots loss` | Positive gain bound, pivots of P and of the negative bounded-real residual |

The regulator costs Q and R and every storage P must be symmetric and
strictly positive definite. The bounded-real test assumes zero feedthrough.
Pole placement requires a controllable single-input pair.

A `SYS` record with a deficient rank is valid if it tells the truth.
`PLACE` proves the requested pole assignment. Test its target separately
with `CT` or `DT` for the desired time convention. A rational witness for
the regulator or gain bound need not exist for every plant.

## Worked lines

```text
BOX 3 1 2 2 1 2 3 3 2 1 1 0 1 15 3 1
OBSTRUCT 2 1 1 2 0 -1 1 -1 1 1 1
CARE 2 1 0 1 0 0 0 1 1 0 0 2 1 2 1 1 2 1 2 2 3/2
```

The first certifies that only corner 3 fails among sixteen vertices,
with a root at $i$. The second gives $v^T=(1,1)$ at eigenvalue 1.
The third gives a double-integrator regulator with $K=(1,2)$ and
storage pivots 2 and 3/2.
