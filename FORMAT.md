# Certificate interchange

Feed one ASCII record per line to either checker. Separate tokens by
spaces, tabs or carriage returns. Integers match `-?[0-9]+`.
A line has at most 1,048,576 bytes before its newline. An empty stream
is an error. Missing or extra tokens, unknown opcodes, duplicate
exponents, explicit zero coefficients and out-of-range dimensions are
invalid. A missing monomial in a sparse polynomial has coefficient zero.

Each record gets one output line.

| Verdict | Meaning |
| --- | --- |
| `PASS` | The stated mathematical test succeeded. |
| `FAIL` | The supplied claim or proof failed. A failed Gram proof alone says nothing about other Gram matrices. |
| `INVALID` | The record is malformed or outside the input format. |
| `OVERFLOW` | C encountered a signed 128-bit range error. The mathematical answer is undetermined by this run. |

Python `verify` returns 0 for all passes, 1 for a batch containing any
rejection, 2 for empty input. The C stream processor returns 0 when it
finishes a nonempty stream, 1 on I/O failure and 2 for usage or empty
input. **Check the output verdicts** before accepting a proof. The
C option `--repeat N` runs each parsed record $N$ times, $1\le N\le
10^7$, for timing.

## Building blocks

* `n` is the number of variables, 1 to 4. `e` is an exponent tuple
  written as $n$ nonnegative integers. No parentheses are used.
* `p`, `y`, `q` and `g` each consist of a count from 0 to 128, followed
  by that many blocks `coefficient e`. The empty list denotes zero.
* `b` ranges from 1 to 32. `A` is a full $b\times b$ matrix of integers,
  in row-major order. Supply both triangles.
* `D` and `w` are positive integers. `k` ranges from 1 to 32. Brackets
  in the table denote repetition, with the count written before them.
* Total degree is bounded by 16 for targets and constraints, 8 for a
  basis monomial or square root. Smaller bounds for `S` are given below.

| Record | Checked claim |
| --- | --- |
| `G n D p b [e] A` | The distinct basis monomials form $v$, $A=A^\top\succeq0$ and $Dp=v^\top A v$. |
| `S n d p y` | $0\le d\le4$. Both lists have degree at most $2d$. The coefficients of $y$ are moments. The complete matrix indexed by all monomials through degree $d$ is PSD, and $\ell_y(p)<0$. |
| `L n r D p k [w q]` | $0\le r\le4$ and $D(1+\sum x_i^2)^r p=\sum w q^2$. |
| `P n D p m [g] k [w mask q]` | $1\le m\le8$. On the region $g_j\ge0$, certify $Dp=\sum w q^2\prod_{j\in J}g_j$. Bit $j$ of `mask` selects constraint $j$, starting at zero. No other bits are allowed. Each term has degree budget $2\deg q+\sum_{j\in J}\deg g_j\le16$, counting zero as degree zero. |
| `D b claim A` | The integer determinant of $A$ equals `claim`. No symmetry is required. |
| `E D K h0 h1 h2 h3 h4 a0 a1 a2 a3 a4` | Divide each of the last ten integers by $D$ to get the scaled moments and crossed coefficients in [SPECTRA.md](SPECTRA.md). $K=0$ selects the closed interval. $4\le K\le16$ also imposes the grid $j/K$, $0\le j\le K$. |

The EFT test checks all minors of $H=(h_{i+j})_{i,j=0}^2$,
the shifted and gap matrices of size two, the slope bounds and crossing
$a_i=(1+(-1)^i)h_i$. On a grid it also checks every facet before and
after even projection. The C arithmetic uses integer numerators because
all tests are homogeneous under a common positive scale.

## Small records

```text
G 1 1 3 1 0 -2 1 1 2 2 0 1 1 -1 -1 1
S 1 1 1 -1 0 1 1 0
L 1 1 1 1 1 0 2 1 1 1 0 1 1 1 1
P 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0
D 2 -1 0 1 1 0
E 8 4 1 1 1 1 1 2 0 2 0 2
```

These certify, in order, $(1-x)^2$, separation of $-1$ by evaluation at
zero, $1+x^2$ as a lift of 1, $x\ge0$ on $x\ge0$, a row exchange,
and a pole at the gap.

## Rational scaling and limits

The record constructors in [corpus.py](positivity/corpus.py) clear a
positive common denominator of each polynomial. Squaring a root scales
its contribution quadratically. Multiplying a constraint by a positive
scalar preserves its sign. The constructors compensate in the weights
and clear their denominators last. This preserves the mathematical claim
up to a known positive multiple of the target. A determinant record
for a rational matrix uses the **scaled integer matrix** and its
correspondingly scaled determinant.

The Python API accepts exact integers and `Fraction` values. Its
arithmetic uses arbitrary precision, subject to interpreter input and
resource limits. C accepts signed integers in $[-2^{127},2^{127}-1]$
and checks every coefficient operation. Even an intermediate product
that would later cancel can overflow. Reduce common factors or use the
Python oracle for such a record. Neither implementation rounds.
