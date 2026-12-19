# Exact certificates for discrete dynamics

Replay periodic orbits, stability boundaries and torus recurrences with two
independent verifiers. The [148 certificates](data/certificates.txt) are small
enough to read and edit by hand. Python uses integers and rational arithmetic.
C11 checks the same records with bounded integer calculations and runs the
floating-point counterexamples in native arithmetic.

## Run the suite

Use Python 3.10 or newer, a C11 compiler with address and undefined-behavior
sanitizers, Make and `sha256sum` on Linux. The Python code uses the standard
library. All targets run serially with `OMP_NUM_THREADS=1` and `WEIGHTS=0`.

```sh
make check
make bench
```

`make verify` replays just the certificates. To test a single claim, pipe a
line in the [record format](data/FORMAT.md) to either verifier.

```sh
printf 'tent 2 9 3 -8\n' | python3 -I -B src/certify.py --row -
printf 'tent 2 9 3 -8\n' | build/verify --row -
```

Both accept that cycle. Changing the period to 6 and the multiplier to 64
gives a genuine return, but both reject the claim because step 3 already
returns to the starting point.

## Interval dynamics

For $L_r(x)=rx(1-x)$, the fixed points are $0$ and $1-1/r$ when the latter
lies in the interval. Their multipliers are $r$ and $2-r$. Factoring
$L_r^2(x)-x$ by $L_r(x)-x$ leaves the quadratic
$r^2x^2-r(r+1)x+r+1$. Its two distinct cycle points for $3<r\le4$ have
return multiplier $4+2r-r^2$. The verifier checks the factorization
coefficient by coefficient and checks stability on both sides of each bracket.

| Boundary | Strict rational bracket | Event |
| --- | --- | --- |
| $1$ | (0.999999, 1.000001) | Zero loses stability as the second fixed point enters [0,1] |
| $3$ | (2.999999, 3.000001) | Nonzero fixed point reaches multiplier −1 |
| $1+\sqrt{6}$ | (3.449489, 3.449490) | Two-cycle reaches multiplier −1 |

The 20 logistic rows include 14 fixed points and six rational two-cycles.
At $r=2$, the fixed point $1/2$ is superstable. At $r=7/2$, the orbit
$3/7\to6/7\to3/7$ has multiplier $-5/4$.

### Period three and the folded shift

The full tent map $T(x)=\min(2x,2-2x)$ has two explicit Sharkovsky witnesses.

| Exact cycle | Signed multiplier |
| --- | ---: |
| $2/7\to4/7\to6/7\to2/7$ | +8 |
| $2/9\to4/9\to8/9\to2/9$ | −8 |

[Sharkovsky's theorem](https://www.d.umn.edu/~mhampton/DynSys/OneDMaps/)
implies all positive periods for this continuous interval map. The 14 tent
records directly exhibit least periods 1 through 8. The peak follows
$1/2\to1\to0\to0$. Every periodic orbit therefore avoids the peak and has
multiplier of magnitude $2^k$. Neither this tent map nor doubling has a
superstable periodic orbit.

For $D(u)=2u\bmod 1$ on $[0,1)$, each point $p/(2^k-1)$ in this domain returns after $k$ steps.
A proper divisor can be its least period. The 20 doubling records check
minimality and include every period from 1 through 16. The fold $g(u)=T(u)$
satisfies $g(D(u))=T(g(u))$ on all four dyadic quarters. It identifies
$u$ and $1-u$ in the interior, so this relation is a semiconjugacy.

### Ulam–von Neumann conjugacy

The [change of coordinates](https://math.uchicago.edu/~may/REU2024/REUPapers/Khansa.pdf#page=5)
$h(y)=\sin^2(\pi y/2)$ increases continuously from 0 to 1.
Since $1-2h(y)=\cos(\pi y)$ and both tent branches give
$\cos(\pi T(y))=\cos(2\pi y)$, the identity

$$T_2(1-2x)=1-8x+8x^2=1-2L_4(x)$$

gives $h(T(y))=L_4(h(y))$. Here $T_n$ denotes a Chebyshev polynomial.
For $n=2^j$ through 16, Python checks the three-term recurrence against
$1-2L_4^j(x)$. C checks a separate coefficient recurrence and polynomial
composition. These are exact polynomial identities. The trigonometric
identities and monotonicity above supply the analytic part of the proof.

## Arnold's cat map and Baker's map

The cat map uses $A=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$
with determinant 1 and inverse
$\left(\begin{smallmatrix}1&-1\\-1&2\end{smallmatrix}\right)$.
It preserves the symplectic area form. The eigenvalues
$\lambda_\pm=(3\pm\sqrt5)/2$ have eigenvectors with slopes
$(-1\pm\sqrt5)/2$. The expanding eigenvalue is the golden ratio squared.
The trace is 3 and the product is 1, so
$\ln\lambda_++\ln\lambda_-=0$ exactly.

On each grid from 2 through 64, the least matrix order $P(N)$ returns every
point. Individual orbits can be shorter. Since $A$ is the square of the
Fibonacci matrix, $P(N)=F(N)/\gcd(F(N),2)$ for Pisano period $F(N)$.
Tests independently decompose all 89,439 grid points into cycles.

| Grid N | 2 | 3 | 5 | 8 | 10 | 32 | 50 | 64 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| P(N) | 3 | 4 | 10 | 6 | 30 | 24 | 150 | 48 |
| F(N) | 3 | 8 | 20 | 12 | 60 | 48 | 300 | 96 |

A forged diagonal map with entries 2 and 1 sends both $(0,0)$ and $(3,0)$
to zero modulo 6. Invertibility on a finite grid requires a determinant
coprime to its modulus. The same matrix is invertible modulo 5.

Baker's map sends $(x,y)$ to $(2x-b,(y+b)/2)$ with $b=\lfloor2x\rfloor$.
Its two branches have determinant 1 and disjoint half-open images. The
verifiers check a bijection from a $2n\times n$ partition to an
$n\times 2n$ partition for six sizes, covering 700 cells.

## Floating-point obstructions

The nearest binary64 value to $1/7$ equals $2573485501354569/2^{54}$.
Its numerator is odd. Doubling modulo one gives **0.5 at step 53 and the
first zero at step 54**, counting the seed as step zero. The rounded seeds
$2/7$ and $4/7$ first reach zero at steps 53 and 52. Exact fractions keep
the period-three orbit for all 10,002 steps checked.

The two expressions `(4*x)*(1-x)` and `4*x-(4*x)*x` agree over the rationals.
For each floating-point operation, Python computes the exact rational result
and rounds to nearest with ties to even. C rounds in the selected format with
contraction disabled. The four records include the raw result bits at the
first absolute gap of at least 1/4.

| Seed | Format | First unequal step | First gap ≥ 1/4 | Gap rounded to six places |
| --- | --- | ---: | ---: | ---: |
| 249997/500000 | binary32 | 1 | 13 | 0.708073 |
| 249997/500000 | binary64 | 1 | 38 | 0.570080 |
| 1/7 | binary32 | 1 | 22 | 0.478436 |
| 1/7 | binary64 | 3 | 51 | 0.365103 |

The near-peak seed exposes early divergence. The crossing times depend
on the seed, expression order and rounding rules.

## Native kernels and performance

[The C API](csrc/kernels.h) advances batches in place for all positive
32-bit unsigned moduli. The cat step computes $y'=x+y$ then $x'=x+y'$
modulo $q$. The shift kernel emits one byte per point per step, selecting
the right branch when $2p\ge q$ before the update. Doubling sets
$p'=2p\bmod q$ and the tent sets $p'=2\min(p,q-p)$. Automatic dispatch
chooses the widest available path. An explicit unsupported request fails.

One single-threaded run used 4,096 points, 2,048 steps, modulus 4,294,967,291
and the median of seven CPU times after warm-up. Rates are millions of
point updates per second. Each timed batch is checked against scalar output.

| Kernel | Scalar | AVX2 | AVX-512F |
| --- | ---: | ---: | ---: |
| Cat | 942.4 | 6950.0 (7.37×) | 16101.0 (17.08×) |
| Doubling | 1434.0 | 7724.3 (5.39×) | 11831.6 (8.25×) |
| Tent | 1440.4 | 8305.6 (5.77×) | 12652.5 (8.78×) |

Throughput varies by machine. The Python integer oracle checks all available
paths on grids 1 through 2,048, every step of four 2,048-step trajectories,
a 10,000-step batch, vector tails and moduli up to $2^{32}-1$. The three
native paths and automatic dispatch had zero differing bits in these tests.

## Verification and maintenance

- `make test` runs the native self-test and 42 Python tests in each of
  `-I -B`, `-I -O -B` and `-I -B -W error`.
- The mutation suite changes 95 Python arithmetic operations and disables
  16 individual guards. All 111 faults are detected. Both verifiers reject
  all 1,575 distinct corrupt rows. Seven further cases test whole files.
- `make sanitize` repeats the native checks and corruption suite with
  address and undefined-behavior instrumentation on C.
- `make regenerate` rebuilds the data and requires native acceptance before
  replacing the file. After staging intended changes, `make manifest` updates
  `SHA256SUMS` for every tracked file except the manifest itself.
- `make clean` removes build products. The optional `make audit` uses a
  separately installed audit tool.

Licensed under [Apache-2.0](LICENSE).
