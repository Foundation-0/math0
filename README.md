# Exact unilateral Laplace transforms

For $F(s)=1/(s-1)$ and $F(s)=1/(s^2+1)$, substitution at zero gives the same answer for $sF(s)$. The first inverse grows without bound. The second oscillates. The verifier reduces $sF(s)$, checks its poles by exact Hurwitz determinants and returns a final value only when the pole condition holds.

## Run

```sh
make check
```

Use Python 3.10 or later, Make, `sha256sum` and a C11 compiler with the target attributes, sanitizers and flags in the [Makefile](Makefile). The Python code uses the standard library. The native tests use a POSIX monotonic clock. On x86, runtime feature checks enable AVX2 and AVX-512F independently. The scalar tests run on every build.

`make check` sets `OMP_NUM_THREADS=1`, checks [SHA256SUMS](SHA256SUMS), runs Python under `-I -B`, `-I -O -B` and `-I -B -W error`, then runs the native verifier with ASan and UBSan and benchmarks the release build. `make regenerate` writes the six deterministic JSONL files and their manifest. Verification regenerates each byte in memory and rejects missing, changed or extra JSONL files.

| File in `data/` | Cases | Independent check |
| --- | ---: | --- |
| `laws.jsonl` | 29 | Direct integration, transform table and boundary terms through order 7 |
| `convolutions.jsonl` | 163 | Integration over $[0,t]$ and multiplication in $\mathbb Q(s)$ |
| `fractions.jsonl` | 39 | Taylor coefficients, linear solve and reconstruction through multiplicity 12 |
| `nonsplit.jsonl` | 24 | Hurwitz minors against known quadratic factors, including cancellations |
| `odes.jsonl` | 8 | Continuous residual, initial data and 12 further derivative values |
| `obstructions.jsonl` | 5 | Growth, two oscillators, feedthrough and binary32 cancellation |

A signal term `(c,a,m)` means $c\,t^m e^{at}/m!$ on $t\ge0$. Polynomial coefficients are in ascending order. Input scalars are `int` or `fractions.Fraction`. JSON stores integers as numbers and fractions as reduced strings such as `"-2/3"` or `"1"`. A null final value records a failed pole test.

## Two symbolic calculations

[Time-domain integration](exact/time_domain.py) collects ordinary polynomial coefficients by exponent. For $\operatorname{Re}s>a$, integration by parts gives $(s-a)I[p]=p(0)+I[p']$ for $I[p]=\int_0^\infty p(t)e^{(a-s)t}\,dt$. Iterating terminates at the zero polynomial.

[Frequency-domain algebra](exact/rational.py) builds $\sum c/(s-a)^{m+1}$ from the divided powers and reduces rational functions by polynomial gcd. Neither module imports the other or any project helper. The [comparison code](exact/checks.py) forms every coefficient of $AD-BC$ for two images $A/B$ and $C/D$. A single nonzero coefficient fails the check.

For classical right derivatives the boundary term appears at each integration by parts.

$$
\mathcal L(f^{(n)})=s^n F(s)-\sum_{j=0}^{n-1}s^{n-1-j} f^{(j)}(0^+).
$$

The frequency calculation obtains each initial derivative from the coefficient of $s^{-j-1}$ at infinity. The time calculation differentiates the signal. Translation of the rational argument checks $\mathcal L(e^{bt}f)=F(s-b)$. Repeated quotient differentiation checks $\mathcal L(t^m f)=(-1)^m F^{(m)}(s)$.

For convolution, expand $(t-x)^n$ in the integral of $f(x)g(t-x)$. At distinct exponents solve $P'+(a-b)P=x^k$ by descending coefficients and evaluate $e^{(a-b)x}P(x)$ at both endpoints. At equal exponents integrate each monomial directly. For unit coefficients the latter gives $e^{at}t^{m+n+1}/(m+n+1)!$. Transforming the integral and multiplying $F G$ give identical polynomials after cross multiplication.

## Inversion, limits and differential equations

For strictly proper $N/D$ with supplied rational factors, the coefficient of $(s-a)^{-k}$ is the coefficient of $x^{m-k}$ in $N(a+x)/(D(a+x)/x^m)$, where $m$ is the multiplicity at $a$. This is the derivative of order $m-k$ divided by $(m-k)!$. [Coefficient matching](exact/matching.py) independently expands the columns $D/(s-a)^k$ and solves against $N$ by exact elimination. Both algorithms retain zero residues until they agree. The reconstruction uses the original numerator and denominator.

[Endpoint checks](exact/systems.py) also apply to strictly proper rational functions whose poles do not split over $\mathbb Q$. Reduce $F=N/D$ and make $D$ monic of degree $n$. For the row companion matrix $A$, $b=e_n$ and the padded coefficient vector $c$ of $N$, the code verifies

$$
(sI-A)v=D b,\qquad c^\top v=N,\qquad v=(1,s,\ldots,s^{n-1})^\top .
$$

Thus $f(t)=c^\top e^{At}b$. Its initial value $c^\top b$ equals the coefficient of $s^{n-1}$ in $N$, hence $\lim_{s\to\infty}sF(s)$. The zero function has both values zero.

BIBO stability requires a proper transfer function and positive leading Hurwitz minors for its reduced denominator. The final-value test applies the strict pole condition to **reduced $sF$**. All modes then decay except for a possible simple zero of $D$. In that case the code verifies right and left null vectors $v_0,w$ of $A$ and computes $c^\top v_0 w^\top b/(w^\top v_0)$. This equals $N(0)/D'(0)$. Without the zero mode the limit is zero.

For $D(\partial_t)y=N(\partial_t)u$, write $B_P(f)=\sum_k p_k\sum_{j<k}s^{k-1-j}f^{(j)}(0^+)$. Invert $Y=(NU+B_D(y)-B_N(u))/D$. Direct differentiation checks every coefficient of the ODE and all prescribed initial values. The discrete sequence here consists of derivatives $y_j=y^{(j)}(0^+)$ and $u_j=u^{(j)}(0^+)$. With $d=\deg D$, the recurrence

$$
d_d y_{j+d}=\sum_k n_k u_{j+k}-\sum_{k<d}d_k y_{j+k}
$$

determines every later derivative. The signals are analytic from the right, so the sequence determines the continuous solution.

## Obstructions

* For $1/(s-1)$ the rational limit of $sF$ at zero is zero, while $e^t\ge1+t$ diverges. Zero lies outside the transform's convergence region.
* For $\omega/(s^2+\omega^2)$ with $\omega>0$, the same substitution gives zero. The inverse satisfies $y''+\omega^2 y=0$ with initial data $(0,\omega)$. Its values at $(2k+1/2)\pi/\omega$ and $(2k+3/2)\pi/\omega$ are $1$ and $-1$ for every nonnegative integer $k$.
* For $(s+2)/(s+1)=1+1/(s+1)$, the unit impulse at zero contributes the constant term. The regular part $e^{-t}$ has right limit 1. The full distribution has no point value at zero and $sF(s)$ diverges to positive infinity.
* For $1/((s+1)(s+1+\delta))$ with $\delta=10^{-5}$, the residues are $10^5$ and $-10^5$. At $t=1/1024$ both exponentials round to binary32 `0x3f7fc008`, so their difference gives zero. [Rational alternating-series bounds](exact/cancellation.py) enclose the true response between `0.0009756092864296183810030` and `0.0009756092864296183810031`. At this input, evaluating $t e^{-t}(1-\delta t/2)$ with binary32 rounding at each step gives the correctly rounded `0x3a7fc008`. The witness assumes correctly rounded exponentials and checks both exact and rounded arguments.

## Native checks and timing

The [C generator](native/verify.c) builds its own integer batches. For $F=u/(s-a)$ and $G=(vs+w)/((s-b)(s-c))$, it expands the cubic denominator of $H=FG$ separately from its three scaled cover-up residues. The kernels cross multiply at $s=x/q$, skipping poles, zero and numerator zeros so each injected fault has a detectable effect.

For $1/(s^4+bs^3+cs^2+ds+e)$, the kernels compute $\Delta_2=bc-d$ and $\Delta_3=d\Delta_2-b^2e$. Stability requires $b,\Delta_2,\Delta_3,e>0$. If $e=0$, the final-value test requires $b,\Delta_2,d>0$ after removing one zero. Signs of the original linear and quadratic factors give an independent decision.

[Kernel bounds](native/kernel.c) keep each multiply operand within signed 32 bits, including mutations. The [vector code](native/vector.inc) widens each product to 64 bits and uses 64-bit sums, differences and comparisons. The bounds apply to the generated batches. The tests compare every output byte, including nonzero fault residuals and sentinels beyond the active prefix.

Each release timing is the median of nine samples in rotating engine order, with 2,048 passes per sample. Generation and comparison run outside the timed interval. The scalar build disables automatic vectorisation. Speedups use the scalar median for the same kernel and depend on the host.

Licensed under [Apache-2.0](LICENSE).
