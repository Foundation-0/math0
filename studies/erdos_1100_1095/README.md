# Coprime neighbours and small prime factors of binomial coefficients

The 256 divisors of $11\cdot19\cdot47\cdot61\cdot131\cdot353\cdot1613\cdot1951$ have **62 coprime consecutive pairs**. What prevents a different choice of eight primes from giving 63? After allowing more subset orders than positive real coordinates can realise, there are still only 128 candidates. In every one the same four comparisons sum to a strict inequality between two copies of the same sum.

## [Erdős #1100](https://www.erdosproblems.com/1100)

Write $G(k)$ for the maximum on squarefree integers with $k$ distinct prime factors.

* **EXACT** — [The search and its proof](chambers.md) give $1,2,4,7,13,22,38,62$ for $k=1,\ldots,8$. [farilyaz](https://github.com/1337isnot1337/solved-conjectures/pull/1324) obtained the first seven values and exhibited 61 at eight. The replay here uses a different upper bound.
* **EXACT for one family** — [Five extra coordinates](fibonacci.md) give $G(m+5)\ge18F_m+16F_{m-1}+m-4-3(-1)^m$ for every $m\ge2$. This increases the coefficient of $F_k$ in [Yi Yu's lower bound](https://doi.org/10.5281/zenodo.24730631).
* **OPEN_ASYMPTOTIC** — The growth rate of $G(k)$ remains open. [Erdős and Hall](https://www.renyi.hu/~p_erdos/1978-26.pdf) studied the original divisor statistic. [Erdős and Tenenbaum](https://tenenb.perso.math.cnrs.fr/PPP/div-consec.pdf) developed the Erdős–Simonovits upper bound, giving $G(k)\le 3(3\cdot2^{-2/3})^k$. The construction here keeps the golden-ratio base, also available from the flippable pairs in [Chevyrev, Searles and Slinko, Theorem 3](https://arxiv.org/abs/1103.3938) by transferring the order to primes.

## [Erdős #1095](https://www.erdosproblems.com/1095)

Here $g(k)$ is the least $n>k+1$ for which every prime factor of $\binom nk$ exceeds $k$. [The proof](carry.md) gives

$$
\limsup_{k\to\infty}\frac{\log g(k)}k\le1-\gamma-\log(\pi/4)<\frac23.
$$

The argument starts with [Ethan Yang's progression](https://github.com/ethn-y/erdos-1095-lean/blob/main/paper/main.tex). Squaring a truncated expansion of the indicator of no failures leaves a single boundary term in the expectation. This allows one upper index to work for all columns from $k$ to $k+o(k)$.

* **OBSTRUCTION** — If $k+2$ is composite and $D=g(k+1)-g(k)$, then $k+2$ divides $D(D-1)$. The general divisor test restricts the rational values that can recur as successive ratios to $1/3,1/2,2/3,1,2$.
* **EXACT** — Two sieves reproduce the first 64 known minima. [Sorenson, Sorenson and Webster](https://doi.org/10.2140/obs.2020.4.371) already computed a longer range.
* **OPEN_ASYMPTOTIC** — The conjectural order of $\log g(k)$ and both extreme limits of the successive ratios remain open.

## Replay

**What CI runs.** [The workflow](../../.github/workflows/erdos-1100-1095-ci.yml) runs the short check `python3 -I -B verify.py` on every pull request that touches this directory. It runs the full scalar search, `verify.py --full --scalar`, on every push to `main` and on manual dispatch. The short check assumes that the stored list of 128 orders is complete. Only the full search establishes that completeness, and so the value $G(8)=62$.

**The full search.** The command below runs the complete exhaustion with the scalar recurrence and verifies its output against [the certificate](certificate.json). It requires Python 3.10 or later and a C++17 compiler with OpenMP. The default compiler is `g++`. Set `CXX` and `OMP_NUM_THREADS` to change the compiler and thread count (the default is 8 threads).

```sh
python3 -I -B verify.py --full --scalar --save-transcript orders.txt
```

Measured runtime: 44 CPU minutes, which took 40 minutes of wall time with `OMP_NUM_THREADS=4` on a shared four-core sandbox. It scales with the number of free cores. The run uses under 100 MB of memory.

Replay the saved output independently of Python optimisation and warning settings. Each command takes a few seconds.

```sh
python3 -I -B verify.py --transcript orders.txt
python3 -I -O -B verify.py --transcript orders.txt
python3 -I -B -W error verify.py --transcript orders.txt
```

**The vector path.** Running `python3 -I -B verify.py --full` without `--scalar` compiles with `-march=native` and uses an AVX-512 vector recurrence when the machine has the instructions. It is faster, but it compares the vector tables with the scalar tables only on the first seven-atom order each thread completes. Cite the scalar run, not this one, for the exhaustion.

Without `--full` or `--transcript`, `verify.py` checks the listed orders and their common contradiction, the witnesses, the small simplex census, the Fibonacci construction and the sieve calculations. This short run assumes completeness of the stored list. The checks include 25 source mutations and 27 corrupted inputs. The two independent modules import no project code. The analytic bounds require the arguments in the notes.

The certificate is sorted compact JSON with one final newline. Its SHA-256 is `efe5bca702bc894ea7dd6a6ef02adb9ce398759d6195e112b863b55ed9b50f72`.
