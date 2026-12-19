# Kernel verification for Erdős problem 1142

[Powers1142.lean](Powers1142.lean) uses Lean and Mathlib v4.33.1. The [manifest](lake-manifest.json) pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. This checkout links `.lake/packages` to a local dependency cache. The source and manifest can also be used with a separate copy of those dependencies.

## What the proof covers

The main result, `Powers1142.classification`, proves for every natural number with $n\le 2^{77}$ that

$$
(2<n\ \land\ \forall k\ge 1,\ 2^k<n\Rightarrow \operatorname{Prime}(n-2^k))
\quad\Longleftrightarrow\quad
n\in\{4,7,15,21,45,75,105\}.
$$

The right side is the disjunction `Small n`. The left side is `Good n`, using the convention of the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1142.lean). The theorem implies its finite variant through $2^{44}$. It leaves the unbounded problem open.

The module also proves the following statements without any upper bound on $n$.

* `hit_eq`, `avoid` and `odd` give the equality exception, the strict obstruction for $2^k+p<n$ and oddness above 4.
* `orbit_exclusion` uses the multiplicative order of $2$ in $\mathbb Z/p\mathbb Z$. If the order $d$ is positive, $1<p$ and $2^d+p<n$, a good $n$ avoids the entire orbit, including the residue 1.
* `forced` and `forced_product` show that primes with $d=p-1$ and $2^{p-1}+p<n$ divide every good $n$, as does their product over any finite set.
* `escape` proves that every finite set of primes misses arbitrarily large odd $n$, in the sense that none of these primes divides any admissible $n-2^k$. This includes sets containing 2. Such an escape need not be a solution.

## How the finite certificate works

`initial` handles $n\le512$. It checks all numbers through 21, then uses oddness and divisibility by 15 to reduce the rest to 17 possible odd multipliers. It verifies primality by bounded kernel evaluation. `extend` adds one prime to the forced product after checking its order using powers and remainders.

For each row below write $n=M(2(u+x)+1)$ with $0\le x<w$. The interval is $2^K+256<n\le2^J+256$, except that the last upper endpoint is $2^{77}$. The bounds on $x$ follow from the previous and next odd multiples of $M$.

| $K$ | $J$ | $M$ | $u$ | $w$ |
|---:|---:|---:|---:|---:|
| 8 | 10 | 15 | 17 | 26 |
| 10 | 12 | 165 | 4 | 9 |
| 12 | 18 | 2145 | 1 | 60 |
| 18 | 28 | 40755 | 3 | 3290 |
| 28 | 36 | 1181895 | 114 | 28958 |
| 36 | 44 | 43730115 | 786 | 200359 |
| 44 | 52 | 43730115 | 201145 | 51291969 |
| 52 | 58 | 2317696095 | 971568 | 61208797 |
| 58 | 60 | 136744069605 | 1053904 | 3161714 |
| 60 | 66 | 8341388245905 | 69108 | 4353835 |
| 66 | 72 | 558873012475635 | 66014 | 4158887 |
| 72 | 77 | 558873012475635 | 4224901 | 130971936 |

Each pair $(p,d)$ in a row of the Lean proof specifies a divisor $2\le p\le256$ and a number of doubling steps $d$ with $p2^d\ge w$. The exponent $d$ in this certificate only controls the bit string length. For $1\le k\le K$ the size condition ensures that any such divisor of $n-2^k$ would be proper.

* `powers` forms the bit mask of all forbidden residues $2^k\bmod p$. Theorem `clear` proves that the bit indexed by $n\bmod p$ is clear for every good $n$.
* `seed` marks allowed multiplier offsets in one period. `tile` repeatedly doubles that period by shifting and taking bitwise OR. Theorems `seed_set` and `tile_set` prove that required bits survive.
* `sieve` takes the bitwise AND of the tiled masks with the mask of the first $w$ positions. Theorem `sieve_set` shows a good $n$ would leave a set bit. Theorem `block` therefore rules out a whole interval when the sieve mask equals zero.
* For each row `decide +kernel` verifies the zero mask and the side conditions. There are 255,379,840 multiplier positions across the twelve rows. The proof relies on no external sieve files or executable to discharge these equalities.

## Replay

Run `timeout -k 5 1830 bash verify.sh` in this directory. The script records each command and exit code in [build.log](build.log), [axioms.log](axioms.log) and [checker.log](checker.log). [Audit.lean](Audit.lean) prints the dependencies of all fifteen theorems. The checker explicitly targets `Powers1142` with `leanchecker --fresh -v`.

## Sharpness of the cutoff 509

[Lower1142.lean](Lower1142.lean) is an independent module. It defines
$$
N=1045613410963058963507212293575857690341297945,
\qquad 2^{149}<N<2^{150}.
$$
For all positive exponents with $2^k<N$ and all integers $2\le p\le509$, `Lower1142.hits_iff` proves
$$
p\mid N-2^k\quad\Longleftrightarrow\quad (k,p)=(149,509).
$$
Theorem `top` proves that 509 is prime and a proper factor, with cofactor $652238830275204367343947561593536585756237$. For $k=1,\ldots,148$, the kernel checks $\gcd(N-2^k,509!)=1$. For $k=149$ it checks $\gcd(N-2^k,508!)=1$. Each divisor from 2 through a given cutoff divides the corresponding factorial, so this test also excludes composite divisors.

Thus `lower_bound` proves that any uniform divisor bound on $105<n<2^{150}$ must be at least 509. This is the lower half of the minimax result. The matching global upper bound on this finite interval uses the two external oracles.

Run `timeout -k 5 1050 bash verify_lower.sh` to build, audit and replay this module separately. See [lower_build.log](lower_build.log), [lower_axioms.log](lower_axioms.log), [lower_checker.log](lower_checker.log) and [AuditLower.lean](AuditLower.lean).

Both builds, both axiom audits and both fresh checker runs returned exit code 0. The 22 audited theorems use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or subsets thereof.
