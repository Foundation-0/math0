# Permanent lifts for A278847

Ahraz Arifuddin

For $M_{n,r}(d)=\operatorname{per}[i^{2r}+d j^{2r}]_{1\le i,j\le n}$,
[OEIS A278847](https://oeis.org/A278847) takes $r=d=1$.
The starting point for the lift is Lucas Flowers’ mod-$p$ result
(PALOMAR-2026-12-15-000049), with $p=2n+1$ prime.
The proofs and verifier were developed independently.

## Exact identity

For equal-length integer lists $a,b$, mark the rows whose factors supply
$a_i$ and the columns whose factors supply $d b_j$. If $k$ columns are
marked, the remaining $n-k$ columns pair with the marked rows. The two
bijections are independent. Summing their weights gives

$$
\operatorname{per}[a_i+d b_j]=
\sum_{k=0}^n d^k k!(n-k)! e_{n-k}(a)e_k(b).
$$

In `Permanent.lean`, `pick` sums over subsets of positions and `matchings`
counts the choices of successive partners. `factorization` evaluates this
definition for arbitrary size. `diag` indexes complementary degrees by
$i+j=n$. The power lists run in descending order on both axes.
`laplaceChecks` compares a separate column-deletion recursion at sizes
1 through 5 for $r=d=1$. At $a=b$ and $d=-1$, reversing the diagonal
negates each term for odd $n$. Thus `skewOdd` and `oddMatrix` give exact
integer zeros.

## Congruences

`Supercongruence.lean` uses $x=y+qw$ with an integer witness for congruence
modulo $q$. Given $m\mid n$ and elementary coefficients divisible by $p$
off multiples of $m$ on both axes, `blockCollapse` keeps exactly the terms
with $m\mid k$ modulo $p^2$. The complementary index is also off the block
whenever $k$ is. The theorem takes a divisibility decision procedure as
an argument.

When every interior coefficient is divisible by $p$, put
$E_k=e_k(a)/p$ and $F_k=e_k(b)/p$. For $n\ge2$, `exactLift` gives

$$
n!\big(e_n(a)+d^n e_n(b)\big)
+p^2\sum_{k=1}^{n-1}d^k k!(n-k)! E_{n-k}F_k.
$$

This equals the permanent over the integers. By `residueLift`, reducing
$E,F$ modulo $p$ preserves the answer modulo $p^3$. For the power lists
the first term is $n!(n!)^{2r}(1+d^n)$. The size-one case is `singleton`.
`valuationTwo` concerns the coefficient before multiplying by $d^k$.
Its `PrimeRange` hypotheses express cancellation, Euclid’s lemma and
nondivisibility of the positive factors through $n$.

## Proof and certificate coverage

* `Arithmetic.lean` builds integer ring laws from natural differences.
  All 122 named theorems use only Lean 4.36.0 Init and have empty axiom lists.
* `Certificates.lean` proves Newton–Girard by convolution and derives
  $k E_k\equiv(-1)^{k-1} P_k/p\pmod p$ under explicit divisibility
  hypotheses on elementary coefficients and power sums.
  `wilsonExact` pairs the two halves of $(2n)!$.
  `wilsonLift` uses $n!H_n$ as the integral harmonic numerator.
* Lean checks the first six sequence terms, both lifts for every integer
  $d$ at $r=1$ for $p=5,7,11,13,17,19$, and the exact valuations
  $2,6,8$ at $(p,r)=(5,2),(13,6),(17,8)$ with $d=-1$.
* The Python verifier checks the Frobenius support pattern for
  $m=n/\gcd(n,r)$, the Bernoulli power-sum bridge and Wilson quotient
  formulas on finite ranges across twelve primes from 5 to 43.
  Lean takes the support condition as a hypothesis in the general block
  theorem. Python also compares the factorization with permutation and
  Ryser calculations. The JSON records the finite checks.

## Reproduce

Run from this directory with Lean and the Python standard library.

```sh
lake build
lake env leanchecker --fresh A278847
python3 -I -B verify_a278847_p2_lift.py
python3 -I -O -B verify_a278847_p2_lift.py
python3 -I -B -W error verify_a278847_p2_lift.py
sha256sum -c SHA256SUMS
```
