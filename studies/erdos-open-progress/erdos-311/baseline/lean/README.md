# Lean verification of finite results for problem 311

[Gap311.lean](Gap311.lean) uses Lean and Mathlib v4.33.1. The manifest pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake exe cache get` in this directory before building; the manifest and toolchain fix every dependency.

## Theorems

The namespace is `Gap311`. For each positive cutoff $N$, use $D = \mathrm{lcm}(1,\ldots,N)$, $E(A)=\sum_{n\in A}1/n-1$ and $M(A)=D E(A)$.

* `error_eq` and `gap_lower` identify the rational error and prove the lower bound $1/D$ for nonzero errors.
* `weight_dvd_iff` and `residue` reduce $M(A)$ modulo a prime $p$ to the sum of $D/n$ over denominators divisible by the maximal power $q=p^a\le N$. Theorems `binary_block`, `binary` and `binary_pair` handle $2q>N$. In particular, equal membership of $q$ implies divisibility of the difference of the two numerators by $p$.
* `prime_product` combines distinct primes across integer factors. Theorems `form_product` and `weighted_spacing` apply that fact to integer linear forms $F_i=\sum_j c_{ij}E(A_j)$. Suppose that $0<|F_i|\le U_i$, that $w_i$ are nonnegative integer weights, and that the indices in $B_p$ give forms vanishing on the corresponding blocks modulo $p$. For $s_p\le\sum_{i\in B_p}w_i$, the weighted conclusion is

  $$
  \prod_{p\in P}p^{s_p}\le D^{\sum_i w_i}\prod_i U_i^{w_i}.
  $$

  Rational weights may be cleared first. Theorem `dominant` proves nonvanishing if a summand exceeds all other summands combined in absolute value.
* `three_factor` proves [Sawin’s three-factor inequality](https://www.erdosproblems.com/forum/thread/311#post-7308) for any two distinct nonzero signed errors. For any set $P$ of primes in $(N/2,N]$, it gives
  $$
  \prod_{p\in P}p\le D^3 |E(A) E(B) (E(A)-E(B))|.
  $$
  Theorem `three_uniform` replaces the right side by $2D^3 H^3$ if both absolute errors are at most $H$.
* `greedy` proves existence of a strictly negative signed error with deficit at most $1/N$. Theorem `overshoot` bounds any nonzero error arising from a set with an exact subsum from below by $1/N$. Theorem `threshold_iff` proves equality of attainable upper thresholds for the two formulations for every positive $N$ and every rational threshold.

The formalization covers these finite statements. Choosing the factors, proving any further bounds on their local counts, and taking asymptotic limits are outside this module.

## Replay

From this directory, run `timeout -k 5 930 bash ./verify.sh`. The script runs the following checks with logs [build.log](build.log), [axioms.log](axioms.log) and [checker.log](checker.log).

```sh
timeout -k 5 180 lake build
timeout -k 5 120 lake env lean Audit.lean
timeout -k 5 600 lake env leanchecker --fresh -v Gap311
```

[Audit.lean](Audit.lean) prints the axiom dependencies of every theorem. The verbose checker targets `Gap311` explicitly and replays the declarations and their imports in a fresh environment.

All three commands returned 0. The audit covered all 23 theorems in the module. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.
