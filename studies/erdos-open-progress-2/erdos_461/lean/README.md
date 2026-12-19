# Finite sieve behind Theorem 1

`Sieve461.lean` imports only `Init` and builds with Lean 4.36.0 under `warningAsError`. From this directory run

```sh
lake build
lake env leanchecker --fresh Sieve461
```

`../replay.sh --lean` writes the transcripts `build.txt` and `leanchecker.txt` here; they are not committed in this PR, no CI job builds this file, and `../logs/replay.txt` has no Lean section. The source has no proof holes or custom axioms; `#print axioms` is expected to report only `propext`, `Classical.choice` and `Quot.sound` (a subset for some theorems), which `replay.sh --lean` checks when run.

## Statement

Let $B$ be a list of pairwise coprime positive integers, each at least $L\ge1$, and let $D_j$ list one product for each choice of $j$ entries of $B$. Let $s$ map positive integers to positive integers with $p\mid m\Rightarrow p\mid s(m)$ for $p\in B$. Then for all $n,t,k$, `Sieve461.large_labels` states

$$
\sum_{d\in D_k}\Big\lfloor\frac td\Big\rfloor
\le
\#\{n<m\le n+t : s(m)\ge L^k\}
+(k+1)\sum_{e\in D_{k+1}}\left(\Big\lfloor\frac te\Big\rfloor+1\right).
$$

Taking $B$ to be distinct primes below the cutoff and $s$ the smooth part gives the finite inequality in the proof of Theorem 1, uniformly in the shift $n$.

* `pointwise`: $\binom ak\le\mathbf 1_{a=k}+(k+1)\binom a{k+1}$.
* `factorial_identity`: $\binom{\#\{p\in B:p\mid m\}}{k}$ equals the number of products in $D_k$ dividing $m$.
* `sum_floors`, `block_bounds`: exact and shift-free counts of divisor incidences in a block of consecutive integers.
* `exact_sieve`: the lower bound for the number of positions with exactly $k$ hits.
* `power_le_part`, `part_dvd`: the product of the hit moduli is at least $L^k$ and divides $s(m)$.

The passage to prime reciprocal sums, the limit $t\to\infty$ and Theorems 2 and 3 are not formalised. The theorem counts positions, not distinct values.
