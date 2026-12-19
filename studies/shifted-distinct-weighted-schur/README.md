# Exact Shifted Distinct Weighted Schur Thresholds

For integers $k \ge 1$ and $s \ge 1$, let $D_k(s)$ be the least integer $N$ such that every 2-colouring of $[s, N]$ contains pairwise distinct monochromatic integers $x, y, z \in [s, N]$ satisfying $x + ky = z$.

## Main Theorem

Across all positive integers $k \ge 1$ and $s \ge 1$,

$$D_k(s) = \begin{cases} 9 & \text{if } (k, s) = (1, 1), \\ (k^2 + 3k + 1)s + k + 2 & \text{otherwise.} \end{cases}$$

Setting $s = 1$ gives $D_k(1) = (k + 1)(k + 3)$ for every $k \ge 2$, exceeding the repetition-allowed weighted Schur number $k^2 + 3k + 1$ (Khamseh 2020) by exactly $k + 2$. At $(k, s) = (1, 1)$, the partition $\{1, 2, 4, 8\} \sqcup \{3, 5, 6, 7\}$ avoids distinct $x + y = z$ on $[1, 8]$, making $(1, 1)$ the unique exception across all $(k, s) \in \mathbb{Z}_{\ge 1}^2$.

## Proof Structure

1. **Lower bound for all $k \ge 1, s \ge 1$ (`lower_ge1`):** Set $p = (k + 1)s + 1$, $m = (k + 1)p + 1$, and $N = m + ks = (k^2 + 3k + 1)s + k + 2$. Painting $[p, m - 1]$ blue and $[s, p - 1] \cup [m, N - 1]$ red avoids distinct monochromatic $x + ky = z$ on $[s, N - 1]$.
2. **Upper bound for $k \ge 2, s \ge 1$ (`small`, `upper`, `sharp`):** Assuming an avoiding colouring on $[s, N]$, the forcing lemma `small` first makes $[s, 2s]$ monochromatic, which pins $p$ to the opposite colour, then pulls $q = p + 1 - k$ into the colour of $s$, and closes at $(s + 2 + ks + kp) + ks = N$.
3. **Complete $k = 1$ closure (`sharp_k1_s1`, `sharp_k1_ge2`, `complete_threshold`):** For $s \ge 4$, the 12-vertex symbolic core $\{s, s+1, s+2, s+3, 2s, 2s+1, 2s+2, 2s+3, 3s, 3s+3, 4s+3, 5s+3\}$ carries 16 symbolic sum edges with no valid 2-colouring, proving $D_1(s) \le 5s + 3$ uniformly; $s = 2$ ($N = 13$, 9 vertices), $s = 3$ ($N = 18$, 10 vertices), and $s = 1$ ($N = 9$, with avoiding witness $\{1, 2, 4, 8\} \sqcup \{3, 5, 6, 7\}$ on $[1, 8]$) close the remaining cases.
4. **Boundary non-uniqueness (`nonunique_s1_ge3`):** At $s = 1$ and $k \ge 3$, flipping $2k + 2 = 2 + k \cdot 2$ from blue to red yields a second avoiding 2-colouring on $[1, D_k(1) - 1]$ agreeing with the canonical colouring at $1$, because $2k + 2$ is protected purely by distinctness $x \neq y$ and $1 + k(2k + 2) > k^2 + 4k + 2$ holds iff $k \ge 3$.

All results here are derived independently; worldwide publication priority remains unconfirmed.

## Verification

```bash
# Lean 4.36.0 (Init-only, zero warnings, kernel replay)
mkdir -p build
lean -DwarningAsError=true --root=. -o build/ShiftedDistinctWeightedSchur.olean ShiftedDistinctWeightedSchur.lean
LEAN_PATH=build leanchecker -v ShiftedDistinctWeightedSchur
LEAN_PATH=build leanchecker --fresh ShiftedDistinctWeightedSchur

# Exact-integer Python oracle (three isolated execution modes)
python3 -I -B verify_shifted_distinct_weighted_schur.py
python3 -I -O -B verify_shifted_distinct_weighted_schur.py
python3 -I -B -W error verify_shifted_distinct_weighted_schur.py

# Checksums
sha256sum -c SHA256SUMS
```
