# Exact Distinct-Variable Rado Thresholds $R_2^{\neq}(4t - 1) = 4t^2 + 2t + 1$

Let $R_2^{\neq}(k)$ be the least integer $N$ such that every two-colouring of $[1, N]$ contains pairwise distinct monochromatic integers $x, y, z, w$ satisfying

$$x + y = z + kw.$$

For every integer $t \ge 3$ and $k = 4t - 1$, this study proves the exact infinite threshold family

$$R_2^{\neq}(4t - 1) = 4t^2 + 2t + 1 = \frac{k^2 + 4k + 7}{4},$$

settling the $k \equiv 3 \pmod 4$ infinite subfamily of Towell's fourth distinct-variable Rado conjecture (March 2026, [DOI 10.5281/zenodo.19154853](https://doi.org/10.5281/zenodo.19154853)).

## Exact Lower Construction and Finite Affine Forcing Core

1. **Sharp avoiding colouring on $[1, 4t^2 + 2t]$ (`lower`):**
   Take red $= [1, 2t] \cup \{4t - 1, 8t - 2\}$ and blue $= [1, 4t^2 + 2t] \setminus \text{red}$.
   - Every blue integer is at least $2t + 1$, so distinct blue $z, w$ satisfy $z + kw \ge (2t + 2) + (4t - 1)(2t + 1) = 8t^2 + 4t + 1$, whereas distinct $x, y \le 4t^2 + 2t$ satisfy $x + y \le 8t^2 + 4t - 1$.
   - In red, the largest pair sums to $3k$, forcing $w \in \{1, 2\}$. For $w = 2$, $z + 2k \ge 2k + 1 > k + 2t$ forces $2k \in \{x, y\}$ and therefore $y = z$, contradicting distinctness. For $w = 1$, distinct $x, y \le 2t$ satisfy $x + y \le k < z + k$, so $\{x, y\}$ must meet $\{k, 2k\}$; $k$ forces $y = z$, while $2k$ forces $z = y + k \in [k + 2, 6t - 1] \cup \{2k\}$, which misses all remaining red integers because $(k, 2k)$ is empty.

2. **Parametric upper bound at $N = 4t^2 + 2t + 1$ (`upper`):**
   Once $N$ reaches $4t^2 + 2t + 1$, the top blue-ceiling equation $(N - 1) + N = (2t + 2) + (4t - 1)(2t + 1)$ enters $[1, N]$. Together with $65$ further linear equations on $21$ affine integers — thirteen low points $\{1, 2, t, t+1, t+2, 2t-1, 2t, 2t+1, 2t+2, 3t+1, 4t, 5t-1, 5t+1\}$ and eight high points $\{N-4t-1, N-4t+1, N-3t-1, N-3t+1, N-2t, N-2, N-1, N\}$ — it forms a $66$-edge $4$-uniform hypergraph with no avoiding two-colouring. All $21$ affine coordinates remain pairwise distinct in $[1, N]$ for every $t \ge 3$, so one finite Boolean refutation settles the entire infinite family.

3. **Sharpness of $t \ge 3$:**
   At $t = 2$ ($k = 7$), the affine coordinates collide (`2 = t`, `t + 1 = 2t - 1`) and the threshold itself departs from $(k^2 + 4k + 7)/4 = 21$: colouring $\{1, 2, 3, 4, 7, 21\}$ red avoids every distinct monochromatic solution on $[1, 21]$. The committed oracle checks that avoiding colouring; the upper side at 22 was checked separately in [independent review](https://github.com/Foundation-0/math0/pull/213#discussion_r4990359428), not by this study’s oracle.

## Scope

- `TowellDistinctRado4tMinus1.lean` is completely self-contained over Lean 4.36.0 `Init` (`lower`, `upper`, `sharp`).
- The complementary odd class $k \equiv 1 \pmod 4$ (where the same $[1, 2t + 1] \cup \{k, 2k\}$ colouring avoids $[1, 4t^2 + 6t + 2]$) and even $k$ remain untreated here.
- Worldwide literature priority has not been independently certified.

## Reproduction

```bash
# Lean 4.36.0 kernel build and independent replay
lean -DwarningAsError=true -o TowellDistinctRado4tMinus1.olean TowellDistinctRado4tMinus1.lean
LEAN_PATH=. leanchecker -v TowellDistinctRado4tMinus1
LEAN_PATH=. leanchecker --fresh TowellDistinctRado4tMinus1

# Independent exact Python oracle (t = 3..8 lower/upper + 12 extensions + k = 7 exception)
python3 -I -B verify_towell_rado_4t1.py
python3 -I -O -B verify_towell_rado_4t1.py
python3 -I -B -W error verify_towell_rado_4t1.py
```
