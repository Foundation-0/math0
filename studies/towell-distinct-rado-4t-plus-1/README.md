# Exact Distinct-Variable Rado Thresholds $R_2^{\neq}(4t + 1) = 4t^2 + 6t + 3$

Let $R_2^{\neq}(k)$ be the least integer $N$ such that every two-colouring of $[1, N]$ contains pairwise distinct monochromatic integers $x, y, z, w$ satisfying

$$x + y = z + kw.$$

For every integer $t \ge 2$ and $k = 4t + 1$, this study proves the exact infinite threshold family

$$R_2^{\neq}(4t + 1) = 4t^2 + 6t + 3 = \frac{k^2 + 4k + 7}{4},$$

settling the $k \equiv 1 \pmod 4$ infinite subfamily of Towell's fourth distinct-variable Rado conjecture (March 2026, [DOI 10.5281/zenodo.19154853](https://doi.org/10.5281/zenodo.19154853)). Paired with the companion $k = 4t - 1$ ($t \ge 3$) formalisation in [companion PR #213](https://github.com/Foundation-0/math0/pull/213), this completes the exact formula $R_2^{\neq}(k) = (k^2 + 4k + 7)/4$ for **every odd integer $k \ge 9$** (with the three finite small-odd exceptions $R_2^{\neq}(3) = 11$, $R_2^{\neq}(5) = 14$, and $R_2^{\neq}(7) = 22$).

## Exact Lower Construction and Finite Parametric Forcing Core

1. **Sharp avoiding colouring on $[1, 4t^2 + 6t + 2]$ (`lowerGeneral`, `redImpossible`, `blueImpossible`):**
   Set $m = 2t + 1$, $k = 4t + 1$, and $B = 4t^2 + 6t + 2$, and paint red $= [1, m] \cup \{k, 2k\}$ with blue $= [1, B] \setminus \text{red}$.
   - Every blue integer is at least $m + 1$, so distinct blue $z, w$ satisfy $z + kw \ge (m + 2) + k(m + 1) = 2B + 1$, whereas distinct $x, y \le B$ satisfy $x + y \le 2B - 1$.
   - In red, the largest pair sum is $3k$, forcing $w \in \{1, 2\}$. At $w = 2$, $x + y = z + 2k \ge 2k + 1$ forces $2k \in \{x, y\}$, yielding either $y = z$ or $z = k \in \{x, y\}$ and violating distinctness. At $w = 1$, pairs inside $[1, m]$ satisfy $x + y \le 2m - 1 = k < z + k$; using $k$ forces $y = z$; and pairing $2k$ with $y \le m$ places $z = k + y$ inside the empty gap $(k, 2k)$.

2. **Parametric upper bound at $N = 4t^2 + 6t + 3$ (`force`, `upperShift`, `exactOne`):**
   At $N = 4t^2 + 6t + 3$, the blue-ceiling equation $(N - 1) + N = (2t + 3) + (4t + 1)(2t + 2)$ enters $[1, N]$. Together with $65$ further polynomial identities across $23$ parametric integer coordinates — $15$ affine low terms $\{1, 2, t-1, t, t+1, t+2, 2t, 2t+1, 2t+2, 2t+3, 6t+1, 6t+3, 8t+2, 8t+3, 10t+3\}$ and $8$ quadratic high terms $\{4t^2+t, 4t^2+2t+1, 4t^2+2t+3, 4t^2+3t+1, 4t^2+4t+1, 4t^2+5t+2, 4t^2+6t+2, 4t^2+6t+3\}$ — it forms a minimally two-colour-UNSAT $66$-edge $4$-uniform hypergraph (every single-edge deletion admits an avoiding two-colouring). All $66$ hyperedges keep four pairwise distinct entries inside $[1, N]$ for every $t \ge 2$ (the $23$ labels project onto $17$ distinct integers at $t = 2$, $22$ at $t = 3$, and $23$ globally distinct integers for all $t \ge 4$, with zero intra-edge collisions), so a single finite Boolean refutation settles the entire infinite class.

3. **Sharpness of $t \ge 2$ (`thresholdControl`):**
   At $t = 1$ ($k = 5$), the formula $(k^2 + 4k + 7)/4$ evaluates to $13$, yet colouring $\{1, 2, 3, 5, 9, 10\}$ red avoids every distinct monochromatic solution on $[1, 13]$ (`thresholdControl`), and exact interval search confirms $R_2^{\neq}(5) = 14$.

## Scope

- `TowellDistinctRado4tPlus1.lean` is completely self-contained over Lean 4.36.0 `Init` (`exactOne`, `exactShift`, `upperShift`, `lowerGeneral`, `force`, `thresholdControl`).
- Even $k$ ($k \equiv 0, 2 \pmod 4$) remains untreated here.
- Worldwide literature priority has not been independently certified.

## Reproduction

```bash
# Lean 4.36.0 kernel build and independent replay
lean -DwarningAsError=true -o TowellDistinctRado4tPlus1.olean TowellDistinctRado4tPlus1.lean
LEAN_PATH=. leanchecker -v TowellDistinctRado4tPlus1
LEAN_PATH=. leanchecker --fresh TowellDistinctRado4tPlus1

# Independent exact Python oracle (66 edge-deletion controls, Newton positivity, t = 2..1001 & 10^100, exact SAT k = 3..13)
python3 -I -B verify_towell_rado_4tplus1.py
python3 -I -O -B verify_towell_rado_4tplus1.py
python3 -I -B -W error verify_towell_rado_4tplus1.py
```
