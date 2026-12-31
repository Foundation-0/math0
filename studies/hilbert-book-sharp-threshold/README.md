# Hilbert-Book Universal Obstructions and Exact Sharp Thresholds ($r = 37$ and $r = 42$)

Coordinate coercivity and nonnegative row geometry force every Hilbert-Book matrix $A \in \mathbb{Z}_{\ge 0}^{n \times r}$ to satisfy $n \ge \max(9, 2r + 3)$ and $n(r - 1) > 2r^2$ ($r \ge 2$), while adding the single all-ones test eliminates $n = 2r + 3$ completely up to rank $36$ under matrix coercivity and up to rank $41$ under the star-cone criterion. On the other side, rescaling the three-moment construction with precision parameter $K = 10000$ attains $n = 2r + 3$ from the exact opening rank of both windows, proving both sharp dichotomies end-to-end inside Pure-`Init` Lean 4.36.0:

$$n_{\min}(r) = 2r + 3 \iff r \ge 37 \qquad (\text{matrix coercivity } \|Ax - t\mathbf{1}\|^2 > 2D^2\|x\|^2),$$

$$n_{\min}^{\mathrm{cone}}(r) = 2r + 3 \iff r \ge 42 \qquad (\text{star-cone coercivity } \|Ax - t\mathbf{1}\|^2 > 2D^2\|x\|^2 + 2t^2).$$

The star-cone theorem also closes the remaining threshold gap $42 \le r \le 1368$ left open by the integer scaling in [Foundation-0/math0#212](https://github.com/Foundation-0/math0/pull/212), matching the universal lower barrier from [Foundation-0/math0#203](https://github.com/Foundation-0/math0/pull/203) at the exact integer where the three-row window opens.

## Main Theorems (`HilbertBookSharpThreshold.lean`)

Let $A \in \mathbb{N}^{n \times r}$ with $D > 0$, $r \ge 1$, and squared row-norm ceiling $\sum_{j=0}^{r-1} A_{ij}^2 \le D^2$ for every row $0 \le i < n$ (`Book.Rows`). Define two coercivity predicates over $(x, t) \in \mathbb{Z}^r \times \mathbb{Z} \setminus \{(0, 0)\}$:

- **Matrix coercivity** (`Book.Coercive`, `Book.ExistsValid n r`): $\|Ax - t\mathbf{1}\|^2 > 2D^2\|x\|^2$.
- **Star-cone coercivity** (`Book.CoerciveCone`, `Book.ExistsValidCone n r`): $\|Ax - t\mathbf{1}\|^2 > 2D^2\|x\|^2 + 2t^2$ (equivalent to the negative-orthant Schur residual criterion `Barrier.residual < 0` with denominator $n - 2$ in [#203](https://github.com/Foundation-0/math0/pull/203)).

1. **Zero-axiom universal coordinate obstructions (`Book.budget`, `Book.scale`, `Book.sharp`, `Book.lower`, `Book.cone_sharp`, `Book.cone_lower`):**
   Testing $x = k e_j, t = D$ across $0 \le j < r$ and using entrywise nonnegativity ($Q = \sum_{ij} A_{ij}^2 \le D\sum_{ij} A_{ij} = P$) and row-norm mass ($Q \le nD^2$) yields $2rk^2 < n(k^2 - 2k + r)$ for every integer $k \ge 2$ under matrix coercivity and $2r(k^2 + 1) < n(k^2 - 2k + r)$ under star-cone coercivity. Setting $k = 2$ and $k = r$ gives:
   - Matrix coercivity: $9 \le n$, $2r + 3 \le n$ for all $r \ge 1$, and $2r^2 < (r - 1)n$ for all $r \ge 2$.
   - Star-cone coercivity: $11 \le n$, $2r + 3 \le n$ for all $r \ge 1$, and $2(r^2 + 1) < (r - 1)n$ for all $r \ge 2$.
   All six theorems are proved in constructive `Nat` arithmetic with **zero axiom dependencies**.

2. **Exact phase-transition obstructions (`Book.master_sqrt`, `Book.no_2r3_below_37`, `Book.no_cone_2r3_below_42`):**
   For any positive integers $p, q$ with $rq^2 \le p^2$, the polynomial row identity $(p + q)^2 q_i t_i^2 - (p q_i + q t_i^2)^2 = (t_i^2 - q_i)(p^2 q_i - q^2 t_i^2) \ge 0$ avoids square roots completely and couples the $r$ coordinate tests with the all-ones test $x = \mathbf{1}$. Setting $k = n$ (matrix) or $k = n - 2$ (star-cone) proves:
   - $64r < k^2$ for all $r \ge 1$ (`Book.master_sqrt`, i.e. $n > 8\sqrt{r}$ for matrix coercivity and $n > 2 + 8\sqrt{r}$ for star-cone coercivity);
   - $n \ge 2r + 4$ for every $1 \le r \le 36$ under matrix coercivity (`Book.no_2r3_below_37`, `propext` only);
   - $n \ge 2r + 4$ for every $1 \le r \le 41$ under star-cone coercivity (`Book.no_cone_2r3_below_42`, `propext` only).

3. **Rescaled three-moment construction and exact sharp dichotomies (`Book.strike37`, `Book.strike42`, `Book.exact_threshold_37`, `Book.exact_threshold_cone_42`):**
   With $K = 10000$, $u = \lfloor\sqrt{10^8 r}\rfloor + 2$, $L = r^6$, $D = u L^2$, $C = 10000 L^2$, and $d = u L$, stacking $D I_r$, $M_{ij} = (D + 1)\delta_{ij} + 2(i - j)^2 - 2$, and the three moment rows $(C + dj, C + dj^2, C - d j(j+1))$ gives a nonnegative $(2r+3)\times r$ integer matrix satisfying exact squared row norms $\le D^2$ (`Book.tmMat_rows`) and:
   - For all $r \ge 37$ (`Book.strike37`): $10(2D^2 + D)\|x\|^2 + t^2 \le 10\|Ax - t\mathbf{1}\|^2$.
   - For all $r \ge 42$ (`Book.strike42`): $(2D^2 + D)\|x\|^2 + 2t^2 \le \|Ax - t\mathbf{1}\|^2$.
   Combining the obstruction and construction theorems establishes both exact iff characterisations:
   - `Book.exact_threshold_37`: `ExistsValid (2 * r + 3) r ↔ 37 ≤ r` for all $r \ge 1$.
   - `Book.exact_threshold_cone_42`: `ExistsValidCone (2 * r + 3) r ↔ 42 ≤ r` for all $r \ge 1$.

## Why the Two Thresholds Separate at 37 and 42

With $2r$ bulk rows and $3$ moment rows of constant scale $C/D \approx 1/\sqrt{r}$, absorbing the $t$ variable against the three tail rows requires $3C^2 > (2D + 3C)^2 / k$, where $k = n = 2r + 3$ for matrix coercivity and $k = n - 2 = 2r + 1$ for star-cone coercivity. Substituting $C/D = 1/\sqrt{r}$ gives:

- Matrix coercivity ($k = 2r + 3$): $3(2r + 3) > (2\sqrt{r} + 3)^2 \iff 2r > 12\sqrt{r} \iff r > 36$, opening at $r = 37$.
- Star-cone coercivity ($k = 2r + 1$): $3(2r + 1) > (2\sqrt{r} + 3)^2 \iff 2r - 6 > 12\sqrt{r} \iff r \ge 42$, opening at $r = 42$.

Because the same quadratic inequality appears in the coordinate + all-ones lower barrier (`Book.master_b3`), neither threshold is an artifact of the three-moment ansatz; both are exact phase transitions for $n = 2r + 3$. Determining exact minimal arm counts $n_{\min}(r)$ in the finite below-threshold bands ($2 \le r \le 36$ for matrix coercivity, $8 \le r \le 41$ for star-cone coercivity) remains open.

## Scope and Verification Ledger

- `HilbertBookSharpThreshold.lean` imports `Init` only, compiles under Lean 4.36.0 with `-DwarningAsError=true`, and replays cleanly under `leanchecker -v` and `leanchecker --fresh`.
- Universal coordinate obstruction theorems (`Book.budget`, `Book.scale`, `Book.sharp`, `Book.lower`, `Book.cone_sharp`, `Book.cone_lower`) have **zero axioms**; the finite-table phase obstructions (`Book.no_2r3_below_37`, `Book.no_cone_2r3_below_42`) depend only on `[propext]`; the integer three-moment theorems and master dichotomies use only Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms).
- `verify_hilbert_book_sharp_threshold.py` is an independent exact-integer Bareiss–Sylvester and slack-identity oracle (zero bare `assert`s, zero floating-point arithmetic), verified across 3 rounds of 3 strict Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- Geometric transport from `Book.strike42` to `feasibleDim r (2 * r + 3)` uses `feasibleDim_of_rows` from [Foundation-0/math0#203](https://github.com/Foundation-0/math0/pull/203).
- Independent literature priority has not been established.

## Reproduction

```bash
# Lean 4.36.0 kernel compile and independent replay
lean -DwarningAsError=true -o HilbertBookSharpThreshold.olean HilbertBookSharpThreshold.lean
LEAN_PATH=. leanchecker -v HilbertBookSharpThreshold
LEAN_PATH=. leanchecker --fresh HilbertBookSharpThreshold

# Exact-integer Python oracle (3 strict modes)
python3 -I -B verify_hilbert_book_sharp_threshold.py
python3 -I -O -B verify_hilbert_book_sharp_threshold.py
python3 -I -B -W error verify_hilbert_book_sharp_threshold.py
```
