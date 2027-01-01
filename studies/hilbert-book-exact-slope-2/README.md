# Hilbert-Book Eventual Exact Slope 2 ($n_{\min}(r) = 2r + 3$)

Duplicating $D I_r$ gives $2r$ arms with zero coercivity margin above $2D^2\|x\|^2$; perturbing the second copy by $M_{ij} = (D+1)\delta_{ij} + 2(i-j)^2 - 2$ buys a $+2D\|x\|^2$ diagonal margin inside the unit-sphere row-norm ceiling while confining the entire off-diagonal defect to three moments $S = \sum x_i$, $T = \sum i x_i$, and $U = \sum i^2 x_i$. Because $(i - j)^2 = i^2 - 2ij + j^2$ has rank $3$, three global moment-correction rows are enough to dominate the negative moment eigenvalues and the Schur cross-term for every $r \ge 1369$, matching the universal lower barrier $n_{\min}(r) > 2r + 2$ from [Foundation-0/math0#203](https://github.com/Foundation-0/math0/pull/203) on the nose.

## Theorem (Three-Moment Integer Realisation)

For every integer $r \ge 1369$, let $R = \lfloor\sqrt{r}\rfloor + 2$, $d = 32 R^2 r^2$, $C = R r^2 d$, and $D = R C$. Define $A \in \mathbb{Z}^{(2r+3)\times r}$ on coordinates $0 \le i, j < r$ by stacking:

1. the $r$ rows of $D I_r$;
2. the $r$ rows of $M_{ij} = (D + 1)\delta_{ij} + 2(i - j)^2 - 2$;
3. three global moment rows with entries $C + dj$, $C + dj^2$, and $C - d(j + j^2)$.

Then every entry of $A$ is nonnegative, every row has squared Euclidean norm at most $D^2$, and for all $x \in \mathbb{Z}^r$ and $t \in \mathbb{Z}$,

$$\|Ax - t\mathbf{1}\|^2 \;\ge\; (2D^2 + 2D - 12)\|x\|^2 + 2t^2.$$

By homogeneity and continuity this extends to all $x \in \mathbb{R}^r$ and $t \in \mathbb{R}$. Setting $F = -A/D$ and choosing $t = (\mathbf{1}^\top Ax)/(2r+1)$ yields the strict Schur residual bound

$$\operatorname{residual}(\|x\|^2, Fx) = \|x\|^2 - \frac{1}{2}\|Fx\|^2 + \frac{(\mathbf{1}^\top Fx)^2}{2(2r+1)} \;\le\; -\frac{D - 6}{D^2}\|x\|^2 \;<\; 0 \qquad (x \ne 0).$$

By `feasibleDim_of_rows` in [#203](https://github.com/Foundation-0/math0/pull/203), this gives $n_{\min}(r) \le 2r + 3$. By `feasible_lower_bounds` in [#203](https://github.com/Foundation-0/math0/pull/203), every $r \ge 12$ satisfies $n_{\min}(r) > 2r + \frac{2r}{r - 2\sqrt{r} - 1} > 2r + 2$. Therefore

$$n_{\min}(r) = 2r + 3 \qquad (r \ge 1369).$$

## Mechanism and Remaining Threshold Gap

Why $2r + 3$ cannot drop to $2r + 2$, and why the threshold $r \ge 1369$ is an artifact of the convenient integer scaling rather than a wall of the matrix family, both come from the same two inequalities on the tail-row constant ratio $C/D$:

- Row-norm feasibility ($r C^2 \le D^2$) forces $C/D \le 1/\sqrt{r}$.
- Eliminating $t$ against the three tail rows requires $3 C^2 > (2D + 3C)^2/(2r + 1)$, which forces $C/D > 2/(\sqrt{6r + 3} - 3)$.

That window opens at $r = 42$ — the exact integer where the universal lower bound $2r + \frac{2r}{r - 2\sqrt{r} - 1}$ drops below $2r + 3$ (for $12 \le r \le 41$, it forces $n_{\min}(r) \ge 2r + 4$). The verbatim integer scaling $R = \lfloor\sqrt{r}\rfloor + 2$ already passes the exact $3 \times 3$ Sylvester Schur criterion starting at $r = 140$, and replacing $R$ by a tight rational ratio $C/D \approx 1/\sqrt{r}$ makes the same three-moment matrix pass from $r = 42$ onward. Closing $42 \le r \le 1368$ in Lean and resolving the small-rank regime $8 \le r \le 41$ remain open.

## Scope

- `HilbertBookExactSlope2.lean` is self-contained over Lean 4.36.0 `Init` alone; it certifies the integer energy inequality, entry nonnegativity, and squared row-norm ceilings (`step`, `bulk`, `finish`, `sqUp`, `strike`).
- The geometric deduction $n_{\min}(r) = 2r + 3$ uses `feasibleDim_of_rows` and `feasible_lower_bounds` from [Foundation-0/math0#203](https://github.com/Foundation-0/math0/pull/203).
- Independent literature priority has not been established.

## Reproduction

```bash
# Lean 4.36.0 kernel build and independent replay
lean -DwarningAsError=true -o HilbertBookExactSlope2.olean HilbertBookExactSlope2.lean
LEAN_PATH=. leanchecker -v HilbertBookExactSlope2
LEAN_PATH=. leanchecker --fresh HilbertBookExactSlope2

# Independent exact-integer Schur oracle (48,632 ranks + 10 negative controls)
python3 -I -B verify_hilbert_book_slope2.py
python3 -I -O -B verify_hilbert_book_slope2.py
python3 -I -B -W error verify_hilbert_book_slope2.py
```
