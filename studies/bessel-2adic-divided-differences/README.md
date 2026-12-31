# Exact 2-adic divided-difference classification and Bessel polynomial determinants

Triangular Newton series $F_x(t) = \sum_{j=1}^N c_j x^{j-1} P_j(t)$, where $T_i = i(i+1)/2$ and $P_j(t) = \prod_{i=0}^{j-1}(t - T_i)$, obey a rigid 2-adic cutoff at degree seven: for odd $x$ and same-parity arguments, their first and second divided differences lock modulo $4$ if and only if the first seven coefficients fall into one of eight residue patterns, regardless of how all higher coefficients behave. Because the reverse Bessel polynomials $B_n(x) = y_n(2x)$ expand directly in this basis with 2-adically integral coefficients hitting one of those eight patterns, every three-index Bessel determinant carries an exact 2-adic valuation and can never vanish.

## Main results

Write $S_x(u, v) = F_x[u, v]$ and $D_x(u, v, w) = F_x[u, v, w]$ for the polynomial divided differences defined by $F_x(u) - F_x(v) = (u - v)\, S_x(u, v)$ and $S_x(u, v) - S_x(u, w) = (v - w)\, D_x(u, v, w)$.

1. **Seven-coefficient classification (`Triangular.classification`).** Let $N \ge 7$ and $c_1, \dots, c_N \in \mathbb{Z}$. The simultaneous congruences
   $$S_x(u, v) \equiv x - 1 \pmod 4, \qquad D_x(u, v, w) \equiv 2 \pmod 4$$
   hold for all integers $u \equiv v \equiv w \pmod 2$ and all odd $x$ if and only if
   $$(c_1, c_2, c_3, c_4, c_5, c_6, c_7) \equiv (b, b, 2, -b, 2, 2e, 2f) \pmod 4$$
   for some $b \in \{1, 3\}$ and $e, f \in \{0, 1\}$, with $c_j$ completely arbitrary for every $j \ge 8$. Exactly $8$ of the $4^7 = 16,384$ residue tuples qualify, and the cutoff at $c_7$ is sharp.

2. **Exact 2-adic isometry and unique lifting (`Triangular.fibres`).** Under the same condition on $c$, for any fixed $u \in \mathbb{Z}$ and odd $x$, set $H(z) = S_x(u, u + 2z)$. Then for all distinct $z, r \in \mathbb{Z}$,
   $$H(z) - H(r) = 4(z - r)(1 + 2b) \quad\text{for some } b \in \mathbb{Z}, \qquad v_2(H(z) - H(r)) = 2 + v_2(z - r).$$
   Consequently, for every target $y \equiv x - 1 \pmod 4$ and every $k \ge 0$, the congruence $H(z) \equiv y \pmod{2^{k+2}}$ has a unique solution class modulo $2^k$.

3. **Bessel polynomial determinant valuations.** Put $B_n(x) = y_n(2x) = \sum_{j=0}^n \frac{(n+j)!}{(n-j)!j!} x^j$. For distinct nonnegative indices $a, b, c$ and any nonzero integer $x$, let $u = T_a$, $v = T_b$, $w = T_c$, $L = (u - v)(u - w)(v - w)$, and
   $$\Delta = (B_a(x) - B_b(x))(u - w) - (B_a(x) - B_c(x))(u - v).$$
   Then
   $$v_2(\Delta) - v_2(L) = \begin{cases} 1 + 2v_2(x), & 2 \mid x, \\ 1, & 2 \nmid x \text{ and } (u, v, w) \text{ has mixed parity}, \\ 2, & 2 \nmid x \text{ and } u \equiv v \equiv w \pmod 2. \end{cases}$$
   In particular, $\Delta \ne 0$, so no three points $(T_n, B_n(x))$ are ever collinear for $x \in \mathbb{Z} \setminus \{0\}$.

## Why the mechanism locks at degree seven

Modulo $4$, the triangular numbers repeat with period $8$ as $(0, 1, 3, 2, 2, 3, 1, 0)$, so the first eight nodes $\{T_0, \dots, T_7\}$ contain four even residues and four odd residues. Forming the second divided difference $V_j(u, v, w) = P_j[u, v, w]$ removes two linear factors from $\prod_{i=0}^{j-1}(t - T_i)$ and evaluates the remaining $j - 2$ factors at $u, v, w$. When $u \equiv v \equiv w \pmod 2$ and $j \ge 8$, every term retains at least $4 - 2 = 2$ even factors, forcing $4 \mid P_j(u)$, $4 \mid U_j(u, v)$, and $4 \mid V_j(u, v, w)$ (`Triangular.ztail`). At $j = 7$ only three even nodes ($T_0, T_3, T_4$) have appeared, so $V_7(0, 0, 2) \equiv 2 \pmod 4$ survives and enforces $2 \mid c_7$.

For the reverse Bessel polynomials, $(n - k)(n + k + 1) = 2(T_n - T_k)$ rewrites the explicit sum as
$$B_n(x) = 1 + 2x \sum_{j=1}^n \frac{2^{j-1}}{j!} x^{j-1} P_j(T_n).$$
By Legendre's formula, $v_2(2^{j-1}/j!) = s_2(j) - 1 \ge 0$ for every $j \ge 1$, so multiplying through by the odd part $M_N$ of $N!$ produces integral coefficients $c_j = M_N \cdot 2^{j-1}/j!$ whose first seven residues modulo $4$ equal $M_N \cdot (1, 1, 2, 3, 2, 2, 0) \pmod 4$ — one of the eight admissible patterns. Since $\Delta = 2x L \cdot D_x(u, v, w)$, odd $x$ with common parity immediately gives $v_2(\Delta) - v_2(L) = 1 + 1 = 2$. For odd $x$ with mixed parity, $P_4(t) \equiv t^2(t+1)^2 \pmod 2$ has even second divided difference on every mixed-parity triple, annihilating $V_j \bmod 2$ for all $j \ge 4$ and leaving $D_x \equiv c_2 x V_2 \equiv 1 \pmod 2$, which yields $v_2(\Delta) - v_2(L) = 1$. For even $x$, $B[u, v, w] = 2x^2(1 + O(x))$ directly gives $v_2(\Delta) - v_2(L) = 1 + 2v_2(x)$.

## Scope and priority

The Lean 4.36.0 module formalises Theorems 1 and 2 (the complete general seven-coefficient classification and Hensel lifting theorem for integral triangular Newton series) from `Init` alone; the Bessel determinant specialisation is deduced above via odd-denominator clearing and checked across all regimes by the exact rational Python oracle. These results were derived independently; historical priority in the literature remains unconfirmed.

## Verification

- **Lean 4.36.0 (`Bessel2AdicDividedDifferences.lean`):** standalone `import Init` proof compiled with `-DwarningAsError=true` and replayed with both `leanchecker -v` and `leanchecker --fresh`. All 24 public theorems in `Triangular` depend strictly on `[propext, Classical.choice, Quot.sound]` (`Triangular.small` uses zero axioms), with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact Python oracle (`verify_bessel_2adic.py`):** zero `assert` statements and zero floating-point literals or calls; byte-identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`:
  - `16,384` coefficient vectors modulo $4$ exhaustively classified (`8` accepted),
  - `11` negative controls rejected (each of the $7$ coefficient guards broken individually, mixed parity, even $x$, and incompatible lifting target),
  - `4,096` large signed triples across degrees $N \in [7, 96]$,
  - `32,752` lifting target classes verified through $k = 10$,
  - `24,496` Bessel triples and `16,192` Bessel determinants checked in exact `Fraction` arithmetic.

## Reproducing

```bash
lean -DwarningAsError=true -o Bessel2AdicDividedDifferences.olean Bessel2AdicDividedDifferences.lean
LEAN_PATH=. leanchecker -v Bessel2AdicDividedDifferences
LEAN_PATH=. leanchecker --fresh Bessel2AdicDividedDifferences
python3 -I -B verify_bessel_2adic.py
python3 -I -O -B verify_bessel_2adic.py
python3 -I -B -W error verify_bessel_2adic.py
sha256sum -c SHA256SUMS
```
