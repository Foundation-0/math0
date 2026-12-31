# Higher-Order $p$-Adic Valuation Rigidity, Differential-Ideal Tree Laws, and Bessel–Vandermonde Cancellation Walls

Exact $p$-adic valuation laws for iterated polynomial operators and polynomial-Vandermonde determinants turn out to split along surprisingly sharp structural boundaries once one leaves the lowest order: for nested nonlinear orbit differences, exact $2$-adic preservation is governed by two explicit polynomial cosets modulo differential ideals, bifurcates cleanly at step $2$ by leaf-count parity, and collapses unconditionally for every odd prime; for Bessel–Vandermonde determinants $\Delta_d(n_0, \dots, n_d; x)$, order $d = 4$ is globally rigid while order $d = 3$ partitions into five exact rigid regimes and three complementary walls where $d = 4$ rigidity forces unique all-depth Hensel lifting and unbounded $2$-adic valuation excess.

This directory contains a self-contained, zero-dependency Pure-`Init` **Lean 4.36.0** formalisation (`import Init` only, zero Mathlib, `180` public theorems, `0` `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`) paired with an exact integer/rational Python verification oracle (`29,132` checks, zero floats, zero `assert` statements, zero `/` operators).

---

## 1. Mod-$2$ Tree Classification, Step-$2$ Odd-Leaf Law, and Odd-Prime Obstruction

**Module:** [`Mod2TreeClassificationAndStep2Law.lean`](Mod2TreeClassificationAndStep2Law.lean) (`Mod2TreeWalls`, 98 public theorems)

For a step size $s \in \mathbb{Z}$ and polynomial $B \in \mathbb{Z}[x]$, write $F_{s,B}(x) = x + s B(x)$. Assign to each leaf of a finite ordered binary tree $T$ an integral polynomial $B_\ell$ and iteration count $n_\ell = (2k_\ell + 1)2^{e_\ell} \ge 1$, defining leaf displacements $D^{(s)}_{\mathrm{leaf}(B,n)}(x) = F_{s,B}^{\circ n}(x) - x$ and internal fork differences $D^{(s)}_{(L,R)}(x) = D^{(s)}_L(x + D^{(s)}_R(x)) - D^{(s)}_L(x)$. For any triple $(a, b, c)$, let $\Delta = (b - a)(c - a)(c - b)$ and
$$M_T^{(s)}(a, b, c) = \det \begin{pmatrix} 1 & a & D_T^{(s)}(a) \\ 1 & b & D_T^{(s)}(b) \\ 1 & c & D_T^{(s)}(c) \end{pmatrix}.$$

### Main Proved Theorems

1. **Complete Mod-$2$ Tree and Orbit Classification (`leaf_and_fork_imp_cosets`, `tree_classification_iff`, `orbit_classification_iff`):** Define the two polynomial cosets
   $$C_1 = 1 + x + x^2 + x^4(x + 1)^4 \mathbb{Z}[x] + 2\mathbb{Z}[x], \qquad C_0 = x + x^2 + x^3(x + 1)^3 \mathbb{Z}[x] + 2\mathbb{Z}[x].$$
   A polynomial $B \in \mathbb{Z}[x]$ preserves the exact step-$4$ tree valuation $v_2(M_T^{(4)}(a,b,c)) = W_4(T) + v_2(\Delta)$ (where $W_4(T) = \sum_\ell (2 + e_\ell)$) across all homogeneous binary trees—and in fact already across the two minimal trees $\mathrm{leaf}(B, 1)$ and $\mathrm{fork}(\mathrm{leaf}(B, 1), \mathrm{leaf}(B, 1))$—if and only if $B \in C_1 \cup C_0$. Every independent-leaf tree with all leaves in $C_1$ (or all in $C_0$) satisfies the exact valuation law (`tree4_det_inC1`, `tree4_det_inC0`). Requiring additionally the odd-displacement orbit law ($B(x) \equiv 1 \pmod 2$ for all $x$) isolates $C_1$ uniquely (`orbit_classification_iff`, `tree4_orbit_inC1`).
   - **Sharp refutation of the $x^3(x+1)^3$ extension (`B_bad_not_inC1`, `B_bad_fork_jump`):** The polynomial $B_{\mathrm{bad}}(x) = 1 + x + x^2 + x^3(x+1)^3$ satisfies the single-leaf determinant law everywhere, yet fails at $\mathrm{fork}(\mathrm{leaf}, \mathrm{leaf})$ on $(0, 2, 4)$ with exact determinant $2^9 \cdot 17057544865964825780476881$ ($v_2 = 9 \ne 8$), because $(x^3(x+1)^3)' \equiv x^2(x+1)^2 \pmod 2$ perturbs the quadratic divided difference of $B' B$. In $C_0$, vanishing at $0, 1 \pmod 2$ cancels this perturbation modulo $x^3(x+1)^3$.
   - **Strict enlargement beyond $\mathbb{F}_2[x^2]$ (`B_nonsq_inC1`):** Because $x^4(x+1)^4 \mathbb{F}_2[x]$ is closed under formal differentiation in $\mathbb{F}_2[x]$, $C_1$ strictly contains polynomials outside $\mathbb{F}_2[x^2]$, such as $1 + x + x^2 + x^5 + x^9 = 1 + x + x^2 + x \cdot x^4(x+1)^4$.
2. **Exact Step-$2$ Odd-Leaf Dichotomy (`step2_dichotomy_iff`, `step2_even_universal_jump`):** Dropping the step size from $4$ to $2$ with weight $W_2(T) = \sum_\ell (1 + e_\ell)$, an arbitrary independent-leaf tree over $C_1$ (or all over $C_0$) satisfies the exact valuation $v_2(M_T^{(2)}(a,b,c)) = W_2(T) + v_2(\Delta)$ for all triples if and only if every leaf count $n_\ell$ is odd (`AllOdd T`). Whenever even a single leaf has $2 \mid n_\ell$, the second iterate falls into $4 I_4$ (resp. $4 I_3$), propagating through every enclosing fork to force $2^{W_2(T)+1} \Delta \mid M_T^{(2)}(a, b, c)$ globally.
3. **Odd-Prime Universal Impossibility (`odd_prime_deriv_vanishes`, `odd_prime_impossibility`):** For every odd prime $p \ge 3$, every step $p^s$ ($s \ge 1$), and every $B \in \mathbb{Z}[x]$, exact $p$-adic tree valuation preservation fails already on the two-tree set $\{T_1, T_4\}$ (single leaf and $4$-leaf right-nested fork). If $p \nmid B[a, b, c]$ for all $a, b, c \in \mathbb{Z}$ and $p \nmid B'(x)$ for all $x$, the secant slopes of $B$ over $\mathbb{F}_p$ would force a fixed-point-free involution on $\mathbb{F}_p$, contradicting $2 \nmid p$; at any root $r$ of $B' \equiv 0 \pmod p$, the leading term $(B')^3 B$ of $T_4$ has a triple root at $r$ modulo $p$, forcing a valuation jump at $(r, r + p, r + 2p)$.

---

## 2. Higher-Order Bessel–Vandermonde Rigidity and Hensel Cancellation Walls

**Module:** [`HigherOrderBesselDividedDifferences.lean`](HigherOrderBesselDividedDifferences.lean) (`HigherOrderBessel`, 82 public theorems)

Let $T_n = n(n+1)/2$, let $B_n(x) = y_n(2x)$ denote the integer-coefficient Bessel polynomials ($B_0 = 1$, $B_1 = 1 + 2x$, $B_{n+2}(x) = (4n+6)x B_{n+1}(x) + B_n(x)$), and let
$$\Delta_d(n_0, \dots, n_d; x) = \det\bigl(1, T_{n_i}, \dots, T_{n_i}^{d-1}, B_{n_i}(x)\bigr)_{0 \le i \le d}, \qquad V_d(u_0, \dots, u_d) = \prod_{0 \le i < j \le d} (u_j - u_i).$$
Writing $P_j(u) = \prod_{i=0}^{j-1}(u - T_i)$ for the triangular Newton basis and $P_j[u_0, \dots, u_d]$ for its $d$-th divided difference, Legendre's identity $v_2(j!) + s_2(j) = j$ (`legendre`) gives the exact integral Newton expansion (`bessel_newton_eq`)
$$\mathrm{oddPart}(N!)\, B_n(x) = \mathrm{oddPart}(N!) + 2x \sum_{j=1}^N c_{N,j} x^{j-1} P_j(T_n) \qquad (n \le N),$$
with $v_2(c_{N,j}) = s_2(j) - 1$, yielding $\mathrm{oddPart}(N!)\, \Delta_d = 2x\, V_d\, W_d$ (`oddFact_mul_det3`, `oddFact_mul_det4`).

### Main Proved Theorems

1. **Universal Parity-Count Zero-Tail Cutoff and Sharpness (`universal_same_parity_cutoff`, `cutoff_sharp_d2_m2`, `cutoff_sharp_d3_m4`, `cutoff_sharp_d4_m3`):** For every order $d \ge 1$, modulus $2^m$, and same-parity $(d+1)$-tuple $(u_0, \dots, u_d)$, $2^m \mid P_j[u_0, \dots, u_d]$ for all $j \ge 2(d + m)$. The threshold is sharp at $j = 2(d+m) - 1$: $P_7[2,0,0] \equiv 2 \pmod 4$, $P_{13}[1,1,1,1] \equiv 8 \pmod{16}$, and $P_{13}[1,1,1,1,1] \equiv 4 \pmod 8$.
2. **Global Rigidity at Order $d = 4$ (`W6_same_mod2`, `W5_same_mod4`, `W4_same_mod8`, `bessel_d4_complete_rigidity`):** For all indices $n_0, \dots, n_4 \in \mathbb{N}$ and all $x \in \mathbb{Z}$ with $v_2(V_4) = v_V$, there is zero $2$-adic cancellation:
   $$v_2(\Delta_4) - v_V = \begin{cases} 1 + 4 v_2(x) & \text{if } 2 \mid x, \\ 1 & \text{if } x \text{ is odd and } (T_{n_i}) \text{ has mixed parity}, \\ 3 & \text{if } x \text{ is odd and } (T_{n_i}) \text{ has common parity}. \end{cases}$$
   The common-parity case is proved cleanly by a four-stage finite cascade $W_6 \equiv 0 \pmod 2 \to W_5 \equiv 0 \pmod 4 \to W_4 \equiv 4 \pmod 8 \to W_3 \bmod 16$, using only the universal zero-tail cutoff and cyclic coordinate swaps.
3. **General-$d$ Even-$x$ Rigidity Threshold (`bessel_general_d_even_rigidity`, `popcount_two_pow`):** For every order $d \ge 1$ and every $x \in \mathbb{Z}$ satisfying $v_2(x) = e \ge s_2(d)$—in particular, for every power of two $d = 2^m$ and every even $x$—the leading $j = d$ term strictly dominates all higher terms, giving exact valuation $v_2(W_d) = s_2(d) - 1 + (d - 1)e$ (hence $v_2(2x W_d) = s_2(d) + d e$) globally across all tuples.
4. **Complete Order-$d = 3$ Six-Regime Rigidity and Three-Wall Hensel Dichotomy (`bessel_d3_five_rigid_regimes`, `hensel_lift_pow2`, `triangular_surj_mod_pow2`, `bessel_d3_hensel_wall_*`, `bessel_d3_unbounded_*`):** Every 4-tuple $(n_0, n_1, n_2, n_3)$ and integer $x$ falls into one of five exact rigid regimes or three complementary cancellation walls:

| Regime / Wall | Condition on $x$ | Condition on $(T_{n_0}, T_{n_1}, T_{n_2}, T_{n_3})$ | Exact Law / Wall Behaviour for $v_2(\Delta_3) - v_2(V_3)$ |
|---|---|---|---|
| Rigid 1 | $v_2(x) = e \ge 2$ | arbitrary | $= 2 + 3e$ |
| Rigid 2 | $v_2(x) = 1$ | $\sum T_{n_i}$ even | $= 5$ |
| Rigid 3 | $x$ odd | $\#\text{odd} \in \{1, 3\}$ | $= 1$ |
| Rigid 4 | $x$ odd | $\#\text{odd} = 2$, $\sum T_{n_i} \equiv 2 \pmod 4$ | $= 2$ |
| Rigid 5 | $x$ odd | common parity, $\sum T_{n_i} \equiv x - 1 \pmod 4$ | $= 4$ |
| **Wall 1 (same parity)** | $x$ odd | common parity, $\sum T_{n_i} \equiv x + 1 \pmod 4$ | $\ge 5$, unbounded ($\ge 5 + k$ for all $k$) |
| **Wall 2 (balanced 2/2)** | $x$ odd | $\#\text{odd} = 2$, $\sum T_{n_i} \equiv 0 \pmod 4$ | $\ge 3$, unbounded ($\ge 3 + k$ for all $k$) |
| **Wall 3 (dyadic $v_2(x)=1$)** | $v_2(x) = 1$ | $\sum T_{n_i}$ odd | $\ge 6$, unbounded ($\ge 6 + k$ for all $k$) |

On each of the three walls, $W_3(u_0, u_1, u_2, u_3 + 2z) - W_3(u_0, u_1, u_2, u_3 + 2r) = 2(z - r)\, W_4(\dots)$ combines with global $d = 4$ rigidity to turn $z \mapsto W_3(\dots, u_3 + 2z)$ into an exact $2$-adic isometry of step $8$, $2$, or $16$. Generalized Hensel lifting (`hensel_lift_pow2`) gives a unique residue class mod $2^k$ at every depth $k$, and surjectivity of triangular numbers modulo $2^k$ in every window of length $2^{k+1}$ (`triangular_surj_mod_pow2`) constructs actual Bessel indices $n_3 > \max(n_0, n_1, n_2)$ satisfying $2^{v_V + v_0 + k} \mid \Delta_3$ for every $k \in \mathbb{N}$ ($v_0 = 5, 3, 6$).

---

## Scope and Limitations

The tree classification covers all single-variable polynomials over $\mathbb{Z}$ with step $2$ or $4$ (and all odd prime powers $p^s$ for the obstruction); multi-variable coupled systems and higher-order Vandermonde trees ($> 3$ points) are not treated here. The Bessel–Vandermonde classification is complete for $d = 3$ and $d = 4$ and for the even-$x$ threshold $v_2(x) \ge s_2(d)$ at all $d \ge 1$; odd-$x$ rigidity versus cancellation for $d \ge 5$ remains open. Publication priority for these specific characterisations has not been independently verified.

---

## Independent Verification

All source files compile cleanly under Lean `v4.36.0` with `import Init` only (zero external packages):

```bash
# 1. Compile both Pure-Init Lean 4.36.0 modules with warnings as errors
elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true -o Mod2TreeClassificationAndStep2Law.olean Mod2TreeClassificationAndStep2Law.lean
elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true -o HigherOrderBesselDividedDifferences.olean HigherOrderBesselDividedDifferences.lean

# 2. Independent kernel replay (-v and --fresh)
LEAN_PATH=. elan run leanprover/lean4:v4.36.0 leanchecker -v Mod2TreeClassificationAndStep2Law
LEAN_PATH=. elan run leanprover/lean4:v4.36.0 leanchecker --fresh Mod2TreeClassificationAndStep2Law
LEAN_PATH=. elan run leanprover/lean4:v4.36.0 leanchecker -v HigherOrderBesselDividedDifferences
LEAN_PATH=. elan run leanprover/lean4:v4.36.0 leanchecker --fresh HigherOrderBesselDividedDifferences

# 3. Axiom audit across all 180 public theorems (98 + 82)
LEAN_PATH=. elan run leanprover/lean4:v4.36.0 lean CheckAxioms.lean

# 4. Exact integer/rational Python verification across three execution modes
python3 -I -B verify_padic_higher_order_rigidity.py
python3 -I -O -B verify_padic_higher_order_rigidity.py
python3 -I -B -W error verify_padic_higher_order_rigidity.py
```

- **Lean 4.36.0 (`-DwarningAsError=true`):** both modules exit `0` with zero warnings and zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`).
- **Kernel replay (`leanchecker -v` & `leanchecker --fresh`):** both modules pass both replay modes with exit `0`.
- **Axiom audit (`CheckAxioms.lean`):** all `180/180` public theorems (`98` in `Mod2TreeWalls`, `82` in `HigherOrderBessel`) depend only on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Exact Python oracle (`verify_padic_higher_order_rigidity.py`):** byte-identical `ALL_PASS total_checks=29132` (`WALL_A_PASS checks=3658`, `WALL_B_PASS checks=25474`, including negative boundary controls) across `-I -B`, `-I -O -B`, and `-I -B -W error`; AST audit confirms `0` `Assert` nodes, `0` `/` division operators, and `0` floats.
