# Balanced signed 4-cube bounds for the Ramsey multiplicities of $K_5$ and $K_6$

Refining the rational cut weights inside the 512-part ($K_5$) and 2048-part ($K_6$) balanced signed 4-cube step graphons improves both recorded upper bounds in `teorth/optimizationproblems` (commit `4d32733b`) by more than $10^{-18}$ and $10^{-22}$, respectively, and pins both irrational stationary roots inside intervals of width $< 5 \times 10^{-11}$. Because those improvements evaluate the same univariate polynomials as the existing signed-split skeletons at closer continued-fraction convergents, the numerical gain by itself would only be a sharper rational snapshot; what gives the construction its real mathematical boundary is a four-cycle non-negativity and Schatten-4 inequality showing that no balanced refinement of any block size can pull either family below its continuous algebraic minimum. Both unrestricted Ramsey multiplicity constants $c_5$ and $c_6$ remain open.

## Construction and exact polynomials

For $n \in \{5, 6\}$ with $L = 2^{n-3} \in \{4, 8\}$, index $32 L^2$ equal-weight blocks by $(u, v, w, a) \in \mathbb{F}_2^{n-3} \times \mathbb{F}_2^4 \times \mathbb{F}_2^{n-3} \times \mathbb{F}_2$ ($512$ parts for $K_5$, $2048$ parts for $K_6$). Take the elliptic quadratic form $Q_4(dv) = \mathbf{1}[|dv| \in \{1, 2\}]$ on $\mathbb{F}_2^4$, its 4-cube fractional cut $F_4 = \{e_0, e_1, e_2, e_3\}$, and the symmetric Jordan–Wigner phase $\phi(v, i) = \operatorname{popcount}(v \bmod 2^i) \bmod 2$, which frustrates every square of $Q_4$:

$$\phi(v, i) \oplus \phi(v \oplus e_j, i) \oplus \phi(v, j) \oplus \phi(v \oplus e_i, j) = 1 \qquad (0 \le j < i < 4).$$

For a blue fractional parameter $r \in (0, 1/2]$ (equivalently low red probability $q = 1 - 2r$):

- if $dw \neq 0$, the edge is red when $Q_4(dv) \oplus \langle du, dw \rangle = 1$ and blue otherwise;
- if $dw = 0$ and $|dv| = 2$, the edge is red; if $dw = 0$ and $|dv| \in \{0, 3, 4\}$, the edge is blue;
- if $dw = 0$ and $dv = e_i$, the blue density is $2r$ when $a \oplus a' = \phi(v, i)$ and $0$ otherwise (red density $1 - \text{blue}$).

Counting orbits over $(u, v, w)$ produces 16 nonzero $(c, a, b, h, d)$ rows for $K_5$ and 25 rows for $K_6$ (41 rows in total), where $c \in \{0, 1\}$ marks colour, $(a, b, h)$ records fractional edge counts across distinct $w$-fibers, and $d$ is the cycle rank of the fractional subgraph. Evaluating the balanced split yields the exact monochromatic $K_n$ densities:

$$P_5(r) = \frac{7459 - 3220 r + 5010 r^2 - 770 r^3 + 185 r^4 + 40 r^6}{2^{22}},$$
$$P_6(r) = \frac{801256 - 175500 r + 320700 r^2 - 30420 r^3 + 12420 r^4 + 1002 r^5 + 2640 r^6 + 240 r^8 + 320 r^9}{2^{34}}.$$

With $q = 1 - 2r$, $P_5$ agrees identically with the 512-part polynomial of `[Kaw2026-89b]`, and $P_6$ agrees identically with the 2048-part polynomial of `[Par2026]`, `[Du2026-89c]`, and `[NW2026-89c]`.

## Certified rational bounds and algebraic minima

| Family | Parameter $r$ ($q = 1 - 2r$) | Exact fraction $P_n(r)$ | Decimal value | Gap vs. prior catalogue |
| :--- | :--- | :--- | :--- | :--- |
| $K_5$ prior (`[Kaw2026-89b]`) | $\frac{3417}{9883}$ ($\frac{3049}{9883}$) | `1610998912284106855769456749 / 977085763430832241672736210944` | `0.0016487794342918488682...` | baseline |
| $K_5$ compact | $\frac{15033}{43480}$ ($\frac{6707}{21740}$) | `1168152889275177906235096808569 / 708495548270167254878283366400000` | `0.0016487794342918463795...` | $-2.488708 \times 10^{-18}$ ($> 10^{-18}$) |
| $K_5$ tighter | $\frac{157879}{456634}$ ($\frac{70438}{228317}$) | `15673714979759994163603416177079938391 / 9506253325201064188052898478602128982016` | `0.001648779434291846379485...` | $-2.488718 \times 10^{-18}$ ($1.07 \times 10^{-23}$ tighter) |
| $K_6$ prior (`[NW2026-89c]`) | $\frac{1609}{5682}$ ($\frac{1232}{2841}$) | `74914549705283230600451866438529054135 / 1657108492662805434606443703473304860884992` | `0.74068776293521557521... * 2^-14` | baseline |
| $K_6$ compact | $\frac{19547}{69028}$ ($\frac{14967}{34514}$) | `215900042162730926088628274586379576970198961019 / 4775705051176300900732593966454836906269086029185024` | `0.74068776293521556787... * 2^-14` | $-4.480095 \times 10^{-22}$ ($> 10^{-22}$) |
| $K_6$ tighter | $\frac{88766}{313467}$ ($\frac{135935}{313467}$) | `177317484356058583191507813054634696381717660665298943 / 3922259566132139792965847407095371200939231757396361609216` | `0.7406877629352155678732... * 2^-14` | $-4.480449 \times 10^{-22}$ ($3.54 \times 10^{-26}$ tighter) |

The kernel-checked derivative sign changes (`stationary5` and `stationary6`) bracket the unique real algebraic minima at:

- $r_5^* \in \bigl(\frac{71423}{206577},\; \frac{157879}{456634}\bigr)$, with $P_5(r_5^*) = 0.0016487794342918463794850743\ldots$ (tighter witness within $10^{-27}$);
- $r_6^* \in \bigl(\frac{88766}{313467},\; \frac{19547}{69028}\bigr)$, with $P_6(r_6^*) = 0.74068776293521556787327272\ldots \cdot 2^{-14}$ (tighter witness within $3 \times 10^{-29}$).

## Why balanced refinements stop at the two-part sign split

Suppose every fractional edge $e \in F_4$ is refined by an arbitrary non-negative balanced kernel $M_e(x, y) = 1 + \Delta_e(x, y) \ge 0$ of any refinement order $m \ge 2$ (or continuous), with unit row and column averages ($\mathbb{E}_y[\Delta_e] = \mathbb{E}_x[\Delta_e] = 0$) and $r M_e \le 1$.

1. **Forest rows vanish ($d = 0$):** integrating out leaves eliminates every $\Delta_e$, leaving forest contributions fixed at $(1-r)^e$ and $r^e$.
2. **Colour separation of cycles ($d \ge 1$):** in a red clique, diagonals at $|dv| = 0$ are blue ($Q_4(0) = 0$), so the only red cycle motif is a non-degenerate square $C_4$ of $Q_4$ (weight $R = 135$ for $K_5$, $R = 6615$ for $K_6$). In a blue clique, diagonals at $|dv| = 2$ are red ($Q_4 = 1$), so every blue cycle lives on repeated vertices of single fractional edges as complete bipartite subgraphs $K_{p,q}$ ($K_{2,2}$ weight $A = 75$ for $K_5$, $A = 4590$ for $K_6$).
3. **Four-cycle non-negativity and Schatten-4 bound:** on a red $C_4$, $\mathbb{E}[\prod_{i=1}^4 (1 - r M_{e_i})] = (1 - r)^4 + r^4(t(C_4; M) - 1)$. Non-negativity forces $t(C_4; M) \ge 0$, capping the red gain at $-r^4$ (dropping non-negativity lets the balanced matrix `((3,-1),(-1,3))` drive the four-cycle trace to $-15$, which the verifier checks explicitly). Schatten-4 Hölder gives $1 - t(C_4; M) \le \frac{1}{4}\sum_{i=1}^4 s_{e_i}$ with $s_e = \|\Delta_e\|_{S_4}^4 = t(K_{2,2}, M_e) - 1$, so attaining $t(C_4; M) = 0$ forces average $s_e \ge 1$.
4. **Sharp kink at $s = 1$:** on $s \in [0, 1]$ and $r \in (0, 1/2]$, blue cycle costs grow with slope at most $U r^4$, while red $C_4$ gain has slope $-R r^4$. The certified inequalities $2A \ge R > U$ (`150 >= 135 > 85` for $K_5$; `9180 >= 6615 > 5697.5` for $K_6$) force $s$ up to $1$, where red gain saturates and higher $s$ (such as $m \ge 3$ permutation splits) strictly increases blue $K_{p,q}$ counts. The companion diagonal-dominance gaps `T - W - 4*(K - R) = 2040` ($K_5$) and `90500` ($K_6$) and the $K_6$ affine fiber-rank decomposition `2320 + 4515 + 1890 = 8725` (`2 * 1890 > 2320`) are kernel-checked alongside the bounds.

Separately, exact orbit-by-orbit directional derivatives at $r_n^*$ confirm strict boundary locks on every $0/1$ edge orbit in both constructions (tightest complementary-split margins $+7.12 \times 10^{-6}$ for $K_5$ and $+3.89 \times 10^{-8}$ for $K_6$), and block-Walsh diagonalization of the 512-part $K_5$ pair-density matrix gives strictly positive eigenvalues across all 511 zero-sum vertex-weight directions (minimum $+9.31 \times 10^{-4}$). Moving below $P_5(r_5^*)$ or $P_6(r_6^*)$ therefore requires a different base incidence skeleton rather than a deeper balanced refinement of the $Q_4$ layer.

## Check

```sh
lean -DwarningAsError=true -o RamseyMultiplicityK5K6Records.olean RamseyMultiplicityK5K6Records.lean
LEAN_PATH=. leanchecker -v RamseyMultiplicityK5K6Records
LEAN_PATH=. leanchecker --fresh RamseyMultiplicityK5K6Records
python3 -I -B verify_ramsey_k5_k6.py
python3 -I -O -B verify_ramsey_k5_k6.py
python3 -I -B -W error verify_ramsey_k5_k6.py
```

- `RamseyMultiplicityK5K6Records.lean`: Pure `Init` (Lean 4.36.0, zero Mathlib), 13 theorems (`check5`, `check6`, `bound5`, `bound5_exact`, `bound5_tight`, `bound5_tight_exact`, `bound6`, `bound6_exact`, `bound6_tight`, `bound6_tight_exact`, `stationary5`, `stationary6`, `ranks`), zero axioms (`#print axioms` reports none), zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
- `verify_ramsey_k5_k6.py`: Python standard library (`fractions.Fraction`) only, zero `assert` nodes in AST, regenerates all 41 orbit rows from scratch, verifies the Jordan–Wigner phase and balanced-matrix controls, reproduces both prior catalogue fractions and all four tightened fractions, verifies both derivative brackets, and rejects 19 negative controls.
