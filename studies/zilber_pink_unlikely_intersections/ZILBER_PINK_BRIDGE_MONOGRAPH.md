# Effective Multiplicative Unlikely Intersections, S-Unit Descent, Skolem Vanishing, and Coercivity-Defect Equivalence

`ZilberPinkUnlikelyIntersectionBridge.lean` is a standalone Lean 4.37.1 formalisation (`import Std` only, 4,274 lines, 154 kernel-checked theorems, zero Mathlib dependencies, zero `sorry`, zero custom axioms, zero `native_decide`) of the algebraic and lattice-height core of multiplicative unlikely intersections on algebraic tori $\mathbb{G}_m^n$.

The module links four subjects inside one deductive chain: multiplicative relation lattices and the Bombieri–Masser–Zannier anomalous locus on $\mathbb{G}_m^n$, finite-place height bounds with unconditional `{2, 3}`-unit descent, one-dimensional Skolem recurrence vanishing, and bare-operator coercivity-defect trapping (`P1 + P2 + P4`).

## 1. Deductive Architecture and Flagship Theorem Inventory

Every theorem in [ZilberPinkUnlikelyIntersectionBridge.lean](ZilberPinkUnlikelyIntersectionBridge.lean) compiles directly against `Std` in Lean 4.37.1 and replays from scratch through `leanchecker --fresh`.

Two zero-shared-code Python 3 verifiers ([verify_zilber_pink_bridge.py](verify_zilber_pink_bridge.py) and [verify_zilber_pink_bridge_independent.py](verify_zilber_pink_bridge_independent.py)) cross-check every lattice witness, valuation identity, descent branch, and planted negative control in exact rational arithmetic.

| Pillar | Flagship Lean Declaration | Line | Formalised Mathematical Statement |
| :--- | :--- | :--- | :--- |
| I.A | `dotVec_abs_le_l1_mul_linf` | L613 | Discrete Holder inequality $|\langle a, w \rangle| \le \|a\|_1 \|w\|_\infty$ on $\mathbb{Z}^n$. |
| I.A | `hnf_basis_linear_independent` | L733 | Strict triangular Hermite normal form (HNF) pivot witnesses certify $\mathbb{Z}$-linear independence of $r$ lattice rows. |
| I.A | `unimodular_injective` | L837 | Two-sided integer unimodular witnesses $U \in \mathrm{GL}_n(\mathbb{Z})$ define injective endomorphisms of $\mathbb{Z}^n$. |
| I.A | `anomalousRank2Unimodular` | L845 | Explicit $\mathrm{GL}_3(\mathbb{Z})$ saturation witness $U_k$ ($\det U_k = -1$) certifying primitive rank-2 bases for all $k \in \mathbb{Z}$. |
| I.B | `unlikelyExcess_eq` | L903 | Exact codimension identity $(\mathrm{codim}\,V + \mathrm{codim}\,T) - n = \mathrm{codim}\,T - \dim V$. |
| I.B | `anomalous_surface_gm3_infinite_atypical_subtori` | L1063 | The anomalous surface $x y = 1$ ($z$ free) in $\mathbb{G}_m^3$ meets infinitely many rank-2 subtori $T_k$ atypically. |
| I.B | `anomalous_curve_gm3_voa_necessity` | L1140 | The non-torsion anomalous curve $x y = 1, z = 2x$ in $\mathbb{G}_m^3$ hits infinitely many distinct saturated rank-2 subtori at $(2^k, 2^{-k}, 2^{k+1})$. |
| I.B | `line_gm2_open_anomalous_and_torsion_free` | L1228 | The open-anomalous line $x + y = 1$ in $\mathbb{G}_m^2(\mathbb{Q})$ has $\mathrm{unlikelyExcess}(1,2,2)=1$, zero rational torsion points, and no proper coset containment. |
| II.A | `multiplicative_relation_of_valuation_and_sign_orthog` | L1512 | Valuation orthogonality $\sum_i a_i v_p(x_i) = 0$ ($\forall p \in S$) plus odd-sign parity implies $\prod_i x_i^{a_i} = 1$ in $\mathbb{Q}^\times$. |
| II.A | `multiplicative_relation_height_inequality` | L1648 | Coordinate isolation $|a_{i_0}|\,h_S(x_{i_0}) \le (\sum_{j \ne i_0}|a_j|)\max_{j \ne i_0} h_S(x_j)$ and Lehmer norm floor $\|a\|_\infty \ge h_{\min}/((n-1)H_{\mathrm{other}})$. |
| II.B | `minkowski_pigeonhole_short_relation` | L1959 | Constructive Minkowski–Siegel collision: $(2nBH+1)^r < (2B+1)^n$ forces a nonzero relation $a \in \mathbb{Z}^n \setminus \{0\}$ with $\|a\|_\infty \le 2B$. |
| II.B | `minkowski_pigeonhole_signed_short_relation` | L2005 | Even-doubled pigeonhole producing an exact multiplicative relation $\prod_i x_i^{2d_i} = 1$ with $\|2d\|_\infty \le 4B$ regardless of coordinate signs. |
| II.C | `levi_ben_gerson_three_add_one` | L2112 | Unconditional mod-8 descent across all $(a,b) \in \mathbb{N}^2$: $3^b + 1 = 2^a \iff (a,b) \in \{(1,0),(2,1)\}$. |
| II.C | `levi_ben_gerson_two_add_one` | L2176 | Unconditional mod-16 and difference-of-squares descent across all $(a,b) \in \mathbb{N}^2$: $2^a + 1 = 3^b \iff (a,b) \in \{(1,1),(3,2)\}$. |
| II.C | `sunit23_signed_unit_equation_complete` | L2755 | Unbounded classification over all of $\mathbb{Z}^4$: $x + y = 1$ in $\pm 2^a 3^b$ has 7 positive solutions, 21 signed solutions, and sharp exponent ceiling $\le 3$. |
| II.D | `no_rank2_relations_of_valuation_minor` | L3191 | Nonzero $2 \times 2$ valuation minor kills rank-2 multiplicative relation lattices over $\{2,3\}$-units via Cramer elimination. |
| II.D | `curveC6_sunit23_unlikely_intersections_complete` | L3317 | All $\{2,3\}$-unit points on $C_6 = \{(x, 6-x, x+2)\} \subset \mathbb{G}_m^3$ are $x \in \{2, -3, 2/3, -18, -6, 4\}$, with unique rank-2 intersections at $x=2$ and $x=-3$. |
| III | `ExpPolyRecurrence.skolem_zero_iff_torus_hyperplane` | L3568 | Equivalence between recurrence zero $\sum_{j=1}^m c_j \alpha_j^k = 0$ and 1D subgroup orbit intersection $P_k \in H_c \subset \mathbb{G}_m^m(\mathbb{Q})$. |
| III | `ExpPolyRecurrence.nondegenerate_iff_no_diagonal_torsion_coset` | L3590 | Root-ratio non-degeneracy $(\alpha_i/\alpha_j)^r \ne 1$ holds iff no arithmetic progression of $P_k$ lies in a diagonal torsion coset $X_i = \zeta X_j$. |
| III | `skolem_degenerate_torsion_coset_infinite_zeros` | L3670 | Ratio $\alpha_1/\alpha_2 = -1$ traps $2^k - (-2)^k$ on even $k$ and $2^k + (-2)^k$ on odd $k$, producing infinitely many zeros. |
| III | `skolem_two_term_padic_valuation_ceiling` | L3768 | Nonzero $p$-adic valuation gap $\Delta_v \ne 0$ certifies at most one recurrence zero and explicit ceiling $k \le |v_p(c_2/c_1)| / |\Delta_v|$. |
| III | `skolem_order3_sunit23_complete_certification` | L3841 | Non-degenerate order-3 recurrence $u_{k+3} = 6 u_{k+2} - 11 u_{k+1} + 6 u_k$ ($u_0=-1, u_1=0, u_2=0$) vanishes across all $k \in \mathbb{N}$ iff $k \in \{1,2\}$. |
| IV | `zp_p124_bidirectional_morphism` | L3987 | Exact round-trip operator correspondence between `ZilberPinkHeightGate` and `P124CoercivitySystem` preserving margin $M = h_0 \gamma_{\mathrm{eff}} - \delta_{\mathrm{anom}}$. |
| IV | `zp_p124_linear_height_trapping_iff` | L4018 | Uniform linear height ceiling $H \le B_{\mathrm{lin}} / M$ exists across all admissible defects iff $M > 0$. |
| IV | `zp_p124_quadratic_trapping_and_contraction` | L4069 | Quadratic defect closure $4 \kappa_2 B_{\mathrm{lin}} \le M^2$ forces a root-split height dichotomy, with factor-$1/2$ contraction under $8 \kappa_2 B_{\mathrm{lin}} \le M^2$. |
| IV | `northcott_sunit_finiteness` | L4156 | Northcott box finiteness: signed $S$-units of box valuation height $\le H$ embed into an explicit duplicate-free list of cardinality $2(2H+1)^r$. |
| IV | `zp_three_way_boundary_sharpness` | L4181 | Dropping any single hypothesis among $V^{\mathrm{oa}}$ exclusion, positive Lehmer floor, or Skolem non-degeneracy destroys finiteness. |

## 2. Pillar I: Multiplicative Relation Lattices and the Anomalous Dichotomy

An exponent vector $a \in \mathbb{Z}^n$ (`ExpVec n := Fin n -> Int`) defines a Laurent monomial $X^a = \prod_{i=0}^{n-1} x_i^{a_i}$ on $\mathbb{G}_m^n(\mathbb{Q}) = (\mathbb{Q}^\times)^n$.

The multiplicative relations satisfied by $P \in (\mathbb{Q}^\times)^n$ form a subgroup $\Lambda(P) = \{a \in \mathbb{Z}^n : P^a = 1\} \le \mathbb{Z}^n$, captured by `RelationLattice n` with closure under zero, addition, negation, subtraction, and $\mathbb{Z}$-scalar multiples.

Rank certification avoids field determinants. `HNFBasisWitness n r` equips an $r \times n$ integer matrix $B$ with strictly increasing pivots $\pi(0) < \dots < \pi(r-1)$, nonzero entries $B_{i,\pi(i)} \ne 0$, and zeros $B_{i,\pi(j)} = 0$ for $j < i$. Forward substitution in `hnf_basis_linear_independent` proves $\sum_{i=0}^{r-1} c_i B_i = 0 \implies c = 0$.

Saturation of a rank-$r$ lattice $\Lambda \le \mathbb{Z}^n$ ($\mathbb{Z}^n / \Lambda$ torsion-free, cutting out a connected subtorus) is certified by integer matrices $U, U^{-1} \in \mathrm{GL}_n(\mathbb{Z})$ (`UnimodularWitness n`). For every $k \in \mathbb{Z}$, `anomalousRank2Unimodular k` verifies $U_k U_k^{-1} = U_k^{-1} U_k = I_3$ ($\det U_k = -1$):

$$U_k = \begin{pmatrix} 1 & 1 & 0 \\ k+1 & 0 & -k \\ -1 & 0 & 1 \end{pmatrix}, \qquad U_k^{-1} = \begin{pmatrix} 0 & 1 & k \\ 1 & -1 & -k \\ 0 & 1 & k+1 \end{pmatrix}.$$

The top two rows of $U_k$ span the saturated rank-2 lattice $\Lambda_k = \langle (1,1,0), (k+1,0,-k) \rangle \le \mathbb{Z}^3$, defining the 1-dimensional subtorus $T_k = \{x y = 1,\; x^{k+1} z^{-k} = 1\} \subset \mathbb{G}_m^3$.

For a subvariety $V \subset \mathbb{G}_m^n$ and an algebraic subgroup $T$, an intersection component $W \subset V \cap T$ is atypical when $\dim W > \dim V + \dim T - n$. For $W \ne \emptyset$, atypicality holds whenever the codimension excess is positive:

$$\mathrm{unlikelyExcess}(\dim V, \mathrm{codim}\,T, n) = (\mathrm{codim}\,V + \mathrm{codim}\,T) - n = \mathrm{codim}\,T - \dim V > 0.$$

Bombieri, Masser, and Zannier (1999, 2007) established that height bounds and finiteness of unlikely intersections on $V \subset \mathbb{G}_m^n$ hold only on the open anomalous complement $V^{\mathrm{oa}}$. Three kernel theorems separate the two regimes:

1. **Anomalous surface (`anomalous_surface_gm3_infinite_atypical_subtori`):** The surface $S = \{x y = 1,\; z \text{ free}\} \subset \mathbb{G}_m^3$ ($\dim S = 2$) meets every rank-2 subtorus $T_k$ ($k \ge 1$) along a 1-dimensional locus, exceeding expected dimension $2 + 1 - 3 = 0$ across pairwise distinct lattices $\Lambda_{k_1} \ne \Lambda_{k_2}$.

2. **Non-torsion anomalous curve (`anomalous_curve_gm3_voa_necessity`):** The curve $C_{\mathrm{anom}} = \{x y = 1,\; z = 2x\} \subset \mathbb{G}_m^3$ lies in the proper coset $x y = 1$ ($V^{\mathrm{oa}} = \emptyset$), has $\mathrm{unlikelyExcess}(1,2,3) = 1$, and hits infinitely many distinct saturated rank-2 subtori $T_k$ at $P_k = (2^k, 2^{-k}, 2^{k+1})$ ($k \ge 1$).

3. **Open-anomalous line (`line_gm2_open_anomalous_and_torsion_free`):** The line $L = \{x + y = 1\} \subset \mathbb{G}_m^2(\mathbb{Q})$ has $\mathrm{unlikelyExcess}(1,2,2) = 1$, zero rational torsion points $(\pm 1, \pm 1)$, and no nontrivial binomial relation $x^a y^b = c$ simultaneously satisfied at $(1/2, 1/2)$, $(1/3, 2/3)$, and $(2/3, 1/3)$.

## 3. Pillar II: Valuation Heights, Minkowski–Siegel Short Relations, and `{2, 3}`-Unit Descent

For a prime tuple $S = (p_0, \dots, p_{r-1})$ (`PrimeBasis r`), every signed $S$-unit $x = (-1)^{\sigma} \prod_{k=0}^{r-1} p_k^{v_k} \in \mathbb{Q}^\times$ is uniquely represented by `SUnitCoord r` (`neg : Bool`, `val : ExpVec r`).

Theorem `multiplicative_relation_of_valuation_and_sign_orthog` proves $\prod_{i=0}^{n-1} x_i^{a_i} = 1$ whenever $\sum_{i=0}^{n-1} a_i v_{p_k}(x_i) = 0$ for all $k < r$ and $\sum_{x_i < 0} a_i \equiv 0 \pmod 2$.

With positive place weights $w_k > 0$, the finite-place Weil height is $h_S(x) = \sum_{k=0}^{r-1} w_k |v_{p_k}(x)| \ge 0$. Isolating coordinate $i_0$ via $a_{i_0} v_{p_k}(x_{i_0}) = -\sum_{j \ne i_0} a_j v_{p_k}(x_j)$ in `multiplicative_relation_height_inequality` gives:

$$|a_{i_0}|\,h_S(x_{i_0}) \le \left(\sum_{j \ne i_0} |a_j|\right) \max_{j \ne i_0} h_S(x_j), \qquad \|a\|_\infty \ge \frac{h_{\min}}{(n-1) H_{\mathrm{other}}}.$$

Conversely, when coordinate valuations obey $|v_{p_k}(x_i)| \le H$, evaluating linear combinations over $[-B, B]^n$ (cardinality $(2B+1)^n$) maps into $[-nBH, nBH]^r$ (cardinality $(2nBH+1)^r$). Theorem `minkowski_pigeonhole_short_relation` proves constructively:

$$(2 n B H + 1)^r < (2 B + 1)^n \implies \exists\, a \in \mathbb{Z}^n \setminus \{0\},\quad \|a\|_\infty \le 2B,\quad \sum_{i=0}^{n-1} a_i v_{p_k}(x_i) = 0 \; (\forall k < r).$$

Doubling $a \mapsto 2a$ in `minkowski_pigeonhole_signed_short_relation` clears all sign parities, yielding an exact rational relation $\prod_{i=0}^{n-1} x_i^{2a_i} = 1$ with $\|2a\|_\infty \le 4B$.

### Complete Unbounded `{2, 3}`-Unit Classification on $x + y = 1$ and $C_6 \subset \mathbb{G}_m^3$

Section 5 classifies $x + y = 1$ across **all** signed $\{2,3\}$-units $(\pm 2^{a_1} 3^{b_1}, \pm 2^{a_2} 3^{b_2})$ over $\mathbb{Z}^4$ without exponent cutoffs. Clearing denominators reduces every solution to coprime positive integers $U + V = W$ in $\{2^A 3^B : A, B \in \mathbb{N}\}$.

Two modular descent theorems of Levi ben Gerson (1343) resolve all coprime exponents $(a,b) \in \mathbb{N}^2$:

- **Mod-8 descent (`levi_ben_gerson_three_add_one`):** Because $3^b + 1 \equiv 2 \text{ or } 4 \pmod 8$ while $2^a \equiv 0 \pmod 8$ for $a \ge 3$, $3^b + 1 = 2^a \iff (a,b) \in \{(1,0), (2,1)\}$.

- **Mod-16 descent (`levi_ben_gerson_two_add_one`):** For $a \ge 4$, $3^b = 2^a + 1 \equiv 1 \pmod{16}$ forces $b = 2m \ge 2$, so $(3^m - 1)(3^m + 1) = 2^a$. Writing $3^m = 2Y + 1$ gives $Y(Y+1) = 2^{a-2}$ ($a-2 \ge 2$), forcing an odd divisor $\ge 3$ of $2^{a-2}$ (`odd_gt_one_not_dvd_pow2`). Hence $2^a + 1 = 3^b \iff (a,b) \in \{(1,1), (3,2)\}$.

Combining these cases in `coprime_sunit23_nat_triples` yields the 7 ordered coprime triples $(1,1,2)$, $(1,2,3)$, $(2,1,3)$, $(1,3,4)$, $(3,1,4)$, $(1,8,9)$, and $(8,1,9)$. Projective sign-permutation in `sunit23_signed_unit_equation_complete` certifies all 21 signed solutions:

| Regime | Count | Complete Set of `{2, 3}`-Unit Solutions $(x, y)$ to $x + y = 1$ | Max Box Height |
| :--- | :--- | :--- | :--- |
| Positive ($x > 0, y > 0$) | 7 | $(1/2, 1/2), (1/3, 2/3), (2/3, 1/3), (1/4, 3/4), (3/4, 1/4), (1/9, 8/9), (8/9, 1/9)$ | $3$ (from $8 = 2^3$) |
| Negative $x$ ($x < 0, y > 1$) | 7 | $(-1, 2), (-2, 3), (-1/2, 3/2), (-3, 4), (-1/3, 4/3), (-8, 9), (-1/8, 9/8)$ | $3$ (from $8 = 2^3$) |
| Negative $y$ ($x > 1, y < 0$) | 7 | $(2, -1), (3, -2), (3/2, -1/2), (4, -3), (4/3, -1/3), (9, -8), (9/8, -1/8)$ | $3$ (from $8 = 2^3$) |

On the line $C_6 = \{(x, 6 - x, x + 2)\} \subset \mathbb{G}_m^3$ (`unlikelyExcess(1, 2, 3) = 1`), scaling $u = x / 6$ and $w = (x + 2) / 8$ embeds $\{2,3\}$-unit points into simultaneous solutions of $u + (1-u) = 1$ and $w + (-3u/4) = 1$. Theorem `curveC6_sunit23_unlikely_intersections_complete` classifies all 6 $\{2,3\}$-unit points and isolates the 2 rank-2 intersections:

| $x$ | Point $P_x = (x, 6-x, x+2)$ | Prime Valuation Matrix $V(P_x) = [v_2; v_3]$ | Lattice Rank | Rank-2 Certificate or Valuation Minor Exclusion |
| :--- | :--- | :--- | :--- | :--- |
| $2$ | $(2, 4, 4)$ | $[(1,2,2);\; (0,0,0)]$ | $2$ | HNF basis $\langle (2,-1,0), (0,1,-1) \rangle$: $x^2 y^{-1} = 1,\; y z^{-1} = 1$. |
| $-3$ | $(-3, 9, -1)$ | $[(0,0,0);\; (1,2,0)]$ | $2$ | HNF basis $\langle (2,-1,0), (0,0,2) \rangle$: $x^2 y^{-1} = 1,\; z^2 = 1$. |
| $2/3$ | $(2/3, 16/3, 8/3)$ | $[(1,4,3);\; (-1,-1,-1)]$ | $\le 1$ | Minor $\det \begin{psmallmatrix} 1 & 4 \\ -1 & -1 \end{psmallmatrix} = 3 \ne 0$ kills rank 2 (`no_rank2_relations_of_valuation_minor`). |
| $-18$ | $(-18, 24, -16)$ | $[(1,3,4);\; (2,1,0)]$ | $\le 1$ | Minor $\det \begin{psmallmatrix} 1 & 3 \\ 2 & 1 \end{psmallmatrix} = -5 \ne 0$ kills rank 2. |
| $-6$ | $(-6, 12, -4)$ | $[(1,2,2);\; (1,1,0)]$ | $\le 1$ | Minor $\det \begin{psmallmatrix} 2 & 2 \\ 1 & 0 \end{psmallmatrix} = -2 \ne 0$ kills rank 2. |
| $4$ | $(4, 2, 6)$ | $[(2,1,1);\; (0,0,1)]$ | $\le 1$ | Minor $\det \begin{psmallmatrix} 1 & 1 \\ 0 & 1 \end{psmallmatrix} = 1 \ne 0$ kills rank 2. |

## 4. Pillar III: Skolem Vanishing as One-Dimensional Unlikely Intersections

An exponential polynomial $u_k = \sum_{j=0}^{m-1} c_j \alpha_j^k$ with $c_j, \alpha_j \in \mathbb{Q}^\times$ (`ExpPolyRecurrence m`) maps each $k \in \mathbb{N}$ to the 1D subgroup orbit point $P_k = (\alpha_0^k, \dots, \alpha_{m-1}^k) \in \mathbb{G}_m^m(\mathbb{Q})$.

Theorem `ExpPolyRecurrence.skolem_zero_iff_torus_hyperplane` proves $u_k = 0 \iff P_k \in H_c = \{\sum_j c_j X_j = 0\} \subset \mathbb{G}_m^m(\mathbb{Q})$. For $m = 3$, dividing by $-c_3 \alpha_3^k$ in `skolem_three_term_iff_sunit_line` maps zeros bijectively to $S$-unit points on $x + y = 1$.

Theorem `ExpPolyRecurrence.nondegenerate_iff_no_diagonal_torsion_coset` proves that Skolem non-degeneracy ($(\alpha_i/\alpha_j)^r \ne 1$ for all $i \ne j, r \ge 1$) holds if and only if no residue-class progression $k = q r + 1$ of $P_k$ is trapped inside a diagonal torsion coset $X_i = \zeta X_j$ ($\zeta^r = 1$).

Three kernel theorems certify both the degenerate and non-degenerate sides:

1. **Degenerate progression (`skolem_degenerate_torsion_coset_infinite_zeros`):** For $(\alpha_1, \alpha_2) = (2, -2)$ ($\alpha_1/\alpha_2 = -1$), $2^k - (-2)^k = 0 \iff k$ is even and $2^k + (-2)^k = 0 \iff k$ is odd, yielding infinitely many zeros.

2. **Non-degenerate two-term ceiling (`skolem_nondegenerate_two_term_unique_zero`, `skolem_two_term_padic_valuation_ceiling`):** Non-degenerate two-term recurrences admit at most one zero, and $\Delta_v = v_p(\alpha_1) - v_p(\alpha_2) \ne 0$ forces $|\Delta_v| k = |v_p(-c_2/c_1)|$.

3. **Order-3 $\{2,3\}$-unit certification (`skolem_order3_sunit23_complete_certification`):** The recurrence $u_{k+3} = 6u_{k+2} - 11u_{k+1} + 6u_k$ ($u_0=-1, u_1=0, u_2=0$) has closed form $u_k = -1 + \frac{3}{2} 2^k - \frac{1}{2} 3^k$ (`order3Companion_closed_form`), and reduction to `levi_ben_gerson_two_add_one` proves across all $k \in \mathbb{N}$ that $u_k = 0 \iff k \in \{1, 2\}$.

## 5. Pillar IV: Bare-Operator Equivalence to Coercivity-Defect Trapping (`P1 + P2 + P4`)

In `P124CoercivitySystem`, an observable $H \ge 0$ (the Weil height on $V^{\mathrm{oa}}$) is trapped whenever three parameters yield a positive margin $M = \alpha_{\mathrm{coerc}} \gamma_{\mathrm{par}} - \delta_{\mathrm{def}} > 0$:

- **`P1` (Minkowski–Siegel gain $\gamma_{\mathrm{eff}} > 0$):** Codimension excess $\mathrm{codim}\,T - \dim V \ge 1$ and pigeonhole compression (`minkowski_pigeonhole_short_relation`) produce a short nonzero relation $a \ne 0$.

- **`P2` (Lehmer / valuation floor $h_0 > 0$):** Coordinate height isolation (`multiplicative_relation_height_inequality`) supplies the positive restoring coefficient $h_0 \gamma_{\mathrm{eff}}$ against $H$.

- **`P4` (Anomalous exclusion and Northcott finiteness):** Restricting to $V^{\mathrm{oa}}$ keeps $\delta_{\mathrm{anom}} < h_0 \gamma_{\mathrm{eff}}$ and bounds surviving signed $S$-units inside a finite list of size $2(2H+1)^r$ (`northcott_sunit_finiteness`).

The maps `zpGateToP124` and `p124ToUnitZPGate` in `zp_p124_bidirectional_morphism` form an exact round-trip correspondence preserving $M = h_0 \gamma_{\mathrm{eff}} - \delta_{\mathrm{anom}} > 0$, $B_{\mathrm{lin}} \ge 0$, and $\kappa_2 \ge 0$:

1. **Linear ceiling (`zp_p124_linear_height_trapping_iff`):** Across admissible defects satisfying $M \cdot H \le B_{\mathrm{lin}}$, a uniform ceiling $H \le H_{\max}$ exists iff $M > 0$, yielding $H \le B_{\mathrm{lin}} / M$.

2. **Quadratic trapping (`zp_p124_quadratic_trapping_and_contraction`):** Under $4\kappa_2 B_{\mathrm{lin}} \le M^2$ ($\kappa_2, M > 0$), every solution of $M \cdot H \le B_{\mathrm{lin}} + \kappa_2 H^2$ splits across $M/(2\kappa_2)$, and $8\kappa_2 B_{\mathrm{lin}} \le M^2$ contracts sub-threshold heights below $M/(2\kappa_2)$ into $H \le M/(4\kappa_2)$.

3. **Boundary sharpness (`zp_three_way_boundary_sharpness`):** Dropping $V^{\mathrm{oa}}$ allows $C_{\mathrm{anom}}$ to diverge at height $k+1$; setting $M = 0$ breaks linear trapping for $B_{\mathrm{lin}} > 0$; dropping finite-place $S$-unit restriction allows $(2^{-k}, 1 - 2^{-k})$ to exceed any denominator cap $D_{\max}$, while $\alpha_1/\alpha_2 = -1$ produces zeros past any $K_0$.

## 6. Dual Zero-Shared-Code Exact Verification

Both Python 3 verifiers avoid `float`, `math`, `numpy`, and bare `assert` statements, raising explicit `SystemExit(1)` on any failed invariant:

- **[verify_zilber_pink_bridge.py](verify_zilber_pink_bridge.py):** Uses `fractions.Fraction` and integer HNF / valuation checks across 2,739 exact assertions and kills 12 planted negative controls (`N1`–`N12`) covering corrupted echelon bases, $\det=2$ matrices, anomalous height escape, odd sign parity, sub-pigeonhole grids, prime-5 leaks, minor rank-2 kills, and supercritical defects.

- **[verify_zilber_pink_bridge_independent.py](verify_zilber_pink_bridge_independent.py):** Imports neither `fractions` nor `math`. Implements `QRat` and `DVRUnit` from integer Euclidean GCD, Plucker $2 \times 2$ and $3 \times 3$ minors, projective $S_3$ generation of the 21 signed $\{2,3\}$-unit solutions, and $3 \times 3$ companion-matrix iteration across 423 checks and 14 tamper kills (`T1`–`T14`).

Both scripts emit byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with exit status `0`.

## 7. Scope Boundary

Every theorem in [ZilberPinkUnlikelyIntersectionBridge.lean](ZilberPinkUnlikelyIntersectionBridge.lean) is proved inside Lean 4.37.1's kernel over exact integer, rational, finite-place $S$-unit, and explicit exponential-polynomial structures.

Proved unconditionally in the kernel: HNF linear independence, $\mathrm{GL}_3(\mathbb{Z})$ saturation witnesses, codimension excess and $\mathbb{G}_m^2 / \mathbb{G}_m^3$ anomalous counterexamples, valuation height isolation, Minkowski–Siegel short relations, unbounded $\mathbb{Z}^4$ $\{2,3\}$-unit classification of $x+y=1$ and $C_6 \subset \mathbb{G}_m^3$, Skolem order-3 certification, and `P1 + P2 + P4` equivalence.

Outside scope and not claimed: general Zilber–Pink for arbitrary mixed Shimura varieties, abelian varieties, or general subvarieties over $\overline{\mathbb{Q}}$; transcendental Baker–Wustholz logarithmic forms over general number fields (taken as explicit positive hypotheses in `ZilberPinkHeightGate` outside $S = \{2,3\}$); and an unconditional general Skolem decision algorithm for arbitrary order $m \ge 5$.
