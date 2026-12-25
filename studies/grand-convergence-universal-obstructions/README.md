# Universal Artin–Schreier $p$-Adic Tree Valuations and Curvature-Moment Obstructions

Ahraz Arifuddin

Two self-contained Pure-`Init` Lean `v4.36.0` modules (`import Init` only, zero Mathlib) unify six previously separate arithmetic, spectral, and extremal obstructions into two sharp universal master theorems, accompanied by an independent exact-integer Python verification oracle.

## 1. Universal Artin–Schreier $p$-Adic Tree-Difference, $(p+1)$-Vandermonde & Hensel Isometry (`ArtinSchreierPAdicTrees.lean`, 99 public theorems)

Fix any prime $p \ge 2$ and define the sharp depth threshold
$$r_0(p) := \begin{cases} 2 & \text{if } p = 2, \\ 1 & \text{if } p \ge 3 \text{ is odd.} \end{cases}$$

- **Artin–Schreier uniqueness (`artinSchreier_classification_iff`):** Among integer polynomials $G(x) = \sum_{j=0}^p a_j x^j$ of degree at most $p$, simultaneous constant-unit derivative modulo $p$ ($G'(x) \equiv c \not\equiv 0 \pmod p$) and global orbit non-vanishing ($G(\mathbb{Z}) \subseteq (\mathbb{Z}/p\mathbb{Z})^\times$) hold if and only if
  $$G(x) \equiv a_0 + c(x - x^p) \pmod{p\mathbb{Z}[x]}, \qquad p \nmid a_0,\; p \nmid c.$$
  Exactly $(p-1)^2$ of $p^{p+1}$ residue patterns qualify; at $p = 2$ this uniquely forces $1 + x + x^2 \pmod 2$.
- **Universal nonlinear lifting & sharp $p = 2$ vs odd-$p$ phase transition (`iterPoly_prime_step`, `iterPoly_exact_form`):** For any $H \in \mathbb{Z}[x]$ and $F(x) = x + p^r H(x)$ with $r \ge r_0(p)$, every $n = m p^e$ satisfies
  $$F^{\circ n}(x) - x = p^{r + e}\bigl(m H(x) + p Q(x)\bigr)$$
  for an explicit polynomial $Q \in \mathbb{Z}[x]$, because $\binom{p}{2} p^{2w}$ is divisible by $p^{w+2}$ for every $w \ge 1$ when $p$ is odd but requires $w \ge 2$ when $p = 2$.
- **Arbitrary-prime tree-shape invariance (`tree_shape_invariance`):** Given any finite ordered binary tree $T$ whose leaves carry independent perturbations $P_\ell \in \mathbb{Z}[x]$, depths $r_\ell \ge r_0(p)$, and iteration counts $n_\ell = m_\ell p^{e_\ell}$ ($p \nmid m_\ell$), define $D_\ell(x) = F_\ell^{\circ n_\ell}(x) - x$ and $D_{(L,R)}(x) = D_L(x + D_R(x)) - D_L(x)$. Setting $W_p(T) = \sum_\ell (r_\ell + e_\ell)$ and $U(T) = c^{|\text{leaves}(T)|-1}\prod_\ell m_\ell$ ($p \nmid U(T)$),
  $$D_T(x) = p^{W_p(T)}\bigl(U(T) B_p(x) + p Q_T(x)\bigr),$$
  completely independent of tree topology and leaf perturbations $P_\ell$.
- **Exact $(p+1) \times (p+1)$ generalized Vandermonde determinant & orbit valuation (`vandermonde_divDiff_identity`, `artinSchreier_tree_vandermonde_val`, `orbit_vandermonde_val`):** A Pure-`Init` matrix determinant and synthetic divided-difference engine proves $\det M_m(a_0,\dots,a_m; f) = V(a_0,\dots,a_m)\cdot f[a_0,\dots,a_m]$ for all $m \ge 0$ and $f \in \mathbb{Z}[x]$. Since $B_p[a_0,\dots,a_p] = -c$, every $(p+1)$-tuple of nodes and every orbit $x_{k+1} = F_*(x_k)$ of depth $r_* \ge r_0(p)$ with $k_0 < \dots < k_p$ satisfies
  $$v_p\!\left(\det M_p(a_0,\dots,a_p; D_T)\right) = W_p(T) + v_p\!\left(\prod_{0 \le i < j \le p}(a_j - a_i)\right),$$
  $$v_p\!\left(\det M_p(x_{k_0},\dots,x_{k_p}; D_T)\right) = W_p(T) + r_*\binom{p+1}{2} + v_p\!\left(\prod_{0 \le i < j \le p}(k_j - k_i)\right).$$
- **Exact coset $p$-adic Hensel isometry & constructive unique lifting (`tree_coset_isometry`, `tree_hensel_unique_lifting`):** On every coset $u + p\mathbb{Z}$, $H_{T,u}(z) := D_T(u + pz)$ is an exact shifted $p$-adic isometry,
  $$v_p\!\bigl(H_{T,u}(z) - H_{T,u}(w)\bigr) = W_p(T) + 1 + v_p(z - w),$$
  and every target $y \equiv D_T(u) \pmod{p^{W_p(T)+1}}$ admits a constructively constructed unique lift $z \in \{0,\dots,p^k-1\}$ modulo $p^{W_p(T)+1+k}$.
- **Sharp boundary controls:** `sharp_p2_depth1_failure` proves $p = 2, r = 1$ breaks exact valuation ($\det = -1408$, $v_2 = 7 > 6$); `sharp_p3_depth1_success` confirms $p = 3, r = 1$ attains exact $v_3 = 3$; `sharp_non_artinSchreier_root_failure` witnesses $3 \mid (1 + x + x^3)$ at $x = 1$.

## 2. Universal Curvature-Moment Obstruction Master Theorem (`CurvatureMomentObstruction.lean`, 69 public theorems)

For any integer matrix $A \in \mathbb{Z}^{n \times r}$ with column sums $S_j = \sum_{i=0}^{n-1} A_{ij}$, scaled centered Gram matrix $\widehat{\Sigma}(A)_{jk} = n\sum_i A_{ij}A_{ik} - S_j S_k$, centered trace $T_2(A) = \sum_j \widehat{\Sigma}(A)_{jj}$, and Schatten-4 moment $S_4(X) = \operatorname{tr}((X^\top X)^2)$:

- **Krein centered-Gram & Schoenberg negative-type calculus (`krein_pairwise_distance_identity`, `schoenberg_gram_identity`, `schoenberg_negative_type`):** For any signature $\sigma \in \mathbb{Z}^r$ and zero-sum weights $\sum_i w_i = 0$,
  $$\sum_{i,l} Q_\sigma(A_i - A_l) = 2 \sum_{j=0}^{r-1} \sigma_j \widehat{\Sigma}(A)_{jj}, \qquad -\sum_{i,l} w_i w_l Q_\sigma(A_i - A_l) = 2 Q_\sigma\!\left(\sum_i w_i A_i\right),$$
  with column-shift invariance and an explicit indefinite signature $(1,-1)$ negative control (`krein_indefinite_negative_type_failure`).
- **Two-regime box-and-energy centered-Gram master ceiling (`box_energy_centered_trace_master`, `popoviciu_box_trace_ceiling`, `row_energy_trace_ceiling`):** Whenever $a \le A_{ij} \le a + B$ and $\sum_j (A_{ij} - a)^2 \le D^2$, writing $Q = \sum_{i,j} (A_{ij}-a)^2$,
  $$r B^2 T_2(A) \le Q(n r B^2 - Q) \implies \begin{cases} 4 T_2(A) \le n^2 r B^2 & \text{(always; sharp when } r B^2 \le 2 D^2\text{)}, \\ r B^2 T_2(A) \le n^2 D^2(r B^2 - D^2) & \text{(when } r B^2 \ge 2 D^2\text{)}, \end{cases}$$
  both proved tight (`box_energy_sharp_regime1`, `box_energy_sharp_regime2`).
- **Four cross-domain specialisations proved directly from the master inequalities:**
  1. **Entry-capped Hilbert-Book spectral obstruction (`hilbert_book_entry_capped_obstruction`, `hilbert_book_slope2_recovery`, `hilbert_book_strict_cap_improvement`):** Recovers $n(r-1) > 2r^2$ and $n \ge \max(9, 2r+3)$ at $B = D, \lambda = 2$, and strictly strengthens the bound whenever $B < D$ (e.g. forcing $n \ge 17$ instead of $11$ at $r = 4, \lambda = 2, D^2 = 2B^2$).
  2. **Plotkin and constant-weight Johnson coding bounds (`plotkin_bound`, `johnson_constant_weight_bound`):** $2(n-1)d_{\min} \le nr$ and $r(n-1)d_{\min} \le 2nw(r-w)$ for $r \ge 2w$.
  3. **Rectangular Schatten-4 4-cycle Hölder lock and balanced graphon barrier (`schatten4_holder_4cycle`, `schatten4_amgm_4cycle_lock`, `balanced_nonneg_graphon_4cycle_lock`):** For any conformable integer matrices $A_1, A_2, A_3, A_4$,
     $$\bigl(\operatorname{tr}(A_1 A_2 A_3 A_4)\bigr)^4 \le \prod_{k=1}^4 S_4(A_k), \qquad 4\bigl|\operatorname{tr}(A_1 A_2 A_3 A_4)\bigr| \le \sum_{k=1}^4 S_4(A_k),$$
     closing the arbitrary-order balanced non-negative graphon barrier $0 \le \operatorname{tr}(M_1 M_2 M_3 M_4)$ and $4(m^4 - \operatorname{tr}(M_1 M_2 M_3 M_4)) \le \sum_k (S_4(M_k) - m^4)$, with an exact 2-part sign-split tightness witness (`graphon_4cycle_lock_tight_witness`) and signed non-negativity failure control (`C4 = -240`, `graphon_4cycle_signed_negative_control`).
  4. **Exact integer Welch coherence bound, Sidorenko $K_{2,2}$ closed-4-walk floor, and centered-Gram fourth-moment bridge (`welch_coherence_bound`, `sidorenko_k22_closed_4walk`, `centered_gram_4th_moment_floor`):** $(n-r)E^2 \le r(n-1)\mu^2$, $M^4 \le n^2 r^2 S_4(A)$, and $n^2 T_2(A)^2 \le r S_4(\widehat{X})$.

## Scope

In Module 1, the classification theorem covers polynomials of degree at most $p$ modulo $p$; classification of higher-degree Frobenius sums $\sum_{k \ge 1} a_k x^{kp}$ modulo $p$ and non-prime moduli remain outside this module. In Module 2, all results are exact integer matrix inequalities over finite dimensions; continuous real graphon limits and upper-bound matrix constructions (such as matching $n_{\min}(r) = 2r+3$ designs) remain separate.

## Verification

- **Lean `v4.36.0` (`import Init` only, zero Mathlib):** Both `ArtinSchreierPAdicTrees.lean` (99 public theorems) and `CurvatureMomentObstruction.lean` (69 public theorems) compile cleanly with `-DwarningAsError=true` (exit 0) and pass independent kernel replay under both `leanchecker -v` and `leanchecker --fresh`.
- **Axiom & keyword audit (`CheckAxioms.lean`):** All 168 public theorems depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `partial`, or `opaque`.
- **Independent exact-$\mathbb{Z}$ Python oracle (`verify_grand_convergence.py`):** 16,127 positive checks (including exhaustive Artin–Schreier classification at $p = 2, 3, 5$, multi-prime tree and orbit Vandermonde determinants up to $p = 7$, exhaustive Hensel lifts, and rectangular Schatten-4 / coding / Welch / graphon suites) plus 16 negative controls; zero `assert` nodes, zero floats, bit-identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
