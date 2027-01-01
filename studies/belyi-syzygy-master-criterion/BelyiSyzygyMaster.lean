import Init

/-!
# Belyi–Syzygy Master Criterion and Certified Obstructions

Self-contained Pure-Init Lean 4 formalization (`import Init` only, zero Mathlib) of:

1. **Master Certificate & Orbifold Defect Principle:**
   - Three-fiber Riemann–Hurwitz balance (arbitrary genus `g_X` and `P^1`),
     deriving `w = D + 2 - 2 g_X + R_out - s`.
   - **Belyi–Syzygy Master Criterion:** `Q_syz(Φ; S) > 1 ↔ s > 2 + R_out`
     (plus genus-`g_X`, Belyi `R_out = 0`, affine integral `s_fin > 1`, and
     three-point orbifold canonical degree `deg K_orb > 0 ↔ 1/m + 1/n + 1/k < 1`).
   - **Master Slope–Scale Inequality:** `(d - λ w) L ≤ E + a₀ + λ b₀`, explicit
     scale cutoff when `d - λ w > 0`, exact sharpness counterexample `(h, ρ) = (dL, wL)`
     when `d ≤ λ w`, and existence of an admissible slope loss `ε > 0` iff `λ₀ w < d`.
2. **Classical Diophantine & Erdős bookkeeping (weights assumed by the model):**
   The two reciprocal-gap theorems below are proved number theory. The rows named after
   Erdős problems are evaluations of `Qsyz` at weights `(d, w)` that the model *assumes* for
   each problem; nothing in this file derives `(d, w)` from the problem statements or defines
   which factors are marked.
   - Universal proofs of the sharp Fermat–Catalan reciprocal gap
     (`1/p + 1/q + 1/r < 1 → ≤ 41/42`, witnessed by `(2, 3, 7)`, `Q_syz = 42/41`)
     and the sharp Beal reciprocal gap (`p, q, r ≥ 3, ≠ (3, 3, 3) → ≤ 11/12`,
     witnessed by `(3, 3, 4)`, `Q_syz = 12/11`).
   - Hall (`6 / (5 + 2 β) > 1 ↔ β < 1/2`, boundary `1` at `β = 1/2`),
     Erdős #364 (`4/3`), #936 (`2`), #977/#393 (`4`), #367 / unequal-shift
     threshold (`t (1 - 1/r) > 1`), binomial-block threshold (`k (r - 1) > 1`),
     Erdős #935 (`2D / (2D - η)`), Erdős #208 (`D / (D - 1)`), and many-term
     `abc` arity thresholds (`k > s C(s - 1, 2)` giving `k ≥ 4, 13, 31, 61`).
3. **Exact Polynomial & Belyi Syzygy Identities:**
   - Ring identities over arbitrary commutative rings `[Lean.Grind.CommRing R]`
     for binomial blocks (`k = 2, 3, 4`), unequal shifts `{0, 1, 3}`, all-order
     Chebyshev identities (`∀ j, T_j(x)^2 = 1 + (x^2 - 1) V_j(x)^2` with
     `Q_syz = 4j / (4j - 1)`), elliptic duplication on `y^2 = x^3 - x` (with
     quartic factorization and pre- vs. post-squaring `R_out` defect jump from
     `8/11` to `16/15` and `8/7`), quadratic discriminants, and `X^2 ± 1`.
   - Symbolic univariate ring `ZPoly` certifying exact residual polynomial degrees
     and leading coefficients (`deg B_3 = 1, lead = 2`; `deg B_4 = 4, lead = 6`).
4. **Two Certified Arithmetic Obstructions:**
   - Moving-step square collapse (`Q_syz = 1` at `r = 2, θ = 1/2`) together with an
     unbounded van Doorn Pell family (`u^2 - 7 v^2 = 2`, `7 ∣ v_{7m+3}`) producing
     infinitely many 3-term arithmetic progressions of powerful integers at exact
     square scale (`((u - 2)^2, (u - 1)^2, 7^3 w^2)` with step `2 u - 3`).
   - Exponent-2 uniform-constant obstruction for 3-term consecutive full parts
     (Erdős #935): explicit 5-adic Hensel lift on `x^2 - 8 y^2 = 1` seeded by the
     unit `19601 + 6930 √8` with fifth-power coordinate `5 v + 160 v^3 + 1024 v^5`,
     yielding arbitrarily large `n` with a square `z^2 ∣ n (n + 1) (n + 2)` and
     `C · n^2 < z^2` for every prescribed constant `C`.

Imports `Init` only; zero Mathlib; standard Lean kernel axioms only.
-/

namespace BelyiSyzygyMaster

/-! ## Section 1: Master Certificate, Orbifold Defect & Slope–Scale Inequality -/

/-- Exact syzygy quality `Q_syz(Φ; S | d, w) = d / w`. -/
def Qsyz (d w : Rat) : Rat := d / w

/-- Defect surplus `Δ = d - w`. -/
def surplus (d w : Rat) : Rat := d - w

/-- Orbifold radical weight `w = D + 2 + R_out - s` on `P^1`. -/
def orbifoldWeight (D Rout s : Rat) : Rat := D + 2 + Rout - s

/-- Affine radical weight with infinity marked (saving 1) and `t` `r`-full factors. -/
def affineWeight (D t r : Rat) : Rat := D + 1 - t * (1 - 1 / r)

/-- **Riemann–Hurwitz Three-Fiber Balance (arbitrary genus `g_X`):**
If `n_i + e_i = D` for `i = 0, 1, 2` and `e_0 + e_1 + e_2 + R_out = 2 D - 2 + 2 g_X`,
then the reduced fiber count `#Z = n_0 + n_1 + n_2` satisfies
`#Z = D + 2 - 2 g_X + R_out`, and after subtracting savings `s`,
`#Z - s = D + 2 - 2 g_X + R_out - s`. -/
theorem riemann_hurwitz_genus_balance (D gX Rout s n0 n1 n2 e0 e1 e2 : Rat)
    (h0 : n0 + e0 = D) (h1 : n1 + e1 = D) (h2 : n2 + e2 = D)
    (rh : e0 + e1 + e2 + Rout = 2 * D - 2 + 2 * gX) :
    n0 + n1 + n2 = D + 2 - 2 * gX + Rout ∧
    n0 + n1 + n2 - s = D + 2 - 2 * gX + Rout - s := by
  constructor <;> grind

/-- Specialization of the three-fiber balance to `P^1` (`g_X = 0`). -/
theorem riemann_hurwitz_P1_balance (D Rout s n0 n1 n2 e0 e1 e2 : Rat)
    (h0 : n0 + e0 = D) (h1 : n1 + e1 = D) (h2 : n2 + e2 = D)
    (rh : e0 + e1 + e2 + Rout = 2 * D - 2) :
    n0 + n1 + n2 - s = orbifoldWeight D Rout s := by
  unfold orbifoldWeight; grind

/-- `Q_syz(d, w) > 1` iff the defect surplus `Δ = d - w` is strictly positive. -/
theorem quality_gt_one_iff_surplus_pos (d w : Rat) (hw : 0 < w) :
    1 < Qsyz d w ↔ 0 < surplus d w := by
  unfold Qsyz surplus
  rw [Rat.lt_div_iff hw, Rat.one_mul]
  grind

/-- Exact defect surplus on `P^1`: `D - w = s - (2 + R_out)`. -/
theorem orbifold_defect_surplus (D Rout s : Rat) :
    surplus D (orbifoldWeight D Rout s) = s - (2 + Rout) := by
  unfold surplus orbifoldWeight; grind

/-- **Belyi–Syzygy Master Criterion (Eq. 2):**
For a degree-`D` certificate on `P^1` with `d = D`, outer ramification `R_out`,
and marked-factor savings `s` giving positive radical weight `w = D + 2 + R_out - s > 0`,
`Q_syz(Φ; S) > 1 ↔ s > 2 + R_out`. -/
theorem belyi_syzygy_master_criterion (d w D Rout s : Rat)
    (hd : d = D) (hw : w = orbifoldWeight D Rout s) (hpos : 0 < w) :
    1 < Qsyz d w ↔ 2 + Rout < s := by
  rw [Qsyz, Rat.lt_div_iff hpos, Rat.one_mul]
  unfold orbifoldWeight at hw
  grind

/-- **Genus-`g_X` Belyi–Syzygy Master Criterion:**
On a smooth curve of genus `g_X` with `w = D + 2 - 2 g_X + R_out - s > 0`,
`Q_syz > 1 ↔ s > 2 - 2 g_X + R_out`. -/
theorem belyi_syzygy_master_criterion_genus (D gX Rout s : Rat)
    (hpos : 0 < D + 2 - 2 * gX + Rout - s) :
    1 < Qsyz D (D + 2 - 2 * gX + Rout - s) ↔ 2 - 2 * gX + Rout < s := by
  rw [Qsyz, Rat.lt_div_iff hpos, Rat.one_mul]
  grind

/-- **Belyi Specialization (`R_out = 0`):** strictness holds iff `s > 2`. -/
theorem belyi_unramified_criterion (D s : Rat) (hpos : 0 < orbifoldWeight D 0 s) :
    1 < Qsyz D (orbifoldWeight D 0 s) ↔ 2 < s := by
  rw [belyi_syzygy_master_criterion D _ D 0 s rfl rfl hpos]; grind

/-- **Affine Integral Belyi Specialization (`R_out = 0`, infinity marked with saving `1`):**
When `s = 1 + s_fin`, strictness is equivalent to finite savings `s_fin > 1`. -/
theorem affine_integral_belyi_criterion (D sfin : Rat)
    (hpos : 0 < orbifoldWeight D 0 (1 + sfin)) :
    1 < Qsyz D (orbifoldWeight D 0 (1 + sfin)) ↔ 1 < sfin := by
  rw [belyi_unramified_criterion D (1 + sfin) hpos]; grind

/-- **Three-Point Orbifold Canonical Degree:**
`deg K_orb = -2 + (1 - 1/m) + (1 - 1/n) + (1 - 1/k) = 1 - (1/m + 1/n + 1/k)`,
so `deg K_orb > 0 ↔ 1/m + 1/n + 1/k < 1`. -/
theorem orbifold_canonical_three_points (m n k : Rat) :
    let sumInv := 1 / m + 1 / n + 1 / k
    let degK := -2 + (1 - 1 / m) + (1 - 1 / n) + (1 - 1 / k)
    degK = 1 - sumInv ∧ (0 < degK ↔ sumInv < 1) := by
  dsimp; constructor <;> grind

/-- **Master Slope–Scale Inequality (Eq. 1):**
Whenever `h ≥ d·L - a₀`, `ρ ≤ w·L + b₀`, and `h ≤ lam·ρ + E` with `lam ≥ 0`,
the scale satisfies `(d - lam·w)·L ≤ E + a₀ + lam·b₀`. -/
theorem master_slope_scale_inequality (d w lam L h rho E a0 b0 : Rat)
    (hlam : 0 ≤ lam)
    (hh : d * L - a0 ≤ h)
    (hrho : rho ≤ w * L + b0)
    (habc : h ≤ lam * rho + E) :
    (d - lam * w) * L ≤ E + a0 + lam * b0 := by
  have := Rat.mul_le_mul_of_nonneg_left hrho hlam
  grind

/-- **Explicit Scale Cutoff:** when the slope margin `d - lam·w > 0`,
Eq. (1) yields the explicit rational bound `L ≤ (E + a₀ + lam·b₀) / (d - lam·w)`. -/
theorem master_explicit_cutoff (d w lam L h rho E a0 b0 : Rat)
    (hlam : 0 ≤ lam)
    (hmargin : 0 < d - lam * w)
    (hh : d * L - a0 ≤ h)
    (hrho : rho ≤ w * L + b0)
    (habc : h ≤ lam * rho + E) :
    L ≤ (E + a0 + lam * b0) / (d - lam * w) := by
  have h1 := master_slope_scale_inequality d w lam L h rho E a0 b0 hlam hh hrho habc
  have hnot : ¬ ((E + a0 + lam * b0) / (d - lam * w) < L) := by
    rw [Rat.div_lt_iff hmargin]
    grind
  grind

/-- **Sharpness / Necessary Limitation of Eq. (1):**
Whenever `d ≤ lam·w`, for EVERY nonnegative error budget `E, a₀, b₀ ≥ 0` and EVERY
nonnegative scale `L ≥ 0`, the point `(h, ρ) = (d·L, w·L)` satisfies all three
hypotheses of the Master Inequality simultaneously, ruling out any scale cutoff from
Eq. (1) at or below the critical threshold `Q_syz ≤ lam`. -/
theorem master_inequality_sharpness (d w lam L E a0 b0 : Rat)
    (hcrit : d ≤ lam * w)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) :
    let h := d * L
    let rho := w * L
    d * L - a0 ≤ h ∧ rho ≤ w * L + b0 ∧ h ≤ lam * rho + E := by
  have hmul := Rat.mul_le_mul_of_nonneg_right hcrit hL
  dsimp; refine ⟨by grind, by grind, by grind⟩

/-- **Existence of a Positive Admissible Slope Loss (`ε > 0`):**
For `w > 0`, some positive loss `ε > 0` satisfies `(lam0 + ε)·w < d` iff `lam0·w < d`. -/
theorem exists_admissible_loss_iff (d w lam0 : Rat) (hw : 0 < w) :
    (∃ eps : Rat, 0 < eps ∧ (lam0 + eps) * w < d) ↔ lam0 * w < d := by
  constructor
  · rintro ⟨eps, heps, hlt⟩
    have := Rat.mul_lt_mul_of_pos_right heps hw
    grind
  · intro hlt
    refine ⟨(d - lam0 * w) / (2 * w), ?_, ?_⟩
    · rw [Rat.lt_div_iff (by grind : (0 : Rat) < 2 * w)]
      grind
    · have hdiv : ((d - lam0 * w) / (2 * w)) * w = (d - lam0 * w) / 2 := by
        have hw0 : w ≠ 0 := by grind
        grind
      grind

/-- Corollary at `lam0 = 1`: some positive `abc` loss `ε > 0` works iff `Q_syz > 1`. -/
theorem exists_abc_loss_iff_quality_gt_one (d w : Rat) (hw : 0 < w) :
    (∃ eps : Rat, 0 < eps ∧ (1 + eps) * w < d) ↔ 1 < Qsyz d w := by
  rw [exists_admissible_loss_iff d w 1 hw, Qsyz, Rat.lt_div_iff hw]

/-! ## Section 2: Exact Recovery of Classical Diophantine & Erdős Exponents -/

private theorem fermat_catalan_gap_ordered (p q r : Nat)
    (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hlt : q * r + p * r + p * q < p * q * r) :
    42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  by_cases hp1 : p = 1
  · subst hp1; simp only [Nat.one_mul] at hlt; omega
  by_cases hp2 : p = 2
  · subst hp2
    have hq3 : 3 ≤ q := by
      by_cases hq2 : q = 2
      · subst hq2; omega
      · omega
    by_cases hq3eq : q = 3
    · subst hq3eq
      have hr7 : 7 ≤ r := by omega
      omega
    by_cases hq4eq : q = 4
    · subst hq4eq
      have hr5 : 5 ≤ r := by omega
      omega
    · have hq5 : 5 ≤ q := by omega
      have hr5 : 5 ≤ r := by omega
      have h1 : 5 * r ≤ q * r := Nat.mul_le_mul_right r hq5
      have h2 : 5 * q ≤ q * r := by rw [Nat.mul_comm 5 q]; exact Nat.mul_le_mul_left q hr5
      have h3 : 2 * q * r = 2 * (q * r) := by grind
      omega
  by_cases hp3 : p = 3
  · subst hp3
    by_cases hq3eq : q = 3
    · subst hq3eq
      have hr4 : 4 ≤ r := by omega
      omega
    · have hq4 : 4 ≤ q := by omega
      have hr4 : 4 ≤ r := by omega
      have h1 : 4 * r ≤ q * r := Nat.mul_le_mul_right r hq4
      have h2 : 4 * q ≤ q * r := by rw [Nat.mul_comm 4 q]; exact Nat.mul_le_mul_left q hr4
      have h3 : 3 * q * r = 3 * (q * r) := by grind
      omega
  · have hp4 : 4 ≤ p := by omega
    have hpr : p * r ≤ q * r := Nat.mul_le_mul_right r hpq
    have hpq' : p * q ≤ q * r := by
      have a : p * q ≤ q * q := Nat.mul_le_mul_right q hpq
      have b : q * q ≤ q * r := Nat.mul_le_mul_left q hqr
      omega
    have h4qr : 4 * (q * r) ≤ p * q * r := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right (q * r) hp4
    omega

/-- **Fermat–Catalan Sharp Reciprocal Gap Theorem:**
For ALL positive integers `p, q, r`, if `1/p + 1/q + 1/r < 1`, then `1/p + 1/q + 1/r ≤ 41/42`. -/
theorem fermat_catalan_sharp_gap (p q r : Nat) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hlt : q * r + p * r + p * q < p * q * r) :
    42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  by_cases h1 : p ≤ q
  · by_cases h2 : q ≤ r
    · exact fermat_catalan_gap_ordered p q r hp h1 h2 hlt
    · by_cases h3 : p ≤ r
      · have h := fermat_catalan_gap_ordered p r q hp h3 (by omega) (by grind); grind
      · have h := fermat_catalan_gap_ordered r p q hr (by omega) h1 (by grind); grind
  · by_cases h2 : p ≤ r
    · have h := fermat_catalan_gap_ordered q p r hq (by omega) h2 (by grind); grind
    · by_cases h3 : q ≤ r
      · have h := fermat_catalan_gap_ordered q r p hq h3 (by omega) (by grind); grind
      · have h := fermat_catalan_gap_ordered r q p hr (by omega) (by omega) (by grind); grind

private theorem beal_gap_ordered (p q r : Nat)
    (hp : 3 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hne : ¬(p = 3 ∧ q = 3 ∧ r = 3)) :
    12 * (q * r + p * r + p * q) ≤ 11 * (p * q * r) := by
  by_cases hp3 : p = 3
  · subst hp3
    by_cases hq3 : q = 3
    · subst hq3
      have hr4 : 4 ≤ r := by omega
      omega
    · have hq4 : 4 ≤ q := by omega
      have hr4 : 4 ≤ r := by omega
      have h1 : 4 * r ≤ q * r := Nat.mul_le_mul_right r hq4
      have h2 : 4 * q ≤ q * r := by rw [Nat.mul_comm 4 q]; exact Nat.mul_le_mul_left q hr4
      have h3 : 3 * q * r = 3 * (q * r) := by grind
      omega
  · have hp4 : 4 ≤ p := by omega
    have hpr : p * r ≤ q * r := Nat.mul_le_mul_right r hpq
    have hpq' : p * q ≤ q * r := by
      have a : p * q ≤ q * q := Nat.mul_le_mul_right q hpq
      have b : q * q ≤ q * r := Nat.mul_le_mul_left q hqr
      omega
    have h4qr : 4 * (q * r) ≤ p * q * r := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right (q * r) hp4
    omega

/-- **Beal Sharp Reciprocal Gap Theorem:**
For ALL integers `p, q, r ≥ 3` other than `(3, 3, 3)`, `1/p + 1/q + 1/r ≤ 11/12`. -/
theorem beal_sharp_gap (p q r : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (hne : ¬(p = 3 ∧ q = 3 ∧ r = 3)) :
    12 * (q * r + p * r + p * q) ≤ 11 * (p * q * r) := by
  by_cases h1 : p ≤ q
  · by_cases h2 : q ≤ r
    · exact beal_gap_ordered p q r hp h1 h2 hne
    · by_cases h3 : p ≤ r
      · have h := beal_gap_ordered p r q hp h3 (by omega) (by omega); grind
      · have h := beal_gap_ordered r p q hr (by omega) h1 (by omega); grind
  · by_cases h2 : p ≤ r
    · have h := beal_gap_ordered q p r hq (by omega) h2 (by omega); grind
    · by_cases h3 : q ≤ r
      · have h := beal_gap_ordered q r p hq h3 (by omega) (by omega); grind
      · have h := beal_gap_ordered r q p hr (by omega) (by omega) (by omega); grind

/-- Closed rational evaluations of `Qsyz` (decided by the kernel): Fermat–Catalan `(2,3,7) → 42/41`
and Beal `(3,3,4) → 12/11` follow from the proved reciprocal gaps. The entries `Qsyz 2 (3/2) = 4/3`,
`Qsyz 1 1 = 1`, `Qsyz 1 (1/2) = 2`, `Qsyz 1 (1/4) = 4` are the weights *assumed* by the model for
the problems informally labelled Erdős #364 (adjacent pair `1`), #936 and #977/#393; this theorem
does not connect those weights to the problem statements. -/
theorem classical_qualities :
    (1 / 2 + 1 / 3 + 1 / 7 : Rat) = 41 / 42 ∧
    Qsyz 1 (41 / 42) = 42 / 41 ∧
    (1 / 3 + 1 / 3 + 1 / 4 : Rat) = 11 / 12 ∧
    Qsyz 1 (11 / 12) = 12 / 11 ∧
    Qsyz 2 (3 / 2) = 4 / 3 ∧
    Qsyz 1 1 = 1 ∧
    Qsyz 1 (1 / 2) = 2 ∧
    Qsyz 1 (1 / 4) = 4 := by
  decide +kernel

/-- **Hall's Conjecture Family (`|x^3 - y^2| ≤ |x|^β`):**
For `5 + 2 β > 0`, `Q_syz(3, 5/2 + β) = 6 / (5 + 2 β)`, strict iff `β < 1/2`,
collapsing to `1` at `β = 1/2`. -/
theorem hall_family (beta : Rat) (h : 0 < 5 + 2 * beta) :
    Qsyz 3 (5 / 2 + beta) = 6 / (5 + 2 * beta) ∧
    (1 < Qsyz 3 (5 / 2 + beta) ↔ beta < 1 / 2) := by
  constructor
  · unfold Qsyz; grind
  · rw [Qsyz, Rat.lt_div_iff (by grind : (0 : Rat) < 5 / 2 + beta), Rat.one_mul]
    grind

theorem hall_boundary_collapse : Qsyz 3 (5 / 2 + 1 / 2) = 1 := by decide +kernel

/-- **General Affine Shift / Erdős #367 Criterion:**
For `w = D + 1 - t (1 - 1/r) > 0`, `Q_syz > 1 ↔ t (1 - 1/r) > 1`. -/
theorem affine_shift_criterion (D t r : Rat) (hw : 0 < affineWeight D t r) :
    1 < Qsyz D (affineWeight D t r) ↔ 1 < t * (1 - 1 / r) := by
  rw [belyi_syzygy_master_criterion D _ D 0 (1 + t * (1 - 1 / r)) rfl
        (by unfold orbifoldWeight affineWeight; grind) hw]
  grind

/-- **Binomial Block Criterion (`D = 2^(k-1)`, `k + 1` `r`-full values):**
`w = D - k + (k + 1)/r = affineWeight D (k + 1) r`, and `Q_syz > 1 ↔ k (r - 1) > 1`. -/
theorem binomial_block_criterion (D k r : Rat) (hr : 0 < r) (hw : 0 < D - k + (k + 1) / r) :
    affineWeight D (k + 1) r = D - k + (k + 1) / r ∧
    (1 < Qsyz D (D - k + (k + 1) / r) ↔ 1 < k * (r - 1)) := by
  constructor
  · unfold affineWeight; grind
  · rw [Qsyz, Rat.lt_div_iff hw, Rat.one_mul]
    have h1 : D - k + (k + 1) / r < D ↔ (k + 1) / r < k := by grind
    rw [h1, Rat.div_lt_iff hr]
    grind

/-- **Erdős #935 Defect Quality:**
For `w = D - η / 2 > 0`, `Q_syz = 2 D / (2 D - η)` and `Q_syz > 1 ↔ η > 0`. -/
theorem erdos_935_criterion (D eta : Rat) (hw : 0 < D - eta / 2) :
    Qsyz D (D - eta / 2) = 2 * D / (2 * D - eta) ∧
    (1 < Qsyz D (D - eta / 2) ↔ 0 < eta) := by
  constructor
  · unfold Qsyz; grind
  · rw [Qsyz, Rat.lt_div_iff hw, Rat.one_mul]; grind

/-- **Erdős #208 Explicit Block Quality (`D > 1`):** `Q_syz(D, D - 1) > 1`. -/
theorem erdos_208_block_quality (D : Rat) (hD : 1 < D) :
    1 < Qsyz D (D - 1) := by
  rw [Qsyz, Rat.lt_div_iff (by grind : (0 : Rat) < D - 1), Rat.one_mul]; grind

/-- **Exponent-2 Affine Boundary:** two powerful factors (`t = 2, r = 2`) exactly cancel
the affine overhead (`Q_syz = 1`). -/
theorem affine_exponent_two_boundary (D : Rat) (hD : 0 < D) :
    Qsyz D (affineWeight D 2 2) = 1 := by
  unfold Qsyz affineWeight; grind

/-- Concrete quality table for all new polynomial/Belyi syzygy families:
Block `k = 3` (`4/3`), Block `k = 4` (`16/13`), Unequal shifts `{0,1,3}` (`6/5`),
Chebyshev `j = 2` (`8/7`), Chebyshev `j = 3` (`12/11`),
Elliptic duplication triple (`16/15`), quartic-only (`8/7`), pre-squaring (`8/11`),
and `X^2 ± 1` pair (`4/3`). -/
theorem concrete_syzygy_budgets :
    Qsyz 4 (affineWeight 4 4 2) = 4 / 3 ∧
    Qsyz 8 (affineWeight 8 5 2) = 16 / 13 ∧
    Qsyz 3 (affineWeight 3 3 2) = 6 / 5 ∧
    Qsyz 4 (affineWeight 4 3 2) = 8 / 7 ∧
    Qsyz 6 (affineWeight 6 3 2) = 12 / 11 ∧
    Qsyz 8 (affineWeight 8 3 2) = 16 / 15 ∧
    Qsyz 8 (affineWeight 8 4 2) = 8 / 7 ∧
    Qsyz 4 (orbifoldWeight 4 2 (5 / 2)) = 8 / 11 ∧
    Qsyz 4 (orbifoldWeight 4 2 (5 / 2)) < 1 ∧
    Qsyz 4 (orbifoldWeight 4 0 3) = 4 / 3 := by
  decide +kernel

/-- **Many-Term `abc` Arity Threshold (`C_s = C(s - 1, 2)`):**
Strict threshold `k > s · (s - 1)(s - 2) / 2` yields `k ≥ 4, 13, 31, 61` at `s = 3, 4, 5, 6`. -/
def manyTermThreshold (s : Nat) : Nat :=
  s * ((s - 1) * (s - 2) / 2)

theorem many_term_arity_witnesses :
    manyTermThreshold 3 + 1 = 4 ∧
    manyTermThreshold 4 + 1 = 13 ∧
    manyTermThreshold 5 + 1 = 31 ∧
    manyTermThreshold 6 + 1 = 61 := by
  decide

/-! ## Section 3: Exact Polynomial & Belyi Syzygy Identities -/

section CommRingIdentities
variable {R : Type} [Lean.Grind.CommRing R] (x : R)

/-- Block `k = 2` (`D = 2`): `(X - 1)(X + 1) + 1 = X^2`. -/
theorem poly_block2 : (x - 1) * (x + 1) + 1 = x ^ 2 := by grind

/-- Block `k = 3` (`D = 4`): `X(X + 2)^3 + (2X + 3) = (X + 1)^3(X + 3)`. -/
theorem poly_block3 : x * (x + 2) ^ 3 + (2 * x + 3) = (x + 1) ^ 3 * (x + 3) := by grind

/-- Block `k = 4` (`D = 8`):
`X(X + 2)^6(X + 4) + (6(X + 2)^4 - 4(X + 2)^2 + 1) = (X + 1)^4(X + 3)^4`. -/
theorem poly_block4 :
    x * (x + 2) ^ 6 * (x + 4) + (6 * (x + 2) ^ 4 - 4 * (x + 2) ^ 2 + 1) =
    (x + 1) ^ 4 * (x + 3) ^ 4 := by grind

/-- Unequal shifts `{0, 1, 3}`, weights `{2, -3, 1}` (`D = 3`):
`X^2(X + 3) + (3X + 1) = (X + 1)^3`. -/
theorem poly_unequal_shift_013 : x ^ 2 * (x + 3) + (3 * x + 1) = (x + 1) ^ 3 := by grind

/-- Chebyshev `j = 2`: `(2 X^2 - 1)^2 = 1 + 4 X^2 (X - 1)(X + 1)`. -/
theorem poly_chebyshev_j2 : (2 * x ^ 2 - 1) ^ 2 = 1 + 4 * x ^ 2 * (x - 1) * (x + 1) := by grind

/-- Chebyshev `j = 3`: `(4 X^3 - 3 X)^2 = 1 + (X^2 - 1)(4 X^2 - 1)^2`. -/
theorem poly_chebyshev_j3 :
    (4 * x ^ 3 - 3 * x) ^ 2 = 1 + (x ^ 2 - 1) * (4 * x ^ 2 - 1) ^ 2 := by grind

/-- Elliptic duplication on `y^2 = x^3 - x` (`D = 8`):
`(X^4 - 6 X^2 + 1)^2 + 16 X^2 (X^2 - 1)^2 = (X^2 + 1)^4`. -/
theorem poly_elliptic_duplication :
    (x ^ 4 - 6 * x ^ 2 + 1) ^ 2 + 16 * x ^ 2 * (x ^ 2 - 1) ^ 2 = (x ^ 2 + 1) ^ 4 := by grind

/-- Elliptic duplication quartic factorization:
`X^4 - 6 X^2 + 1 = (X^2 - 2 X - 1)(X^2 + 2 X - 1)` (4 distinct roots). -/
theorem poly_elliptic_quartic_factor :
    x ^ 4 - 6 * x ^ 2 + 1 = (x ^ 2 - 2 * x - 1) * (x ^ 2 + 2 * x - 1) := by grind

/-- Quadratic discriminant identity:
`(2 a X + b)^2 = 4 a (a X^2 + b X + c) + (b^2 - 4 a c)`. -/
theorem poly_quadratic_discriminant (a b c : R) :
    (2 * a * x + b) ^ 2 = 4 * a * (a * x ^ 2 + b * x + c) + (b ^ 2 - 4 * a * c) := by grind

/-- Pair `X^2 ± 1`: `1 + (X^2 - 1)(X^2 + 1) = X^4`. -/
theorem poly_x_sq_pm_one : 1 + (x ^ 2 - 1) * (x ^ 2 + 1) = x ^ 4 := by grind

/-- Moving-step identity: `(X - d)(X + d) + d^2 = X^2`. -/
theorem poly_moving_step (d : R) : (x - d) * (x + d) + d ^ 2 = x ^ 2 := by grind

/-- Simultaneous Chebyshev recurrence `(T_j(x), V_j(x))` over any commutative ring,
where `V_{j+1} = U_j`. -/
def chebPair (x : R) : Nat → R × R
  | 0 => (1, 0)
  | j + 1 =>
    let (t, v) := chebPair x j
    (x * t + (x ^ 2 - 1) * v, t + x * v)

/-- **All-Order Chebyshev Syzygy Identity over any `CommRing`:**
For EVERY `j : Nat`, `T_j(x)^2 = 1 + (x^2 - 1) · V_j(x)^2`. -/
theorem poly_chebyshev_all_orders (j : Nat) :
    (chebPair x j).1 ^ 2 = 1 + (x ^ 2 - 1) * (chebPair x j).2 ^ 2 := by
  induction j with
  | zero => simp only [chebPair]; grind
  | succ j ih => simp only [chebPair] at ih ⊢; grind

/-- Standard three-term Chebyshev recurrence `T_{j+2}(x) = 2x T_{j+1}(x) - T_j(x)`
over any commutative ring. -/
theorem poly_chebyshev_recurrence (j : Nat) :
    (chebPair x (j + 2)).1 = 2 * x * (chebPair x (j + 1)).1 - (chebPair x j).1 := by
  simp only [chebPair]; grind

end CommRingIdentities

/-- **Chebyshev defect quality as a function of an assumed saving `s` (`∀ j ≥ 1`):**
This is rational arithmetic only: with `D = 2j`, `R_out = 0`, the value `s = 5/2` taken as a bare
number gives `Q_syz = 4 j / (4 j - 1) > 1`, and `s = 2` gives `Q_syz = 1`. Nothing here links `s`
to the factors `{X - 1, X, X + 1}` or to `poly_chebyshev_all_orders`. For `T_j^2 - (X^2-1) U^2 = 1`
the support has `2j + 1` distinct finite roots, i.e. equality in Mason–Stothers, so the radical
quality of the identity itself is exactly `1`; `Q_syz > 1` here is conditional on an unformalised
arithmetic hypothesis that would supply `s = 5/2`. -/
theorem chebyshev_quality_all_orders (j : Rat) (hj : 1 ≤ j) :
    Qsyz (2 * j) (orbifoldWeight (2 * j) 0 (5 / 2)) = (4 * j) / (4 * j - 1) ∧
    1 < Qsyz (2 * j) (orbifoldWeight (2 * j) 0 (5 / 2)) ∧
    Qsyz (2 * j) (orbifoldWeight (2 * j) 0 2) = 1 := by
  have hw3 : 0 < orbifoldWeight (2 * j) 0 (5 / 2) := by unfold orbifoldWeight; grind
  refine ⟨?_, ?_, ?_⟩
  · unfold Qsyz orbifoldWeight; grind
  · rw [belyi_unramified_criterion (2 * j) (5 / 2) hw3]; grind
  · unfold Qsyz orbifoldWeight; grind

/-- Quadratic `r`-full threshold: for `w = 3 - t (1 - 1/r) > 0`,
`Q_syz(2, w) > 1 ↔ t (1 - 1/r) > 1`. -/
theorem quadratic_quality_criterion (t r : Rat) (hw : 0 < 3 - t * (1 - 1 / r)) :
    1 < Qsyz 2 (3 - t * (1 - 1 / r)) ↔ 1 < t * (1 - 1 / r) := by
  rw [Qsyz, Rat.lt_div_iff hw, Rat.one_mul]; grind

/-! ### Symbolic Univariate Polynomial Ring `ZPoly` (Exact Residual Degrees & Leading Coefficients) -/

/-- Univariate polynomials over `Int` in ascending powers of `X`. -/
abbrev ZPoly := List Int

namespace ZPoly

def eval : ZPoly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

def add : ZPoly → ZPoly → ZPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def neg : ZPoly → ZPoly
  | [] => []
  | a :: p => (-a) :: neg p

def sub (p q : ZPoly) : ZPoly := add p (neg q)

def scale (c : Int) : ZPoly → ZPoly
  | [] => []
  | a :: p => (c * a) :: scale c p

def mul : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def pow (p : ZPoly) : Nat → ZPoly
  | 0 => [1]
  | n + 1 => mul p (pow p n)

def trim : ZPoly → ZPoly
  | [] => []
  | a :: p =>
    match trim p with
    | [] => if a == 0 then [] else [a]
    | tp => a :: tp

def deg (p : ZPoly) : Nat :=
  match trim p with
  | [] => 0
  | tp => tp.length - 1

def leadCoeff (p : ZPoly) : Int :=
  match (trim p).reverse with
  | [] => 0
  | c :: _ => c

theorem eval_add (p q : ZPoly) (x : Int) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b q => simp only [add, eval, ih]; grind

theorem eval_neg (p : ZPoly) (x : Int) : eval (neg p) x = -eval p x := by
  induction p with
  | nil => simp [neg, eval]
  | cons a p ih => simp only [neg, eval, ih]; grind

theorem eval_scale (c : Int) (p : ZPoly) (x : Int) : eval (scale c p) x = c * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons a p ih => simp only [scale, eval, ih]; grind

theorem eval_mul (p q : ZPoly) (x : Int) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih => simp only [mul, eval, eval_add, eval_scale, ih]; grind

theorem eval_trim (p : ZPoly) (x : Int) : eval (trim p) x = eval p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim]
    cases h : trim p with
    | nil =>
      have hp : eval p x = 0 := by rw [← ih, h]; rfl
      by_cases ha : a == 0
      · have ha0 : a = 0 := by simpa using ha
        simp [ha0, eval, hp]
      · simp [ha, eval, hp]
    | cons b tp =>
      change a + x * eval (b :: tp) x = a + x * eval p x
      rw [← h, ih]

end ZPoly

/-- Exact residual degree and leading-coefficient certificates in `ℤ[X]`:
- `B_3 = (X + 1)^3(X + 3) - X(X + 2)^3 = 2 X + 3` has `deg = 1 = 4 - 3`, `lead = 2 = 2!`.
- `B_4 = (X + 1)^4(X + 3)^4 - X(X + 2)^6(X + 4)` has `deg = 4 = 8 - 4`, `lead = 6 = 3!`.
- `B_{013} = (X + 1)^3 - X^2(X + 3) = 3 X + 1` has `deg = 1 = 3 - 3 + 1`, `lead = 3`. -/
theorem residual_degree_certificates :
    let B3 := ZPoly.sub (ZPoly.mul (ZPoly.pow [1, 1] 3) [3, 1])
                        (ZPoly.mul [0, 1] (ZPoly.pow [2, 1] 3))
    let B4 := ZPoly.sub (ZPoly.mul (ZPoly.pow [1, 1] 4) (ZPoly.pow [3, 1] 4))
                        (ZPoly.mul (ZPoly.mul [0, 1] (ZPoly.pow [2, 1] 6)) [4, 1])
    let B013 := ZPoly.sub (ZPoly.pow [1, 1] 3)
                          (ZPoly.mul (ZPoly.pow [0, 1] 2) [3, 1])
    ZPoly.trim B3 = [3, 2] ∧ ZPoly.deg B3 = 1 ∧ ZPoly.leadCoeff B3 = 2 ∧
    ZPoly.deg B4 = 4 ∧ ZPoly.leadCoeff B4 = 6 ∧
    ZPoly.trim B013 = [1, 3] ∧ ZPoly.deg B013 = 1 ∧ ZPoly.leadCoeff B013 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 4: Two Certified Arithmetic Obstructions -/

/-! ### Obstruction 1: Moving-Step Square Collapse (problem label #938 is the author's citation; not verified here) & Infinite van Doorn 3-AP Family -/

/-- **Moving-Step Square Collapse (`r = 2`, `d ≤ X^θ`):**
For `θ ≥ 0`, `Q_syz(2, 3/2 + θ) > 1 ↔ θ < 1/2`; at `θ = 1/2`, `Q_syz = 1`.
Polynomial witnesses: `θ = 1/3 → 12/11`, `θ = 1/4 → 8/7`. -/
theorem moving_step_r2_criterion (theta : Rat) (hth : 0 ≤ theta) :
    1 < Qsyz 2 (3 / 2 + theta) ↔ theta < 1 / 2 := by
  rw [Qsyz, Rat.lt_div_iff (by grind : (0 : Rat) < 3 / 2 + theta), Rat.one_mul]; grind

theorem moving_step_witnesses :
    Qsyz 2 (3 / 2 + 1 / 2) = 1 ∧
    Qsyz 2 (3 / 2 + 1 / 3) = 12 / 11 ∧
    Qsyz 2 (3 / 2 + 1 / 4) = 8 / 7 := by
  decide +kernel

/-- General `r ≥ 2` moving-step thresholds (uniform and primitive):
- Uniform: `w = 3/r + (2 - 2/r) θ`, `Q_syz > 1 ↔ (2 - 2/r) θ < 2 - 3/r`.
- Primitive: `w = 3/r + θ`, `Q_syz > 1 ↔ θ < 2 - 3/r`. -/
theorem moving_step_general_criteria (r theta : Rat) (hr : 2 ≤ r) (hth : 0 ≤ theta) :
    let wu := 3 / r + (2 - 2 / r) * theta
    let wp := 3 / r + theta
    (1 < Qsyz 2 wu ↔ (2 - 2 / r) * theta < 2 - 3 / r) ∧
    (1 < Qsyz 2 wp ↔ theta < 2 - 3 / r) := by
  have hrp : (0 : Rat) < r := by grind
  have h3r : (0 : Rat) < 3 / r := by rw [Rat.lt_div_iff hrp]; grind
  have hc : (0 : Rat) ≤ 2 - 2 / r := by
    have hnot : ¬ (1 < 2 / r) := by rw [Rat.lt_div_iff hrp]; grind
    grind
  have hprod : (0 : Rat) ≤ (2 - 2 / r) * theta := Rat.mul_nonneg hc hth
  constructor
  · rw [Qsyz, Rat.lt_div_iff (by grind : (0 : Rat) < 3 / r + (2 - 2 / r) * theta), Rat.one_mul]
    grind
  · rw [Qsyz, Rat.lt_div_iff (by grind : (0 : Rat) < 3 / r + theta), Rat.one_mul]
    grind

/-- **Infinite van Doorn Pell Family (`u^2 - 7 v^2 = 2`) at Square Scale:**
Seed `(u_0, v_0) = (3, 1)` multiplied repeatedly by `8 + 3 √7`. -/
def vdPair : Nat → Nat × Nat
  | 0 => (3, 1)
  | n + 1 =>
    let (u, v) := vdPair n
    (8 * u + 21 * v, 3 * u + 8 * v)

theorem vd_pell_invariant (n : Nat) :
    (vdPair n).1 ^ 2 = 7 * (vdPair n).2 ^ 2 + 2 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [vdPair]; grind

theorem vd_growth (n : Nat) :
    3 ≤ (vdPair n).1 ∧ 1 ≤ (vdPair n).2 ∧ (vdPair n).1 + 1 ≤ (vdPair (n + 1)).1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [vdPair] at ih ⊢; omega

theorem vd_mod7 (n : Nat) :
    (vdPair n).1 % 7 = 3 ∧ (vdPair n).2 % 7 = (1 + 2 * n) % 7 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [vdPair]; omega

/-- **Certified Square-Scale 3-AP Obstruction (`∀ m : Nat`):**
At `n = 7m + 3`, `7 ∣ v_n`, so `((u_n - 2)^2, (u_n - 1)^2, u_n^2 - 2)` is an unbounded
3-term arithmetic progression of three powerful integers (two squares and `7^3 · w^2`)
with common difference `d_n = 2 u_n - 3` at exact square scale `θ = 1/2`. -/
theorem vd_infinite_powerful_3ap (m : Nat) :
    let u := (vdPair (7 * m + 3)).1
    let w := (vdPair (7 * m + 3)).2 / 7
    let d := 2 * u - 3
    3 ≤ u ∧
    7 * m + 3 ≤ u ∧
    (u - 2) ^ 2 + d = (u - 1) ^ 2 ∧
    (u - 1) ^ 2 + d = u ^ 2 - 2 ∧
    u ^ 2 - 2 = 7 ^ 3 * w ^ 2 := by
  dsimp
  have hinv := vd_pell_invariant (7 * m + 3)
  have hmod := vd_mod7 (7 * m + 3)
  have hmul7 : 7 * ((vdPair (7 * m + 3)).2 / 7) = (vdPair (7 * m + 3)).2 := by omega
  have hge3 : 3 ≤ (vdPair (7 * m + 3)).1 := (vd_growth (7 * m + 3)).1
  have hlin : ∀ k, k + 3 ≤ (vdPair k).1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => have := (vd_growth k).2.2; omega
  have hgeM : 7 * m + 3 ≤ (vdPair (7 * m + 3)).1 := by have := hlin (7 * m + 3); omega
  let u := (vdPair (7 * m + 3)).1
  let w := (vdPair (7 * m + 3)).2 / 7
  have hu2 : (u - 2) ^ 2 + (2 * u - 3) = (u - 1) ^ 2 := by
    have h1 : (u - 1 : Int) = (u - 2 : Int) + 1 := by omega
    have hZ : (((u - 2) ^ 2 + (2 * u - 3) : Nat) : Int) = (((u - 1) ^ 2 : Nat) : Int) := by
      have : ((u - 2 : Nat) : Int) = (u : Int) - 2 := by omega
      have : ((u - 1 : Nat) : Int) = (u : Int) - 1 := by omega
      have : ((2 * u - 3 : Nat) : Int) = 2 * (u : Int) - 3 := by omega
      grind
    omega
  have hu1 : (u - 1) ^ 2 + (2 * u - 3) = u ^ 2 - 2 := by
    have hge4 : 4 ≤ u ^ 2 := by
      have : 3 * 3 ≤ u * u := Nat.mul_le_mul hge3 hge3
      have : u ^ 2 = u * u := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      omega
    have hZ : (((u - 1) ^ 2 + (2 * u - 3) : Nat) : Int) = ((u ^ 2 - 2 : Nat) : Int) := by
      have h1 : ((u - 1 : Nat) : Int) = (u : Int) - 1 := by omega
      have h2 : ((2 * u - 3 : Nat) : Int) = 2 * (u : Int) - 3 := by omega
      have h3 : ((u ^ 2 - 2 : Nat) : Int) = ((u ^ 2 : Nat) : Int) - 2 := by omega
      have h4 : ((u ^ 2 : Nat) : Int) = (u : Int) ^ 2 := by simp
      have h5 : (((u - 1) ^ 2 : Nat) : Int) = ((u - 1 : Nat) : Int) ^ 2 := by simp
      grind
    omega
  have h73 : u ^ 2 - 2 = 7 ^ 3 * w ^ 2 := by
    have hv2 : (vdPair (7 * m + 3)).2 ^ 2 = 49 * w ^ 2 := by
      rw [← hmul7, Nat.mul_pow]
    have h73eq : (7 : Nat) ^ 3 = 343 := rfl
    change (vdPair (7 * m + 3)).1 ^ 2 - 2 = 7 ^ 3 * w ^ 2
    rw [hinv, hv2, h73eq]
    grind
  exact ⟨hge3, hgeM, hu2, hu1, h73⟩

/-! ### Obstruction 2: Pell `x^2 - 8 y^2 = 1` & 5-adic Hensel Lift (Erdős #935 Obstruction) -/

/-- Exact fifth-power `√8`-coordinate identity for `u^2 - 8 v^2 = 1`:
`5 u^4 v + 80 u^2 v^3 + 64 v^5 = 5 v + 160 v^3 + 1024 v^5`. -/
theorem pell8_pow5_snd_formula (u v : Int) (h : u ^ 2 - 8 * v ^ 2 = 1) :
    5 * u ^ 4 * v + 80 * u ^ 2 * v ^ 3 + 64 * v ^ 5 =
    5 * v + 160 * v ^ 3 + 1024 * v ^ 5 := by
  grind

/-- A positive norm-one unit in `ℤ[√8]` with `u ≡ 1 (mod 5m)` and `v ≡ m (mod 5m)`. -/
def PellUnitAt (m : Int) : Prop :=
  ∃ u v a b : Int,
    0 < u ∧ 0 < v ∧ u ^ 2 - 8 * v ^ 2 = 1 ∧
    u = 1 + 5 * m * a ∧ v = m * (1 + 5 * b)

/-- Fifth-power unit tower seeded by `19601 + 6930 √8` lifts the 5-adic valuation by 1 per step. -/
theorem pell8_units (n : Nat) : PellUnitAt (5 ^ (n + 1)) := by
  induction n with
  | zero => exact ⟨19601, 6930, 784, 277, by decide⟩
  | succ n ih =>
    let t : Int := 5 ^ n
    let m := t * 5
    rw [Int.pow_succ, Int.pow_succ]
    rw [Int.pow_succ] at ih
    obtain ⟨u, v, a, b, hu, hv, h, eu, ev⟩ := ih
    let B := 1 + 5 * b
    let U := u ^ 5 + 80 * u ^ 3 * v ^ 2 + 320 * u * v ^ 4
    let V := 5 * u ^ 4 * v + 80 * u ^ 2 * v ^ 3 + 64 * v ^ 5
    refine ⟨U, V,
      a * (1 + m * a * (u ^ 3 + 2 * u ^ 2 + 3 * u + 4)) + 16 * t * B ^ 2 * (u ^ 3 + 4 * u * v ^ 2),
      b + B * (m * a * (u ^ 3 + u ^ 2 + u + 1) + 16 * u ^ 2 * (t * B) * v + 64 * (t * B) ^ 2 * v ^ 2),
      ?_, ?_, ?_, ?_, ?_⟩
    · unfold U
      repeat' first | apply Int.add_pos | apply Int.mul_pos | apply Int.pow_pos | assumption | decide
    · unfold V
      repeat' first | apply Int.add_pos | apply Int.mul_pos | apply Int.pow_pos | assumption | decide
    · calc
        U ^ 2 - 8 * V ^ 2 = (u ^ 2 - 8 * v ^ 2) ^ 5 := by unfold U V; grind
        _ = 1 := by rw [h]; decide
    · unfold U B m t; rw [eu, ev]; grind
    · unfold V B m t; rw [eu, ev]; grind

/-- Pell solution on the branch `x ≡ 3, y ≡ 1 (mod 5)` with `x^2 + 1 = m (c + 5z)` and `N < x`. -/
def PellHit (m N c : Int) : Prop :=
  ∃ x y p q z : Int,
    N < x ∧ 0 < y ∧ x ^ 2 - 8 * y ^ 2 = 1 ∧
    x = 3 + 5 * p ∧ y = 1 + 5 * q ∧
    x ^ 2 + 1 = m * (c + 5 * z)

/-- Multiplying by a level-`5t` Pell unit advances the `5`-adic digit `c` by `+3 (mod 5)`. -/
theorem pell8_advance {t N c : Int} (hn : 0 ≤ N)
    (unit : PellUnitAt (t * 5)) (hit : PellHit (t * 5) N c) :
    PellHit (t * 5) (N + 1) (c + 3) := by
  obtain ⟨u, v, a, b, hu, hv, h, eu, ev⟩ := unit
  obtain ⟨x, y, p, q, z, hx, hy, g, ex, ey, e⟩ := hit
  let T := 5 * a * x + 8 * (1 + 5 * b) * y
  refine ⟨u * x + 8 * v * y, v * x + u * y,
    p + t * T, q + t * ((1 + 5 * b) * x + 5 * a * y),
    z + 9 + 2 * p * T + 6 * (a * x + 8 * (b * y + q)) + t * T ^ 2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (show 0 ≤ x by omega)
    have := Int.mul_pos hv hy
    grind
  · exact Int.add_pos (Int.mul_pos hv (by omega)) (Int.mul_pos hu hy)
  · calc
      (u * x + 8 * v * y) ^ 2 - 8 * (v * x + u * y) ^ 2
          = (u ^ 2 - 8 * v ^ 2) * (x ^ 2 - 8 * y ^ 2) := by grind
      _ = 1 := by rw [h, g]; decide
  · unfold T; grind
  · grind
  · have H : u * x + 8 * v * y = x + t * 5 * T := by unfold T; grind
    rw [H]
    have A : T = 8 + 5 * (a * x + 8 * (b * y + q)) := by unfold T; grind
    grind

/-- **5-adic Hensel Lift on `x^2 - 8 y^2 = 1`:**
For EVERY `n : Nat`, there exists a Pell solution with `x > n` and `5^(n+1) ∣ (x^2 + 1)`. -/
theorem pell8_hensel_lift (n : Nat) : ∃ c, PellHit (5 ^ (n + 1)) n c := by
  induction n with
  | zero => exact ⟨2, 3, 1, 0, 0, 0, by decide⟩
  | succ n ih =>
    have unit := pell8_units n
    obtain ⟨c, hc⟩ := ih
    rw [Int.pow_succ] at unit hc
    have run (i : Nat) : PellHit (5 ^ n * 5) ((n : Int) + i) (c + 3 * i) := by
      induction i with
      | zero => simpa using hc
      | succ i ih =>
        rw [Int.natCast_succ, ← Int.add_assoc, show c + 3 * ((i : Int) + 1) = c + 3 * i + 3 by grind]
        exact pell8_advance (by omega) unit ih
    let i := (3 * c % 5 + 5).toNat
    obtain ⟨x, y, p, q, z, hx, hy, g, ex, ey, e⟩ := run i
    have he : c + 3 * i = 5 * ((c + 3 * i) / 5) := by unfold i; omega
    rw [Int.pow_succ, Int.pow_succ]
    refine ⟨(c + 3 * i) / 5 + z, x, y, p, q, 0, by unfold i at hx; omega, hy, g, ex, ey, ?_⟩
    rw [he] at e
    grind

/-- Even-power Pell family: `∀ j, ∃ x y, j + 1 < x ∧ 0 < y ∧ x^2 - 8 y^2 = 1 ∧ 5^(2(j+1)) ∣ x^2 + 1`. -/
theorem pell8_even_power_family (j : Nat) :
    ∃ x y : Int, (j : Int) + 1 < x ∧ 0 < y ∧
      x ^ 2 - 8 * y ^ 2 = 1 ∧ 5 ^ (2 * (j + 1)) ∣ x ^ 2 + 1 := by
  obtain ⟨c, x, y, p, q, z, hx, hy, g, _, _, e⟩ := pell8_hensel_lift (2 * j + 1)
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega] at e
  exact ⟨x, y, by omega, hy, g, _, e⟩

/-- **Certified Obstruction 2 (Erdős #935 Uniform-Constant Failure at Exponent 2):**
For EVERY proposed constant `C : Nat` and threshold `N : Nat`, there exist integers
`n > N` and `z` (explicitly `n = 8 y^2`, `n + 1 = x^2`, `n + 2 = 5^(2(j+1)) k`,
`z = 2 x y · 5^(j+1)`) such that `z^2 ∣ n (n + 1) (n + 2)` and `C · n^2 < z^2`.
Thus the square-full part of `n (n + 1) (n + 2)` beats every constant multiple of `n^2`. -/
theorem erdos_935_no_uniform_constant (C N : Nat) :
    ∃ n z : Int,
      (N : Int) < n ∧
      z ^ 2 ∣ n * (n + 1) * (n + 2) ∧
      (C : Int) * n ^ 2 < z ^ 2 := by
  let j := C + N
  obtain ⟨x, y, hx, hy, g, k, e⟩ := pell8_even_power_family j
  rw [Nat.mul_comm 2, Int.pow_mul] at e
  let n := x ^ 2 - 1
  let a : Int := 5 ^ (j + 1)
  let z := 2 * x * y * a
  have hn : (N : Int) < n := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) (show 0 ≤ x by omega)
    unfold n; unfold j at hx; grind
  have key : 2 * z ^ 2 = n * (n + 1) * a ^ 2 := by unfold z n; grind
  refine ⟨n, z, hn, ⟨2 * k, ?_⟩, ?_⟩
  · have : n + 2 = a ^ 2 * k := by unfold n a; grind
    rw [this]; grind
  · have growth (i : Nat) : 2 * (i : Int) < 5 ^ i := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [Int.pow_succ, Int.natCast_succ]
        have : 0 < (5 : Int) ^ i := Int.pow_pos (by decide)
        omega
    have big : 2 * (C : Int) < a ^ 2 := by
      unfold a; rw [← Int.pow_mul]
      have := growth ((j + 1) * 2)
      unfold j at this ⊢; omega
    have pos : 0 < n := by omega
    have := Int.mul_lt_mul_of_pos_left big (Int.mul_pos pos pos)
    have := Int.mul_pos pos (show 0 < a ^ 2 by omega)
    grind

end BelyiSyzygyMaster
