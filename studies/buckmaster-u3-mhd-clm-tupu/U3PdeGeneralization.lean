/-
Zero-import Lean arithmetic for self-similar scaling coefficients,
generic symmetric forms, parity and polar polynomial identities.
PDE-to-coefficient derivations, weighted estimates and profile existence
are not formalised. All identities use exact Int / Nat arithmetic.
-/

/-! ## Section 1: Self-similar weighted origin drift and high-order compression -/

def drift4 (p2 mu2 d s beta2 : Int) : Int :=
  2 * p2 + 2 * s * mu2 - mu2 * d + mu2 * beta2

def gamma4 (p2 mu2 d s lam2 : Int) : Int :=
  2 * p2 - mu2 * d + 2 * s * (mu2 + lam2)

theorem drift4_ns3d_vel : drift4 1 1 3 0 0 = -1 := by decide

theorem drift4_ns3d_vort : drift4 2 1 3 0 0 = 1 := by decide

theorem drift4_bouss2d_visc_vort : drift4 2 1 2 0 0 = 2 := by decide

theorem drift4_bouss2d_visc_temp : drift4 3 1 2 0 0 = 4 := by decide

theorem drift4_bouss2d_smooth (mu2 : Int) : drift4 2 mu2 2 0 0 = 4 - 2 * mu2 := by
  simp only [drift4]
  grind

theorem drift4_bouss2d_smooth_pos_iff (mu2 : Int) :
    0 < drift4 2 mu2 2 0 0 ↔ mu2 < 2 := by
  rw [drift4_bouss2d_smooth]
  omega

theorem drift4_bouss2d_mu2_neg : drift4 2 4 2 0 0 = -4 := by decide

theorem drift4_bouss2d_mu2_temp_neg : drift4 0 4 2 0 0 = -8 := by decide

theorem drift4_bouss2d_hardy_restore (mu2 beta2 : Int) :
    drift4 2 mu2 2 0 beta2 = 4 + mu2 * (beta2 - 2) := by
  simp only [drift4]
  grind

theorem drift4_bouss2d_mu2_hardy_pos :
    drift4 2 4 2 0 3 = 8 ∧ drift4 0 4 2 0 3 = 4 := by decide

theorem drift4_euler3d_smooth (mu2 : Int) : drift4 2 mu2 3 0 0 = 4 - 3 * mu2 := by
  simp only [drift4]
  grind

theorem drift4_euler3d_smooth_pos_iff (mu2 : Int) :
    0 < drift4 2 mu2 3 0 0 ↔ 3 * mu2 < 4 := by
  rw [drift4_euler3d_smooth]
  omega

theorem drift4_euler3d_crit_zero (mu3 : Int) (h : mu3 = 2) :
    6 - 3 * mu3 = 0 := by omega

theorem drift4_euler3d_mu1_neg : drift4 2 2 3 0 0 = -2 := by decide

theorem drift4_euler3d_mu2_neg : drift4 2 4 3 0 0 = -8 := by decide

theorem drift4_euler3d_hardy_pos (mu2 beta2 : Int) :
    drift4 2 mu2 3 0 beta2 = 4 + mu2 * (beta2 - 3) := by
  simp only [drift4]
  grind

theorem gamma4_step (p2 mu2 d s lam2 : Int) :
    gamma4 p2 mu2 d (s + 1) lam2 = gamma4 p2 mu2 d s lam2 + 2 * (mu2 + lam2) := by
  simp only [gamma4]
  grind

theorem gamma4_strict_mono (p2 mu2 d s lam2 : Int) (h : 0 < mu2 + lam2) :
    gamma4 p2 mu2 d s lam2 < gamma4 p2 mu2 d (s + 1) lam2 := by
  rw [gamma4_step]
  omega

theorem gamma4_strict_anti (p2 mu2 d s lam2 : Int) (h : mu2 + lam2 < 0) :
    gamma4 p2 mu2 d (s + 1) lam2 < gamma4 p2 mu2 d s lam2 := by
  rw [gamma4_step]
  omega

theorem gamma4_unbounded_above (p2 mu2 d lam2 : Int) (h : 0 < mu2 + lam2) (B : Int) :
    ∃ s : Int, 0 ≤ s ∧ B < gamma4 p2 mu2 d s lam2 := by
  let raw := B - (2 * p2 - mu2 * d) + 1
  by_cases hraw : 0 ≤ raw
  · refine ⟨raw, hraw, ?_⟩
    simp only [gamma4]
    have h1 : 1 ≤ mu2 + lam2 := by omega
    have hmul : raw * 1 ≤ raw * (mu2 + lam2) := Int.mul_le_mul_of_nonneg_left h1 hraw
    have hassoc : 2 * raw * (mu2 + lam2) = 2 * (raw * (mu2 + lam2)) := Int.mul_assoc 2 raw (mu2 + lam2)
    omega
  · refine ⟨0, by omega, ?_⟩
    simp only [gamma4]
    omega

theorem gamma4_unbounded_below (p2 mu2 d lam2 : Int) (h : mu2 + lam2 < 0) (B : Int) :
    ∃ s : Int, 0 ≤ s ∧ gamma4 p2 mu2 d s lam2 < -B := by
  let raw := B + (2 * p2 - mu2 * d) + 1
  by_cases hraw : 0 ≤ raw
  · refine ⟨raw, hraw, ?_⟩
    simp only [gamma4]
    have h1 : 1 ≤ -(mu2 + lam2) := by omega
    have hmul : raw * 1 ≤ raw * (-(mu2 + lam2)) := Int.mul_le_mul_of_nonneg_left h1 hraw
    have hneg : raw * (-(mu2 + lam2)) = -(raw * (mu2 + lam2)) := Int.mul_neg raw (mu2 + lam2)
    have hassoc : 2 * raw * (mu2 + lam2) = 2 * (raw * (mu2 + lam2)) := Int.mul_assoc 2 raw (mu2 + lam2)
    omega
  · refine ⟨0, by omega, ?_⟩
    simp only [gamma4]
    omega

theorem gamma4_bouss2d_safe_vs_fail :
    gamma4 2 4 2 20 (-3) = 36 ∧ gamma4 2 4 2 20 (-5) = -44 := by decide

/-! ## Section 2: 1D De Gregorio C^1 shrinking no-go and CLM exact CSS -/

/-- Conditional arithmetic: the scaling law at a = alpha = 1 is an assumption. -/
theorem degregorio_c1_nogo (mu c0 : Int) (h : 1 * (mu + 1 * c0) = c0 - 1) :
    mu = -1 := by
  omega

theorem degregorio_c1_never_shrinking (mu c0 : Int) (h : 1 * (mu + 1 * c0) = c0 - 1) :
    mu < 0 := by
  omega

theorem gclm_scaling_law (a alpha mu c0 : Int) (h : alpha * (mu + a * c0) = c0 - 1) :
    alpha * mu = c0 * (1 - alpha * a) - 1 := by
  grind

theorem degregorio_cusp_necessary (aN aD muN cN cD : Int)
    (haN : 0 < aN) (haD : 0 < aD) (hmu : 0 < muN) (hcN : 0 < cN) (hcD : 0 < cD)
    (h : aN * (muN + cN) = aD * (cN - cD)) :
    aN < aD ∧ aD * cD < (aD - aN) * cN := by
  have h1 : aN * cN < aD * (cN - cD) := by
    have hpos : 0 < aN * muN := Int.mul_pos haN hmu
    have hexp : aN * (muN + cN) = aN * muN + aN * cN := Int.mul_add aN muN cN
    omega
  have h2 : aD * cD < (aD - aN) * cN := by
    have hexp1 : aD * (cN - cD) = aD * cN - aD * cD := Int.mul_sub aD cN cD
    have hexp2 : (aD - aN) * cN = aD * cN - aN * cN := Int.sub_mul aD aN cN
    omega
  have hpos_prod : 0 < (aD - aN) * cN := by
    have hdpos : 0 < aD * cD := Int.mul_pos haD hcD
    omega
  have hdiff : 0 < aD - aN := by
    by_cases hle : aD - aN ≤ 0
    · have hnp : (aD - aN) * cN ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hcN)
      omega
    · omega
  exact ⟨by omega, h2⟩

theorem ccf_shrinking_admissible (c0 : Int) (hc : 1 ≤ c0) :
    0 < 2 * c0 - 1 ∧ 1 * ((2 * c0 - 1) + (-1) * c0) = c0 - 1 := by
  omega

/-- Cleared-denominator exact CSS ODE identity for CLM (a=0, mu=1, c0=2):
    omega(y) = -2y/(1+y^2), H[omega](y) = 2/(1+y^2), y = n/d. -/
theorem clm_exact_css_ode_cleared (n d : Int) :
    (-2 * n * d) * (d ^ 2 + n ^ 2) + n * (-2 * d * (d ^ 2 + n ^ 2) + 4 * n ^ 2 * d) =
      (-2 * n * d) * (2 * d ^ 2) := by
  grind

def clmGamma2 (s : Int) : Int := 2 * s - 3

theorem clm_origin_unstable_low : clmGamma2 0 < 0 ∧ clmGamma2 1 < 0 := by decide

theorem clm_origin_coercive_ge2 (s : Int) (hs : 2 ≤ s) : 0 < clmGamma2 s := by
  simp only [clmGamma2]
  omega

/-! ## Section 3: 3D MHD five-pillar transfer vs ideal and Hall MHD walls -/

def lorentzGap2 (pB2 : Int) : Int := 2 * (1 - pB2)

theorem lorentz_gap_zero_at_half : lorentzGap2 1 = 0 := by decide

theorem lorentz_gap_zero_iff (pB2 : Int) : lorentzGap2 pB2 = 0 ↔ pB2 = 1 := by
  simp only [lorentzGap2]
  omega

def mhdQuad (nu eta k2 alpha sigma x y : Int) : Int :=
  (nu * k2 + alpha) * x ^ 2 + 2 * sigma * x * y + (eta * k2 + alpha) * y ^ 2

theorem mhd_schur_identity (nu eta k2 alpha sigma x y : Int) :
    (nu * k2 + alpha) * mhdQuad nu eta k2 alpha sigma x y =
      ((nu * k2 + alpha) * x + sigma * y) ^ 2 +
        ((nu * k2 + alpha) * (eta * k2 + alpha) - sigma ^ 2) * y ^ 2 := by
  simp only [mhdQuad]
  grind

private theorem int_sq_nonneg (z : Int) : 0 ≤ z ^ 2 := by
  have h : z ^ 2 = z * z := by grind
  rw [h]
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hle : z ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hle hle

private theorem int_sq_pos_of_ne_zero (z : Int) (hz : z ≠ 0) : 0 < z ^ 2 := by
  have hnn : 0 ≤ z ^ 2 := int_sq_nonneg z
  have hnz : z ^ 2 ≠ 0 := by
    have h : z ^ 2 = z * z := by grind
    rw [h]
    exact Int.mul_ne_zero hz hz
  omega

theorem mhd_viscous_pos_def (nu eta k2 alpha sigma x y : Int)
    (ha : 0 < nu * k2 + alpha)
    (hdet : sigma ^ 2 < (nu * k2 + alpha) * (eta * k2 + alpha))
    (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < mhdQuad nu eta k2 alpha sigma x y := by
  have hid := mhd_schur_identity nu eta k2 alpha sigma x y
  have hD : 0 < (nu * k2 + alpha) * (eta * k2 + alpha) - sigma ^ 2 := by omega
  have hsq1 : 0 ≤ ((nu * k2 + alpha) * x + sigma * y) ^ 2 := int_sq_nonneg _
  have hsq2 : 0 ≤ ((nu * k2 + alpha) * (eta * k2 + alpha) - sigma ^ 2) * y ^ 2 :=
    Int.mul_nonneg (Int.le_of_lt hD) (int_sq_nonneg y)
  have hprod : 0 < (nu * k2 + alpha) * mhdQuad nu eta k2 alpha sigma x y := by
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        cases hne with
        | inl h => exact h
        | inr h => exact absurd hy h
      have hAx : (nu * k2 + alpha) * x ≠ 0 := Int.mul_ne_zero (Int.ne_of_gt ha) hx
      have hAx2 : 0 < ((nu * k2 + alpha) * x) ^ 2 := int_sq_pos_of_ne_zero _ hAx
      have hsimp : ((nu * k2 + alpha) * x + sigma * y) ^ 2 = ((nu * k2 + alpha) * x) ^ 2 := by
        simp [hy]
      omega
    · have hy2 : 0 < y ^ 2 := int_sq_pos_of_ne_zero y hy
      have hDy2 : 0 < ((nu * k2 + alpha) * (eta * k2 + alpha) - sigma ^ 2) * y ^ 2 :=
        Int.mul_pos hD hy2
      omega
  by_cases hq : mhdQuad nu eta k2 alpha sigma x y ≤ 0
  · have hnp : (nu * k2 + alpha) * mhdQuad nu eta k2 alpha sigma x y ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) hq
    omega
  · omega

theorem mhd_viscous_highk_recovery (nu eta alpha sigma : Int)
    (hnu : 0 < nu) (heta : 0 < eta) (halpha : 0 ≤ alpha) :
    ∃ k0 : Int, 0 ≤ k0 ∧ ∀ k2 : Int, k0 ≤ k2 →
      0 < nu * k2 + alpha ∧ sigma ^ 2 < (nu * k2 + alpha) * (eta * k2 + alpha) := by
  let k0 := sigma ^ 2 + 1
  have hsig : 0 ≤ sigma ^ 2 := int_sq_nonneg sigma
  have hk0_pos : 0 < k0 := by omega
  refine ⟨k0, Int.le_of_lt hk0_pos, ?_⟩
  intro k2 hk2
  have hk2_pos : 0 < k2 := by omega
  have h1 : 1 ≤ nu := by omega
  have h2 : 1 ≤ eta := by omega
  have hnu_k : k2 ≤ nu * k2 := by
    have := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hk2_pos)
    omega
  have heta_k : k2 ≤ eta * k2 := by
    have := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hk2_pos)
    omega
  have hA : k2 ≤ nu * k2 + alpha := by omega
  have hB : k2 ≤ eta * k2 + alpha := by omega
  have hAB : k2 * k2 ≤ (nu * k2 + alpha) * (eta * k2 + alpha) := by
    have hstep1 : k2 * k2 ≤ (nu * k2 + alpha) * k2 :=
      Int.mul_le_mul_of_nonneg_right hA (Int.le_of_lt hk2_pos)
    have hstep2 : (nu * k2 + alpha) * k2 ≤ (nu * k2 + alpha) * (eta * k2 + alpha) :=
      Int.mul_le_mul_of_nonneg_left hB (by omega)
    omega
  have hk2_sq : k2 ≤ k2 * k2 := by
    have hge1 : 1 ≤ k2 := by omega
    have := Int.mul_le_mul_of_nonneg_right hge1 (Int.le_of_lt hk2_pos)
    omega
  exact ⟨by omega, by omega⟩

/-- Evaluates one supplied form (nu = eta = 0, alpha = -1, sigma = 2); not a theorem of ideal MHD. -/
theorem mhd_ideal_indefinite_all_k (k2 : Int) :
    0 < mhdQuad 0 0 k2 (-1) 2 1 1 ∧ mhdQuad 0 0 k2 (-1) 2 1 (-1) < 0 := by
  simp only [mhdQuad]
  grind

def hallSymbol (eta dB k2 alpha : Int) : Int := (eta - dB) * k2 + alpha

theorem mhd_hall_subcritical_coercive (eta dB alpha : Int) (h : dB < eta) (B : Int) :
    ∃ k0 : Int, 0 ≤ k0 ∧ ∀ k2 : Int, k0 ≤ k2 → B < hallSymbol eta dB k2 alpha := by
  let raw := B - alpha + 1
  by_cases hraw : 0 ≤ raw
  · refine ⟨raw, hraw, ?_⟩
    intro k2 hk2
    simp only [hallSymbol]
    have hge1 : 1 ≤ eta - dB := by omega
    have hk0 : 0 ≤ k2 := by omega
    have hmul : 1 * k2 ≤ (eta - dB) * k2 := Int.mul_le_mul_of_nonneg_right hge1 hk0
    omega
  · refine ⟨0, by omega, ?_⟩
    intro k2 hk2
    simp only [hallSymbol]
    have hge1 : 1 ≤ eta - dB := by omega
    have hmul : 1 * k2 ≤ (eta - dB) * k2 := Int.mul_le_mul_of_nonneg_right hge1 hk2
    omega

theorem mhd_hall_supercritical_wall (eta dB alpha : Int) (h : eta < dB) (B : Int) :
    ∃ k0 : Int, 0 ≤ k0 ∧ ∀ k2 : Int, k0 ≤ k2 → hallSymbol eta dB k2 alpha < -B := by
  let raw := B + alpha + 1
  by_cases hraw : 0 ≤ raw
  · refine ⟨raw, hraw, ?_⟩
    intro k2 hk2
    simp only [hallSymbol]
    have hge1 : 1 ≤ dB - eta := by omega
    have hk0 : 0 ≤ k2 := by omega
    have hmul : 1 * k2 ≤ (dB - eta) * k2 := Int.mul_le_mul_of_nonneg_right hge1 hk0
    have hflip : (eta - dB) * k2 = -((dB - eta) * k2) := by grind
    omega
  · refine ⟨0, by omega, ?_⟩
    intro k2 hk2
    simp only [hallSymbol]
    have hge1 : 1 ≤ dB - eta := by omega
    have hmul : 1 * k2 ≤ (dB - eta) * k2 := Int.mul_le_mul_of_nonneg_right hge1 hk2
    have hflip : (eta - dB) * k2 = -((dB - eta) * k2) := by grind
    omega

/-- Viscous MHD parity sector closure: for `eu, eB ∈ {-1, 1}`, advection (`eu^2 = eu`),
    Lorentz (`eB^2 = eu`), and induction (`eu * eB = eB`) all close iff `eu = 1`,
    leaving both magnetic parity sectors `eB = 1` and `eB = -1` invariant. -/
theorem mhd_viscous_both_sectors (eu eB : Int)
    (heu : eu = 1 ∨ eu = -1) (heB : eB = 1 ∨ eB = -1) :
    (eu * eu = eu ∧ eB * eB = eu ∧ eu * eB = eB) ↔ eu = 1 := by
  rcases heu with rfl | rfl <;> rcases heB with rfl | rfl <;> decide

/-- Hall MHD parity lock: adding the Hall term `curl((curl B) x B)` multiplies parity by
    `detR * eB^2`, so full closure with `detR ∈ {-1, 1}` forces `eu = 1` and `eB = detR`. -/
theorem mhd_hall_parity_lock (detR eu eB : Int)
    (hdet : detR = 1 ∨ detR = -1) (heu : eu = 1 ∨ eu = -1) (heB : eB = 1 ∨ eB = -1) :
    (eu * eu = eu ∧ eB * eB = eu ∧ eu * eB = eB ∧ detR * eB * eB = eB) ↔
      (eu = 1 ∧ eB = detR) := by
  rcases hdet with rfl | rfl <;> rcases heu with rfl | rfl <;> rcases heB with rfl | rfl <;> decide

theorem arrowhead_forbids_rank2_wall (a b c p q : Int)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p ^ 2 = a * b) (hq : q ^ 2 = a * c) :
    p * q ≠ 0 := by
  intro h0
  have hsq : (p * q) ^ 2 = 0 := by rw [h0]; decide
  have hexp : (p * q) ^ 2 = p ^ 2 * q ^ 2 := by grind
  rw [hexp, hp, hq] at hsq
  have hab : 0 < a * b := Int.mul_pos ha hb
  have hac : 0 < a * c := Int.mul_pos ha hc
  have hpos : 0 < (a * b) * (a * c) := Int.mul_pos hab hac
  omega

/-! ## Section 4: Tupu quadratic polar grading x = 1 - u^2 and angular Laplacian -/

theorem tupu_polar_factor (u : Int) :
    1 - (1 - u ^ 2) ^ 2 = u ^ 2 * (2 - u ^ 2) := by
  grind

theorem tupu_polar_factor_rat (n d : Int) :
    d ^ 4 - (d ^ 2 - n ^ 2) ^ 2 = n ^ 2 * (2 * d ^ 2 - n ^ 2) := by
  grind

theorem tupu_inner_radicand_ge_one (n d : Int) (hn : 0 ≤ n) (hle : n ≤ d) :
    d ^ 2 ≤ 2 * d ^ 2 - n ^ 2 := by
  have hsq : n ^ 2 ≤ d ^ 2 := by
    have h1 : n * n ≤ d * d := Int.mul_le_mul hle hle hn (by omega)
    have hn2 : n ^ 2 = n * n := by grind
    have hd2 : d ^ 2 = d * d := by grind
    omega
  omega

/-- Exact squared-error identity for degree-3 Tupu approximation Q_3(u) = u*sqrt(2)*(1 - u^2/4). -/
theorem tupu_deg3_sq_gap (u : Int) :
    2 * u ^ 2 * (4 - u ^ 2) ^ 2 - 16 * (u ^ 2 * (2 - u ^ 2)) = 2 * u ^ 6 := by
  grind

/-- Exact squared-error identity for degree-5 Tupu approximation Q_5(u) = u*sqrt(2)*(1 - u^2/4 - u^4/32). -/
theorem tupu_deg5_sq_gap (u : Int) :
    2 * u ^ 2 * (32 - 8 * u ^ 2 - u ^ 4) ^ 2 - 1024 * (u ^ 2 * (2 - u ^ 2)) =
      2 * u ^ 8 * (16 + u ^ 2) := by
  grind

/-- Exact squared-error identity for degree-7 Tupu approximation. -/
theorem tupu_deg7_sq_gap (u : Int) :
    2 * u ^ 2 * (256 - 64 * u ^ 2 - 8 * u ^ 4 - 2 * u ^ 6) ^ 2 - 65536 * (u ^ 2 * (2 - u ^ 2)) =
      2 * u ^ 10 * (320 + 32 * u ^ 2 + 4 * u ^ 4) := by
  grind

private theorem tupu_angular_laplacian_poly (ki m u : Int) :
    4 * (2 * ki ^ 2 * m - ki * (ki + 1) * (m * u ^ 2)) =
      (2 - u ^ 2) * (2 * ki * (2 * ki - 1) * m + 2 * ki * m) -
        2 * u ^ 2 * (2 * ki * m) := by
  have h0 : 4 * (2 * ki ^ 2 - ki * (ki + 1) * u ^ 2) =
      (2 - u ^ 2) * (2 * ki * (2 * ki - 1) + 2 * ki) - 2 * u ^ 2 * (2 * ki) := by
    grind
  have hm := congrArg (· * m) h0
  have hl : (4 * (2 * ki ^ 2 - ki * (ki + 1) * u ^ 2)) * m =
      4 * (2 * ki ^ 2 * m - ki * (ki + 1) * (m * u ^ 2)) := by
    grind
  have hr : ((2 - u ^ 2) * (2 * ki * (2 * ki - 1) + 2 * ki) - 2 * u ^ 2 * (2 * ki)) * m =
      (2 - u ^ 2) * (2 * ki * (2 * ki - 1) * m + 2 * ki * m) - 2 * u ^ 2 * (2 * ki * m) := by
    grind
  rw [← hl, ← hr]
  exact hm

/-- Universal angular Laplacian identity under x = 1 - u^2 on every monomial (1 - x)^k = u^(2k). -/
theorem tupu_angular_laplacian_monomial (k : Nat) (u : Int) :
    let ki : Int := (k : Int)
    4 * (2 * ki ^ 2 * u ^ (2 * k) - ki * (ki + 1) * u ^ (2 * k + 2)) =
      (2 - u ^ 2) * (2 * ki * (2 * ki - 1) * u ^ (2 * k) + 2 * ki * u ^ (2 * k)) -
        2 * u ^ 2 * (2 * ki * u ^ (2 * k)) := by
  intro ki
  have hpow : u ^ (2 * k + 2) = u ^ (2 * k) * u ^ 2 := by
    rw [Int.pow_add]
  rw [hpow]
  exact tupu_angular_laplacian_poly ki (u ^ (2 * k)) u

/-- Exact Legendre P_2(1 - u^2) = 1 - 3 u^2 + (3/2) u^4 eigenvalue -6 under L_u (cleared by factor 8). -/
theorem tupu_legendre_p2_eigenvalue (u : Int) :
    (2 - u ^ 2) * ((-12 + 36 * u ^ 2) + (-12 + 12 * u ^ 2)) -
      2 * u * (-12 * u + 12 * u ^ 3) =
      4 * (-6 * (2 - 6 * u ^ 2 + 3 * u ^ 4)) := by
  grind

/-- Exact Legendre P_3(1 - u^2) = 1 - 6 u^2 + (15/2) u^4 - (5/2) u^6 eigenvalue -12 (cleared by factor 8). -/
theorem tupu_legendre_p3_eigenvalue (u : Int) :
    (2 - u ^ 2) * ((-24 + 180 * u ^ 2 - 150 * u ^ 4) + (-24 + 60 * u ^ 2 - 30 * u ^ 4)) -
      2 * u * (-24 * u + 60 * u ^ 3 - 30 * u ^ 5) =
      4 * (-12 * (2 - 12 * u ^ 2 + 15 * u ^ 4 - 5 * u ^ 6)) := by
  grind

/-- Arithmetic comparison of two supplied rational bounds. Lean does not
    establish the spline-radius or polynomial-remainder bounds themselves.
    The comparison is between a constant interval and a degree-3 polynomial. -/
theorem tupu_polar_h1e4_gain_over_billion :
    (15 * 10 ^ 8 : Int) ^ 2 * 20 < 4999 * (10 ^ 16 : Int) := by decide
