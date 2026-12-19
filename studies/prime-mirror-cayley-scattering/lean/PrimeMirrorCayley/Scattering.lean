/-
Theorems 5 and 6: antiperiodic-vacuum Cayley taming, finite-dimensional
constant-phase reflection with off-critical nonvanishing, and the helicoid
`a → 0` metric limit.

Everything here is finite-dimensional or elementary real analysis. Nothing in
this file concerns the zeros of the Riemann zeta function.
-/
import Mathlib

open Matrix Filter Topology

noncomputable section

namespace PrimeMirrorCayley

/-! ## Theorem 5a: antiperiodic-vacuum Cayley taming -/

/-- Ring form: in any ring, if `u` is a unit with `u = 1 + Z`, then
`(1 - V Z) u⁻¹ = 1 - (V + 1) Z u⁻¹`. Covers matrices and bounded operators alike. -/
theorem T5a_cayley_taming_ring {A : Type*} [Ring A] (V Z : A) (u : Aˣ) (hu : (u : A) = 1 + Z) :
    (1 - V * Z) * ↑u⁻¹ = 1 - (V + 1) * Z * ↑u⁻¹ := by
  have h1 : (1 + Z) * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
  calc (1 - V * Z) * ↑u⁻¹ = ((1 + Z) - (V + 1) * Z) * ↑u⁻¹ := by congr 1; noncomm_ring
    _ = (1 + Z) * ↑u⁻¹ - (V + 1) * Z * ↑u⁻¹ := by rw [sub_mul]
    _ = 1 - (V + 1) * Z * ↑u⁻¹ := by rw [h1]

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix form over any commutative ring, with `I + Z` invertible:
`(I - V Z)(I + Z)⁻¹ = I - (V + I) Z (I + Z)⁻¹`. -/
theorem T5a_cayley_taming {R : Type*} [CommRing R] (V Z : Matrix n n R)
    (h : IsUnit (1 + Z).det) :
    (1 - V * Z) * (1 + Z)⁻¹ = 1 - (V + 1) * Z * (1 + Z)⁻¹ := by
  have h1 : (1 + Z) * (1 + Z)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  calc (1 - V * Z) * (1 + Z)⁻¹ = ((1 + Z) - (V + 1) * Z) * (1 + Z)⁻¹ := by congr 1; noncomm_ring
    _ = (1 + Z) * (1 + Z)⁻¹ - (V + 1) * Z * (1 + Z)⁻¹ := by rw [Matrix.sub_mul]
    _ = 1 - (V + 1) * Z * (1 + Z)⁻¹ := by rw [h1]

/-- At the antiperiodic vacuum `V = -I` the Cayley-loaded operator is exactly `I`. -/
theorem T5a_vacuum {R : Type*} [CommRing R] (Z : Matrix n n R) (h : IsUnit (1 + Z).det) :
    (1 - (-1 : Matrix n n R) * Z) * (1 + Z)⁻¹ = 1 := by
  rw [T5a_cayley_taming _ _ h]; simp

/-- Scalar Cayley/tanh form of the tamed load: `z/(1+z) = (1 - (1-z)/(1+z))/2`. With
`z = p^{-(s-1/2)}` the ratio `(1-z)/(1+z)` is `tanh(((s-1/2)/2) log p)`. -/
theorem T5a_scalar_half_tanh (z : ℂ) (hz : 1 + z ≠ 0) :
    z / (1 + z) = (1 - (1 - z) / (1 + z)) / 2 := by
  field_simp; ring

/-! ## Theorem 5b: constant-phase reflection and off-critical nonvanishing -/

/-- Normalized scattering determinant `D_V(z) = det(I - V Z) / det(I + Z)`, `Z = diag z`. -/
def DV (V : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  (1 - V * diagonal z).det / (1 + diagonal z).det

/-- `D_V(z)` is the determinant of the Cayley-loaded matrix `(I - V Z)(I + Z)⁻¹`. -/
theorem DV_eq_det_cayley (V : Matrix n n ℂ) (z : n → ℂ) :
    DV V z = ((1 - V * diagonal z) * (1 + diagonal z)⁻¹).det := by
  rw [DV, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv]

omit [Fintype n] in
theorem one_add_diagonal (z : n → ℂ) : (1 : Matrix n n ℂ) + diagonal z = diagonal (1 + z) := by
  rw [← diagonal_one, diagonal_add]; rfl

/-- A unitary matrix has `|det(-V)| = 1`. -/
theorem T5b_unit_phase (V : Matrix n n ℂ) (hV : Vᴴ * V = 1) : ‖(-V).det‖ = 1 := by
  have h : star V.det * V.det = 1 := by
    rw [← det_conjTranspose, ← det_mul, hV, det_one]
  have hn : Complex.normSq V.det = 1 := by
    rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self, ← Complex.star_def, h]; simp
  rw [Complex.normSq_eq_norm_sq] at hn
  rw [det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  nlinarith [norm_nonneg V.det]

/-- Exact constant-phase reflection: for unitary `V` and `z` with no zero entry,
`D_V(1/z̄) = det(-V) · conj(D_V(z))`. -/
theorem T5b_reflection (V : Matrix n n ℂ) (hV : Vᴴ * V = 1) (z : n → ℂ) (hz : ∀ k, z k ≠ 0) :
    DV V (fun k => (star (z k))⁻¹) = (-V).det * star (DV V z) := by
  have hVV : V * Vᴴ = 1 := (mul_eq_one_comm_of_card_eq n n ℂ rfl).mp hV
  set W : Matrix n n ℂ := diagonal fun k => (star (z k))⁻¹ with hW
  set Zb : Matrix n n ℂ := diagonal fun k => star (z k) with hZb
  have hZW : Zb * W = 1 := by
    rw [hZb, hW, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    exact mul_inv_cancel₀ (by simpa using hz k)
  have hdetW : W.det ≠ 0 := by
    rw [hW, det_diagonal, Finset.prod_ne_zero_iff]
    intro k _; simpa using hz k
  have k1 : 1 - V * W = (-V) * (1 - Vᴴ * Zb) * W := by
    have : (-V) * (1 - Vᴴ * Zb) * W = -(V * W) + (V * Vᴴ) * (Zb * W) := by noncomm_ring
    rw [this, hVV, hZW]; noncomm_ring
  have k2 : 1 + W = (1 + Zb) * W := by
    rw [Matrix.add_mul, Matrix.one_mul, hZW, add_comm]
  have hZbH : Zb = (diagonal z)ᴴ := by rw [hZb, diagonal_conjTranspose]; rfl
  have k3 : (1 - Vᴴ * Zb).det = star (1 - V * diagonal z).det := by
    have e : 1 - Vᴴ * Zb = (1 - diagonal z * V)ᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hZbH]
    have c : (1 - diagonal z * V).det = (1 - V * diagonal z).det := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← Matrix.neg_mul, ← Matrix.mul_neg]
      exact det_one_add_mul_comm _ _
    rw [e, det_conjTranspose, c]
  have k4 : (1 + Zb).det = star (1 + diagonal z).det := by
    rw [hZbH, ← det_conjTranspose, conjTranspose_add, conjTranspose_one]
  unfold DV
  rw [← hW, k1, k2, det_mul, det_mul, det_mul, k3, k4, star_div₀]
  field_simp

/-- A unitary matrix preserves `Σ |xᵢ|²`. -/
theorem unitary_normSq_sum (V : Matrix n n ℂ) (hV : Vᴴ * V = 1) (x : n → ℂ) :
    ∑ i, Complex.normSq ((V *ᵥ x) i) = ∑ i, Complex.normSq (x i) := by
  have key : star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV, one_mulVec]
  have hs : ∀ y : n → ℂ, ((∑ i, Complex.normSq (y i) : ℝ) : ℂ) = star y ⬝ᵥ y := fun y => by
    rw [Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  exact Complex.ofReal_injective ((hs _).trans (key.trans (hs x).symm))

/-- Kernel argument: `det(I - V Z) ≠ 0` for unitary `V` whenever every `|z_k| < 1`
or every `|z_k| > 1`. A kernel vector `v ≠ 0` would satisfy `‖v‖ = ‖V Z v‖ = ‖Z v‖`. -/
theorem T5b_det_ne_zero (V : Matrix n n ℂ) (hV : Vᴴ * V = 1) (z : n → ℂ)
    (hz : (∀ k, ‖z k‖ < 1) ∨ (∀ k, 1 < ‖z k‖)) : (1 - V * diagonal z).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hfix : v = V *ᵥ (diagonal z *ᵥ v) := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    rw [mulVec_mulVec]; exact hv
  have hbal : ∑ i, Complex.normSq (v i) = ∑ i, Complex.normSq (z i) * Complex.normSq (v i) := by
    conv_lhs => rw [hfix]
    rw [unitary_normSq_sum V hV]
    simp [mulVec_diagonal, Complex.normSq_mul]
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc; simp only [ne_eq, not_exists, not_not] at hc; exact hv0 (funext hc)
  have hpos : 0 < Complex.normSq (v i0) := Complex.normSq_pos.mpr hi0
  rcases hz with hz | hz
  · have hzs : ∀ i, Complex.normSq (z i) < 1 := fun i => by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z i), hz i]
    have : ∑ i, Complex.normSq (z i) * Complex.normSq (v i) < ∑ i, Complex.normSq (v i) :=
      Finset.sum_lt_sum (fun i _ => by nlinarith [hzs i, Complex.normSq_nonneg (v i)])
        ⟨i0, Finset.mem_univ _, by nlinarith [hzs i0]⟩
    linarith
  · have hzs : ∀ i, 1 < Complex.normSq (z i) := fun i => by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z i), hz i]
    have : ∑ i, Complex.normSq (v i) < ∑ i, Complex.normSq (z i) * Complex.normSq (v i) :=
      Finset.sum_lt_sum (fun i _ => by nlinarith [hzs i, Complex.normSq_nonneg (v i)])
        ⟨i0, Finset.mem_univ _, by nlinarith [hzs i0]⟩
    linarith

/-- `det(I + Z) ≠ 0` whenever no `|z_k|` equals `1`. -/
theorem det_one_add_diagonal_ne_zero (z : n → ℂ) (hz : ∀ k, ‖z k‖ ≠ 1) :
    (1 + diagonal z).det ≠ 0 := by
  rw [one_add_diagonal, det_diagonal, Finset.prod_ne_zero_iff]
  intro k _ h
  have : z k = -1 := by simp only [Pi.add_apply, Pi.one_apply] at h; linear_combination h
  exact hz k (by rw [this]; simp)

/-- `D_V(z) ≠ 0` for unitary `V` when every `|z_k| < 1` or every `|z_k| > 1`. -/
theorem T5b_DV_ne_zero (V : Matrix n n ℂ) (hV : Vᴴ * V = 1) (z : n → ℂ)
    (hz : (∀ k, ‖z k‖ < 1) ∨ (∀ k, 1 < ‖z k‖)) : DV V z ≠ 0 := by
  refine div_ne_zero (T5b_det_ne_zero V hV z hz) (det_one_add_diagonal_ne_zero z ?_)
  rcases hz with hz | hz <;> intro k <;> [exact (hz k).ne; exact (hz k).ne']

/-! ### The prime-mirror instance `z_k(s) = p_k^{-(s - 1/2)}` -/

/-- Diagonal delays `z_k(s) = p_k^{-(s-1/2)}` for real `p_k > 0`. -/
def zfun (p : n → ℝ) (s : ℂ) : n → ℂ := fun k => ((p k : ℝ) : ℂ) ^ (-(s - 1 / 2))

omit [Fintype n] [DecidableEq n] in
theorem conj_cpow_ofReal_pos (x : ℝ) (hx : 0 < x) (w : ℂ) :
    star ((x : ℂ) ^ w) = (x : ℂ) ^ (star w) := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm
  show starRingEnd ℂ ((x : ℂ) ^ w) = (x : ℂ) ^ starRingEnd ℂ w
  rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

omit [Fintype n] [DecidableEq n] in
/-- Mirror symmetry of the delays: `z_k(1 - s̄) = (conj z_k(s))⁻¹`. -/
theorem zfun_mirror (p : n → ℝ) (hp : ∀ k, 0 < p k) (s : ℂ) :
    zfun p (1 - star s) = fun k => (star (zfun p s k))⁻¹ := by
  funext k
  simp only [zfun]
  rw [conj_cpow_ofReal_pos _ (hp k), ← Complex.cpow_neg]
  congr 1
  simp only [star_neg, star_sub, star_div₀, star_one, star_ofNat]
  ring

omit [Fintype n] [DecidableEq n] in
theorem norm_zfun (p : n → ℝ) (hp : ∀ k, 0 < p k) (s : ℂ) (k : n) :
    ‖zfun p s k‖ = p k ^ (1 / 2 - s.re) := by
  simp only [zfun]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (hp k)]
  congr 1; simp

omit [Fintype n] [DecidableEq n] in
theorem norm_zfun_lt_one (p : n → ℝ) (hp : ∀ k, 1 < p k) (s : ℂ) (hs : 1 / 2 < s.re) (k : n) :
    ‖zfun p s k‖ < 1 := by
  rw [norm_zfun p (fun k => by linarith [hp k]) s k]
  exact Real.rpow_lt_one_of_one_lt_of_neg (hp k) (by linarith)

omit [Fintype n] [DecidableEq n] in
theorem one_lt_norm_zfun (p : n → ℝ) (hp : ∀ k, 1 < p k) (s : ℂ) (hs : s.re < 1 / 2) (k : n) :
    1 < ‖zfun p s k‖ := by
  rw [norm_zfun p (fun k => by linarith [hp k]) s k]
  exact Real.one_lt_rpow (hp k) (by linarith)

/-- Theorem 5b, prime-mirror form. For unitary `V` and real `p_k > 1`, with
`D_V(s) = det((I - V Z(s))(I + Z(s))⁻¹)` and `Z(s) = diag(p_k^{-(s-1/2)})`:
`D_V(1 - s̄) = det(-V) · conj D_V(s)`, `|det(-V)| = 1`, and `D_V(s) ≠ 0` whenever
`Re s ≠ 1/2`. -/
theorem T5b_prime_mirror (V : Matrix n n ℂ) (hV : Vᴴ * V = 1) (p : n → ℝ)
    (hp : ∀ k, 1 < p k) (s : ℂ) :
    DV V (zfun p (1 - star s)) = (-V).det * star (DV V (zfun p s)) ∧
    ‖(-V).det‖ = 1 ∧
    (s.re ≠ 1 / 2 → DV V (zfun p s) ≠ 0) := by
  have hp0 : ∀ k, 0 < p k := fun k => by linarith [hp k]
  refine ⟨?_, T5b_unit_phase V hV, fun hs => T5b_DV_ne_zero V hV _ ?_⟩
  · rw [zfun_mirror p hp0]
    refine T5b_reflection V hV _ fun k => ?_
    simp only [zfun]
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => (hp0 k).ne' (by exact_mod_cast h.1)
  · rcases lt_or_gt_of_ne hs with h | h
    · exact Or.inr (one_lt_norm_zfun p hp s h)
    · exact Or.inl (norm_zfun_lt_one p hp s h)

end Matrices

/-! ## Theorem 6: helicoid `a → 0` warped-metric limit -/

theorem T6_helicoid_identity (r a : ℝ) (hr : 0 < r) :
    √(r ^ 2 + a ^ 2) - r = a ^ 2 / (√(r ^ 2 + a ^ 2) + r) := by
  have hs : 0 < √(r ^ 2 + a ^ 2) + r := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ r ^ 2 + a ^ 2 by positivity)
  rw [eq_div_iff hs.ne']
  linear_combination hsq

theorem T6_helicoid_bounds (r a : ℝ) (hr : 0 < r) :
    0 ≤ √(r ^ 2 + a ^ 2) - r ∧ √(r ^ 2 + a ^ 2) - r ≤ a ^ 2 / (2 * r) := by
  have hle : r ≤ √(r ^ 2 + a ^ 2) := by
    calc r = √(r ^ 2) := (Real.sqrt_sq hr.le).symm
      _ ≤ √(r ^ 2 + a ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  refine ⟨by linarith, ?_⟩
  rw [T6_helicoid_identity r a hr]
  exact div_le_div_of_nonneg_left (sq_nonneg a) (by linarith) (by linarith)

theorem T6_helicoid_limit (r : ℝ) (hr : 0 < r) :
    Tendsto (fun a : ℝ => √(r ^ 2 + a ^ 2)) (𝓝 0) (𝓝 r) := by
  have hc : Continuous fun a : ℝ => √(r ^ 2 + a ^ 2) := by fun_prop
  simpa [Real.sqrt_sq hr.le] using hc.tendsto 0

/-- Line-element recovery: `√(r² + a²) dθ → r dθ` as `a → 0⁺`, with the explicit rate
`|√(r² + a²) dθ - r dθ| ≤ a² |dθ| / (2r)`. -/
theorem T6_helicoid_line_element (r dθ : ℝ) (hr : 0 < r) :
    Tendsto (fun a : ℝ => √(r ^ 2 + a ^ 2) * dθ) (𝓝[>] 0) (𝓝 (r * dθ)) ∧
    ∀ a : ℝ, |√(r ^ 2 + a ^ 2) * dθ - r * dθ| ≤ a ^ 2 / (2 * r) * |dθ| := by
  refine ⟨((T6_helicoid_limit r hr).mono_left nhdsWithin_le_nhds).mul_const dθ, fun a => ?_⟩
  obtain ⟨h0, h1⟩ := T6_helicoid_bounds r a hr
  rw [← sub_mul, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg dθ)

end PrimeMirrorCayley
