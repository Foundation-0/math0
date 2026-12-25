import LaplacianPrecession.Symbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.TFAE

/-!
# Rotational isotropy selects the `4 : 1` nine-point Laplacian

`rot θ` is the planar rotation. The degree-two part of `symbol wo wd` is always rotation invariant.
The degree-four part is rotation invariant iff `wo = 4 wd`; the degree-six part is then not, unless
the stencil is zero.
-/

namespace LaplacianPrecession

open Complex (I)

/-- Rotation of the frequency plane. -/
noncomputable def rot (θ : ℝ) (ξ : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * ξ.1 - Real.sin θ * ξ.2, Real.sin θ * ξ.1 + Real.cos θ * ξ.2)

theorem rot_normSq (θ : ℝ) (ξ : ℝ × ℝ) :
    (rot θ ξ).1 ^ 2 + (rot θ ξ).2 ^ 2 = ξ.1 ^ 2 + ξ.2 ^ 2 := by
  simp only [rot]
  linear_combination (ξ.1 ^ 2 + ξ.2 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem rot_quarter (t : ℝ) :
    rot (Real.pi / 4) (t, 0) = (Real.sqrt 2 / 2 * t, Real.sqrt 2 / 2 * t) := by
  simp [rot]

theorem p2_rot (wo wd θ : ℝ) (ξ : ℝ × ℝ) : p2 wo wd (rot θ ξ) = p2 wo wd ξ := by
  rw [p2, rot_normSq, p2]

/-- The degree-two part is `-|ξ|²` iff `wo + 2 wd = 1`. -/
theorem p2_normalized_iff (wo wd : ℝ) :
    (∀ ξ, p2 wo wd ξ = -(ξ.1 ^ 2 + ξ.2 ^ 2)) ↔ wo + 2 * wd = 1 := by
  constructor
  · intro h
    have := h (1, 0)
    simp only [p2] at this
    linarith
  · intro h ξ
    rw [p2, h]; ring

private theorem sqrt_four : (Real.sqrt 2 / 2) ^ 4 = 1 / 4 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (Real.sqrt 2 / 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 / 16 := by ring
    _ = 1 / 4 := by rw [h]; norm_num

private theorem sqrt_six : (Real.sqrt 2 / 2) ^ 6 = 1 / 8 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (Real.sqrt 2 / 2) ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 / 64 := by ring
    _ = 1 / 8 := by rw [h]; norm_num

/-- What a `45°` turn does to the degree-four part on the axis. -/
theorem p4_rot_quarter (wo wd t : ℝ) :
    p4 wo wd (rot (Real.pi / 4) (t, 0)) - p4 wo wd (t, 0) = (4 * wd - wo) / 24 * t ^ 4 := by
  rw [rot_quarter]
  simp only [p4]
  linear_combination ((wo + 2 * wd) / 6 * t ^ 4 + wd * t ^ 4) * sqrt_four

theorem p6_rot_quarter (wo wd t : ℝ) :
    p6 wo wd (rot (Real.pi / 4) (t, 0)) - p6 wo wd (t, 0) =
      ((wo + 2 * wd) / 480 - wd / 48) * t ^ 6 := by
  rw [rot_quarter]
  simp only [p6]
  linear_combination (-(wo + 2 * wd) / 180 * t ^ 6 - wd / 6 * t ^ 6) * sqrt_six

/-- A term `a tⁿ` bounded by `K tⁿ⁺²` near `0` vanishes. -/
theorem eq_zero_of_bound {a K : ℝ} (n : ℕ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → |a * t ^ n| ≤ K * t ^ (n + 2)) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.2 ha
  have h' : ∀ t : ℝ, 0 < t → t ≤ 1 → |a| ≤ K * t ^ 2 := by
    intro t ht ht1
    have := h t ht ht1
    rw [abs_mul, abs_of_pos (pow_pos ht n), pow_add] at this
    refine le_of_mul_le_mul_right ?_ (pow_pos ht n)
    linarith
  have hK : |a| ≤ K := by simpa using h' 1 one_pos le_rfl
  have hK0 : 0 < K := hpos.trans_le hK
  have hq : 0 < |a| / (2 * K) := by positivity
  have h1 := h' (Real.sqrt (|a| / (2 * K))) (Real.sqrt_pos.2 hq) (by
    refine Real.sqrt_le_one.2 ((div_le_one (by positivity)).2 ?_)
    linarith)
  rw [Real.sq_sqrt hq.le] at h1
  have : K * (|a| / (2 * K)) = |a| / 2 := by field_simp
  linarith

section TFAE

open MvPolynomial in
/-- **The `4 : 1` ratio.** For the zero-sum invariant stencil with weights `(wo, wd)` the following
are equivalent:

1. `wo = 4 wd`;
2. `wd = (wo + 2 wd) / 6`;
3. the degree-four part of the polynomial symbol is a multiple of `(X² + Y²)²`;
4. the same for the function `p4`;
5. `p4` is invariant under every rotation;
6. the symbol itself is rotation invariant up to `O(|ξ|⁶)`, uniformly in the angle and on all of `ℝ²`;
7. the symbol is invariant up to `O(|ξ|⁶)` under the single `45°` rotation, near `ξ = 0`. -/
theorem nine_point_unique_fourth_order_isotropy (wo wd : ℝ) : List.TFAE [
    wo = 4 * wd,
    wd = (wo + 2 * wd) / 6,
    ∃ κ : ℝ, homogeneousComponent 4 (symbolPoly wo wd) = C κ * (X 0 ^ 2 + X 1 ^ 2) ^ 2,
    ∃ κ : ℝ, ∀ ξ : ℝ × ℝ, p4 wo wd ξ = κ * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2,
    ∀ (θ : ℝ) (ξ : ℝ × ℝ), p4 wo wd (rot θ ξ) = p4 wo wd ξ,
    ∃ K : ℝ, ∀ (θ : ℝ) (ξ : ℝ × ℝ),
      |symbol wo wd (rot θ ξ) - symbol wo wd ξ| ≤ K * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 3,
    ∃ K : ℝ, ∀ ξ : ℝ × ℝ, ξ.1 ^ 2 + ξ.2 ^ 2 ≤ 1 →
      |symbol wo wd (rot (Real.pi / 4) ξ) - symbol wo wd ξ| ≤ K * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 3] := by
  tfae_have 1 ↔ 2 := by constructor <;> intro h <;> linarith
  tfae_have 1 → 3 := by
    rintro rfl
    refine ⟨wd / 2, ?_⟩
    rw [homogeneousComponent_symbolPoly _ _ 4 (by norm_num)]
    refine MvPolynomial.funext fun v => ?_
    simp [P4]
    ring
  tfae_have 3 → 4 := by
    rintro ⟨κ, h⟩
    refine ⟨κ, fun ξ => ?_⟩
    rw [homogeneousComponent_symbolPoly _ _ 4 (by norm_num)] at h
    have := congrArg (eval ![ξ.1, ξ.2]) h
    simpa [eval_P4] using this
  tfae_have 4 → 5 := by
    rintro ⟨κ, h⟩ θ ξ
    rw [h (rot θ ξ), h ξ, rot_normSq]
  tfae_have 5 → 6 := by
    intro h
    refine ⟨2 * ((|wo| + 8 * |wd|) / 360), fun θ ξ => ?_⟩
    have a := symbol_taylor_four wo wd (rot θ ξ)
    have b := symbol_taylor_four wo wd ξ
    rw [p2_rot, h, rot_normSq] at a
    rw [abs_le] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  tfae_have 6 → 7 := fun ⟨K, h⟩ => ⟨K, fun ξ _ => h _ ξ⟩
  tfae_have 7 → 1 := by
    rintro ⟨K, h⟩
    have : (4 * wd - wo) / 24 = 0 := by
      refine eq_zero_of_bound (K := K + 2 * ((|wo| + 8 * |wd|) / 360)) 4 fun t ht ht1 => ?_
      have hsq : ((t, (0 : ℝ)).1 ^ 2 + (t, (0 : ℝ)).2 ^ 2) = t ^ 2 := by simp
      have c := h (t, 0) (by rw [hsq]; exact pow_le_one₀ ht.le ht1)
      have a := symbol_taylor_four wo wd (rot (Real.pi / 4) (t, 0))
      have b := symbol_taylor_four wo wd (t, 0)
      rw [p2_rot, rot_normSq] at a
      rw [hsq] at a b c
      rw [← p4_rot_quarter]
      rw [abs_le] at a b c ⊢
      constructor <;> ring_nf at a b c ⊢ <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
    linarith
  tfae_finish

end TFAE

/-- **The weights.** Isotropy at degree four and the normalisation `wo + 2 wd = 1` hold together
exactly for `wo = 2/3`, `wd = 1/6`; the centre weight is then `-10/3`. -/
theorem nine_point_weights (wo wd : ℝ) :
    ((∀ θ ξ, p4 wo wd (rot θ ξ) = p4 wo wd ξ) ∧ ∀ ξ, p2 wo wd ξ = -(ξ.1 ^ 2 + ξ.2 ^ 2)) ↔
      wo = 2 / 3 ∧ wd = 1 / 6 ∧ -4 * wo - 4 * wd = -10 / 3 := by
  have h51 : (∀ θ ξ, p4 wo wd (rot θ ξ) = p4 wo wd ξ) ↔ wo = 4 * wd :=
    (nine_point_unique_fourth_order_isotropy wo wd).out 5 1
  rw [h51, p2_normalized_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, -⟩
    constructor <;> linarith

/-- The classical nine-point Laplacian. -/
noncomputable def ninePoint : Stencil := lap (2 / 3) (1 / 6)

/-- `ninePoint = (1/6) [1 4 1; 4 -20 4; 1 4 1]`. -/
theorem ninePoint_eq : ninePoint = (1 / 6 : ℝ) • stencil (-20) 4 1 := by
  funext d
  simp only [ninePoint, lap, stencil, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- **Expansion of the nine-point symbol**: `-|ξ|² + |ξ|⁴/12 + O(|ξ|⁶)`. The leading error is
isotropic, but it is still of relative order two. -/
theorem ninePoint_expansion (ξ : ℝ × ℝ) :
    |symbol (2 / 3) (1 / 6) ξ -
        (-(ξ.1 ^ 2 + ξ.2 ^ 2) + (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 / 12)| ≤
      (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 3 / 180 := by
  have h := symbol_taylor_four (2 / 3) (1 / 6) ξ
  rw [show |(2 / 3 : ℝ)| = 2 / 3 from abs_of_pos (by norm_num),
    show |(1 / 6 : ℝ)| = 1 / 6 from abs_of_pos (by norm_num)] at h
  have e : p2 (2 / 3) (1 / 6) ξ + p4 (2 / 3) (1 / 6) ξ =
      -(ξ.1 ^ 2 + ξ.2 ^ 2) + (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 / 12 := by
    simp only [p2, p4]; ring
  rw [e] at h
  linarith

/-- **The five-point stencil is not isotropic at degree four.** On the unit circle its degree-four
part is `1/12` on the axis, `1/24` after a `45°` turn, and `337/7500` at the rational point
`(3/5, 4/5)`; and the symbol is not rotation invariant up to `O(|ξ|⁶)`. -/
theorem five_point_not_isotropic :
    p4 1 0 (1, 0) = 1 / 12 ∧ p4 1 0 (rot (Real.pi / 4) (1, 0)) = 1 / 24 ∧
    p4 1 0 (3 / 5, 4 / 5) = 337 / 7500 ∧
    (¬ ∀ θ ξ, p4 1 0 (rot θ ξ) = p4 1 0 ξ) ∧
    ¬ ∃ K : ℝ, ∀ (θ : ℝ) (ξ : ℝ × ℝ),
      |symbol 1 0 (rot θ ξ) - symbol 1 0 ξ| ≤ K * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 3 := by
  have h := nine_point_unique_fourth_order_isotropy 1 0
  have ne : ¬ (1 : ℝ) = 4 * 0 := by norm_num
  have h1 : p4 1 0 (1, 0) = 1 / 12 := by norm_num [p4]
  refine ⟨h1, ?_, by norm_num [p4], fun h5 => ne ((h.out 5 1).1 h5), fun h6 => ne ((h.out 6 1).1 h6)⟩
  have := p4_rot_quarter 1 0 1
  rw [h1] at this
  linarith

/-- **Isotropy cannot be extended through degree six.** If the symbol of an invariant zero-sum
stencil is rotation invariant up to `O(|ξ|⁸)` near `0`, the stencil is zero. (Weights `8 : 1` make the
degree-six part alone isotropic, but not the degree-four part.) -/
theorem no_sixth_order_isotropy (wo wd : ℝ) :
    (∃ K : ℝ, ∀ (θ : ℝ) (ξ : ℝ × ℝ), ξ.1 ^ 2 + ξ.2 ^ 2 ≤ 1 →
      |symbol wo wd (rot θ ξ) - symbol wo wd ξ| ≤ K * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 4) ↔
    wo = 0 ∧ wd = 0 := by
  constructor
  · rintro ⟨K, h⟩
    have h4 : wo = 4 * wd := by
      have h71 : (∃ K : ℝ, ∀ ξ : ℝ × ℝ, ξ.1 ^ 2 + ξ.2 ^ 2 ≤ 1 →
          |symbol wo wd (rot (Real.pi / 4) ξ) - symbol wo wd ξ| ≤
            K * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 3) ↔ wo = 4 * wd :=
        (nine_point_unique_fourth_order_isotropy wo wd).out 7 1
      refine h71.1 ⟨|K|, fun ξ hξ => ?_⟩
      have hn : 0 ≤ ξ.1 ^ 2 + ξ.2 ^ 2 := by positivity
      calc _ ≤ K * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 4 := h _ ξ hξ
        _ ≤ |K| * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 4 := by gcongr; exact le_abs_self K
        _ ≤ |K| * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hn hξ (by norm_num)) (abs_nonneg K)
    have h6 : (wo + 2 * wd) / 480 - wd / 48 = 0 := by
      refine eq_zero_of_bound (K := K + 2 * ((|wo| + 16 * |wd|) / 20160)) 6 fun t ht ht1 => ?_
      have hsq : ((t, (0 : ℝ)).1 ^ 2 + (t, (0 : ℝ)).2 ^ 2) = t ^ 2 := by simp
      have c := h (Real.pi / 4) (t, 0) (by rw [hsq]; exact pow_le_one₀ ht.le ht1)
      have a := symbol_taylor_six wo wd (rot (Real.pi / 4) (t, 0))
      have b := symbol_taylor_six wo wd (t, 0)
      have h5 := ((nine_point_unique_fourth_order_isotropy wo wd).out 1 5).1 h4
      rw [p2_rot, h5, rot_normSq] at a
      rw [hsq] at a b c
      rw [← p6_rot_quarter]
      rw [abs_le] at a b c ⊢
      constructor <;> ring_nf at a b c ⊢ <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, fun θ ξ _ => by simp [symbol]⟩

/-! ### Without assuming `D₄` symmetry -/

/-- The `k`-th directional moment `∑ d, W d (ξ · d)ᵏ` of a weight table. -/
noncomputable def moment (W : Stencil) (k : ℕ) (ξ : ℝ × ℝ) : ℝ :=
  ∑ d, W d * (ξ.1 * (offset ℝ d).1 + ξ.2 * (offset ℝ d).2) ^ k

/-- The degree-`k` part of the symbol of any weight table is `iᵏ/k!` times its `k`-th moment. -/
theorem fullSymbol_hasSum (W : Stencil) (ξ : ℝ × ℝ) :
    HasSum (fun k : ℕ => I ^ k / (k.factorial : ℂ) * (moment W k ξ : ℂ)) (fullSymbol W ξ) := by
  have h : ∀ d : Pos, HasSum (fun k : ℕ => I ^ k / (k.factorial : ℂ) *
      ((W d * (ξ.1 * (offset ℝ d).1 + ξ.2 * (offset ℝ d).2) ^ k : ℝ) : ℂ))
      ((W d : ℂ) * planeWave ξ (offset ℤ d)) := by
    intro d
    have := (NormedSpace.expSeries_div_hasSum_exp
      (((ξ.1 * (offset ℤ d).1 + ξ.2 * (offset ℤ d).2 : ℝ) : ℂ) * I)).mul_left (W d : ℂ)
    rw [← Complex.exp_eq_exp_ℂ] at this
    refine this.congr_fun fun k => ?_
    simp only [offset]
    rw [mul_pow]
    push_cast
    ring
  have := hasSum_sum (s := Finset.univ) fun d _ => h d
  refine this.congr_fun fun k => ?_
  simp only [moment, Complex.ofReal_sum, Finset.mul_sum]

theorem moment_nine (c w : ℝ) (ξ : ℝ × ℝ) :
    moment (stencil c (4 * w) w) 0 ξ = c + 20 * w ∧
    moment (stencil c (4 * w) w) 1 ξ = 0 ∧
    moment (stencil c (4 * w) w) 2 ξ = 12 * w * (ξ.1 ^ 2 + ξ.2 ^ 2) ∧
    moment (stencil c (4 * w) w) 3 ξ = 0 ∧
    moment (stencil c (4 * w) w) 4 ξ = 12 * w * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [moment, stencil, offset, Fintype.sum_prod_type, Fin.sum_univ_three] <;> ring

/-- **Isotropy through degree four forces the `4 : 1` pattern**, with no symmetry assumed: a `3 × 3`
weight table has rotation-invariant symbol parts in degrees `0` to `4` iff its edge weights all equal
four times its corner weights, which are all equal. -/
theorem isotropic_through_four_iff (W : Stencil) :
    (∀ k ≤ 4, ∀ θ ξ, moment W k (rot θ ξ) = moment W k ξ) ↔
      ∃ c w : ℝ, W = stencil c (4 * w) w := by
  constructor
  · intro h
    have r1 : ∀ x y : ℝ, rot Real.pi (x, y) = (-x, -y) := by intro x y; simp [rot]
    have r2 : ∀ x y : ℝ, rot (Real.pi / 2) (x, y) = (-y, x) := by intro x y; simp [rot]
    have a1 := h 1 (by norm_num) Real.pi (1, 0)
    have a2 := h 1 (by norm_num) Real.pi (0, 1)
    have a3 := h 3 (by norm_num) Real.pi (1, 1)
    have a4 := h 3 (by norm_num) Real.pi (1, -1)
    have a5 := h 2 (by norm_num) (Real.pi / 2) (1, 0)
    have a6 := h 2 (by norm_num) (Real.pi / 2) (1, 1)
    have a7 := h 4 (by norm_num) (Real.pi / 4) (1, 0)
    rw [r1] at a1 a2 a3 a4
    rw [r2] at a5 a6
    rw [rot_quarter] at a7
    have e : ∀ x y : ℝ, (Real.sqrt 2 / 2 * 1 * x + Real.sqrt 2 / 2 * 1 * y) ^ 4 =
        1 / 4 * (x + y) ^ 4 := by
      intro x y
      linear_combination (x + y) ^ 4 * sqrt_four
    simp only [moment, e] at a7
    simp [moment, offset, Fintype.sum_prod_type, Fin.sum_univ_three] at a1 a2 a3 a4 a5 a6 a7
    ring_nf at a1 a2 a3 a4 a5 a6 a7
    refine ⟨W (1, 1), W (0, 0), (stencil_eq _ _ _ W).2 ⟨rfl, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩⟩ <;>
      linarith
  · rintro ⟨c, w, rfl⟩ k hk θ ξ
    obtain ⟨m0, m1, m2, m3, m4⟩ := moment_nine c w ξ
    obtain ⟨n0, n1, n2, n3, n4⟩ := moment_nine c w (rot θ ξ)
    rw [rot_normSq] at n2 n4
    interval_cases k <;> simp only [*]

/-- **Uniqueness of the nine-point Laplacian among all `3 × 3` weight tables.** It is the only one
that kills constants, has second moment `2 |ξ|²` (degree-two symbol `-|ξ|²`) and is isotropic through
degree four. Its `D₄` symmetry is a consequence, not an assumption. -/
theorem nine_point_unique (W : Stencil) :
    (∑ d, W d = 0 ∧ (∀ ξ, moment W 2 ξ = 2 * (ξ.1 ^ 2 + ξ.2 ^ 2)) ∧
      ∀ k ≤ 4, ∀ θ ξ, moment W k (rot θ ξ) = moment W k ξ) ↔ W = ninePoint := by
  rw [isotropic_through_four_iff]
  constructor
  · rintro ⟨h0, h2, c, w, rfl⟩
    have := h2 (1, 0)
    rw [(moment_nine c w (1, 0)).2.2.1] at this
    rw [sum_stencil] at h0
    have hw : w = 1 / 6 := by linarith
    have hc : c = -4 * (2 / 3) - 4 * (1 / 6) := by linarith
    rw [ninePoint, lap, hc, hw]
    norm_num
  · rintro rfl
    have e : ninePoint = stencil (-10 / 3) (4 * (1 / 6)) (1 / 6) := by
      rw [ninePoint, lap]; norm_num
    refine ⟨(lap_mem _ _).2, fun ξ => ?_, _, _, e⟩
    rw [e, (moment_nine _ _ ξ).2.2.1]
    ring

end LaplacianPrecession
