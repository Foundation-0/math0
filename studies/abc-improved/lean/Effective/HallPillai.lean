import Theorems.Abc
import Theorems.Bridge.Radical

/-! Explicit positive-integer power gaps from the cached theorem `Theorems.abc_explicit`. -/

open UniqueFactorizationMonoid
namespace HallPillai

noncomputable def D (n : ℕ) : ℝ := 2 ^ 2 ^ (12 * n + 89)
noncomputable def r (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
noncomputable def C (n : ℕ) : ℝ := Real.exp (D n / r n)

private theorem r_pos (n : ℕ) : 0 < r n := by unfold r; positivity
private theorem r_inv_le_one (n : ℕ) : (r n)⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  unfold r
  linarith [show 0 ≤ 1 / ((n : ℝ) + 1) by positivity]

/-- Take the r-th root of the explicit primitive abc inequality. -/
private theorem primitive_root (n : ℕ) {u v k R : ℕ}
    (hv : 0 < v) (hk : 0 < k) (hc : v.Coprime k) (he : v + k = u)
    (hR : radical (v * k * u) ≤ R) :
    (u : ℝ) ^ (r n)⁻¹ ≤ C n * R := by
  have hr := r_pos n
  have hb : (u : ℝ) ≤ Real.exp (D n) * (R : ℝ) ^ r n := by
    refine (Theorems.abc_explicit n hv hk hc he).trans ?_
    unfold D r
    gcongr
  have h := Real.rpow_le_rpow (show 0 ≤ (u : ℝ) by positivity) hb (inv_nonneg.mpr hr.le)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
    ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hr.ne', Real.rpow_one] at h
  simpa [C, div_eq_mul_inv] using h

/-- The radical of a reduced triple is supported on the two bases, coefficients and gap. -/
private theorem primitive_radical_bound {A B a b p q u v k : ℕ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hu : u ∣ A * a ^ p) (hv : v ∣ B * b ^ q) :
    radical (v * k * u) ≤ A * B * a * b * k := by
  have hd : v * k * u ∣ (A * B * k * a ^ p) * b ^ q := by
    have h := mul_dvd_mul (mul_dvd_mul hv (dvd_refl k)) hu
    convert h using 1
    ring
  calc radical (v * k * u) ≤ radical ((A * B * k * a ^ p) * b ^ q) :=
        Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical hd (by positivity))
    _ ≤ radical (A * B * k * a ^ p) * b :=
        Theorems.Bridge.radical_mul_pow_le _ hb.ne' _
    _ ≤ (radical (A * B * k) * a) * b := by
        gcongr
        exact Theorems.Bridge.radical_mul_pow_le _ ha.ne' _
    _ ≤ A * B * a * b * k := by
        have h := Nat.radical_le_self_iff.mpr (show A * B * k ≠ 0 by positivity)
        calc radical (A * B * k) * a * b ≤ A * B * k * a * b := by gcongr
          _ = A * B * a * b * k := by ring

/-- Coprime power-gap root bound, with the larger power on the left. -/
theorem coprime_power_gap_root (n : ℕ) {A B a b p q k : ℕ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (he : B * b ^ q + k = A * a ^ p)
    (hc : (B * b ^ q).Coprime k) :
    ((A * a ^ p : ℕ) : ℝ) ^ (r n)⁻¹ ≤ C n * (A * B * a * b * k : ℕ) := by
  exact primitive_root n (by positivity) hk hc he
    (primitive_radical_bound hA hB ha hb hk (dvd_refl _) (dvd_refl _))

/-- Remove the entire common divisor before applying abc and taking its r-th root. -/
theorem power_gap_root (n : ℕ) {A B a b p q k : ℕ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (he : B * b ^ q + k = A * a ^ p) :
    ((A * a ^ p : ℕ) : ℝ) ^ (r n)⁻¹ ≤ C n * (A * B * a * b * k : ℕ) := by
  by_cases hc : (B * b ^ q).Coprime k
  · exact coprime_power_gap_root n hA hB ha hb hk he hc
  obtain ⟨g, v, t, hg, hcop, hv, ht⟩ :=
    Nat.exists_coprime' (m := B * b ^ q) (n := k) (by positivity)
  have hvpos : 0 < v := by
    have h : 0 < v * g := hv ▸ (by positivity : 0 < B * b ^ q)
    exact Nat.pos_of_mul_pos_right h
  have htpos : 0 < t := by
    have h : 0 < t * g := ht ▸ hk
    exact Nat.pos_of_mul_pos_right h
  have hu : A * a ^ p = (v + t) * g := by rw [← he, hv, ht, add_mul]
  have hroot : ((v + t : ℕ) : ℝ) ^ (r n)⁻¹ ≤ C n * (A * B * a * b * t : ℕ) :=
    primitive_root n hvpos htpos hcop rfl
      (primitive_radical_bound hA hB ha hb htpos ⟨g, hu⟩ ⟨g, hv⟩)
  have hgroot : (g : ℝ) ^ (r n)⁻¹ ≤ g :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast hg) (r_inv_le_one n)
  calc ((A * a ^ p : ℕ) : ℝ) ^ (r n)⁻¹
      = ((v + t : ℕ) : ℝ) ^ (r n)⁻¹ * (g : ℝ) ^ (r n)⁻¹ := by
          rw [hu, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ (C n * (A * B * a * b * t : ℕ)) * g := by
          gcongr
          unfold C
          positivity
    _ = C n * (A * B * a * b * k : ℕ) := by rw [ht]; push_cast; ring

private theorem base_le_height_root {A a p M : ℕ} (hA : 0 < A)
    (hp : 0 < p) (h : A * a ^ p ≤ M) :
    (a : ℝ) ≤ (M : ℝ) ^ (p : ℝ)⁻¹ := by
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity)).2
  rw [Real.rpow_natCast]
  exact_mod_cast (show a ^ p ≤ M from (by
    calc a ^ p = 1 * a ^ p := by simp
      _ ≤ A * a ^ p := by gcongr; omega
      _ ≤ M := h))

/-- Coefficient-sensitive gap bound for all positive unequal powers, in either order. -/
theorem weighted_power_gap (n : ℕ) {A B a b p q : ℕ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hne : A * a ^ p ≠ B * b ^ q) :
    ((max (A * a ^ p) (B * b ^ q) : ℕ) : ℝ) ^
        ((r n)⁻¹ - ((p : ℝ)⁻¹ + (q : ℝ)⁻¹)) ≤
      C n * A * B * |(A : ℝ) * (a : ℝ) ^ p - (B : ℝ) * (b : ℝ) ^ q| := by
  set U := A * a ^ p with hU
  set V := B * b ^ q with hV
  set M := max U V
  have hm : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < M from (show 0 < U by rw [hU]; positivity).trans_le (le_max_left _ _))
  have hbasea := base_le_height_root hA hp (show A * a ^ p ≤ M from le_max_left _ _)
  have hbaseb := base_le_height_root hB hq (show B * b ^ q ≤ M from le_max_right _ _)
  have hroot : (M : ℝ) ^ (r n)⁻¹ ≤ C n * A * B * a * b * |(U : ℝ) - V| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he : A * a ^ p + (V - U) = B * b ^ q := by omega
      have h := power_gap_root n hB hA hb ha (show 0 < V - U by omega) he
      rw [show M = V from max_eq_right hlt.le]
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hlt.le))]
      push_cast at h
      rw [Nat.cast_sub hlt.le] at h
      convert h using 1 <;> simp only [hU, hV, Nat.cast_mul, Nat.cast_pow] <;> ring
    · have he : B * b ^ q + (U - V) = A * a ^ p := by omega
      have h := power_gap_root n hA hB ha hb (show 0 < U - V by omega) he
      rw [show M = U from max_eq_left hgt.le]
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hgt.le))]
      push_cast at h
      rw [Nat.cast_sub hgt.le] at h
      convert h using 1 <;> simp only [hU, hV, Nat.cast_mul, Nat.cast_pow] <;> ring
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← hU, ← hV]
  apply le_of_mul_le_mul_right (a := (M : ℝ) ^ ((p : ℝ)⁻¹ + (q : ℝ)⁻¹)) _ (by positivity)
  calc (M : ℝ) ^ ((r n)⁻¹ - ((p : ℝ)⁻¹ + (q : ℝ)⁻¹)) *
        (M : ℝ) ^ ((p : ℝ)⁻¹ + (q : ℝ)⁻¹) = (M : ℝ) ^ (r n)⁻¹ := by
          rw [← Real.rpow_add hm, sub_add_cancel]
    _ ≤ C n * A * B * a * b * |(U : ℝ) - V| := hroot
    _ ≤ C n * A * B * |(U : ℝ) - V| * (M : ℝ) ^ ((p : ℝ)⁻¹ + (q : ℝ)⁻¹) := by
          rw [Real.rpow_add hm]
          calc C n * A * B * a * b * |(U : ℝ) - V|
              = C n * A * B * |(U : ℝ) - V| * ((a : ℝ) * b) := by ring
            _ ≤ _ := by
              gcongr
              unfold C
              positivity

/-- Effective Hall bound at the exact height exponent. -/
theorem effective_hall_explicit (n : ℕ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hne : x ^ 3 ≠ y ^ 2) :
    Real.exp (-D n / r n) *
      ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) ^ ((r n)⁻¹ - 5 / 6) ≤
        |(x : ℝ) ^ 3 - (y : ℝ) ^ 2| := by
  have h := weighted_power_gap n (A := 1) (B := 1) (p := 3) (q := 2)
    one_pos one_pos hx hy (by decide) (by decide) (by simpa using hne)
  norm_num at h
  have hC : 0 < C n := by unfold C; positivity
  rw [neg_div, Real.exp_neg, ← C]
  apply (inv_mul_le_iff₀ hC).2
  simpa [show (3 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 5 / 6 by norm_num, mul_comm] using h

private theorem hall_exponent (n : ℕ) :
    3 * ((r n)⁻¹ - 5 / 6) = 1 / 2 - 3 / ((n : ℝ) + 2) := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold r
  field_simp
  ring

/-- Effective Hall in terms of the cube base, valid at every natural parameter. -/
theorem hall_explicit_x (n : ℕ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hne : x ^ 3 ≠ y ^ 2) :
    Real.exp (-D n / r n) * (x : ℝ) ^ (1 / 2 - 3 / ((n : ℝ) + 2)) ≤
        |(x : ℝ) ^ 3 - (y : ℝ) ^ 2| := by
  by_cases h : 0 ≤ (r n)⁻¹ - 5 / 6
  · refine le_trans ?_ (effective_hall_explicit n hx hy hne)
    gcongr
    rw [← hall_exponent, Real.rpow_mul (by positivity), Real.rpow_ofNat]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast le_max_left (x ^ 3) (y ^ 2)) h
  · have hexp : 1 / 2 - 3 / ((n : ℝ) + 2) ≤ 0 := by
      rw [← hall_exponent]; linarith
    have hpow : (x : ℝ) ^ (1 / 2 - 3 / ((n : ℝ) + 2)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (x : ℝ) by exact_mod_cast hx) hexp
    have hconst : Real.exp (-D n / r n) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hD : 0 ≤ D n := by unfold D; exact pow_nonneg (by norm_num) _
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) (r_pos n).le
    have hgap : (1 : ℤ) ≤ |(x : ℤ) ^ 3 - (y : ℤ) ^ 2| := by
      apply Int.one_le_abs
      exact sub_ne_zero.mpr (by exact_mod_cast hne)
    calc Real.exp (-D n / r n) * (x : ℝ) ^ (1 / 2 - 3 / ((n : ℝ) + 2))
        ≤ 1 * 1 := by gcongr
      _ ≤ |(x : ℝ) ^ 3 - (y : ℝ) ^ 2| := by simpa using (show (1 : ℝ) ≤
          ((|(x : ℤ) ^ 3 - (y : ℤ) ^ 2| : ℤ) : ℝ) from by exact_mod_cast hgap)

/-- Weak Hall, with a positive explicit-parameter constant for every epsilon. -/
theorem hall_conjecture {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℕ, 0 < x → 0 < y → x ^ 3 ≠ y ^ 2 →
      c * (x : ℝ) ^ (1 / 2 - ε) ≤ |(x : ℝ) ^ 3 - (y : ℝ) ^ 2| := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  have hsmall : 3 / ((n : ℝ) + 2) ≤ ε := by
    have h := one_div_le_one_div_of_le (show 0 < (n : ℝ) + 1 by positivity)
      (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)
    linarith [show 3 / ((n : ℝ) + 2) = 3 * (1 / ((n : ℝ) + 2)) by ring]
  refine ⟨Real.exp (-D n / r n), by positivity, fun x y hx hy hne ↦ ?_⟩
  refine le_trans ?_ (hall_explicit_x n hx hy hne)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith)

private theorem exponent_sum_le {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hxy : (x, y) ≠ (2, 2)) : (x : ℝ)⁻¹ + (y : ℝ)⁻¹ ≤ 5 / 6 := by
  have le_inv {j k : ℕ} (hj : 0 < j) (hk : j ≤ k) :
      (k : ℝ)⁻¹ ≤ (j : ℝ)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le (show 0 < (j : ℝ) by exact_mod_cast hj)
      (show (j : ℝ) ≤ k by exact_mod_cast hk)
  have h1 := le_inv (by decide : 0 < 2) hx
  have h2 := le_inv (by decide : 0 < 2) hy
  have h3 : 3 ≤ x ∨ 3 ≤ y := by
    by_contra h
    push Not at h
    exact hxy (Prod.ext (by omega) (by omega))
  rcases h3 with h3 | h3
  · have h := le_inv (by decide : 0 < 3) h3
    norm_num at h h2 ⊢
    linarith
  · have h := le_inv (by decide : 0 < 3) h3
    norm_num at h h1 ⊢
    linarith

/-- Uniform weighted Pillai height bound, with the abc parameter fixed at five. -/
theorem weighted_pillai_explicit_bound {A B a b x y : ℕ} {c : ℤ}
    (hA : 0 < A) (hB : 0 < B) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hxy : (x, y) ≠ (2, 2))
    (hc : c ≠ 0) (he : (A : ℤ) * (a : ℤ) ^ x - (B : ℤ) * (b : ℤ) ^ y = c) :
    ((max (A * a ^ x) (B * b ^ y) : ℕ) : ℝ) ≤
      Real.exp (36 * D 5) * ((A : ℝ) * B * |(c : ℝ)|) ^ (42 : ℕ) := by
  have hne : A * a ^ x ≠ B * b ^ y := by
    intro h
    have h' : (A : ℤ) * (a : ℤ) ^ x = (B : ℤ) * (b : ℤ) ^ y := by exact_mod_cast h
    exact hc (by omega)
  have h := weighted_power_gap 5 hA hB (by omega : 0 < a) (by omega : 0 < b)
    (by omega : 0 < x) (by omega : 0 < y) hne
  have he' : (A : ℝ) * (a : ℝ) ^ x - (B : ℝ) * (b : ℝ) ^ y = (c : ℝ) := by exact_mod_cast he
  rw [he'] at h
  set M := max (A * a ^ x) (B * b ^ y)
  have hm : 1 ≤ (M : ℝ) := by
    exact_mod_cast (show 1 ≤ M from (show 0 < A * a ^ x by positivity).trans_le (le_max_left _ _))
  have hroot : (M : ℝ) ^ (42 : ℝ)⁻¹ ≤ C 5 * ((A : ℝ) * B * |(c : ℝ)|) := by
    calc (M : ℝ) ^ (42 : ℝ)⁻¹ ≤ (M : ℝ) ^ ((r 5)⁻¹ - ((x : ℝ)⁻¹ + (y : ℝ)⁻¹)) := by
          apply Real.rpow_le_rpow_of_exponent_le hm
          norm_num [r]
          linarith [exponent_sum_le hx hy hxy]
      _ ≤ _ := by simpa [mul_assoc] using h
  have hh := (Real.rpow_inv_le_iff_of_pos (show 0 ≤ (M : ℝ) by positivity)
    (show 0 ≤ C 5 * ((A : ℝ) * B * |(c : ℝ)|) by unfold C; positivity)
    (show 0 < (42 : ℝ) by norm_num)).1 hroot
  -- Expand the forty-second power of the explicit constant.
  rw [Real.rpow_ofNat, mul_pow, ← Real.rpow_natCast (C 5) 42, C, ← Real.exp_mul] at hh
  have hconst : D 5 / r 5 * ((42 : ℕ) : ℝ) = 36 * D 5 := by norm_num [r]; ring
  rw [hconst] at hh
  exact hh

/-- Pillai's explicit height bound for every nonzero signed gap. -/
theorem pillai_explicit_bound {a b x y : ℕ} {c : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hxy : (x, y) ≠ (2, 2)) (hc : c ≠ 0)
    (he : (a : ℤ) ^ x - (b : ℤ) ^ y = c) :
    ((max (a ^ x) (b ^ y) : ℕ) : ℝ) ≤ Real.exp (36 * D 5) * |(c : ℝ)| ^ (42 : ℕ) := by
  simpa using weighted_pillai_explicit_bound (A := 1) (B := 1) one_pos one_pos ha hb hx hy hxy hc
    (by simpa using he)

/-- Finiteness of tuples follows by bounding each of the four coordinates by the height. -/
theorem pillai_finite {c : ℤ} (hc : c ≠ 0) :
    {(a, b, x, y) : ℕ × ℕ × ℕ × ℕ | 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ x ∧ 2 ≤ y ∧
      (x, y) ≠ (2, 2) ∧ (a : ℤ) ^ x - (b : ℤ) ^ y = c}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (36 * D 5) * |(c : ℝ)| ^ (42 : ℕ))
  refine (Set.finite_Iic (N, N, N, N)).subset ?_
  rintro ⟨a, b, x, y⟩ ⟨ha, hb, hx, hy, hxy, he⟩
  have h : max (a ^ x) (b ^ y) ≤ N := by
    exact_mod_cast (pillai_explicit_bound ha hb hx hy hxy hc he).trans hN
  have haN := (le_max_left (a ^ x) (b ^ y)).trans h
  have hbN := (le_max_right (a ^ x) (b ^ y)).trans h
  exact ⟨(Nat.le_self_pow (by omega) a).trans haN,
    (Nat.le_self_pow (by omega) b).trans hbN,
    (Nat.lt_pow_self (by omega : 1 < a)).le.trans haN,
    (Nat.lt_pow_self (by omega : 1 < b)).le.trans hbN⟩

#print axioms Theorems.abc_explicit
#print axioms coprime_power_gap_root
#print axioms power_gap_root
#print axioms effective_hall_explicit
#print axioms hall_explicit_x
#print axioms hall_conjecture
#print axioms pillai_explicit_bound
#print axioms pillai_finite
#print axioms weighted_power_gap
#print axioms weighted_pillai_explicit_bound

end HallPillai
