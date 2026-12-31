import SphericalSDPPhase.PairLP

/-!
# Theorem 2, positive direction: the fractional equilateral-block triple table for `2k ≤ d`

Notation: `N = d + k`, `r = d/k`, `s = r - 1`, `a = -1/r`, `b = (k-1)(r+1)`, `D = d - 1`.
Seen from a root, the `a`-shell has mass `r` and the `0`-shell has mass `b`.

The degree-`j` rooted kernel restricted to the two shells is the quadratic form `shellForm`.
Its normalized `2 x 2` matrix has entries `M11`, `M22` and squared off-diagonal entry
`r b P_j(0)^2`.  The off-diagonal entry itself is irrational, so positivity is stated through
`EntriesPSD` (diagonal and determinant) and through the rational form `shellForm`.
-/

namespace SphericalSDP

/-! ## Parameters -/

/-- `r = d / k`. -/
def ratio (d k : Nat) : Rat := (d : Rat) / (k : Rat)

/-- `b = (k - 1)(r + 1)`, the mass of the `0`-shell. -/
def zeroShell (d k : Nat) : Rat := ((k : Rat) - 1) * (ratio d k + 1)

theorem ratio_mul {d k : Nat} (hk : 1 ≤ k) : ratio d k * k = d := by
  have hk' : (1 : Rat) ≤ k := cast_le hk
  exact Rat.div_mul_cancel (by grind)

theorem total_mass {d k : Nat} (hk : 1 ≤ k) : 1 + ratio d k + zeroShell d k = (d : Rat) + k := by
  have h := ratio_mul (d := d) hk
  rw [zeroShell]; grind

theorem two_le_ratio {d k : Nat} (hk : 1 ≤ k) (h : 2 * k ≤ d) : 2 ≤ ratio d k := by
  have hk' : (1 : Rat) ≤ k := cast_le hk
  have h1 := ratio_mul (d := d) hk
  have h2 : ((2 * k : Nat) : Rat) ≤ d := cast_le h
  rw [Rat.natCast_mul] at h2
  have h3 : ((2 : Nat) : Rat) = 2 := rfl
  exact Rat.le_of_mul_le_mul_right (c := (k : Rat)) (by grind) (by grind)

theorem cast_pred {d : Nat} (hd : 1 ≤ d) : ((d - 1 : Nat) : Rat) = (d : Rat) - 1 := by
  have h : ((d - 1 + 1 : Nat) : Rat) = (d : Rat) := by rw [Nat.sub_add_cancel hd]
  rw [Rat.natCast_add] at h
  have h1 : ((1 : Nat) : Rat) = 1 := rfl
  grind

/-! ## The triple table -/

/-- The symmetric triple table: masses of ordered triples of inner products `(u, v, t)`. -/
def tripleTable (r b : Rat) : List (Rat × (Rat × Rat × Rat)) :=
  [ (1, (1, 1, 1)),
    (r, (1, -1 / r, -1 / r)), (r, (-1 / r, 1, -1 / r)), (r, (-1 / r, -1 / r, 1)),
    (b, (1, 0, 0)), (b, (0, 1, 0)), (b, (0, 0, 1)),
    (r * (r - 1), (-1 / r, -1 / r, -1 / r)),
    (r * b, (-1 / r, 0, 0)), (r * b, (0, -1 / r, 0)), (r * b, (0, 0, -1 / r)),
    (b * (b - 1 - r), (0, 0, 0)) ]

/-- The six orbit masses are nonnegative. -/
theorem weights_nonneg {r b k : Rat} (hk : 2 ≤ k) (hr : 2 ≤ r) (hb : b = (k - 1) * (r + 1)) :
    0 ≤ (1 : Rat) ∧ 0 ≤ r ∧ 0 ≤ b ∧ 0 ≤ r * (r - 1) ∧ 0 ≤ r * b ∧ 0 ≤ b * (b - 1 - r) := by
  have h1 : 0 ≤ b := by rw [hb]; exact Rat.mul_nonneg (by grind) (by grind)
  have h2 : 0 ≤ b - 1 - r := by
    have e : b - 1 - r = (k - 2) * (r + 1) := by grind
    rw [e]; exact Rat.mul_nonneg (by grind) (by grind)
  exact ⟨by decide, by grind, h1, Rat.mul_nonneg (by grind) (by grind),
    Rat.mul_nonneg (by grind) h1, Rat.mul_nonneg h1 h2⟩

/-- For `k = 1` the zero shell is empty and all masses are still nonnegative. -/
theorem weights_nonneg_one {r b : Rat} (hr : 2 ≤ r) (hb : b = ((1 : Rat) - 1) * (r + 1)) :
    b = 0 ∧ 0 ≤ r * (r - 1) ∧ r * b = 0 ∧ b * (b - 1 - r) = 0 := by
  have h : b = 0 := by grind
  exact ⟨h, Rat.mul_nonneg (by grind) (by grind), by rw [h]; grind, by rw [h]; grind⟩

/-- Total ordered triple mass is `N^2` (per point of the configuration). -/
theorem total_triple_mass (r b : Rat) :
    1 + 3 * r + 3 * b + r * (r - 1) + 3 * r * b + b * (b - 1 - r) = (1 + r + b) ^ 2 := by grind

theorem tripleTable_mass (r b : Rat) :
    expect (tripleTable r b) (fun _ => 1) = (1 + r + b) ^ 2 := by
  simp only [tripleTable, expect]; grind

theorem marginal_at_one (r b : Rat) : 1 + r + b = (1 + r + b) * 1 := by grind

theorem marginal_at_a (r b : Rat) : r + r + r * (r - 1) + r * b = (1 + r + b) * r := by grind

theorem marginal_at_zero (r b : Rat) :
    b + b + r * b + r * b + b * (b - 1 - r) = (1 + r + b) * b := by grind

/-- Marginal consistency as an identity of measures: every one-variable test function integrates
against the first marginal to `N` times the pair measure `δ_1 + r δ_a + b δ_0`. -/
theorem tripleTable_marginal (r b : Rat) (f : Rat → Rat) :
    expect (tripleTable r b) (fun p => f p.1)
      = (1 + r + b) * expect [(1, 1), (r, -1 / r), (b, 0)] f := by
  simp only [tripleTable, expect]
  generalize f (-1 / r) = p
  generalize f 1 = q
  generalize f 0 = l
  grind

/-- Gram determinant of three unit vectors with inner products `u, v, t`. -/
def gram3 (u v t : Rat) : Rat := 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2

theorem gram3_equilateral (r : Rat) :
    gram3 (-1 / r) (-1 / r) (-1 / r) = (1 - 2 / r) * (1 + 1 / r) ^ 2 := by
  rw [gram3]; simp only [Rat.div_def]; generalize r⁻¹ = i; grind

/-- The equilateral Gram determinant is nonnegative exactly for `r ≥ 2`. -/
theorem gram3_nonneg_iff {r : Rat} (hr : 0 < r) :
    0 ≤ (1 - 2 / r) * (1 + 1 / r) ^ 2 ↔ 2 ≤ r := by
  have hc := Rat.mul_inv_cancel r (by grind)
  have hi : 0 < r⁻¹ := Rat.inv_pos.mpr hr
  simp only [Rat.div_def]
  have hp : 0 < (1 + 1 * r⁻¹) ^ 2 := Rat.pow_pos (by grind)
  constructor
  · intro h
    have h1 : 0 ≤ 1 - 2 * r⁻¹ := nonneg_of_mul_nonneg hp (by rw [Rat.mul_comm]; exact h)
    have h2 : 0 ≤ r * (1 - 2 * r⁻¹) := Rat.mul_nonneg (by grind) h1
    grind
  · intro h
    have h1 : 0 ≤ r * (1 - 2 * r⁻¹) := by grind
    exact Rat.mul_nonneg (nonneg_of_mul_nonneg hr h1) (Rat.le_of_lt hp)

/-- Every atom of the table is Gram-feasible once `r ≥ 2`. -/
theorem tripleTable_gram {r : Rat} (hr : 2 ≤ r) (b : Rat) :
    ∀ p ∈ tripleTable r b, 0 ≤ gram3 p.2.1 p.2.2.1 p.2.2.2 := by
  have hc := Rat.mul_inv_cancel r (by grind)
  have hi : 0 < r⁻¹ := Rat.inv_pos.mpr (by grind)
  have hi1 : 0 ≤ 1 - r⁻¹ := nonneg_of_mul_nonneg (c := r) (by grind) (by grind)
  have hsq : 0 ≤ (1 - r⁻¹) * (1 + r⁻¹) := Rat.mul_nonneg hi1 (by grind)
  have heq : 0 ≤ gram3 (-1 / r) (-1 / r) (-1 / r) := by
    rw [gram3_equilateral]; exact (gram3_nonneg_iff (by grind)).mpr hr
  intro p hp
  simp only [tripleTable, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e
  case inr.inr.inr.inr.inr.inr.inr.inl => exact heq
  all_goals
    simp only [gram3, Rat.div_def]
    generalize r⁻¹ = i at *
    grind

/-! ## Rooted shell matrices -/

/-- Normalized `(a,a)` entry `1 + s P_j(-1/s)`, `s = r - 1`. -/
def M11 (D j : Nat) (r : Rat) : Rat := 1 + (r - 1) * gegenbauerP D j (-1 / (r - 1))

/-- Normalized `(0,0)` entry. -/
def M22 (D j : Nat) (r b : Rat) : Rat :=
  1 + r * gegenbauerP D j (-1 / r) + (b - r - 1) * gegenbauerP D j 0

/-- Square of the normalized `(a,0)` entry `sqrt(r b) P_j(0)`. -/
def M12sq (D j : Nat) (r b : Rat) : Rat := r * b * (gegenbauerP D j 0) ^ 2

/-- Determinant of the normalized `2 x 2` shell matrix. -/
def shellDet (D j : Nat) (r b : Rat) : Rat := M11 D j r * M22 D j r b - M12sq D j r b

/-- Principal-minor form of positive semidefiniteness. -/
def EntriesPSD (D j : Nat) (r b : Rat) : Prop :=
  0 ≤ M11 D j r ∧ 0 ≤ M22 D j r b ∧ 0 ≤ shellDet D j r b

/-- The rooted degree-`j` quadratic form on functions equal to `v1` on the `a`-shell and `v2` on
the `0`-shell.  When `k = 1` (`b = 0`) the `0`-row disappears by itself. -/
def shellForm (D j : Nat) (r b v1 v2 : Rat) : Rat :=
  r * M11 D j r * v1 ^ 2 + 2 * (r * b * gegenbauerP D j 0) * v1 * v2 + b * M22 D j r b * v2 ^ 2

/-- Zonal kernel at a root: `P_j` of the inner product of the normalized projections.  For `u = v`
that is `(t - u^2)/(1 - u^2)`; on mixed shells every atom of the table has `t = u v = 0`. -/
def rootedKernel (D j : Nat) (u v t : Rat) : Rat :=
  if u = v then gegenbauerP D j ((t - u ^ 2) / (1 - u ^ 2)) else gegenbauerP D j 0

/-- `shellForm` *is* the rooted kernel of the triple table, for test functions killing the root. -/
theorem shellForm_eq_table {D : Nat} (hD : 2 ≤ D) (j : Nat) {r : Rat} (hr : 1 < r) (b : Rat)
    (phi : Rat → Rat) (h1 : phi 1 = 0) :
    expect (tripleTable r b)
        (fun p => phi p.1 * phi p.2.1 * rootedKernel D j p.1 p.2.1 p.2.2)
      = shellForm D j r b (phi (-1 / r)) (phi 0) := by
  have hc := Rat.mul_inv_cancel r (by grind)
  have hi : 0 < r⁻¹ := Rat.inv_pos.mpr (by grind)
  have hi1 : 0 < r⁻¹ * (r - 1) := Rat.mul_pos hi (by grind)
  have hsq : 0 < (1 - r⁻¹) * (1 + r⁻¹) := Rat.mul_pos (by grind) (by grind)
  have hs := Rat.mul_inv_cancel (r - 1) (by grind)
  have ne1 : ¬ (-1 / r = 0) := by rw [Rat.div_def]; grind
  have ne2 : ¬ ((0 : Rat) = -1 / r) := fun h => ne1 h.symm
  have t1 : (1 - (-1 / r) ^ 2) / (1 - (-1 / r) ^ 2) = 1 := by
    rw [Rat.div_def]; exact Rat.mul_inv_cancel _ (by rw [Rat.div_def]; grind)
  have t2 : (-1 / r - (-1 / r) ^ 2) / (1 - (-1 / r) ^ 2) = -1 / (r - 1) := by
    refine div_eq_of_eq_mul (by rw [Rat.div_def]; grind) ?_
    simp only [Rat.div_def]
    generalize r⁻¹ = i at *
    generalize (r - 1)⁻¹ = l at *
    clear t1 ne1 ne2
    grind
  have t3 : ((1 : Rat) - 0 ^ 2) / (1 - 0 ^ 2) = 1 := by decide +kernel
  have t4 : (-1 / r - (0 : Rat) ^ 2) / (1 - 0 ^ 2) = -1 / r := by
    exact div_eq_of_eq_mul (by decide +kernel) (by grind)
  have t5 : ((0 : Rat) - 0 ^ 2) / (1 - 0 ^ 2) = 0 := by decide +kernel
  have g1 := (gegenbauer_at_one hD j).1
  simp only [tripleTable, expect, rootedKernel, h1, ne1, ne2, t1, t2, t3, t4, t5, g1, ite_true,
    ite_false, shellForm, M11, M22]
  generalize phi (-1 / r) = v1
  generalize phi 0 = v2
  generalize gegenbauerP D j 0 = p0
  generalize gegenbauerP D j (-1 / r) = p1
  generalize gegenbauerP D j (-1 / (r - 1)) = p2
  grind

theorem form_nonneg {A B C : Rat} (hA : 0 ≤ A) (hC : 0 ≤ C) (hd : 0 ≤ A * C - B ^ 2) (x y : Rat) :
    0 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
  rcases Rat.le_iff_lt_or_eq.mp hA with h | h
  · refine nonneg_of_mul_nonneg h ?_
    have e : A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2)
        = (A * x + B * y) ^ 2 + (A * C - B ^ 2) * y ^ 2 := by grind
    rw [e]
    exact Rat.add_nonneg (sq_nonneg _) (Rat.mul_nonneg hd (sq_nonneg _))
  · have h1 := sq_nonneg B
    have h2 : B = 0 := eq_zero_of_sq_eq_zero (by rw [← h] at hd; grind)
    rw [← h, h2]
    have h3 := Rat.mul_nonneg hC (sq_nonneg y)
    grind

theorem shellForm_nonneg {D j : Nat} {r b : Rat} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : EntriesPSD D j r b) (v1 v2 : Rat) : 0 ≤ shellForm D j r b v1 v2 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine form_nonneg (Rat.mul_nonneg hr h1) (Rat.mul_nonneg hb h2) ?_ v1 v2
  have h4 := Rat.mul_nonneg (Rat.mul_nonneg hr hb) h3
  rw [shellDet, M12sq] at h4
  grind

/-! ### Degrees 0, 1, 2, 3 -/

/-- `j = 0`: with the root row included the form is the square of a linear form (rank one). -/
theorem degree_zero_rank_one (r b v0 v1 v2 : Rat) :
    v0 ^ 2 + 2 * r * v0 * v1 + 2 * b * v0 * v2 + shellForm 2 0 r b v1 v2
      = (v0 + r * v1 + b * v2) ^ 2
    ∧ 0 ≤ (v0 + r * v1 + b * v2) ^ 2 := by
  refine ⟨?_, sq_nonneg _⟩
  simp only [shellForm, M11, M22, gegenbauer_zero]
  grind

theorem shellForm_zero (D : Nat) (r b v1 v2 : Rat) :
    shellForm D 0 r b v1 v2 = (r * v1 + b * v2) ^ 2 := by
  simp only [shellForm, M11, M22, gegenbauer_zero]
  grind

/-- `j = 1`: the matrix vanishes identically. -/
theorem degree_one_vanishes (D : Nat) {r : Rat} (hr : 1 < r) (b : Rat) :
    M11 D 1 r = 0 ∧ M22 D 1 r b = 0 ∧ M12sq D 1 r b = 0 := by
  have h1 := mul_div_self (a := -1) (c := r) (by grind)
  have h2 := mul_div_self (a := -1) (c := r - 1) (by grind)
  simp only [M11, M22, M12sq, gegenbauer_one, h1, h2]
  grind

/-- `j = 2`: closed forms, using `D + 1 = r k`. -/
theorem degree_two_entries {D : Nat} (hD : 2 ≤ D) {r k b : Rat} (hr : 1 < r)
    (hrk : (D : Rat) + 1 = r * k) (hb : b = (k - 1) * (r + 1)) :
    M11 D 2 r = r ^ 2 * (k - 1) / ((r - 1) * ((D : Rat) - 1))
    ∧ M22 D 2 r b = (r + 1) * (r - 1) / (r * ((D : Rat) - 1)) := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have h1 := Rat.mul_inv_cancel r (by grind)
  have h2 := Rat.mul_inv_cancel (r - 1) (by grind)
  have h3 := Rat.mul_inv_cancel ((D : Rat) - 1) (by grind)
  have p1 : 0 < (r - 1) * ((D : Rat) - 1) := Rat.mul_pos (by grind) (by grind)
  have p2 : 0 < r * ((D : Rat) - 1) := Rat.mul_pos (by grind) (by grind)
  constructor
  · refine (div_eq_of_eq_mul (ne_of_pos p1) ?_).symm
    simp only [M11, gegenbauer_two hD, Rat.div_def]
    generalize (r - 1)⁻¹ = l at *
    generalize ((D : Rat) - 1)⁻¹ = m at *
    generalize (D : Rat) = E at *
    clear p1 p2 hD' h1
    grind
  · refine (div_eq_of_eq_mul (ne_of_pos p2) ?_).symm
    simp only [M22, gegenbauer_two hD, Rat.div_def]
    generalize r⁻¹ = i at *
    generalize ((D : Rat) - 1)⁻¹ = m at *
    generalize (D : Rat) = E at *
    clear p1 p2 hD' h2
    grind

/-- `j = 2`: positive semidefinite with determinant identically zero. -/
theorem degree_two_psd {D : Nat} (hD : 2 ≤ D) {r k b : Rat} (hr : 1 < r) (hk : 1 ≤ k)
    (hrk : (D : Rat) + 1 = r * k) (hb : b = (k - 1) * (r + 1)) :
    0 ≤ M11 D 2 r ∧ 0 ≤ M22 D 2 r b ∧ shellDet D 2 r b = 0 := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have h := degree_two_entries hD hr hrk hb
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    exact div_nonneg (Rat.mul_nonneg (sq_nonneg _) (by grind))
      (Rat.mul_nonneg (by grind) (by grind))
  · rw [h.2]
    exact div_nonneg (Rat.mul_nonneg (by grind) (by grind)) (Rat.mul_nonneg (by grind) (by grind))
  · have h1 := Rat.mul_inv_cancel r (by grind)
    have h2 := Rat.mul_inv_cancel (r - 1) (by grind)
    rw [shellDet, h.1, h.2, M12sq, gegenbauer_two hD, hb]
    simp only [Rat.div_def, Rat.inv_mul_rev]
    generalize r⁻¹ = i at *
    generalize (r - 1)⁻¹ = l at *
    generalize ((D : Rat) - 1)⁻¹ = m at *
    clear h hrk hb hD'
    have e : r ^ 2 * (k - 1) * (m * l) * ((r + 1) * (r - 1) * (m * i))
        = r * (k - 1) * (r + 1) * m ^ 2 * (r * i) * ((r - 1) * l) := by grind
    rw [e, h1, h2]
    grind

/-- `j = 3`: closed forms; the off-diagonal entry is zero. -/
theorem degree_three_entries {D : Nat} (hD : 2 ≤ D) {r : Rat} (hr : 1 < r) (b : Rat) :
    M12sq D 3 r b = 0
    ∧ M11 D 3 r = ((D : Rat) + 2) * ((r - 1) - 1) * ((r - 1) + 1)
        / ((r - 1) ^ 2 * ((D : Rat) - 1))
    ∧ M22 D 3 r b = ((D : Rat) + 2) * (r - 1) * (r + 1) / (r ^ 2 * ((D : Rat) - 1)) := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have h1 := Rat.mul_inv_cancel r (by grind)
  have h3 := Rat.mul_inv_cancel ((D : Rat) - 1) (by grind)
  have h0 : gegenbauerP D 3 0 = 0 := gegenbauer_zero_odd hD 1
  -- both diagonal entries are the same function of the shell size
  have key : ∀ z : Rat, 0 < z → 1 + z * gegenbauerP D 3 (-1 / z)
      = ((D : Rat) + 2) * (z - 1) * (z + 1) / (z ^ 2 * ((D : Rat) - 1)) := by
    intro z hz
    have hzi := Rat.mul_inv_cancel z (by grind)
    have p : 0 < z ^ 2 * ((D : Rat) - 1) := Rat.mul_pos (Rat.pow_pos hz) (by grind)
    refine (div_eq_of_eq_mul (ne_of_pos p) ?_).symm
    simp only [gegenbauer_three hD, Rat.div_def]
    generalize z⁻¹ = i at *
    generalize ((D : Rat) - 1)⁻¹ = m at *
    generalize (D : Rat) = E at *
    clear p hD' h1
    have e : (1 + z * (((E + 2) * (-1 * i) ^ 3 - 3 * (-1 * i)) * m)) * (z ^ 2 * (E - 1))
        = z ^ 2 * (E - 1) + ((E - 1) * m) * (3 * z ^ 2 * (z * i) - (E + 2) * (z * i) ^ 3) := by
      grind
    rw [e, h3, hzi]
    grind
  refine ⟨?_, key (r - 1) (by grind), ?_⟩
  · rw [M12sq, h0]; grind
  · rw [M22, h0, ← key r (by grind)]; grind

/-- `j = 3`: the matrix is positive semidefinite exactly when `r ≥ 2`. -/
theorem degree_three_psd_iff {D : Nat} (hD : 2 ≤ D) {r : Rat} (hr : 1 < r) (b : Rat) :
    EntriesPSD D 3 r b ↔ 2 ≤ r := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  obtain ⟨h0, h1, h2⟩ := degree_three_entries hD hr b
  have p1 : 0 < (r - 1) ^ 2 * ((D : Rat) - 1) :=
    Rat.mul_pos (Rat.pow_pos (by grind)) (by grind)
  have p2 : 0 < r ^ 2 * ((D : Rat) - 1) := Rat.mul_pos (Rat.pow_pos (by grind)) (by grind)
  constructor
  · intro h
    have h3 := h.1
    rcases Rat.le_total (a := 2) (b := r) with h4 | h4
    · exact h4
    · rcases Rat.le_iff_lt_or_eq.mp h4 with h5 | h5
      · have h6 : ((D : Rat) + 2) * ((r - 1) - 1) * ((r - 1) + 1) < 0 := by
          have := Rat.mul_pos (Rat.mul_pos (a := (D : Rat) + 2) (b := 2 - r) (by grind)
            (by grind)) (show 0 < r by grind)
          grind
        have h7 := div_neg_of_neg h6 p1
        rw [← h1] at h7
        grind
      · grind
  · intro h
    have a1 : 0 ≤ M11 D 3 r := by
      rw [h1]
      exact div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind))
        (Rat.le_of_lt p1)
    have a2 : 0 ≤ M22 D 3 r b := by
      rw [h2]
      exact div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind))
        (Rat.le_of_lt p2)
    refine ⟨a1, a2, ?_⟩
    rw [shellDet, h0]
    have := Rat.mul_nonneg a1 a2
    grind

/-! ## The universal tail certificate for degrees `j ≥ 4` -/

/-- `A = T_D(s)`. -/
def tailA (D r : Rat) : Rat := tailT D (r - 1)

/-- `B = T_D(r) - 3 (b - r - 1) r^3`. -/
def tailB (D r b : Rat) : Rat := tailT D r - 3 * (b - r - 1) * r ^ 3

/-- `C = A B - 9 r^4 b s^3`. -/
def tailC (D r b : Rat) : Rat := tailA D r * tailB D r b - 9 * r ^ 4 * b * (r - 1) ^ 3

/-- Envelope values that dominate the three polynomial values force positivity. -/
theorem entries_of_bounds {D j : Nat} {r b e0 e1 e2 : Rat} (hr : 1 ≤ r) (hb : r + 1 ≤ b)
    (h0 : (gegenbauerP D j 0).abs ≤ e0) (h1 : (gegenbauerP D j (-1 / (r - 1))).abs ≤ e1)
    (h2 : (gegenbauerP D j (-1 / r)).abs ≤ e2)
    (ha : 0 ≤ 1 - (r - 1) * e1) (hc : 0 ≤ 1 - r * e2 - (b - r - 1) * e0)
    (hd : r * b * e0 ^ 2 ≤ (1 - (r - 1) * e1) * (1 - r * e2 - (b - r - 1) * e0)) :
    EntriesPSD D j r b := by
  have l0 := (abs_le_iff.mp h0).1
  have l1 := (abs_le_iff.mp h1).1
  have l2 := (abs_le_iff.mp h2).1
  have q0 := sq_le_of_abs_le h0
  have m1 := Rat.mul_le_mul_of_nonneg_left (c := r - 1) l1 (by grind)
  have m2 := Rat.mul_le_mul_of_nonneg_left (c := r) l2 (by grind)
  have m3 := Rat.mul_le_mul_of_nonneg_left (c := b - r - 1) l0 (by grind)
  have b1 : 1 - (r - 1) * e1 ≤ M11 D j r := by rw [M11]; grind
  have b2 : 1 - r * e2 - (b - r - 1) * e0 ≤ M22 D j r b := by rw [M22]; grind
  refine ⟨Rat.le_trans ha b1, Rat.le_trans hc b2, ?_⟩
  have m4 := mul_le_mul_nonneg ha hc b1 b2
  have m5 := Rat.mul_le_mul_of_nonneg_left (c := r * b) q0
    (Rat.mul_nonneg (by grind) (by grind))
  rw [shellDet, M12sq]
  have := Rat.le_trans m5 (Rat.le_trans hd m4)
  grind

theorem neg_inv_mem {z : Rat} (hz : 1 ≤ z) : -1 ≤ -1 / z ∧ -1 / z ≤ 1 := by
  have hc := Rat.mul_inv_cancel z (by grind)
  have hi : 0 < z⁻¹ := Rat.inv_pos.mpr (by grind)
  have h1 : 0 ≤ 1 - z⁻¹ := by
    have := Rat.mul_nonneg (Rat.le_of_lt hi) (show 0 ≤ z - 1 by grind)
    grind
  rw [Rat.div_def]
  constructor <;> grind

/-- `A, B, C ≥ 0` imply positivity in *every* degree `j ≥ 4` obeying the `B4` envelope. -/
theorem tail_certificate {D j : Nat} (hD : 2 ≤ D) {r b : Rat} (hr : 2 ≤ r) (hb : r + 1 ≤ b)
    (env : ∀ x, -1 ≤ x → x ≤ 1 → (gegenbauerP D j x).abs ≤ B4 D x)
    (hA : 0 ≤ tailA D r) (hB : 0 ≤ tailB D r b) (hC : 0 ≤ tailC D r b) :
    0 ≤ M11 D j r ∧ 0 ≤ M22 D j r b ∧ 0 ≤ shellDet D j r b := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have i1 := neg_inv_mem (z := r - 1) (by grind)
  have i2 := neg_inv_mem (z := r) (by grind)
  have hK : 0 < (D : Rat) ^ 2 - 1 := by
    have := Rat.mul_pos (show 0 < (D : Rat) - 1 by grind) (show 0 < (D : Rat) + 1 by grind)
    grind
  have ps : 0 < (r - 1) ^ 3 := Rat.pow_pos (by grind)
  have pr : 0 < r ^ 3 := Rat.pow_pos (by grind)
  have e1 := one_sub_B4_eq_tailT hD (z := r - 1) (by grind)
  have e2 := one_sub_B4_eq_tailT hD (z := r) (by grind)
  have e0 : ((D : Rat) ^ 2 - 1) * B4 D 0 = 3 := by
    rw [B4_at_zero]; exact mul_div_self (ne_of_pos hK)
  have p1 := Rat.mul_pos ps hK
  have p2 := Rat.mul_pos pr hK
  refine entries_of_bounds (e0 := B4 D 0) (e1 := B4 D (-1 / (r - 1))) (e2 := B4 D (-1 / r))
    (by grind) hb (env 0 (by decide) (by decide)) (env _ i1.1 i1.2) (env _ i2.1 i2.2) ?_ ?_ ?_
  all_goals
    simp only [tailC, tailB, tailA] at hA hB hC
    rw [← e1] at hA hC
    rw [← e2] at hB hC
    generalize B4 D (-1 / (r - 1)) = x1 at *
    generalize B4 D (-1 / r) = x2 at *
    generalize B4 D 0 = x0 at *
    generalize (D : Rat) ^ 2 - 1 = K at *
  · exact nonneg_of_mul_nonneg p1 hA
  · refine nonneg_of_mul_nonneg p2 ?_
    have e : r ^ 3 * K * (1 - r * x2 - (b - r - 1) * x0)
        = r ^ 3 * K * (1 - r * x2) - (b - r - 1) * r ^ 3 * (K * x0) := by grind
    rw [e, e0]; grind
  · have hp := Rat.mul_pos p1 p2
    have h : 0 ≤ (r - 1) ^ 3 * K * (r ^ 3 * K)
        * ((1 - (r - 1) * x1) * (1 - r * x2 - (b - r - 1) * x0) - r * b * x0 ^ 2) := by
      have e : (r - 1) ^ 3 * K * (r ^ 3 * K)
          * ((1 - (r - 1) * x1) * (1 - r * x2 - (b - r - 1) * x0) - r * b * x0 ^ 2)
          = (r - 1) ^ 3 * K * (1 - (r - 1) * x1)
              * (r ^ 3 * K * (1 - r * x2) - (b - r - 1) * r ^ 3 * (K * x0))
            - (r - 1) ^ 3 * r ^ 4 * b * (K * x0) ^ 2 := by grind
      rw [e, e0]; grind
    have := nonneg_of_mul_nonneg hp h
    grind

/-! ### Explicit certificates with nonnegative coefficients -/

/-- Case 1 (`k = 2`, `r = 3 + x`): explicit `A`. -/
def case1A (x : Rat) : Rat :=
    4 * x ^ 5 + 41 * x ^ 4 + 164 * x ^ 3 + 318 * x ^ 2 + 296 * x + 105

/-- Case 1 (`k = 2`, `r = 3 + x`): explicit `B`. -/
def case1B (x : Rat) : Rat :=
    4 * x ^ 5 + 53 * x ^ 4 + 272 * x ^ 3 + 668 * x ^ 2 + 776 * x + 336

/-- Case 1 (`k = 2`, `r = 3 + x`): explicit `C`. -/
def case1C (x : Rat) : Rat :=
    16 * x ^ 10 + 376 * x ^ 9 + 3908 * x ^ 8 + 23590 * x ^ 7 + 91248 * x ^ 6
      + 235092 * x ^ 5 + 405260 * x ^ 4 + 455206 * x ^ 3 + 310456 * x ^ 2 + 109008 * x
      + 11952

/-- Case 2 (`k = 3 + y`, `d = 2k + 1 + x`): explicit `k^4 * A`. -/
def case2A (x y : Rat) : Rat :=
    x ^ 5 * y + 3 * x ^ 5 + 7 * x ^ 4 * y ^ 2 + 45 * x ^ 4 * y + 69 * x ^ 4
      + 19 * x ^ 3 * y ^ 3 + 187 * x ^ 3 * y ^ 2 + 599 * x ^ 3 * y + 615 * x ^ 3
      + 24 * x ^ 2 * y ^ 4 + 319 * x ^ 2 * y ^ 3 + 1569 * x ^ 2 * y ^ 2
      + 3355 * x ^ 2 * y + 2595 * x ^ 2 + 12 * x * y ^ 5 + 208 * x * y ^ 4
      + 1421 * x * y ^ 3 + 4765 * x * y ^ 2 + 7788 * x * y + 4902 * x + 12 * y ^ 5
      + 184 * y ^ 4 + 1121 * y ^ 3 + 3376 * y ^ 2 + 4988 * y + 2856

/-- Case 2 (`k = 3 + y`, `d = 2k + 1 + x`): explicit `k^4 * B`. -/
def case2B (x y : Rat) : Rat :=
    x ^ 5 * y + 3 * x ^ 5 + 10 * x ^ 4 * y ^ 2 + 60 * x ^ 4 * y + 93 * x ^ 4
      + 40 * x ^ 3 * y ^ 3 + 355 * x ^ 3 * y ^ 2 + 1070 * x ^ 3 * y + 1107 * x ^ 3
      + 79 * x ^ 2 * y ^ 4 + 918 * x ^ 2 * y ^ 3 + 4035 * x ^ 2 * y ^ 2
      + 8026 * x ^ 2 * y + 6168 * x ^ 2 + 76 * x * y ^ 5 + 1082 * x * y ^ 4
      + 6156 * x * y ^ 3 + 17629 * x * y ^ 2 + 25713 * x * y + 15528 * x + 28 * y ^ 6
      + 468 * y ^ 5 + 3220 * y ^ 4 + 11722 * y ^ 3 + 24037 * y ^ 2 + 26798 * y + 13050

/-- Coefficient of `x^0` in `case2C`. -/
def case2C0 (y : Rat) : Rat :=
    336 * y ^ 11 + 10768 * y ^ 10 + 155708 * y ^ 9 + 1338764 * y ^ 8 + 7586696 * y ^ 7
      + 29654866 * y ^ 6 + 81182530 * y ^ 5 + 154456018 * y ^ 4 + 197566546 * y ^ 3
      + 157899712 * y ^ 2 + 67145352 * y + 9611280

/-- Coefficient of `x^1` in `case2C`. -/
def case2C1 (y : Rat) : Rat :=
    336 * y ^ 11 + 12352 * y ^ 10 + 202740 * y ^ 9 + 1964724 * y ^ 8 + 12500570 * y ^ 7
      + 54826110 * y ^ 6 + 168982268 * y ^ 5 + 365283102 * y ^ 4 + 540871294 * y ^ 3
      + 519506568 * y ^ 2 + 288546516 * y + 69003036

/-- Coefficient of `x^2` in `case2C`. -/
def case2C2 (y : Rat) : Rat :=
    1584 * y ^ 10 + 49904 * y ^ 9 + 702980 * y ^ 8 + 5829033 * y ^ 7 + 31491194 * y ^ 6
      + 115734007 * y ^ 5 + 292703901 * y ^ 4 + 502257938 * y ^ 3 + 558393283 * y ^ 2
      + 362084802 * y + 103516686

/-- Coefficient of `x^3` in `case2C`. -/
def case2C3 (y : Rat) : Rat :=
    3304 * y ^ 9 + 92268 * y ^ 8 + 1140857 * y ^ 7 + 8194717 * y ^ 6 + 37667338 * y ^ 5
      + 114833798 * y ^ 4 + 232021762 * y ^ 3 + 299320265 * y ^ 2 + 223439457 * y
      + 73416906

/-- Coefficient of `x^4` in `case2C`. -/
def case2C4 (y : Rat) : Rat :=
    4016 * y ^ 8 + 99239 * y ^ 7 + 1070067 * y ^ 6 + 6574457 * y ^ 5 + 25166418 * y ^ 4
      + 61438886 * y ^ 3 + 93377395 * y ^ 2 + 80737512 * y + 30386970

/-- Coefficient of `x^5` in `case2C`. -/
def case2C5 (y : Rat) : Rat :=
    3141 * y ^ 7 + 67853 * y ^ 6 + 627013 * y ^ 5 + 3212451 * y ^ 4 + 9853858 * y ^ 3
      + 18092981 * y ^ 2 + 18409314 * y + 8005437

/-- Coefficient of `x^6` in `case2C`. -/
def case2C6 (y : Rat) : Rat :=
    1641 * y ^ 6 + 30390 * y ^ 5 + 234190 * y ^ 4 + 961193 * y ^ 3 + 2215945 * y ^ 2
      + 2720607 * y + 1389618

/-- Coefficient of `x^7` in `case2C`. -/
def case2C7 (y : Rat) : Rat :=
    573 * y ^ 5 + 8841 * y ^ 4 + 54517 * y ^ 3 + 167942 * y ^ 2 + 258456 * y + 158967

/-- Coefficient of `x^8` in `case2C`. -/
def case2C8 (y : Rat) : Rat :=
    129 * y ^ 4 + 1589 * y ^ 3 + 7336 * y ^ 2 + 15045 * y + 11565

/-- Coefficient of `x^9` in `case2C`. -/
def case2C9 (y : Rat) : Rat :=
    17 * y ^ 3 + 156 * y ^ 2 + 477 * y + 486

/-- Coefficient of `x^10` in `case2C`. -/
def case2C10 (y : Rat) : Rat :=
    y ^ 2 + 6 * y + 9

/-- Case 2: explicit `k^8 * C` (87 monomials, all coefficients positive). -/
def case2C (x y : Rat) : Rat :=
    case2C0 y
      + case2C1 y * x ^ 1
      + case2C2 y * x ^ 2
      + case2C3 y * x ^ 3
      + case2C4 y * x ^ 4
      + case2C5 y * x ^ 5
      + case2C6 y * x ^ 6
      + case2C7 y * x ^ 7
      + case2C8 y * x ^ 8
      + case2C9 y * x ^ 9
      + case2C10 y * x ^ 10

theorem case1_certificate (x : Rat) :
    tailA (5 + 2 * x) (3 + x) = case1A x
    ∧ tailB (5 + 2 * x) (3 + x) (4 + x) = case1B x
    ∧ tailC (5 + 2 * x) (3 + x) (4 + x) = case1C x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tailA, tailT, case1A]; grind
  · rw [tailB, tailT, case1B]; grind
  · rw [tailC, tailA, tailB, tailT, tailT, case1C]; grind

theorem case1_constants : case1A 0 = 105 ∧ case1B 0 = 336 ∧ case1C 0 = 11952 := by
  decide +kernel

theorem case1_nonneg {x : Rat} (hx : 0 ≤ x) :
    0 ≤ case1A x ∧ 0 ≤ case1B x ∧ 0 ≤ case1C x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold case1A; nonneg
  · unfold case1B; nonneg
  · unfold case1C; nonneg

/-- Homogenized `k^4 A`, with `R = r k = d`. -/
theorem homogenized_A (D r k : Rat) :
    k ^ 4 * tailA D r = (D ^ 2 - 1) * k * ((r * k - k) ^ 3 - k ^ 3)
      - 2 * (D + 1) * k ^ 2 * ((r * k - k) ^ 2 - k ^ 2) - 3 * ((r * k - k) ^ 2 - k ^ 2) ^ 2 := by
  rw [tailA, tailT]; grind

theorem homogenized_B (D r k : Rat) :
    k ^ 4 * tailB D r ((k - 1) * (r + 1)) = (D ^ 2 - 1) * k * ((r * k) ^ 3 - k ^ 3)
      - 2 * (D + 1) * k ^ 2 * ((r * k) ^ 2 - k ^ 2) - 3 * ((r * k) ^ 2 - k ^ 2) ^ 2
      - 3 * (k - 2) * (r * k + k) * (r * k) ^ 3 := by
  rw [tailB, tailT]; grind

theorem homogenized_C (D r k : Rat) :
    k ^ 8 * tailC D r ((k - 1) * (r + 1))
      = (k ^ 4 * tailA D r) * (k ^ 4 * tailB D r ((k - 1) * (r + 1)))
        - 9 * (k - 1) * (r * k + k) * (r * k) ^ 4 * (r * k - k) ^ 3 := by
  rw [tailC]
  generalize tailA D r = A
  generalize tailB D r ((k - 1) * (r + 1)) = B
  grind

theorem case2_certificate {x y r : Rat} (hr : r * (3 + y) = 7 + 2 * y + x) :
    (3 + y) ^ 4 * tailA (6 + 2 * y + x) r = case2A x y
    ∧ (3 + y) ^ 4 * tailB (6 + 2 * y + x) r ((3 + y - 1) * (r + 1)) = case2B x y
    ∧ (3 + y) ^ 8 * tailC (6 + 2 * y + x) r ((3 + y - 1) * (r + 1)) = case2C x y := by
  have hA : (3 + y) ^ 4 * tailA (6 + 2 * y + x) r = case2A x y := by
    rw [homogenized_A, hr, case2A]; clear hr; grind
  have hB : (3 + y) ^ 4 * tailB (6 + 2 * y + x) r ((3 + y - 1) * (r + 1)) = case2B x y := by
    rw [homogenized_B, hr, case2B]; clear hr; grind
  refine ⟨hA, hB, ?_⟩
  rw [homogenized_C, hA, hB, hr]
  clear hA hB hr
  simp only [case2A, case2B, case2C, case2C0, case2C1, case2C2, case2C3, case2C4,
    case2C5, case2C6, case2C7, case2C8, case2C9, case2C10]
  grind

theorem case2_constants :
    case2A 0 0 = 2856 ∧ case2B 0 0 = 13050 ∧ case2C 0 0 = 9611280 := by decide +kernel

theorem case2_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ case2A x y ∧ 0 ≤ case2B x y ∧ 0 ≤ case2C x y := by
  refine ⟨?_, ?_, ?_⟩
  · unfold case2A; nonneg
  · unfold case2B; nonneg
  · unfold case2C case2C0 case2C1 case2C2 case2C3 case2C4 case2C5 case2C6
      case2C7 case2C8 case2C9 case2C10
    nonneg

/-- The tail certificate holds for `k = 2, d ≥ 6` and for `k ≥ 3, d ≥ 2k + 1`. -/
theorem tail_ABC_nonneg {d k : Nat} (h : (k = 2 ∧ 6 ≤ d) ∨ (3 ≤ k ∧ 2 * k + 1 ≤ d)) :
    0 ≤ tailA ((d : Rat) - 1) (ratio d k)
    ∧ 0 ≤ tailB ((d : Rat) - 1) (ratio d k) (zeroShell d k)
    ∧ 0 ≤ tailC ((d : Rat) - 1) (ratio d k) (zeroShell d k) := by
  rcases h with ⟨hk, hd⟩ | ⟨hk, hd⟩
  · subst hk
    have hd' : (6 : Rat) ≤ d := cast_le hd
    have hr : ratio d 2 * 2 = d := ratio_mul (d := d) (k := 2) (by decide)
    have c := case1_certificate (ratio d 2 - 3)
    have n := case1_nonneg (x := ratio d 2 - 3) (by grind)
    have e1 : 5 + 2 * (ratio d 2 - 3) = (d : Rat) - 1 := by grind
    have e2 : 3 + (ratio d 2 - 3) = ratio d 2 := by grind
    have e3 : 4 + (ratio d 2 - 3) = zeroShell d 2 := by
      have h2 : ((2 : Nat) : Rat) = 2 := rfl
      rw [zeroShell, h2]; grind
    rw [e1, e2, e3] at c
    rw [c.1, c.2.1, c.2.2]
    exact n
  · have hk' : (3 : Rat) ≤ k := cast_le hk
    have hd' : ((2 * k + 1 : Nat) : Rat) ≤ d := cast_le hd
    rw [Rat.natCast_add, Rat.natCast_mul] at hd'
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    have h2 : ((2 : Nat) : Rat) = 2 := rfl
    rw [h1, h2] at hd'
    have hr : ratio d k * k = d := ratio_mul (by omega)
    have c := case2_certificate (x := (d : Rat) - 2 * k - 1) (y := (k : Rat) - 3) (r := ratio d k)
      (by grind)
    have n := case2_nonneg (x := (d : Rat) - 2 * k - 1) (y := (k : Rat) - 3) (by grind) (by grind)
    have e1 : 3 + ((k : Rat) - 3) = k := by grind
    have e2 : 6 + 2 * ((k : Rat) - 3) + ((d : Rat) - 2 * k - 1) = (d : Rat) - 1 := by grind
    rw [e1, e2] at c
    have hk0 : (0 : Rat) < k := by grind
    refine ⟨nonneg_of_mul_nonneg (Rat.pow_pos (n := 4) hk0) ?_,
      nonneg_of_mul_nonneg (Rat.pow_pos (n := 4) hk0) ?_,
      nonneg_of_mul_nonneg (Rat.pow_pos (n := 8) hk0) ?_⟩
    · rw [c.1]; exact n.1
    · rw [zeroShell, c.2.1]; exact n.2.1
    · rw [zeroShell, c.2.2]; exact n.2.2

theorem zeroShell_ge {d k : Nat} (hk : 2 ≤ k) : ratio d k + 1 ≤ zeroShell d k := by
  have hk' : (2 : Rat) ≤ k := cast_le hk
  have h0 : 0 ≤ ratio d k := div_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have := Rat.mul_nonneg (show 0 ≤ (k : Rat) - 2 by grind) (show 0 ≤ ratio d k + 1 by grind)
  rw [zeroShell]; grind

/-- All degrees `j ≥ 4`, away from `d = 2k`, `k = 1` and `(5,2)`. -/
theorem tail_generic {d k : Nat} (h : (k = 2 ∧ 6 ≤ d) ∨ (3 ≤ k ∧ 2 * k + 1 ≤ d))
    (env : Laplace4 (d - 1)) {j : Nat} (hj : 4 ≤ j) :
    EntriesPSD (d - 1) j (ratio d k) (zeroShell d k) := by
  have c := tail_ABC_nonneg h
  rw [← cast_pred (d := d) (by omega)] at c
  exact tail_certificate (by omega) (two_le_ratio (by omega) (by omega)) (zeroShell_ge (by omega))
    (fun x h1 h2 => env j x hj h1 h2) c.1 c.2.1 c.2.2

/-! ### The exceptional case `(d,k) = (5,2)`: `D = 4`, `r = 5/2`, `b = 7/2` -/

theorem params_five_two : ratio 5 2 = 5 / 2 ∧ zeroShell 5 2 = 7 / 2 := by decide +kernel

/-- The `B4` certificate really does fail at `(5,2)`. -/
theorem five_two_B4_fails : tailC 4 (5 / 2) (7 / 2) < 0 := by decide +kernel

theorem five_two_M4 : M11 4 4 (5 / 2) = 35 / 54 ∧ M22 4 4 (5 / 2) (7 / 2) = 931 / 1250
    ∧ shellDet 4 4 (5 / 2) (7 / 2) = 448 / 3375 := by decide +kernel

theorem five_two_M5 : M11 4 5 (5 / 2) = 320 / 243 ∧ M22 4 5 (5 / 2) (7 / 2) = 448 / 625
    ∧ shellDet 4 5 (5 / 2) (7 / 2) = 28672 / 30375 := by decide +kernel

/-- `B6` lower bounds for both diagonal entries and for the determinant. -/
theorem five_two_B6_bound :
    1 - (5 / 2 - 1) * B6 4 (-1 / (5 / 2 - 1)) = 1849 / 3402
    ∧ 1 - 5 / 2 * B6 4 (-1 / (5 / 2)) - (7 / 2 - 5 / 2 - 1) * B6 4 0 = 17343 / 31250
    ∧ (1849 / 3402 : Rat) * (17343 / 31250) - 5 / 2 * (7 / 2) * (B6 4 0) ^ 2
        = 51916 / 421875 := by decide +kernel

theorem five_two_tail (env : Laplace6 4) {j : Nat} (hj : 4 ≤ j) :
    EntriesPSD 4 j (5 / 2) (7 / 2) := by
  by_cases h4 : j = 4
  · subst h4
    obtain ⟨a, b, c⟩ := five_two_M4
    rw [EntriesPSD, a, b, c]; decide +kernel
  by_cases h5 : j = 5
  · subst h5
    obtain ⟨a, b, c⟩ := five_two_M5
    rw [EntriesPSD, a, b, c]; decide +kernel
  have h6 : 6 ≤ j := by omega
  obtain ⟨a, b, c⟩ := five_two_B6_bound
  refine entries_of_bounds (e0 := B6 4 0) (e1 := B6 4 (-1 / (5 / 2 - 1)))
    (e2 := B6 4 (-1 / (5 / 2))) (by decide +kernel) (by decide +kernel)
    (env j _ h6 (by decide +kernel) (by decide +kernel))
    (env j _ h6 (by decide +kernel) (by decide +kernel))
    (env j _ h6 (by decide +kernel) (by decide +kernel)) ?_ ?_ ?_
  · rw [a]; decide +kernel
  · rw [b]; decide +kernel
  · rw [a, b]; decide +kernel

/-! ### The boundary `d = 2k`: `r = 2`, `k` orthogonal equilateral triangles

Here `s = 1` and `T_D(1) = 0`, so the `B4` certificate gives `A = 0` and `C < 0`; it cannot work.
Parity repairs it: `P_j(-1) = (-1)^j`, so `M11 = 2` for even `j`, while for odd `j` both `M11` and
the off-diagonal entry vanish. -/

theorem boundary_A_zero (D : Rat) : tailA D 2 = 0 := by rw [tailA, tailT]; grind

theorem boundary_of_bounds {D : Nat} (hD : 2 ≤ D) {b e0 e2 : Rat} (hb : 3 ≤ b) (j : Nat)
    (h0 : (gegenbauerP D j 0).abs ≤ e0) (h2 : (gegenbauerP D j (-1 / 2)).abs ≤ e2)
    (hc : 0 ≤ 1 - 2 * e2 - (b - 3) * e0) (hd : b * e0 ^ 2 ≤ 1 - 2 * e2 - (b - 3) * e0) :
    EntriesPSD D j 2 b := by
  have l0 := (abs_le_iff.mp h0).1
  have l2 := (abs_le_iff.mp h2).1
  have q0 := sq_le_of_abs_le h0
  have m3 := Rat.mul_le_mul_of_nonneg_left (c := b - 3) l0 (by grind)
  have b2 : 1 - 2 * e2 - (b - 3) * e0 ≤ M22 D j 2 b := by rw [M22]; grind
  have m5 := Rat.mul_le_mul_of_nonneg_left (c := b) q0 (by grind)
  have hs : (-1 : Rat) / (2 - 1) = -1 := by decide +kernel
  have e : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
  refine ⟨?_, Rat.le_trans hc b2, ?_⟩
  · rcases e with e | e
    · rw [M11, hs, e, gegenbauer_neg_one_even hD]; decide +kernel
    · rw [M11, hs, e, gegenbauer_neg_one_odd hD]; decide +kernel
  · rcases e with e | e
    · have h11 : M11 D j 2 = 2 := by
        rw [M11, hs, e, gegenbauer_neg_one_even hD]; decide +kernel
      rw [shellDet, h11, M12sq]
      grind
    · have h11 : M11 D j 2 = 0 := by
        rw [M11, hs, e, gegenbauer_neg_one_odd hD]; decide +kernel
      have h00 : gegenbauerP D j 0 = 0 := by rw [e]; exact gegenbauer_zero_odd hD _
      rw [shellDet, h11, M12sq, h00]
      grind

/-- `d = 2k`, `k ≥ 3`, all `j ≥ 4`. -/
theorem boundary_tail {k : Nat} (hk : 3 ≤ k) (env : Laplace4 (2 * k - 1)) {j : Nat}
    (hj : 4 ≤ j) : EntriesPSD (2 * k - 1) j 2 (3 * ((k : Rat) - 1)) := by
  have hk' : (3 : Rat) ≤ k := cast_le hk
  have hD : 2 ≤ 2 * k - 1 := by omega
  have hDc : ((2 * k - 1 : Nat) : Rat) = 2 * (k : Rat) - 1 := by
    rw [cast_pred (by omega), Rat.natCast_mul]; rfl
  have e2 := one_sub_B4_eq_tailT hD (z := 2) (by decide)
  have hD5 : 5 ≤ ((2 * k - 1 : Nat) : Rat) := by rw [hDc]; grind
  have hbD : 3 * ((k : Rat) - 1) = 3 * (((2 * k - 1 : Nat) : Rat) - 1) / 2 := by
    rw [hDc]; grind
  have v0 := env j 0 hj (by decide) (by decide)
  have v2 := env j (-1 / 2) hj (by decide +kernel) (by decide +kernel)
  have e0 : (((2 * k - 1 : Nat) : Rat) ^ 2 - 1) * B4 (2 * k - 1) 0 = 3 := by
    rw [B4_at_zero]
    refine mul_div_self ?_
    have := Rat.mul_pos (show 0 < ((2 * k - 1 : Nat) : Rat) - 1 by grind)
      (show 0 < ((2 * k - 1 : Nat) : Rat) + 1 by grind)
    grind
  have hb3 : 3 ≤ 3 * ((k : Rat) - 1) := by grind
  have main : 0 ≤ (1 - 2 * B4 (2 * k - 1) (-1 / 2)
        - (3 * ((k : Rat) - 1) - 3) * B4 (2 * k - 1) 0)
      - 3 * ((k : Rat) - 1) * (B4 (2 * k - 1) 0) ^ 2 := by
    rw [hbD]
    clear hbD hDc v0 v2 hb3 env hD hk' hk
    generalize ((2 * k - 1 : Nat) : Rat) = E at *
    generalize B4 (2 * k - 1) (-1 / 2) = x2 at *
    generalize B4 (2 * k - 1) 0 = x0 at *
    rw [tailT] at e2
    have hK1 : 0 < (E - 1) * (E + 1) := Rat.mul_pos (by grind) (by grind)
    have hK : 0 < E ^ 2 - 1 := by grind
    have hp : 0 < 8 * (E ^ 2 - 1) ^ 2 := Rat.mul_pos (by decide) (Rat.pow_pos hK)
    refine nonneg_of_mul_nonneg hp ?_
    have e : 8 * (E ^ 2 - 1) ^ 2 * (1 - 2 * x2 - (3 * (E - 1) / 2 - 3) * x0
          - 3 * (E - 1) / 2 * x0 ^ 2)
        = (E ^ 2 - 1) * (2 ^ 3 * (E ^ 2 - 1) * (1 - 2 * x2))
          - 12 * (E - 3) * (E ^ 2 - 1) * ((E ^ 2 - 1) * x0)
          - 12 * (E - 1) * ((E ^ 2 - 1) * x0) ^ 2 := by grind
    rw [e, e2, e0]
    have h5 : 0 ≤ E - 5 := by grind
    have h6 : 0 ≤ E - 1 := by grind
    have hq : 0 ≤ (E - 1) * (7 * (E - 5) ^ 3 + 70 * (E - 5) ^ 2 + 201 * (E - 5) + 90) := by nonneg
    grind
  have hx0 : 0 ≤ B4 (2 * k - 1) 0 := B4_nonneg hD (by decide) (by decide)
  have hsq := Rat.mul_nonneg (show 0 ≤ 3 * ((k : Rat) - 1) by grind) (sq_nonneg (B4 (2 * k - 1) 0))
  exact boundary_of_bounds hD hb3 j v0 v2 (by grind) (by grind)

theorem four_two_low : EntriesPSD 3 4 2 3 ∧ EntriesPSD 3 5 2 3 ∧ EntriesPSD 3 6 2 3
    ∧ EntriesPSD 3 7 2 3 := by
  simp only [EntriesPSD]; decide +kernel

/-- `(d,k) = (4,2)`: two orthogonal triangles.  `det M_4 = 0` exactly, so no envelope that is strict
in degree 4 can succeed; degrees 4 to 7 are computed and degrees `≥ 8` use `B8`. -/
theorem four_two_tail (env : Laplace8 3) {j : Nat} (hj : 4 ≤ j) : EntriesPSD 3 j 2 3 := by
  obtain ⟨a, b, c, d⟩ := four_two_low
  by_cases h4 : j = 4
  · subst h4; exact a
  by_cases h5 : j = 5
  · subst h5; exact b
  by_cases h6 : j = 6
  · subst h6; exact c
  by_cases h7 : j = 7
  · subst h7; exact d
  have h8 : 8 ≤ j := by omega
  exact boundary_of_bounds (by decide) (by decide) j
    (env j _ h8 (by decide +kernel) (by decide +kernel))
    (env j _ h8 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

/-! ### `k = 1`: the regular simplex.  There is no `0`-shell; only `M11` matters. -/

theorem zeroShell_one (d : Nat) : zeroShell d 1 = 0 := by
  have h : ((1 : Nat) : Rat) = 1 := rfl
  rw [zeroShell, h]; grind

theorem ratio_one (d : Nat) : ratio d 1 = d := by
  have h := ratio_mul (d := d) (k := 1) (by decide)
  have h1 : ((1 : Nat) : Rat) = 1 := rfl
  rw [h1] at h; grind

/-- With `b = 0` the shell form has a single row. -/
theorem shellForm_no_zero_shell (D j : Nat) (r v1 v2 : Rat) :
    shellForm D j r 0 v1 v2 = r * M11 D j r * v1 ^ 2 := by
  rw [shellForm]; grind

/-- `d = 2`, `k = 1` (the triangle in the plane).  The stabilizer is `O(1)`, whose only characters
are trivial and sign: the entries are `1 + s = 2` and `1 - s = 0`. -/
theorem triangle_entries : 1 + (ratio 2 1 - 1) * 1 = 2 ∧ 1 + (ratio 2 1 - 1) * (-1) = 0 := by
  decide +kernel

/-- `d = 3`: `P_j(-1/2) = cos(2 pi j / 3)` takes only the values `1, -1/2`. -/
theorem chebyshev_period (j : Nat) :
    (gegenbauerP 2 j (-1 / 2) = 1 ∧ gegenbauerP 2 (j + 1) (-1 / 2) = -1 / 2)
    ∨ (gegenbauerP 2 j (-1 / 2) = -1 / 2 ∧ gegenbauerP 2 (j + 1) (-1 / 2) = -1 / 2)
    ∨ (gegenbauerP 2 j (-1 / 2) = -1 / 2 ∧ gegenbauerP 2 (j + 1) (-1 / 2) = 1) := by
  induction j with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ n ih =>
    have h := gegenbauer_chebyshev n (-1 / 2)
    rcases ih with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at h
    · exact Or.inr (Or.inl ⟨b, by rw [h]; decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨b, by rw [h]; decide +kernel⟩)
    · exact Or.inl ⟨b, by rw [h]; decide +kernel⟩

/-- Regular simplex, `d = 3`: all degrees, with no envelope hypothesis. -/
theorem simplex_three (j : Nat) : 0 ≤ M11 2 j 3 := by
  have hs : (-1 : Rat) / (3 - 1) = -1 / 2 := by decide +kernel
  rw [M11, hs]
  rcases chebyshev_period j with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] <;> decide +kernel

/-- Regular simplex, `d = 4`. -/
theorem simplex_four (env : Laplace8 3) {j : Nat} (hj : 4 ≤ j) : 0 ≤ M11 3 j 4 := by
  by_cases h4 : j = 4
  · subst h4; decide +kernel
  by_cases h5 : j = 5
  · subst h5; decide +kernel
  by_cases h6 : j = 6
  · subst h6; decide +kernel
  by_cases h7 : j = 7
  · subst h7; decide +kernel
  have h8 : 8 ≤ j := by omega
  have h := (abs_le_iff.mp (env j (-1 / (4 - 1)) h8 (by decide +kernel) (by decide +kernel))).1
  have hv : B8 3 (-1 / (4 - 1)) ≤ 1 / 3 := by decide +kernel
  rw [M11]; grind

/-- Regular simplex, `d ≥ 5`: here `A = D (D^2 - 1)(D^2 - 3D - 2) ≥ 0`. -/
theorem simplex_tail {d : Nat} (hd : 5 ≤ d) (env : Laplace4 (d - 1)) {j : Nat} (hj : 4 ≤ j) :
    0 ≤ M11 (d - 1) j (d : Rat) := by
  have hd' : (5 : Rat) ≤ d := cast_le hd
  have hc := cast_pred (d := d) (by omega)
  have hD : 2 ≤ d - 1 := by omega
  have i1 := neg_inv_mem (z := (d : Rat) - 1) (by grind)
  have h := (abs_le_iff.mp (env j _ hj i1.1 i1.2)).1
  have e := one_sub_B4_eq_tailT hD (z := (d : Rat) - 1) (by grind)
  rw [M11]
  rw [hc] at e
  have hT : 0 ≤ tailT ((d : Rat) - 1) ((d : Rat) - 1) := by
    have h4 : 0 ≤ (d : Rat) - 5 := by grind
    have e4 : tailT ((d : Rat) - 1) ((d : Rat) - 1)
        = (((d : Rat) - 5) + 4) * (((d : Rat) - 5) + 3) * (((d : Rat) - 5) + 5)
          * (((d : Rat) - 5) ^ 2 + 5 * ((d : Rat) - 5) + 2) := by rw [tailT]; grind
    rw [e4]; nonneg
  have hK1 : 0 < ((d : Rat) - 2) * (d : Rat) := Rat.mul_pos (by grind) (by grind)
  have hK : 0 < ((d : Rat) - 1) ^ 3 * (((d : Rat) - 1) ^ 2 - 1) :=
    Rat.mul_pos (Rat.pow_pos (by grind)) (by grind)
  rw [← e] at hT
  have h1 := nonneg_of_mul_nonneg hK hT
  have h2 := Rat.mul_le_mul_of_nonneg_left (c := (d : Rat) - 1) h (by grind)
  grind

/-! ## Assembly: every rooted constraint, every `1 ≤ k ≤ d/2`, every degree -/

/-- The three Laplace envelopes used by the assembly. -/
def LaplaceEnvelopes (D : Nat) : Prop := Laplace4 D ∧ Laplace6 D ∧ Laplace8 D

/-- **Theorem 2, positive direction.**  For `d ≥ 3`, `1 ≤ k`, `2k ≤ d` and every degree `j`, the
rooted form of the fractional triple table is nonnegative.  The Laplace envelope for `S^(d-2)` is
the only hypothesis that is not elementary algebra. -/
theorem rooted_forms_nonneg {d k : Nat} (hd : 3 ≤ d) (hk : 1 ≤ k) (h2k : 2 * k ≤ d)
    (env : LaplaceEnvelopes (d - 1)) (j : Nat) (v1 v2 : Rat) :
    0 ≤ shellForm (d - 1) j (ratio d k) (zeroShell d k) v1 v2 := by
  obtain ⟨env4, env6, env8⟩ := env
  have hk' : (1 : Rat) ≤ k := cast_le hk
  have hD : 2 ≤ d - 1 := by omega
  have hr2 := two_le_ratio hk h2k
  have hr1 : 1 < ratio d k := by grind
  have hrk : ((d - 1 : Nat) : Rat) + 1 = ratio d k * k := by
    rw [cast_pred (by omega), ratio_mul hk]; grind
  have hb : zeroShell d k = ((k : Rat) - 1) * (ratio d k + 1) := rfl
  have hb0 : 0 ≤ zeroShell d k := by rw [hb]; exact Rat.mul_nonneg (by grind) (by grind)
  have hr0 : 0 ≤ ratio d k := by grind
  by_cases j0 : j = 0
  · subst j0; rw [shellForm_zero]; exact sq_nonneg _
  by_cases j1 : j = 1
  · subst j1
    obtain ⟨a, b, c⟩ := degree_one_vanishes (d - 1) hr1 (zeroShell d k)
    refine shellForm_nonneg hr0 hb0 ⟨?_, ?_, ?_⟩ v1 v2
    · rw [a]; exact Rat.le_refl
    · rw [b]; exact Rat.le_refl
    · rw [shellDet, a, b, c]; decide +kernel
  by_cases j2 : j = 2
  · subst j2
    obtain ⟨a, b, c⟩ := degree_two_psd hD hr1 hk' hrk hb
    exact shellForm_nonneg hr0 hb0 ⟨a, b, by rw [c]; exact Rat.le_refl⟩ v1 v2
  by_cases j3 : j = 3
  · subst j3
    exact shellForm_nonneg hr0 hb0 ((degree_three_psd_iff hD hr1 _).mpr hr2) v1 v2
  have hj : 4 ≤ j := by omega
  by_cases k1 : k = 1
  · subst k1
    rw [zeroShell_one, shellForm_no_zero_shell, ratio_one]
    refine Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg ?_) (sq_nonneg _)
    by_cases d3 : d = 3
    · subst d3; exact simplex_three j
    by_cases d4 : d = 4
    · subst d4; exact simplex_four env8 hj
    exact simplex_tail (by omega) env4 hj
  by_cases hbd : d = 2 * k
  · have hr : ratio d k = 2 := by
      have h := ratio_mul (d := d) hk
      have h2 : (d : Rat) = 2 * k := by rw [hbd, Rat.natCast_mul]; rfl
      rw [h2] at h
      have h3 : (ratio d k - 2) * (k : Rat) = 0 := by grind
      rcases Rat.mul_eq_zero.mp h3 with h4 | h4 <;> grind
    have hbz : zeroShell d k = 3 * ((k : Rat) - 1) := by rw [hb, hr]; grind
    refine shellForm_nonneg hr0 hb0 ?_ v1 v2
    rw [hr, hbz]
    by_cases k2 : k = 2
    · subst k2
      subst hbd
      have e : 3 * (((2 : Nat) : Rat) - 1) = 3 := by decide +kernel
      rw [e]
      exact four_two_tail env8 hj
    · subst hbd
      exact boundary_tail (by omega) env4 hj
  by_cases h52 : d = 5 ∧ k = 2
  · obtain ⟨h5, h2⟩ := h52
    subst h5; subst h2
    refine shellForm_nonneg hr0 hb0 ?_ v1 v2
    rw [params_five_two.1, params_five_two.2]
    exact five_two_tail env6 hj
  exact shellForm_nonneg hr0 hb0 (tail_generic (by omega) env4 hj) v1 v2

/-- The same statement for the triple table itself: all rooted kernels of the table are PSD on
test functions of the shell value that vanish at the root. -/
theorem tripleTable_rooted_psd {d k : Nat} (hd : 3 ≤ d) (hk : 1 ≤ k) (h2k : 2 * k ≤ d)
    (env : LaplaceEnvelopes (d - 1)) (j : Nat) (phi : Rat → Rat) (h1 : phi 1 = 0) :
    0 ≤ expect (tripleTable (ratio d k) (zeroShell d k))
      (fun p => phi p.1 * phi p.2.1 * rootedKernel (d - 1) j p.1 p.2.1 p.2.2) := by
  have hr2 := two_le_ratio hk h2k
  rw [shellForm_eq_table (by omega) j (by grind) _ phi h1]
  exact rooted_forms_nonneg hd hk h2k env j _ _

/-- The table's pair marginal attains the Welch value `W = N^2/d`. -/
theorem tripleTable_attains_welch {d k : Nat} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ((d : Rat) + k) * expect [(1, 1), (ratio d k, -1 / ratio d k), (zeroShell d k, 0)]
      (fun t => t ^ 2) = welchValue d k := by
  have hd' : (1 : Rat) ≤ d := cast_le hd
  have hk' : (1 : Rat) ≤ k := cast_le hk
  have hr := ratio_mul (d := d) hk
  have hr0 : ratio d k ≠ 0 := by intro h; rw [h] at hr; grind
  have h1 := Rat.mul_inv_cancel (ratio d k) hr0
  have h2 := Rat.mul_inv_cancel (d : Rat) (by grind)
  have h3 : (ratio d k)⁻¹ = k * (d : Rat)⁻¹ := Rat.inv_eq_of_mul_eq_one (by
    rw [← Rat.mul_assoc, hr, h2])
  simp only [expect, welchValue, Rat.div_def]
  have e : ratio d k * (-1 * (ratio d k)⁻¹) ^ 2 = (ratio d k)⁻¹ := by
    generalize (ratio d k)⁻¹ = i at *; grind
  rw [e, h3]
  grind

end SphericalSDP
