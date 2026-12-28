import QldpcKunneth.LiftedProduct

/-!
# The dimension of a cyclic two-block code

For polynomials `a` and `b` and a length `L`, the checks are `[A | B]` and `[Bᵀ | Aᵀ]` with `A` and
`B` the circulant matrices of `a` and `b`. The logical dimension is twice the degree of
`gcd(a, b, t ^ L - 1)`, for every `L ≥ 1`. No assumption on the parity of `L` is needed.
-/

namespace QldpcKunneth
open Poly Cyc

/-! ## Circulant matrices -/

/-- The circulant matrix of a polynomial, reduced modulo `t ^ L - 1`. -/
def circ (L : Nat) (a : Poly) : Matrix (Fin L) (Fin L) Bool := circulant (ofPoly L a)

/-- The polynomial `t ^ L a(1/t)` reduced modulo `t ^ L - 1`. -/
def antipode (L : Nat) (a : Poly) : Poly := toPoly (star (ofPoly L a))

/-- The common divisor of `a`, `b` and `t ^ L - 1`. -/
def common (L : Nat) (a b : Poly) : Poly := gcd (gcd a b) (modulus L)

section
variable {L : Nat} (hL : 0 < L)

theorem circ_apply (a : Poly) (i j : Fin L) :
    circ L a i j = coeff (rem a (modulus L)) (i - j).val := rfl

theorem common_dvd_modulus (a b : Poly) : common L a b ∣ modulus L := gcd_dvd_right _ _

theorem dvd_common_iff {d a b : Poly} : d ∣ common L a b ↔ d ∣ a ∧ d ∣ b ∧ d ∣ modulus L := by
  rw [common, dvd_gcd_iff, dvd_gcd_iff, and_assoc]

theorem common_self (a : Poly) : common L a a = gcd a (modulus L) := by
  rw [common, gcd_eq_left (dvd_refl a)]

include hL

theorem common_ne_zero (a b : Poly) : common L a b ≠ 0 :=
  ne_zero_of_dvd (modulus_ne_zero hL) (common_dvd_modulus a b)

theorem deg_common_le (a b : Poly) : deg (common L a b) ≤ L := by
  have := deg_le_of_dvd (modulus_ne_zero hL) (common_dvd_modulus (L := L) a b)
  rwa [deg_modulus hL] at this

/-- Every divisor of `t ^ L - 1` has constant term one, so `t` does not divide it. -/
theorem constant_term_of_dvd {d : Poly} (h : d ∣ modulus L) : coeff d 0 = true := by
  obtain ⟨e, he⟩ := h
  have h1 : coeff (modulus L) 0 = true := by
    rw [coeff_modulus, decide_eq_false (Nat.ne_of_gt hL)]; rfl
  have h2 : ∀ p q : Poly, coeff (p * q) 0 = (coeff p 0 && coeff q 0) := fun p q => by
    induction p using cons_induction with
    | h0 => rfl
    | h b p _ =>
      rw [cons_mul, coeff_add, coeff_cons_zero, coeff_cons_zero]
      cases b
      · rfl
      · exact add_zero (coeff q 0)
  rw [he, h2] at h1
  exact (Bool.and_eq_true_iff.mp h1).1

theorem circ_add (a b : Poly) (i j : Fin L) : circ L (a + b) i j = circ L a i j + circ L b i j := by
  rw [circ, ofPoly_add hL]; rfl

theorem circ_mul (a b : Poly) : mulMat (circ L a) (circ L b) = circ L (a * b) := by
  rw [circ, circ, circulant_mul, ← ofPoly_mul hL]; rfl

theorem circ_eq_iff {a b : Poly} : circ L a = circ L b ↔ modulus L ∣ a + b :=
  Iff.trans ⟨circulant_injective, fun h => by rw [circ, h]; rfl⟩ (ofPoly_eq_iff hL)

/-- The transpose of a circulant matrix is the circulant matrix of the antipode. -/
theorem circ_transpose (a : Poly) : transpose (circ L a) = circ L (antipode L a) := by
  rw [circ, circulant_transpose, circ, antipode, ofPoly_toPoly hL]; rfl

omit hL in
theorem antipode_coeff (a : Poly) (i : Fin L) :
    coeff (antipode L a) i.val = coeff (rem a (modulus L)) (opp i).val :=
  coeff_toPoly _ i

theorem antipode_antipode (a : Poly) : antipode L (antipode L a) = rem a (modulus L) := by
  rw [antipode, antipode, ofPoly_toPoly hL, star_star, toPoly_ofPoly hL]

/-! ## Ideals and annihilators -/

/-- An element of the ring lies in the ideal of a divisor of `t ^ L - 1` in dimension
`L - deg d`. -/
theorem hasDim_ideal {d : Poly} (hd : d ∣ modulus L) :
    HasDim (fun v : Cyc L => d ∣ toPoly v) (L - deg d) := by
  have hle := deg_le_of_dvd (modulus_ne_zero hL) hd
  rw [deg_modulus hL] at hle
  have h := hasDim_multiples (ne_zero_of_dvd (modulus_ne_zero hL) hd) (L - deg d)
  rw [Nat.add_sub_cancel' hle] at h
  refine h.equiv (ofPoly_isAdd hL) toPoly_isAdd (fun p hp => ?_)
    fun v hv => ⟨⟨hv, size_toPoly v⟩, ofPoly_toPoly hL v⟩
  have e : toPoly (ofPoly L p) = p := by
    rw [toPoly_ofPoly hL]
    refine rem_unique (modulus_ne_zero hL) (by rw [add_self]; exact dvd_zero _) ?_
    rw [size_modulus hL]; exact Nat.lt_succ_of_le hp.2
  exact ⟨by rw [e]; exact hp.1, e⟩

theorem ofPoly_mul_eq_zero (a : Poly) (v : Cyc L) :
    ofPoly L a * v = 0 ↔ modulus L ∣ a * toPoly v := by
  have e : ofPoly L a * v = ofPoly L (a * toPoly v) := by rw [ofPoly_mul hL, ofPoly_toPoly hL]
  rw [e, ← (ofPoly_isAdd hL).map_zero, ofPoly_eq_iff hL, add_zero]

/-- The elements killed by both `a` and `b` have dimension `deg gcd(a, b, t ^ L - 1)`. -/
theorem hasDim_annihilator (a b : Poly) :
    HasDim (fun v : Cyc L => ofPoly L a * v = 0 ∧ ofPoly L b * v = 0) (deg (common L a b)) := by
  obtain ⟨h, hh⟩ := common_dvd_modulus (L := L) a b
  have hg := common_ne_zero hL a b
  have hh0 : h ≠ 0 := fun e => modulus_ne_zero hL (by rw [hh, e, mul_zero])
  have hd : L - deg h = deg (common L a b) := by
    have := deg_mul hg hh0
    rw [← hh, deg_modulus hL] at this
    exact sub_of_add this.symm
  rw [← hd]
  refine (hasDim_ideal hL (d := h) ⟨common L a b, hh.trans (mul_comm _ _)⟩).congr fun v => ?_
  rw [ofPoly_mul_eq_zero hL, ofPoly_mul_eq_zero hL]
  constructor
  · rintro ⟨u, hu⟩
    have key : ∀ c, common L a b ∣ c → modulus L ∣ c * toPoly v := by
      rintro _ ⟨w, rfl⟩
      refine ⟨w * u, ?_⟩
      rw [hu]
      conv => rhs; rw [hh]
      simp only [mul_assoc, mul_left_comm]
    exact ⟨key a (dvd_common_iff.mp (dvd_refl _)).1, key b (dvd_common_iff.mp (dvd_refl _)).2.1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, y, hxy⟩ := bezout (gcd a b) (modulus L)
    obtain ⟨x', y', hxy'⟩ := bezout a b
    have e : common L a b * toPoly v =
        (x * x') * (a * toPoly v) + (x * y') * (b * toPoly v) + (y * toPoly v) * modulus L := by
      rw [common, hxy, hxy']
      simp only [mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm]
    have h3 : modulus L ∣ common L a b * toPoly v := by
      rw [e]
      exact dvd_add (dvd_add (dvd_mul_left _ h1) (dvd_mul_left _ h2))
        (dvd_mul_left _ (dvd_refl _))
    obtain ⟨u, hu⟩ := h3
    refine ⟨u, mul_left_cancel hg ?_⟩
    rw [hu]
    conv => lhs; rw [hh]
    exact mul_assoc _ _ _

/-- **Kernel dimension** of a circulant matrix. -/
theorem hasDim_ker_circ (a : Poly) : HasDim (Ker (circ L a)) (deg (gcd a (modulus L))) := by
  rw [← common_self]
  exact (hasDim_annihilator hL a a).congr fun v => ⟨And.left, fun h => ⟨h, h⟩⟩

/-- **Rank** of a circulant matrix. -/
theorem rank_circ (a : Poly) : rank (circ L a) = L - deg (gcd a (modulus L)) := by
  have h := rank_add_of_ker (hasDim_ker_circ hL a)
  rw [card_fin] at h
  exact (sub_of_add_left h).symm

end

/-! ## The two-block code -/

section
variable {ι κ κ' : Type}

/-- Two matrices side by side. -/
def hcat (M : Matrix ι κ Bool) (N : Matrix ι κ' Bool) : Matrix ι (κ ⊕ κ') Bool
  | i, .inl j => M i j
  | i, .inr j => N i j

end

/-- The X checks `[A | B]`. -/
def bicycleX (L : Nat) (a b : Poly) : Matrix (Fin L) (Fin L ⊕ Fin L) Bool :=
  hcat (circ L a) (circ L b)

/-- The Z checks `[Bᵀ | Aᵀ]`. -/
def bicycleZ (L : Nat) (a b : Poly) : Matrix (Fin L) (Fin L ⊕ Fin L) Bool :=
  hcat (transpose (circ L b)) (transpose (circ L a))

/-- **Orthogonality** for every length and every pair of polynomials. -/
theorem bicycle_orthogonal (L : Nat) (a b : Poly) :
    mulMat (bicycleX L a b) (transpose (bicycleZ L a b)) = 0 := funext fun i => funext fun k => by
  show sum _ = 0
  rw [sum_sumType]
  show mulMat (circulant (ofPoly L a)) (circulant (ofPoly L b)) i k +
    mulMat (circulant (ofPoly L b)) (circulant (ofPoly L a)) i k = 0
  rw [circulant_mul, circulant_mul, mul_comm (ofPoly L b), add_self]

section
variable {L : Nat} (hL : 0 < L)
include hL

/-- The image of `[A | B]` is the ideal generated by `gcd(a, b, t ^ L - 1)`. -/
theorem image_bicycleX (a b : Poly) (v : Cyc L) :
    Im (bicycleX L a b) v ↔ common L a b ∣ toPoly v := by
  have hval : ∀ x : Fin L ⊕ Fin L → Bool, mulVec (bicycleX L a b) x =
      (ofPoly L a * (fun i => x (.inl i) : Cyc L) + ofPoly L b * (fun i => x (.inr i) : Cyc L) :
        Cyc L) := fun x => funext fun i => sum_sumType _
  constructor
  · rintro ⟨x, hx⟩
    rw [hval] at hx
    generalize (fun i => x (.inl i) : Cyc L) = y at hx
    generalize (fun i => x (.inr i) : Cyc L) = z at hx
    have h1 : ofPoly L (a * toPoly y + b * toPoly z) = v := by
      rw [ofPoly_add hL, ofPoly_mul hL, ofPoly_mul hL, ofPoly_toPoly hL, ofPoly_toPoly hL]
      exact hx
    have h2 := dvd_toPoly_ofPoly hL (a * toPoly y + b * toPoly z)
    rw [h1] at h2
    obtain ⟨ha, hb, hm⟩ := dvd_common_iff.mp (dvd_refl (common L a b))
    have := dvd_add (dvd_add (dvd_mul_right (toPoly y) ha) (dvd_mul_right (toPoly z) hb))
      (dvd_trans hm h2)
    rwa [add_self_left] at this
  · rintro ⟨w, hw⟩
    obtain ⟨x, y, hxy⟩ := bezout (gcd a b) (modulus L)
    obtain ⟨x', y', hxy'⟩ := bezout a b
    refine ⟨fun
      | .inl i => ofPoly L (x * x' * w) i
      | .inr i => ofPoly L (x * y' * w) i, ?_⟩
    rw [hval]
    show ofPoly L a * ofPoly L (x * x' * w) + ofPoly L b * ofPoly L (x * y' * w) = v
    rw [← ofPoly_mul hL, ← ofPoly_mul hL, ← ofPoly_add hL, ← ofPoly_toPoly hL v,
      ofPoly_eq_iff hL, hw]
    refine ⟨y * w, ?_⟩
    rw [common, hxy, hxy']
    simp only [mul_add, mul_assoc, mul_comm, mul_left_comm]
    xor_ring

/-- **Rank of the X checks.** -/
theorem rank_bicycleX (a b : Poly) :
    rank (bicycleX L a b) = L - deg (common L a b) :=
  rank_eq_of_im ((hasDim_ideal hL (common_dvd_modulus a b)).congr fun v =>
    (image_bicycleX hL a b v).symm)

theorem hasDim_ker_transpose_bicycleZ (a b : Poly) :
    HasDim (Ker (transpose (bicycleZ L a b))) (deg (common L a b)) :=
  (hasDim_annihilator hL a b).congr fun v => by
    show _ ↔ mulVec _ v = 0
    rw [sumType_vec_eq_zero]
    exact ⟨fun h => ⟨congrFun h.2, congrFun h.1⟩, fun h => ⟨funext h.2, funext h.1⟩⟩

/-- **Rank of the Z checks.** -/
theorem rank_bicycleZ (a b : Poly) :
    rank (bicycleZ L a b) = L - deg (common L a b) := by
  have h := rank_add_of_ker (hasDim_ker_transpose_bicycleZ hL a b)
  rw [card_fin, rank_transpose] at h
  exact (sub_of_add_left h).symm

/-- Passing to antipodes does not change the degree of the common divisor. -/
theorem deg_common_antipode (a b : Poly) :
    deg (common L (antipode L b) (antipode L a)) = deg (common L a b) := by
  have h1 := rank_bicycleX hL (antipode L b) (antipode L a)
  rw [bicycleX, ← circ_transpose hL, ← circ_transpose hL] at h1
  have h2 := h1.symm.trans (rank_bicycleZ hL a b)
  have e1 := Nat.sub_add_cancel (deg_common_le hL (antipode L b) (antipode L a))
  have e2 := Nat.sub_add_cancel (deg_common_le hL a b)
  rw [h2] at e1
  exact Nat.add_left_cancel (e1.trans e2.symm)

/-- **The dimension law.** For every `L ≥ 1` and all polynomials `a` and `b`, the two-block code of
length `2 L` has exactly `2 deg gcd(a, b, t ^ L - 1)` logical qubits. -/
theorem bicycle_dimension (a b : Poly) :
    2 * L - rank (bicycleX L a b) - rank (bicycleZ L a b) =
      2 * deg (gcd (gcd a b) (modulus L)) := by
  have h := Nat.sub_add_cancel (deg_common_le hL a b)
  rw [rank_bicycleX hL, rank_bicycleZ hL]
  show _ = 2 * deg (common L a b)
  generalize deg (common L a b) = g at h ⊢
  generalize L - g = r at h ⊢
  rw [← h, Nat.mul_add, Nat.two_mul r, Nat.sub_sub, Nat.add_sub_cancel_left]

/-- The same law for the logical space itself: cycles of the X checks modulo the row space of the
Z checks. -/
theorem bicycle_homology (a b : Poly) :
    HasQuotDim (Ker (bicycleX L a b)) (Im (transpose (bicycleZ L a b)))
      (2 * deg (gcd (gcd a b) (modulus L))) := by
  have h := (css_dimension (bicycle_orthogonal L a b)).2
  rw [logicalQubits, card_sum, card_fin, ← Nat.two_mul, bicycle_dimension hL] at h
  exact h

end

end QldpcKunneth
