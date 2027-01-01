import FmmRigidity.IntBridge

/-!
# Bézout identities and the normalizer of `M_n(ℤ)` in `GL_n(ℚ)`

Core `Nat.gcd` lemmas use `Classical.choice` in Lean 4.37.1, so we run our own extended
Euclidean algorithm. From it: every finite family of integers has a common divisor that is an
integer combination of the family. This gives the normalizer lemma: if `X ∈ GL_n(ℚ)` and
`X_{ir} (X⁻¹)_{sj} ∈ ℤ` for all `i, r, s, j` (equivalently `X E_{rs} X⁻¹ ∈ M_n(ℤ)` for every
matrix unit), then `X` is a nonzero rational multiple of a matrix in `GL_n(ℤ)`.
-/

set_option linter.unusedSimpArgs false

namespace FmmRigidity

open CRing

/-! ### Extended Euclid -/

/-- Extended Euclid with fuel. Returns `(g, x, y)` with `x * a + y * b = g`. -/
def egcd : Nat → Nat → Nat → Nat × Int × Int
  | 0, a, _ => (a, 1, 0)
  | _ + 1, a, 0 => (a, 1, 0)
  | f + 1, a, b + 1 =>
    let r := egcd f (b + 1) (a % (b + 1))
    (r.1, r.2.2, r.2.1 - ((a / (b + 1) : Nat) : Int) * r.2.2)

theorem int_cancel (c d e : Int) : c + d + (e - c) = d + e := by
  rw [Int.add_comm c d, Int.add_assoc, ← Int.add_sub_assoc, Int.add_comm c e, Int.add_sub_cancel]

theorem egcd_bezout : ∀ (f a b : Nat),
    (egcd f a b).2.1 * (a : Int) + (egcd f a b).2.2 * (b : Int) = ((egcd f a b).1 : Int)
  | 0, a, b => by simp only [egcd, Int.one_mul, Int.zero_mul, Int.add_zero]
  | _ + 1, a, 0 => by simp only [egcd, Int.one_mul, Int.zero_mul, Int.add_zero]
  | f + 1, a, b + 1 => by
    have ih := egcd_bezout f (b + 1) (a % (b + 1))
    simp only [egcd]
    generalize egcd f (b + 1) (a % (b + 1)) = r at ih ⊢
    obtain ⟨g, x, y⟩ := r
    simp only at ih ⊢
    have hdiv : (a : Int) = ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int)
        + ((a % (b + 1) : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
    rw [hdiv, Int.mul_add, Int.sub_mul, ← ih]
    have e : y * (((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int))
        = ((a / (b + 1) : Nat) : Int) * y * ((b + 1 : Nat) : Int) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [e, int_cancel, Int.add_comm]

theorem egcd_dvd : ∀ (f a b : Nat), b < f → (egcd f a b).1 ∣ a ∧ (egcd f a b).1 ∣ b
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, a, 0, _ => ⟨⟨1, (Nat.mul_one a).symm⟩, ⟨0, (Nat.mul_zero a).symm⟩⟩
  | f + 1, a, b + 1, h => by
    have hlt : a % (b + 1) < f :=
      Nat.lt_of_lt_of_le (Nat.mod_lt a (Nat.succ_pos b)) (Nat.le_of_lt_succ h)
    have ih := egcd_dvd f (b + 1) (a % (b + 1)) hlt
    simp only [egcd]
    obtain ⟨⟨c, hc⟩, ⟨e, he⟩⟩ := ih
    refine ⟨⟨c * (a / (b + 1)) + e, ?_⟩, ⟨c, hc⟩⟩
    rw [Nat.mul_add, ← Nat.mul_assoc, ← hc, ← he, Nat.div_add_mod]

/-- Bézout for two integers. -/
theorem bezout2 (a b : Int) : ∃ g x y : Int, x * a + y * b = g ∧ g ∣ a ∧ g ∣ b := by
  let r := egcd (b.natAbs + 1) a.natAbs b.natAbs
  have hb := egcd_bezout (b.natAbs + 1) a.natAbs b.natAbs
  have hd := egcd_dvd (b.natAbs + 1) a.natAbs b.natAbs (Nat.lt_succ_self _)
  have da : (r.1 : Int) ∣ a := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd.1)
  have db : (r.1 : Int) ∣ b := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd.2)
  have sa : ∃ s : Int, s * a = (a.natAbs : Int) := by
    cases Int.natAbs_eq a with
    | inl h => exact ⟨1, by rw [Int.one_mul]; exact h⟩
    | inr h => exact ⟨-1, by rw [Int.neg_mul, Int.one_mul, Int.neg_eq_comm]; exact h.symm⟩
  have sb : ∃ s : Int, s * b = (b.natAbs : Int) := by
    cases Int.natAbs_eq b with
    | inl h => exact ⟨1, by rw [Int.one_mul]; exact h⟩
    | inr h => exact ⟨-1, by rw [Int.neg_mul, Int.one_mul, Int.neg_eq_comm]; exact h.symm⟩
  obtain ⟨s, hs⟩ := sa
  obtain ⟨t, ht⟩ := sb
  refine ⟨r.1, r.2.1 * s, r.2.2 * t, ?_, da, db⟩
  rw [Int.mul_assoc, Int.mul_assoc, hs, ht]
  exact hb

/-- Sum of integers over `Fin n`. -/
def isum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + isum n (fun i => f i.succ)

theorem isum_succ (n : Nat) (f : Fin (n + 1) → Int) :
    isum (n + 1) f = f 0 + isum n (fun i => f i.succ) := rfl

theorem isum_eq_sumF (n : Nat) (f : Fin n → Int) : isum n f = sumF n f := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (f 0 + ·) (ih _)

theorem mul_isum (n : Nat) (c : Int) (f : Fin n → Int) :
    c * isum n f = isum n (fun i => c * f i) := by
  induction n with
  | zero => exact Int.mul_zero c
  | succ n ih =>
    show c * (f 0 + isum n (fun i => f i.succ)) = c * f 0 + isum n (fun i => c * f i.succ)
    rw [Int.mul_add, ih]

theorem isum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) : isum n f = isum n g := by
  have : f = g := funext h
  rw [this]

/-- Bézout for a finite family. -/
theorem bezout_fin : ∀ (k : Nat) (f : Fin k → Int),
    ∃ g : Int, ∃ c : Fin k → Int, isum k (fun i => c i * f i) = g ∧ ∀ i, g ∣ f i
  | 0, _ => ⟨0, fun _ => 0, rfl, fun i => i.elim0⟩
  | k + 1, f => by
    obtain ⟨g', c', hsum, hdvd⟩ := bezout_fin k (fun i => f i.succ)
    obtain ⟨g, x, y, hxy, hg0, hg'⟩ := bezout2 (f 0) g'
    refine ⟨g, fun i => Fin.cases (motive := fun _ => Int) x (fun i => y * c' i) i, ?_, ?_⟩
    · rw [isum_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [← hxy, ← hsum, mul_isum]
      exact congrArg (x * f 0 + ·) (isum_congr fun i => Int.mul_assoc _ _ _)
    · intro i
      cases i using Fin.cases with
      | zero => exact hg0
      | succ i => exact Int.dvd_trans hg' (hdvd i)

/-- Bézout for a matrix of integers. -/
theorem bezout_mat : ∀ (k m : Nat) (F : Fin k → Fin m → Int),
    ∃ g : Int, ∃ c : Fin k → Fin m → Int,
      isum k (fun i => isum m (fun j => c i j * F i j)) = g ∧ ∀ i j, g ∣ F i j
  | 0, _, _ => ⟨0, fun _ _ => 0, rfl, fun i => i.elim0⟩
  | k + 1, m, F => by
    obtain ⟨g', c', hsum, hdvd⟩ := bezout_mat k m (fun i => F i.succ)
    obtain ⟨g0, c0, hsum0, hdvd0⟩ := bezout_fin m (F 0)
    obtain ⟨g, x, y, hxy, hg0, hg'⟩ := bezout2 g0 g'
    refine ⟨g, fun i j => Fin.cases (motive := fun _ => Int) (x * c0 j) (fun i => y * c' i j) i,
      ?_, ?_⟩
    · rw [isum_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [← hxy, ← hsum, ← hsum0, mul_isum, mul_isum]
      congr 1
      · exact isum_congr fun j => Int.mul_assoc _ _ _
      · exact isum_congr fun i => by
          rw [mul_isum]; exact isum_congr fun j => Int.mul_assoc _ _ _
    · intro i j
      cases i using Fin.cases with
      | zero => exact Int.dvd_trans hg0 (hdvd0 j)
      | succ i => exact Int.dvd_trans hg' (hdvd i j)

/-! ### Finite choice -/

theorem fin_choice {α : Type} (a0 : α) : ∀ (k : Nat) (P : Fin k → α → Prop),
    (∀ i, ∃ a, P i a) → ∃ f : Fin k → α, ∀ i, P i (f i) := by
  intro k
  induction k with
  | zero => intro P _; exact ⟨fun _ => a0, fun i => i.elim0⟩
  | succ k ih =>
    intro P h
    obtain ⟨b, hb⟩ := h 0
    obtain ⟨f, hf⟩ := ih (fun i a => P i.succ a) (fun i => h i.succ)
    refine ⟨fun i => Fin.cases (motive := fun _ => α) b f i, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => simp only [Fin.cases_zero]; exact hb
    | succ i => simp only [Fin.cases_succ]; exact hf i

theorem mat_choice {k m : Nat} {P : Fin k → Fin m → Int → Prop} (h : ∀ i j, ∃ a, P i j a) :
    ∃ A : Mat k m Int, ∀ i j, P i j (A i j) := by
  have h1 : ∀ i, ∃ row : Fin m → Int, ∀ j, P i j (row j) :=
    fun i => fin_choice 0 m _ (h i)
  obtain ⟨A, hA⟩ := fin_choice (fun _ => 0) k _ h1
  exact ⟨A, hA⟩

/-! ### Common denominators in `Q` -/

namespace Q

theorem exists_frac (q : Q) : ∃ (a : Int) (d : Nat), q = ofInt a * inv d := by
  induction q using ind
  rename_i x
  obtain ⟨a, D, hD⟩ := x
  cases D with
  | zero => exact absurd hD (Nat.lt_irrefl 0)
  | succ d =>
    refine ⟨a, d, sound ?_⟩
    simp only [Frac.mul, Int.mul_one, Nat.one_mul]

theorem inv_split (d e : Nat) : inv d = ofInt ((e + 1 : Nat) : Int) * inv (d * e + d + e) := by
  apply sound
  simp only [Frac.mul, Int.mul_one, Nat.one_mul, Int.one_mul]
  rw [← Int.natCast_mul]
  congr 1
  simp only [Nat.succ_mul, Nat.mul_succ, Nat.mul_comm e d, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

theorem inv_split' (d e : Nat) : inv e = ofInt ((d + 1 : Nat) : Int) * inv (d * e + d + e) := by
  have h : d * e + d + e = e * d + e + d := by
    rw [Nat.mul_comm, Nat.add_assoc, Nat.add_comm d e, ← Nat.add_assoc]
  rw [h]; exact inv_split e d

theorem rescale (a : Int) (d e : Nat) :
    ofInt a * inv d = ofInt (a * ((e + 1 : Nat) : Int)) * inv (d * e + d + e) := by
  rw [inv_split d e, ofInt_mul, CRing.mul_assoc]

theorem rescale' (a : Int) (d e : Nat) :
    ofInt a * inv e = ofInt (a * ((d + 1 : Nat) : Int)) * inv (d * e + d + e) := by
  rw [inv_split' d e, ofInt_mul, CRing.mul_assoc]

theorem common_den_fin : ∀ (m : Nat) (F : Fin m → Q),
    ∃ (d : Nat) (b : Fin m → Int), ∀ j, F j = ofInt (b j) * inv d
  | 0, _ => ⟨0, fun _ => 0, fun j => j.elim0⟩
  | m + 1, F => by
    obtain ⟨d, b, hb⟩ := common_den_fin m (fun j => F j.succ)
    obtain ⟨a, e, he⟩ := exists_frac (F 0)
    refine ⟨d * e + d + e,
      fun j => Fin.cases (motive := fun _ => Int) (a * ((d + 1 : Nat) : Int))
        (fun j => b j * ((e + 1 : Nat) : Int)) j,
      fun j => ?_⟩
    cases j using Fin.cases with
    | zero => simp only [Fin.cases_zero]; rw [he]; exact rescale' a d e
    | succ j => simp only [Fin.cases_succ]; rw [hb j]; exact rescale (b j) d e

theorem common_den : ∀ (k m : Nat) (F : Fin k → Fin m → Q),
    ∃ (d : Nat) (A : Mat k m Int), ∀ i j, F i j = ofInt (A i j) * inv d
  | 0, _, _ => ⟨0, fun _ _ => 0, fun i => i.elim0⟩
  | k + 1, m, F => by
    obtain ⟨d, A, hA⟩ := common_den k m (fun i => F i.succ)
    obtain ⟨e, b, hb⟩ := common_den_fin m (F 0)
    refine ⟨d * e + d + e,
      fun i j => Fin.cases (motive := fun _ => Int) (b j * ((d + 1 : Nat) : Int))
        (fun i => A i j * ((e + 1 : Nat) : Int)) i,
      fun i j => ?_⟩
    cases i using Fin.cases with
    | zero => simp only [Fin.cases_zero]; rw [hb j]; exact rescale' (b j) d e
    | succ i => simp only [Fin.cases_succ]; rw [hA i j]; exact rescale (A i j) d e

theorem exists_inv_int {g : Int} (hg : g ≠ 0) : ∃ v : Q, ofInt g * v = 1 := by
  cases g with
  | ofNat k =>
    cases k with
    | zero => exact (hg rfl).elim
    | succ k => exact ⟨inv k, ofInt_mul_inv k⟩
  | negSucc k =>
    refine ⟨-inv k, ?_⟩
    have e : Int.negSucc k = -(((k + 1 : Nat)) : Int) := rfl
    rw [e, ofInt_neg, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, ofInt_mul_inv]

theorem inv_mul_ofInt (d : Nat) : inv d * ofInt ((d + 1 : Nat) : Int) = 1 := by
  rw [CRing.mul_comm]; exact ofInt_mul_inv d

end Q

/-- The matrix unit `E_{rs}`. -/
def Mat.unit {R : Type} [CRing R] {n : Nat} (r s : Fin n) : Mat n n R :=
  fun a b => if a = r ∧ b = s then 1 else 0

theorem Mat.unit_mul_apply {R : Type} [CRing R] {n : Nat} (Y : Mat n n R) (r s k j : Fin n) :
    ((Mat.unit r s : Mat n n R) * Y) k j = if k = r then Y s j else 0 := by
  rw [Mat.mul_apply]
  by_cases hk : k = r
  · subst hk
    have e : ∀ l, Mat.unit k s k l * Y l j = if l = s then Y l j else 0 := by
      intro l
      by_cases hl : l = s
      · subst hl
        simp only [Mat.unit, eq_self_iff_true, and_self, ↓reduceIte, CRing.one_mul']
      · simp only [Mat.unit, hl, and_false, ↓reduceIte, CRing.zero_mul]
    rw [sumF_congr e, sumF_single]
    simp only [eq_self_iff_true, ↓reduceIte]
  · have e : ∀ l, Mat.unit r s k l * Y l j = 0 := by
      intro l
      simp only [Mat.unit, hk, false_and, ↓reduceIte, CRing.zero_mul]
    rw [sumF_congr e, sumF_const_zero]
    simp only [hk, ↓reduceIte]

theorem Mat.conj_unit_apply {R : Type} [CRing R] {n : Nat} (X Y : Mat n n R) (r s i j : Fin n) :
    (X * ((Mat.unit r s : Mat n n R) * Y)) i j = X i r * Y s j := by
  rw [Mat.mul_apply]
  have e : ∀ k, X i k * ((Mat.unit r s : Mat n n R) * Y) k j =
      if k = r then X i k * Y s j else 0 := by
    intro k
    rw [Mat.unit_mul_apply]
    by_cases hk : k = r
    · simp only [hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte, CRing.mul_zero]
  rw [sumF_congr e, sumF_single]

/-- `X` is a nonzero rational multiple of a matrix in `GL_n(ℤ)`: `X = c • X0` and
`X⁻¹ = c⁻¹ • Y0` with `X0 * Y0 = Y0 * X0 = 1` over the integers. -/
def ScalarUnimodular {n : Nat} (X : GL n Q) : Prop :=
  ∃ (c c' : Q) (X0 Y0 : Mat n n Int), c * c' = 1 ∧ X.M = c • Mat.ofInt X0 ∧
    X.inv = c' • Mat.ofInt Y0 ∧ X0 * Y0 = 1 ∧ Y0 * X0 = 1

theorem mul4_swap (a b c e : Q) : a * b * (c * e) = a * e * (c * b) := by
  simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]

/-- **Normalizer lemma.** If `X_{ir} (X⁻¹)_{sj}` is an integer for all indices, then `X` is a
rational multiple of a unimodular integer matrix. -/
theorem normalizer {n : Nat} (hn : 0 < n) (X : GL n Q) (h : ∀ i r s j, Q.IsInt (X.M i r * X.inv s j)) :
    ScalarUnimodular X := by
  obtain ⟨d, A, hA⟩ := Q.common_den n n X.M
  obtain ⟨g, c, hc, hg⟩ := bezout_mat n n A
  have hg0 : g ≠ 0 := by
    intro h0
    have hz : ∀ i r, X.M i r = 0 := fun i r => by
      obtain ⟨u, hu⟩ := hg i r
      rw [hA i r, hu, h0, Int.zero_mul, Q.ofInt_zero, CRing.zero_mul]
    have h1 := congrFun (congrFun X.mul_inv ⟨0, hn⟩) ⟨0, hn⟩
    rw [Mat.mul_apply, Mat.one_apply] at h1
    have e : ∀ k, X.M ⟨0, hn⟩ k * X.inv k ⟨0, hn⟩ = 0 := fun k => by rw [hz, CRing.zero_mul]
    rw [sumF_congr e, sumF_const_zero] at h1
    simp only [↓reduceIte] at h1
    exact Q.zero_ne_one h1
  obtain ⟨v, hv⟩ := Q.exists_inv_int hg0
  let X0 : Mat n n Int := fun i r => A i r / g
  have hX0 : ∀ i r, A i r = g * X0 i r := fun i r => (Int.mul_ediv_cancel' (hg i r)).symm
  let cq : Q := Q.ofInt g * Q.inv d
  let cq' : Q := Q.ofInt ((d + 1 : Nat) : Int) * v
  have hcc : cq * cq' = 1 := by
    show Q.ofInt g * Q.inv d * (Q.ofInt ((d + 1 : Nat) : Int) * v) = 1
    rw [mul4_swap, hv, Q.ofInt_mul_inv, CRing.one_mul']
  have hcc' : cq' * cq = 1 := by rw [CRing.mul_comm]; exact hcc
  have hX : X.M = cq • Mat.ofInt X0 := by
    apply Mat.ext; intro i r
    rw [Mat.smul_apply, Mat.ofInt_apply, hA i r, hX0 i r, Q.ofInt_mul]
    show Q.ofInt g * Q.ofInt (X0 i r) * Q.inv d = Q.ofInt g * Q.inv d * Q.ofInt (X0 i r)
    simp only [CRing.mul_assoc, CRing.mul_comm (Q.ofInt (X0 i r))]
  have hgsum : Q.ofInt g = sumF n (fun i => sumF n (fun r => Q.ofInt (c i r * A i r))) := by
    rw [← hc, isum_eq_sumF, Q.ofInt_sumF]
    exact sumF_congr fun i => by rw [isum_eq_sumF, Q.ofInt_sumF]
  have hY : ∀ s j, ∃ z : Int, cq * X.inv s j = Q.ofInt z := by
    intro s j
    have e : cq * X.inv s j =
        sumF n (fun i => sumF n (fun r => Q.ofInt (c i r) * (X.M i r * X.inv s j))) := by
      show Q.ofInt g * Q.inv d * X.inv s j = _
      rw [hgsum, CRing.mul_assoc, sumF_mul]
      apply sumF_congr; intro i
      rw [sumF_mul]
      apply sumF_congr; intro r
      rw [hA i r, Q.ofInt_mul]
      simp only [CRing.mul_assoc]
    rw [e]
    exact Q.intSub.sum_mem _ _ fun i => Q.intSub.sum_mem _ _ fun r =>
      Q.intSub.mul_mem (Q.isInt_ofInt _) (h i r s j)
  obtain ⟨Y0, hY0⟩ := mat_choice hY
  have hYinv : X.inv = cq' • Mat.ofInt Y0 := by
    apply Mat.ext; intro s j
    rw [Mat.smul_apply, Mat.ofInt_apply, ← hY0 s j, ← CRing.mul_assoc, hcc', CRing.one_mul']
  refine ⟨cq, cq', X0, Y0, hcc, hX, hYinv, ?_, ?_⟩
  · apply Mat.ofInt_inj
    rw [Mat.ofInt_mul, Mat.ofInt_one]
    have e := X.mul_inv
    rw [hX, hYinv, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul, hcc, Mat.one_smul] at e
    exact e
  · apply Mat.ofInt_inj
    rw [Mat.ofInt_mul, Mat.ofInt_one]
    have e := X.inv_mul
    rw [hX, hYinv, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul, hcc', Mat.one_smul] at e
    exact e

/-- The normalizer lemma stated with matrix units: if `X E_{rs} X⁻¹ ∈ M_n(ℤ)` for every matrix
unit, then `X ∈ ℚ^* · GL_n(ℤ)`. -/
theorem normalizer_units {n : Nat} (hn : 0 < n) (X : GL n Q)
    (h : ∀ r s i j, Q.IsInt ((X.M * ((Mat.unit r s : Mat n n Q) * X.inv)) i j)) :
    ScalarUnimodular X :=
  normalizer hn X fun i r s j => by
    have := h r s i j
    rw [Mat.conj_unit_apply] at this
    exact this

/-- Conversely, conjugation by a rational multiple of a unimodular matrix preserves `M_n(ℤ)`. -/
theorem conj_int_of_scalarUnimodular {n : Nat} (X : GL n Q) (hX : ScalarUnimodular X)
    (M : Mat n n Int) : ∀ i j, Q.IsInt ((X.M * (Mat.ofInt M * X.inv)) i j) := by
  obtain ⟨c, c', X0, Y0, hcc, hXM, hXi, _, _⟩ := hX
  have e : X.M * (Mat.ofInt M * X.inv) = Mat.ofInt (X0 * (M * Y0)) := by
    rw [hXM, hXi, Mat.mul_smul, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul, hcc, Mat.one_smul,
      Mat.ofInt_mul, Mat.ofInt_mul]
  intro i j
  rw [e]
  exact Q.isInt_ofInt _

end FmmRigidity
