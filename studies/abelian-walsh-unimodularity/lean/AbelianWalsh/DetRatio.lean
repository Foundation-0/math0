import AbelianWalsh.Det

/-
Two nonzero maximal minors of the Walsh matrix of the exchanged hyperplane, in ratio
`2^k : 2^k - 2`.
-/

namespace AbelianWalsh

/-- The Walsh submatrix with the listed channels as rows and points as columns. -/
def walshMat {n : Nat} (rows cols : Nat → V n) : Nat → Nat → Int := fun i j => chi (rows i) (cols j)

/-- The channels of `exchange k` in order: the exchanged point first, then `(0, x)` by number. -/
def exRow (k i : Nat) : V (k + 1) := if i = 0 then cons true 0 else cons false (vec k i)

/-- The first choice of columns: the points `(0, y)`. -/
def colA (k j : Nat) : V (k + 1) := cons false (vec k j)

/-- The second choice of columns: `(0, 0)` replaced by `(1, 0)`. -/
def colB (k j : Nat) : V (k + 1) := if j = 0 then cons true 0 else cons false (vec k j)

theorem vec_zero (k : Nat) : vec k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cons false (vec k (0 / 2)) = cons false 0
    rw [Nat.zero_div, ih]

theorem vec_inj {k i j : Nat} (hi : i < 2 ^ k) (hj : j < 2 ^ k) (h : vec k i = vec k j) :
    i = j := by
  rw [← toNat_vec hi, h, toNat_vec hj]

/-- The rows are channels of `exchange k`. -/
theorem exRow_mem {k i : Nat} (hi : i < 2 ^ k) : exchange k (exRow k i) = true := by
  unfold exRow
  by_cases h : i = 0
  · rw [ite_eq_left h]; exact decide_eq_true rfl
  · rw [ite_eq_right h]
    show (!decide (vec k i = 0)) = true
    have : vec k i ≠ 0 := fun e =>
      h (vec_inj hi (Nat.two_pow_pos k) (by rw [e, vec_zero]))
    rw [decide_eq_false this]; rfl

/-- Every channel of `exchange k` is a row. -/
theorem exRow_surj {k : Nat} {s : V (k + 1)} (hs : exchange k s = true) :
    ∃ i, i < 2 ^ k ∧ exRow k i = s := by
  rw [← cons_head_tail s] at hs ⊢
  cases h : head s
  · rw [h] at hs
    change (!decide (tail s = 0)) = true at hs
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at hs
    refine ⟨toNat (tail s), toNat_lt _, ?_⟩
    have ne : toNat (tail s) ≠ 0 := fun e => hs (by rw [← vec_toNat (tail s), e, vec_zero])
    unfold exRow
    rw [ite_eq_right ne, vec_toNat]
  · rw [h] at hs
    change decide (tail s = 0) = true at hs
    refine ⟨0, Nat.two_pow_pos k, ?_⟩
    rw [of_decide_eq_true hs]; rfl

theorem exRow_inj {k i j : Nat} (hi : i < 2 ^ k) (hj : j < 2 ^ k) (h : exRow k i = exRow k j) :
    i = j := by
  unfold exRow at h
  by_cases a : i = 0
  · by_cases b : j = 0
    · omega
    · rw [ite_eq_left a, ite_eq_right b] at h
      exact Bool.noConfusion (Prod.mk.inj h).1
  · by_cases b : j = 0
    · rw [ite_eq_right a, ite_eq_left b] at h
      exact Bool.noConfusion (Prod.mk.inj h).1
    · rw [ite_eq_right a, ite_eq_right b] at h
      exact vec_inj hi hj (Prod.mk.inj h).2

theorem colA_inj {k i j : Nat} (hi : i < 2 ^ k) (hj : j < 2 ^ k) (h : colA k i = colA k j) :
    i = j := vec_inj hi hj (Prod.mk.inj h).2

theorem colB_inj {k i j : Nat} (hi : i < 2 ^ k) (hj : j < 2 ^ k) (h : colB k i = colB k j) :
    i = j := by
  unfold colB at h
  by_cases a : i = 0
  · by_cases b : j = 0
    · omega
    · rw [ite_eq_left a, ite_eq_right b] at h
      exact Bool.noConfusion (Prod.mk.inj h).1
  · by_cases b : j = 0
    · rw [ite_eq_right a, ite_eq_left b] at h
      exact Bool.noConfusion (Prod.mk.inj h).1
    · rw [ite_eq_right a, ite_eq_right b] at h
      exact vec_inj hi hj (Prod.mk.inj h).2

/-! ## The Walsh matrix of `F_2^k` -/

/-- Entry `(i, j)` of the Walsh matrix. -/
def hada (k : Nat) : Nat → Nat → Int := fun i j => chi (vec k i) (vec k j)

theorem walshMat_A (k i j : Nat) : walshMat (exRow k) (colA k) i j = hada k i j := by
  unfold walshMat exRow colA hada
  by_cases h : i = 0
  · rw [ite_eq_left h, chi_false_right, h, vec_zero]
  · rw [ite_eq_right h, chi_ff]

theorem hada_orth {k r c : Nat} (hr : r < 2 ^ k) (hc : c < 2 ^ k) :
    sumN (2 ^ k) (fun l => hada k l c * hada k r l) = if r = c then (2 : Int) ^ k else 0 := by
  unfold hada
  rw [sumN_vec k (fun x => chi x (vec k c) * chi (vec k r) x),
    isum_congr (fun x => by rw [chi_comm x]), isum_chi_mul]
  by_cases h : r = c
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (vec_inj hc hr e).symm)]

theorem det_hada_ne (k : Nat) : det (2 ^ k) (hada k) ≠ 0 := by
  intro h
  have z : det (2 ^ k) (fun r c => if r = c then (2 : Int) ^ k else 0) = 0 :=
    det_span h _ (fun _ => true) _ (Nat.le_refl _) (fun _ _ f => Bool.noConfusion f)
      (fun c hc _ => ⟨fun l => hada k l c, fun r hr => (hada_orth hr hc).symm⟩)
  rw [det_diag] at z
  exact Int.ne_of_gt (Int.pow_pos (Int.pow_pos (by decide))) z

theorem sum_hada_row {k r : Nat} (hr : r < 2 ^ k) :
    sumN (2 ^ k) (fun l => hada k r l) = if r = 0 then (2 : Int) ^ k else 0 := by
  unfold hada
  rw [sumN_vec k (chi (vec k r)), isum_chi]
  by_cases h : r = 0
  · rw [ite_eq_left h, ite_eq_left (by rw [h, vec_zero])]
  · rw [ite_eq_right h, ite_eq_right (fun e => h
      (vec_inj hr (Nat.two_pow_pos k) (by rw [e, vec_zero])))]

/-- The signed form of the ratio. -/
theorem det_exchange_identity (k : Nat) :
    2 ^ k * det (2 ^ k) (walshMat (exRow k) (colB k)) =
      (2 ^ k - 2) * det (2 ^ k) (walshMat (exRow k) (colA k)) := by
  have hn : 0 < 2 ^ k := Nat.two_pow_pos k
  have eA : det (2 ^ k) (walshMat (exRow k) (colA k)) = det (2 ^ k) (hada k) :=
    det_congr (fun r c _ _ => walshMat_A k r c)
  let u : Nat → Int := fun r => if r = 0 then -1 else 1
  have eB : det (2 ^ k) (walshMat (exRow k) (colB k)) = det (2 ^ k) (setCol (hada k) 0 u) := by
    refine det_congr (fun r c _ _ => ?_)
    by_cases h : c = 0
    · rw [h, setCol_same]
      show chi (exRow k r) (cons true 0) = u r
      unfold exRow u
      by_cases hr : r = 0
      · rw [ite_eq_left hr, ite_eq_left hr, chi_tt, chi_zero_left]
      · rw [ite_eq_right hr, ite_eq_right hr, chi_false_left, chi_zero_right]
    · rw [setCol_other _ _ _ h, ← walshMat_A]
      unfold walshMat colA colB
      rw [ite_eq_right h]
  let mu : Nat → Int := fun l => (if l = 0 then (2 : Int) ^ k else 0) - 2
  have comb : det (2 ^ k) (setCol (hada k) 0 (fun r => 2 ^ k * u r)) =
      det (2 ^ k) (setCol (hada k) 0 (fun r => sumN (2 ^ k) (fun l => mu l * hada k r l))) := by
    refine det_congr (fun r c hr _ => ?_)
    unfold setCol
    by_cases h : c = 0
    · rw [ite_eq_left h, ite_eq_left h]
      have split : ∀ l, mu l * hada k r l =
          (if l = 0 then 2 ^ k * hada k r 0 else 0) - 2 * hada k r l := by
        intro l
        show ((if l = 0 then (2 : Int) ^ k else 0) - 2) * hada k r l = _
        rw [Int.sub_mul]
        by_cases hl : l = 0
        · rw [ite_eq_left hl, ite_eq_left hl, hl]
        · rw [ite_eq_right hl, ite_eq_right hl, Int.zero_mul]
      have one : hada k r 0 = 1 := by
        unfold hada; rw [vec_zero, chi_zero_right]
      show 2 ^ k * u r = sumN (2 ^ k) (fun l => mu l * hada k r l)
      rw [sumN_congr (fun l _ => split l), sumN_sub, sumN_mul_left, sum_hada_row hr,
        sumN_single hn (fun i _ ne => ite_eq_right ne), ite_eq_left rfl, one, Int.mul_one]
      unfold u
      by_cases h0 : r = 0
      · rw [ite_eq_left h0, ite_eq_left h0]; omega
      · rw [ite_eq_right h0, ite_eq_right h0]; omega
    · rw [ite_eq_right h, ite_eq_right h]
  have lin : det (2 ^ k) (setCol (hada k) 0 (fun r => 2 ^ k * u r)) =
      2 ^ k * det (2 ^ k) (setCol (hada k) 0 u) := by
    have h := det_setCol_lin hn (hada k) u u (2 ^ k) 0
    simp only [Int.zero_mul, Int.add_zero] at h
    exact h
  rw [eA, eB, ← lin, comb, det_setCol_sum hn (hada k) mu (fun l r => hada k r l),
    sumN_single hn (fun l hl ne => by
      rw [det_alt (c := 0) (d := l) hn hl (Ne.symm ne) (fun r _ => by
        rw [setCol_same, setCol_other _ _ _ ne]), Int.mul_zero])]
  have same : det (2 ^ k) (setCol (hada k) 0 (fun r => hada k r 0)) = det (2 ^ k) (hada k) := by
    refine det_congr (fun r c _ _ => ?_)
    unfold setCol
    by_cases h : c = 0
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]
  rw [same]
  rfl

/-- The exchanged hyperplane has two nonzero maximal minors of different absolute value. -/
theorem exchange_det_ratio (k : Nat) (hk : 2 ≤ k) :
    det (2 ^ k) (walshMat (exRow k) (colA k)) ≠ 0 ∧
    det (2 ^ k) (walshMat (exRow k) (colB k)) ≠ 0 ∧
    2 ^ k * (det (2 ^ k) (walshMat (exRow k) (colB k))).natAbs =
      (2 ^ k - 2) * (det (2 ^ k) (walshMat (exRow k) (colA k))).natAbs ∧
    (det (2 ^ k) (walshMat (exRow k) (colB k))).natAbs ≠
      (det (2 ^ k) (walshMat (exRow k) (colA k))).natAbs := by
  have h4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hA : det (2 ^ k) (walshMat (exRow k) (colA k)) ≠ 0 := by
    rw [det_congr (fun r c _ _ => walshMat_A k r c)]
    exact det_hada_ne k
  have id := det_exchange_identity k
  have cast : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have cast2 : (2 : Int) ^ k - 2 = ((2 ^ k - 2 : Nat) : Int) := by
    rw [cast]; omega
  have abs := congrArg Int.natAbs id
  rw [Int.natAbs_mul, Int.natAbs_mul, cast2, cast, Int.natAbs_natCast, Int.natAbs_natCast] at abs
  have hA' : (det (2 ^ k) (walshMat (exRow k) (colA k))).natAbs ≠ 0 :=
    fun e => hA (Int.natAbs_eq_zero.1 e)
  refine ⟨hA, fun e => ?_, abs, fun e => ?_⟩
  · rw [e, Int.natAbs_zero, Nat.mul_zero] at abs
    rcases Nat.mul_eq_zero.1 abs.symm with h | h
    · omega
    · exact hA' h
  · rw [e] at abs
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hA') abs
    omega

end AbelianWalsh
