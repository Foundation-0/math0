import AbelianWalsh.Index

/-
The integer determinant by expansion along the first row: multilinearity, alternation and the
vanishing of determinants of column combinations of a singular matrix.
-/

namespace AbelianWalsh

/-- The sign `(-1)^j`. -/
def sgn (j : Nat) : Int := if j % 2 = 0 then 1 else -1

/-- The index `c`, skipping `j`. -/
def skip (j c : Nat) : Nat := if c < j then c else c + 1

/-- Determinant of the leading `n` by `n` block, rows first. -/
def det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M => sumN (n + 1) (fun j => sgn j * M 0 j * det n (fun r c => M (r + 1) (skip j c)))

theorem det_succ (n : Nat) (M : Nat → Nat → Int) :
    det (n + 1) M =
      sumN (n + 1) (fun j => sgn j * M 0 j * det n (fun r c => M (r + 1) (skip j c))) := rfl

theorem skip_lt {n j c : Nat} (hc : c < n) : skip j c < n + 1 := by
  unfold skip; split <;> omega

theorem skip_ne (j c : Nat) : skip j c ≠ j := by
  unfold skip; split <;> omega

theorem det_congr {n : Nat} {M N : Nat → Nat → Int} (h : ∀ r c, r < n → c < n → M r c = N r c) :
    det n M = det n N := by
  induction n generalizing M N with
  | zero => rfl
  | succ n ih =>
    rw [det_succ, det_succ]
    refine sumN_congr (fun j hj => ?_)
    rw [h 0 j (by omega) hj,
      ih (M := fun r c => M (r + 1) (skip j c)) (N := fun r c => N (r + 1) (skip j c))
        (fun r c hr hc => h _ _ (by omega) (skip_lt hc))]

/-- Linearity in one column. -/
theorem det_lin {n c : Nat} (hc : c < n) {M M1 M2 : Nat → Nat → Int} (a b : Int)
    (h1 : ∀ r c', c' < n → c' ≠ c → M1 r c' = M r c')
    (h2 : ∀ r c', c' < n → c' ≠ c → M2 r c' = M r c')
    (h : ∀ r, r < n → M r c = a * M1 r c + b * M2 r c) :
    det n M = a * det n M1 + b * det n M2 := by
  induction n generalizing c M M1 M2 with
  | zero => omega
  | succ n ih =>
    rw [det_succ, det_succ, det_succ, ← sumN_mul_left, ← sumN_mul_left, ← sumN_add]
    refine sumN_congr (fun j hj => ?_)
    by_cases e : j = c
    · subst e
      have m1 : det n (fun r c => M1 (r + 1) (skip j c)) = det n (fun r c => M (r + 1) (skip j c)) :=
        det_congr (fun r c' _ hc' => h1 _ _ (skip_lt hc') (skip_ne _ _))
      have m2 : det n (fun r c => M2 (r + 1) (skip j c)) = det n (fun r c => M (r + 1) (skip j c)) :=
        det_congr (fun r c' _ hc' => h2 _ _ (skip_lt hc') (skip_ne _ _))
      rw [m1, m2, h 0 (by omega), Int.mul_add, Int.add_mul]
      simp only [Int.mul_assoc, Int.mul_left_comm (sgn j)]
    · -- the column survives in the minor, at position `c'`
      have hc' : ∃ c', c' < n ∧ skip j c' = c := by
        by_cases l : c < j
        · exact ⟨c, by omega, ite_eq_left l⟩
        · refine ⟨c - 1, by omega, ?_⟩
          unfold skip
          rw [ite_eq_right (by omega)]; omega
      obtain ⟨c', c'n, sc⟩ := hc'
      have inj : ∀ d, d ≠ c' → skip j d ≠ c := by
        intro d hd e'
        rw [← sc] at e'
        unfold skip at e'
        split at e' <;> split at e' <;> omega
      have mm := ih c'n (M := fun r d => M (r + 1) (skip j d))
        (M1 := fun r d => M1 (r + 1) (skip j d)) (M2 := fun r d => M2 (r + 1) (skip j d))
        (fun r d hd ne => h1 _ _ (skip_lt hd) (inj d ne))
        (fun r d hd ne => h2 _ _ (skip_lt hd) (inj d ne))
        (fun r hr => by
          show M (r + 1) (skip j c') = a * M1 (r + 1) (skip j c') + b * M2 (r + 1) (skip j c')
          rw [sc]; exact h _ (by omega))
      rw [mm, h1 0 j hj e, h2 0 j hj e, Int.mul_add]
      simp only [Int.mul_left_comm (sgn j * M 0 j)]

theorem sumN_two {n a b : Nat} {f : Nat → Int} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (h : ∀ i, i < n → i ≠ a → i ≠ b → f i = 0) : sumN n f = f a + f b := by
  have e : sumN n f =
      sumN n (fun i => (if i = a then f a else 0) + (if i = b then f b else 0)) := by
    refine sumN_congr (fun i hi => ?_)
    by_cases h1 : i = a
    · rw [ite_eq_left h1, ite_eq_right (by omega), h1, Int.add_zero]
    · by_cases h2 : i = b
      · rw [ite_eq_right h1, ite_eq_left h2, h2, Int.zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2, h i hi h1 h2]; rfl
  rw [e, sumN_add, sumN_single ha (fun i _ ne => ite_eq_right ne),
    sumN_single hb (fun i _ ne => ite_eq_right ne), ite_eq_left rfl, ite_eq_left rfl]

/-- Two equal neighbouring columns. -/
theorem det_adjacent {n c : Nat} (hc : c + 1 < n) {M : Nat → Nat → Int}
    (h : ∀ r, r < n → M r c = M r (c + 1)) : det n M = 0 := by
  induction n generalizing c M with
  | zero => omega
  | succ n ih =>
    rw [det_succ, sumN_two (a := c) (b := c + 1) (by omega) hc (by omega)]
    · have m : det n (fun r d => M (r + 1) (skip c d)) =
          det n (fun r d => M (r + 1) (skip (c + 1) d)) := by
        refine det_congr (fun r d hr _ => ?_)
        unfold skip
        by_cases e : d = c
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), e]
          exact (h _ (by omega)).symm
        · by_cases l : d < c
          · rw [ite_eq_left l, ite_eq_left (by omega)]
          · rw [ite_eq_right l, ite_eq_right (by omega)]
      have s : sgn (c + 1) = -sgn c := by
        unfold sgn
        by_cases e : c % 2 = 0
        · rw [ite_eq_left e, ite_eq_right (by omega)]
        · rw [ite_eq_right e, ite_eq_left (by omega)]; rfl
      rw [m, h 0 (by omega), s, Int.neg_mul, Int.neg_mul, Int.add_right_neg]
    · intro j hj n1 n2
      have hc' : ∃ c', c' + 1 < n ∧ skip j c' = c ∧ skip j (c' + 1) = c + 1 := by
        unfold skip
        by_cases l : j < c
        · refine ⟨c - 1, by omega, ?_, ?_⟩
          · rw [ite_eq_right (by omega)]; omega
          · rw [ite_eq_right (by omega)]; omega
        · exact ⟨c, by omega, ite_eq_left (by omega), ite_eq_left (by omega)⟩
      obtain ⟨c', c'n, s1, s2⟩ := hc'
      rw [ih c'n (M := fun r d => M (r + 1) (skip j d)) (fun r hr => by
        show M (r + 1) (skip j c') = M (r + 1) (skip j (c' + 1))
        rw [s1, s2]; exact h _ (by omega)), Int.mul_zero]

/-! ## Operations on columns -/

/-- Replace column `c` by `v`. -/
def setCol (M : Nat → Nat → Int) (c : Nat) (v : Nat → Int) : Nat → Nat → Int :=
  fun r d => if d = c then v r else M r d

/-- Exchange columns `a` and `b`. -/
def swapCol (M : Nat → Nat → Int) (a b : Nat) : Nat → Nat → Int :=
  fun r d => M r (if d = a then b else if d = b then a else d)

theorem setCol_same (M : Nat → Nat → Int) (c : Nat) (v : Nat → Int) (r : Nat) :
    setCol M c v r c = v r := ite_eq_left rfl

theorem setCol_other (M : Nat → Nat → Int) {c d : Nat} (v : Nat → Int) (r : Nat) (h : d ≠ c) :
    setCol M c v r d = M r d := ite_eq_right h

theorem det_setCol_lin {n c : Nat} (hc : c < n) (M : Nat → Nat → Int) (u v : Nat → Int)
    (a b : Int) : det n (setCol M c (fun r => a * u r + b * v r)) =
      a * det n (setCol M c u) + b * det n (setCol M c v) := by
  refine det_lin hc a b (fun r d _ ne => ?_) (fun r d _ ne => ?_) (fun r _ => ?_)
  · rw [setCol_other _ _ _ ne, setCol_other _ _ _ ne]
  · rw [setCol_other _ _ _ ne, setCol_other _ _ _ ne]
  · rw [setCol_same, setCol_same, setCol_same]

/-- If equal columns at `a` and `b` force a zero determinant, then exchanging them negates it. -/
theorem det_swap_of_alt {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (alt : ∀ N : Nat → Nat → Int, (∀ r, r < n → N r a = N r b) → det n N = 0)
    (M : Nat → Nat → Int) : det n (swapCol M a b) = -det n M := by
  let D : (Nat → Int) → (Nat → Int) → Int := fun u v => det n (setCol (setCol M a u) b v)
  have linv : ∀ u v w, D u (fun r => 1 * v r + 1 * w r) = 1 * D u v + 1 * D u w :=
    fun u v w => det_setCol_lin hb (setCol M a u) v w 1 1
  have comm : ∀ u v, setCol (setCol M a u) b v = setCol (setCol M b v) a u := by
    intro u v
    funext r d
    unfold setCol
    by_cases h1 : d = b
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
  have linu : ∀ u v w, D (fun r => 1 * u r + 1 * v r) w = 1 * D u w + 1 * D v w := by
    intro u v w
    show det n (setCol (setCol M a _) b w) = 1 * det n (setCol (setCol M a u) b w) +
      1 * det n (setCol (setCol M a v) b w)
    rw [comm, comm, comm]
    exact det_setCol_lin ha (setCol M b w) u v 1 1
  have diag : ∀ u, D u u = 0 := fun u => alt _ (fun r _ => by
    rw [setCol_other _ _ _ hab, setCol_same, setCol_same])
  let x : Nat → Int := fun r => M r a
  let y : Nat → Int := fun r => M r b
  have e1 : D x y = det n M := by
    refine det_congr (fun r d _ _ => ?_)
    unfold setCol
    by_cases h1 : d = b
    · rw [ite_eq_left h1, h1]
    · by_cases h2 : d = a
      · rw [ite_eq_right h1, ite_eq_left h2, h2]
      · rw [ite_eq_right h1, ite_eq_right h2]
  have e2 : D y x = det n (swapCol M a b) := by
    refine det_congr (fun r d _ _ => ?_)
    unfold setCol swapCol
    by_cases h1 : d = b
    · rw [ite_eq_left h1, ite_eq_right (show d ≠ a by omega), ite_eq_left h1]
    · by_cases h2 : d = a
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]
  have s := diag (fun r => 1 * x r + 1 * y r)
  rw [linu, linv, linv, diag, diag, e1, e2] at s
  omega

/-- Two equal columns. -/
theorem det_equal_cols {n c d : Nat} (hcd : c < d) (hd : d < n) {M : Nat → Nat → Int}
    (h : ∀ r, r < n → M r c = M r d) : det n M = 0 := by
  obtain ⟨g, rfl⟩ : ∃ g, d = c + 1 + g := ⟨d - c - 1, by omega⟩
  induction g generalizing c M with
  | zero => exact det_adjacent hd h
  | succ g ih =>
    have hc1 : c + 1 < n := by omega
    have sw := det_swap_of_alt (a := c) (b := c + 1) (by omega) hc1 (by omega)
      (fun N hN => det_adjacent hc1 hN) M
    have z : det n (swapCol M c (c + 1)) = 0 := by
      refine ih (c := c + 1) (by omega) (by omega) (fun r hr => ?_)
      unfold swapCol
      rw [ite_eq_right (show c + 1 ≠ c by omega), ite_eq_left rfl,
        ite_eq_right (show c + 1 + 1 + g ≠ c by omega),
        ite_eq_right (show c + 1 + 1 + g ≠ c + 1 by omega),
        show c + 1 + 1 + g = c + 1 + (g + 1) by omega]
      exact h r hr
    omega

theorem det_alt {n c d : Nat} (hc : c < n) (hd : d < n) (hcd : c ≠ d) {M : Nat → Nat → Int}
    (h : ∀ r, r < n → M r c = M r d) : det n M = 0 := by
  by_cases l : c < d
  · exact det_equal_cols l hd h
  · exact det_equal_cols (c := d) (d := c) (by omega) hc (fun r hr => (h r hr).symm)

theorem det_swap {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) (M : Nat → Nat → Int) :
    det n (swapCol M a b) = -det n M :=
  det_swap_of_alt ha hb hab (fun _ h => det_alt ha hb hab h) M

/-- Expansion of a column which is a combination of vectors. -/
theorem det_setCol_sum {n c : Nat} (hc : c < n) (M : Nat → Nat → Int) (a : Nat → Int)
    (u : Nat → Nat → Int) (L : Nat) :
    det n (setCol M c (fun r => sumN L (fun l => a l * u l r))) =
      sumN L (fun l => a l * det n (setCol M c (u l))) := by
  induction L with
  | zero =>
    have h := det_setCol_lin hc M (fun _ => 0) (fun _ => 0) 0 0
    simp only [Int.zero_mul, Int.add_zero] at h
    exact h
  | succ L ih =>
    have h := det_setCol_lin hc M (fun r => sumN L (fun l => a l * u l r)) (u L) 1 (a L)
    simp only [Int.one_mul] at h
    rw [sumN_succ, ← ih, ← h]
    rfl

/-- If `M` is singular then so is every matrix whose columns are combinations of those of `M`. -/
theorem det_span {n : Nat} {M : Nat → Nat → Int} (hM : det n M = 0) (s : Nat) :
    ∀ (F : Nat → Bool) (N : Nat → Nat → Int), cntN n F ≤ s →
      (∀ c, c < n → F c = false → ∀ r, r < n → N r c = M r c) →
      (∀ c, c < n → F c = true → ∃ a : Nat → Int, ∀ r, r < n →
        N r c = sumN n (fun l => a l * M r l)) → det n N = 0 := by
  induction s with
  | zero =>
    intro F N hs hfix _
    have h0 := cntN_eq_zero (Nat.le_zero.1 hs)
    rw [← hM]
    exact det_congr (fun r c hr hc => hfix c hc (h0 c hc) r hr)
  | succ s ih =>
    intro F N hs hfix hcomb
    by_cases h0 : 0 < cntN n F
    case neg =>
      have h1 := cntN_eq_zero (Nat.eq_zero_of_not_pos h0)
      rw [← hM]
      exact det_congr (fun r c hr hc => hfix c hc (h1 c hc) r hr)
    obtain ⟨t, ht, hFt⟩ := cntN_pos h0
    obtain ⟨a, ha⟩ := hcomb t ht hFt
    have less : ∀ l, l < n → F l = true → cntN n (fun i => F i && !decide (i = l)) ≤ s := by
      intro l hl hF
      have := cntN_erase hl hF
      omega
    have e : det n N = det n (setCol N t (fun r => sumN n (fun l => a l * M r l))) := by
      refine det_congr (fun r c hr _ => ?_)
      unfold setCol
      by_cases hc : c = t
      · rw [ite_eq_left hc, hc, ha r hr]
      · rw [ite_eq_right hc]
    rw [e, det_setCol_sum ht N a (fun l r => M r l)]
    refine sumN_zero (fun l hl => ?_)
    suffices z : det n (setCol N t (fun r => M r l)) = 0 by rw [z, Int.mul_zero]
    -- freeing fewer columns, or two equal columns
    have drop : ∀ (x : Nat) (N' : Nat → Nat → Int), x < n → F x = true →
        (∀ r, r < n → N' r x = M r x) →
        (∀ c, c < n → c ≠ x → F c = false → ∀ r, r < n → N' r c = M r c) →
        (∀ c, c < n → c ≠ x → F c = true → ∃ b : Nat → Int, ∀ r, r < n →
          N' r c = sumN n (fun l => b l * M r l)) → det n N' = 0 := by
      intro x N' hx hF atx hfix' hcomb'
      refine ih (fun i => F i && !decide (i = x)) N' (less x hx hF) (fun c hc hf r hr => ?_)
        (fun c hc hf => ?_)
      · by_cases cx : c = x
        · rw [cx]; exact atx r hr
        · rw [decide_eq_false cx, Bool.not_false, Bool.and_true] at hf
          exact hfix' c hc cx hf r hr
      · rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hf
        exact hcomb' c hc hf.2 hf.1
    by_cases lt : l = t
    · refine drop t _ ht hFt (fun r _ => by rw [setCol_same, lt]) (fun c hc ne hf r hr => ?_)
        (fun c hc ne hf => ?_)
      · rw [setCol_other _ _ _ ne]; exact hfix c hc hf r hr
      · obtain ⟨b, hb⟩ := hcomb c hc hf
        exact ⟨b, fun r hr => by rw [setCol_other _ _ _ ne]; exact hb r hr⟩
    · cases hFl : F l
      · exact det_alt ht hl (Ne.symm lt) (fun r hr => by
          rw [setCol_same, setCol_other _ _ _ lt]; exact (hfix l hl hFl r hr).symm)
      · have sw := det_swap ht hl (Ne.symm lt) (setCol N t (fun r => M r l))
        have z : det n (swapCol (setCol N t (fun r => M r l)) t l) = 0 := by
          refine drop l _ hl hFl (fun r _ => ?_) (fun c hc ne hf r hr => ?_) (fun c hc ne hf => ?_)
          · unfold swapCol
            rw [ite_eq_right lt, ite_eq_left rfl, setCol_same]
          · have ct : c ≠ t := fun e => by rw [e, hFt] at hf; exact Bool.noConfusion hf
            unfold swapCol
            rw [ite_eq_right ct, ite_eq_right ne, setCol_other _ _ _ ct]
            exact hfix c hc hf r hr
          · by_cases ct : c = t
            · obtain ⟨b, hb⟩ := hcomb l hl hFl
              refine ⟨b, fun r hr => ?_⟩
              unfold swapCol
              rw [ite_eq_left ct, setCol_other _ _ _ lt]; exact hb r hr
            · obtain ⟨b, hb⟩ := hcomb c hc hf
              refine ⟨b, fun r hr => ?_⟩
              unfold swapCol
              rw [ite_eq_right ct, ite_eq_right ne, setCol_other _ _ _ ct]; exact hb r hr
        omega

theorem det_diag (n : Nat) (x : Int) : det n (fun r c => if r = c then x else 0) = x ^ n := by
  induction n with
  | zero => exact (Int.pow_zero x).symm
  | succ n ih =>
    rw [det_succ, sumN_single (Nat.succ_pos n) (fun j _ ne => by
      rw [ite_eq_right (Ne.symm ne), Int.mul_zero, Int.zero_mul])]
    have m : det n (fun r c => if r + 1 = skip 0 c then x else 0) = x ^ n := by
      rw [← ih]
      refine det_congr (fun r c _ _ => ?_)
      show (if r + 1 = c + 1 then x else 0) = _
      by_cases e : r = c
      · rw [ite_eq_left e, ite_eq_left (by omega)]
      · rw [ite_eq_right e, ite_eq_right (by omega)]
    rw [m, ite_eq_left rfl, show sgn 0 = 1 from rfl, Int.one_mul, Int.pow_succ, Int.mul_comm]

end AbelianWalsh
