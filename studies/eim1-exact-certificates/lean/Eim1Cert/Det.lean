import Eim1Cert.Basic
/-!
# Determinants of integer matrices

A matrix is a function of two indices. `det n` expands along the first column.
-/
namespace Eim1

def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => isum n f + f n

theorem isum_congr {f g : Nat → Int} : ∀ n, (∀ i, i < n → f i = g i) → isum n f = isum n g
  | 0, _ => rfl
  | n + 1, h => by simp only [isum]; rw [isum_congr n fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]
theorem isum_add (f g : Nat → Int) : ∀ n, isum n (fun i => f i + g i) = isum n f + isum n g
  | 0 => rfl
  | n + 1 => by simp only [isum]; rw [isum_add f g n, Int.add_assoc, Int.add_assoc, Int.add_left_comm (g n |> fun _ => isum n g)]
theorem isum_zero {f : Nat → Int} : ∀ n, (∀ i, i < n → f i = 0) → isum n f = 0
  | 0, _ => rfl
  | n + 1, h => by simp only [isum]; rw [isum_zero n fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]; rfl
theorem isum_mul (c : Int) (f : Nat → Int) : ∀ n, isum n (fun i => c * f i) = c * isum n f
  | 0 => (Int.mul_zero c).symm
  | n + 1 => by simp only [isum]; rw [isum_mul c f n, Int.mul_add]
/-- A sum with at most one nonzero term. -/
theorem isum_one {f : Nat → Int} {k : Nat} : ∀ n, k < n → (∀ i, i < n → i ≠ k → f i = 0) → isum n f = f k
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, z => by
    simp only [isum]
    by_cases e : k = n
    · rw [isum_zero n fun i hi => z i (Nat.lt_succ_of_lt hi) (e ▸ Nat.ne_of_lt hi), e, Int.zero_add]
    · rw [isum_one n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e) fun i hi => z i (Nat.lt_succ_of_lt hi),
        z n (Nat.lt_succ_self n) (Ne.symm e), Int.add_zero]
/-- A sum whose nonzero terms are at most two neighbours. -/
theorem isum_two {f : Nat → Int} {k : Nat} : ∀ n, k + 1 < n → (∀ i, i < n → i ≠ k → i ≠ k + 1 → f i = 0) →
    isum n f = f k + f (k + 1)
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, z => by
    simp only [isum]
    by_cases e : k + 1 = n
    · rw [isum_one (k := k) n (e ▸ Nat.lt_succ_self k) fun i hi q => z i (Nat.lt_succ_of_lt hi) q (e ▸ Nat.ne_of_lt hi), e]
    · have hk : k + 1 < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e
      rw [isum_two n hk fun i hi => z i (Nat.lt_succ_of_lt hi),
        z n (Nat.lt_succ_self n) (Ne.symm (Nat.ne_of_lt (Nat.lt_of_succ_lt hk))) (Ne.symm e), Int.add_zero]

abbrev Mat := Nat → Nat → Int

def skip (i r : Nat) : Nat := if r < i then r else r + 1
def minor (i : Nat) (M : Mat) : Mat := fun r c => M (skip i r) (c + 1)
def sgn : Nat → Int
  | 0 => 1
  | i + 1 => -sgn i
def det : Nat → Mat → Int
  | 0, _ => 1
  | n + 1, M => isum (n + 1) fun i => sgn i * M i 0 * det n (minor i M)

theorem skip_lt {i r n : Nat} (h : r < n) : skip i r < n + 1 := by
  unfold skip; by_cases g : r < i
  · simp only [g, ↓reduceIte]; exact Nat.lt_succ_of_lt h
  · simp only [g, ↓reduceIte]; exact Nat.succ_lt_succ h

theorem skip_ne (i r : Nat) : skip i r ≠ i := by
  unfold skip; by_cases g : r < i
  · simp only [g, ↓reduceIte]; exact Nat.ne_of_lt g
  · simp only [g, ↓reduceIte]; exact Ne.symm (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_of_not_lt g)))

theorem skip_inj {i r s : Nat} (h : skip i r = skip i s) : r = s := by
  unfold skip at h
  by_cases g : r < i <;> by_cases k : s < i <;> simp only [g, k, ↓reduceIte] at h
  · exact h
  · rw [h] at g; exact absurd (Nat.lt_of_succ_lt g) k
  · rw [← h] at k; exact absurd (Nat.lt_of_succ_lt k) g
  · exact Nat.succ.inj h

/-- Every row other than `i` is reached by `skip i`. -/
theorem skip_surj {i v n : Nat} (h : v ≠ i) (hv : v < n + 1) (hi : i < n + 1) : ∃ w, v = skip i w ∧ w < n := by
  cases Nat.lt_or_ge v i with
  | inl g => exact ⟨v, by unfold skip; simp only [g, ↓reduceIte], Nat.lt_of_lt_of_le g (Nat.le_of_lt_succ hi)⟩
  | inr g =>
    have g : i < v := Nat.lt_of_le_of_ne g (Ne.symm h)
    cases v with
    | zero => exact absurd g (Nat.not_lt_zero _)
    | succ w =>
      have : ¬ w < i := Nat.not_lt.mpr (Nat.le_of_lt_succ g)
      exact ⟨w, by unfold skip; simp only [this, ↓reduceIte], Nat.lt_of_succ_lt_succ hv⟩

theorem det_congr : ∀ {n} {M N : Mat}, (∀ i j, i < n → M i j = N i j) → det n M = det n N
  | 0, _M, _N, _ => rfl
  | n + 1, M, N, h => isum_congr (n + 1) fun i hi => by
    rw [h i 0 hi, det_congr (M := minor i M) (N := minor i N) fun r c hr => h _ _ (skip_lt hr)]

/-- Only the first `n` columns matter. -/
theorem det_congr_lt : ∀ {n} {M N : Mat}, (∀ i j, i < n → j < n → M i j = N i j) → det n M = det n N
  | 0, _M, _N, _ => rfl
  | n + 1, M, N, h => isum_congr (n + 1) fun i hi => by
    rw [h i 0 hi (Nat.succ_pos n), det_congr_lt (M := minor i M) (N := minor i N) fun r c hr hc =>
      h _ _ (skip_lt hr) (Nat.succ_lt_succ hc)]

def setRow (M : Mat) (v : Nat) (r : Nat → Int) : Mat := fun i j => if i = v then r j else M i j

theorem setRow_at (M : Mat) (v : Nat) (r : Nat → Int) (j : Nat) : setRow M v r v j = r j := by
  unfold setRow; simp only [↓reduceIte]
theorem setRow_ne (M : Mat) {i v : Nat} (r : Nat → Int) (h : i ≠ v) (j : Nat) : setRow M v r i j = M i j := by
  unfold setRow; simp only [h, ↓reduceIte]

theorem minor_set_same (M : Mat) (v : Nat) (r : Nat → Int) (i j : Nat) : minor v (setRow M v r) i j = minor v M i j :=
  setRow_ne M r (skip_ne v i) _
theorem minor_set_other (M : Mat) (i w : Nat) (r : Nat → Int) (a b : Nat) :
    minor i (setRow M (skip i w) r) a b = setRow (minor i M) w (fun c => r (c + 1)) a b := by
  unfold minor setRow
  by_cases h : a = w
  · simp only [h, ↓reduceIte]
  · have : skip i a ≠ skip i w := fun e => h (skip_inj e)
    simp only [h, this, ↓reduceIte]

/-- The determinant is additive in each row. -/
theorem det_row_add : ∀ {n} (M : Mat) {v} (a b : Nat → Int), v < n →
    det n (setRow M v fun j => a j + b j) = det n (setRow M v a) + det n (setRow M v b)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, M, v, a, b, hv => by
    show isum (n + 1) _ = isum (n + 1) _ + isum (n + 1) _
    rw [← isum_add]
    apply isum_congr; intro i hi
    by_cases e : i = v
    · subst e
      have e1 (r : Nat → Int) := det_congr (n := n) (M := minor i (setRow M i r)) (N := minor i M) fun x y _ => minor_set_same M i r x y
      rw [e1, e1, e1, setRow_at, setRow_at, setRow_at]
      generalize det n (minor i M) = d; generalize sgn i = s; generalize a 0 = x; generalize b 0 = y
      ring_int [d, s, x, y]
    · obtain ⟨w, hw, hn⟩ := skip_surj (Ne.symm e) hv hi
      have e2 (r : Nat → Int) : det n (minor i (setRow M v r)) = det n (setRow (minor i M) w fun c => r (c + 1)) := by
        rw [hw]; exact det_congr fun x y _ => minor_set_other M i w r x y
      rw [e2, e2, e2, det_row_add (minor i M) (fun c => a (c + 1)) (fun c => b (c + 1)) hn,
        setRow_ne M _ e, setRow_ne M _ e, setRow_ne M _ e, Int.mul_add]

/-- A zero row gives zero. -/
theorem det_row_zero {n} (M : Mat) {v} (hv : v < n) : det n (setRow M v fun _ => 0) = 0 := by
  have h := det_row_add M (fun _ => 0) (fun _ => 0) hv
  rw [show (fun _ : Nat => (0 : Int) + 0) = fun _ => 0 from rfl] at h
  generalize det n (setRow M v fun _ => 0) = d at *
  lin_int [d] [] [h]

/-- Two equal neighbouring rows give zero. -/
theorem det_adjacent : ∀ {n} (M : Mat) {k}, k + 1 < n → (∀ j, M k j = M (k + 1) j) → det n M = 0
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, M, k, hk, h => by
    show isum (n + 1) _ = 0
    rw [isum_two (k := k) (n + 1) hk]
    · have : det n (minor k M) = det n (minor (k + 1) M) := by
        apply det_congr; intro r c _
        unfold minor
        by_cases e : r = k
        · have a : skip k r = k + 1 := by unfold skip; simp only [e, Nat.lt_irrefl, ↓reduceIte]
          have b : skip (k + 1) r = k := by unfold skip; simp only [e, Nat.lt_succ_self, ↓reduceIte]
          rw [a, b]; exact (h _).symm
        · have : skip k r = skip (k + 1) r := by
            unfold skip
            cases Nat.lt_or_ge r k with
            | inl g => simp only [g, Nat.lt_succ_of_lt g, ↓reduceIte]
            | inr g =>
              have g2 : ¬ r < k := Nat.not_lt.mpr g
              have g3 : ¬ r < k + 1 := fun q => e (Nat.le_antisymm (Nat.le_of_lt_succ q) g)
              simp only [g2, g3, ↓reduceIte]
          rw [this]
      rw [this, h 0]; simp only [sgn]
      generalize det n (minor (k + 1) M) = d; generalize sgn k = s; generalize M (k + 1) 0 = x
      ring_int [d, s, x]
    · intro i hi h1 h2
      have : det n (minor i M) = 0 := by
        cases Nat.lt_or_ge i k with
        | inl g =>
          cases k with
          | zero => exact absurd g (Nat.not_lt_zero _)
          | succ k =>
            apply det_adjacent (minor i M) (k := k) (Nat.lt_of_succ_lt_succ hk)
            intro j; unfold minor skip
            have g1 : ¬ k < i := Nat.not_lt.mpr (Nat.le_of_lt_succ g)
            have g2 : ¬ k + 1 < i := Nat.not_lt.mpr (Nat.le_of_lt g)
            simp only [g1, g2, ↓reduceIte]; exact h _
        | inr g =>
          have g : k + 1 < i := Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne g (Ne.symm h1)) (Ne.symm h2)
          apply det_adjacent (minor i M) (k := k) (Nat.lt_of_lt_of_le g (Nat.le_of_lt_succ hi))
          intro j; unfold minor skip
          simp only [g, Nat.lt_of_succ_lt g, ↓reduceIte]; exact h _
      rw [this, Int.mul_zero]

theorem setRow_comm (M : Mat) {v w : Nat} (a b : Nat → Int) (h : v ≠ w) (i j : Nat) :
    setRow (setRow M v a) w b i j = setRow (setRow M w b) v a i j := by
  unfold setRow
  by_cases e : i = v
  · have : ¬ i = w := fun q => h (e.symm.trans q)
    simp only [e, ↓reduceIte]; rw [← e]; simp only [this, ↓reduceIte]
  · simp only [e, ↓reduceIte]

/-- Exchanging two neighbouring rows changes the sign. -/
theorem det_swap {n} (M : Mat) {k} (hk : k + 1 < n) (a b : Nat → Int) :
    det n (setRow (setRow M k a) (k + 1) b) = - det n (setRow (setRow M k b) (k + 1) a) := by
  have hk' : k < n := Nat.lt_of_succ_lt hk
  have ne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
  have adj (c : Nat → Int) : det n (setRow (setRow M k c) (k + 1) c) = 0 :=
    det_adjacent _ hk fun j => by rw [setRow_ne _ _ ne, setRow_at, setRow_at]
  have ex (x y z : Nat → Int) : det n (setRow (setRow M k fun j => x j + y j) (k + 1) z) =
      det n (setRow (setRow M k x) (k + 1) z) + det n (setRow (setRow M k y) (k + 1) z) := by
    have q (r : Nat → Int) := det_congr (n := n) fun i j _ => setRow_comm M r z ne i j
    rw [q, q, q, det_row_add _ _ _ hk']
  have h := adj fun j => a j + b j
  rw [det_row_add _ _ _ hk, ex, ex, adj a, adj b] at h
  generalize det n (setRow (setRow M k a) (k + 1) b) = x at *
  generalize det n (setRow (setRow M k b) (k + 1) a) = y at *
  lin_int [x, y] [] [h]

theorem setRow_self (M : Mat) (v : Nat) (i j : Nat) : setRow M v (M v) i j = M i j := by
  unfold setRow; by_cases h : i = v
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-- Two equal rows give zero. -/
theorem det_equal {n} : ∀ (d : Nat) (M : Mat) {k}, k + d + 1 < n → (∀ j, M k j = M (k + d + 1) j) → det n M = 0
  | 0, M, _, hk, h => det_adjacent M hk h
  | d + 1, M, k, hk, h => by
    have e := det_swap M (k := k + d + 1) hk (M (k + d + 1)) (M (k + d + 1 + 1))
    have s : det n (setRow (setRow M (k + d + 1) (M (k + d + 1))) (k + d + 1 + 1) (M (k + d + 1 + 1))) = det n M := by
      apply det_congr; intro i j _
      unfold setRow
      by_cases a : i = k + d + 1 + 1
      · simp only [a, ↓reduceIte]
      · by_cases b : i = k + d + 1
        · simp only [b, ↓reduceIte]
          by_cases c : k + d + 1 = k + d + 1 + 1
          · exact absurd c (Nat.ne_of_lt (Nat.lt_succ_self _))
          · simp only [c, ↓reduceIte]
        · simp only [a, b, ↓reduceIte]
    rw [s] at e
    rw [e, det_equal d _ (k := k) (Nat.lt_of_succ_lt hk), Int.neg_zero]
    intro j
    have l1 : k < k + d + 1 := Nat.lt_succ_of_le (Nat.le_add_right k d)
    rw [setRow_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt l1)), setRow_ne _ _ (Nat.ne_of_lt l1),
      setRow_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), setRow_at]
    exact h j

/-- Adding one row to another changes nothing. -/
theorem det_add_row {n} (M : Mat) {v w} (hv : v < n) (hw : w < n) (h : v ≠ w) :
    det n (setRow M v fun j => M v j + M w j) = det n M := by
  rw [det_row_add _ _ _ hv, det_congr fun i j _ => setRow_self M v i j]
  have : det n (setRow M v (M w)) = 0 := by
    have e : ∀ j, setRow M v (M w) v j = setRow M v (M w) w j := fun j => by
      rw [setRow_at, setRow_ne _ _ (Ne.symm h)]
    cases Nat.lt_or_ge v w with
    | inl g =>
      obtain ⟨d, g⟩ := Nat.exists_eq_add_of_lt g
      exact det_equal d _ (k := v) (g ▸ hw) (g ▸ e)
    | inr g =>
      obtain ⟨d, g⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_le_of_ne g (Ne.symm h))
      exact det_equal d _ (k := w) (g ▸ hv) (fun j => g ▸ (e j).symm)
  rw [this, Int.add_zero]

def ident : Mat := fun i j => if i = j then 1 else 0

theorem det_ident : ∀ n, det n ident = 1
  | 0 => rfl
  | n + 1 => by
    show isum (n + 1) _ = 1
    rw [isum_one (k := 0) (n + 1) (Nat.succ_pos n)]
    · have : det n (minor 0 ident) = det n ident := by
        apply det_congr; intro i j _
        unfold minor skip ident
        simp only [Nat.not_lt_zero, ↓reduceIte, Nat.succ.injEq]
      rw [this, det_ident n]; rfl
    · intro i _ h
      have : ident i 0 = 0 := by unfold ident; simp only [h, ↓reduceIte]
      rw [this, Int.mul_zero, Int.zero_mul]

end Eim1
