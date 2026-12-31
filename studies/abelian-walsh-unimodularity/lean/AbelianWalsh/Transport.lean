/-
Integer sums and counts over initial segments of `Nat`, and the rounding of an integer matrix with
zero row and column sums.  Adapted from the Nat-indexed development of the same argument.
-/

namespace AbelianWalsh

/-- `z` rounds `v / q` down or up. -/
def BoxAt (q v z : Int) : Prop := v - q < q * z ∧ q * z < v + q

theorem boxAt_floor {q : Int} (hq : 0 < q) (v : Int) : BoxAt q v (v / q) := by
  have h1 := Int.mul_ediv_add_emod v q
  have h2 := Int.emod_nonneg v (Int.ne_of_gt hq)
  have h3 := Int.emod_lt_of_pos v hq
  exact ⟨by omega, by omega⟩

theorem div_lt_of_lt {m n k : Nat} (h : m < n * k) : m / n < k := by
  by_cases hn : n = 0
  · subst hn; omega
  · rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn), Nat.mul_comm]; exact h

/-- `sumN n f = f 0 + ... + f (n - 1)`. -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_succ (n : Nat) (f : Nat → Int) : sumN (n + 1) f = sumN n f + f n := rfl

theorem sumN_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN_succ, sumN_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumN_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) : sumN n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN_succ, ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN_succ, sumN_succ, sumN_succ, ih]; omega

theorem sumN_sub (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN_succ, sumN_succ, sumN_succ, ih]; omega

theorem sumN_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN_succ, sumN_succ, ih, Int.mul_add]

theorem sumN_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumN n (fun i => sumN m (fun j => f i j)) = sumN m (fun j => sumN n (fun i => f i j)) := by
  induction n with
  | zero => exact (sumN_zero (fun _ _ => rfl)).symm
  | succ n ih =>
    rw [sumN_succ, ih, ← sumN_add]
    exact sumN_congr (fun _ _ => rfl)

theorem sumN_split (a b : Nat) (f : Nat → Int) :
    sumN (a + b) f = sumN a f + sumN b (fun j => f (j + a)) := by
  induction b with
  | zero => simp [sumN]
  | succ b ih => rw [← Nat.add_assoc, sumN_succ, sumN_succ, ih, Nat.add_comm b a]; omega

/-- Even and odd indices. -/
theorem sumN_even_odd (n : Nat) (f : Nat → Int) :
    sumN (2 * n) f = sumN n (fun x => f (2 * x) + f (2 * x + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, sumN_succ, sumN_succ, sumN_succ, ih]; omega

/-- A sum supported at one index. -/
theorem sumN_single {n : Nat} {f : Nat → Int} {a : Nat} (ha : a < n)
    (h : ∀ i, i < n → i ≠ a → f i = 0) : sumN n f = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN_succ]
    by_cases hn : n = a
    · subst hn
      rw [sumN_zero (fun i hi => h i (by omega) (by omega))]; omega
    · rw [ih (by omega) (fun i hi hne => h i (by omega) hne), h n (by omega) hn, Int.add_zero]

theorem sumN_dvd {n : Nat} {c : Int} {f : Nat → Int} (h : ∀ i, i < n → c ∣ f i) :
    c ∣ sumN n f := by
  induction n with
  | zero => exact ⟨0, by simp [sumN]⟩
  | succ n ih =>
    rw [sumN_succ]
    exact Int.dvd_add (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- Number of `i < n` with `P i = true`. -/
def cntN : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, P => cntN n P + (P n).toNat

theorem cntN_succ (n : Nat) (P : Nat → Bool) : cntN (n + 1) P = cntN n P + (P n).toNat := rfl

theorem cntN_congr {n : Nat} {P Q : Nat → Bool} (h : ∀ i, i < n → P i = Q i) :
    cntN n P = cntN n Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cntN_succ, cntN_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem cntN_le (n : Nat) (P : Nat → Bool) : cntN n P ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [cntN_succ]
    have := Bool.toNat_le (P n)
    omega

theorem cntN_false {n : Nat} {P : Nat → Bool} (h : ∀ i, i < n → P i = false) : cntN n P = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cntN_succ, ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem cntN_eq_zero {n : Nat} {P : Nat → Bool} (h : cntN n P = 0) : ∀ i, i < n → P i = false := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [cntN_succ] at h
    intro i hi
    by_cases hn : i = n
    · subst hn
      cases hP : P i with
      | false => rfl
      | true => rw [hP] at h; simp at h
    · exact ih (by omega) i (by omega)

theorem cntN_pos {n : Nat} {P : Nat → Bool} (h : 0 < cntN n P) : ∃ i, i < n ∧ P i = true := by
  induction n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    cases hP : P n with
    | true => exact ⟨n, by omega, hP⟩
    | false =>
      rw [cntN_succ, hP] at h
      obtain ⟨i, hi, hp⟩ := ih (by simpa using h)
      exact ⟨i, by omega, hp⟩

/-- Removing one element lowers the count by one. -/
theorem cntN_erase {n a : Nat} {P : Nat → Bool} (ha : a < n) (hP : P a = true) :
    cntN n P = cntN n (fun i => P i && !decide (i = a)) + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cntN_succ, cntN_succ]
    by_cases hn : n = a
    · subst hn
      have : cntN n (fun i => P i && !decide (i = n)) = cntN n P :=
        cntN_congr (fun i hi => by simp [Nat.ne_of_lt hi])
      rw [this, hP]; simp
    · rw [ih (by omega)]
      simp [hn]; omega

theorem cntN_mono {n : Nat} {P Q : Nat → Bool} (h : ∀ i, i < n → P i = true → Q i = true) :
    cntN n P ≤ cntN n Q := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    rw [cntN_succ, cntN_succ]
    cases hP : P n with
    | false => simp; omega
    | true => rw [h2 hP]; omega

/-- A subset of the same size is the whole set. -/
theorem cntN_eq_of_subset {n : Nat} {P Q : Nat → Bool} (h : ∀ i, i < n → P i = true → Q i = true)
    (hc : cntN n P = cntN n Q) : ∀ i, i < n → P i = Q i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h1 := cntN_mono (fun i (hi : i < n) => h i (by omega))
    have h2 := h n (by omega)
    rw [cntN_succ, cntN_succ] at hc
    have h3 : P n = Q n := by
      cases hP : P n with
      | true => exact (h2 hP).symm
      | false =>
        cases hQ : Q n with
        | false => rfl
        | true => rw [hP, hQ] at hc; simp at hc; omega
    intro i hi
    by_cases hn : i = n
    · rw [hn, h3]
    · exact ih (fun i hi => h i (by omega)) (by rw [h3] at hc; omega) i (by omega)

theorem cntN_eq_sumN (n : Nat) (P : Nat → Bool) :
    (cntN n P : Int) = sumN n (fun i => if P i = true then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cntN_succ, sumN_succ, ← ih]
    cases P n <;> simp

/-- Largest `i < n` with `P i`, or `0`. -/
def findN : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, P => if P n then n else findN n P

theorem findN_spec {n : Nat} {P : Nat → Bool} (h : ∃ i, i < n ∧ P i = true) :
    findN n P < n ∧ P (findN n P) = true := by
  induction n with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ n ih =>
    unfold findN
    cases hP : P n with
    | true => simp [hP]
    | false =>
      obtain ⟨i, hi, hPi⟩ := h
      have hne : i ≠ n := by intro e; rw [e, hP] at hPi; exact Bool.noConfusion hPi
      have := ih ⟨i, by omega, hPi⟩
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨by omega, this.2⟩

/-- `v` is not a multiple of `q`. -/
def nonDiv (q v : Int) : Bool := !decide (q ∣ v)

theorem nonDiv_true {q v : Int} : nonDiv q v = true ↔ ¬ q ∣ v := by simp [nonDiv]

theorem nonDiv_false {q v : Int} : nonDiv q v = false ↔ q ∣ v := by simp [nonDiv]

/-- In a zero sum, one non-multiple forces another. -/
theorem exists_other {n : Nat} {q : Int} {f : Nat → Int} {j : Nat} (hj : j < n)
    (hs : sumN n f = 0) (hf : nonDiv q (f j) = true) :
    ∃ i, i < n ∧ (nonDiv q (f i) && !decide (i = j)) = true := by
  by_cases h0 : 0 < cntN n (fun i => nonDiv q (f i) && !decide (i = j))
  · exact cntN_pos h0
  · exfalso
    have h1 := cntN_eq_zero (Nat.eq_zero_of_not_pos h0)
    have h2 : q ∣ sumN n (fun i => f i - if i = j then f j else 0) := by
      refine sumN_dvd (fun i hi => ?_)
      by_cases hij : i = j
      · subst hij; simp
      · have := h1 i hi
        simp only [hij, decide_false, Bool.not_false, Bool.and_true, nonDiv_false] at this
        simpa [hij] using this
    rw [sumN_sub, hs, sumN_single hj (fun i _ hne => by simp [hne])] at h2
    simp only [ite_true, Int.zero_sub] at h2
    exact nonDiv_true.1 hf (Int.dvd_neg.1 h2)

/-- Injective sequences are no longer than their range. -/
theorem inj_le_cntN {m : Nat} {f : Nat → Nat} (L : Nat) (P : Nat → Bool)
    (hf : ∀ t, t < L → f t < m ∧ P (f t) = true)
    (hi : ∀ s t, s < L → t < L → f s = f t → s = t) : L ≤ cntN m P := by
  induction L generalizing P with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    have h1 := hf L (by omega)
    rw [cntN_erase h1.1 h1.2]
    apply Nat.succ_le_succ
    refine ih _ (fun t ht => ?_) (fun s t hs ht => hi s t (by omega) (by omega))
    have h2 := hf t (by omega)
    refine ⟨h2.1, ?_⟩
    have h3 : f t ≠ f L := fun e => by have := hi t L (by omega) (by omega) e; omega
    simp [h2.2, h3]

/-- First repetition in a bounded sequence. -/
theorem first_repeat {m : Nat} {f : Nat → Nat} (hf : ∀ t, f t < m) :
    ∃ u v, u < v ∧ f u = f v ∧ ∀ s t, s < v → t < v → f s = f t → s = t := by
  have key : ∀ L, (∃ u v, u < v ∧ f u = f v ∧ ∀ s t, s < v → t < v → f s = f t → s = t) ∨
      ∀ s t, s < L → t < L → f s = f t → s = t := by
    intro L
    induction L with
    | zero => exact Or.inr (fun s t hs => absurd hs (Nat.not_lt_zero s))
    | succ L ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases h0 : 0 < cntN L (fun u => decide (f u = f L))
        · obtain ⟨u, hu, hfu⟩ := cntN_pos h0
          exact Or.inl ⟨u, L, hu, of_decide_eq_true hfu, h⟩
        · have h1 := cntN_eq_zero (Nat.eq_zero_of_not_pos h0)
          refine Or.inr (fun s t hs ht e => ?_)
          by_cases hsL : s = L
          · by_cases htL : t = L
            · omega
            · have := of_decide_eq_false (h1 t (by omega))
              rw [hsL] at e
              exact absurd e.symm this
          · by_cases htL : t = L
            · have := of_decide_eq_false (h1 s (by omega))
              rw [htL] at e
              exact absurd e this
            · exact h s t (by omega) (by omega) e
  rcases key (m + 1) with h | h
  · exact h
  · have h1 := inj_le_cntN (m := m) (m + 1) (fun _ => true) (fun t _ => ⟨hf t, rfl⟩) h
    have h2 := cntN_le m (fun _ => true)
    exact absurd h1 (by omega)

theorem cntN_le_one {n : Nat} {P : Nat → Bool}
    (h : ∀ s t, s < n → t < n → P s = true → P t = true → s = t) : cntN n P ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [cntN_succ]
    cases hP : P n with
    | false => exact ih (fun s t hs ht => h s t (by omega) (by omega))
    | true =>
      rw [cntN_false]
      · exact Nat.le_refl _
      · intro i hi
        cases hi' : P i with
        | false => rfl
        | true => have := h i n (by omega) (by omega) hi' hP; omega

theorem cntN_pos_of {n : Nat} {P : Nat → Bool} {i : Nat} (hi : i < n) (h : P i = true) :
    0 < cntN n P := by
  rw [cntN_erase hi h]; omega

/-- Row sums over `j < n` and column sums over `i < m` vanish. -/
def ZeroSums (m n : Nat) (D : Nat → Nat → Int) : Prop :=
  (∀ i, i < m → sumN n (fun j => D i j) = 0) ∧ (∀ j, j < n → sumN m (fun i => D i j) = 0)

/-- Number of entries that are not multiples of `q`. -/
def countNonInt (m n : Nat) (q : Int) (D : Nat → Nat → Int) : Nat :=
  cntN (m * n) (fun p => nonDiv q (D (p % m) (p / m)))

theorem telescope (f : Nat → Int) (L : Nat) : sumN L (fun t => f (t + 1) - f t) = f L - f 0 := by
  induction L with
  | zero => simp [sumN]
  | succ L ih => rw [sumN_succ, ih]; omega

/-- A signed cycle through non-multiples of `q`. -/
theorem exists_cycle {m n : Nat} {q : Int} {D : Nat → Nat → Int} (hD : ZeroSums m n D)
    {i0 j0 : Nat} (hi0 : i0 < m) (hj0 : j0 < n) (h0 : nonDiv q (D i0 j0) = true) :
    ∃ g : Nat → Nat → Int, ZeroSums m n g ∧ (∀ i j, -1 ≤ g i j ∧ g i j ≤ 1) ∧
      (∀ i j, g i j ≠ 0 → nonDiv q (D i j) = true) ∧ ∃ i j, i < m ∧ j < n ∧ g i j = 1 := by
  -- alternate row steps and column steps through non-multiples
  let nj : Nat × Nat → Nat := fun p => findN n (fun j => nonDiv q (D p.1 j) && !decide (j = p.2))
  let ni : Nat × Nat → Nat :=
    fun p => findN m (fun i => nonDiv q (D i (nj p)) && !decide (i = p.1))
  let st : Nat → Nat × Nat := fun t => Nat.rec (i0, j0) (fun _ p => (ni p, nj p)) t
  let Good : Nat × Nat → Prop := fun p => p.1 < m ∧ p.2 < n ∧ nonDiv q (D p.1 p.2) = true
  have stepJ : ∀ p, Good p → nj p < n ∧ nonDiv q (D p.1 (nj p)) = true ∧ nj p ≠ p.2 := by
    intro p hp
    have h1 := findN_spec (exists_other (f := fun j => D p.1 j) hp.2.1 (hD.1 p.1 hp.1) hp.2.2)
    have h2 := h1.2
    rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    exact ⟨h1.1, h2.1, h2.2⟩
  have stepI : ∀ p, Good p → ni p < m ∧ nonDiv q (D (ni p) (nj p)) = true ∧ ni p ≠ p.1 := by
    intro p hp
    have hj := stepJ p hp
    have h1 := findN_spec (exists_other (f := fun i => D i (nj p)) hp.1 (hD.2 (nj p) hj.1) hj.2.1)
    have h2 := h1.2
    rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    exact ⟨h1.1, h2.1, h2.2⟩
  have good : ∀ t, Good (st t) := by
    intro t
    induction t with
    | zero => exact ⟨hi0, hj0, h0⟩
    | succ t ih => exact ⟨(stepI _ ih).1, (stepJ _ ih).1, (stepI _ ih).2.1⟩
  obtain ⟨u, v, huv, heq, hinj⟩ := first_repeat (f := fun t => (st t).1) (fun t => (good t).1)
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_lt huv
  -- the closed walk, re-based at its first row
  let I : Nat → Nat := fun t => (st (u + t)).1
  let J : Nat → Nat := fun t => (st (u + t)).2
  have hIm : ∀ t, I t < m := fun t => (good _).1
  have hJn : ∀ t, J t < n := fun t => (good _).2.1
  have hA : ∀ t, nonDiv q (D (I t) (J t)) = true := fun t => (good _).2.2
  have hB : ∀ t, nonDiv q (D (I t) (J (t + 1))) = true := fun t => (stepJ _ (good (u + t))).2.1
  have hJne : ∀ t, J (t + 1) ≠ J t := fun t => (stepJ _ (good (u + t))).2.2
  have hIne : ∀ t, I (t + 1) ≠ I t := fun t => (stepI _ (good (u + t))).2.2
  have hclose : I (L + 1) = I 0 := heq.symm
  have hI : ∀ s t, s < L + 1 → t < L + 1 → I s = I t → s = t := by
    intro s t hs ht e
    have := hinj (u + s) (u + t) (by omega) (by omega) e
    omega
  have hI' : ∀ s t, s < L + 1 → t < L + 1 → I (s + 1) = I (t + 1) → s = t := by
    intro s t hs ht e
    by_cases h1 : s = L
    · by_cases h2 : t = L
      · omega
      · rw [h1, hclose] at e
        have := hI 0 (t + 1) (by omega) (by omega) e; omega
    · by_cases h2 : t = L
      · rw [h2, hclose] at e
        have := hI (s + 1) 0 (by omega) (by omega) e; omega
      · have := hI (s + 1) (t + 1) (by omega) (by omega) e; omega
  have hL : 1 ≤ L := by
    cases L with
    | zero => exact absurd hclose (hIne 0)
    | succ L => omega
  let PA : Nat → Nat → Nat → Bool := fun i j t => decide (i = I (t + 1)) && decide (j = J (t + 1))
  let PB : Nat → Nat → Nat → Bool := fun i j t => decide (i = I t) && decide (j = J (t + 1))
  have PA1 : ∀ i j, cntN (L + 1) (PA i j) ≤ 1 := by
    intro i j
    refine cntN_le_one (fun s t hs ht h1 h2 => hI' s t hs ht ?_)
    simp only [PA, Bool.and_eq_true, decide_eq_true_iff] at h1 h2
    rw [← h1.1, ← h2.1]
  have PB1 : ∀ i j, cntN (L + 1) (PB i j) ≤ 1 := by
    intro i j
    refine cntN_le_one (fun s t hs ht h1 h2 => hI s t hs ht ?_)
    simp only [PB, Bool.and_eq_true, decide_eq_true_iff] at h1 h2
    rw [← h1.1, ← h2.1]
  let g : Nat → Nat → Int := fun i j => (cntN (L + 1) (PA i j) : Int) - cntN (L + 1) (PB i j)
  have gsum : ∀ i j, g i j = sumN (L + 1) (fun t =>
      (if PA i j t = true then 1 else 0) - (if PB i j t = true then 1 else 0)) := by
    intro i j
    show (cntN (L + 1) (PA i j) : Int) - cntN (L + 1) (PB i j) = _
    rw [cntN_eq_sumN, cntN_eq_sumN, sumN_sub]
  refine ⟨g, ⟨fun i hi => ?_, fun j hj => ?_⟩, fun i j => ?_, fun i j hne => ?_,
    I 1, J 1, hIm 1, hJn 1, ?_⟩
  · have e1 : sumN n (fun j => g i j) = sumN (L + 1) (fun t =>
        (fun t => if i = I t then (1 : Int) else 0) (t + 1) -
        (fun t => if i = I t then (1 : Int) else 0) t) := by
      rw [sumN_congr (fun j _ => gsum i j), sumN_swap]
      refine sumN_congr (fun t _ => ?_)
      rw [sumN_single (hJn (t + 1)) (fun j _ hne => by simp [PA, PB, hne])]
      simp [PA, PB]
    rw [e1, telescope (fun t => if i = I t then (1 : Int) else 0)]
    simp only [hclose]
    omega
  · rw [sumN_congr (fun i _ => gsum i j), sumN_swap]
    refine sumN_zero (fun t _ => ?_)
    rw [sumN_sub]
    by_cases hj' : j = J (t + 1)
    · rw [sumN_single (hIm (t + 1)) (fun i _ hne => by simp [PA, hne]),
        sumN_single (hIm t) (fun i _ hne => by simp [PB, hne])]
      simp [PA, PB, hj']
    · rw [sumN_zero (fun i _ => by simp [PA, hj']), sumN_zero (fun i _ => by simp [PB, hj'])]
      rfl
  · have h1 := PA1 i j
    have h2 := PB1 i j
    show -1 ≤ (cntN (L + 1) (PA i j) : Int) - cntN (L + 1) (PB i j) ∧ _
    exact ⟨by omega, by show (cntN (L + 1) (PA i j) : Int) - cntN (L + 1) (PB i j) ≤ 1; omega⟩
  · by_cases hpa : 0 < cntN (L + 1) (PA i j)
    · obtain ⟨t, _, ht⟩ := cntN_pos hpa
      simp only [PA, Bool.and_eq_true, decide_eq_true_iff] at ht
      rw [ht.1, ht.2]; exact hA (t + 1)
    · by_cases hpb : 0 < cntN (L + 1) (PB i j)
      · obtain ⟨t, _, ht⟩ := cntN_pos hpb
        simp only [PB, Bool.and_eq_true, decide_eq_true_iff] at ht
        rw [ht.1, ht.2]; exact hB t
      · exfalso
        apply hne
        show (cntN (L + 1) (PA i j) : Int) - cntN (L + 1) (PB i j) = 0
        omega
  · have h1 := PA1 (I 1) (J 1)
    have h2 : 0 < cntN (L + 1) (PA (I 1) (J 1)) :=
      cntN_pos_of (i := 0) (by omega) (by simp [PA])
    have h3 : cntN (L + 1) (PB (I 1) (J 1)) = 0 := by
      refine cntN_false (fun t ht => ?_)
      by_cases e1 : I 1 = I t
      · have : 1 = t := hI 1 t (by omega) ht e1
        subst this
        have := (hJne 1).symm
        simp [PB, this]
      · simp [PB, e1]
    show (cntN (L + 1) (PA (I 1) (J 1)) : Int) - cntN (L + 1) (PB (I 1) (J 1)) = 1
    omega

/-- One unit step along a cycle keeps every rounding of the new matrix a rounding of the old. -/
theorem box_step {q v g z : Int} (hg : -1 ≤ g ∧ g ≤ 1) (hs : g ≠ 0 → ¬ q ∣ v)
    (h : BoxAt q (v + g) z) : BoxAt q v z := by
  unfold BoxAt at *
  by_cases h0 : g = 0
  · subst h0; rw [Int.add_zero] at h; exact h
  · have hnd := hs h0
    have h1 : q * z ≠ v + q := fun e => hnd ⟨z - 1, by rw [Int.mul_sub]; omega⟩
    have h2 : q * z ≠ v - q := fun e => hnd ⟨z + 1, by rw [Int.mul_add]; omega⟩
    exact ⟨by omega, by omega⟩

/-- Moving along a cycle until some entry becomes a multiple of `q`. -/
theorem push_cycle {m n : Nat} {q : Int} (hq : 0 < q) {g : Nat → Nat → Int}
    (hg : ZeroSums m n g) (hg1 : ∀ i j, -1 ≤ g i j ∧ g i j ≤ 1) {i0 j0 : Nat} (hi0 : i0 < m)
    (hj0 : j0 < n) (h0 : g i0 j0 = 1) (r : Nat) :
    ∀ D : Nat → Nat → Int, ZeroSums m n D →
      (∀ i j, i < m → j < n → g i j ≠ 0 → ¬ q ∣ D i j) → q ≤ D i0 j0 % q + r →
      ∃ D' : Nat → Nat → Int, ZeroSums m n D' ∧
        (∀ i j z, i < m → j < n → BoxAt q (D' i j) z → BoxAt q (D i j) z) ∧
        countNonInt m n q D' < countNonInt m n q D := by
  have hmn : ∀ {p}, p < m * n → p % m < m ∧ p / m < n := by
    intro p hp
    exact ⟨Nat.mod_lt _ (by omega), div_lt_of_lt hp⟩
  induction r with
  | zero =>
    intro D _ _ hr
    have := Int.emod_lt_of_pos (D i0 j0) hq
    exact absurd hr (by omega)
  | succ r ih =>
    intro D hD hs hr
    have hD1 : ZeroSums m n (fun i j => D i j + g i j) :=
      ⟨fun i hi => by rw [sumN_add, hD.1 i hi, hg.1 i hi]; rfl,
        fun j hj => by rw [sumN_add, hD.2 j hj, hg.2 j hj]; rfl⟩
    have hbox : ∀ i j z, i < m → j < n → BoxAt q (D i j + g i j) z → BoxAt q (D i j) z :=
      fun i j z hi hj h => box_step (hg1 i j) (hs i j hi hj) h
    -- multiples stay multiples
    have hkeep : ∀ i j, i < m → j < n → nonDiv q (D i j + g i j) = true →
        nonDiv q (D i j) = true := by
      intro i j hi hj h
      cases hnd : nonDiv q (D i j) with
      | true => rfl
      | false =>
        exfalso
        have hdv := nonDiv_false.1 hnd
        by_cases hz : g i j = 0
        · rw [hz, Int.add_zero, hnd] at h; exact Bool.noConfusion h
        · exact hs i j hi hj hz hdv
    have hle : countNonInt m n q (fun i j => D i j + g i j) ≤ countNonInt m n q D :=
      cntN_mono (fun p hp => hkeep _ _ (hmn hp).1 (hmn hp).2)
    by_cases hlt : countNonInt m n q (fun i j => D i j + g i j) < countNonInt m n q D
    · exact ⟨_, hD1, hbox, hlt⟩
    · have hsame := cntN_eq_of_subset (fun p hp => hkeep _ _ (hmn hp).1 (hmn hp).2)
        (Nat.le_antisymm hle (Nat.le_of_not_lt hlt))
      have hsame' : ∀ i j, i < m → j < n → nonDiv q (D i j + g i j) = nonDiv q (D i j) := by
        intro i j hi hj
        have hp : i + m * j < m * n := by
          have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hj)
          rw [Nat.mul_succ] at this
          omega
        have := hsame (i + m * j) hp
        have e1 : (i + m * j) % m = i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
        have e2 : (i + m * j) / m = j := by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
        simp only [e1, e2] at this
        exact this
      have hs1 : ∀ i j, i < m → j < n → g i j ≠ 0 → ¬ q ∣ D i j + g i j := by
        intro i j hi hj hz
        rw [← nonDiv_true, hsame' i j hi hj, nonDiv_true]
        exact hs i j hi hj hz
      have hr1 : q ≤ (D i0 j0 + g i0 j0) % q + r := by
        have hnd := hs1 i0 j0 hi0 hj0 (by rw [h0]; decide)
        rw [h0] at hnd ⊢
        have f1 := Int.mul_ediv_add_emod (D i0 j0) q
        have f2 := Int.emod_nonneg (D i0 j0) (Int.ne_of_gt hq)
        have f3 := Int.emod_lt_of_pos (D i0 j0) hq
        have f4 : D i0 j0 % q + 1 ≠ q := by
          intro e
          exact hnd ⟨D i0 j0 / q + 1, by rw [Int.mul_add]; omega⟩
        have f5 : (D i0 j0 + 1) % q = D i0 j0 % q + 1 := by
          have : D i0 j0 + 1 = D i0 j0 % q + 1 + q * (D i0 j0 / q) := by omega
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [f5]; omega
      obtain ⟨D', h1, h2, h3⟩ := ih _ hD1 hs1 hr1
      exact ⟨D', h1, fun i j z hi hj h => hbox i j z hi hj (h2 i j z hi hj h), by omega⟩

/-- Every integer matrix with zero row and column sums, divided by `q`, rounds entrywise to an integer
matrix with zero row and column sums. -/
theorem transport_round {m n : Nat} {q : Int} (hq : 0 < q) (N : Nat) :
    ∀ D : Nat → Nat → Int, countNonInt m n q D ≤ N → ZeroSums m n D →
      ∃ Z : Nat → Nat → Int, ZeroSums m n Z ∧
        ∀ i j, i < m → j < n → BoxAt q (D i j) (Z i j) := by
  induction N with
  | zero =>
    intro D hN hD
    have h0 := cntN_eq_zero (Nat.le_zero.1 hN)
    have hdiv : ∀ i j, i < m → j < n → q * (D i j / q) = D i j := by
      intro i j hi hj
      have hp : i + m * j < m * n := by
        have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hj)
        rw [Nat.mul_succ] at this
        omega
      have := h0 (i + m * j) hp
      have e1 : (i + m * j) % m = i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      have e2 : (i + m * j) / m = j := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
      simp only [e1, e2, nonDiv_false] at this
      exact Int.mul_ediv_cancel' this
    refine ⟨fun i j => D i j / q, ⟨fun i hi => ?_, fun j hj => ?_⟩, fun i j _ _ => boxAt_floor hq _⟩
    · have h1 : q * sumN n (fun j => D i j / q) = 0 := by
        rw [← sumN_mul_left, sumN_congr (fun j hj => hdiv i j hi hj), hD.1 i hi]
      exact (Int.mul_eq_zero.1 h1).resolve_left (Int.ne_of_gt hq)
    · have h1 : q * sumN m (fun i => D i j / q) = 0 := by
        rw [← sumN_mul_left, sumN_congr (fun i hi => hdiv i j hi hj), hD.2 j hj]
      exact (Int.mul_eq_zero.1 h1).resolve_left (Int.ne_of_gt hq)
  | succ N ih =>
    intro D hN hD
    by_cases h0 : 0 < countNonInt m n q D
    · obtain ⟨p, hp, hnd⟩ := cntN_pos h0
      have hm : 0 < m := by
        cases m with
        | zero => rw [Nat.zero_mul] at hp; omega
        | succ m => omega
      obtain ⟨g, hg, hg1, hgs, i0, j0, hi0, hj0, hg0⟩ :=
        exists_cycle hD (Nat.mod_lt _ hm) (div_lt_of_lt hp) hnd
      obtain ⟨D', h1, h2, h3⟩ := push_cycle hq hg hg1 hi0 hj0 hg0 q.toNat D hD
        (fun i j _ _ hz => nonDiv_true.1 (hgs i j hz))
        (by have := Int.emod_nonneg (D i0 j0) (Int.ne_of_gt hq); omega)
      obtain ⟨Z, hZ, hb⟩ := ih D' (by omega) h1
      exact ⟨Z, hZ, fun i j hi hj => h2 i j _ hi hj (hb i j hi hj)⟩
    · exact ih D (by omega) hD

end AbelianWalsh
