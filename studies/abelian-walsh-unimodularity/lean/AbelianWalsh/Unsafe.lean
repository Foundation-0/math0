import AbelianWalsh.SafeRules

/-
Circuit criterion for failure of safety, and the circuits of the excluded sets.
-/

namespace AbelianWalsh

/-! ## The circuit criterion -/

/-- A null function `g` with `|g x0| = m >= 2`, such that every integer null function supported inside
the support of `g` has value at `x0` divisible by `m`, refutes safety. -/
theorem not_safe_of_circuit {k : Nat} {S : Subset k} (g : V k → Int) (hg : IsNull S g) (x0 : V k)
    (m : Int) (hm : 2 ≤ m) (hx0 : g x0 = m ∨ g x0 = -m)
    (h : ∀ z : V k → Int, IsNull S z → (∀ x, g x = 0 → z x = 0) → m ∣ z x0) : ¬ Safe k S := by
  intro hS
  have hm0 : 0 < m := by omega
  obtain ⟨z, hz, hn⟩ := safe_iff_zero.1 hS m hm0 g hg
  obtain ⟨t, ht⟩ := h z hn (fun x hx => hz.zero hm0 hx)
  have b := hz x0
  rw [ht] at b
  have big : ∀ e : Int, -m < m * e → m * e < m → e = 0 := fun e h1 h2 => box_zero hm0 h1 h2
  have two : ∀ e : Int, 0 < m * e → m * e < 2 * m → e = 1 := by
    intro e h1 h2
    have a : m * 0 < m * e := by rw [Int.mul_zero]; exact h1
    have c : m * e < m * 2 := by rw [Int.mul_comm m 2]; exact h2
    have a' := Int.lt_of_mul_lt_mul_left a (Int.le_of_lt hm0)
    have c' := Int.lt_of_mul_lt_mul_left c (Int.le_of_lt hm0)
    omega
  have small : ∀ e : Int, m * e = 1 → False := by
    intro e he
    have h1 : 0 < m * e := by omega
    have h2 : m * e < 2 * m := by omega
    rw [two e h1 h2, Int.mul_one] at he
    omega
  rcases hx0 with hx | hx
  · rw [hx] at b
    have e1 := two (m * t) (by omega) (by omega)
    exact small t e1
  · rw [hx] at b
    have e1 := two (-(m * t)) (by rw [Int.mul_neg]; omega) (by rw [Int.mul_neg]; omega)
    exact small (-t) (by rw [Int.mul_neg]; exact e1)

/-- The function with the listed values, zero beyond the end of the list. -/
def ofVals {k : Nat} (l : List Int) : V k → Int := fun x => l.getD (toNat x) 0

/-- A finitely checkable certificate: multipliers `lam` on the protected channels whose character
combination is `c` at `x0` and `0` elsewhere on the support of `g`, modulo `c * m`. -/
structure Cert {k : Nat} (S : Subset k) (g lam : V k → Int) (x0 : V k) (m c : Int) : Prop where
  null : ∀ s, S s = true → walsh s g = 0
  supp : ∀ s, S s = false → lam s = 0
  comb : ∀ x, g x = 0 ∨ c * m ∣ walsh x lam - (if x = x0 then c else 0)

theorem Cert.not_safe {k : Nat} {S : Subset k} {g lam : V k → Int} {x0 : V k} {m c : Int}
    (h : Cert S g lam x0 m c) (hm : 2 ≤ m) (hc : c ≠ 0) (hx0 : g x0 = m ∨ g x0 = -m) :
    ¬ Safe k S := by
  refine not_safe_of_circuit g h.null x0 m hm hx0 (fun z hz hsupp => ?_)
  have zero : isum (fun x => walsh x lam * z x) = 0 := by
    have e : ∀ x, walsh x lam * z x = isum (fun s => chi x s * lam s * z x) :=
      fun x => (isum_mul_right (z x) _).symm
    rw [isum_congr e, isum_swap]
    refine isum_eq_zero (fun s => ?_)
    have e2 : ∀ x, chi x s * lam s * z x = lam s * (chi s x * z x) := by
      intro x; rw [chi_comm x s, Int.mul_comm (chi s x), Int.mul_assoc]
    rw [isum_congr e2, isum_mul_left]
    cases hs : S s
    · rw [h.supp s hs, Int.zero_mul]
    · have := hz s hs
      unfold walsh at this
      rw [this, Int.mul_zero]
  let e : V k → Int := fun x => (walsh x lam - (if x = x0 then c else 0)) / (c * m)
  have split : ∀ x, walsh x lam * z x =
      (if x = x0 then c * z x else 0) + c * m * (e x * z x) := by
    intro x
    rcases h.comb x with hg | hd
    · rw [hsupp x hg]
      simp only [Int.mul_zero, ite_self, Int.add_zero]
    · have h1 : c * m * e x = walsh x lam - (if x = x0 then c else 0) := Int.mul_ediv_cancel' hd
      rw [← Int.mul_assoc, h1, Int.sub_mul]
      by_cases hx : x = x0
      · rw [ite_eq_left hx, ite_eq_left hx]; omega
      · rw [ite_eq_right hx, ite_eq_right hx, Int.zero_mul]; omega
  rw [isum_congr split, isum_add, isum_single x0 (fun x => c * z x), isum_mul_left, Int.mul_assoc,
    ← Int.mul_add] at zero
  have := (Int.mul_eq_zero.1 zero).resolve_left hc
  exact Int.dvd_of_emod_eq_zero (by
    rw [show z x0 = m * -(isum (fun x => e x * z x)) by rw [Int.mul_neg]; omega,
      Int.mul_emod_right])

/-! ## The infinite family -/

theorem const_of_walsh {k : Nat} {f : V k → Int} (h : ∀ t, t ≠ 0 → walsh t f = 0) (x : V k) :
    2 ^ k * f x = isum f := by
  rw [← walsh_inversion f x]
  have e : ∀ t, chi t x * walsh t f = if t = 0 then isum f else 0 := by
    intro t
    by_cases ht : t = 0
    · rw [ite_eq_left ht, ht, chi_zero_left, Int.one_mul]
      exact isum_congr (fun y => by rw [chi_zero_left, Int.one_mul])
    · rw [ite_eq_right ht, h t ht, Int.mul_zero]
  rw [isum_congr e, isum_single 0 (fun _ => isum f)]

/-- The exchanged hyperplane is not safe. -/
theorem not_safe_exchange (k : Nat) (hk : 2 ≤ k) : ¬ Safe (k+1) (exchange k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hm : (2 : Int) ≤ 2 ^ n := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have : (0 : Int) < 2 ^ j := Int.pow_pos (by decide)
    rw [Int.pow_succ]; omega
  let g0 : V (n + 1) → Int := fun x => if x = 0 then 2 ^ n else 0
  let g1 : V (n + 1) → Int := fun x => 1 - g0 x
  let g : V (n + 2) → Int := fun y => if head y = true then g1 (tail y) else g0 (tail y)
  have sum0 : isum g0 = 2 ^ n := isum_single 0 (fun _ => (2 : Int) ^ n)
  have sum1 : isum g1 = 2 ^ n := by
    show isum (fun x => 1 - g0 x) = _
    rw [isum_sub, isum_one, sum0, Int.pow_succ]; omega
  have channel0 : ∀ x, exchange (n + 1) (cons false x) = !decide (x = 0) := fun _ => rfl
  have channel1 : ∀ x, exchange (n + 1) (cons true x) = decide (x = 0) := fun _ => rfl
  have hg : IsNull (exchange (n + 1)) g := by
    intro s hs
    rw [← cons_head_tail s] at hs ⊢
    cases hh : head s
    · rw [hh, channel0, Bool.not_eq_true', decide_eq_false_iff_not] at hs
      rw [walsh_cons_false, ← walsh_add]
      have e : (fun u => g (cons false u) + g (cons true u)) = fun _ => 1 := by
        funext u
        show g0 u + (1 - g0 u) = 1
        omega
      rw [e]
      unfold walsh
      rw [isum_congr (fun x => Int.mul_one _), isum_chi, ite_eq_right hs]
    · rw [hh, channel1, decide_eq_true_iff] at hs
      rw [walsh_cons_true, hs]
      have e : ∀ v : V (n + 1) → Int, walsh 0 v = isum v := fun v =>
        isum_congr (fun x => by rw [chi_zero_left, Int.one_mul])
      rw [e, e]
      show isum g0 - isum g1 = 0
      rw [sum0, sum1]; omega
  refine not_safe_of_circuit g hg (cons false 0) (2 ^ n) hm (Or.inl (ite_eq_left rfl))
    (fun z hz hsupp => ?_)
  have off : ∀ u, u ≠ 0 → z (cons false u) = 0 := fun u hu =>
    hsupp (cons false u) (ite_eq_right hu)
  have s0 : isum (fun u => z (cons false u)) = z (cons false 0) := by
    refine Eq.trans (isum_congr (fun u => ?_)) (isum_single 0 (fun _ => z (cons false 0)))
    by_cases hu : u = 0
    · rw [ite_eq_left hu, hu]
    · rw [ite_eq_right hu, off u hu]
  have s1 : isum (fun u => z (cons false u)) = isum (fun u => z (cons true u)) := by
    have h1 := hz (cons true 0) (by rw [channel1]; exact decide_eq_true rfl)
    rw [walsh_cons_true] at h1
    have e : ∀ v : V (n + 1) → Int, walsh 0 v = isum v := fun v =>
      isum_congr (fun x => by rw [chi_zero_left, Int.one_mul])
    rw [e, e] at h1
    omega
  have const := const_of_walsh (f := fun u => z (cons false u) + z (cons true u)) (fun t ht => by
    rw [walsh_add, ← walsh_cons_false]
    refine hz _ ?_
    rw [channel0, decide_eq_false ht]; rfl) 0
  rw [isum_add, ← s1, s0, Int.pow_succ] at const
  refine ⟨z (cons false 0) + z (cons true 0), ?_⟩
  have h2 : (2 : Int) ^ n * 2 * (z (cons false 0) + z (cons true 0)) =
      2 * (2 ^ n * (z (cons false 0) + z (cons true 0))) := by
    rw [Int.mul_comm ((2 : Int) ^ n), Int.mul_assoc]
  omega

/-! ## The sporadic sets -/

def sixNull : V 4 → Int :=
  ofVals [-2, 1, 1, 0, 1, 0, 1, 0, 1, 1]

def sixLam : V 4 → Int :=
  ofVals [0, 3, 1, 0, 1, 0, 1, 0, -1, -1]

theorem six_cert : Cert (AbelianWalsh.six) sixNull sixLam (vec 4 0) 2 4 :=
  ⟨by decide, by decide, by decide⟩

theorem not_safe_six : ¬ Safe 4 (AbelianWalsh.six) :=
  six_cert.not_safe (by decide) (by decide) (by decide)

def tenNull : V 4 → Int :=
  ofVals [1, 0, 1, 0, 0, -1, 1, 0, 1, -1, 1, -1, 0, -2, 1, -1]

def tenLam : V 4 → Int :=
  ofVals [1, 0, 0, -1, 0, 1, 0, -1, 0, 0, 1, 1, -1, -1, 1, -1]

theorem ten_cert : Cert (comp AbelianWalsh.six) tenNull tenLam (vec 4 13) 2 4 :=
  ⟨by decide, by decide, by decide⟩

theorem not_safe_ten : ¬ Safe 4 (comp AbelianWalsh.six) :=
  ten_cert.not_safe (by decide) (by decide) (by decide)

def eightNull : V 4 → Int :=
  ofVals [-1, 2, 0, 0, 0, -1, 1, -1, 0, -1, -1, 1, 1]

def eightLam : V 4 → Int :=
  ofVals [-1, -1, -1, -1, 2, 0, 0, 0, 2]

theorem eight_cert : Cert (AbelianWalsh.eight) eightNull eightLam (vec 4 1) 2 4 :=
  ⟨by decide, by decide, by decide⟩

theorem not_safe_eight : ¬ Safe 4 (AbelianWalsh.eight) :=
  eight_cert.not_safe (by decide) (by decide) (by decide)

def fifteenNull : V 5 → Int :=
  ofVals [1, -1, -2, 0, 1, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, -1, 0, 0, 1, 0, -1]

def fifteenLam : V 5 → Int :=
  ofVals [1, 0, 1, 0, 1, 1, -2, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -2]

theorem fifteen_cert : Cert (AbelianWalsh.fifteen) fifteenNull fifteenLam (vec 5 2) 2 4 :=
  ⟨by decide, by decide, by decide⟩

theorem not_safe_fifteen : ¬ Safe 5 (AbelianWalsh.fifteen) :=
  fifteen_cert.not_safe (by decide) (by decide) (by decide)

def seventeenNull : V 5 → Int :=
  ofVals [1, 0, -1, -2, 1, 1, -1, -1, 0, 1, -1, 0, 1, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1,
    0, 0, 1, 1]

def seventeenLam : V 5 → Int :=
  ofVals [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, -1, 1, 0, 0, -1, 0, -1]

theorem seventeen_cert : Cert (comp AbelianWalsh.fifteen) seventeenNull seventeenLam (vec 5 3) 2 4 :=
  ⟨by decide, by decide, by decide⟩

theorem not_safe_seventeen : ¬ Safe 5 (comp AbelianWalsh.fifteen) :=
  seventeen_cert.not_safe (by decide) (by decide) (by decide)

/-! ## The list -/

/-- No excluded set is safe. -/
theorem Forbidden.not_safe {k} {S : Subset k} (h : Forbidden k S) : ¬ Safe k S := by
  induction h with
  | exchange k hk => exact not_safe_exchange k hk
  | six => exact not_safe_six
  | ten => exact not_safe_ten
  | eight => exact not_safe_eight
  | fifteen => exact not_safe_fifteen
  | seventeen => exact not_safe_seventeen
  | @affine k S f b _ ih =>
    intro hS
    refine ih ?_
    have h := Safe.affine f.symm (f.inv b) hS
    have e : (fun x => S (f.to (f.symm.to x + f.inv b) + b)) = S := by
      funext x
      show S (f.to (f.inv x + f.inv b) + b) = S x
      rw [f.map_add, f.to_inv, f.to_inv, add_right_cancel']
    rw [e] at h
    exact h

end AbelianWalsh
