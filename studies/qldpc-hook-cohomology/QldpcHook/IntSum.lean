import QldpcHook.Base.Group

/-!
# Finite sums of integers and parities of finite sums

Choice-free versions of the few facts used later: exchange of sums, reindexing over a group, sums of
one sign, and the parity `par l P` of the number of entries of `l` with property `P`.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

section
variable {α β : Type}

/-- The sum of the integers `f a` over the list `l`. -/
def isum : List α → (α → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + isum l f

theorem isum_congr {l : List α} {f g : α → Int} (h : ∀ a, a ∈ l → f a = g a) : isum l f = isum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a + isum l f = g a + isum l g
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem isum_ext {l : List α} {f g : α → Int} (h : ∀ a, f a = g a) : isum l f = isum l g :=
  isum_congr fun a _ => h a

theorem isum_zero (l : List α) : isum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => show 0 + isum l _ = 0; rw [ih]; rfl

theorem isum_eq_zero {l : List α} {f : α → Int} (h : ∀ a, a ∈ l → f a = 0) : isum l f = 0 :=
  (isum_congr h).trans (isum_zero l)

theorem int_add_swap (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by
  rw [Int.add_assoc, Int.add_assoc, ← Int.add_assoc b, ← Int.add_assoc c, Int.add_comm b c]

theorem isum_add (l : List α) (f g : α → Int) :
    isum l (fun a => f a + g a) = isum l f + isum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a + g a + isum l _ = f a + isum l f + (g a + isum l g)
    rw [ih, int_add_swap]

theorem isum_mul (l : List α) (f : α → Int) (c : Int) : isum l (fun a => f a * c) = isum l f * c := by
  induction l with
  | nil => exact (Int.zero_mul c).symm
  | cons a l ih => show f a * c + isum l _ = (f a + isum l f) * c; rw [ih, Int.add_mul]

theorem mul_isum (l : List α) (f : α → Int) (c : Int) : isum l (fun a => c * f a) = c * isum l f := by
  rw [Int.mul_comm, ← isum_mul]; exact isum_ext fun a => Int.mul_comm _ _

theorem isum_comm (l : List α) (r : List β) (f : α → β → Int) :
    isum l (fun a => isum r (f a)) = isum r (fun b => isum l (fun a => f a b)) := by
  induction l with
  | nil => exact (isum_zero r).symm
  | cons a l ih =>
    show isum r (f a) + isum l _ = isum r (fun b => f a b + isum l (fun a => f a b))
    rw [ih, isum_add]

theorem isum_single {l : List α} (hn : l.Nodup) {a : α} (ha : a ∈ l) {f : α → Int}
    (h : ∀ b, b ∈ l → b ≠ a → f b = 0) : isum l f = f a := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons c l ih =>
    rw [List.nodup_cons] at hn
    show f c + isum l f = f a
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [isum_eq_zero fun b hb => h b (List.mem_cons_of_mem _ hb) fun e => hn.1 (e ▸ hb), Int.add_zero]
    · rw [h c (List.mem_cons_self ..) fun e => hn.1 (e ▸ ha'), Int.zero_add]
      exact ih hn.2 ha' fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem isum_nonneg {l : List α} {f : α → Int} (h : ∀ a, a ∈ l → 0 ≤ f a) : 0 ≤ isum l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
    exact Int.add_nonneg (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem isum_le {l : List α} {f g : α → Int} (h : ∀ a, a ∈ l → f a ≤ g a) : isum l f ≤ isum l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
    exact Int.add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem isum_nonpos {l : List α} {f : α → Int} (h : ∀ a, a ∈ l → f a ≤ 0) : isum l f ≤ 0 :=
  Int.le_trans (isum_le h) (Int.le_of_eq (isum_zero l))

/-- If terms of one sign add up to at least zero, every term is zero. -/
theorem isum_terms_zero {l : List α} {f : α → Int} (h : ∀ a, a ∈ l → f a ≤ 0) (hs : 0 ≤ isum l f) :
    ∀ a, a ∈ l → f a = 0 := by
  induction l with
  | nil => exact fun a ha => absurd ha List.not_mem_nil
  | cons c l ih =>
    have hs : 0 ≤ f c + isum l f := hs
    have hc := h c (List.mem_cons_self ..)
    have hl : isum l f ≤ 0 := isum_nonpos fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hc0 : 0 ≤ f c := Int.le_trans hs (Int.le_trans (Int.add_le_add_left hl _) (Int.le_of_eq (Int.add_zero _)))
    have hl0 : 0 ≤ isum l f :=
      Int.le_trans hs (Int.le_trans (Int.add_le_add_right hc _) (Int.le_of_eq (Int.zero_add _)))
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Int.le_antisymm hc hc0
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) hl0 a ha

theorem isum_natCast (l : List α) (f : α → Nat) : isum l (fun a => (f a : Int)) = (sum l f : Nat) := by
  induction l with
  | nil => rfl
  | cons a l ih => show (f a : Int) + isum l _ = ((f a + sum l f : Nat) : Int); rw [ih]; rfl

/-- Summing over a finite group is unchanged by a bijective change of variable. -/
theorem isum_reindex {G : Type} [FinGrp G] [DecidableEq G] (φ ψ : G → G) (h1 : ∀ g, ψ (φ g) = g)
    (h2 : ∀ g, φ (ψ g) = g) (f : G → Int) :
    isum (elems (G := G)) (fun g => f (φ g)) = isum elems f := by
  have e : ∀ g, f (φ g) = isum elems (fun q => if q = φ g then f q else 0) := fun g => by
    rw [isum_single nodup (complete (φ g))]
    · simp only [↓reduceIte]
    · intro b _ hb; simp only [hb, ↓reduceIte]
  rw [isum_ext e, isum_comm]
  refine isum_ext fun q => ?_
  rw [isum_single nodup (complete (ψ q))]
  · simp only [h2, ↓reduceIte]
  · intro g _ hg
    have : ¬ q = φ g := fun h => hg (by rw [h, h1])
    simp only [this, ↓reduceIte]

end

/-! ## Parities -/

/-- The parity of a natural number: `true` for odd. -/
def odd (n : Nat) : Bool := decide (n % 2 = 1)

theorem odd_add (a b : Nat) : odd (a + b) = (odd a ^^ odd b) := by
  unfold odd
  rw [Nat.add_mod]
  rcases mod_two_cases a with ha | ha <;> rcases mod_two_cases b with hb | hb <;> rw [ha, hb] <;> rfl

theorem odd_ind (b : Bool) : odd (ind b) = b := by cases b <;> rfl

theorem odd_false {n : Nat} : odd n = false ↔ n % 2 = 0 := by
  unfold odd
  rcases mod_two_cases n with h | h <;> rw [h] <;> decide

theorem xor_swap (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  revert a b c d; decide

theorem xor_eq_false {a b : Bool} : (a ^^ b) = false ↔ a = b := by revert a b; decide

section
variable {α β : Type}

/-- The parity of the number of entries `a` of `l` with `P a`. -/
def par (l : List α) (P : α → Bool) : Bool := odd (sum l fun a => ind (P a))

theorem par_nil (P : α → Bool) : par [] P = false := rfl

theorem par_cons (a : α) (l : List α) (P : α → Bool) : par (a :: l) P = (P a ^^ par l P) := by
  show odd (ind (P a) + sum l _) = _
  rw [odd_add, odd_ind]; rfl

theorem par_congr {l : List α} {P R : α → Bool} (h : ∀ a, a ∈ l → P a = R a) : par l P = par l R :=
  congrArg odd (sum_congr fun a ha => by rw [h a ha])

theorem par_ext {l : List α} {P R : α → Bool} (h : ∀ a, P a = R a) : par l P = par l R :=
  par_congr fun a _ => h a

theorem par_false {l : List α} {P : α → Bool} (h : ∀ a, a ∈ l → P a = false) : par l P = false := by
  unfold par
  rw [sum_eq_zero fun a ha => by rw [h a ha]; rfl]; rfl

theorem par_append (l r : List α) (P : α → Bool) : par (l ++ r) P = (par l P ^^ par r P) := by
  unfold par; rw [sum_append, odd_add]

theorem par_xor (l : List α) (P R : α → Bool) : par l (fun a => P a ^^ R a) = (par l P ^^ par l R) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [par_cons, par_cons, par_cons, ih, xor_swap]

theorem par_and (l : List α) (b : Bool) (P : α → Bool) : par l (fun a => b && P a) = (b && par l P) := by
  cases b
  · exact par_false fun _ _ => rfl
  · exact par_ext fun _ => rfl

theorem par_map (l : List α) (h : α → β) (P : β → Bool) : par (l.map h) P = par l (fun a => P (h a)) := by
  unfold par; rw [sum_map]

theorem par_comm (l : List α) (r : List β) (P : α → β → Bool) :
    par l (fun a => par r (P a)) = par r (fun b => par l (fun a => P a b)) := by
  induction l with
  | nil => exact (par_false fun _ _ => rfl).symm
  | cons a l ih =>
    rw [par_cons, ih, ← par_xor]
    exact par_ext fun b => (par_cons _ _ _).symm

theorem par_single {l : List α} (hn : l.Nodup) {a : α} (ha : a ∈ l) {P : α → Bool}
    (h : ∀ b, b ∈ l → b ≠ a → P b = false) : par l P = P a := by
  unfold par
  rw [sum_single hn ha fun b hb hne => by rw [h b hb hne]; rfl, odd_ind]

/-- The parity of a double sum of indicators. -/
theorem par_par (l : List α) (r : List β) (P : α → β → Bool) :
    par l (fun a => par r (P a)) = odd (sum l fun a => sum r fun b => ind (P a b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [par_cons, ih]; exact (odd_add _ _).symm

theorem exists_of_par {l : List α} {P : α → Bool} (h : par l P = true) : ∃ a, a ∈ l ∧ P a = true := by
  induction l with
  | nil => exact absurd h Bool.false_ne_true
  | cons a l ih =>
    cases hp : P a with
    | true => exact ⟨a, List.mem_cons_self .., hp⟩
    | false =>
      rw [par_cons, hp, Bool.false_xor] at h
      obtain ⟨b, hb, hP⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hP⟩

end

end QldpcHook
