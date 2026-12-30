/-
  Strike06Core.Sums — finite integer sums over lists, Boolean (F₂) parity sums,
  and a pigeonhole lemma.  Pure `Init`; no Mathlib, no axioms declared.
-/

namespace S06

/-! ## Integer sums over lists -/

/-- `tot l f = Σ_{a ∈ l} f a` (with multiplicity). -/
def tot {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun a acc => f a + acc) 0

section tot
variable {α β : Type}

@[simp] theorem tot_nil (f : α → Int) : tot [] f = 0 := rfl
@[simp] theorem tot_cons (a : α) (l : List α) (f : α → Int) :
    tot (a :: l) f = f a + tot l f := rfl

theorem tot_append (l₁ l₂ : List α) (f : α → Int) :
    tot (l₁ ++ l₂) f = tot l₁ f + tot l₂ f := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, tot_cons, ih]; omega

theorem tot_map (l : List α) (g : α → β) (f : β → Int) :
    tot (l.map g) f = tot l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, tot_cons, ih]

theorem tot_congr {l : List α} {f g : α → Int} (h : ∀ a ∈ l, f a = g a) :
    tot l f = tot l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tot_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem tot_add (l : List α) (f g : α → Int) :
    tot l (fun a => f a + g a) = tot l f + tot l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [tot_cons, ih]; omega

theorem tot_sub (l : List α) (f g : α → Int) :
    tot l (fun a => f a - g a) = tot l f - tot l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [tot_cons, ih]; omega

theorem tot_mul_left (l : List α) (c : Int) (f : α → Int) :
    tot l (fun a => c * f a) = c * tot l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [tot_cons, ih, Int.mul_add]

theorem tot_mul_right (l : List α) (c : Int) (f : α → Int) :
    tot l (fun a => f a * c) = tot l f * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [tot_cons, ih, Int.add_mul]

theorem tot_neg (l : List α) (f : α → Int) :
    tot l (fun a => -f a) = -tot l f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [tot_cons, ih]; omega

theorem length_filter_add_not (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem filter_true' (l : List α) : l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.filter_cons, ih]

theorem tot_const (l : List α) (c : Int) :
    tot l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [tot_cons, ih, List.length_cons]
    rw [Int.natCast_add, Int.add_mul]; simp only [Int.natCast_one, Int.one_mul]; omega

theorem tot_zero (l : List α) : tot l (fun _ => (0 : Int)) = 0 := by
  rw [tot_const]; simp

theorem tot_le {l : List α} {f g : α → Int} (h : ∀ a ∈ l, f a ≤ g a) :
    tot l f ≤ tot l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    simp only [tot_cons]
    exact Int.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem tot_nonneg {l : List α} {f : α → Int} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ tot l f := by
  have := tot_le (l := l) (f := fun _ => 0) h
  rwa [tot_zero] at this

theorem tot_comm (l : List α) (m : List β) (f : α → β → Int) :
    tot l (fun a => tot m (fun b => f a b)) = tot m (fun b => tot l (fun a => f a b)) := by
  induction l with
  | nil => simp only [tot_nil]; exact (tot_zero m).symm
  | cons a l ih =>
    simp only [tot_cons, ih]
    exact (tot_add m (fun b => f a b) (fun b => tot l (fun a => f a b))).symm

theorem tot_mul_tot (l : List α) (m : List β) (f : α → Int) (g : β → Int) :
    tot l f * tot m g = tot l (fun a => tot m (fun b => f a * g b)) := by
  rw [← tot_mul_right]
  apply tot_congr; intro a _
  rw [← tot_mul_left]

/-- Sum of an indicator over a duplicate-free list containing the point. -/
theorem tot_ite_eq_of_mem [DecidableEq α] {l : List α} (hn : l.Nodup) {a : α} (ha : a ∈ l)
    (c : Int) : tot l (fun b => if b = a then c else 0) = c := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [tot_cons]
    have hn' := List.nodup_cons.mp hn
    by_cases hb : b = a
    · subst hb
      have h0 : tot l (fun x => if x = b then c else 0) = tot l (fun _ => 0) := by
        apply tot_congr; intro x hx
        have : x ≠ b := fun h => hn'.1 (h ▸ hx)
        simp [this]
      rw [tot_zero] at h0
      simp [h0]
    · have ha' : a ∈ l := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hb
        | inr h => exact h
      simp [hb, ih hn'.2 ha']

/-- Lower bound by two distinct points for a nonnegative summand. -/
theorem tot_ge_two [DecidableEq α] {l : List α} (hn : l.Nodup) {f : α → Int}
    (hf : ∀ x ∈ l, 0 ≤ f x) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    f a + f b ≤ tot l f := by
  have h1 : tot l (fun x => (if x = a then f a else 0) + (if x = b then f b else 0)) ≤ tot l f := by
    apply tot_le; intro x hx
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]; exact hf x hx
  rw [tot_add, tot_ite_eq_of_mem hn ha, tot_ite_eq_of_mem hn hb] at h1
  exact h1

theorem tot_ge_one [DecidableEq α] {l : List α} (hn : l.Nodup) {f : α → Int}
    (hf : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) : f a ≤ tot l f := by
  have h1 : tot l (fun x => if x = a then f a else 0) ≤ tot l f := by
    apply tot_le; intro x hx
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa]; exact hf x hx
  rwa [tot_ite_eq_of_mem hn ha] at h1

/-- Counting a predicate as a sum of indicators. -/
theorem tot_ite_count (l : List α) (p : α → Bool) :
    tot l (fun a => if p a then 1 else 0) = ((l.filter p).length : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tot_cons, ih, List.filter_cons]
    cases p a <;> simp; omega

/-- `Σ (if p then -1 else 1) = |l| - 2·#p`. -/
theorem tot_sign (l : List α) (p : α → Bool) :
    tot l (fun a => if p a then -1 else 1) = (l.length : Int) - 2 * ((l.filter p).length : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tot_cons, ih, List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

end tot

/-! ## Boolean parity sums (sums in F₂) -/

/-- `par l p = ⊕_{a ∈ l} p a` (xor-sum, with multiplicity). -/
def par {α : Type} (l : List α) (p : α → Bool) : Bool :=
  l.foldr (fun a acc => p a ^^ acc) false

section par
variable {α : Type}

@[simp] theorem par_nil (p : α → Bool) : par [] p = false := rfl
@[simp] theorem par_cons (a : α) (l : List α) (p : α → Bool) :
    par (a :: l) p = (p a ^^ par l p) := rfl

theorem par_append (l₁ l₂ : List α) (p : α → Bool) :
    par (l₁ ++ l₂) p = (par l₁ p ^^ par l₂ p) := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, par_cons, ih, Bool.xor_assoc]

theorem par_congr {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : par l p = par l q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [par_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem par_xor (l : List α) (p q : α → Bool) :
    par l (fun a => p a ^^ q a) = (par l p ^^ par l q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [par_cons, ih]
    cases p a <;> cases q a <;> cases par l p <;> cases par l q <;> rfl

theorem par_and_left (l : List α) (b : Bool) (p : α → Bool) :
    par l (fun a => b && p a) = (b && par l p) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [par_cons, ih]
    cases b <;> cases p a <;> cases par l p <;> rfl

theorem par_false (l : List α) : par l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem par_filter (l : List α) (f p : α → Bool) :
    par (l.filter f) p = par l (fun a => f a && p a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, par_cons]
    cases f a <;> simp [ih]

theorem par_comm {β : Type} (l : List α) (m : List β) (f : α → β → Bool) :
    par l (fun a => par m (fun b => f a b)) = par m (fun b => par l (fun a => f a b)) := by
  induction l with
  | nil => simp only [par_nil]; exact (par_false m).symm
  | cons a l ih =>
    simp only [par_cons, ih]
    exact (par_xor m (fun b => f a b) (fun b => par l (fun a => f a b))).symm

theorem par_eq_false_of {l : List α} {p : α → Bool} (h : ∀ a ∈ l, p a = false) : par l p = false :=
  (par_congr h).trans (par_false l)

/-- Parity of a filter length. -/
theorem par_true_length (l : List α) (f : α → Bool) :
    par l f = ((l.filter f).length % 2 == 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [par_cons, ih, List.filter_cons]
    cases f a
    · simp
    · simp only [List.length_cons, Bool.true_xor]
      rcases Nat.mod_two_eq_zero_or_one (List.filter f l).length with h | h
      · have h2 : ((List.filter f l).length + 1) % 2 = 1 := by omega
        simp [h, h2]
      · have h2 : ((List.filter f l).length + 1) % 2 = 0 := by omega
        simp [h, h2]

/-- Over a duplicate-free list containing `a`, the parity of `q x && x == a` is `q a`. -/
theorem par_single [DecidableEq α] {l : List α} (hn : l.Nodup) {a : α} (ha : a ∈ l) (q : α → Bool) :
    par l (fun x => q x && decide (x = a)) = q a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [par_cons]
    have hn' := List.nodup_cons.mp hn
    by_cases hb : b = a
    · subst hb
      have h0 : par l (fun x => q x && decide (x = b)) = par l (fun _ => false) := by
        apply par_congr; intro x hx
        have : x ≠ b := fun h => hn'.1 (h ▸ hx)
        simp [this]
      rw [par_false] at h0
      simp [h0]
    · have ha' : a ∈ l := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hb
        | inr h => exact h
      simp [hb, ih hn'.2 ha']

end par

/-! ## Pigeonhole -/

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hn, hs => by
    have hn' := List.nodup_cons.mp hn
    have ha : a ∈ l₂ := hs a (List.mem_cons_self ..)
    have hsub : ∀ b ∈ l₁, b ∈ l₂.erase a := by
      intro b hb
      have hba : b ≠ a := fun h => hn'.1 (h ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (hs b (List.mem_cons_of_mem _ hb))
    have ih := length_le_of_nodup_subset hn'.2 hsub
    have hlen := List.length_erase_of_mem ha
    simp only [List.length_cons]
    have : 0 < l₂.length := List.length_pos_of_mem ha
    omega

end S06
