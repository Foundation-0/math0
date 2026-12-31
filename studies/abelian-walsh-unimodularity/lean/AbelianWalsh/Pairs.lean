import AbelianWalsh.Missing

/-
The pair lemma: a series pair of one minor and a parallel pair of another give a set of four labels
that is both a cycle and a cocycle.
-/

namespace AbelianWalsh

/-- An elementary abelian 2-group, that is, a vector space over `GF(2)`. -/
class EA (E : Type) extends Add E, Zero E where
  add_assoc : ∀ x y z : E, x + y + z = x + (y + z)
  add_comm : ∀ x y : E, x + y = y + x
  zero_add : ∀ x : E, 0 + x = x
  add_self : ∀ x : E, x + x = 0

namespace EA
variable {E : Type} [EA E]

theorem add_zero (x : E) : x + 0 = x := by rw [EA.add_comm, EA.zero_add]

theorem add_cancel (x y : E) : x + (x + y) = y := by
  rw [← EA.add_assoc, EA.add_self, EA.zero_add]

theorem add_right_cancel (x y : E) : x + y + y = x := by
  rw [EA.add_assoc, EA.add_self, EA.add_zero]

theorem add_eq_zero {x y : E} (h : x + y = 0) : x = y := by
  have := EA.add_right_cancel x y
  rw [h, EA.zero_add] at this; exact this.symm

theorem add_left_comm (x y z : E) : x + (y + z) = y + (x + z) := by
  rw [← EA.add_assoc, EA.add_comm x y, EA.add_assoc]

theorem add4 (a b c d : E) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [EA.add_assoc, EA.add_assoc, add_left_comm b c d]

end EA

/-- `F_2^k` is an example. -/
instance (k : Nat) : EA (V k) :=
  { add_assoc := AbelianWalsh.add_assoc, add_comm := AbelianWalsh.add_comm,
    zero_add := AbelianWalsh.zero_add, add_self := AbelianWalsh.add_self }

/-- A linear functional on an elementary abelian 2-group. -/
def Additive {E : Type} [EA E] (l : E → Bool) : Prop := ∀ x y, l (x + y) = (l x ^^ l y)

theorem Additive.zero {E : Type} [EA E] {l : E → Bool} (h : Additive l) : l 0 = false := by
  have := h 0 0
  rw [EA.add_zero, Bool.xor_self] at this; exact this

/-- Sum of the vectors `c x` over the labels `x` in `S`. -/
def esum {E : Type} [EA E] : {k : Nat} → Subset k → (V k → E) → E
  | 0, S, c => if S () then c () else 0
  | _ + 1, S, c => esum (fun x => S (cons false x)) (fun x => c (cons false x)) +
      esum (fun x => S (cons true x)) (fun x => c (cons true x))

theorem esum_empty {E : Type} [EA E] {k : Nat} (c : V k → E) : esum (fun _ => false) c = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => unfold esum; rw [ih, ih, EA.add_self]

theorem esum_union_disj {E : Type} [EA E] {k : Nat} {S T : Subset k} (c : V k → E)
    (h : ∀ x, S x = true → T x = true → False) :
    esum (fun x => S x || T x) c = esum S c + esum T c := by
  induction k with
  | zero =>
    show (if (S () || T ()) then c () else 0) = (if S () then c () else 0) + (if T () then c () else 0)
    cases hS : S ()
    · exact (EA.zero_add _).symm
    · cases hT : T ()
      · exact (EA.add_zero _).symm
      · exact (h () hS hT).elim
  | succ k ih =>
    unfold esum
    rw [ih (fun x => c (cons false x)) (fun x => h _), ih (fun x => c (cons true x)) (fun x => h _),
      EA.add4]

theorem esum_single {E : Type} [EA E] {k : Nat} (a : V k) (c : V k → E) :
    esum (fun x => decide (x = a)) c = c a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← cons_head_tail a]
    generalize head a = b
    generalize tail a = a
    have same : ∀ b : Bool, (fun x : V k => decide (cons b x = cons b a)) = fun x => decide (x = a) :=
      fun b => funext fun x => decide_eq_decide.2
        ⟨fun h => congrArg tail h, fun h => by rw [h]⟩
    have diff : ∀ b b' : Bool, b ≠ b' →
        (fun x : V k => decide (cons b x = cons b' a)) = fun _ => false :=
      fun b b' hb => funext fun x => decide_eq_false fun h => hb (congrArg head h)
    unfold esum
    cases b
    · rw [same, diff true false (by decide), ih, esum_empty, EA.add_zero]
    · rw [same, diff false true (by decide), ih, esum_empty, EA.zero_add]

/-- **Pair lemma.** `W = F_2^k` acts linearly on `E` through `g`, permuting the columns `c x`. A series
pair off `e` and a parallel pair summing to `e` give four labels with column sum zero that carry a
functional vanishing on `e` and `f`. -/
theorem cyc4 {k : Nat} {E : Type} [EA E] (c : V k → E) (g : V k → E → E)
    (gadd : ∀ w x y, g w (x + y) = g w x + g w y) (hg : ∀ w x, g w (c x) = c (x + w))
    (e f : E) (ge : ∀ w, g w e = e) (big : 2 < 2 ^ k)
    (fact2 : ∀ l : E → Bool, Additive l → ∀ i j : V k, i ≠ j → l e = false → l f = false →
      ¬ ∀ x, l (c x) = true ↔ (x = i ∨ x = j))
    (ser : ∃ (l : E → Bool) (i j : V k), Additive l ∧ i ≠ j ∧ l e = false ∧
      ∀ x, l (c x) = true ↔ (x = i ∨ x = j))
    (par : ∃ u v : V k, u ≠ v ∧ c u + c v = e) :
    ∃ X : Subset k, card X = 4 ∧ esum X c = 0 ∧
      ∃ l : E → Bool, Additive l ∧ l e = false ∧ l f = false ∧ ∀ x, l (c x) = X x := by
  obtain ⟨l, i, j, ladd, ij, le, hl⟩ := ser
  obtain ⟨u, v, uv, huv⟩ := par
  obtain ⟨a, ha⟩ : ∃ a, a = u + v := ⟨_, rfl⟩
  have a0 : a ≠ 0 := by rw [ha]; exact add_ne_zero uv
  -- every pair {x, x + a} sums to e
  have pr : ∀ x, c x + c (x + a) = e := by
    intro x
    have h := congrArg (g (u + x)) huv
    rw [gadd, hg, hg, ge] at h
    have h1 : u + (u + x) = x := add_cancel u x
    have h2 : v + (u + x) = x + a := by
      rw [ha, AbelianWalsh.add_comm x, AbelianWalsh.add_assoc, AbelianWalsh.add_left_comm]
    rwa [h1, h2] at h
  have ne1 : ∀ x : V k, x ≠ x + a := fun x h => a0 (add_left_eq_self.1 h.symm)
  -- the support of l is a whole pair
  have ja : j = i + a := by
    have h1 : l (c i) = true := (hl i).2 (.inl rfl)
    have h2 := congrArg l (pr i)
    rw [ladd, h1, le] at h2
    have h3 : l (c (i + a)) = true := by
      cases h : l (c (i + a))
      · rw [h] at h2; exact Bool.noConfusion h2
      · rfl
    rcases (hl _).1 h3 with h | h
    · exact absurd h.symm (ne1 i)
    · exact h.symm
  subst ja
  -- another pair
  obtain ⟨m, hm1, hm2⟩ : ∃ m : V k, m ≠ i ∧ m ≠ i + a := by
    have h : card (fun x => decide (x = i) || decide (x = i + a)) < 2 ^ k := by
      have := card_union_inter (fun x => decide (x = i)) (fun x => decide (x = i + a))
      rw [card_single, card_single] at this; omega
    obtain ⟨m, hm⟩ := exists_not_mem h
    rw [Bool.or_eq_false_iff] at hm
    exact ⟨m, of_decide_eq_false hm.1, of_decide_eq_false hm.2⟩
  let p : E → Bool := fun y => l (g (i + m) y)
  have padd : Additive p := fun x y => by
    show l (g (i + m) (x + y)) = _
    rw [gadd, ladd]
  have hp : ∀ x, p (c x) = true ↔ (x = m ∨ x = m + a) := by
    intro x
    show l (g (i + m) (c x)) = true ↔ _
    rw [hg, hl]
    have t : ∀ z : V k, x + (i + m) = i + z ↔ x = m + z := by
      intro z
      have key : i + z + (i + m) = m + z := by
        rw [AbelianWalsh.add_assoc, AbelianWalsh.add_left_comm z, add_cancel,
          AbelianWalsh.add_comm]
      constructor
      · intro h
        rw [← key, ← h, add_right_cancel']
      · intro h
        rw [h, ← key, add_right_cancel']
    have t0 := t 0
    rw [AbelianWalsh.add_zero, AbelianWalsh.add_zero] at t0
    rw [t0, t a]
  have pe : p e = false := by
    show l (g _ e) = false
    rw [ge, le]
  have f1 : l f = true := by
    cases h : l f
    · exact absurd hl (fact2 l ladd _ _ ij le h)
    · rfl
  have f2 : p f = true := by
    cases h : p f
    · exact absurd hp (fact2 p padd _ _ (ne1 m) pe h)
    · rfl
  have k3 : i ≠ m + a := fun h => hm2 (by rw [h, add_right_cancel'])
  have k4 : i + a ≠ m + a := fun h => hm1 (by
    have := congrArg (· + a) h
    simp only [add_right_cancel'] at this
    exact this.symm)
  -- the four labels
  let S1 : Subset k := fun x => decide (x = i)
  let S2 : Subset k := fun x => S1 x || decide (x = i + a)
  let S3 : Subset k := fun x => S2 x || decide (x = m)
  let X : Subset k := fun x => S3 x || decide (x = m + a)
  have d2 : ∀ x, S1 x = true → decide (x = i + a) = true → False := fun x h1 h2 =>
    ne1 i ((of_decide_eq_true h1).symm.trans (of_decide_eq_true h2))
  have d3 : ∀ x, S2 x = true → decide (x = m) = true → False := fun x h1 h2 => by
    have e2 := of_decide_eq_true h2
    simp only [S2, S1, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h | h
    · exact hm1 (e2.symm.trans h)
    · exact hm2 (e2.symm.trans h)
  have d4 : ∀ x, S3 x = true → decide (x = m + a) = true → False := fun x h1 h2 => by
    have e2 := of_decide_eq_true h2
    simp only [S3, S2, S1, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with (h | h) | h
    · exact k3 (h.symm.trans e2)
    · exact k4 (h.symm.trans e2)
    · exact ne1 m (h.symm.trans e2)
  have Xmem : ∀ x, X x = true ↔ ((x = i ∨ x = i + a) ∨ (x = m ∨ x = m + a)) := fun x => by
    simp only [X, S3, S2, S1, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  refine ⟨X, ?_, ?_, fun y => l y ^^ p y, fun x y => ?_, ?_, ?_, fun x => ?_⟩
  · rw [card_union_disj d4, card_union_disj d3, card_union_disj d2]
    simp only [S1, card_single]
  · rw [esum_union_disj c d4, esum_union_disj c d3, esum_union_disj c d2]
    simp only [S1, esum_single]
    rw [EA.add_assoc (c i + c (i + a)), pr, pr, EA.add_self]
  · show (l (x + y) ^^ p (x + y)) = ((l x ^^ p x) ^^ (l y ^^ p y))
    rw [ladd, padd]
    cases l x <;> cases l y <;> cases p x <;> cases p y <;> rfl
  · show (l e ^^ p e) = false
    rw [le, pe]; rfl
  · show (l f ^^ p f) = false
    rw [f1, f2]; rfl
  · have h1 := hl x
    have h2 := hp x
    have ex : (x = i ∨ x = i + a) → ¬ (x = m ∨ x = m + a) := by
      intro h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact hm1 (h'.symm.trans h)
      · exact k3 (h.symm.trans h')
      · exact hm2 (h'.symm.trans h)
      · exact k4 (h.symm.trans h')
    have h3 := Xmem x
    rw [← h1, ← h2] at h3 ex
    show (l (c x) ^^ p (c x)) = X x
    revert h3 ex
    cases l (c x) <;> cases p (c x) <;> cases X x <;> decide

end AbelianWalsh
