import AbelianWalsh.Defs

/-
Linear isomorphisms, functionals and the coordinates of a quotient.
-/

namespace AbelianWalsh

/-! ## Linear isomorphisms -/

theorem LinIso.map_zero {k : Nat} (f : LinIso k) : f.to 0 = 0 := by
  have h := f.map_add 0 0
  rw [AbelianWalsh.add_zero] at h
  exact add_left_eq_self.1 h.symm

theorem LinIso.inv_add {k : Nat} (f : LinIso k) (x y : V k) : f.inv (x + y) = f.inv x + f.inv y := by
  have h : f.to (f.inv x + f.inv y) = x + y := by rw [f.map_add, f.to_inv, f.to_inv]
  rw [← h, f.inv_to]

/-- The inverse map. -/
def LinIso.symm {k : Nat} (f : LinIso k) : LinIso k :=
  ⟨f.inv, f.to, f.inv_add, f.to_inv, f.inv_to⟩

/-- Composition, `f` after `g`. -/
def LinIso.trans {k : Nat} (f g : LinIso k) : LinIso k :=
  ⟨fun x => f.to (g.to x), fun x => g.inv (f.inv x), fun x y => by rw [g.map_add, f.map_add],
    fun x => by rw [f.inv_to, g.inv_to], fun x => by rw [g.to_inv, f.to_inv]⟩

/-- The identity. -/
def LinIso.refl (k : Nat) : LinIso k :=
  ⟨fun x => x, fun x => x, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A scalar multiple. -/
def smul {k : Nat} (b : Bool) (a : V k) : V k := if b then a else 0

theorem smul_xor {k : Nat} (b c : Bool) (a : V k) : smul (b ^^ c) a = smul b a + smul c a := by
  cases b <;> cases c <;>
    simp [smul, AbelianWalsh.add_zero, AbelianWalsh.zero_add, AbelianWalsh.add_self]

/-! ## Coordinates adapted to a direction -/

/-- The coordinate dropped by `sec a`. -/
def piv : {k : Nat} → V (k + 1) → V (k + 1) → Bool
  | 0, _, y => head y
  | _ + 1, a, y => if head a then head y else piv (tail a) (tail y)

/-- The coordinates kept by `sec a`. -/
def drop : {k : Nat} → V (k + 1) → V (k + 1) → V k
  | 0, _, _ => ()
  | _ + 1, a, y => if head a then tail y else cons (head y) (drop (tail a) (tail y))

theorem sec_add {k : Nat} (a : V (k + 1)) (x y : V k) : sec a (x + y) = sec a x + sec a y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sec
    cases head a
    · show cons (head x ^^ head y) (sec (tail a) (tail x + tail y)) = _
      rw [ih]; rfl
    · rfl

theorem piv_add {k : Nat} (a x y : V (k + 1)) : piv a (x + y) = (piv a x ^^ piv a y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold piv
    cases head a
    · exact ih (tail a) (tail x) (tail y)
    · rfl

theorem piv_sec {k : Nat} (a : V (k + 1)) (x : V k) : piv a (sec a x) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold piv sec
    cases h : head a
    · exact ih (tail a) (tail x)
    · rfl

theorem piv_self {k : Nat} {a : V (k + 1)} (ha : a ≠ 0) : piv a a = true := by
  induction k with
  | zero =>
    show head a = true
    cases h : head a
    · exact absurd (by rw [← cons_head_tail a, h]; rfl) ha
    · rfl
  | succ k ih =>
    unfold piv
    cases h : head a
    · refine ih (fun h0 => ha ?_)
      rw [← cons_head_tail a, h, h0]; rfl
    · rfl

theorem drop_sec {k : Nat} (a : V (k + 1)) (x : V k) : drop a (sec a x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold drop sec
    cases h : head a
    · show cons (head x) (drop (tail a) (sec (tail a) (tail x))) = x
      rw [ih]; rfl
    · rfl

theorem sec_drop {k : Nat} {a y : V (k + 1)} (hy : piv a y = false) : sec a (drop a y) = y := by
  induction k with
  | zero =>
    show cons false (0 : V 0) = y
    rw [← cons_head_tail y, show head y = false from hy]; rfl
  | succ k ih =>
    unfold piv at hy
    unfold sec drop
    cases h : head a
    · rw [h] at hy
      show cons (head y) (sec (tail a) (drop (tail a) (tail y))) = y
      rw [ih hy]; rfl
    · rw [h] at hy
      show cons false (tail y) = y
      rw [← show head y = false from hy]; rfl

/-- The quotient map by `a`. -/
def quo {k : Nat} (a y : V (k + 1)) : V k := drop a (y + smul (piv a y) a)

theorem sec_quo {k : Nat} {a : V (k + 1)} (ha : a ≠ 0) (y : V (k + 1)) :
    sec a (quo a y) = y + smul (piv a y) a := by
  refine sec_drop ?_
  rw [piv_add]
  cases h : piv a y
  · rw [Bool.false_xor]
    show piv a 0 = false
    have := piv_add a 0 0
    rw [AbelianWalsh.add_zero, Bool.xor_self] at this; exact this
  · show (true ^^ piv a a) = false
    rw [piv_self ha]; rfl

theorem sec_injective {k : Nat} {a : V (k + 1)} {x y : V k} (h : sec a x = sec a y) : x = y := by
  rw [← drop_sec a x, h, drop_sec]

/-- An isomorphism that sends the first coordinate vector to `a` and extends `sec a`. -/
def frame {k : Nat} (a : V (k + 1)) (ha : a ≠ 0) : LinIso (k + 1) where
  to x := sec a (tail x) + smul (head x) a
  inv y := cons (piv a y) (quo a y)
  map_add x y := by
    show sec a (tail x + tail y) + smul (head x ^^ head y) a = _
    rw [sec_add, smul_xor, AbelianWalsh.add_assoc, AbelianWalsh.add_assoc,
      add_left_comm (sec a (tail y))]
  inv_to x := by
    have h1 : piv a (sec a (tail x) + smul (head x) a) = head x := by
      rw [piv_add, piv_sec, Bool.false_xor]
      cases head x
      · have := piv_add a 0 0
        rw [AbelianWalsh.add_zero, Bool.xor_self] at this; exact this
      · exact piv_self ha
    show cons (piv a _) (quo a _) = x
    rw [quo, h1, add_right_cancel', drop_sec]; rfl
  to_inv y := by
    show sec a (quo a y) + smul (piv a y) a = y
    rw [sec_quo ha, add_right_cancel']

theorem frame_false {k : Nat} {a : V (k + 1)} (ha : a ≠ 0) (x : V k) :
    (frame a ha).to (cons false x) = sec a x := AbelianWalsh.add_zero _

theorem frame_true {k : Nat} {a : V (k + 1)} (ha : a ≠ 0) (x : V k) :
    (frame a ha).to (cons true x) = sec a x + a := rfl

theorem quo_add {k : Nat} {a : V (k + 1)} (ha : a ≠ 0) (x y : V (k + 1)) :
    quo a (x + y) = quo a x + quo a y := by
  have := (frame a ha).inv_add x y
  exact congrArg tail this

theorem quo_self {k : Nat} {a : V (k + 1)} (ha : a ≠ 0) : quo a a = 0 := by
  have h := (frame a ha).inv_to (cons true 0)
  rw [frame_true ha, show sec a (0 : V k) = 0 from (frame_false ha 0).symm.trans (frame a ha).map_zero,
    AbelianWalsh.zero_add] at h
  exact congrArg tail h

theorem quo_sec {k : Nat} {a : V (k + 1)} (ha : a ≠ 0) (x : V k) : quo a (sec a x) = x := by
  have h := (frame a ha).inv_to (cons false x)
  rw [frame_false ha] at h
  exact congrArg tail h

/-- The projection, read upstairs. -/
theorem proj_quo {k : Nat} {a : V (k + 1)} (ha : a ≠ 0) (S : Subset (k + 1)) (y : V (k + 1)) :
    proj a S (quo a y) = (S y || S (y + a)) := by
  unfold proj
  rw [sec_quo ha]
  cases piv a y
  · show (S (y + 0) || S (y + 0 + a)) = _
    rw [AbelianWalsh.add_zero]
  · show (S (y + a) || S (y + a + a)) = _
    rw [add_right_cancel', Bool.or_comm]

/-! ## Linear functionals -/

/-- A linear functional. -/
def Lin {k : Nat} (l : V k → Bool) : Prop := ∀ x y, l (x + y) = (l x ^^ l y)

theorem Lin.zero {k : Nat} {l : V k → Bool} (h : Lin l) : l 0 = false := by
  have := h 0 0
  rw [AbelianWalsh.add_zero, Bool.xor_self] at this; exact this

theorem Lin.xor {k : Nat} {l m : V k → Bool} (hl : Lin l) (hm : Lin m) : Lin (fun x => l x ^^ m x) := by
  intro x y
  show (l (x + y) ^^ m (x + y)) = ((l x ^^ m x) ^^ (l y ^^ m y))
  rw [hl, hm]
  cases l x <;> cases l y <;> cases m x <;> cases m y <;> rfl

theorem dot_add_right {k : Nat} (s x y : V k) : dot s (x + y) = (dot s x ^^ dot s y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((head s && (head x ^^ head y)) ^^ dot (tail s) (tail x + tail y)) =
      (((head s && head x) ^^ dot (tail s) (tail x)) ^^ ((head s && head y) ^^ dot (tail s) (tail y)))
    rw [ih]
    cases head s <;> cases head x <;> cases head y <;> cases dot (tail s) (tail x) <;>
      cases dot (tail s) (tail y) <;> rfl

theorem dot_comm {k : Nat} (s x : V k) : dot s x = dot x s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((head s && head x) ^^ dot (tail s) (tail x)) = ((head x && head s) ^^ dot (tail x) (tail s))
    rw [ih, Bool.and_comm]

theorem dot_add_left {k : Nat} (s t x : V k) : dot (s + t) x = (dot s x ^^ dot t x) := by
  rw [dot_comm, dot_add_right, dot_comm x s, dot_comm x t]

theorem lin_dot {k : Nat} (s : V k) : Lin (dot s) := dot_add_right s

/-- Every linear functional is an inner product. -/
theorem Lin.exists_dot {k : Nat} {l : V k → Bool} (h : Lin l) : ∃ s, ∀ x, l x = dot s x := by
  induction k with
  | zero => exact ⟨(), fun x => h.zero⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih (l := fun x => l (cons false x)) (fun x y => h (cons false x) (cons false y))
    refine ⟨cons (l (cons true 0)) s, fun x => ?_⟩
    have h1 : x = smul (head x) (cons true 0) + cons false (tail x) := by
      conv => lhs; rw [← cons_head_tail x]
      cases head x
      · exact (AbelianWalsh.zero_add _).symm
      · show _ = cons true (0 + tail x)
        rw [AbelianWalsh.zero_add]
    conv => lhs; rw [h1]
    rw [h, hs]
    show _ = ((l (cons true 0) && head x) ^^ dot s (tail x))
    cases head x
    · show (l 0 ^^ _) = _
      rw [h.zero, Bool.and_false]
    · rw [Bool.and_true]; rfl

theorem dot_zero_left {k : Nat} (x : V k) : dot 0 x = false := by
  rw [dot_comm]; exact (lin_dot x).zero

theorem exists_dot_true {k : Nat} {s : V k} (h : s ≠ 0) : ∃ x, dot s x = true := by
  by_cases h0 : ∃ x, dot s x = true
  · exact h0
  · refine absurd ?_ h
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : ∀ x, dot s x = false := fun x => by
        cases h2 : dot s x
        · rfl
        · exact (h0 ⟨x, h2⟩).elim
      have h2 := h1 (cons true 0)
      have e : dot s (cons true 0) = ((head s && true) ^^ dot (tail s) 0) := rfl
      rw [e, (lin_dot _).zero, Bool.xor_false, Bool.and_true] at h2
      have h3 : tail s = 0 := by
        by_cases h3 : tail s = 0
        · exact h3
        · refine ih h3 ?_
          rintro ⟨x, hx⟩
          refine h0 ⟨cons false x, ?_⟩
          show ((head s && false) ^^ dot (tail s) x) = true
          rw [Bool.and_false, Bool.false_xor]; exact hx
      rw [← cons_head_tail s, h2, h3]; rfl

end AbelianWalsh
