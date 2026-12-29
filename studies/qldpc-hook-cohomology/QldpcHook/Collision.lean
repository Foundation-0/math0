import QldpcHook.Bicycle

/-!
# The condition on squares is needed

Over `ℤ₄` let `A = B = 1 + x + x²`.  Some products `a_s b_t` coincide, and a commuting schedule of depth
six exists although both weights are odd.  It gives different rounds to different copies of a gate.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

def collA (s : Fin 3) : Cyc 3 := .of 3 s.val

/-- The schedule, as one row of four rounds for each gate label. -/
def collTable : Gate 1 1 3 1 1 3 → List Nat
  | .xl s _ => if s = 0 then [4, 0, 3, 0] else if s = 1 then [3, 5, 1, 3] else [0, 3, 5, 5]
  | .xr t _ => if t = 0 then [5, 4, 4, 4] else if t = 1 then [2, 2, 2, 2] else [1, 1, 0, 1]
  | .zl t _ => if t = 0 then [0, 4, 4, 4] else if t = 1 then [2, 2, 2, 2] else [1, 5, 1, 1]
  | .zr s _ => if s = 0 then [4, 3, 0, 5] else if s = 1 then [3, 1, 5, 3] else [5, 0, 3, 0]

/-- The entry number `n` of a list, or `0`. -/
def entry : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => entry l n

def collSched (e : Gate 1 1 3 1 1 3 × Cyc 3) : Nat := entry (collTable e.1) e.2.val

theorem coll_proper : (bicycle collA collA).elems.all (fun e => (bicycle collA collA).elems.all fun f =>
    decide (e = f) || !decide (collSched e = collSched f) ||
      !(decide ((bicycle collA collA).qub e = (bicycle collA collA).qub f) ||
        (decide ((bicycle collA collA).kind e = (bicycle collA collA).kind f) &&
          decide ((bicycle collA collA).chk e = (bicycle collA collA).chk f)))) = true := by decide +kernel

theorem coll_depth : (bicycle collA collA).elems.all (fun e => decide (collSched e < 6)) = true := by decide +kernel

theorem coll_even : ∀ g h : Fin 4, (sum (pairs (pairs (fins 3) (fins 3)) (FinGrp.elems (G := Cyc 3))) fun y =>
    ind (joins (poly collA) (poly collA) (.inl (0, 0), .of 3 g.val) (.inr (0, 0), .of 3 h.val) y &&
      decide (collSched (.xl y.1.1 0, y.2) < collSched (.zl y.1.2 0, far (poly collA) (poly collA) y.1.1 y.1.2 y.2))) +
    ind (joins (poly collA) (poly collA) (.inl (0, 0), .of 3 g.val) (.inr (0, 0), .of 3 h.val) y &&
      decide (collSched (.xr y.1.2 0, y.2) < collSched (.zr y.1.1 0, far (poly collA) (poly collA) y.1.1 y.1.2 y.2)))) % 2 = 0 := by
  decide +kernel

/-- **Colliding squares can save the extra round.**  This code has three terms in each block, its nine products are
not all different, and it has a commuting schedule of depth six. -/
theorem collision_depth_six : Schedulable (bicycle collA collA) 6 ∧ ¬ SquareFree (poly collA) (poly collA) := by
  have T := (bicycle collA collA).complete
  refine ⟨⟨collSched, ?_, ?_, ?_⟩, ?_⟩
  · intro e f hne ht he
    have h := List.all_eq_true.mp (List.all_eq_true.mp coll_proper e (T e)) f (T f)
    rw [decide_eq_false hne, decide_eq_true he] at h
    rcases ht with ⟨h1, h2⟩ | h1
    · rw [decide_eq_true h1, decide_eq_true h2, Bool.and_self, Bool.or_true] at h
      exact Bool.noConfusion h
    · rw [decide_eq_true h1, Bool.true_or] at h
      exact Bool.noConfusion h
  · exact fun e => of_decide_eq_true (List.all_eq_true.mp coll_depth e (T e))
  · rintro ⟨x, g⟩ ⟨z, h⟩
    have f1 : ∀ x y : Fin 1, x = y := by decide
    rw [lp_xFirst]
    rcases x with ⟨i, k⟩ | ⟨i, k⟩
    · rcases z with ⟨j, l⟩ | ⟨j, l⟩
      · refine sum_even fun y _ => ?_
        have e : joins (poly collA) (poly collA) (.inl (i, k), g) (.inl (j, l), h) y = false := by
          refine Bool.eq_false_iff.mpr fun hh => ?_
          unfold joins at hh
          rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at hh
          cases (Prod.mk.inj hh.2).1
        rw [e]; rfl
      · rw [f1 i 0, f1 k 0, f1 j 0, f1 l 0]
        have e := coll_even ⟨g.val, g.val_lt⟩ ⟨h.val, h.val_lt⟩
        rw [show Cyc.of 3 (⟨g.val, g.val_lt⟩ : Fin 4).val = g from Cyc.of_val g,
          show Cyc.of 3 (⟨h.val, h.val_lt⟩ : Fin 4).val = h from Cyc.of_val h] at e
        exact e
    · refine sum_even fun y _ => ?_
      have e : joins (poly collA) (poly collA) (.inr (i, k), g) (z, h) y = false := by
        refine Bool.eq_false_iff.mpr fun hh => ?_
        unfold joins at hh
        rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at hh
        cases (Prod.mk.inj hh.1).1
      rw [e]; rfl
  · intro h
    exact absurd (h 0 1 1 0 one rfl rfl rfl rfl (by decide)).1 (by decide)

end QldpcHook
