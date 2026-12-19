import Composition
import Rigidity

namespace BelyiTowers

/-!
Start from a degree-18 tree with four vertices of the first colour, one
4-valent vertex of the second colour and fourteen leaves of that colour.
Postcomposition by the t-th power adds 18(t-1) simple points over 1.
-/

def Shape (xs : List Nat) : Prop :=
  xs.sum = 18 ∧ xs.length = 4 ∧ ∀ n ∈ xs, 0 < n

def white (t : Nat) : List Nat := 4 :: List.replicate (18*t-4) 1

def family (xs : List Nat) (t m : Nat) : List Fibre :=
  [⟨m, scale t xs⟩, ⟨1, white t⟩, ⟨1, [18*t]⟩]

theorem family_data {xs : List Nat} (hx : Shape xs) {t m : Nat}
    (ht : 0 < t) (hm : 0 < m) :
    Valid (18*t) (family xs t m) ∧ Hurwitz (18*t) 0 0 0 (family xs t m) := by
  have ones (n : Nat) : (List.replicate n 1).sum = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.add_comm]
  have vs : (scale t xs).sum = 18*t := by rw [degree_scale, hx.1, Nat.mul_comm]
  have vw : (white t).sum = 18*t := by
    rw [white, List.sum_cons, ones]
    omega
  have ps : ∀ n ∈ scale t xs, 0 < n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact Nat.mul_pos ht (hx.2.2 j hj)
  have pw : ∀ n ∈ white t, 0 < n := by
    intro i hi
    simp [white] at hi
    omega
  have hv : Valid (18*t) (family xs t m) := by
    simp only [Valid, family, List.forall_mem_cons]
    exact ⟨⟨hm, vs, ps⟩, ⟨by decide, vw, pw⟩,
      ⟨by decide, by simp, by simp; omega⟩, by simp⟩
  refine ⟨hv, ?_⟩
  have h := (fibre_balance hv).1
  have hn : ((18*t-4 : Nat) : Rat) + 4 = (18*t : Nat) := by
    have heq : 18*t-4+4 = 18*t := by omega
    rw [← Rat.natCast_ofNat (a := 4), ← Rat.natCast_add, heq]
  simp [reduced, total, family, scale, white, hx.2.1] at h
  unfold Hurwitz
  simp only [scale, white, inside, total, family, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
  grind

theorem cost_one (xs : List Nat) : cost 1 xs = xs.length := by
  have aux : modes xs 1 = xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [modes, List.map_cons, List.sum_cons, Nat.gcd_one_left, List.length_cons] at *
      omega
  rw [cost, aux]
  grind

theorem family_balance (xs : List Nat) {t m : Nat} (ht : 0 < t) (hm : 0 < m) :
    slope (18*t) 0 (family xs t m) = ((18*t : Nat) : Rat) ∧
    weight (family xs t m) = ((18*t : Nat) : Rat) - 2 + cost (residual m t) xs := by
  have hn : ((18*t-4 : Nat) : Rat) + 4 = (18*t : Nat) := by
    have heq : 18*t-4+4 = 18*t := by omega
    rw [← Rat.natCast_ofNat (a := 4), ← Rat.natCast_add, heq]
  simp only [slope, family, weight, total, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, cost_one, cost_scale hm, white, List.length_cons, List.length_nil,
    List.length_replicate, Rat.natCast_add]
  grind

theorem family_test (xs : List Nat) {t m : Nat} (ht : 0 < t) (hm : 0 < m) :
    0 < weight (family xs t m) ∧
    (1 < quality (18*t) 0 (family xs t m) ↔ modes xs (residual m t) < 2 * residual m t) ∧
    (quality (18*t) 0 (family xs t m) < 1 ↔ 2 * residual m t < modes xs (residual m t)) := by
  obtain ⟨hs,hw⟩ := family_balance xs ht hm
  have large : (2 : Rat) < (18*t : Nat) :=
    Rat.natCast_lt_natCast.mpr (show 2 < 18*t by omega)
  have hp := Rat.natCast_pos.mpr (residual_pos hm t)
  have pos : 0 < weight (family xs t m) := by
    have nn : ¬ cost (residual m t) xs < 0 := by
      rw [cost, Rat.div_lt_iff hp]
      grind
    grind
  refine ⟨pos, ?_⟩
  rw [quality, Rat.lt_div_iff pos, Rat.div_lt_iff pos, hs, hw, cost,
    ← Rat.natCast_lt_natCast (a := modes xs _) (b := 2 * _),
    ← Rat.natCast_lt_natCast (a := 2 * _) (b := modes xs _), Rat.natCast_mul]
  have lo := Rat.div_lt_iff (a := (modes xs (residual m t) : Rat)) (c := 2) hp
  have hi := Rat.lt_div_iff (a := 2) (b := (modes xs (residual m t) : Rat)) hp
  grind

theorem unique_order {n : Nat} (hn : 0 < n) :
    ((modes leftFibre n < 2*n ↔ modes rightFibre n < 2*n) ↔ n ≠ 6) := by
  by_cases h : n < 10
  · have small : ∀ i : Fin 10, 0 < i.val →
        ((modes leftFibre i < 2*i.val ↔ modes rightFibre i < 2*i.val) ↔ i.val ≠ 6) := by
      decide +kernel
    exact small ⟨n,h⟩ hn
  · have a := (modes_bound n leftFibre (by decide)).1
    have b := (modes_bound n rightFibre (by decide)).1
    have hl : leftFibre.sum = 18 := by decide
    have hr : rightFibre.sum = 18 := by decide
    omega

theorem power_obstruction {t m : Nat} (ht : 0 < t) (hm : 0 < m) :
    SameProbes (scale t leftFibre) (scale t rightFibre) ∧
    ((1 < quality (18*t) 0 (family leftFibre t m) ↔
      1 < quality (18*t) 0 (family rightFibre t m)) ↔ residual m t ≠ 6) ∧
    (residual m t = 6 →
      slope (18*t) 0 (family leftFibre t m) - weight (family leftFibre t m) = 1/3 ∧
      slope (18*t) 0 (family rightFibre t m) - weight (family rightFibre t m) = -1/3 ∧
      1 < quality (18*t) 0 (family leftFibre t m) ∧
      quality (18*t) 0 (family rightFibre t m) < 1) := by
  have l := (family_test leftFibre ht hm).2
  have r := (family_test rightFibre ht hm).2
  refine ⟨scaled_blind t, ?_, ?_⟩
  · rw [l.1, r.1, unique_order (residual_pos hm t)]
  · intro h6
    obtain ⟨sl,wl⟩ := family_balance leftFibre ht hm
    obtain ⟨sr,wr⟩ := family_balance rightFibre ht hm
    rw [sl, sr, wl, wr, l.1, r.2, h6]
    have cl : cost 6 leftFibre = 5/3 := by decide +kernel
    have cr : cost 6 rightFibre = 7/3 := by decide +kernel
    refine ⟨by grind, by grind, by decide, by decide⟩

theorem separating_order {t : Nat} (ht : 0 < t) : residual (t*6) t = 6 := by
  rw [residual, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ ht]

#print axioms family_data
#print axioms cost_one
#print axioms family_balance
#print axioms family_test
#print axioms unique_order
#print axioms power_obstruction
#print axioms separating_order

end BelyiTowers
