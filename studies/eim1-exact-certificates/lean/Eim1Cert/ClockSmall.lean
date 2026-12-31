import Eim1Cert.ClockTableA
import Eim1Cert.ClockTableB
import Eim1Cert.ClockTableC
import Eim1Cert.ClockTableD
/-! # The first denominator that fails is 27 -/
namespace Eim1.Clock

def tested : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25] ++ ([19, 20, 26] ++ ([21, 22, 24] ++ [23]))
def has (q : Nat) : List Nat → Bool
  | [] => false
  | a :: l => Nat.beq a q || has q l
theorem mem_of_has {q : Nat} : ∀ l, has q l = true → q ∈ l
  | [], h => nomatch h
  | a :: l, h => by
    unfold has at h
    cases e : Nat.beq a q with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact .head _
    | false => rw [e, Bool.false_or] at h; exact .tail _ (mem_of_has l h)
theorem covered : ∀ q, q < 27 → q = 0 ∨ has q tested = true := by decide +kernel
theorem table : tested.all allBack = true := by
  unfold tested
  rw [List.all_append, List.all_append, List.all_append, tableA, tableB, tableC, tableD]; rfl

/-- **Every fraction with denominator at most 26 comes home.** -/
theorem small_denominators (q p : Nat) (hq : 0 < q) (hq26 : q ≤ 26) (hp : p < q) :
    ∃ j, 0 < j ∧ it q j (some ((p : Int), 0, 0)) = some ((p : Int), 0, 0) := by
  cases covered q (Nat.lt_succ_of_le hq26) with
  | inl h => exact absurd h (Nat.pos_iff_ne_zero.mp hq)
  | inr h => exact allBack_out (List.all_eq_true.mp table q (mem_of_has _ h)) hp

/-- **27 is the first denominator that fails.** -/
theorem first_failure : (∀ q p, 0 < q → q ≤ 26 → p < q → ∃ j, 0 < j ∧ it q j (start p) = start p) ∧
    ∀ j, 0 < j → it 27 j (start 26) ≠ start 26 :=
  ⟨small_denominators, fails_26_27.1⟩

end Eim1.Clock
