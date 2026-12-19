-- Isolated Wave 3A variant of New.Vojta.Abc.AuxiliaryPolynomial (abc-lean, Apache-2.0).
import New.Vojta.AuxiliaryPolynomial.Main

/-! Two parameter choices for the two-centre count, adapted from
New.Vojta.Abc.AuxiliaryPolynomial. The last increment is now a floor plus one,
and the midpoint uses the actual two units of rounding. -/

noncomputable section
open MvPolynomial WittJet JetCount Real

namespace Abc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m l A B D M : ℕ}
variable (hm : m = 2 ^ l)
include hm

theorem count_strict {d u g : ℕ} (hd : 0 < d) (A_eq : p ^ m = A) (hA : 512 ≤ A)
    (B_eq : B = 16 * d * A) (hg : g = (l + 3) * B)
    (room : (48 * d + 2) * A + 2 + 64 * (33 * d * A / 63 + 1) ≤ u * A) :
    2 * (meanDeficit p m (log 2 / B) (g + 8 * d * A + 1) +
      4 * B * tailBound m (log 2 / B) g) < meanDeficit p m (log 2 / B) (g + u * A) := by
  have hB : 0 < B := by rw [B_eq]; positivity
  have hβ : 0 < log 2 / B := by positivity
  set β := log 2 / B
  let E := meanDeficit p m β
  let c := (l + 1) * B - 2 * A
  have dA : A ≤ d * A := Nat.le_mul_of_pos_left A hd
  have hB' : B = 16 * (d * A) := by rw [B_eq, mul_assoc]
  have hc : c + 2 * p ^ m = (l + 1) * B := by
    rw [A_eq]
    exact Nat.sub_add_cancel (by rw [add_mul, one_mul]; omega)
  have deficit := calc E c
    _ ≤ .ofReal (17 / 32 * (2 ^ 1 * B)) :=
        meanDeficit_le_pow_mul (t := l + 1) hB hc.le one_pos (by simp [hm, pow_succ'])
    _ ≤ (17 * d * A : ℕ) := ENNReal.ofReal_le_natCast.2 (by push_cast [B_eq]; exact le_of_eq (by ring))
  let c' := g + (48 * d + 2) * A + 2
  have convex : 2 * E (g + 8 * d * A + 1) ≤ E c' + E c :=
    two_mul_meanDeficit_le (by dsimp [c']; rw [A_eq] at hc; nlinarith only [hc, hg, B_eq])
  have poles := calc 4 * B * tailBound m β g
    _ ≤ 4 * B / 2 ^ 3 := by grw [tailBound_le_one_div_two_pow hm hB hg.ge, mul_one_div]
    _ ≤ (8 * d * A : ℕ) := ENNReal.div_le_of_le_mul (mod_cast by rw [B_eq]; exact le_of_eq (by ring))
  have finite : E c' < ⊤ := (meanDeficit_le_self hβ _).trans_lt (by finiteness)
  let y := 33 * d * A / 63 + 1
  have gain : 17 * d * A + 2 * (8 * d * A) < (2 ^ 6 - 1) * y := by
    dsimp [y]
    simp only [mul_assoc]
    omega
  have start : (l + 6) * B ≤ c' := by dsimp [c']; nlinarith only [hg, B_eq, hA]
  calc _ ≤ E c' + (E c + 2 * (4 * B * tailBound m β g)) := by grw [mul_add, convex, add_assoc]
    _ ≤ E c' + ((17 * d * A : ℕ) + 2 * (8 * d * A : ℕ)) := by gcongr
    _ < E c' + ((2 ^ 6 - 1) * y : ℕ) := ENNReal.add_lt_add_left finite.ne (mod_cast gain)
    _ ≤ E (g + u * A) := meanDeficit_add_le hm hB start (by dsimp [c', y]; omega)

theorem exists_aux [CharP K p] {d u : ℕ} (hd : 0 < d) (big : 512 ≤ p ^ m)
    (hD : D = 16 * d * (l + 3)) (hM : D + u + 8 * d < M)
    (room : ∀ A : ℕ, 512 ≤ A →
      (48 * d + 2) * A + 2 + 64 * (33 * d * A / 63 + 1) ≤ u * A) :
    ∃ P : JetRing K Unit (m + 1), P ≠ 0 ∧ ∀ c : Fin 2,
      IsAuxiliary p M (poleOrder D D M) (translate _ (fun _ ↦ (c.val : WittVector p K)) P) := by
  have degree_lt (c : Fin 2) (j : Unit) :
      (D + u) * ∑ k, (C (c : WittVector p K) + X k).degreeOf j + 8 * d < M := by
    grw [Fintype.sum_subsingleton _ j, degreeOf_add_le, degreeOf_C, degreeOf_X_self]
    simpa using hM
  refine exists_isAuxiliary (B := 16 * d * p ^ m) (by positivity) (by simp [hm])
    (margin := by exact le_of_eq (by ring)) degree_lt (few := ?_)
  simpa [add_mul, mul_add] using count_strict hm hd rfl big rfl (g := D * p ^ m)
      (by rw [hD]; ring) (room _ big)

theorem auxiliary93 [CharP K p] (big : 512 ≤ p ^ m) (hD : D = 16 * (l + 3)) :
    ∃ P : JetRing K Unit (m + 1), P ≠ 0 ∧ ∀ c : Fin 2,
      IsAuxiliary p (D + 93) (poleOrder D D (D + 93))
        (translate _ (fun _ ↦ (c.val : WittVector p K)) P) :=
  exists_aux hm (d := 1) (u := 84) one_pos big hD (by omega) (by intro A h; omega)

theorem auxiliary2868 [CharP K p] (big : 512 ≤ p ^ m) (hD : D = 512 * (l + 3)) :
    ∃ P : JetRing K Unit (m + 1), P ≠ 0 ∧ ∀ c : Fin 2,
      IsAuxiliary p (D + 2868) (poleOrder D D (D + 2868))
        (translate _ (fun _ ↦ (c.val : WittVector p K)) P) :=
  exists_aux hm (d := 32) (u := 2611) (by decide) big hD (by omega) (by intro A h; omega)

end Abc
