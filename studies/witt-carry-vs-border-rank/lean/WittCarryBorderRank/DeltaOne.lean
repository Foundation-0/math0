import WittCarryBorderRank.Basic

/-!
# The case `Δ = 1`: trivial Witt carry, hence `L_1(p) = B_1^{(1)}(𝔽_p)`
-/

namespace WittCarryBorderRank

/-- Euclid primality: `p > 1` and `p ∣ x y → p ∣ x ∨ p ∣ y`. -/
def EuclidPrime (p : Int) : Prop := 1 < p ∧ ∀ x y : Int, p ∣ x * y → p ∣ x ∨ p ∣ y

theorem tri_one (u v w : Nat → Nat → Int) (i j k : Nat) :
    tri u v w 1 i j k = u 0 i * v 0 j * w 0 k := by simp [tri, ssum]

theorem tan_one (u v w a b c : Nat → Nat → Int) (i j k : Nat) :
    tan u v w a b c 1 i j k
      = a 0 i * v 0 j * w 0 k + u 0 i * b 0 j * w 0 k + u 0 i * v 0 j * c 0 k := by
  simp [tan, ssum]

/-- Every cancelling `1`-tuple has trivial Witt-carry class, for every prime `p`. -/
theorem carry_trivial_one (p : Int) (hp : EuclidPrime p) (n1 n2 n3 : Nat)
    (u v w : Nat → Nat → Int) (K : Nat → Nat → Nat → Int)
    (hK : IsCarry p 1 n1 n2 n3 u v w K) : TanFiber p 1 n1 n2 n3 u v w K := by
  have hp0 : p ≠ 0 := by have := hp.1; omega
  have hdiv : AllEntries n1 n2 n3 fun i j k => p ∣ u 0 i * v 0 j * w 0 k := by
    intro i hi j hj k hk
    exact ⟨K i j k, by rw [← tri_one]; exact hK i hi j hj k hk⟩
  -- Some factor vanishes identically modulo `p`.
  have key : (∀ i, i < n1 → p ∣ u 0 i) ∨ (∀ j, j < n2 → p ∣ v 0 j) ∨
      (∀ k, k < n3 → p ∣ w 0 k) := by
    refine Classical.byContradiction fun hne => ?_
    have h1 : ∃ i, i < n1 ∧ ¬ p ∣ u 0 i :=
      Classical.byContradiction fun h => hne (Or.inl fun i hi =>
        Classical.byContradiction fun h' => h ⟨i, hi, h'⟩)
    have h2 : ∃ j, j < n2 ∧ ¬ p ∣ v 0 j :=
      Classical.byContradiction fun h => hne (Or.inr (Or.inl fun j hj =>
        Classical.byContradiction fun h' => h ⟨j, hj, h'⟩))
    have h3 : ∃ k, k < n3 ∧ ¬ p ∣ w 0 k :=
      Classical.byContradiction fun h => hne (Or.inr (Or.inr fun k hk =>
        Classical.byContradiction fun h' => h ⟨k, hk, h'⟩))
    obtain ⟨i, hi, hu⟩ := h1
    obtain ⟨j, hj, hv⟩ := h2
    obtain ⟨k, hk, hw⟩ := h3
    rcases hp.2 _ _ (hdiv i hi j hj k hk) with h | h
    · rcases hp.2 _ _ h with h' | h'
      · exact hu h'
      · exact hv h'
    · exact hw h
  rcases key with hu | hv | hw
  · refine ⟨fun s i => u s i / p, fun _ _ => 0, fun _ _ => 0, ?_⟩
    intro i hi j hj k hk
    have hm := Int.mul_ediv_cancel' (hu i hi)
    have e : tri u v w 1 i j k = p * K i j k := hK i hi j hj k hk
    rw [tri_one] at e
    rw [tan_one]
    refine ⟨0, ?_⟩
    apply Int.eq_of_mul_eq_mul_left hp0
    rw [← hm] at e
    grind
  · refine ⟨fun _ _ => 0, fun s j => v s j / p, fun _ _ => 0, ?_⟩
    intro i hi j hj k hk
    have hm := Int.mul_ediv_cancel' (hv j hj)
    have e : tri u v w 1 i j k = p * K i j k := hK i hi j hj k hk
    rw [tri_one] at e
    rw [tan_one]
    refine ⟨0, ?_⟩
    apply Int.eq_of_mul_eq_mul_left hp0
    rw [← hm] at e
    grind
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun s k => w s k / p, ?_⟩
    intro i hi j hj k hk
    have hm := Int.mul_ediv_cancel' (hw k hk)
    have e : tri u v w 1 i j k = p * K i j k := hK i hi j hj k hk
    rw [tri_one] at e
    rw [tan_one]
    refine ⟨0, ?_⟩
    apply Int.eq_of_mul_eq_mul_left hp0
    rw [← hm] at e
    grind

/-- `L_1(p) = B_1^{(1)}(𝔽_p)` for every prime `p` and all dimensions. -/
theorem reachModP2_iff_borderRank1_one (p : Int) (hp : EuclidPrime p) (n1 n2 n3 : Nat)
    (E : Nat → Nat → Nat → Int) :
    ReachModP2 p 1 n1 n2 n3 E ↔ BorderRank1 p 1 n1 n2 n3 E :=
  reach_iff_border_of_carry_trivial p (by have := hp.1; omega) 1 n1 n2 n3
    (carry_trivial_one p hp n1 n2 n3) E

end WittCarryBorderRank
