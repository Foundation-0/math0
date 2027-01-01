import WittCarryDualSieve.OrderThree

/-!
# The two loci for order-3 tensors

`L_Δ(p)` (mod-`p²` lifting locus) and `B_Δ^{(1)}(p)` (degree-one border rank locus over
`𝔽_p[ε]/(ε²)`) coincide whenever every cancelling `Δ`-tuple has trivial Witt carry.
With the theorems of `OrderThree` this gives `L_2(p) = B_2^{(1)}(p)` and
`L_3(p) = B_3^{(1)}(p)` for every prime and every shape.
-/

namespace WittCarryDualSieve

/-- Mod-`p²` lifting locus: `∑ a_s ⊗ b_s ⊗ c_s ≡ p E (mod p²)` for integer vectors. -/
def ReachModP2 (p : Int) (Δ n1 n2 n3 : Nat) (E : Nat → Nat → Nat → Int) : Prop :=
  ∃ a b c : Nat → Nat → Int,
    AllEntries n1 n2 n3 fun i j k => p * p ∣ tri a b c Δ i j k - p * E i j k

/-- Degree-one border rank locus over `𝔽_p[ε]/(ε²)`: a cancelling tuple `U` with
`E ≡` a tangent vector at `U`. -/
def BorderRank1 (p : Int) (Δ n1 n2 n3 : Nat) (E : Nat → Nat → Nat → Int) : Prop :=
  ∃ u v w a b c : Nat → Nat → Int,
    AllEntries n1 n2 n3 fun i j k =>
      p ∣ tri u v w Δ i j k ∧ p ∣ E i j k - tan u v w a b c Δ i j k

theorem lift_expand (p : Int) (u v w a b c : Nat → Nat → Int) (Δ i j k : Nat) :
    ∃ R : Int, tri (fun s i => u s i + p * a s i) (fun s j => v s j + p * b s j)
        (fun s k => w s k + p * c s k) Δ i j k
      = tri u v w Δ i j k + p * tan u v w a b c Δ i j k + p * p * R := by
  induction Δ with
  | zero => exact ⟨0, by simp [tri, tan]⟩
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R + (a n i * b n j * w n k + a n i * v n j * c n k + u n i * b n j * c n k
      + p * a n i * b n j * c n k), ?_⟩
    simp only [tri, tan, ssum_succ] at hR ⊢
    rw [hR]; grind

theorem tan_sub (u v w a b c a' b' c' : Nat → Nat → Int) (Δ i j k : Nat) :
    tan u v w (fun s i => a s i - a' s i) (fun s j => b s j - b' s j)
      (fun s k => c s k - c' s k) Δ i j k
      = tan u v w a b c Δ i j k - tan u v w a' b' c' Δ i j k := by
  unfold tan; rw [← ssum_sub]; apply ssum_congr; intro s _; grind

/-- **Lifting criterion.**  If every cancelling `Δ`-tuple has trivial Witt carry, then
`L_Δ(p) = B_Δ^{(1)}(p)`. -/
theorem reach_iff_border_of_carry_trivial (p : Int) (hp : p ≠ 0) (Δ n1 n2 n3 : Nat)
    (htriv : ∀ u v w : Nat → Nat → Int, Cancels p Δ n1 n2 n3 u v w →
      CarryTrivial p Δ n1 n2 n3 u v w)
    (E : Nat → Nat → Nat → Int) :
    ReachModP2 p Δ n1 n2 n3 E ↔ BorderRank1 p Δ n1 n2 n3 E := by
  constructor
  · rintro ⟨a, b, c, h⟩
    have hc : Cancels p Δ n1 n2 n3 a b c := by
      intro i hi j hj k hk
      obtain ⟨q, hq⟩ := h i hi j hj k hk
      exact ⟨E i j k + p * q, by grind⟩
    obtain ⟨a', b', c', h'⟩ := htriv a b c hc
    refine ⟨a, b, c, a', b', c', fun i hi j hj k hk => ⟨hc i hi j hj k hk, ?_⟩⟩
    obtain ⟨q1, h1⟩ := h i hi j hj k hk
    obtain ⟨q2, h2⟩ := h' i hi j hj k hk
    refine ⟨q2 - q1, ?_⟩
    apply Int.eq_of_mul_eq_mul_left hp
    grind
  · rintro ⟨u, v, w, a, b, c, h⟩
    have hc : Cancels p Δ n1 n2 n3 u v w := fun i hi j hj k hk => (h i hi j hj k hk).1
    obtain ⟨a', b', c', h'⟩ := htriv u v w hc
    refine ⟨fun s i => u s i + p * (a s i - a' s i), fun s j => v s j + p * (b s j - b' s j),
      fun s k => w s k + p * (c s k - c' s k), ?_⟩
    intro i hi j hj k hk
    obtain ⟨R, hR⟩ := lift_expand p u v w (fun s i => a s i - a' s i)
      (fun s j => b s j - b' s j) (fun s k => c s k - c' s k) Δ i j k
    rw [hR, tan_sub]
    obtain ⟨q1, h1⟩ := h' i hi j hj k hk
    obtain ⟨q2, h2⟩ := (h i hi j hj k hk).2
    exact ⟨q1 - q2 + R, by grind⟩

/-- **`L_2(p) = B_2^{(1)}(p)`** for every prime `p` and every shape. -/
theorem reach_iff_border_two (p : Int) (hp : EuclidPrime p) (n1 n2 n3 : Nat)
    (E : Nat → Nat → Nat → Int) : ReachModP2 p 2 n1 n2 n3 E ↔ BorderRank1 p 2 n1 n2 n3 E :=
  reach_iff_border_of_carry_trivial p hp.ne_zero 2 n1 n2 n3
    (carry_trivial_two p hp n1 n2 n3) E

/-- **`L_3(p) = B_3^{(1)}(p)`** for every prime `p` and every shape. -/
theorem reach_iff_border_three (p : Int) (hp : EuclidPrime p) (n1 n2 n3 : Nat)
    (E : Nat → Nat → Nat → Int) : ReachModP2 p 3 n1 n2 n3 E ↔ BorderRank1 p 3 n1 n2 n3 E :=
  reach_iff_border_of_carry_trivial p hp.ne_zero 3 n1 n2 n3
    (carry_trivial_three p hp n1 n2 n3) E

end WittCarryDualSieve
