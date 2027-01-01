/-
  The 3-term rank-one zero-sum rigidity lemma modulo a prime p.

  If three rank-one tensors, each nonzero modulo p, sum to 0 modulo p, then in at least two
  of the three modes the three factor vectors are pairwise proportional modulo p.
  Proportionality of x and y modulo p means every 2×2 minor x_i y_i' − x_i' y_i is ≡ 0.
-/
import Delta3Lifting.Families

namespace Delta3Lifting

variable {α β γ : Type}

/-- x and y are proportional modulo p (all 2×2 minors vanish) -/
def Par (p : Int) {ι : Type} (x y : ι → Int) : Prop := ∀ i i', p ∣ x i * y i' - x i' * y i

/-- x is nonzero modulo p -/
def NZ (p : Int) {ι : Type} (x : ι → Int) : Prop := ∃ i, ¬ p ∣ x i

/-- the three vectors of one mode are pairwise proportional -/
def AllPar (p : Int) {ι : Type} (x₁ x₂ x₃ : ι → Int) : Prop :=
  Par p x₁ x₂ ∧ Par p x₁ x₃ ∧ Par p x₂ x₃

theorem dvd_of_eq {p a b : Int} (h : p ∣ a) (e : a = b) : p ∣ b := e ▸ h

theorem Par.symm {p : Int} {ι : Type} {x y : ι → Int} (h : Par p x y) : Par p y x := by
  intro i i'
  obtain ⟨c, hc⟩ := h i i'
  exact ⟨-c, by grind⟩

theorem Par.refl (p : Int) {ι : Type} (x : ι → Int) : Par p x x := fun i i' => ⟨0, by grind⟩

/-- transitivity through a vector that is nonzero modulo the prime p -/
theorem Par.trans {p : Nat} (hp : NatPrime p) {ι : Type} {x y z : ι → Int}
    (h₁ : Par p x y) (h₂ : Par p y z) (hy : NZ p y) : Par p x z := by
  obtain ⟨m, hm⟩ := hy
  intro i i'
  -- y_m² (x_i z_i' − x_i' z_i) is a combination of minors
  have key : (p : Int) ∣ (y m * y m) * (x i * z i' - x i' * z i) := by
    obtain ⟨a, ha⟩ := h₁ i m
    obtain ⟨b, hb⟩ := h₂ m i'
    obtain ⟨c, hc⟩ := h₁ i' m
    obtain ⟨d, hd⟩ := h₂ m i
    exact ⟨a * y m * z i' + x m * y i * b - c * y m * z i - x m * y i' * d, by grind⟩
  rcases prime_dvd_mul hp key with h | h
  · exact absurd ((prime_dvd_mul hp h).elim id id) hm
  · exact h

theorem allPar_of {p : Nat} (hp : NatPrime p) {ι : Type} {x₁ x₂ x₃ : ι → Int}
    (h₁₃ : Par p x₁ x₃) (h₂₃ : Par p x₂ x₃) (h₃ : NZ p x₃) : AllPar p x₁ x₂ x₃ :=
  ⟨h₁₃.trans hp h₂₃.symm h₃, h₁₃, h₂₃⟩

/-- cancellation step: `d·v₁⊗w₁ + e·v₃⊗w₃ ≡ 0` with `d` a unit forces `v₁ ∥ v₃` -/
theorem par_of_two {p : Nat} (hp : NatPrime p) {d e : Int} (v₁ v₃ : β → Int) (w₁ w₃ : γ → Int)
    (hd : ¬ (p : Int) ∣ d) (hw : NZ p w₁)
    (H : ∀ j k, (p : Int) ∣ d * v₁ j * w₁ k + e * v₃ j * w₃ k) : Par p v₁ v₃ := by
  obtain ⟨k, hk⟩ := hw
  intro j j'
  have key : (p : Int) ∣ (d * w₁ k) * (v₁ j * v₃ j' - v₁ j' * v₃ j) := by
    obtain ⟨a, ha⟩ := H j k
    obtain ⟨b, hb⟩ := H j' k
    exact ⟨a * v₃ j' - b * v₃ j, by grind⟩
  rcases prime_dvd_mul hp key with h | h
  · exact absurd h (not_dvd_mul hp hd hk)
  · exact h

/-- **Key step.** If `u₁ ∦ u₂` then the other two modes are pairwise proportional. -/
theorem key_step {p : Nat} (hp : NatPrime p) (u₁ u₂ u₃ : α → Int) (v₁ v₂ v₃ : β → Int)
    (w₁ w₂ w₃ : γ → Int) (hv₁ : NZ p v₁) (hw₁ : NZ p w₁) (hv₂ : NZ p v₂) (hw₂ : NZ p w₂)
    (hv₃ : NZ p v₃) (hw₃ : NZ p w₃)
    (H : ∀ i j k, (p : Int) ∣ u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k + u₃ i * v₃ j * w₃ k)
    (hn : ¬ Par p u₁ u₂) : AllPar p v₁ v₂ v₃ ∧ AllPar p w₁ w₂ w₃ := by
  have hex : ∃ a b, ¬ (p : Int) ∣ u₁ a * u₂ b - u₁ b * u₂ a :=
    Classical.byContradiction fun h' => hn fun a b =>
      Classical.byContradiction fun hab => h' ⟨a, b, hab⟩
  obtain ⟨a, b, hd⟩ := hex
  have hd' : ¬ (p : Int) ∣ -(u₁ a * u₂ b - u₁ b * u₂ a) := by
    intro h; exact hd (by obtain ⟨c, hc⟩ := h; exact ⟨-c, by grind⟩)
  -- contraction with φ(x) = x_a u₂_b − x_b u₂_a kills the second term
  have H1 : ∀ j k, (p : Int) ∣ (u₁ a * u₂ b - u₁ b * u₂ a) * v₁ j * w₁ k +
      (u₃ a * u₂ b - u₃ b * u₂ a) * v₃ j * w₃ k := fun j k => by
    obtain ⟨c, hc⟩ := H a j k
    obtain ⟨c', hc'⟩ := H b j k
    exact ⟨c * u₂ b - c' * u₂ a, by grind⟩
  -- contraction with ψ(x) = x_a u₁_b − x_b u₁_a kills the first term
  have H2 : ∀ j k, (p : Int) ∣ (-(u₁ a * u₂ b - u₁ b * u₂ a)) * v₂ j * w₂ k +
      (u₃ a * u₁ b - u₃ b * u₁ a) * v₃ j * w₃ k := fun j k => by
    obtain ⟨c, hc⟩ := H a j k
    obtain ⟨c', hc'⟩ := H b j k
    exact ⟨c * u₁ b - c' * u₁ a, by grind⟩
  have pv13 := par_of_two hp v₁ v₃ w₁ w₃ hd hw₁ H1
  have pv23 := par_of_two hp v₂ v₃ w₂ w₃ hd' hw₂ H2
  have pw13 := par_of_two hp (e := u₃ a * u₂ b - u₃ b * u₂ a) w₁ w₃ v₁ v₃ hd hv₁ fun k j =>
    dvd_of_eq (H1 j k) (by grind)
  have pw23 := par_of_two hp (e := u₃ a * u₁ b - u₃ b * u₁ a) w₂ w₃ v₂ v₃ hd' hv₂ fun k j =>
    dvd_of_eq (H2 j k) (by grind)
  exact ⟨allPar_of hp pv13 pv23 hv₃, allPar_of hp pw13 pw23 hw₃⟩

/-- a rank-one tensor that is nonzero modulo p has three nonzero factors -/
theorem nz_factors {p : Nat} (u : α → Int) (v : β → Int) (w : γ → Int)
    (h : ¬ ∀ i j k, (p : Int) ∣ u i * v j * w k) : NZ p u ∧ NZ p v ∧ NZ p w := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Classical.byContradiction <;> intro hn <;> apply h <;>
    intro i j k
  · exact dvd_mul_r (dvd_mul_r (Classical.byContradiction fun hi => hn ⟨i, hi⟩) _) _
  · exact dvd_mul_r (dvd_mul_l (Classical.byContradiction fun hj => hn ⟨j, hj⟩) _) _
  · exact dvd_mul_l (Classical.byContradiction fun hk => hn ⟨k, hk⟩) _

/-- **3-term rank-one zero-sum rigidity lemma** (any prime p, any dimensions). If three
rank-one integer tensors are each nonzero modulo p and sum to 0 modulo p, then at least two
of the three modes are collinear: the factor vectors there are pairwise proportional mod p. -/
theorem rank1_sum3_zero_implies_two_modes_collinear {p : Nat} (hp : NatPrime p)
    (u₁ u₂ u₃ : α → Int) (v₁ v₂ v₃ : β → Int) (w₁ w₂ w₃ : γ → Int)
    (n₁ : ¬ ∀ i j k, (p : Int) ∣ u₁ i * v₁ j * w₁ k)
    (n₂ : ¬ ∀ i j k, (p : Int) ∣ u₂ i * v₂ j * w₂ k)
    (n₃ : ¬ ∀ i j k, (p : Int) ∣ u₃ i * v₃ j * w₃ k)
    (H : ∀ i j k, (p : Int) ∣ u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k + u₃ i * v₃ j * w₃ k) :
    (AllPar p u₁ u₂ u₃ ∧ AllPar p v₁ v₂ v₃) ∨ (AllPar p u₁ u₂ u₃ ∧ AllPar p w₁ w₂ w₃) ∨
      (AllPar p v₁ v₂ v₃ ∧ AllPar p w₁ w₂ w₃) := by
  obtain ⟨hu₁, hv₁, hw₁⟩ := nz_factors u₁ v₁ w₁ n₁
  obtain ⟨hu₂, hv₂, hw₂⟩ := nz_factors u₂ v₂ w₂ n₂
  obtain ⟨hu₃, hv₃, hw₃⟩ := nz_factors u₃ v₃ w₃ n₃
  -- mode 1 not collinear ⇒ modes 2 and 3 collinear
  have m1 : ¬ AllPar p u₁ u₂ u₃ → AllPar p v₁ v₂ v₃ ∧ AllPar p w₁ w₂ w₃ := by
    intro hn
    by_cases h12 : Par p u₁ u₂
    · by_cases h13 : Par p u₁ u₃
      · by_cases h23 : Par p u₂ u₃
        · exact absurd ⟨h12, h13, h23⟩ hn
        · obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩ := key_step hp u₂ u₃ u₁ v₂ v₃ v₁ w₂ w₃ w₁ hv₂ hw₂
            hv₃ hw₃ hv₁ hw₁ (fun i j k => dvd_of_eq (H i j k) (by grind)) h23
          exact ⟨⟨b.symm, c.symm, a⟩, ⟨e.symm, f.symm, d⟩⟩
      · obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩ := key_step hp u₁ u₃ u₂ v₁ v₃ v₂ w₁ w₃ w₂ hv₁ hw₁
          hv₃ hw₃ hv₂ hw₂ (fun i j k => dvd_of_eq (H i j k) (by grind)) h13
        exact ⟨⟨b, a, c.symm⟩, ⟨e, d, f.symm⟩⟩
    · exact key_step hp u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ hv₁ hw₁ hv₂ hw₂ hv₃ hw₃ H h12
  -- mode 2 not collinear ⇒ modes 1 and 3 collinear (apply m1 to the mode-swapped tensor)
  have m2 : ¬ AllPar p v₁ v₂ v₃ → AllPar p u₁ u₂ u₃ ∧ AllPar p w₁ w₂ w₃ := by
    intro hn
    by_cases h12 : Par p v₁ v₂
    · by_cases h13 : Par p v₁ v₃
      · by_cases h23 : Par p v₂ v₃
        · exact absurd ⟨h12, h13, h23⟩ hn
        · obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩ := key_step hp v₂ v₃ v₁ u₂ u₃ u₁ w₂ w₃ w₁ hu₂ hw₂
            hu₃ hw₃ hu₁ hw₁ (fun j i k => dvd_of_eq (H i j k) (by grind)) h23
          exact ⟨⟨b.symm, c.symm, a⟩, ⟨e.symm, f.symm, d⟩⟩
      · obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩ := key_step hp v₁ v₃ v₂ u₁ u₃ u₂ w₁ w₃ w₂ hu₁ hw₁
          hu₃ hw₃ hu₂ hw₂ (fun j i k => dvd_of_eq (H i j k) (by grind)) h13
        exact ⟨⟨b, a, c.symm⟩, ⟨e, d, f.symm⟩⟩
    · exact key_step hp v₁ v₂ v₃ u₁ u₂ u₃ w₁ w₂ w₃ hu₁ hw₁ hu₂ hw₂ hu₃ hw₃
        (fun j i k => dvd_of_eq (H i j k) (by grind)) h12
  by_cases hu : AllPar p u₁ u₂ u₃
  · by_cases hv : AllPar p v₁ v₂ v₃
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr (Or.inl (m2 hv))
  · exact Or.inr (Or.inr (m1 hu))

end Delta3Lifting
