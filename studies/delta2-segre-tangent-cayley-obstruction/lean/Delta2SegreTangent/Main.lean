/-
  Main theorem: for every prime p, arbitrary index types (hence arbitrary dimensions a, b, c)
  and every integer tensor E,

    ∃ integer rank-one x₁, x₂ with x₁ + x₂ ≡ p·E (mod p²)   ⟺   E mod p ∈ sigma_2 ∪ Tan.
-/
import Delta2SegreTangent.Defs

namespace Delta2SegreTangent

variable {α β γ : Type}

/-! ### Rank-one tensors modulo a prime -/

/-- If `u⊗v⊗w ≡ 0 (mod p)` then one factor vanishes modulo `p`. -/
theorem rank1_zero_factor {p : Nat} (hp : NatPrime p) (u : α → Int) (v : β → Int) (w : γ → Int)
    (h : ∀ i j k, (p : Int) ∣ u i * v j * w k) :
    (∀ i, (p : Int) ∣ u i) ∨ (∀ j, (p : Int) ∣ v j) ∨ (∀ k, (p : Int) ∣ w k) := by
  apply Classical.byContradiction
  intro hn
  have hu : ∃ i, ¬ (p : Int) ∣ u i :=
    Classical.byContradiction fun h' => hn (Or.inl fun i =>
      Classical.byContradiction fun hi => h' ⟨i, hi⟩)
  have hv : ∃ j, ¬ (p : Int) ∣ v j :=
    Classical.byContradiction fun h' => hn (Or.inr (Or.inl fun j =>
      Classical.byContradiction fun hj => h' ⟨j, hj⟩))
  have hw : ∃ k, ¬ (p : Int) ∣ w k :=
    Classical.byContradiction fun h' => hn (Or.inr (Or.inr fun k =>
      Classical.byContradiction fun hk => h' ⟨k, hk⟩))
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  obtain ⟨k, hk⟩ := hw
  exact not_dvd_mul hp (not_dvd_mul hp hi hj) hk (h i j k)

/-- A rank-one tensor that vanishes modulo `p` is `p` times an integer rank-one tensor. -/
theorem rank1_div {p : Nat} (hp : NatPrime p) (u : α → Int) (v : β → Int) (w : γ → Int)
    (h : ∀ i j k, (p : Int) ∣ u i * v j * w k) :
    ∃ (u' : α → Int) (v' : β → Int) (w' : γ → Int),
      ∀ i j k, u i * v j * w k = (p : Int) * (u' i * v' j * w' k) := by
  rcases rank1_zero_factor hp u v w h with hu | hv | hw
  · refine ⟨fun i => u i / p, v, w, fun i j k => ?_⟩
    have := Int.mul_ediv_cancel' (hu i)
    grind
  · refine ⟨u, fun j => v j / p, w, fun i j k => ?_⟩
    have := Int.mul_ediv_cancel' (hv j)
    grind
  · refine ⟨u, v, fun k => w k / p, fun i j k => ?_⟩
    have := Int.mul_ediv_cancel' (hw k)
    grind

/-- Scalar transport: if `x·B₁ + y·B₂ ≡ 0` and `x₀·B₁ + y₀·B₂ ≡ 0` with `B₂` a unit and
`x₀·x̄ ≡ 1`, then `y ≡ (y₀·x̄)·x`. -/
theorem scalar_transport {p : Nat} (hp : NatPrime p) {x y x₀ y₀ B₁ B₂ xb : Int}
    (hB : ¬ (p : Int) ∣ B₂) (hinv : (p : Int) ∣ x₀ * xb - 1)
    (H₁ : (p : Int) ∣ x * B₁ + y * B₂) (H₀ : (p : Int) ∣ x₀ * B₁ + y₀ * B₂) :
    (p : Int) ∣ y - (y₀ * xb) * x := by
  have h3 : (p : Int) ∣ (x₀ * y - y₀ * x) * B₂ := by
    have e : (x₀ * y - y₀ * x) * B₂ = x₀ * (x * B₁ + y * B₂) - x * (x₀ * B₁ + y₀ * B₂) := by
      grind
    rw [e]
    exact Int.dvd_sub (dvd_mul_l H₁ _) (dvd_mul_l H₀ _)
  have h4 : (p : Int) ∣ x₀ * y - y₀ * x := by
    rcases prime_dvd_mul hp h3 with h | h
    · exact h
    · exact absurd h hB
  have e : y - (y₀ * xb) * x = xb * (x₀ * y - y₀ * x) - (x₀ * xb - 1) * y := by grind
  rw [e]
  exact Int.dvd_sub (dvd_mul_l h4 _) (dvd_mul_r hinv _)

/-- the expansion used in the paired case -/
theorem paired_expand (p l m n u v w a b c : Int) :
    (l * u + p * a) * (m * v + p * b) * (n * w + p * c) =
      l * m * n * (u * v * w) + p * (m * n * a * v * w + l * n * u * b * w + l * m * u * v * c) +
        p * p * (n * a * b * w + m * a * v * c + l * u * b * c + p * (a * b * c)) := by
  simp only [Int.add_mul, Int.mul_add]
  grind

/-! ### Sufficiency -/

theorem reach_of_sigma2 (p : Int) (E : Ten α β γ) (h : Sigma2 p E) : Reach p E := by
  obtain ⟨u₁, v₁, w₁, u₂, v₂, w₂, hc⟩ := h
  refine ⟨fun i => p * u₁ i, v₁, w₁, fun i => p * u₂ i, v₂, w₂, fun i j k => ?_⟩
  obtain ⟨d, hd⟩ := hc i j k
  exact ⟨-d, by grind⟩

theorem reach_of_tan (p : Int) (E : Ten α β γ) (h : Tan p E) : Reach p E := by
  obtain ⟨u, v, w, a, b, c, hc⟩ := h
  refine ⟨u, v, w, fun i => -u i + p * a i, fun j => v j - p * b j, fun k => w k - p * c k,
    fun i j k => ?_⟩
  obtain ⟨d, hd⟩ := hc i j k
  refine ⟨-(u i * b j * c k) - a i * v j * c k - a i * b j * w k + p * (a i * b j * c k) - d, ?_⟩
  have e : u i * v j * w k + (-u i + p * a i) * (v j - p * b j) * (w k - p * c k) =
      p * (a i * v j * w k + u i * b j * w k + u i * v j * c k) +
        p * p * (-(u i * b j * c k) - a i * v j * c k - a i * b j * w k + p * (a i * b j * c k)) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    grind
  rw [e]
  grind

/-! ### Necessity -/

theorem secTan_of_reach {p : Nat} (hp : NatPrime p) (E : Ten α β γ) (h : Reach (p : Int) E) :
    SecTan (p : Int) E := by
  obtain ⟨u₁, v₁, w₁, u₂, v₂, w₂, hr⟩ := h
  have hp0 : (p : Int) ≠ 0 := prime_ne_zero hp
  -- x₁ + x₂ ≡ 0 (mod p)
  have hsum : ∀ i j k, (p : Int) ∣ u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k := by
    intro i j k
    obtain ⟨c, hc⟩ := hr i j k
    exact ⟨p * c + E i j k, by grind⟩
  by_cases hz : ∀ i j k, (p : Int) ∣ u₁ i * v₁ j * w₁ k
  · -- both terms vanish mod p: E is a sum of two rank-one tensors mod p
    have hz2 : ∀ i j k, (p : Int) ∣ u₂ i * v₂ j * w₂ k := by
      intro i j k
      have e : u₂ i * v₂ j * w₂ k =
          (u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k) - u₁ i * v₁ j * w₁ k := by grind
      rw [e]; exact Int.dvd_sub (hsum i j k) (hz i j k)
    obtain ⟨a₁, b₁, c₁, h₁⟩ := rank1_div hp u₁ v₁ w₁ hz
    obtain ⟨a₂, b₂, c₂, h₂⟩ := rank1_div hp u₂ v₂ w₂ hz2
    refine Or.inl ⟨a₁, b₁, c₁, a₂, b₂, c₂, fun i j k => ?_⟩
    have hd : (p : Int) * p ∣ (p : Int) *
        (a₁ i * b₁ j * c₁ k + a₂ i * b₂ j * c₂ k - E i j k) := by
      have e := hr i j k
      rw [h₁ i j k, h₂ i j k] at e
      have e2 : (p : Int) * (a₁ i * b₁ j * c₁ k) + (p : Int) * (a₂ i * b₂ j * c₂ k) - p * E i j k
          = (p : Int) * (a₁ i * b₁ j * c₁ k + a₂ i * b₂ j * c₂ k - E i j k) := by grind
      rw [e2] at e; exact e
    obtain ⟨d, hd'⟩ := dvd_of_sq_dvd_mul hp0 hd
    exact ⟨-d, by grind⟩
  · -- a unit entry: the two terms are scalar multiples of each other mod p
    have hex : ∃ i j k, ¬ (p : Int) ∣ u₁ i * v₁ j * w₁ k :=
      Classical.byContradiction fun hn => hz fun i j k =>
        Classical.byContradiction fun hk => hn ⟨i, j, k, hk⟩
    obtain ⟨i₀, j₀, k₀, h₀⟩ := hex
    have hα : ¬ (p : Int) ∣ u₁ i₀ := fun hd => h₀ (dvd_mul_r
      (dvd_mul_r hd _) _)
    have hβ : ¬ (p : Int) ∣ v₁ j₀ := fun hd => h₀ (dvd_mul_r
      (dvd_mul_l hd _) _)
    have hγ : ¬ (p : Int) ∣ w₁ k₀ := fun hd => h₀ (dvd_mul_l hd _)
    have h₀' : ¬ (p : Int) ∣ u₂ i₀ * v₂ j₀ * w₂ k₀ := by
      intro hd
      apply h₀
      have e : u₁ i₀ * v₁ j₀ * w₁ k₀ =
          (u₁ i₀ * v₁ j₀ * w₁ k₀ + u₂ i₀ * v₂ j₀ * w₂ k₀) - u₂ i₀ * v₂ j₀ * w₂ k₀ := by grind
      rw [e]; exact Int.dvd_sub (hsum i₀ j₀ k₀) hd
    have hα' : ¬ (p : Int) ∣ u₂ i₀ := fun hd => h₀' (dvd_mul_r
      (dvd_mul_r hd _) _)
    have hβ' : ¬ (p : Int) ∣ v₂ j₀ := fun hd => h₀' (dvd_mul_r
      (dvd_mul_l hd _) _)
    have hγ' : ¬ (p : Int) ∣ w₂ k₀ := fun hd => h₀' (dvd_mul_l hd _)
    obtain ⟨αb, hαb⟩ := exists_inv hp hα
    obtain ⟨βb, hβb⟩ := exists_inv hp hβ
    obtain ⟨γb, hγb⟩ := exists_inv hp hγ
    -- scalars
    let l := u₂ i₀ * αb
    let m := v₂ j₀ * βb
    let n := w₂ k₀ * γb
    have H0 := hsum i₀ j₀ k₀
    have hu : ∀ i, (p : Int) ∣ u₂ i - l * u₁ i := by
      intro i
      refine scalar_transport hp (B₁ := v₁ j₀ * w₁ k₀) (x₀ := u₁ i₀)
        (not_dvd_mul hp hβ' hγ') hαb ?_ ?_
      · have := hsum i j₀ k₀
        rwa [show u₁ i * v₁ j₀ * w₁ k₀ + u₂ i * v₂ j₀ * w₂ k₀ =
          u₁ i * (v₁ j₀ * w₁ k₀) + u₂ i * (v₂ j₀ * w₂ k₀) by grind] at this
      · rwa [show u₁ i₀ * v₁ j₀ * w₁ k₀ + u₂ i₀ * v₂ j₀ * w₂ k₀ =
          u₁ i₀ * (v₁ j₀ * w₁ k₀) + u₂ i₀ * (v₂ j₀ * w₂ k₀) by grind] at H0
    have hv : ∀ j, (p : Int) ∣ v₂ j - m * v₁ j := by
      intro j
      refine scalar_transport hp (B₁ := u₁ i₀ * w₁ k₀) (x₀ := v₁ j₀)
        (not_dvd_mul hp hα' hγ') hβb ?_ ?_
      · have := hsum i₀ j k₀
        rwa [show u₁ i₀ * v₁ j * w₁ k₀ + u₂ i₀ * v₂ j * w₂ k₀ =
          v₁ j * (u₁ i₀ * w₁ k₀) + v₂ j * (u₂ i₀ * w₂ k₀) by grind] at this
      · rwa [show u₁ i₀ * v₁ j₀ * w₁ k₀ + u₂ i₀ * v₂ j₀ * w₂ k₀ =
          v₁ j₀ * (u₁ i₀ * w₁ k₀) + v₂ j₀ * (u₂ i₀ * w₂ k₀) by grind] at H0
    have hw : ∀ k, (p : Int) ∣ w₂ k - n * w₁ k := by
      intro k
      refine scalar_transport hp (B₁ := u₁ i₀ * v₁ j₀) (x₀ := w₁ k₀)
        (not_dvd_mul hp hα' hβ') hγb ?_ ?_
      · have := hsum i₀ j₀ k
        rwa [show u₁ i₀ * v₁ j₀ * w₁ k + u₂ i₀ * v₂ j₀ * w₂ k =
          w₁ k * (u₁ i₀ * v₁ j₀) + w₂ k * (u₂ i₀ * v₂ j₀) by grind] at this
      · rwa [show u₁ i₀ * v₁ j₀ * w₁ k₀ + u₂ i₀ * v₂ j₀ * w₂ k₀ =
          w₁ k₀ * (u₁ i₀ * v₁ j₀) + w₂ k₀ * (u₂ i₀ * v₂ j₀) by grind] at H0
    -- l·m·n ≡ -1
    have hlmn : (p : Int) ∣ l * m * n + 1 := by
      have hprod : MEq p (l * m * n * (u₁ i₀ * v₁ j₀ * w₁ k₀)) (u₂ i₀ * v₂ j₀ * w₂ k₀) := by
        have e : l * m * n * (u₁ i₀ * v₁ j₀ * w₁ k₀) =
            (l * u₁ i₀) * (m * v₁ j₀) * (n * w₁ k₀) := by grind
        rw [e]
        exact (MEq.mul (MEq.mul (show MEq p (l * u₁ i₀) (u₂ i₀) from MEq.symm (hu i₀)) (show MEq p (m * v₁ j₀) (v₂ j₀) from MEq.symm (hv j₀))) (show MEq p (n * w₁ k₀) (w₂ k₀) from MEq.symm (hw k₀)))
      have h1 : (p : Int) ∣ (l * m * n + 1) * (u₁ i₀ * v₁ j₀ * w₁ k₀) := by
        have e : (l * m * n + 1) * (u₁ i₀ * v₁ j₀ * w₁ k₀) =
            (l * m * n * (u₁ i₀ * v₁ j₀ * w₁ k₀) - u₂ i₀ * v₂ j₀ * w₂ k₀) +
              (u₁ i₀ * v₁ j₀ * w₁ k₀ + u₂ i₀ * v₂ j₀ * w₂ k₀) := by grind
        rw [e]; exact Int.dvd_add hprod H0
      rcases prime_dvd_mul hp h1 with h | h
      · exact h
      · exact absurd h h₀
    -- integer corrections
    let A := fun i => (u₂ i - l * u₁ i) / p
    let B := fun j => (v₂ j - m * v₁ j) / p
    let C := fun k => (w₂ k - n * w₁ k) / p
    let t := (l * m * n + 1) / p
    have hA : ∀ i, u₂ i = l * u₁ i + p * A i := fun i => by
      have := Int.mul_ediv_cancel' (hu i); grind
    have hB : ∀ j, v₂ j = m * v₁ j + p * B j := fun j => by
      have := Int.mul_ediv_cancel' (hv j); grind
    have hC : ∀ k, w₂ k = n * w₁ k + p * C k := fun k => by
      have := Int.mul_ediv_cancel' (hw k); grind
    have ht : l * m * n + 1 = p * t := (Int.mul_ediv_cancel' hlmn).symm
    refine Or.inr ⟨u₁, v₁, w₁, fun i => t * u₁ i + m * n * A i, fun j => l * n * B j,
      fun k => l * m * C k, fun i j k => ?_⟩
    obtain ⟨c, hc⟩ := hr i j k
    rw [hA i, hB j, hC k, paired_expand] at hc
    refine ⟨n * A i * B j * w₁ k + m * A i * v₁ j * C k + l * u₁ i * B j * C k +
      p * (A i * B j * C k) - c, ?_⟩
    apply Int.eq_of_mul_eq_mul_left hp0
    grind

/-- **Main theorem (any prime p, any dimensions).** Two integer rank-one tensors can satisfy
`x₁ + x₂ ≡ p·E (mod p²)` if and only if `E mod p` lies in `sigma_2 ∪ Tan`. -/
theorem delta2_mod_p2_iff_secant_or_tangent {p : Nat} (hp : NatPrime p) (E : Ten α β γ) :
    Reach (p : Int) E ↔ Sigma2 (p : Int) E ∨ Tan (p : Int) E :=
  ⟨secTan_of_reach hp E, fun h => h.elim (reach_of_sigma2 _ E) (reach_of_tan _ E)⟩

end Delta2SegreTangent
