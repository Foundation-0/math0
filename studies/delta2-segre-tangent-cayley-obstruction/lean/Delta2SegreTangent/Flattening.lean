/-
  Necessary condition: every tensor in sigma_2 ∪ Tan has all three flattenings factoring through
  two dimensions, so every 3×3 minor of every flattening vanishes modulo m. A single non-zero
  3×3 flattening minor modulo p therefore rules out a Delta = 2 correction.
-/
import Delta2SegreTangent.Main

namespace Delta2SegreTangent

variable {α β γ : Type}

/-- 3×3 determinant (row major) -/
def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

theorem det3_meq {m a b c d e f g h i a' b' c' d' e' f' g' h' i' : Int}
    (ha : MEq m a a') (hb : MEq m b b') (hc : MEq m c c') (hd : MEq m d d') (he : MEq m e e')
    (hf : MEq m f f') (hg : MEq m g g') (hh : MEq m h h') (hi : MEq m i i') :
    MEq m (det3 a b c d e f g h i) (det3 a' b' c' d' e' f' g' h' i') := by
  unfold det3
  exact ((ha.mul ((he.mul hi).sub (hf.mul hh))).sub (hb.mul ((hd.mul hi).sub (hf.mul hg)))).add
    (hc.mul ((hd.mul hh).sub (he.mul hg)))

/-- a 3×3 matrix of rank at most two has zero determinant -/
theorem det3_rank2 (x₁ x₂ x₃ y₁ y₂ y₃ F₁ F₂ F₃ G₁ G₂ G₃ : Int) :
    det3 (x₁ * F₁ + y₁ * G₁) (x₁ * F₂ + y₁ * G₂) (x₁ * F₃ + y₁ * G₃)
      (x₂ * F₁ + y₂ * G₁) (x₂ * F₂ + y₂ * G₂) (x₂ * F₃ + y₂ * G₃)
      (x₃ * F₁ + y₃ * G₁) (x₃ * F₂ + y₃ * G₂) (x₃ * F₃ + y₃ * G₃) = 0 := by
  unfold det3
  grind

/-- the mode-1 flattening factors through two dimensions modulo m -/
def Flat1Le2 (m : Int) (E : Ten α β γ) : Prop :=
  ∃ (x y : α → Int) (F G : β → γ → Int), Cong m E (fun i j k => x i * F j k + y i * G j k)
/-- the mode-2 flattening factors through two dimensions modulo m -/
def Flat2Le2 (m : Int) (E : Ten α β γ) : Prop :=
  ∃ (x y : β → Int) (F G : α → γ → Int), Cong m E (fun i j k => x j * F i k + y j * G i k)
/-- the mode-3 flattening factors through two dimensions modulo m -/
def Flat3Le2 (m : Int) (E : Ten α β γ) : Prop :=
  ∃ (x y : γ → Int) (F G : α → β → Int), Cong m E (fun i j k => x k * F i j + y k * G i j)

theorem secTan_flat1 {m : Int} {E : Ten α β γ} (h : SecTan m E) : Flat1Le2 m E := by
  rcases h with ⟨u₁, v₁, w₁, u₂, v₂, w₂, hc⟩ | ⟨u, v, w, a, b, c, hc⟩
  · exact ⟨u₁, u₂, fun j k => v₁ j * w₁ k, fun j k => v₂ j * w₂ k,
      fun i j k => (hc i j k).trans (MEq.of_eq (by grind))⟩
  · exact ⟨a, u, fun j k => v j * w k, fun j k => b j * w k + v j * c k,
      fun i j k => (hc i j k).trans (MEq.of_eq (by grind))⟩

theorem secTan_flat2 {m : Int} {E : Ten α β γ} (h : SecTan m E) : Flat2Le2 m E := by
  rcases h with ⟨u₁, v₁, w₁, u₂, v₂, w₂, hc⟩ | ⟨u, v, w, a, b, c, hc⟩
  · exact ⟨v₁, v₂, fun i k => u₁ i * w₁ k, fun i k => u₂ i * w₂ k,
      fun i j k => (hc i j k).trans (MEq.of_eq (by grind))⟩
  · exact ⟨v, b, fun i k => a i * w k + u i * c k, fun i k => u i * w k,
      fun i j k => (hc i j k).trans (MEq.of_eq (by grind))⟩

theorem secTan_flat3 {m : Int} {E : Ten α β γ} (h : SecTan m E) : Flat3Le2 m E := by
  rcases h with ⟨u₁, v₁, w₁, u₂, v₂, w₂, hc⟩ | ⟨u, v, w, a, b, c, hc⟩
  · exact ⟨w₁, w₂, fun i j => u₁ i * v₁ j, fun i j => u₂ i * v₂ j,
      fun i j k => (hc i j k).trans (MEq.of_eq (by grind))⟩
  · exact ⟨w, c, fun i j => a i * v j + u i * b j, fun i j => u i * v j,
      fun i j k => (hc i j k).trans (MEq.of_eq (by grind))⟩

/-- 3×3 minor of the mode-1 flattening: rows `i₁ i₂ i₃`, columns `(j₁,k₁) (j₂,k₂) (j₃,k₃)` -/
def minor1 (E : Ten α β γ) (i₁ i₂ i₃ : α) (j₁ j₂ j₃ : β) (k₁ k₂ k₃ : γ) : Int :=
  det3 (E i₁ j₁ k₁) (E i₁ j₂ k₂) (E i₁ j₃ k₃) (E i₂ j₁ k₁) (E i₂ j₂ k₂) (E i₂ j₃ k₃)
    (E i₃ j₁ k₁) (E i₃ j₂ k₂) (E i₃ j₃ k₃)
/-- 3×3 minor of the mode-2 flattening: rows `j₁ j₂ j₃`, columns `(i₁,k₁) (i₂,k₂) (i₃,k₃)` -/
def minor2 (E : Ten α β γ) (j₁ j₂ j₃ : β) (i₁ i₂ i₃ : α) (k₁ k₂ k₃ : γ) : Int :=
  det3 (E i₁ j₁ k₁) (E i₂ j₁ k₂) (E i₃ j₁ k₃) (E i₁ j₂ k₁) (E i₂ j₂ k₂) (E i₃ j₂ k₃)
    (E i₁ j₃ k₁) (E i₂ j₃ k₂) (E i₃ j₃ k₃)
/-- 3×3 minor of the mode-3 flattening: rows `k₁ k₂ k₃`, columns `(i₁,j₁) (i₂,j₂) (i₃,j₃)` -/
def minor3 (E : Ten α β γ) (k₁ k₂ k₃ : γ) (i₁ i₂ i₃ : α) (j₁ j₂ j₃ : β) : Int :=
  det3 (E i₁ j₁ k₁) (E i₂ j₂ k₁) (E i₃ j₃ k₁) (E i₁ j₁ k₂) (E i₂ j₂ k₂) (E i₃ j₃ k₂)
    (E i₁ j₁ k₃) (E i₂ j₂ k₃) (E i₃ j₃ k₃)

theorem flat1_minor {m : Int} {E : Ten α β γ} (h : Flat1Le2 m E) (i₁ i₂ i₃ : α) (j₁ j₂ j₃ : β)
    (k₁ k₂ k₃ : γ) : m ∣ minor1 E i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ := by
  obtain ⟨x, y, F, G, hc⟩ := h
  have := det3_meq (hc i₁ j₁ k₁) (hc i₁ j₂ k₂) (hc i₁ j₃ k₃) (hc i₂ j₁ k₁) (hc i₂ j₂ k₂)
    (hc i₂ j₃ k₃) (hc i₃ j₁ k₁) (hc i₃ j₂ k₂) (hc i₃ j₃ k₃)
  rw [det3_rank2] at this
  exact MEq.zero_iff.1 this

theorem flat2_minor {m : Int} {E : Ten α β γ} (h : Flat2Le2 m E) (j₁ j₂ j₃ : β) (i₁ i₂ i₃ : α)
    (k₁ k₂ k₃ : γ) : m ∣ minor2 E j₁ j₂ j₃ i₁ i₂ i₃ k₁ k₂ k₃ := by
  obtain ⟨x, y, F, G, hc⟩ := h
  have := det3_meq (hc i₁ j₁ k₁) (hc i₂ j₁ k₂) (hc i₃ j₁ k₃) (hc i₁ j₂ k₁) (hc i₂ j₂ k₂)
    (hc i₃ j₂ k₃) (hc i₁ j₃ k₁) (hc i₂ j₃ k₂) (hc i₃ j₃ k₃)
  rw [det3_rank2] at this
  exact MEq.zero_iff.1 this

theorem flat3_minor {m : Int} {E : Ten α β γ} (h : Flat3Le2 m E) (k₁ k₂ k₃ : γ) (i₁ i₂ i₃ : α)
    (j₁ j₂ j₃ : β) : m ∣ minor3 E k₁ k₂ k₃ i₁ i₂ i₃ j₁ j₂ j₃ := by
  obtain ⟨x, y, F, G, hc⟩ := h
  have := det3_meq (hc i₁ j₁ k₁) (hc i₂ j₂ k₁) (hc i₃ j₃ k₁) (hc i₁ j₁ k₂) (hc i₂ j₂ k₂)
    (hc i₃ j₃ k₂) (hc i₁ j₁ k₃) (hc i₂ j₂ k₃) (hc i₃ j₃ k₃)
  rw [det3_rank2] at this
  exact MEq.zero_iff.1 this

/-- Every tensor in sigma_2 ∪ Tan has all three flattenings of rank ≤ 2 modulo m:
every 3×3 flattening minor vanishes. -/
theorem secTan_minors_vanish {m : Int} {E : Ten α β γ} (h : SecTan m E) :
    (∀ i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃, m ∣ minor1 E i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃) ∧
    (∀ j₁ j₂ j₃ i₁ i₂ i₃ k₁ k₂ k₃, m ∣ minor2 E j₁ j₂ j₃ i₁ i₂ i₃ k₁ k₂ k₃) ∧
    (∀ k₁ k₂ k₃ i₁ i₂ i₃ j₁ j₂ j₃, m ∣ minor3 E k₁ k₂ k₃ i₁ i₂ i₃ j₁ j₂ j₃) :=
  ⟨flat1_minor (secTan_flat1 h), flat2_minor (secTan_flat2 h), flat3_minor (secTan_flat3 h)⟩

/-- **Flattening obstruction.** A non-zero 3×3 minor of the mode-1 flattening modulo p rules out
any pair of integer rank-one tensors with x₁ + x₂ ≡ p·E (mod p²). -/
theorem not_reach_of_minor1 {p : Nat} (hp : NatPrime p) (E : Ten α β γ) (i₁ i₂ i₃ : α)
    (j₁ j₂ j₃ : β) (k₁ k₂ k₃ : γ) (h : ¬ (p : Int) ∣ minor1 E i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃) :
    ¬ Reach (p : Int) E := fun hr =>
  h ((secTan_minors_vanish (secTan_of_reach hp E hr)).1 _ _ _ _ _ _ _ _ _)

theorem not_reach_of_minor2 {p : Nat} (hp : NatPrime p) (E : Ten α β γ) (j₁ j₂ j₃ : β)
    (i₁ i₂ i₃ : α) (k₁ k₂ k₃ : γ) (h : ¬ (p : Int) ∣ minor2 E j₁ j₂ j₃ i₁ i₂ i₃ k₁ k₂ k₃) :
    ¬ Reach (p : Int) E := fun hr =>
  h ((secTan_minors_vanish (secTan_of_reach hp E hr)).2.1 _ _ _ _ _ _ _ _ _)

theorem not_reach_of_minor3 {p : Nat} (hp : NatPrime p) (E : Ten α β γ) (k₁ k₂ k₃ : γ)
    (i₁ i₂ i₃ : α) (j₁ j₂ j₃ : β) (h : ¬ (p : Int) ∣ minor3 E k₁ k₂ k₃ i₁ i₂ i₃ j₁ j₂ j₃) :
    ¬ Reach (p : Int) E := fun hr =>
  h ((secTan_minors_vanish (secTan_of_reach hp E hr)).2.2 _ _ _ _ _ _ _ _ _)

end Delta2SegreTangent
