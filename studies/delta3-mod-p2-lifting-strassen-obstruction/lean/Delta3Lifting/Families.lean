/-
  Delta = 3 reachability modulo p², the candidate residue families, and the constructions
  showing every family member is reachable.
-/
import Delta3Lifting.Main

namespace Delta3Lifting

variable {α β γ : Type}

/-- Delta = 3 reachability: three integer rank-one tensors with `x₁+x₂+x₃ ≡ p·E (mod p²)`. -/
def Reach3 (p : Int) (E : Ten α β γ) : Prop :=
  ∃ (u₁ : α → Int) (v₁ : β → Int) (w₁ : γ → Int) (u₂ : α → Int) (v₂ : β → Int) (w₂ : γ → Int)
    (u₃ : α → Int) (v₃ : β → Int) (w₃ : γ → Int),
    ∀ i j k, p * p ∣ u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k + u₃ i * v₃ j * w₃ k - p * E i j k

/-- sigma_3: at most three rank-one terms modulo m (Branch A). -/
def Sigma3 (m : Int) (E : Ten α β γ) : Prop :=
  ∃ (u₁ : α → Int) (v₁ : β → Int) (w₁ : γ → Int) (u₂ : α → Int) (v₂ : β → Int) (w₂ : γ → Int)
    (u₃ : α → Int) (v₃ : β → Int) (w₃ : γ → Int),
    Cong m E (fun i j k => u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k + u₃ i * v₃ j * w₃ k)

/-- Tan + sigma_1: a Segre tangent vector plus one rank-one term (Branch B). -/
def TanP1 (m : Int) (E : Ten α β γ) : Prop :=
  ∃ (u : α → Int) (v : β → Int) (w : γ → Int) (a : α → Int) (b : β → Int) (c : γ → Int)
    (d : α → Int) (e : β → Int) (f : γ → Int),
    Cong m E (fun i j k => a i * v j * w k + u i * b j * w k + u i * v j * c k + d i * e j * f k)

/-- Branch C family with free mode 3: `u⊗v⊗z + Σ_t (a_t⊗v + u⊗b_t)⊗w_t`, t = 1, 2. -/
def CFam3 (m : Int) (E : Ten α β γ) : Prop :=
  ∃ (u a₁ a₂ : α → Int) (v b₁ b₂ : β → Int) (z w₁ w₂ : γ → Int),
    Cong m E (fun i j k => u i * v j * z k + a₁ i * v j * w₁ k + a₂ i * v j * w₂ k +
      u i * b₁ j * w₁ k + u i * b₂ j * w₂ k)

/-- Branch C family with free mode 1. -/
def CFam1 (m : Int) (E : Ten α β γ) : Prop :=
  ∃ (z w₁ w₂ : α → Int) (u a₁ a₂ : β → Int) (v b₁ b₂ : γ → Int),
    Cong m E (fun i j k => z i * u j * v k + w₁ i * a₁ j * v k + w₂ i * a₂ j * v k +
      w₁ i * u j * b₁ k + w₂ i * u j * b₂ k)

/-- Branch C family with free mode 2. -/
def CFam2 (m : Int) (E : Ten α β γ) : Prop :=
  ∃ (u a₁ a₂ : α → Int) (z w₁ w₂ : β → Int) (v b₁ b₂ : γ → Int),
    Cong m E (fun i j k => u i * z j * v k + a₁ i * w₁ j * v k + a₂ i * w₂ j * v k +
      u i * w₁ j * b₁ k + u i * w₂ j * b₂ k)

/-- The claimed exact Delta = 3 locus. -/
def L3 (m : Int) (E : Ten α β γ) : Prop :=
  Sigma3 m E ∨ TanP1 m E ∨ CFam1 m E ∨ CFam2 m E ∨ CFam3 m E

/-- transfer: an exact lift of F plus `E ≡ F (mod p)` gives a lift of E -/
theorem lift_of_cong {p X F E : Int} (h : p * p ∣ X - p * F) (hc : MEq p E F) :
    p * p ∣ X - p * E := by
  obtain ⟨s, hs⟩ := h; obtain ⟨t, ht⟩ := hc
  exact ⟨s - t, by grind⟩

theorem reach3_of_sigma3 (p : Int) (E : Ten α β γ) (h : Sigma3 p E) : Reach3 p E := by
  obtain ⟨u₁, v₁, w₁, u₂, v₂, w₂, u₃, v₃, w₃, hc⟩ := h
  refine ⟨fun i => p * u₁ i, v₁, w₁, fun i => p * u₂ i, v₂, w₂, fun i => p * u₃ i, v₃, w₃,
    fun i j k => lift_of_cong ⟨0, by grind⟩ (hc i j k)⟩

theorem reach3_of_tanP1 (p : Int) (E : Ten α β γ) (h : TanP1 p E) : Reach3 p E := by
  obtain ⟨u, v, w, a, b, c, d, e, f, hc⟩ := h
  refine ⟨fun i => u i + p * a i, fun j => v j + p * b j, fun k => w k + p * c k,
    fun i => - u i, v, w, fun i => p * d i, e, f, fun i j k => lift_of_cong ?_ (hc i j k)⟩
  exact ⟨a i * b j * w k + a i * v j * c k + u i * b j * c k + p * (a i * b j * c k),
    by grind⟩

theorem reach3_of_cfam3 (p : Int) (E : Ten α β γ) (h : CFam3 p E) : Reach3 p E := by
  obtain ⟨u, a₁, a₂, v, b₁, b₂, z, w₁, w₂, hc⟩ := h
  refine ⟨fun i => u i + p * a₁ i, fun j => v j + p * b₁ j, w₁,
    fun i => u i + p * a₂ i, fun j => v j + p * b₂ j, fun k => w₂ k + p * z k,
    u, v, fun k => - w₁ k - w₂ k, fun i j k => lift_of_cong ?_ (hc i j k)⟩
  exact ⟨a₁ i * b₁ j * w₁ k + (a₂ i * v j + u i * b₂ j) * z k +
    a₂ i * b₂ j * (w₂ k + p * z k), by grind⟩

theorem reach3_of_cfam1 (p : Int) (E : Ten α β γ) (h : CFam1 p E) : Reach3 p E := by
  obtain ⟨z, w₁, w₂, u, a₁, a₂, v, b₁, b₂, hc⟩ := h
  refine ⟨w₁, fun j => u j + p * a₁ j, fun k => v k + p * b₁ k,
    fun i => w₂ i + p * z i, fun j => u j + p * a₂ j, fun k => v k + p * b₂ k,
    fun i => - w₁ i - w₂ i, u, v, fun i j k => lift_of_cong ?_ (hc i j k)⟩
  exact ⟨w₁ i * a₁ j * b₁ k + z i * (a₂ j * v k + u j * b₂ k) +
    (w₂ i + p * z i) * a₂ j * b₂ k, by grind⟩

theorem reach3_of_cfam2 (p : Int) (E : Ten α β γ) (h : CFam2 p E) : Reach3 p E := by
  obtain ⟨u, a₁, a₂, z, w₁, w₂, v, b₁, b₂, hc⟩ := h
  refine ⟨fun i => u i + p * a₁ i, w₁, fun k => v k + p * b₁ k,
    fun i => u i + p * a₂ i, fun j => w₂ j + p * z j, fun k => v k + p * b₂ k,
    u, fun j => - w₁ j - w₂ j, v, fun i j k => lift_of_cong ?_ (hc i j k)⟩
  exact ⟨a₁ i * w₁ j * b₁ k + z j * (a₂ i * v k + u i * b₂ k) +
    a₂ i * (w₂ j + p * z j) * b₂ k, by grind⟩

/-- **Every member of the claimed locus is reachable with Delta = 3** (any modulus p). -/
theorem reach3_of_L3 (p : Int) (E : Ten α β γ) (h : L3 p E) : Reach3 p E := by
  rcases h with h | h | h | h | h
  · exact reach3_of_sigma3 p E h
  · exact reach3_of_tanP1 p E h
  · exact reach3_of_cfam1 p E h
  · exact reach3_of_cfam2 p E h
  · exact reach3_of_cfam3 p E h

end Delta3Lifting
