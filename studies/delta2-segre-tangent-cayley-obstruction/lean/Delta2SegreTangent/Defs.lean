/-
  Definitions: tensors over arbitrary index types, congruence, the secant set sigma_2, the
  tangent set Tan of the Segre variety, and Delta = 2 reachability modulo p^2.
-/
import Delta2SegreTangent.Arith

namespace Delta2SegreTangent

/-- congruence of integers modulo `m` -/
def MEq (m a b : Int) : Prop := m ∣ a - b

namespace MEq
variable {m a b c d : Int}

theorem refl (m a : Int) : MEq m a a := ⟨0, by grind⟩
theorem of_eq (h : a = b) : MEq m a b := h ▸ refl m a
theorem symm (h : MEq m a b) : MEq m b a := by
  obtain ⟨k, hk⟩ := h; exact ⟨-k, by grind⟩
theorem trans (h₁ : MEq m a b) (h₂ : MEq m b c) : MEq m a c := by
  obtain ⟨k, hk⟩ := h₁; obtain ⟨l, hl⟩ := h₂; exact ⟨k + l, by grind⟩
theorem add (h₁ : MEq m a b) (h₂ : MEq m c d) : MEq m (a + c) (b + d) := by
  obtain ⟨k, hk⟩ := h₁; obtain ⟨l, hl⟩ := h₂; exact ⟨k + l, by grind⟩
theorem sub (h₁ : MEq m a b) (h₂ : MEq m c d) : MEq m (a - c) (b - d) := by
  obtain ⟨k, hk⟩ := h₁; obtain ⟨l, hl⟩ := h₂; exact ⟨k - l, by grind⟩
theorem mul (h₁ : MEq m a b) (h₂ : MEq m c d) : MEq m (a * c) (b * d) := by
  obtain ⟨k, hk⟩ := h₁; obtain ⟨l, hl⟩ := h₂
  refine ⟨k * c + b * l, ?_⟩
  have e : a * c - b * d = (a - b) * c + b * (c - d) := by grind
  rw [e, hk, hl]; grind
theorem mul_left (c : Int) (h : MEq m a b) : MEq m (c * a) (c * b) := mul (refl m c) h
theorem zero_iff : MEq m a 0 ↔ m ∣ a := by
  unfold MEq; rw [Int.sub_zero]
theorem dvd_iff (h : MEq m a b) : m ∣ a ↔ m ∣ b := by
  obtain ⟨k, hk⟩ := h
  constructor
  · intro ⟨l, hl⟩; exact ⟨l - k, by grind⟩
  · intro ⟨l, hl⟩; exact ⟨l + k, by grind⟩
end MEq

/-- a tensor over arbitrary index types -/
abbrev Ten (α β γ : Type) := α → β → γ → Int

variable {α β γ : Type}

/-- entrywise congruence modulo `m` -/
def Cong (m : Int) (S T : Ten α β γ) : Prop := ∀ i j k, MEq m (S i j k) (T i j k)

theorem Cong.refl (m : Int) (S : Ten α β γ) : Cong m S S := fun _ _ _ => MEq.refl _ _
theorem Cong.symm {m : Int} {S T : Ten α β γ} (h : Cong m S T) : Cong m T S :=
  fun i j k => (h i j k).symm
theorem Cong.trans {m : Int} {S T U : Ten α β γ} (h₁ : Cong m S T) (h₂ : Cong m T U) :
    Cong m S U := fun i j k => (h₁ i j k).trans (h₂ i j k)

/-- `E ≡ u₁⊗v₁⊗w₁ + u₂⊗v₂⊗w₂ (mod m)`: the secant set sigma_2 (rank at most 2 mod m) -/
def Sigma2 (m : Int) (E : Ten α β γ) : Prop :=
  ∃ (u₁ : α → Int) (v₁ : β → Int) (w₁ : γ → Int) (u₂ : α → Int) (v₂ : β → Int) (w₂ : γ → Int),
    Cong m E (fun i j k => u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k)

/-- `E ≡ a⊗v⊗w + u⊗b⊗w + u⊗v⊗c (mod m)`: the Zariski tangent set of the Segre variety -/
def Tan (m : Int) (E : Ten α β γ) : Prop :=
  ∃ (u : α → Int) (v : β → Int) (w : γ → Int) (a : α → Int) (b : β → Int) (c : γ → Int),
    Cong m E (fun i j k => a i * v j * w k + u i * b j * w k + u i * v j * c k)

/-- the union sigma_2 ∪ Tan -/
def SecTan (m : Int) (E : Ten α β γ) : Prop := Sigma2 m E ∨ Tan m E

/-- Delta = 2 reachability: two integer rank-one tensors with `x₁ + x₂ ≡ p·E (mod p²)`. -/
def Reach (p : Int) (E : Ten α β γ) : Prop :=
  ∃ (u₁ : α → Int) (v₁ : β → Int) (w₁ : γ → Int) (u₂ : α → Int) (v₂ : β → Int) (w₂ : γ → Int),
    ∀ i j k, p * p ∣ u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k - p * E i j k

theorem Sigma2.of_cong {m : Int} {E F : Ten α β γ} (h : Cong m E F) (hF : Sigma2 m F) :
    Sigma2 m E := by
  obtain ⟨u₁, v₁, w₁, u₂, v₂, w₂, hc⟩ := hF
  exact ⟨u₁, v₁, w₁, u₂, v₂, w₂, h.trans hc⟩

theorem Tan.of_cong {m : Int} {E F : Ten α β γ} (h : Cong m E F) (hF : Tan m F) :
    Tan m E := by
  obtain ⟨u, v, w, a, b, c, hc⟩ := hF
  exact ⟨u, v, w, a, b, c, h.trans hc⟩

theorem SecTan.of_cong {m : Int} {E F : Ten α β γ} (h : Cong m E F) (hF : SecTan m F) :
    SecTan m E := hF.elim (fun hs => Or.inl (hs.of_cong h)) (fun ht => Or.inr (ht.of_cong h))

/-- sigma_2 and Tan are unions of congruence classes -/
theorem SecTan.cong_iff {m : Int} {E F : Ten α β γ} (h : Cong m E F) :
    SecTan m E ↔ SecTan m F := ⟨fun hE => hE.of_cong h.symm, fun hF => hF.of_cong h⟩

/-- Tan contains every rank-one tensor and is closed under the diagonal shift: the term
`u⊗v⊗w` is absorbed by `a := a + u`. -/
theorem tan_absorbs_diagonal (m : Int) (u a : α → Int) (v b : β → Int) (w c : γ → Int) :
    Tan m (fun i j k => u i * v j * w k + a i * v j * w k + u i * b j * w k + u i * v j * c k) :=
  ⟨u, v, w, fun i => u i + a i, b, c, fun i j k => MEq.of_eq (by grind)⟩

end Delta2SegreTangent
