/-
  The p = 2 case stated natively over F₂ = Bool (xor, and) for tensors with arbitrary index
  types: x₁ + x₂ ≡ 2·E (mod 4) is solvable by integer rank-one tensors iff E ∈ sigma_2 ∪ Tan.
-/
import Delta2SegreTangent.Main

namespace Delta2SegreTangent

variable {α β γ : Type}

/-- 0/1 lift of a bit -/
def b2i (x : Bool) : Int := if x then 1 else 0

/-- parity bit of an integer -/
def par (x : Int) : Bool := decide (x % 2 = 1)

@[simp] theorem b2i_false : b2i false = 0 := rfl
@[simp] theorem b2i_true : b2i true = 1 := rfl

theorem par_b2i (x : Bool) : par (b2i x) = x := by
  cases x <;> decide

theorem par_mul (x y : Int) : par (x * y) = (par x && par y) := by
  unfold par
  rw [Int.mul_emod]
  rcases Int.emod_two_eq x with hx | hx <;> rcases Int.emod_two_eq y with hy | hy <;>
    simp [hx, hy]

theorem par_add (x y : Int) : par (x + y) = (par x ^^ par y) := by
  unfold par
  rw [Int.add_emod]
  rcases Int.emod_two_eq x with hx | hx <;> rcases Int.emod_two_eq y with hy | hy <;>
    simp [hx, hy]

theorem meq2_iff_par (x y : Int) : MEq 2 x y ↔ par x = par y := by
  unfold MEq par
  rcases Int.emod_two_eq x with hx | hx <;> rcases Int.emod_two_eq y with hy | hy <;>
    simp [hx, hy] <;> omega

theorem b2i_and (x y : Bool) : b2i (x && y) = b2i x * b2i y := by
  cases x <;> cases y <;> decide

/-- F₂ secant set: sum of two Boolean rank-one tensors (xor of ands) -/
def Sigma2B (E : α → β → γ → Bool) : Prop :=
  ∃ (u₁ : α → Bool) (v₁ : β → Bool) (w₁ : γ → Bool) (u₂ : α → Bool) (v₂ : β → Bool)
    (w₂ : γ → Bool), ∀ i j k, E i j k = ((u₁ i && v₁ j && w₁ k) ^^ (u₂ i && v₂ j && w₂ k))

/-- F₂ tangent set of the Segre variety -/
def TanB (E : α → β → γ → Bool) : Prop :=
  ∃ (u : α → Bool) (v : β → Bool) (w : γ → Bool) (a : α → Bool) (b : β → Bool) (c : γ → Bool),
    ∀ i j k, E i j k = ((a i && v j && w k) ^^ (u i && b j && w k) ^^ (u i && v j && c k))

/-- Delta = 2 mod-4 reachability of a Boolean tensor E -/
def Reach4 (E : α → β → γ → Bool) : Prop :=
  ∃ (u₁ : α → Int) (v₁ : β → Int) (w₁ : γ → Int) (u₂ : α → Int) (v₂ : β → Int) (w₂ : γ → Int),
    ∀ i j k, (u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k - 2 * b2i (E i j k)) % 4 = 0

/-- the integer lift of a Boolean tensor -/
def liftB (E : α → β → γ → Bool) : Ten α β γ := fun i j k => b2i (E i j k)

theorem reach4_iff (E : α → β → γ → Bool) : Reach4 E ↔ Reach 2 (liftB E) := by
  unfold Reach4 Reach liftB
  have h4 : ∀ x : Int, x % 4 = 0 ↔ (2 : Int) * 2 ∣ x := fun x => by
    rw [Int.dvd_iff_emod_eq_zero]; rfl
  simp only [h4]

theorem sigma2B_iff (E : α → β → γ → Bool) : Sigma2B E ↔ Sigma2 2 (liftB E) := by
  constructor
  · intro ⟨u₁, v₁, w₁, u₂, v₂, w₂, h⟩
    refine ⟨fun i => b2i (u₁ i), fun j => b2i (v₁ j), fun k => b2i (w₁ k), fun i => b2i (u₂ i),
      fun j => b2i (v₂ j), fun k => b2i (w₂ k), fun i j k => ?_⟩
    rw [meq2_iff_par]
    simp only [liftB, par_b2i, par_add, par_mul, h i j k]
  · intro ⟨u₁, v₁, w₁, u₂, v₂, w₂, h⟩
    refine ⟨fun i => par (u₁ i), fun j => par (v₁ j), fun k => par (w₁ k), fun i => par (u₂ i),
      fun j => par (v₂ j), fun k => par (w₂ k), fun i j k => ?_⟩
    have := (meq2_iff_par _ _).1 (h i j k)
    simp only [liftB, par_b2i, par_add, par_mul] at this
    exact this

theorem tanB_iff (E : α → β → γ → Bool) : TanB E ↔ Tan 2 (liftB E) := by
  constructor
  · intro ⟨u, v, w, a, b, c, h⟩
    refine ⟨fun i => b2i (u i), fun j => b2i (v j), fun k => b2i (w k), fun i => b2i (a i),
      fun j => b2i (b j), fun k => b2i (c k), fun i j k => ?_⟩
    rw [meq2_iff_par]
    simp only [liftB, par_b2i, par_add, par_mul, h i j k]
  · intro ⟨u, v, w, a, b, c, h⟩
    refine ⟨fun i => par (u i), fun j => par (v j), fun k => par (w k), fun i => par (a i),
      fun j => par (b j), fun k => par (c k), fun i j k => ?_⟩
    have := (meq2_iff_par _ _).1 (h i j k)
    simp only [liftB, par_b2i, par_add, par_mul] at this
    exact this

theorem prime_two : NatPrime 2 := by
  refine ⟨by decide, fun m hm => ?_⟩
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hm
  have : m ≠ 0 := by
    rintro rfl
    exact absurd (Nat.eq_zero_of_zero_dvd hm) (by decide)
  omega

/-- **Mod-4 theorem over F₂ (any dimensions).** A Boolean tensor E satisfies
`x₁ + x₂ ≡ 2·E (mod 4)` for two integer rank-one tensors iff `E ∈ sigma_2 ∪ Tan` over F₂. -/
theorem delta2_mod4_iff_secant_or_tangent (E : α → β → γ → Bool) :
    Reach4 E ↔ Sigma2B E ∨ TanB E := by
  rw [reach4_iff, sigma2B_iff, tanB_iff]
  exact delta2_mod_p2_iff_secant_or_tangent prime_two (liftB E)

/-- The same statement with the exact integer equation `x₁ + x₂ = 2·E_Z`, `E_Z ≡ E (mod 2)`. -/
theorem delta2_exact_iff (E : α → β → γ → Bool) :
    (∃ (u₁ : α → Int) (v₁ : β → Int) (w₁ : γ → Int) (u₂ : α → Int) (v₂ : β → Int)
      (w₂ : γ → Int) (EZ : Ten α β γ), ∀ i j k,
        u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k = 2 * EZ i j k ∧ par (EZ i j k) = E i j k) ↔
      Sigma2B E ∨ TanB E := by
  rw [← delta2_mod4_iff_secant_or_tangent]
  constructor
  · intro ⟨u₁, v₁, w₁, u₂, v₂, w₂, EZ, h⟩
    refine ⟨u₁, v₁, w₁, u₂, v₂, w₂, fun i j k => ?_⟩
    obtain ⟨h1, h2⟩ := h i j k
    have h3 := (meq2_iff_par (EZ i j k) (b2i (E i j k))).2 (by rw [h2, par_b2i])
    obtain ⟨d, hd⟩ := h3
    rw [h1]
    omega
  · intro ⟨u₁, v₁, w₁, u₂, v₂, w₂, h⟩
    refine ⟨u₁, v₁, w₁, u₂, v₂, w₂,
      fun i j k => (u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k) / 2, fun i j k => ?_⟩
    have hk := h i j k
    show u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k =
        2 * ((u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k) / 2) ∧
      par ((u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k) / 2) = E i j k
    generalize u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k = x at hk ⊢
    unfold par
    generalize E i j k = e at hk ⊢
    cases e
    · simp only [b2i_false] at hk
      refine ⟨by omega, ?_⟩
      simp only [decide_eq_false_iff_not]
      omega
    · simp only [b2i_true] at hk
      refine ⟨by omega, ?_⟩
      simp only [decide_eq_true_eq]
      omega

end Delta2SegreTangent
