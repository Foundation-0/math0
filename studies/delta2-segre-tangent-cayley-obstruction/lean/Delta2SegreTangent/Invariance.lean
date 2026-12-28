/-
  Mode-wise linear maps act on tensors with finite index sets. sigma_2 and Tan (hence their
  union) are closed under every triple of linear maps; with left inverses this gives
  GL(a) × GL(b) × GL(c) invariance and the core reduction: a tensor and any of its Tucker
  cores lie in sigma_2 ∪ Tan together.
-/
import Delta2SegreTangent.Defs

namespace Delta2SegreTangent

/-- sum over `Fin n` -/
def fsum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => fsum n (fun i => f i.castSucc) + f (Fin.last n)

theorem fsum_congr (n : Nat) {f g : Fin n → Int} (h : ∀ i, f i = g i) : fsum n f = fsum n g := by
  have : f = g := funext h
  rw [this]

theorem fsum_add (n : Nat) (f g : Fin n → Int) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum]; rw [ih]; grind

theorem fsum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    fsum n (fun i => f i * c) = fsum n f * c := by
  induction n with
  | zero => simp [fsum]
  | succ n ih => simp only [fsum]; rw [ih]; grind

theorem fsum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => simp [fsum]
  | succ n ih => simp only [fsum]; rw [ih]; grind

theorem fsum_zero (n : Nat) : fsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum]; rw [ih]; rfl

theorem fsum_meq (n : Nat) (m : Int) {f g : Fin n → Int} (h : ∀ i, MEq m (f i) (g i)) :
    MEq m (fsum n f) (fsum n g) := by
  induction n with
  | zero => exact MEq.refl _ _
  | succ n ih => exact (ih (fun i => h i.castSucc)).add (h (Fin.last n))

theorem fsum_comm (n k : Nat) (f : Fin n → Fin k → Int) :
    fsum n (fun i => fsum k (fun j => f i j)) = fsum k (fun j => fsum n (fun i => f i j)) := by
  induction n with
  | zero => simp only [fsum]; rw [fsum_zero]
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i j => f i.castSucc j), ← fsum_add]

/-- Kronecker delta on `Fin n` -/
def idm {n : Nat} (i j : Fin n) : Int := if i.val = j.val then 1 else 0

theorem fsum_delta (n : Nat) (f : Fin n → Int) (i₀ : Fin n) :
    fsum n (fun i => idm i₀ i * f i) = f i₀ := by
  induction n with
  | zero => exact i₀.elim0
  | succ n ih =>
    simp only [fsum]
    by_cases hl : i₀.val = n
    · have h1 : ∀ i : Fin n, idm i₀ i.castSucc * f i.castSucc = 0 := fun i => by
        have : i₀.val ≠ i.val := by have := i.isLt; omega
        simp [idm, this]
      rw [fsum_congr n h1, fsum_zero]
      have h2 : i₀ = Fin.last n := Fin.ext (by simp [hl])
      subst h2
      simp [idm]
    · have hlt : i₀.val < n := by have := i₀.isLt; omega
      let j : Fin n := ⟨i₀.val, hlt⟩
      have h1 : ∀ i : Fin n, idm i₀ i.castSucc * f i.castSucc = idm j i * f i.castSucc :=
        fun i => by simp [idm, j]
      rw [fsum_congr n h1, ih (fun i => f i.castSucc) j]
      have h3 : idm i₀ (Fin.last n) = 0 := by simp [idm]; omega
      rw [h3, Int.zero_mul, Int.add_zero]
      congr 1

/-- matrix times vector -/
def matv {n k : Nat} (A : Fin k → Fin n → Int) (u : Fin n → Int) : Fin k → Int :=
  fun i' => fsum n (fun i => A i' i * u i)

/-- matrix product -/
def matmul {n k l : Nat} (A : Fin l → Fin k → Int) (B : Fin k → Fin n → Int) :
    Fin l → Fin n → Int := fun x z => fsum k (fun y => A x y * B y z)

section modes
variable {α β γ : Type}

/-- mode-1 action -/
def act1 {n k : Nat} (A : Fin k → Fin n → Int) (E : Ten (Fin n) β γ) : Ten (Fin k) β γ :=
  fun i' j l => fsum n (fun i => A i' i * E i j l)
/-- mode-2 action -/
def act2 {n k : Nat} (B : Fin k → Fin n → Int) (E : Ten α (Fin n) γ) : Ten α (Fin k) γ :=
  fun i j' l => fsum n (fun j => B j' j * E i j l)
/-- mode-3 action -/
def act3 {n k : Nat} (C : Fin k → Fin n → Int) (E : Ten α β (Fin n)) : Ten α β (Fin k) :=
  fun i j l' => fsum n (fun l => C l' l * E i j l)

theorem act1_cong {n k : Nat} (A : Fin k → Fin n → Int) {m : Int} {E F : Ten (Fin n) β γ}
    (h : Cong m E F) : Cong m (act1 A E) (act1 A F) :=
  fun _ j l => fsum_meq n m (fun i => MEq.mul_left _ (h i j l))
theorem act2_cong {n k : Nat} (B : Fin k → Fin n → Int) {m : Int} {E F : Ten α (Fin n) γ}
    (h : Cong m E F) : Cong m (act2 B E) (act2 B F) :=
  fun i _ l => fsum_meq n m (fun j => MEq.mul_left _ (h i j l))
theorem act3_cong {n k : Nat} (C : Fin k → Fin n → Int) {m : Int} {E F : Ten α β (Fin n)}
    (h : Cong m E F) : Cong m (act3 C E) (act3 C F) :=
  fun i j _ => fsum_meq n m (fun l => MEq.mul_left _ (h i j l))

/-- the generic three-term form covering both sigma_2 (third term zero) and Tan -/
def form3 (x₁ : α → Int) (y₁ : β → Int) (z₁ : γ → Int) (x₂ : α → Int) (y₂ : β → Int)
    (z₂ : γ → Int) (x₃ : α → Int) (y₃ : β → Int) (z₃ : γ → Int) : Ten α β γ :=
  fun i j k => x₁ i * y₁ j * z₁ k + x₂ i * y₂ j * z₂ k + x₃ i * y₃ j * z₃ k

theorem fsum_three (n : Nat) (f g h : Fin n → Int) :
    fsum n (fun i => f i + g i + h i) = fsum n f + fsum n g + fsum n h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum]; rw [ih]; grind

theorem fsum_cmc (n : Nat) (c d : Int) (f : Fin n → Int) :
    fsum n (fun i => c * f i * d) = c * fsum n f * d := by
  induction n with
  | zero => simp [fsum]
  | succ n ih => simp only [fsum]; rw [ih]; grind

theorem act1_form3 {n k : Nat} (A : Fin k → Fin n → Int) (x₁ : Fin n → Int) (y₁ : β → Int)
    (z₁ : γ → Int) (x₂ : Fin n → Int) (y₂ : β → Int) (z₂ : γ → Int) (x₃ : Fin n → Int)
    (y₃ : β → Int) (z₃ : γ → Int) :
    act1 A (form3 x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃) =
      form3 (matv A x₁) y₁ z₁ (matv A x₂) y₂ z₂ (matv A x₃) y₃ z₃ := by
  funext i' j l
  simp only [act1, form3, matv]
  rw [fsum_congr n (fun i => show A i' i * (x₁ i * y₁ j * z₁ l + x₂ i * y₂ j * z₂ l +
      x₃ i * y₃ j * z₃ l) = 1 * (A i' i * x₁ i) * (y₁ j * z₁ l) +
      1 * (A i' i * x₂ i) * (y₂ j * z₂ l) + 1 * (A i' i * x₃ i) * (y₃ j * z₃ l) by grind)]
  rw [fsum_three, fsum_cmc, fsum_cmc, fsum_cmc]
  grind

theorem act2_form3 {n k : Nat} (B : Fin k → Fin n → Int) (x₁ : α → Int) (y₁ : Fin n → Int)
    (z₁ : γ → Int) (x₂ : α → Int) (y₂ : Fin n → Int) (z₂ : γ → Int) (x₃ : α → Int)
    (y₃ : Fin n → Int) (z₃ : γ → Int) :
    act2 B (form3 x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃) =
      form3 x₁ (matv B y₁) z₁ x₂ (matv B y₂) z₂ x₃ (matv B y₃) z₃ := by
  funext i j' l
  simp only [act2, form3, matv]
  rw [fsum_congr n (fun j => show B j' j * (x₁ i * y₁ j * z₁ l + x₂ i * y₂ j * z₂ l +
      x₃ i * y₃ j * z₃ l) = x₁ i * (B j' j * y₁ j) * z₁ l +
      x₂ i * (B j' j * y₂ j) * z₂ l + x₃ i * (B j' j * y₃ j) * z₃ l by grind)]
  rw [fsum_three, fsum_cmc, fsum_cmc, fsum_cmc]

theorem act3_form3 {n k : Nat} (C : Fin k → Fin n → Int) (x₁ : α → Int) (y₁ : β → Int)
    (z₁ : Fin n → Int) (x₂ : α → Int) (y₂ : β → Int) (z₂ : Fin n → Int) (x₃ : α → Int)
    (y₃ : β → Int) (z₃ : Fin n → Int) :
    act3 C (form3 x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃) =
      form3 x₁ y₁ (matv C z₁) x₂ y₂ (matv C z₂) x₃ y₃ (matv C z₃) := by
  funext i j l'
  simp only [act3, form3, matv]
  rw [fsum_congr n (fun l => show C l' l * (x₁ i * y₁ j * z₁ l + x₂ i * y₂ j * z₂ l +
      x₃ i * y₃ j * z₃ l) = (x₁ i * y₁ j) * (C l' l * z₁ l) * 1 +
      (x₂ i * y₂ j) * (C l' l * z₂ l) * 1 + (x₃ i * y₃ j) * (C l' l * z₃ l) * 1 by grind)]
  rw [fsum_three, fsum_cmc, fsum_cmc, fsum_cmc]
  grind

theorem sigma2_iff_form3 (m : Int) (E : Ten α β γ) :
    Sigma2 m E ↔ ∃ x₁ y₁ z₁ x₂ y₂ z₂, Cong m E (form3 x₁ y₁ z₁ x₂ y₂ z₂ (fun _ => 0)
      (fun _ => 0) (fun _ => 0)) := by
  constructor
  · intro ⟨x₁, y₁, z₁, x₂, y₂, z₂, h⟩
    exact ⟨x₁, y₁, z₁, x₂, y₂, z₂, fun i j k =>
      (h i j k).trans (MEq.of_eq (by simp only [form3]; grind))⟩
  · intro ⟨x₁, y₁, z₁, x₂, y₂, z₂, h⟩
    exact ⟨x₁, y₁, z₁, x₂, y₂, z₂, fun i j k =>
      (h i j k).trans (MEq.of_eq (by simp only [form3]; grind))⟩

theorem tan_iff_form3 (m : Int) (E : Ten α β γ) :
    Tan m E ↔ ∃ u v w a b c, Cong m E (form3 a v w u b w u v c) := by
  constructor
  · intro ⟨u, v, w, a, b, c, h⟩
    exact ⟨u, v, w, a, b, c, fun i j k => (h i j k).trans (MEq.of_eq (by simp only [form3]))⟩
  · intro ⟨u, v, w, a, b, c, h⟩
    exact ⟨u, v, w, a, b, c, fun i j k => (h i j k).trans (MEq.of_eq (by simp only [form3]))⟩

theorem matv_zero {n k : Nat} (A : Fin k → Fin n → Int) : matv A (fun _ => 0) = fun _ => 0 := by
  funext i'; simp only [matv, Int.mul_zero]; exact fsum_zero n

/-- sigma_2 ∪ Tan is closed under mode-1 linear maps -/
theorem secTan_act1 {n k : Nat} (A : Fin k → Fin n → Int) {m : Int} {E : Ten (Fin n) β γ}
    (h : SecTan m E) : SecTan m (act1 A E) := by
  rcases h with h | h
  · obtain ⟨x₁, y₁, z₁, x₂, y₂, z₂, hc⟩ := (sigma2_iff_form3 m E).1 h
    refine Or.inl ((sigma2_iff_form3 m _).2 ⟨matv A x₁, y₁, z₁, matv A x₂, y₂, z₂, ?_⟩)
    have := act1_cong A hc
    rw [act1_form3, matv_zero] at this
    exact this
  · obtain ⟨u, v, w, a, b, c, hc⟩ := (tan_iff_form3 m E).1 h
    refine Or.inr ((tan_iff_form3 m _).2 ⟨matv A u, v, w, matv A a, b, c, ?_⟩)
    have := act1_cong A hc
    rw [act1_form3] at this
    exact this

/-- sigma_2 ∪ Tan is closed under mode-2 linear maps -/
theorem secTan_act2 {n k : Nat} (B : Fin k → Fin n → Int) {m : Int} {E : Ten α (Fin n) γ}
    (h : SecTan m E) : SecTan m (act2 B E) := by
  rcases h with h | h
  · obtain ⟨x₁, y₁, z₁, x₂, y₂, z₂, hc⟩ := (sigma2_iff_form3 m E).1 h
    refine Or.inl ((sigma2_iff_form3 m _).2 ⟨x₁, matv B y₁, z₁, x₂, matv B y₂, z₂, ?_⟩)
    have := act2_cong B hc
    rw [act2_form3] at this
    refine this.trans (fun i j k => MEq.of_eq ?_)
    simp only [form3, matv, Int.mul_zero, fsum_zero]
  · obtain ⟨u, v, w, a, b, c, hc⟩ := (tan_iff_form3 m E).1 h
    refine Or.inr ((tan_iff_form3 m _).2 ⟨u, matv B v, w, a, matv B b, c, ?_⟩)
    have := act2_cong B hc
    rw [act2_form3] at this
    exact this

/-- sigma_2 ∪ Tan is closed under mode-3 linear maps -/
theorem secTan_act3 {n k : Nat} (C : Fin k → Fin n → Int) {m : Int} {E : Ten α β (Fin n)}
    (h : SecTan m E) : SecTan m (act3 C E) := by
  rcases h with h | h
  · obtain ⟨x₁, y₁, z₁, x₂, y₂, z₂, hc⟩ := (sigma2_iff_form3 m E).1 h
    refine Or.inl ((sigma2_iff_form3 m _).2 ⟨x₁, y₁, matv C z₁, x₂, y₂, matv C z₂, ?_⟩)
    have := act3_cong C hc
    rw [act3_form3] at this
    refine this.trans (fun i j k => MEq.of_eq ?_)
    simp only [form3, matv, Int.mul_zero, fsum_zero]
  · obtain ⟨u, v, w, a, b, c, hc⟩ := (tan_iff_form3 m E).1 h
    refine Or.inr ((tan_iff_form3 m _).2 ⟨u, v, matv C w, a, b, matv C c, ?_⟩)
    have := act3_cong C hc
    rw [act3_form3] at this
    exact this

/-- the full action of a triple of linear maps -/
def act {a b c a' b' c' : Nat} (A : Fin a' → Fin a → Int) (B : Fin b' → Fin b → Int)
    (C : Fin c' → Fin c → Int) (E : Ten (Fin a) (Fin b) (Fin c)) : Ten (Fin a') (Fin b') (Fin c') :=
  act1 A (act2 B (act3 C E))

theorem act_cong {a b c a' b' c' : Nat} (A : Fin a' → Fin a → Int) (B : Fin b' → Fin b → Int)
    (C : Fin c' → Fin c → Int) {m : Int} {E F : Ten (Fin a) (Fin b) (Fin c)} (h : Cong m E F) :
    Cong m (act A B C E) (act A B C F) :=
  act1_cong A (act2_cong B (act3_cong C h))

/-- **Closure under all mode-wise linear maps** (in particular under GL(a) × GL(b) × GL(c)). -/
theorem secTan_act {a b c a' b' c' : Nat} (A : Fin a' → Fin a → Int) (B : Fin b' → Fin b → Int)
    (C : Fin c' → Fin c → Int) {m : Int} {E : Ten (Fin a) (Fin b) (Fin c)} (h : SecTan m E) :
    SecTan m (act A B C E) :=
  secTan_act1 A (secTan_act2 B (secTan_act3 C h))

/-- **Core reduction.** If `E ≡ (P,Q,R)·T` and `T ≡ (P',Q',R')·E` modulo m, then E and T lie in
sigma_2 ∪ Tan together. No dimension restriction. -/
theorem secTan_iff_of_core {a b c a' b' c' : Nat} {m : Int} (E : Ten (Fin a) (Fin b) (Fin c))
    (T : Ten (Fin a') (Fin b') (Fin c')) (P : Fin a → Fin a' → Int) (Q : Fin b → Fin b' → Int)
    (R : Fin c → Fin c' → Int) (P' : Fin a' → Fin a → Int) (Q' : Fin b' → Fin b → Int)
    (R' : Fin c' → Fin c → Int) (h₁ : Cong m E (act P Q R T)) (h₂ : Cong m T (act P' Q' R' E)) :
    SecTan m E ↔ SecTan m T :=
  ⟨fun hE => (secTan_act P' Q' R' hE).of_cong h₂, fun hT => (secTan_act P Q R hT).of_cong h₁⟩

/-! ### Composition and GL invariance -/

theorem act1_act1 {n k l : Nat} (A' : Fin l → Fin k → Int) (A : Fin k → Fin n → Int)
    (E : Ten (Fin n) β γ) : act1 A' (act1 A E) = act1 (matmul A' A) E := by
  funext x j r
  simp only [act1, matmul]
  rw [← fsum_congr k (fun y => fsum_mul_left n (A' x y) (fun z => A y z * E z j r))]
  rw [fsum_comm]
  exact fsum_congr n (fun z => by rw [← fsum_mul_right]; exact fsum_congr k (fun y => by grind))

theorem act2_act2 {n k l : Nat} (B' : Fin l → Fin k → Int) (B : Fin k → Fin n → Int)
    (E : Ten α (Fin n) γ) : act2 B' (act2 B E) = act2 (matmul B' B) E := by
  funext i x r
  simp only [act2, matmul]
  rw [← fsum_congr k (fun y => fsum_mul_left n (B' x y) (fun z => B y z * E i z r))]
  rw [fsum_comm]
  exact fsum_congr n (fun z => by rw [← fsum_mul_right]; exact fsum_congr k (fun y => by grind))

theorem act3_act3 {n k l : Nat} (C' : Fin l → Fin k → Int) (C : Fin k → Fin n → Int)
    (E : Ten α β (Fin n)) : act3 C' (act3 C E) = act3 (matmul C' C) E := by
  funext i j x
  simp only [act3, matmul]
  rw [← fsum_congr k (fun y => fsum_mul_left n (C' x y) (fun z => C y z * E i j z))]
  rw [fsum_comm]
  exact fsum_congr n (fun z => by rw [← fsum_mul_right]; exact fsum_congr k (fun y => by grind))

/-- `A'` is a left inverse of `A` modulo m -/
def LeftInv {n k : Nat} (m : Int) (A' : Fin n → Fin k → Int) (A : Fin k → Fin n → Int) : Prop :=
  ∀ x z, MEq m (matmul A' A x z) (idm x z)

theorem act1_leftInv {n k : Nat} {m : Int} {A' : Fin n → Fin k → Int} {A : Fin k → Fin n → Int}
    (hA : LeftInv m A' A) (E : Ten (Fin n) β γ) : Cong m E (act1 A' (act1 A E)) := by
  rw [act1_act1]
  intro x j r
  have := fsum_meq n m (fun z => MEq.mul (hA x z) (MEq.refl m (E z j r)))
  rw [fsum_delta] at this
  exact this.symm

theorem act2_leftInv {n k : Nat} {m : Int} {B' : Fin n → Fin k → Int} {B : Fin k → Fin n → Int}
    (hB : LeftInv m B' B) (E : Ten α (Fin n) γ) : Cong m E (act2 B' (act2 B E)) := by
  rw [act2_act2]
  intro i x r
  have := fsum_meq n m (fun z => MEq.mul (hB x z) (MEq.refl m (E i z r)))
  rw [fsum_delta] at this
  exact this.symm

theorem act3_leftInv {n k : Nat} {m : Int} {C' : Fin n → Fin k → Int} {C : Fin k → Fin n → Int}
    (hC : LeftInv m C' C) (E : Ten α β (Fin n)) : Cong m E (act3 C' (act3 C E)) := by
  rw [act3_act3]
  intro i j x
  have := fsum_meq n m (fun z => MEq.mul (hC x z) (MEq.refl m (E i j z)))
  rw [fsum_delta] at this
  exact this.symm

/-- **GL invariance.** If each of A, B, C has a left inverse modulo m (e.g. A, B, C ∈ GL over
F_p), then `(A,B,C)·E ∈ sigma_2 ∪ Tan ↔ E ∈ sigma_2 ∪ Tan`. -/
theorem secTan_act_iff {a b c a' b' c' : Nat} {m : Int} (A : Fin a' → Fin a → Int)
    (B : Fin b' → Fin b → Int) (C : Fin c' → Fin c → Int) (A' : Fin a → Fin a' → Int)
    (B' : Fin b → Fin b' → Int) (C' : Fin c → Fin c' → Int) (hA : LeftInv m A' A)
    (hB : LeftInv m B' B) (hC : LeftInv m C' C) (E : Ten (Fin a) (Fin b) (Fin c)) :
    SecTan m (act A B C E) ↔ SecTan m E := by
  constructor
  · intro h
    have h1 := secTan_act3 C' (secTan_act2 B' (secTan_act1 A' h))
    refine h1.of_cong ?_
    -- E ≡ C'·(B'·(A'·(A·(B·(C·E))))) : peel the three inverses one mode at a time
    have e1 : Cong m (act2 B (act3 C E)) (act1 A' (act1 A (act2 B (act3 C E)))) :=
      act1_leftInv hA _
    have e2 : Cong m (act3 C E) (act2 B' (act2 B (act3 C E))) := act2_leftInv hB _
    have e3 : Cong m E (act3 C' (act3 C E)) := act3_leftInv hC _
    exact e3.trans (act3_cong C' (e2.trans (act2_cong B' e1)))
  · exact secTan_act A B C

end modes

end Delta2SegreTangent
