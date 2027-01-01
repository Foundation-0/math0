import Mathlib

namespace OAI.EuclideanRamsey

variable {E : Type} {s : ℕ}

/-- A list of aligned words. Common columns have cost zero, and columns
    consisting of a scaled copy contribute its squared scale. -/
inductive WeightedWord (dist2 : E → E → ℝ) (shape : Fin s → Fin s → ℝ) :
    (Fin s → FreeMonoid E) → ℝ → Prop
  | common (x : FreeMonoid E) : WeightedWord dist2 shape (fun _ => x) 0
  | copy (f : Fin s → E) (t : ℝ) (h : ∀ i j, dist2 (f i) (f j) = t * shape i j) :
    WeightedWord dist2 shape (fun i => FreeMonoid.of (f i)) t
  | mul {f g} {t u} (hf : WeightedWord dist2 shape f t) (hg : WeightedWord dist2 shape g u) :
    WeightedWord dist2 shape (fun i => f i * g i) (t+u)

/-- Words in the free group allow cancellation of common factors. -/
inductive WeightedPath (dist2 : E → E → ℝ) (shape : Fin s → Fin s → ℝ) :
    (Fin s → FreeGroup E) → ℝ → Prop
  | common (x : FreeGroup E) : WeightedPath dist2 shape (fun _ => x) 0
  | copy (f : Fin s → E) (t : ℝ) (ht : 0 ≤ t)
      (h : ∀ i j, dist2 (f i) (f j) = t * shape i j) :
    WeightedPath dist2 shape (fun i => FreeGroup.of (f i)) t
  | mul {f g} {t u} (hf : WeightedPath dist2 shape f t) (hg : WeightedPath dist2 shape g u) :
    WeightedPath dist2 shape (fun i => f i * g i) (t+u)

/-- The same group endpoint can be realized at every reciprocal squared
    scale up to any prescribed positive length. -/
def Endpoints (dist2 : E → E → ℝ) (shape : Fin s → Fin s → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ w : Fin s → FreeGroup E, ∀ t : ℕ, 1 ≤ t → t ≤ n →
    WeightedPath dist2 shape w (1 / (t : ℝ))

end OAI.EuclideanRamsey
