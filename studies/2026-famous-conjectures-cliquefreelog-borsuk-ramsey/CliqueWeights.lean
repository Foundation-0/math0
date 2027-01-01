import Mathlib

namespace OAI.CliqueFreeLog
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def mass (w : V → ℝ) (S : Finset V) := ∑ v ∈ S, w v

def links (N : V → Finset V) (w : V → ℝ) (S J : Finset V) :=
  ∑ v ∈ S, w v * mass w (N v ∩ J)

def edges (N : V → Finset V) (w : V → ℝ) := ∑ v, w v * mass w (N v)
def tris (N : V → Finset V) (w : V → ℝ) := ∑ v, w v * links N w (N v) (N v)

structure Good (N : V → Finset V) (w : V → ℝ) (C : ℝ) : Prop where
  symm : ∀ u v, u ∈ N v → v ∈ N u
  pos : ∀ v, 0 < w v
  one : ∀ v, w v ≤ 1
  bound : ∀ x : ℝ, 1 ≤ x → ∀ S J, mass w S ≤ Real.exp x → mass w J ≤ Real.exp x →
    links N w S J ≤ C*x*mass w S + Real.exp (-x)

def loss (N : V → Finset V) (w : V → ℝ) (u : V) (f : V → Finset V) :=
  ∑ v ∈ N u, w v * mass w ((N v ∩ N u).filter fun z => f v ≠ f z)

def badMass (N : V → Finset V) (w : V → ℝ) (x : ℝ) (S : V → Finset V) (u : V) :=
  ∑ v ∈ (N u).filter (fun v => x^10 < mass w (N u ∩ S v)), w v * mass w (N v ∩ N u)

omit [Fintype V] [DecidableEq V] in
theorem mass_nn {w : V → ℝ} (hw : ∀ v, 0 < w v) (S : Finset V) : 0 ≤ mass w S :=
  Finset.sum_nonneg fun v _ => (hw v).le

omit [Fintype V] [DecidableEq V] in
theorem mass_mono {w : V → ℝ} {S J : Finset V} (hw : ∀ v, 0 < w v) (h : S ⊆ J) :
    mass w S ≤ mass w J :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun v _ _ => (hw v).le

omit [Fintype V] in
theorem links_swap {N : V → Finset V} {w : V → ℝ} {C : ℝ}
    (hg : Good N w C) (S J : Finset V) : links N w S J = links N w J S := by
  have he (v : V) (A : Finset V) : N v ∩ A = A.filter (fun z => z ∈ N v) := by
    ext
    simp [and_comm]
  simp only [links, mass, he, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [show a ∈ N b ↔ b ∈ N a from ⟨hg.symm a b,hg.symm b a⟩, mul_comm]

end
end OAI.CliqueFreeLog
