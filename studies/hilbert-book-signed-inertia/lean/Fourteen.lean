import StarPick

namespace HilbertBook
noncomputable section

def pyCorr (x : Fin 2 → ℝ) : Fin 14 → ℝ :=
  let a := -x 0
  let b := -x 1
  let u := (4*a+3*b)/5
  let v := (3*a+4*b)/5
  ![a,a,b,b,u,u,v,v,0,0,0,0,0,0]

theorem fourteen (x y : Fin 2 → ℝ) :
    schur (∑ i, x i * y i) (pyCorr x) (pyCorr y) = -(∑ i, x i * y i) / 25 := by
  simp [schur, pyCorr, Fin.sum_univ_succ]
  ring

theorem pick_fourteen (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∃ y : ℝ → Fin 2 → ℝ,
      (∀ u, regular [d,e] u → ∀ i, 0 ≤ y u i) ∧
      ∀ u v, regular [d,e] u → regular [d,e] v →
        schur (∑ i, y u i * y v i) (pyCorr (y u)) (pyCorr (y v)) =
          (1 - invProd [d,e] u * invProd [d,e] v) / (u+v) := by
  obtain ⟨f,hf,hk⟩ := inverse_features [d,e] (by simp [hd,he])
  refine ⟨fun u i => 5 * f u i, fun u hu i => mul_nonneg (by norm_num) (hf u hu i), ?_⟩
  intro u v hu hv
  rw [fourteen, hk u v hu hv]
  simp only [List.length_cons, List.length_nil, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty]
  ring

/-- Classification in the two-axis, one exchanged pair ansatz. -/
theorem py_unique {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x^2+y^2=1) (hc : (x+y+1)^2 = 12*x*y) :
    (x = 3/5 ∧ y = 4/5) ∨ (x = 4/5 ∧ y = 3/5) := by
  have h : (x+y+1) * (5*(x+y)-7) = 0 := by linarith
  have he := (mul_eq_zero.mp h).resolve_left (by linarith)
  have eq : (5*x-3)*(5*x-4) = 0 := by nlinarith [congrArg (fun a : ℝ => a^2) he]
  rcases mul_eq_zero.mp eq with h'|h' <;> [left; right] <;> constructor <;> linarith

#print axioms pick_fourteen
#print axioms py_unique
end
end HilbertBook
