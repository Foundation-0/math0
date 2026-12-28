/-
  Strassen's commutator obstruction for 3×3×3 tensors.

  For E with mode-3 slices T₀, T₁, T₂ put  K(E) = T₁·adj(T₀)·T₂ − T₂·adj(T₀)·T₁.
  If Tₖ = A·Nₖ·B with N₁·adj(N₀)·N₂ = N₂·adj(N₀)·N₁ then K(E) = 0. Each of the five residue
  families admits such a factorisation, so K vanishes modulo p on the whole Delta = 3 locus.
-/
import Delta3Lifting.Mat
import Delta3Lifting.Families

namespace Delta3Lifting

abbrev T3 := Ten (Fin 3) (Fin 3) (Fin 3)
abbrev V3 := Fin 3 → Int

open Mat

/-- the mode-3 slice `(E i j k)_{i,j}` -/
def slice (E : T3) (k : Fin 3) : Mat :=
  ⟨E 0 0 k, E 0 1 k, E 0 2 k, E 1 0 k, E 1 1 k, E 1 2 k, E 2 0 k, E 2 1 k, E 2 2 k⟩

/-- Strassen's commutator -/
def strassenK (E : T3) : Mat :=
  Mat.sub (slice E 1 * adj (slice E 0) * slice E 2) (slice E 2 * adj (slice E 0) * slice E 1)

def zeroM : Mat := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- **Factorisation lemma.** -/
theorem strassenK_factor (E : T3) (A B N₀ N₁ N₂ : Mat)
    (h₀ : slice E 0 = A * N₀ * B) (h₁ : slice E 1 = A * N₁ * B) (h₂ : slice E 2 = A * N₂ * B)
    (hc : N₁ * adj N₀ * N₂ = N₂ * adj N₀ * N₁) : strassenK E = zeroM := by
  unfold strassenK
  rw [h₀, h₁, h₂]
  simp only [adj_mul, mul_assoc, mul_adj_mul, adj_mul_mul, mul_smul, smul_mul]
  have e : A * (N₁ * (adj N₀ * (N₂ * B))) = A * (N₂ * (adj N₀ * (N₁ * B))) := by
    calc A * (N₁ * (adj N₀ * (N₂ * B))) = A * ((N₁ * adj N₀ * N₂) * B) := by
          simp only [mul_assoc]
      _ = A * ((N₂ * adj N₀ * N₁) * B) := by rw [hc]
      _ = A * (N₂ * (adj N₀ * (N₁ * B))) := by simp only [mul_assoc]
  rw [e, sub_smul, sub_smul, sub_self]
  simp only [smul, zeroM, Int.mul_zero]

/-- matrix with the given column vectors -/
def cols (a b c : V3) : Mat := ⟨a 0, b 0, c 0, a 1, b 1, c 1, a 2, b 2, c 2⟩
/-- matrix with the given row vectors -/
def rows (a b c : V3) : Mat := ⟨a 0, a 1, a 2, b 0, b 1, b 2, c 0, c 1, c 2⟩

theorem strassenK_sigma3 (u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ : V3) :
    strassenK (fun i j k => u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k + u₃ i * v₃ j * w₃ k)
      = zeroM := by
  let N : Fin 3 → Mat := fun k => ⟨w₁ k, 0, 0, 0, w₂ k, 0, 0, 0, w₃ k⟩
  apply strassenK_factor _ (cols u₁ u₂ u₃) (rows v₁ v₂ v₃) (N 0) (N 1) (N 2)
  all_goals simp only [slice, cols, rows, N, mul_def, Mat.mul, adj, Mat.mk.injEq]
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem strassenK_tanP1 (u v w a b c d e f : V3) :
    strassenK (fun i j k => a i * v j * w k + u i * b j * w k + u i * v j * c k +
      d i * e j * f k) = zeroM := by
  let N : Fin 3 → Mat := fun k => ⟨w k, c k, 0, 0, w k, 0, 0, 0, f k⟩
  apply strassenK_factor _ (cols u a d) (rows b v e) (N 0) (N 1) (N 2)
  all_goals simp only [slice, cols, rows, N, mul_def, Mat.mul, adj, Mat.mk.injEq]
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem strassenK_cfam3 (u a₁ a₂ v b₁ b₂ z w₁ w₂ : V3) :
    strassenK (fun i j k => u i * v j * z k + a₁ i * v j * w₁ k + a₂ i * v j * w₂ k +
      u i * b₁ j * w₁ k + u i * b₂ j * w₂ k) = zeroM := by
  let N : Fin 3 → Mat := fun k => ⟨z k, w₁ k, w₂ k, w₁ k, 0, 0, w₂ k, 0, 0⟩
  apply strassenK_factor _ (cols u a₁ a₂) (rows v b₁ b₂) (N 0) (N 1) (N 2)
  all_goals simp only [slice, cols, rows, N, mul_def, Mat.mul, adj, Mat.mk.injEq]
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem strassenK_cfam1 (z w₁ w₂ u a₁ a₂ v b₁ b₂ : V3) :
    strassenK (fun i j k => z i * u j * v k + w₁ i * a₁ j * v k + w₂ i * a₂ j * v k +
      w₁ i * u j * b₁ k + w₂ i * u j * b₂ k) = zeroM := by
  let N : Fin 3 → Mat := fun k => ⟨v k, 0, 0, b₁ k, v k, 0, b₂ k, 0, v k⟩
  apply strassenK_factor _ (cols z w₁ w₂) (rows u a₁ a₂) (N 0) (N 1) (N 2)
  all_goals simp only [slice, cols, rows, N, mul_def, Mat.mul, adj, Mat.mk.injEq]
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem strassenK_cfam2 (u a₁ a₂ z w₁ w₂ v b₁ b₂ : V3) :
    strassenK (fun i j k => u i * z j * v k + a₁ i * w₁ j * v k + a₂ i * w₂ j * v k +
      u i * w₁ j * b₁ k + u i * w₂ j * b₂ k) = zeroM := by
  let N : Fin 3 → Mat := fun k => ⟨v k, b₁ k, b₂ k, 0, v k, 0, 0, 0, v k⟩
  apply strassenK_factor _ (cols u a₁ a₂) (rows z w₁ w₂) (N 0) (N 1) (N 2)
  all_goals simp only [slice, cols, rows, N, mul_def, Mat.mul, adj, Mat.mk.injEq]
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- K is a polynomial map, so it respects congruence modulo m -/
theorem strassenK_cong {m : Int} {E F : T3} (h : Cong m E F) :
    Mat.Cong m (strassenK E) (strassenK F) := by
  have hs : ∀ k, Mat.Cong m (slice E k) (slice F k) := fun k =>
    ⟨h 0 0 k, h 0 1 k, h 0 2 k, h 1 0 k, h 1 1 k, h 1 2 k, h 2 0 k, h 2 1 k, h 2 2 k⟩
  exact Mat.Cong.sub (Mat.Cong.mul (Mat.Cong.mul (hs 1) (hs 0).adj) (hs 2))
    (Mat.Cong.mul (Mat.Cong.mul (hs 2) (hs 0).adj) (hs 1))

theorem strassenK_cong_zero {m : Int} {E F : T3} (h : Cong m E F) (hF : strassenK F = zeroM) :
    Mat.Cong m (strassenK E) zeroM := hF ▸ strassenK_cong h

/-- **Soundness of the obstruction on the locus L3**: K(E) ≡ 0 (mod m). -/
theorem strassenK_L3 {m : Int} {E : T3} (h : L3 m E) : Mat.Cong m (strassenK E) zeroM := by
  rcases h with ⟨u₁, v₁, w₁, u₂, v₂, w₂, u₃, v₃, w₃, hc⟩ | ⟨u, v, w, a, b, c, d, e, f, hc⟩ |
    ⟨z, w₁, w₂, u, a₁, a₂, v, b₁, b₂, hc⟩ | ⟨u, a₁, a₂, z, w₁, w₂, v, b₁, b₂, hc⟩ |
    ⟨u, a₁, a₂, v, b₁, b₂, z, w₁, w₂, hc⟩
  · exact strassenK_cong_zero hc (strassenK_sigma3 ..)
  · exact strassenK_cong_zero hc (strassenK_tanP1 ..)
  · exact strassenK_cong_zero hc (strassenK_cfam1 ..)
  · exact strassenK_cong_zero hc (strassenK_cfam2 ..)
  · exact strassenK_cong_zero hc (strassenK_cfam3 ..)

end Delta3Lifting
