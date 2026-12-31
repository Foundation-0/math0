import D4OrbitSchur.QuotientLP
import D4OrbitSchur.Reynolds

/-!
# Linear programs on orbit variables

For a permutation action the invariant program is literally a program in one variable per orbit
(`64 → 10` on the board). The last theorem connects this with the quotient-potential certificates
of `Foundation-0/quotient-lp-bounds`: averaging a feasible potential over a symmetry group of the
transition graph yields a potential on the orbit quotient that satisfies the hypotheses of the
quotient homomorphism theorem there, with the same weighted objective.
-/

namespace D4OrbitSchur

open Matrix MulAction

/-- A matrix representation as a linear action on column vectors. -/
noncomputable def matAction {G n : Type*} [Group G] [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n ℝ) : Representation ℝ G (n → ℝ) :=
  (Matrix.toLinAlgEquiv' : Matrix n n ℝ ≃ₐ[ℝ] _).toAlgHom.toRingHom.toMonoidHom.comp ρ

theorem matAction_apply {G n : Type*} [Group G] [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n ℝ) (g : G) (x : n → ℝ) : matAction ρ g x = ρ g *ᵥ x := rfl

section OrbitVariables

variable {G X O k : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X] [MulAction G X]
  [Fintype O] [DecidableEq O] {π : X → O}

/-- **Exact orbit reduction of an invariant LP.** The program `{A x ≤ b}, c ⬝ᵥ x` over `X` and the
program `{(A Q) y ≤ b}, (Qᵀ c) ⬝ᵥ y` over the orbits have the same set of attainable values, and
`y ↦ Q y` maps feasible points to feasible points of equal value. -/
theorem lp_orbit_reduction (hπ : IsOrbitMap G π) (A : Matrix k X ℝ) (b : k → ℝ) (c : X → ℝ)
    (hP : ∀ g : G, matAction (permRep ℝ X) g '' polyhedron A b = polyhedron A b)
    (hc : ∀ (g : G) x, c ⬝ᵥ matAction (permRep ℝ X) g x = c ⬝ᵥ x) :
    (c ⬝ᵥ ·) '' polyhedron A b =
      (((orbitMat ℝ π)ᵀ *ᵥ c) ⬝ᵥ ·) '' polyhedron (A * orbitMat ℝ π) b ∧
    ∀ y ∈ polyhedron (A * orbitMat ℝ π) b, orbitMat ℝ π *ᵥ y ∈ polyhedron A b ∧
      c ⬝ᵥ (orbitMat ℝ π *ᵥ y) = ((orbitMat ℝ π)ᵀ *ᵥ c) ⬝ᵥ y := by
  have hval : ∀ y : O → ℝ, c ⬝ᵥ (orbitMat ℝ π *ᵥ y) = ((orbitMat ℝ π)ᵀ *ᵥ c) ⬝ᵥ y := fun y => by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hfeas : ∀ y ∈ polyhedron (A * orbitMat ℝ π) b, orbitMat ℝ π *ᵥ y ∈ polyhedron A b :=
    fun y hy => by
      change A *ᵥ (orbitMat ℝ π *ᵥ y) ≤ b
      rw [Matrix.mulVec_mulVec]
      exact hy
  refine ⟨Set.Subset.antisymm ?_ ?_, fun y hy => ⟨hfeas y hy, hval y⟩⟩
  · rw [lp_values_eq (matAction (permRep ℝ X)) A b c hP hc]
    rintro _ ⟨x, ⟨hx, hinv⟩, rfl⟩
    have hx2 : orbitMat ℝ π *ᵥ (orbitAvg ℝ π *ᵥ x) = x := by
      have := orbitMat_mul_orbitAvg_of_invariant ℝ hπ (Matrix.of fun i (_ : Unit) => x i)
        fun g => by
          ext i u
          exact congrFun (hinv g) i
      funext i
      exact congrFun (congrFun this i) ()
    refine ⟨orbitAvg ℝ π *ᵥ x, ?_, ?_⟩
    · change (A * orbitMat ℝ π) *ᵥ (orbitAvg ℝ π *ᵥ x) ≤ b
      rw [← Matrix.mulVec_mulVec, hx2]
      exact hx
    · change ((orbitMat ℝ π)ᵀ *ᵥ c) ⬝ᵥ (orbitAvg ℝ π *ᵥ x) = c ⬝ᵥ x
      rw [← hval, hx2]
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hfeas y hy, hval y⟩

end OrbitVariables

/-- **Board LP, `64 → 10` variables.** -/
theorem board_lp_reduction {k : Type*} (A : Matrix k Grid ℝ) (b : k → ℝ) (c : Grid → ℝ)
    (hP : ∀ g : D4, matAction (permRep ℝ Grid) g '' polyhedron A b = polyhedron A b)
    (hc : ∀ (g : D4) x, c ⬝ᵥ matAction (permRep ℝ Grid) g x = c ⬝ᵥ x) :
    (c ⬝ᵥ ·) '' polyhedron A b =
      (((orbitMat ℝ orbitIdx)ᵀ *ᵥ c) ⬝ᵥ ·) '' polyhedron (A * orbitMat ℝ orbitIdx) b :=
  (lp_orbit_reduction isOrbitMap_orbitIdx A b c hP hc).1

/-- **Bridge to quotient-potential certificates.** Let `G` preserve the edges `E`, costs `w`, goal
set and weights `μ`. Every feasible potential `h` averages to a potential `q` on the orbit
quotient that is nonnegative, vanishes on goals, is 1-Lipschitz along every concrete edge, and has
the same weighted objective. -/
theorem lipschitz_orbit_bridge {G X O : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {π : X → O} (hπ : IsOrbitMap G π) (E : X → X → Prop) (w : X → X → ℝ) (goal : Set X) (μ : X → ℝ)
    (hE : ∀ (g : G) u v, E u v → E (g • u) (g • v)) (hw : ∀ (g : G) u v, w (g • u) (g • v) = w u v)
    (hgoal : ∀ (g : G), ∀ u ∈ goal, g • u ∈ goal) (hμ : ∀ (g : G) u, μ (g • u) = μ u)
    {h : X → ℝ} (h0 : ∀ u, 0 ≤ h u) (hz : ∀ u ∈ goal, h u = 0)
    (hL : ∀ u v, E u v → h u - h v ≤ w u v) :
    ∃ q : O → ℝ, (∀ o, 0 ≤ q o) ∧ (∀ u ∈ goal, q (π u) = 0) ∧
      (∀ u v, E u v → q (π u) - q (π v) ≤ w u v) ∧
      ∑ u, μ u * q (π u) = ∑ u, μ u * h u := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  let q : O → ℝ := fun o => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, h (g • Function.surjInv hπ.surj o)
  have hq : ∀ u, q (π u) = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, h (g • u) := fun u => by
    obtain ⟨t, ht⟩ := (hπ.eq_iff _ _).1 (Function.surjInv_eq hπ.surj (π u))
    simp only [q]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun g => ?_
    rw [← ht, Equiv.coe_mulRight, mul_smul]
  refine ⟨q, fun o => mul_nonneg (inv_nonneg.2 hG.le) (Finset.sum_nonneg fun g _ => h0 _), ?_, ?_, ?_⟩
  · intro u hu
    rw [hq, Finset.sum_eq_zero fun g _ => hz _ (hgoal g u hu), mul_zero]
  · intro u v huv
    rw [hq, hq, ← mul_sub, ← Finset.sum_sub_distrib, inv_mul_le_iff₀ hG]
    calc ∑ g : G, (h (g • u) - h (g • v)) ≤ ∑ _g : G, w u v :=
          Finset.sum_le_sum fun g _ => (hL _ _ (hE g u v huv)).trans_eq (hw g u v)
      _ = Fintype.card G * w u v := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have hswap : ∀ g : G, ∑ u, μ u * h (g • u) = ∑ u, μ u * h u := fun g =>
      Fintype.sum_equiv (MulAction.toPerm g) _ _ fun u => by rw [MulAction.toPerm_apply, hμ]
    calc ∑ u, μ u * q (π u) = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ u, μ u * h (g • u) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hq, ← Finset.mul_sum]
          ring
      _ = _ := by
          simp only [hswap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hG.ne', one_mul]

end D4OrbitSchur
