import Upstream
import OQP6.Counterexample
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Supplementary (uses Mathlib; NOT part of the pure-`Init` development in `../lean`)

`ℂ` satisfies the axioms `OQP6.PDStarRing`, and the pure-`Init` theorem discharges the two `sorry`s
of `FormalConjectures/OpenQuantumProblems/6.lean`, whose statements are repeated verbatim below.
-/

open scoped Matrix

namespace OQP6Bridge

@[reducible] noncomputable def cStar : OQP6.PDStarRing ℂ :=
  { (inferInstance : Lean.Grind.CommRing ℂ) with
    conj := fun a => (starRingEnd ℂ) a
    conj_conj := fun a => Complex.conj_conj a
    conj_add := fun a b => map_add (starRingEnd ℂ) a b
    conj_mul := fun a b => map_mul (starRingEnd ℂ) a b
    one_ne_zero := one_ne_zero
    definite := by
      have key : ∀ l : List ℂ, ∃ r : ℝ, 0 ≤ r ∧
          l.foldr (fun a s => a * (starRingEnd ℂ) a + s) 0 = (r : ℂ) ∧
          (r = 0 → ∀ a ∈ l, a = 0) := by
        intro l
        induction l with
        | nil => exact ⟨0, le_refl _, by simp, by simp⟩
        | cons a l ih =>
          obtain ⟨r, hr, e, h⟩ := ih
          refine ⟨Complex.normSq a + r, add_nonneg (Complex.normSq_nonneg a) hr, ?_, fun h0 => ?_⟩
          · rw [List.foldr_cons, e, Complex.mul_conj]; push_cast; rfl
          · have h1 := Complex.normSq_nonneg a
            have h2 : Complex.normSq a = 0 := by linarith
            have h3 : r = 0 := by linarith
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact Complex.normSq_eq_zero.mp h2
            · exact h h3 b hb
      intro l h
      obtain ⟨r, _, e, k⟩ := key l
      have h' : l.foldr (fun a s => a * (starRingEnd ℂ) a + s) 0 = 0 := h
      exact k (by rw [e] at h'; exact_mod_cast h') }

attribute [local instance] cStar

theorem esum_fin {n : ℕ} (f : Fin n → ℂ) : OQP6.esum f = ∑ i, f i := by
  rw [Fin.sum_univ_def]
  show OQP6.lsum (List.finRange n) f = _
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

variable {d : ℕ}

theorem mul_eq (A B : Matrix (Fin d) (Fin d) ℂ) : OQP6.Mat.mul A B = A * B := by
  ext i k
  rw [Matrix.mul_apply, ← esum_fin]; rfl

theorem ct_eq (A : Matrix (Fin d) (Fin d) ℂ) : OQP6.Mat.ct A = Aᴴ := rfl

theorem one_eq : @Eq (Matrix (Fin d) (Fin d) ℂ) OQP6.Mat.one (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  exact (Matrix.one_apply (α := ℂ) (i := i) (j := j)).symm

theorem tr_eq (A : Matrix (Fin d) (Fin d) ℂ) : OQP6.Mat.tr A = A.trace := esum_fin _

theorem smul_eq (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : OQP6.Mat.smul c A = c • A := rfl

@[reducible] def grp : Group OQP6.G900 where
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc := OQP6.FinGroup.mul_assoc
  one_mul := OQP6.FinGroup.one_mul
  mul_one := OQP6.FinGroup.mul_one
  inv_mul_cancel := OQP6.FinGroup.inv_mul

@[reducible] def fin : Fintype OQP6.G900 :=
  ⟨⟨(OQP6.Enum.elems : List OQP6.G900), Multiset.coe_nodup.mpr OQP6.Enum.nodup⟩,
    fun a => Multiset.mem_coe.mpr (OQP6.Enum.complete a)⟩

theorem card_fin900 : @Fintype.card OQP6.G900 fin = 30 ^ 2 := by
  have h : @Fintype.card OQP6.G900 fin = OQP6.card OQP6.G900 :=
    Multiset.coe_card (OQP6.Enum.elems : List OQP6.G900)
  rw [h, OQP6.card_G900]; norm_num

theorem norm_one_of_mul_conj {a : ℂ} (h : a * (starRingEnd ℂ) a = 1) : ‖a‖ = 1 := by
  rw [Complex.mul_conj'] at h
  have h' : ‖a‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg a, sq_nonneg (‖a‖ - 1)]

theorem mul_conj_of_norm {a : ℂ} (h : ‖a‖ = 1) : a * (starRingEnd ℂ) a = 1 := by
  rw [Complex.mul_conj', h]; norm_num

/-- `i`, `e^{2πi/3}`, `e^{2πi/5}`, `1/10`. -/
noncomputable def roots : OQP6.Roots ℂ where
  i := Complex.I
  w := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  z := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))
  h := 1 / 10
  i_sq := Complex.I_mul_I
  i_norm := mul_conj_of_norm Complex.norm_I
  w_root := by
    have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    refine Eq.trans ?_ h
    ring
  w_norm := mul_conj_of_norm
    ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).norm'_eq_one (by norm_num))
  z_root := by
    have h := (Complex.isPrimitiveRoot_exp 5 (by norm_num)).geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    refine Eq.trans ?_ h
    ring
  z_norm := mul_conj_of_norm
    ((Complex.isPrimitiveRoot_exp 5 (by norm_num)).norm'_eq_one (by norm_num))
  h_inv := by
    show (1 / 10 : ℂ) * 10 = 1
    norm_num

theorem isUnitary_of_mem (V : Matrix.unitaryGroup (Fin d) ℂ) : OQP6.IsUnitary V.1 := by
  exact ⟨((mul_eq _ _).trans (Matrix.mem_unitaryGroup_iff'.mp V.2)).trans one_eq.symm,
    ((mul_eq _ _).trans (Matrix.mem_unitaryGroup_iff.mp V.2)).trans one_eq.symm⟩

/-- The 900 matrices, typed as Mathlib matrices. -/
noncomputable def U900 (g : OQP6.G900) : Matrix (Fin 30) (Fin 30) ℂ := OQP6.U30 roots g

end OQP6Bridge

namespace OpenQuantumProblem6
open OQP6Bridge
attribute [local instance] cStar

/-- Verbatim statement from `FormalConjectures/OpenQuantumProblems/6.lean`. -/
theorem exists_non_monomial_nice_error_basis :
    ∃ (d : ℕ) (_ : 0 < d) (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (U : G → Matrix.unitaryGroup (Fin d) ℂ),
      IsNiceErrorBasis U ∧ ¬ IsMonomialBasis U := by
  obtain ⟨⟨_, huni, htr⟩, hone, hproj⟩ := OQP6.U30_nice roots
  let _ := grp
  let _ := fin
  refine ⟨30, by norm_num, OQP6.G900, grp, fin, inferInstance,
    fun g => ⟨U900 g, ?_⟩, ⟨⟨?_, fun g h => ?_⟩, ?_, fun g h => ?_⟩, ?_⟩
  · exact Matrix.mem_unitaryGroup_iff.mpr ((mul_eq _ _).symm.trans ((huni g).2.trans one_eq))
  · exact card_fin900
  · exact ((congrArg Matrix.trace (mul_eq _ _)).symm.trans ((tr_eq _).symm.trans (htr g h))).trans
      (by split_ifs <;> rfl)
  · exact hone.trans one_eq
  · obtain ⟨w, hw, e⟩ := hproj g h
    exact ⟨w, norm_one_of_mul_conj hw, (mul_eq _ _).symm.trans e⟩
  · rintro ⟨V, hV⟩
    refine OQP6.U30_not_monomial roots ⟨V.1, isUnitary_of_mem V, fun g => ?_⟩
    obtain ⟨σ, c, hc, h⟩ := hV g
    refine ⟨⟨σ, σ.symm, σ.symm_apply_apply, σ.apply_symm_apply⟩, c, hc, fun i j => ?_⟩
    have e : OQP6.Mat.mul (OQP6.Mat.mul V.1 (OQP6.U30 roots g)) (OQP6.Mat.ct V.1) =
        V.1 * U900 g * (V.1)ᴴ :=
      (mul_eq _ _).trans (congrArg (· * (V.1)ᴴ) (mul_eq _ _))
    exact (congrFun (congrFun e i) j).trans (h i j)

/-- Verbatim statement from `FormalConjectures/OpenQuantumProblems/6.lean`. -/
theorem is_every_nice_error_basis_shift_and_multiply :
    ¬ ∀ (d : ℕ), 0 < d →
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
        (U : G → Matrix.unitaryGroup (Fin d) ℂ),
        IsNiceErrorBasis U → IsShiftAndMultiplyBasis U := by
  intro h
  obtain ⟨d, hd, G, _, _, _, U, hN, hM⟩ := exists_non_monomial_nice_error_basis
  exact hM (isMonomialBasis_of_isNiceErrorBasis_of_isShiftAndMultiplyBasis hN (h d hd G U hN))

end OpenQuantumProblem6

#print axioms OpenQuantumProblem6.exists_non_monomial_nice_error_basis
#print axioms OpenQuantumProblem6.is_every_nice_error_basis_shift_and_multiply
