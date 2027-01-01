import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import OAI.Algebra.FormulaHitting.Multiplicity
import OAI.Algebra.FormulaHitting.DimensionBound
import OAI.Algebra.FormulaHitting.SystemOutput
import OAI.Algebra.FormulaHitting.SeriesFaithfulness
import OAI.Algebra.FormulaHitting.JetMatrix

/- uncompiled_source
   openai/math, lean/ComparatorChallenges/FormulaHitting.lean:1-61.
   Model.lean provides the identical definitions at lines 1-53.
   Adapted from openai/math, lean/OAI/Algebra/FormulaHitting/Hitting.lean:16-84.
   Changes include an exact scalar leaf count and the smaller order bound.
   This file imports the supporting modules only, excluding Hitting.lean. -/

namespace OAI

namespace NCHitting

universe u_2

/-- Scalars save one state compared with variables in the acyclic representation. -/
def Formula.scalarLeaves {F : Type*} {n : ℕ} : Formula F n → ℕ
  | .scalar _ => 1
  | .var _ => 0
  | .add f g => f.scalarLeaves + g.scalarLeaves
  | .mul f g => f.scalarLeaves + g.scalarLeaves

theorem Formula.representation_card_add_scalarLeaves {F : Type*} {n : ℕ}
    [CommSemiring F] (f : Formula F n) :
    Fintype.card f.representation.State + f.scalarLeaves = f.size + 1 := by
  induction f with
  | scalar a =>
    change 1 + 1 = 1 + 1
    rfl
  | var i =>
    change 2 + 0 = 1 + 1
    rfl
  | add f g ihf ihg =>
    change Fintype.card (f.representation.State ⊕ g.representation.State) +
      (f.scalarLeaves + g.scalarLeaves) = f.size + g.size + 1 + 1
    rw [Fintype.card_sum]
    omega
  | mul f g ihf ihg =>
    change Fintype.card (f.representation.State ⊕ g.representation.State) +
      (f.scalarLeaves + g.scalarLeaves) = f.size + g.size + 1 + 1
    rw [Fintype.card_sum]
    omega

/-- Pass from the strict multiplicity estimate to an inclusive row bound. -/
theorem order_le_of_state_bound {n s m h : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hm : m ≤ s + 1) (hh : h < (n - 1) * m.choose 2 + m) :
    h ≤ n * s ^ 2 := by
  have hsq : s ≤ s * s := Nat.le_mul_of_pos_right s hs
  have hc : m.choose 2 ≤ s ^ 2 := by
    apply (Nat.choose_le_choose 2 hm).trans
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.pow_two]
    omega
  have hs2 : s ≤ s ^ 2 := by rw [Nat.pow_two]; exact hsq
  have hp := Nat.mul_le_mul_left (n - 1) hc
  have he : (n - 1) * s ^ 2 + s ^ 2 = n * s ^ 2 := by
    calc
      _ = (n - 1 + 1) * s ^ 2 := by rw [Nat.add_mul, Nat.one_mul]
      _ = n * s ^ 2 := by rw [Nat.sub_add_cancel hn]
  omega

noncomputable section

open Matrix PowerSeries

variable {F : Type*} [Field F] [CharZero F]

omit [CharZero F] in
theorem AcyclicRepresentation.contract_identity {n : ℕ}
    (R : AcyclicRepresentation F n) :
    systemScalarOutput R.u R.v R.fundamentalMatrix =
      R.contract R.fundamentalMatrix := by
  simp only [systemScalarOutput, AcyclicRepresentation.contract,
    LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem Formula.order_lt_state_bound {n : ℕ} (f : Formula F n) (hn : 0 < n)
    (hf : f.coeff ≠ 0) :
    f.series.order.toNat <
      (n-1) * (Fintype.card f.representation.State).choose 2 +
        Fintype.card f.representation.State := by
  let R := f.representation
  have hq : AcyclicRepresentation.denominator (F := F) n ≠ 0 := by
    intro hz
    have he := AcyclicRepresentation.denominator_eval_zero_ne (F := F) (n := n)
    exact he (by rw [hz, Polynomial.eval_zero])
  have ho : systemScalarOutput R.u R.v R.fundamentalMatrix = f.series :=
    R.contract_identity.trans f.system_output_eq_series
  have hbound := system_multiplicity n hn
    (AcyclicRepresentation.denominator (F := F) n) R.systemNumerator R.u R.v
    R.fundamentalMatrix (AcyclicRepresentation.denominator_degree (F := F) (n := n))
    hq R.systemNumerator_degree
    (R.fundamentalMatrix_isUnit f.representation_card_pos)
    R.fundamentalMatrix_polynomial_system
    (by rw [ho]; exact f.series_ne_zero hf)
  rwa [ho] at hbound

theorem Formula.series_order_le {n s : ℕ} (f : Formula F n)
    (hn : 0 < n) (hs : 0 < s) (hsize : f.size ≤ s) (hf : f.coeff ≠ 0) :
    f.series.order.toNat ≤ n * s ^ 2 := by
  have hm : Fintype.card f.representation.State ≤ s + 1 := by
    have he := f.representation_card_add_scalarLeaves
    omega
  exact order_le_of_state_bound hn hs hm (f.order_lt_state_bound hn hf)

theorem Formula.hit_single_leaf (f : Formula F 1)
    (hs : f.size ≤ 1) (hf : f.coeff ≠ 0) :
    f.eval (Matrix.scalar (Fin (dimension 1 1)))
      (fun i r q => (generator 1 1 i r q : F)) ≠ 0 := by
  let r : Fin (dimension 1 1) := ⟨0, by decide⟩
  rcases (Formula.size_le_one_iff f).mp hs with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · intro hz
    have ha : a = 0 := by
      have he := congrFun (congrFun hz r) r
      simpa [Formula.eval, Matrix.scalar_apply] using he
    apply hf
    funext w
    simp [Formula.coeff, ha]
  · intro hz
    have he := congrFun (congrFun hz r) r
    simp [Formula.eval, generator_one] at he

end

theorem universal_hitting (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (F : Type u_2) [Field F] [CharZero F] (f : Formula F n)
    (hsize : f.size ≤ s) (hf : ∃ w, f.coeff w ≠ 0) :
    f.eval (Matrix.scalar (Fin (dimension n s)))
      (fun i r q => (generator n s i r q : F)) ≠ 0 := by
  have hcoeff : f.coeff ≠ 0 := by
    intro hz
    obtain ⟨w, hw⟩ := hf
    exact hw (congrFun hz w)
  by_cases he : n = 1 ∧ s = 1
  · rcases he with ⟨rfl, rfl⟩
    exact f.hit_single_leaf hsize hcoeff
  · have hns : 2 ≤ n * s := by
      have hnle : n ≤ n * s := by simpa using Nat.mul_le_mul_left n hs
      have hsle : s ≤ n * s := by simpa using Nat.mul_le_mul_right s hn
      omega
    have hbound : f.series.order.toNat < dimension n s := by
      apply lt_of_le_of_lt (f.series_order_le hn hs hsize hcoeff)
      rw [dimension_eq hns, Nat.mul_assoc 2 n]
      have hp : 0 < n * s ^ 2 := Nat.mul_pos hn (pow_pos hs 2)
      omega
    apply f.eval_generator_ne_zero_of_jet_series_ne_zero hns
    apply jet_ne_zero_of_order_lt
    rw [← PowerSeries.coe_toNat_order (f.series_ne_zero hcoeff), ENat.natCast_lt_natCast]
    exact hbound

end NCHitting

end OAI
