import QldpcHolonomy.Local
import QldpcHolonomy.Minimal

/-!
# Theorem B: explicit obstructions

Three ℤ₂-lifts on which the base schedule commutes and its pull-back does not.  Each is smallest in one
sense: among bases without parallel edges, in the number of CNOTs, and in depth.  The first is, up to
relabelling, the [[8,4,2]] example of arXiv:2609.40319, Appendix A.
-/

namespace QldpcHolonomy

/-- A pulled-back schedule is obstructed: base and lift are CSS codes, the lift has no parallel edges,
the base schedule is collision-free, has depth `D` and commutes, and its pull-back is collision-free
but does not commute. -/
def Obstructed {E C Q G : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q] [FinGrp G] [DecidableEq G]
    (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (D : Nat) : Prop :=
  T.Orth ∧ (T.lift v).Orth ∧ (T.lift v).Simple ∧ T.Proper τ ∧ Depth τ D ∧ T.Commutes τ ∧
    (T.lift v).Proper (pull G τ) ∧ ¬ (T.lift v).Commutes (pull G τ)

section
variable {E C Q G : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q] [FinGrp G] [DecidableEq G]

/-- A lift has no parallel edges when parallel base edges have different voltages. -/
theorem simple_lift (T : Tanner E C Q) (v : E → G)
    (h : ∀ e f, T.SameCheck e f → T.qub e = T.qub f → v e = v f → e = f) : (T.lift v).Simple := by
  rintro ⟨e, g⟩ ⟨f, k⟩ ⟨h1, h2⟩ h3
  have hg : g = k := (Prod.mk.inj h2).2
  subst hg
  exact Prod.ext (h e f ⟨h1, (Prod.mk.inj h2).1⟩ (Prod.mk.inj h3).1
    (FinGrp.mul_left_cancel (Prod.mk.inj h3).2)) rfl

theorem obstructed_of (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (D : Nat)
    (h1 : ∀ x z k, T.fibre v x z k % 2 = 0)
    (h2 : ∀ e f, T.SameCheck e f → T.qub e = T.qub f → v e = v f → e = f)
    (h3 : T.Proper τ) (h4 : Depth τ D) (h5 : T.Commutes τ) (x z : C) (k : G)
    (h6 : T.fibreX v τ x z k % 2 = 1) : Obstructed T v τ D := by
  have ho := (lift_orth_iff T v).mpr h1
  refine ⟨orth_of_lift T v ho, ho, simple_lift T v h2, h3, h4, h5, (proper_lift_iff T v τ).mpr h3,
    fun h => ?_⟩
  have h := (lift_commutes_iff T v τ).mp h x z k
  rw [h6] at h
  exact absurd h (by decide)

end

/-- A one-X-check, one-Z-check base given by tables: edge `i` is an X edge if `i < a`. -/
def table (n q a : Nat) (qub : Fin n → Fin q) : Tanner (Fin n) (Fin 1) (Fin q) where
  kind := fun e => decide (e.val < a)
  chk := fun _ => 0
  qub := qub
  elems := fins n
  nodup := nodup_fins n
  complete := mem_fins

/-! ### Four data qubits, eight CNOTs, depth four, no parallel edges -/

/-- `x` and `z` share the four qubits `0, 1, 2, 3`; edge `i < 4` is `x - i`, edge `4 + i` is `z - i`. -/
def fourQubit : Tanner (Fin 8) (Fin 1) (Fin 4) := table 8 4 4 fun e => ⟨e.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Voltages in ℤ₂: only the Z edges at qubits 2 and 3 are twisted. -/
def fourVolt (e : Fin 8) : Cyc 1 := if 6 ≤ e.val then .of 1 1 else .of 1 0

/-- X rounds `0,1,2,3` and Z rounds `1,0,3,2`. -/
def fourBad (e : Fin 8) : Nat := [0, 1, 2, 3, 1, 0, 3, 2][e]

/-- X rounds `0,1,2,3` and Z rounds `2,3,0,1`. -/
def fourGood (e : Fin 8) : Nat := [0, 1, 2, 3, 2, 3, 0, 1][e]

theorem fourQubit_simple : fourQubit.Simple := by
  unfold Tanner.Simple Tanner.SameCheck; decide

theorem fourQubit_obstructed : Obstructed fourQubit fourVolt fourBad 4 := by
  refine obstructed_of _ _ _ _ ?_ ?_ ?_ ?_ ?_ 0 0 (.of 1 0) (by decide)
  · exact show ∀ (x z : Fin 1) (k : Fin 2), fourQubit.fibre fourVolt x z k % 2 = 0 by decide
  · exact fun e f h1 h2 _ => fourQubit_simple e f h1 h2
  · unfold Tanner.Proper Tanner.Touch Tanner.SameCheck; decide
  · unfold Depth; decide
  · unfold Tanner.Commutes; decide

/-- The obstruction belongs to the schedule: another depth-four schedule of the same base does lift. -/
theorem fourQubit_good : fourQubit.Proper fourGood ∧ Depth fourGood 4 ∧
    (fourQubit.lift fourVolt).Commutes (pull (Cyc 1) fourGood) := by
  refine ⟨?_, ?_, (lift_commutes_iff _ _ _).mpr ?_⟩
  · unfold Tanner.Proper Tanner.Touch Tanner.SameCheck; decide
  · unfold Depth; decide
  · exact show ∀ (x z : Fin 1) (k : Fin 2), fourQubit.fibreX fourVolt fourGood x z k % 2 = 0 by decide

/-- **Theorem B.**  The four-qubit witness exists, and every obstruction over a base without parallel
edges, over any finite group, has at least four shared data qubits, eight CNOTs, depth four and a
group of order two. -/
theorem minimal_obstruction :
    (fourQubit.Simple ∧ fourQubit.elems.length = 8 ∧ Obstructed fourQubit fourVolt fourBad 4) ∧
    ∀ {E C Q G : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q] [FinGrp G] [DecidableEq G]
      (T : Tanner E C Q) (v : E → G) (τ : E → Nat), T.Simple → (T.lift v).Orth → T.Commutes τ →
      ∀ (x z : C) (k : G), T.fibreX v τ x z k % 2 = 1 →
        4 ≤ T.overlap x z ∧ 8 ≤ T.elems.length ∧ (∀ σ D, T.Proper σ → Depth σ D → 4 ≤ D) ∧
          2 ≤ (FinGrp.elems (G := G)).length :=
  ⟨⟨fourQubit_simple, by decide, fourQubit_obstructed⟩,
    fun T v τ hs ho hc _ _ _ hb => obstruction_min_simple T hs v τ ho hc hb⟩

/-! ### Parallel edges allowed: four CNOTs, or depth three -/

/-- One data qubit, two parallel X edges and two parallel Z edges: `H_X = H_Z = [1 + x]`. -/
def oneQubit : Tanner (Fin 4) (Fin 1) (Fin 1) := table 4 1 2 fun _ => 0

def oneVolt (e : Fin 4) : Cyc 1 := .of 1 ([0, 1, 0, 1][e])
def oneBad (e : Fin 4) : Nat := [0, 3, 1, 2][e]

theorem oneQubit_obstructed : Obstructed oneQubit oneVolt oneBad 4 := by
  refine obstructed_of _ _ _ _ ?_ ?_ ?_ ?_ ?_ 0 0 (.of 1 0) (by decide)
  · exact show ∀ (x z : Fin 1) (k : Fin 2), oneQubit.fibre oneVolt x z k % 2 = 0 by decide
  · unfold Tanner.SameCheck; decide
  · unfold Tanner.Proper Tanner.Touch Tanner.SameCheck; decide
  · unfold Depth; decide
  · unfold Tanner.Commutes; decide

/-- Two data qubits: `H_X = [1 | 1 + x]` and `H_Z = [1 + x | 1]`. -/
def twoQubit : Tanner (Fin 6) (Fin 1) (Fin 2) := table 6 2 3 fun e => [0, 1, 1, 0, 0, 1][e]

def twoVolt (e : Fin 6) : Cyc 1 := .of 1 ([0, 0, 1, 0, 1, 0][e])
def twoBad (e : Fin 6) : Nat := [0, 1, 2, 1, 2, 0][e]

theorem twoQubit_obstructed : Obstructed twoQubit twoVolt twoBad 3 := by
  refine obstructed_of _ _ _ _ ?_ ?_ ?_ ?_ ?_ 0 0 (.of 1 0) (by decide)
  · exact show ∀ (x z : Fin 1) (k : Fin 2), twoQubit.fibre twoVolt x z k % 2 = 0 by decide
  · unfold Tanner.SameCheck; decide
  · unfold Tanner.Proper Tanner.Touch Tanner.SameCheck; decide
  · unfold Depth; decide
  · unfold Tanner.Commutes; decide

end QldpcHolonomy
