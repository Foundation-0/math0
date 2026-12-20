import PowerFamily
import PrimeBands
import Divisibility

namespace BelyiTowers

/-! Disjoint cycles on the eighteen sheets labelled 0 through 17. -/
abbrev Cycles := List (List Nat)

def blackA : Cycles := [[0,1],[2,3,4],[5,6,7],[8,9,10,11,12,13,14,15,16,17]]
def blackB : Cycles := [[0],[1,2,3,4,5],[6,7,8,9,10,11],[12,13,14,15,16,17]]
def whiteA : Cycles := [[1,4,7,17],[0],[2],[3],[5],[6],[8],[9],[10],[11],[12],[13],[14],[15],[16]]
def whiteB : Cycles := [[0,5,11,17],[1],[2],[3],[4],[6],[7],[8],[9],[10],[12],[13],[14],[15],[16]]

def edges (cs : Cycles) : List (Nat × Nat) :=
  cs.flatMap (fun c => c.zip (c.drop 1 ++ c.take 1))

def act (cs : Cycles) (i : Nat) : Nat := ((edges cs).lookup i).getD 18

def covers (cs : Cycles) : Bool :=
  cs.flatten.length == 18 && cs.all (fun c => !c.isEmpty) &&
  (List.range 18).all (fun i => cs.flatten.count i == 1)

def tree (b w : Cycles) (xs : List Nat) : Bool :=
  covers b && covers w && b.map List.length == xs && w.map List.length == white 1 &&
  (List.range 18).all (fun i => act b (act w i) == (i+1)%18)

set_option maxRecDepth 4096 in
theorem connected_witnesses :
    tree blackA whiteA leftFibre = true ∧ tree blackB whiteB rightFibre = true := by
  decide +kernel

theorem first_collision :
    leftFibre.sum = 18 ∧ rightFibre.sum = 18 ∧
    SameProbes leftFibre rightFibre ∧ ¬ leftFibre.Perm rightFibre ∧
    modes leftFibre 6 = 10 ∧ modes rightFibre 6 = 14 := by
  refine ⟨by decide, by decide, fun _ hp _ => prime_blind hp (Nat.dvd_refl _), ?_,
    by decide, by decide⟩
  intro h
  have eq := List.perm_iff_count.mp h 10
  exact (by decide : leftFibre.count 10 ≠ rightFibre.count 10) eq

/-- Fixed prime-power measurements on all three fibres, with opposite strictness. -/
theorem opposite_towers {t : Nat} (ht : 0 < t) :
    let A := family leftFibre t (t*6)
    let B := family rightFibre t (t*6)
    Valid (18*t) A ∧ Valid (18*t) B ∧ Hurwitz (18*t) 0 0 0 A ∧ Hurwitz (18*t) 0 0 0 B ∧
    (∀ p, PrimeBase p → ∀ k : Nat, A.map (fun f => modes f.parts (p^k)) =
      B.map (fun f => modes f.parts (p^k))) ∧
    1 < quality (18*t) 0 A ∧ quality (18*t) 0 B < 1 := by
  have hm := Nat.mul_pos ht (by decide : 0 < 6)
  have a := family_data (xs := leftFibre) (by unfold Shape; decide) ht hm
  have b := family_data (xs := rightFibre) (by unfold Shape; decide) ht hm
  have h := power_obstruction ht hm
  refine ⟨a.1, b.1, a.2, b.2, ?_, (h.2.2 (separating_order ht)).2.2⟩
  intro p hp k
  simp only [family, List.map_cons, h.1 p hp k]

#print axioms connected_witnesses
#print axioms first_collision
#print axioms opposite_towers

end BelyiTowers
