import WittWall.Count
import WittWall.Rank
import WittWall.Budget
import WittWall.Retained
import WittWall.Threshold

namespace WittWall

/-- Integer component of the affine level-count certificate. The units
for the tail, mean and pole loss are 1/10000 of the block. -/
theorem affine_budget :
    79^3*2 < 100^3 ∧ 4^3*2 > 5^3 ∧ 5^3 < 2^7 ∧
    570*10000 > 8213*694 ∧ 10000*100 < 227*64*69 ∧
    2*10000 < 79*256 ∧ 7900 < 8213-227-79 ∧
    2*100*10000 < 5798*5*69 ∧
    (7*10000-4*11809)*694 < 2*790*10000 ∧
    5+5798+11809 < 10000+7900 := by decide

theorem affine_progression {D l : Nat} (_hd : 2 ≤ D) (hl : l+2 = 4*D) :
    2048*D < 512*(l+3) ∧ 8*(256*D) < 512*(l+3) ∧
    256*D = 64*(l+2) ∧ 256+97 = 353 ∧
    (18 ≤ l → 353*512*(l+3) < 3000*64*(l+2)) := by omega

/-- The two thresholds differ by exactly one bit for the certified
lower estimate and the proposed determinant budget. -/
def Boundary (c d t e : Nat) : Prop :=
  (∃ l r K u, Threshold.Check c d t l r K u (e+1)) ∧
  ∀ l r N Y E, Threshold.Parameters c d t l r N →
    Y^Threshold.factor l r ≤ 2^(2^E) →
    (N^(2^l) < Y^2 → e ≤ E) ∧
    ((N+1)^(2*2^l+2) < Y^2 → e+1 ≤ E)

theorem boundary_of {c d t l r K u e : Nat} (h : Threshold.Check c d t l r K u (e+1))
    (f : ∀ {i s N}, Threshold.Parameters c d t i s N → Threshold.Floor i s N e) :
    Boundary c d t e :=
  ⟨⟨l,r,K,u,h⟩,fun _ _ _ _ _ params upper => Threshold.tower_floor (f params) upper⟩

open Threshold in
theorem sharp_boundaries :
    Boundary 11799 6900 2 84 ∧ Boundary 11799 6900 5 108 ∧ Boundary 11799 6900 42 388 ∧
    Boundary 11733 6880 2 84 ∧ Boundary 11733 6880 5 108 ∧ Boundary 11733 6880 42 387 := by
  obtain ⟨a,b,c⟩ := original_witnesses
  obtain ⟨d,e,f⟩ := refined_witnesses
  exact ⟨boundary_of a floor_11799_2, boundary_of b floor_11799_5, boundary_of c floor_11799_42,
    boundary_of d floor_11733_2, boundary_of e floor_11733_5, boundary_of f floor_11733_42⟩

end WittWall
