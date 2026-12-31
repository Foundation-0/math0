import WittWall.Envelope

/-! A second rational envelope for the varying-retention pole integral.
Here d is nonnegative, so q ≤ z and some cells are empty. -/

namespace WittWall.Retained

open Envelope

def ranges : List (Nat × Nat) :=
  [(0,10),(10,20),(20,30),(30,50),(50,70),(70,100)]

/-- The loss bound uses h = 100*80²/(1131*i²).
Subtract (h² + (r/100)h(1-h)²)/(1-r/400) from one, clipping at zero. -/
def reduced (i r : Nat) :=
  let n := 100*80^2
  let d := 1131*i^2
  let s := (400-r)*d^3
  let loss := 400*n*n*d + 4*r*n*(d-n)^2
  10000 + (poleCoeff i - 10000)*(s-loss)/s

def test (i l r : Nat) :=
  let a := reduced i r
  let b := trimCoeff i
  let c := 400*(a+b)-(a+2*b)*(l+r)
  let o := (a+2*b)*l*r
  let s := 400000000
  c*(2*s*s+2*s*o+o*o)*80^2*10000 / (4000000*2*s*s*(i+1)^2)

def bound (i l r : Nat) :=
  if l*80 < (i+1)*100 then test i l r else 100000

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem checked : ((List.range' 22 58).all fun i =>
    ranges.all fun lr => decide (74854 ≤ bound i lr.1 lr.2)) = true := by
  decide +kernel

theorem minimax (s : Nat) :
    (∃ i l r, 22 ≤ i ∧ i < 80 ∧ (l,r) ∈ ranges ∧
      l*80 < (i+1)*100 ∧ test i l r < s) ↔ 74854 < s := by
  constructor
  · rintro ⟨i,l,r,hl,hu,hb,hv,h⟩
    have hi : i ∈ List.range' 22 58 := List.mem_range'.mpr ⟨i-22, by omega, by omega⟩
    have a := lookup _ _ bound 74854 i l r hi hb checked
    rw [bound, ite_eq_left hv] at a
    exact Nat.lt_of_le_of_lt a h
  · intro h
    exact ⟨63,20,30,by decide,by decide,by decide,by decide,by
      rw [show test 63 20 30 = 74854 by decide +kernel]; exact h⟩

theorem cover {a d : Nat} (ha : a ≤ d) :
    ∃ l r, (l,r) ∈ ranges ∧ l*d ≤ 100*a ∧ 100*a ≤ r*d := by
  obtain ⟨l,r,hb,hl,hr⟩ := bin_cover ha
  by_cases h : (l,r) = (50,100)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    by_cases hu : 100*a ≤ 70*d
    · exact ⟨50,70,by decide,hl,hu⟩
    · exact ⟨70,100,by decide,by omega,hr⟩
  · refine ⟨l,r,?_,hl,hr⟩
    simp only [bins, ranges, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    exact Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (fun he => False.elim (h he))))) hb

theorem calibration :
    2^351*10^100 < 114^100 ∧ 656*114 < 74854 ∧ 22^2*114 < 80^2*10 := by
  decide +kernel

end WittWall.Retained
