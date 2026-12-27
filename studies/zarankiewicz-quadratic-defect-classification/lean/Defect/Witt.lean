import Defect.Design
namespace Defect
abbrev W := List.range 12

theorem hexadBound {a : L} (h : free 1 5 W a = true) : ones W a ≤ 6*a.length+28 := by
  have tab : ∀ k : Fin 13, 840*k.val ≤ 5040 + 0*fall k.val 5 +
      1*(iter 4 (frac 1 3) k.val) := by decide
  have z := weighted (A:=0) (B:=1) (C:=840) (D:=5040) (p:=1) (d:=3)
    h (fun k hk => tab ⟨k,Nat.lt_succ_of_le hk⟩)
  change 840*ones W a ≤ 5040*a.length + 0*95040 + 1*(11880*2) at z
  omega

def wittCase (c p d : Nat) : Prop :=
  1 ≤ c ∧ c%5 = 3 ∧ 7*c ≤ 5*132 ∧
  6*(132-c)+2*c/5-1 = p ∧
  ∀ a : L, a.length = 132-c → free 1 5 W a = true → ones W a + d ≤ p

theorem wittCases :
    Design 12 5 1 132 792 witt ∧
    wittCase 78 354 2 ∧ wittCase 83 326 4 ∧
    wittCase 88 298 6 ∧ wittCase 93 270 8 := by
  refine ⟨wittDesign,?_,?_,?_,?_⟩
  all_goals
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
    intro a hn h
    have t := hexadBound h
    omega
end Defect
