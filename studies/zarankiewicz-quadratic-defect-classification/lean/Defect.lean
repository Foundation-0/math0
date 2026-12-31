import Defect.Second
import Defect.Ten
import Defect.Growth
import Defect.Early
import Defect.Witt

namespace Defect
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem initialCase : Exact 10 3 1 28 112 := by
  refine ⟨⟨quad.take 28,?_⟩,?_⟩
  · unfold Has; decide +kernel
  · intro a hn h
    have g := tenUpper (q:=0) h (by omega)
    unfold R at g; omega

theorem tenOne {a : L} {q : Nat} (q1 : 1 ≤ q) (q5 : q ≤ 5)
    (n : a.length+3*q = 28) (h : free 1 3 R a = true) :
    ones R a < 4*a.length + 2*q := by
  by_cases s : q ≤ 4
  · exact later q1 s n h
  have g := exclusion (l:=1) (by omega : a.length = 12*1+1) h (by decide)
  omega

theorem atSixteen {a : L} (n : a.length = 57)
    (h : free 1 3 (List.range 16) a = true) : ones (List.range 16) a ≤ 279 := by
  have g := (growth (m:=16) (by decide) (by decide) (by decide) a h
    (by rw [n]; decide)).1
  rw [n,show pairs 16 = 120 by decide,
      show predicted 57 (lastC (threshold 16)) = 282 by decide] at g
  omega

theorem atSixtyFour {a : L} (n : a.length = 4168)
    (h : free 1 3 (List.range 64) a = true) : ones (List.range 64) a ≤ 20761 := by
  have g := (growth (m:=64) (by decide) (by decide) (by decide) a h
    (by rw [n]; decide)).1
  rw [n,show pairs 64 = 2016 by decide,
      show predicted 4168 (lastC (threshold 64)) = 20836 by decide] at g
  omega
end Defect
