import Defect.Design
namespace Defect

def threshold (m : Nat) := fall m 3 / 24
def lastC (T : Nat) := 3*((3*T-10)/15)+2
def predicted (n c : Nat) := 4*n+2*c/3-1
def pairs (m : Nat) := fall m 2 / 2

theorem supportAll (k : Nat) :
    420*k ≤ 1560 + 5 * fall k 3 + 12 * iter 2 (frac 1 3) k := by
  by_cases h : k < 11
  · have t : ∀ j : Fin 11, 420*j.val ≤ 1560 + 5 * fall j.val 3 +
        12 * iter 2 (frac 1 3) j.val := by decide
    exact t ⟨k,h⟩
  have y : 90 ≤ (k-1)*(k-1-1) :=
    Nat.mul_le_mul (show 10 ≤ k-1 by omega) (show 9 ≤ k-1-1 by omega)
  have v := Nat.mul_le_mul_left k y
  have e : fall k 3 = k*((k-1)*(k-1-1)) := by simp [fall,iter,up]
  rw [e]; omega

theorem most (T : Nat) (large : 4 ≤ T) :
    1 ≤ lastC T ∧ lastC T % 3 = 2 ∧ 5 * lastC T ≤ 3*T ∧
    (∀ d : Nat, d % 3 = 2 → 5*d ≤ 3*T → d ≤ lastC T) ∧
    3*T < 5*lastC T + 15 := by
  unfold lastC
  refine ⟨by omega,by omega,by omega,?_,by omega⟩
  intro d d1 d2
  omega

theorem sizeFacts {m : Nat} (big : m ≥ 16) (res : m % 3 = 1) (dv : 8 ∣ m) :
    fall m 3 = 24*threshold m ∧ 4 ≤ threshold m ∧
    fall m 2 = 2*pairs m ∧ 3*(fall m 2 * (1*((m-2)*1)/3)) + 2*fall m 2 = fall m 3 ∧
    m*m = fall m 2 + m ∧ 256 ≤ m*m ∧ 16*m ≤ m*m := by
  have e : fall m 3 = (m*(m-1))*(m-2) := by
    simp [fall,iter,up,Nat.mul_assoc,Nat.sub_sub]
  have f : fall m 2 = m*(m-1) := by simp [fall,iter,up]
  have v : m*(m-1) = 24*((m/8)*((m-1)/3)) := by
    calc
      _ = (8*(m/8))*(3*((m-1)/3)) := by rw [show 8*(m/8) = m by omega,show 3*((m-1)/3) = m-1 by omega]
      _ = _ := by rw [Nat.mul_assoc, Nat.mul_left_comm (m/8) 3,← Nat.mul_assoc 8 3]
  have w : fall m 3 = 24*((m/8)*((m-1)/3)*(m-2)) := by rw [e,v,Nat.mul_assoc 24]
  have z : 16*15 ≤ m*(m-1) := Nat.mul_le_mul big (by omega)
  have t : 16*15*14 ≤ fall m 3 := by rw [e]; exact Nat.mul_le_mul z (by omega)
  unfold threshold pairs
  refine ⟨by omega,by omega,by omega,?_,?_,Nat.mul_le_mul big big,Nat.mul_le_mul_right m big⟩
  · rw [e,← f,Nat.one_mul,Nat.mul_one,← Nat.mul_left_comm (fall m 2) 3,
        Nat.mul_comm 2,← Nat.mul_add,show 3*((m-2)/3)+2 = m-2 by omega]
  · rw [f,← Nat.mul_succ,show (m-1).succ = m by omega]

theorem powerFacts (r : Nat) (hr : r ≥ 2) :
    4^r ≥ 16 ∧ 4^r % 3 = 1 ∧ 8 ∣ 4^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r ≥ 2
    · have u := ih h
      rw [Nat.pow_succ]; omega
    · rw [show r = 1 by omega]; decide

-- This bound needs no existence assumption about designs.
theorem growth {m : Nat} (big : m ≥ 16) (res : m % 3 = 1) (dv : 8 ∣ m)
    (a : L) (h : free 1 3 (List.range m) a = true)
    (n : a.length + lastC (threshold m) = threshold m) :
    let E := ones (List.range m) a
    let P := predicted a.length (lastC (threshold m))
    8*pairs m + 210*E < 210*P + 520 ∧ m*m ≤ 128*(P-E) := by
  obtain ⟨e,t,f,w,x,y,z⟩ := sizeFacts big res dv
  have u := most _ t
  have b := weighted (A:=5) (B:=12) (C:=420) (D:=1560) (p:=1) (d:=3)
    h (fun k _ => supportAll k)
  rw [List.length_range,Nat.mul_one,show 2+1 = 3 by rfl] at b
  dsimp only [predicted]
  have sharp : 8*pairs m + 210*ones (List.range m) a ≤
      210*(4*a.length+2*lastC (threshold m)/3-1) +
        8*(10*a.length-4*threshold m)+280 := by omega
  constructor <;> omega

theorem quadratic (r : Nat) (hr : 2 ≤ r) :
    let m := 4^r
    let T := threshold m
    let c := lastC T
    1 ≤ c ∧ c%3 = 2 ∧ 5*c ≤ 3*T ∧
    (∀ d, d%3 = 2 → 5*d ≤ 3*T → d ≤ c) ∧
    ∀ a : L, a.length = T-c → free 1 3 (List.range m) a = true →
      let E := ones (List.range m) a
      let P := predicted a.length c
      8*pairs m + 210*E < 210*P + 520 ∧ m*m ≤ 128*(P-E) := by
  obtain ⟨b,s,d⟩ := powerFacts r hr
  have u := most _ (sizeFacts b s d).2.1
  refine ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,?_⟩
  intro a hn h
  apply growth b s d a h
  omega
end Defect
