prelude
import Init.Data.Int.Basic

/- Integer certificates for equitable quotients with parameters (99,14,1,2). -/
namespace Conway

theorem spectralMoments :
    1 + 54 + 44 = 99 ∧ 14 + 3*54 = 4*44 ∧
    14^2 + 3^2*54 + 4^2*44 = 99*14 ∧ 14^3 + 3^3*54 = 4^3*44 + 6*231 := by
  decide

/-- Products of corresponding entries of the two scaled projectors (693 E)
give the Krein parameters after division by 99·49. -/
def schur (d a b : Int) : Int × Int × Int :=
  (d + 14*a + 84*b, d + 3*a - 4*b, d - 4*a + 3*b)

theorem kreinNumerators :
    schur (378*378) (81*81) ((-18)*(-18)) = (99*2646, 99*1629, 99*1188) ∧
    schur (378*308) (81*(-88)) ((-18)*11) = (0, 99*968, 99*1458) ∧
    schur (308*308) ((-88)*(-88)) (11*11) = (99*2156, 99*1188, 99*649) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Each diagonal of Q²+Q must equal 12 + 2·33. -/
def rowOK (x y : Nat) : Bool :=
  let a := 14 - x - y
  x+y <= 14 && a*(a+1) + x*x + y*y == 78

def scan : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && scan n p

private theorem bothTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl, rfl⟩

private theorem scanSound (n : Nat) (p : Nat → Bool) (h : scan n p = true)
    (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    have both := bothTrue h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl lt => exact ih both.2 lt
    | inr eq => exact eq.symm ▸ both.1

/- Balance is a(x+y)=99y. The restricted eigenvalue 14−x−y is 3 or −4. -/
set_option maxHeartbeats 1000000 in
theorem twoCellSizes (a x y : Nat) (ha : 0 < a) (hm : a < 50)
    (hx : x ≤ 14) (hy : y < 15) (bal : a*(x+y) = 99*y)
    (eig : x+y = 11 ∨ x+y = 18) :
    a = 9 ∨ a = 18 ∨ a = 22 ∨ a = 27 ∨ a = 33 ∨ a = 36 ∨ a = 44 ∨ a = 45 := by
  have table : (scan 50 fun b => scan 15 fun k =>
      !decide (0 < b ∧ (b*11 = 99*k ∨ (b*18 = 99*k ∧ 18 ≤ 14+k))) ||
      decide (b = 9 ∨ b = 18 ∨ b = 22 ∨ b = 27 ∨ b = 33 ∨ b = 36 ∨ b = 44 ∨ b = 45)) =
      true := by rfl
  have pass : 0 < a ∧ (a*11 = 99*y ∨ (a*18 = 99*y ∧ 18 ≤ 14+y)) := by
    refine ⟨ha, ?_⟩
    cases eig with
    | inl h =>
      rw [h] at bal
      exact Or.inl bal
    | inr h =>
      have bound := Nat.add_le_add_right hx y
      rw [h] at bal bound
      exact Or.inr ⟨bal, bound⟩
  have row := scanSound _ _ (scanSound _ _ table a hm) y hy
  rw [decide_eq_true pass] at row
  exact of_decide_eq_true row

set_option maxHeartbeats 1000000 in
theorem threeCellRigidity (x y z : Nat)
    (hx : x < 15) (hy : y < 15) (hz : z < 15)
    (hxy : rowOK x y = true) (hxz : rowOK x z = true) (hyz : rowOK y z = true) :
    x = 6 ∧ y = 6 ∧ z = 6 := by
  have table : (scan 15 fun a => scan 15 fun b =>
      !(rowOK a b) || scan 15 fun c =>
        !(rowOK a c && rowOK b c) || (a == 6 && b == 6 && c == 6)) = true := by
    rfl
  have row := scanSound _ _ (scanSound _ _ table x hx) y hy
  rw [hxy] at row
  have cell := scanSound _ _ row z hz
  rw [hxz, hyz] at cell
  have all := bothTrue cell
  have ab := bothTrue all.1
  exact ⟨Nat.eq_of_beq_eq_true ab.1, Nat.eq_of_beq_eq_true ab.2, Nat.eq_of_beq_eq_true all.2⟩

/-- On (1,−1,0), the scaled eigenvalue is the first diagonal minus the first
off-diagonal. The two errors lie inside the binary64 rounding intervals. -/
theorem dyadicObstruction :
    let d : Int := 2^54
    let a := 2*d-1
    let b := 6*d+1
    let t := a-b
    2*d-a < 2 ∧ b-6*d < 8 ∧ t < -4*d ∧
    (t-3*d)*(t+4*d) = 4*63050394783186945 := by
  decide

/-- In a degree-preserving Seidel switch, a vertex on either side would have
exactly half the opposite side as neighbours across the cut. -/
theorem noRegularSwitch (a b x y : Nat) (size : a+b = 99)
    (left : a = 2*x) (right : b = 2*y) : False := by
  rw [left, right, ← Nat.mul_add] at size
  cases Nat.lt_or_ge (x+y) 50 with
  | inl h =>
    have bad : 2*(x+y) ≤ 98 := Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ h)
    rw [size] at bad
    exact Nat.not_succ_le_self _ bad
  | inr h =>
    have bad : 100 ≤ 2*(x+y) := Nat.mul_le_mul_left 2 h
    rw [size] at bad
    exact Nat.not_succ_le_self _ bad

#print axioms spectralMoments
#print axioms kreinNumerators
#print axioms bothTrue
#print axioms scanSound
#print axioms twoCellSizes
#print axioms threeCellRigidity
#print axioms dyadicObstruction
#print axioms noRegularSwitch
end Conway
