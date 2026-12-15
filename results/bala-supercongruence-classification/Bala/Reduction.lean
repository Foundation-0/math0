module

public import Bala.Units
public import Bala.Reflection

@[expose] public section

namespace Bala
def onMultiples (p : Nat) (A : Nat → Int) (i : Nat) := if p ∣ i then A i else 0
variable {p q n : Nat}

private theorem openBlock (A : Nat → Int) (p n k : Nat) (hk : k < p) :
    sum (fun i => onMultiples p A (p*n+i)) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : ¬ p ∣ p*n+(k+1) := by
      intro h
      have t := (Nat.dvd_add_iff_right (Nat.dvd_mul_right p n)).mpr h
      exact Nat.succ_ne_zero k (Nat.eq_zero_of_dvd_of_lt t hk)
    change sum _ k + onMultiples p A (p*n+(k+1)) = 0
    rw [ih (Nat.lt_trans (Nat.lt_succ_self _) hk)]
    unfold onMultiples
    rw [ite_eq_right hn,Int.zero_add]

theorem multiples (A : Nat → Int) (hp : 0 < p) (n : Nat) :
    sum (onMultiples p A) (p*n) = sum (fun i => A (p*i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have u : sum (fun i => onMultiples p A (p*n+i)) p = A (p*(n+1)) := by
      cases p with
      | zero => exact False.elim (Nat.lt_irrefl _ hp)
      | succ p =>
        change sum _ p + onMultiples _ _ ((p+1)*n+(p+1)) = _
        rw [openBlock _ _ _ _ (Nat.lt_succ_self _),Int.zero_add,← Nat.mul_succ]
        unfold onMultiples
        rw [ite_eq_left (Nat.dvd_mul_right _ _)]
    rw [Nat.mul_succ]
    unfold sum at u ih ⊢
    rw [append plus, ih,u]
    rfl

theorem splitSum (A : Nat → Int) (hp : 0 < p) (n : Nat) :
    terms A (p*n) = terms (fun i => A (p*i)) n + sum (unitsOnly p A) (p*n) := by
  unfold terms
  simp only
  rw [Nat.mul_zero,← multiples A hp,Int.add_assoc]
  unfold sum
  rw [joinFold plus]
  apply congrArg (A 0 + ·)
  apply foldEq
  intro i _ _
  unfold onMultiples unitsOnly
  by_cases h : p ∣ i
  · rw [ite_eq_left h,ite_eq_left h,Int.add_zero]
  · rw [ite_eq_right h,ite_eq_right h,Int.zero_add]

theorem reduceTower (l : Level p q) (hn : q ∣ p*n) (A a : Nat → Int)
    (hw : ∀ i, i < p*n → Change p (q*q*q) i (weight A (i+1)-weight A i))
    (hs : ∀ i, i ≤ n → Mod (cube q) (A (p*i)) (a i)) :
    Mod (cube q) (terms A (p*n)) (terms a n) := by
  rw [splitSum A (Nat.lt_of_lt_of_le (by decide) l.big)]
  have u := unitsCancel l hn A hw
  have s := sumMod (f:=fun i => A (p*i)) (g:=a) (fun i _ he => hs i he)
  have t := ((hs _ (Nat.zero_le _)).add s).add (Mod.zero u)
  rw [Int.add_zero] at t
  exact t

def U (M : Int) (n j : Nat) := alt (n-j)*(central j*choose M j)
def V (M : Int) (s n j : Nat) :=
  alt (n-j)*(central j*delta (fun k => bin M (s*k)) j 0)

theorem stepOneReduction (l : Level p q) (hn : q ∣ p*n) (M : Int)
    (hw : ∀ i, i < p*n → Change p (q*q*q) i
      (weight (U (p*M) (p*n)) (i+1)-weight (U (p*M) (p*n)) i))
    (hs : ∀ i, i ≤ n → Mod (cube q) (U (p*M) (p*n) (p*i)) (U M n i)) :
    Mod (cube q) (B (p*M) 1 (p*n) (-4)) (B M 1 n (-4)) := by
  rw [reflectionOne,reflectionOne]
  exact reduceTower l hn (U (p*M) (p*n)) (U M n) hw hs

theorem reflectedReduction (l : Level p q) (hn : q ∣ p*n) (M : Int) (s : Nat)
    (hw : ∀ i, i < p*n → Change p (q*q*q) i
      (weight (V (p*M) s (p*n)) (i+1)-weight (V (p*M) s (p*n)) i))
    (hs : ∀ i, i ≤ n → Mod (cube q) (V (p*M) s (p*n) (p*i)) (V M s n i)) :
    Mod (cube q) (B (p*M) s (p*n) (-4)) (B M s n (-4)) := by
  rw [reflected,reflected]
  exact reduceTower l hn (V (p*M) s (p*n)) (V M s n) hw hs

theorem negativeChoose (L : Int) (j : Nat) :
    choose (-L) j = (-1)^j * bin (L-1) j := by
  have e (k : Nat) : rise (-L-k) k = (-1)^k * rise (L-1) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Int.natCast_succ,← Int.sub_sub,riseHead,ih,Int.pow_succ]
      change _ = _ * (rise (L-1) k * (L-1+(↑k+1)))
      rw [Int.add_comm (↑k:Int),← Int.add_assoc (L-1),Int.sub_add_cancel,
        Int.sub_eq_add_neg,← Int.neg_add,← Int.neg_one_mul]
      ac_rfl
  unfold choose
  apply Int.eq_of_mul_eq_mul_left (facNZ j)
  rw [exactBin,Int.mul_left_comm (fac j),exactBin,e]

theorem negativeReflection (L : Int) (n : Nat) :
    B (-L) 1 n (-4) = terms (fun j =>
      (-1)^n * central (n-j) * (central j * bin (L-1) j)) n := by
  rw [reflectionOne]
  apply termsEq
  intro j hj
  have e : (-1:Int)^n = (-1)^(n-j)*(-1)^j := by
    rw [← Int.pow_add,Nat.sub_add_cancel hj]
  rw [negativeChoose,e]
  ac_rfl
end Bala
#print axioms Bala.multiples
#print axioms Bala.splitSum
#print axioms Bala.reduceTower
#print axioms Bala.stepOneReduction
#print axioms Bala.reflectedReduction
#print axioms Bala.negativeChoose
#print axioms Bala.negativeReflection
#print axioms Bala.openBlock
