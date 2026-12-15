module

public import Bala.Half

@[expose] public section

namespace Bala

def piece (p : Nat) (x : Int) (i : Nat) : Int := if p ∣ i then 1 else x+i
def strip (p : Nat) (x : Int) := prod (piece p x)
abbrev cube (d : Int) := d*d*d
variable {p q h : Nat} {x d t : Int}

private theorem correction (ht : d*d ∣ t) (a b : Int) :
    Mod (cube d) ((1+t*a)*(1+t*b)) (1+t*(a+b)) := by
  have v := Int.mul_dvd_mul ht (Int.dvd_trans (Int.dvd_mul_right _ d) ht)
  have k : Mod (cube d) (t*a*(t*b)) 0 := by
    rw [show t*a*(t*b)=t*t*(a*b) by ac_rfl]
    exact Mod.zero (Int.dvd_trans v (Int.dvd_mul_right _ _))
  rw [Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_one,Int.mul_add t a b,
    ← Int.add_assoc,Int.add_right_comm 1,Int.add_assoc 1]
  have u := (Mod.refl (cube d) (1+(t*a+t*b))).add k
  rw [Int.add_zero] at u
  exact u

theorem linearize (ht : d*d ∣ t) (f : Nat → Int) (n : Nat) :
    Mod (cube d) (prod (fun i => 1+t*f i) n) (1+t*sum f n) := by
  induction n with
  | zero =>
    change Mod _ 1 (1+t*0)
    rw [Int.mul_zero,Int.add_zero]
    exact Mod.refl _ _
  | succ n ih =>
    exact (ih.mul (Mod.refl _ (1+t*f (n+1)))).trans (correction ht _ _)

theorem prodMod {f g : Nat → Int} {n : Nat}
    (h : ∀ i, 0 < i → i ≤ n → Mod d (f i) (g i)) : Mod d (prod f n) (prod g n) := by
  induction n with
  | zero => exact Mod.refl _ _
  | succ n ih => exact (ih (fun i hi he => h i hi (Nat.le.step he))).mul (h _ (Nat.succ_pos _) (Nat.le_refl _))

private theorem pairTerm {i j : Nat} {f : Nat → Int} (l : Level p q)
    (e : i+j=q) (hx : (q:Int) ∣ x) (hi : Recip p q f i) :
    Mod (cube q) (piece p x i * piece p x j)
      (piece p 0 i * piece p 0 j * (1 + (x*(x+q))*(-f i))) := by
  have hd := flipDvd (p:=p) (i:=i) (j:=j) (e.symm ▸ l.divides : p ∣ i+j)
  unfold piece
  by_cases h : p ∣ i
  · rw [ite_eq_left h,ite_eq_left (hd.mp h),ite_eq_left h,ite_eq_left (hd.mp h),hi.1 h,Int.neg_zero,Int.mul_zero,Int.add_zero,Int.mul_one]
    exact Mod.refl _ _
  rw [ite_eq_right h,ite_eq_right (fun z => h (hd.mpr z)),ite_eq_right h,ite_eq_right (fun z => h (hd.mpr z)),Int.zero_add,Int.zero_add]
  have m : Mod q j (-(i:Int)) := by
    unfold Mod
    rw [Int.sub_eq_add_neg,Int.neg_neg,Int.add_comm,← Int.natCast_add,e]
    exact Int.dvd_refl _
  have v := (m.left i).right (-f i)
  rw [Int.mul_neg (i:Int) (i:Int),Int.neg_mul_neg] at v
  have z := ((v.trans (hi.2 h)).symm).scale (Int.mul_dvd_mul hx (Int.dvd_add hx (Int.dvd_refl _)))
  rw [Int.mul_one] at z
  have a := (Mod.refl (cube q) ((i:Int)*j)).add z
  rw [Int.mul_add ((i:Int)*j),Int.mul_one,Int.mul_left_comm ((i:Int)*j)]
  rw [show (x+i)*(x+j) = (i:Int)*j+x*(x+q) by
    rw [← e,Int.natCast_add,Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_add]; ac_rfl]
  exact a

theorem block (l : Level p q) (hx : (q:Int) ∣ x) :
    Mod (cube q) (strip p x q) (strip p 0 q) := by
  obtain ⟨h,eq⟩ := l.odd
  obtain ⟨f,hf⟩ := reciprocals l (h+h)
  have hs := halfSquares l eq f hf
  let t := x*(x+q)
  have ht : (q:Int)*q ∣ t := Int.mul_dvd_mul hx (Int.dvd_add hx (Int.dvd_refl _))
  have lin := linearize ht (fun i => -f i) h
  have neg : sum (fun i => -f i) h = -sum f h := by
    suffices ∀ n, sum (fun i => -f i) n = -sum f n from this h
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change sum _ n + -f (n+1) = -(sum f n + f (n+1))
      rw [ih,Int.neg_add]
  rw [neg] at lin
  have m := (Mod.refl (cube q) 1).add (Mod.zero (Int.mul_dvd_mul ht (Int.dvd_neg.mpr hs)))
  rw [Int.add_zero] at m
  have v := lin.trans m
  have cut (y : Int) : strip p y q =
      prod (fun i => piece p y i * piece p y (h+h+1-i)) h := by
    unfold strip prod
    rw [eq,fold,show piece p y (h+h+1) = 1 from ite_eq_left (eq ▸ l.divides),Int.mul_one,pairFold times]
  rw [cut,cut]
  have k := v.left (prod (fun i => piece p 0 i * piece p 0 (h+h+1-i)) h)
  rw [Int.mul_one] at k
  unfold prod at k
  rw [joinFold times] at k
  refine Mod.trans ?_ k
  apply prodMod
  intro i hi he
  have e : i+(h+h+1-i)=q := by
    rw [Nat.add_sub_of_le (Nat.le.step (Nat.le_trans he (Nat.le_add_right _ _))),eq]
  exact pairTerm l e hx (hf i hi (Nat.le_trans he (Nat.le_add_right _ _)))

theorem stripAdd (x : Int) {a : Nat} (ha : p ∣ a) (b : Nat) :
    strip p x (a+b) = strip p x a * strip p (x+a) b := by
  unfold strip prod
  rw [append times]
  apply congrArg (_ * ·)
  apply foldEq
  intro i _ _
  unfold piece
  rw [Int.natCast_add,Int.add_assoc]
  by_cases h : p ∣ i
  · rw [ite_eq_left h,ite_eq_left (Nat.dvd_add ha h)]
  · rw [ite_eq_right h,ite_eq_right (fun t => h ((Nat.dvd_add_iff_right ha).mpr t))]

theorem blocks (l : Level p q) {n : Nat} (hn : q ∣ n) (hx : (q:Int) ∣ x) :
    Mod (cube q) (strip p x n) (strip p 0 n) := by
  obtain ⟨k,rfl⟩ := hn
  induction k with
  | zero =>
    rw [Nat.mul_zero]
    exact Mod.refl _ 1
  | succ k ih =>
    have d := Nat.dvd_mul_right q k
    have u := Nat.dvd_trans l.divides d
    have v := Int.ofNat_dvd.mpr d
    rw [Nat.mul_succ,stripAdd _ u,stripAdd 0 u,Int.zero_add]
    exact ih.mul ((block l (Int.dvd_add hx v)).trans (block l v).symm)

theorem stripUnit (l : Level p q) (n : Nat) : UnitMod (cube q) (strip p 0 n) := by
  induction n with
  | zero => exact ⟨1, Mod.refl _ 1⟩
  | succ n ih =>
    apply ih.mul
    change UnitMod _ (piece p 0 (n+1))
    unfold piece
    by_cases h : p ∣ n+1
    · rw [ite_eq_left h]
      exact ⟨1,Mod.refl _ 1⟩
    · rw [ite_eq_right h,Int.zero_add]
      exact l.cubes _ h
end Bala
#print axioms Bala.linearize
#print axioms Bala.prodMod
#print axioms Bala.block
#print axioms Bala.stripAdd
#print axioms Bala.blocks
#print axioms Bala.stripUnit
#print axioms Bala.correction
#print axioms Bala.pairTerm
