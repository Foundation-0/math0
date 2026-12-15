module

public import Bala.Weights

@[expose] public section

namespace Bala
variable {p q n : Nat} {d t x e : Int}
private theorem corrRel (he : d ∣ e) (ht : e ∣ t) (a b : Int) :
    Mod (e*d) ((1+t*a)*(1+t*b)) (1+t*(a+b)) := by
  have v := Int.mul_dvd_mul ht (Int.dvd_trans (he) ht)
  have k : Mod (e*d) (t*a*(t*b)) 0 := by
    rw [show t*a*(t*b)=t*t*(a*b) by ac_rfl]
    exact Mod.zero (Int.dvd_trans v (Int.dvd_mul_right _ _))
  rw [Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_one,Int.mul_add t a b,
    ← Int.add_assoc,Int.add_right_comm 1,Int.add_assoc 1]
  have u := (Mod.refl (e*d) (1+(t*a+t*b))).add k
  rw [Int.add_zero] at u
  exact u

theorem linearRel (he : d ∣ e) (ht : e ∣ t) (f : Nat → Int) (n : Nat) :
    Mod (e*d) (prod (fun i => 1+t*f i) n) (1+t*sum f n) := by
  induction n with
  | zero =>
    change Mod _ 1 (1+t*0)
    rw [Int.mul_zero,Int.add_zero]
    exact Mod.refl _ _
  | succ n ih =>
    exact (ih.mul (Mod.refl _ (1+t*f (n+1)))).trans (corrRel he ht _ _)


private theorem pairRel {i j : Nat} {f : Nat → Int} (l : Level p q)
    (eq : i+j=n) (hn : q ∣ n) (hx : e ∣ x*(x+n)) (hi : Recip p q f i) :
    Mod (e*q) (piece p x i * piece p x j)
      (piece p 0 i * piece p 0 j * (1 + (x*(x+n))*(-f i))) := by
  have hd := flipDvd (p:=p) (i:=i) (j:=j) (eq.symm ▸ Nat.dvd_trans l.divides hn : p ∣ i+j)
  unfold piece
  by_cases h : p ∣ i
  · rw [ite_eq_left h,ite_eq_left (hd.mp h),ite_eq_left h,ite_eq_left (hd.mp h),hi.1 h,Int.neg_zero,Int.mul_zero,Int.add_zero,Int.mul_one]
    exact Mod.refl _ _
  rw [ite_eq_right h,ite_eq_right (fun z => h (hd.mpr z)),ite_eq_right h,ite_eq_right (fun z => h (hd.mpr z)),Int.zero_add,Int.zero_add]
  have m : Mod q j (-(i:Int)) := by
    unfold Mod
    rw [Int.sub_eq_add_neg,Int.neg_neg,Int.add_comm,← Int.natCast_add,eq]
    exact Int.ofNat_dvd.mpr hn
  have v := (m.left i).right (-f i)
  rw [Int.mul_neg (i:Int) (i:Int),Int.neg_mul_neg] at v
  have z := ((v.trans (hi.2 h)).symm).scale hx
  rw [Int.mul_one] at z
  have a := (Mod.refl (e*q) ((i:Int)*j)).add z
  rw [Int.mul_add ((i:Int)*j),Int.mul_one,Int.mul_left_comm ((i:Int)*j)]
  rw [show (x+i)*(x+j) = (i:Int)*j+x*(x+n) by
    rw [← eq,Int.natCast_add,Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_add]; ac_rfl]
  exact a


theorem pairStrip (p n : Nat) (x : Int) (hn : p ∣ n) :
    strip p x n * strip p x n = prod (fun i => piece p x i * piece p x (n-i)) n := by
  have h : strip p x n = prod (fun i => piece p x (n-i)) n := by
    cases n with
    | zero => rfl
    | succ n =>
      unfold strip prod
      rw [fold,fold,Nat.sub_self,show piece p x 0 = 1 from ite_eq_left (Nat.dvd_zero _),
        show piece p x (n+1) = 1 from ite_eq_left hn,reverseFold times (piece p x)]
  conv => lhs; rhs; rw [h]
  exact joinFold times _ _ _

theorem squareRelative (l : Level p q) (hn : q ∣ n) (he : (q:Int) ∣ e)
    (hx : e ∣ x*(x+n)) :
    Mod (e*q) (strip p x n * strip p x n) (strip p 0 n * strip p 0 n) := by
  obtain ⟨f,hf⟩ := reciprocals l n
  have hs := manySquares l hn hf
  have lin := linearRel he hx (fun i => -f i) n
  have neg (k : Nat) : sum (fun i => -f i) k = -sum f k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change sum _ k + -f (k+1) = -(sum f k + f (k+1))
      rw [ih,Int.neg_add]
  rw [neg] at lin
  have m := (Mod.refl (e*q) 1).add (Mod.zero (Int.mul_dvd_mul hx (Int.dvd_neg.mpr hs)))
  rw [Int.add_zero] at m
  have v := lin.trans m
  have hp := Nat.dvd_trans l.divides hn
  rw [pairStrip _ _ _ hp,pairStrip _ _ _ hp]
  have k := v.left (prod (fun i => piece p 0 i * piece p 0 (n-i)) n)
  rw [Int.mul_one] at k
  unfold prod at k
  rw [joinFold times] at k
  refine Mod.trans ?_ k
  apply prodMod
  intro i hi hu
  exact pairRel l (Nat.add_sub_of_le hu) hn hx (hf i hi hu)

theorem stripBasic (p n : Nat) (hx : d ∣ x) :
    Mod d (strip p x n) (strip p 0 n) := by
  apply prodMod
  intro i _ _
  unfold piece
  by_cases h : p ∣ i
  · rw [ite_eq_left h,ite_eq_left h]; exact Mod.refl _ _
  · rw [ite_eq_right h,ite_eq_right h]
    exact (Mod.zero hx).add (Mod.refl _ _)

theorem relativeStrip {Q : Nat} (L : Level p Q) (l : Level p q) (hn : q ∣ n)
    (he : (q:Int) ∣ e) (hx : e ∣ x*(x+n)) (hp : (p:Int) ∣ x) (hd : e*q ∣ cube Q) :
    Mod (e*q) (strip p x n) (strip p 0 n) := by
  have z := squareRelative l hn he hx
  have u := stripBasic p n hp
  have a : UnitMod (p:Int) (strip p x n + strip p 0 n) := by
    have b := u.add (Mod.refl _ (strip p 0 n))
    rw [← Int.two_mul] at b
    have h := (L.prime.unit (small L.big (i:=2) (by decide) (by decide))).mul
      ((stripUnit L n).down (Int.dvd_trans (Int.ofNat_dvd.mpr L.divides)
        (Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_right _ _))))
    obtain ⟨i,hi⟩ := h
    exact ⟨i,(b.right i).trans hi⟩
  have aa : UnitMod (cube Q) (strip p x n + strip p 0 n) := by
    obtain ⟨i,hi⟩ := a
    have vv : ∀ y : Int, UnitMod (p:Int) y → UnitMod (cube Q) y := by
      intro y hy
      have ne : ¬ p ∣ y.natAbs := by
        intro h
        have h1 := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h)
        obtain ⟨w,hw⟩ := hy
        have h2 := (hw.symm.trans (Mod.zero (Int.dvd_trans h1 (Int.dvd_mul_right _ w)))).dvd
        exact small L.big (i:=1) (by decide) (by decide) (Int.ofNat_dvd.mp h2)
      cases Int.natAbs_eq y with
      | inl e => rw [e]; exact L.cubes _ ne
      | inr e =>
        obtain ⟨w,hw⟩ := L.cubes _ ne
        exact ⟨-w,by rw [e,Int.neg_mul_neg]; exact hw⟩
    exact vv _ ⟨i,hi⟩
  apply (aa.down hd).drop
  rw [Int.mul_sub,Int.add_mul,Int.add_mul,Int.mul_comm (strip p 0 n) (strip p x n),
    Int.add_comm (strip p x n * strip p 0 n),Int.add_sub_add_right]
  exact z
end Bala
#print axioms Bala.corrRel
#print axioms Bala.linearRel
#print axioms Bala.pairRel
#print axioms Bala.pairStrip
#print axioms Bala.squareRelative
#print axioms Bala.stripBasic
#print axioms Bala.relativeStrip
