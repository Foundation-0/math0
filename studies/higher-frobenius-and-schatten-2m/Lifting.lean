import TreeLaw

/-! The inverse and every digit of the lift are executable integer expressions. -/
namespace Higher

def LocalLaw (p W : Nat) (A : Int) (f : Int → Int) :=
  ¬ (p:Int) ∣ A ∧ ∀ x y, Mod p x y →
    ∃ t : Int, f x - f y = (p:Int)^W*(x-y)*(A+p*t)

theorem polynomial_law {p d : Nat} {a : Coeff} {c : Int} (hd : Derivative p d a c) :
    LocalLaw p 0 c (value d a) := by
  refine ⟨hd.2.1,fun x y h => ?_⟩
  obtain ⟨J,hJ⟩ := derivative_remainder hd
  obtain ⟨q,hq⟩ := h
  let G := polynomial d a
  let R := taylor2 G [x-y]
  have H := eval_taylor2 G (polyConst (x-y)) y
  rw [eval_comp,eval_add,eval_polyX,eval_const,show y+(x-y) = x by omega,hJ] at H
  refine ⟨eval J y + q*eval R y,?_⟩
  rw [Int.pow_zero]
  change eval G x - eval G y = _
  change eval G x = eval G y + (x-y)*(c+p*eval J y) + (x-y)*(x-y)*eval R y at H
  grind

theorem tree_law {p d : Nat} (hp : IsPrime p) {T : Tree} (h : valid p d T) :
    LocalLaw p (weight T) (unit T*slope T) (eval (difference p d T)) := by
  obtain ⟨Q,hQ⟩ := rightmost_law hp h
  obtain ⟨hc,hs⟩ := polynomial_law (data_last h)
  refine ⟨prime_not_dvd_mul hp (unit_good hp h) hc,fun x y hm => ?_⟩
  obtain ⟨t,ht⟩ := hs x y hm
  rw [Int.pow_zero] at ht
  refine ⟨unit T*t + eval (divDiffPoly Q y) x,?_⟩
  rw [hQ,hQ]
  have := eval_divDiffPoly Q y x
  grind

theorem isometry {p W e : Nat} (hp : IsPrime p) {A u z w : Int} {f : Int → Int}
    (h : LocalLaw p W A f) (he : pValDiv p e (z-w)) :
    pValDiv p (W+1+e) (f (u+p*z) - f (u+p*w)) := by
  obtain ⟨t,ht⟩ := h.2 (u+p*z) (u+p*w) ⟨z-w,by grind⟩
  have hu : Mod p (A+p*t) A := ⟨t,by omega⟩
  have hval := (pValDiv_iff_unit hp (e := W+1)
    (n := (p:Int)^(W+1)*(A+p*t))).mpr ⟨A+p*t,rfl,fun e => h.1 (hu.dvd.mp e)⟩
  rw [ht,show (p:Int)^W*(u+p*z-(u+p*w))*(A+p*t) =
    (p:Int)^(W+1)*(A+p*t)*(z-w) by rw [Int.pow_succ]; grind]
  exact pValDiv_mul hp hval he

theorem inverse_fermat {p : Nat} (hp : IsPrime p) {A : Int} (hu : ¬ (p:Int) ∣ A) :
    Mod p (A*A^(p-2)) 1 := by
  have hm : (p:Int) ∣ A*(A*A^(p-2)-1) := by
    have H := fermat_little_int hp A
    have e : A^p = A^(p-2)*A*A := by
      have he : (p-2).succ.succ = p := by have := hp.1; omega
      rw [← Int.pow_succ,← Int.pow_succ,he]
    rw [e] at H
    rwa [show A*(A*A^(p-2)-1) = A^(p-2)*A*A-A by grind]
  exact (prime_dvd_mul_int hp hm).resolve_left hu

def digit (p : Nat) (A R : Int) : Nat := ((-R * A^(p-2)) % p).toNat

theorem digit_spec {p : Nat} (hp : IsPrime p) {A : Int} (hu : ¬ (p:Int) ∣ A) (R : Int) :
    digit p A R < p ∧ (p:Int) ∣ (digit p A R:Int)*A+R := by
  let v := -R*A^(p-2)
  have hn := Int.emod_nonneg v (by have := hp.1; omega : (p:Int) ≠ 0)
  have hl := Int.emod_lt_of_pos v (by have := hp.1; omega : (0:Int) < p)
  have hd : (digit p A R:Int) = v % p := by change (↑(v % p).toNat:Int) = _; omega
  have hm := Int.emod_add_mul_ediv v p
  obtain ⟨s,hs⟩ := inverse_fermat hp hu
  refine ⟨by omega,-R*s-(v/p)*A,?_⟩
  unfold v at *
  grind

def lift (p W : Nat) (A : Int) (f : Int → Int) (u y : Int) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let z := lift p W A f u y k
    let R := (f (u+p*(z:Int))-y)/(p:Int)^(W+1+k)
    z + digit p A R * p^k

def Hits (p W k : Nat) (f : Int → Int) (u y : Int) (z : Nat) :=
  z < p^k ∧ (p:Int)^(W+1+k) ∣ (f (u+p*(z:Int))-y)

theorem lift_correct {p W : Nat} (hp : IsPrime p) {A : Int} {f : Int → Int}
    (h : LocalLaw p W A f) {u y : Int} (h0 : (p:Int)^(W+1) ∣ f u-y) (k : Nat) :
    Hits p W k f u y (lift p W A f u y k) := by
  induction k with
  | zero => simpa [Hits,lift] using h0
  | succ k ih =>
    let z := lift p W A f u y k
    let E := W+1+k
    let x := u+p*(z:Int)
    let R := (f x-y)/(p:Int)^E
    have hr : f x-y = (p:Int)^E*R := by
      rw [Int.mul_comm]; exact (Int.ediv_mul_cancel ih.2).symm
    let b := digit p A R
    obtain ⟨hb,j,hj⟩ := digit_spec hp h.1 R
    change (b:Int)*A+R = (p:Int)*j at hj
    let z' := z + b*p^k
    let x' := u+p*(z':Int)
    have dx : x'-x = (p:Int)*((b:Int)*p^k) := by
      simp only [x',x,z',Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
      grind
    obtain ⟨t,ht⟩ := h.2 x' x ⟨_,dx⟩
    have hs : f x'-f x = (p:Int)^E*((b:Int)*(A+p*t)) := by
      rw [ht,dx,show (p:Int)^E = (p:Int)^W*p*p^k by unfold E; rw [Int.pow_add,Int.pow_succ]]
      grind
    change Hits p W (k+1) f u y z'
    constructor
    · have hz : z < p^k := ih.1
      have hn := Nat.mul_le_mul_right (p^k) (show b+1 ≤ p from hb)
      rw [Nat.succ_mul] at hn
      unfold z'
      rw [Nat.pow_succ,Nat.mul_comm (p^k) p]
      omega
    · refine ⟨j+(b:Int)*t,?_⟩
      change f x'-y = (p:Int)^(E+1)*_
      rw [Int.pow_succ,show f x'-y = (f x'-f x)+(f x-y) by omega,hs,hr]
      grind


theorem cancel_unit {p : Nat} (hp : IsPrime p) {K : Int} (hu : ¬ (p:Int) ∣ K)
    (k : Nat) (X : Int) (h : (p:Int)^k ∣ X*K) : (p:Int)^k ∣ X := by
  induction k generalizing X with
  | zero => exact ⟨X,by simp⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := h
    rw [Int.pow_succ] at hq
    have hm : (p:Int) ∣ X*K := ⟨(p:Int)^k*q,by grind⟩
    obtain ⟨u,he⟩ := (prime_dvd_mul_int hp hm).resolve_right hu
    have hh : (p:Int)^k ∣ u*K := by
      refine ⟨q,?_⟩
      apply Int.eq_of_mul_eq_mul_left (by have := hp.1; omega : (p:Int) ≠ 0)
      grind
    obtain ⟨v,hv⟩ := ih u hh
    exact ⟨v,by rw [he,hv,Int.pow_succ]; grind⟩

theorem unique_hit {p W k z w : Nat} (hp : IsPrime p) {A u y : Int} {f : Int → Int}
    (h : LocalLaw p W A f) (hz : Hits p W k f u y z) (hw : Hits p W k f u y w) :
    z = w := by
  obtain ⟨lz,r,hr⟩ := hz
  obtain ⟨lw,s,hs⟩ := hw
  obtain ⟨t,ht⟩ := h.2 (u+p*(z:Int)) (u+p*(w:Int)) ⟨(z:Int)-w,by grind⟩
  have hu : Mod p (A+p*t) A := ⟨t,by omega⟩
  have hd : (p:Int)^k ∣ ((z:Int)-w)*(A+p*t) := by
    refine ⟨r-s,?_⟩
    apply pow_cancel_dvd (prime_pos hp) (e := W+1)
    rw [Int.pow_add,Int.pow_succ] at hr hs
    rw [Int.pow_succ]
    grind
  obtain ⟨q,hq⟩ := cancel_unit hp (fun e => h.1 (hu.dvd.mp e)) k _ hd
  rw [← Int.natCast_pow] at hq
  by_cases hq' : 1 ≤ q
  · have := Int.mul_le_mul_of_nonneg_left hq' (Int.natCast_nonneg (p^k)); omega
  · by_cases hq'' : q ≤ -1
    · have := Int.mul_le_mul_of_nonneg_left hq'' (Int.natCast_nonneg (p^k)); omega
    · rw [show q = 0 by omega,Int.mul_zero] at hq; omega

theorem hensel {p W : Nat} (hp : IsPrime p) {A : Int} {f : Int → Int}
    (h : LocalLaw p W A f) {u y : Int} (h0 : (p:Int)^(W+1) ∣ f u-y) (k z : Nat) :
    Hits p W k f u y z ↔ z = lift p W A f u y k := by
  have hh := lift_correct hp h h0 k
  exact ⟨fun hz => unique_hit hp h hz hh,fun e => e.symm ▸ hh⟩

theorem tree_hensel {p d : Nat} (hp : IsPrime p) {T : Tree} (h : valid p d T)
    {u y : Int} (h0 : (p:Int)^(weight T+1) ∣ eval (difference p d T) u-y) (k z : Nat) :
    Hits p (weight T) k (eval (difference p d T)) u y z ↔
    z = lift p (weight T) (unit T*slope T) (eval (difference p d T)) u y k :=
  hensel hp (tree_law hp h) h0 k z

theorem lift_witness :
    lift 5 0 1 (fun x => 1+x+x^10) 1 8 4 = 116 ∧
    Hits 5 0 4 (fun x => 1+x+x^10) 1 8 116 := by
  constructor
  · decide +kernel
  · unfold Hits; decide +kernel

end Higher
