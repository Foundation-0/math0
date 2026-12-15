module

public import Bala.Transform

@[expose] public section

namespace Bala

def delta (f : Nat → Int) : Nat → Nat → Int
  | 0, k => f k
  | j+1, k => delta f j (k+1) - delta f j k

private theorem rearrange (a b x y z : Int) :
    ((a+4)*x + b*y) - (a*(y-z)+b*z) =
      (a+4)*(x-(y-z)) + (b+4)*(y-z) := by
  rw [Int.mul_sub (a+4),Int.add_mul b,Int.mul_sub b,Int.add_mul a 4 (y-z)]
  simp only [Int.sub_eq_add_neg,Int.neg_add]
  have h (A B C D E : Int) : A+B+(-C + -D) = A+(-C + -E) + (B + -D+E) := by
    rw [show A+(-C + -E) + (B + -D+E) = (A+B+(-C + -D))+(-E+E) by ac_rfl,
      Int.add_left_neg,Int.add_zero]
  exact h _ _ _ _ _

theorem deltaDeriv (f : Nat → Int) (j k : Nat) :
    delta (deriv f) j k =
    rate (k+j)*delta f (j+1) k + 4*↑j*delta f j k := by
  induction j generalizing k with
  | zero =>
    rw [Int.natCast_zero,Int.mul_zero,Int.zero_mul,Int.add_zero]
    rfl
  | succ j ih =>
    rw [delta,ih,ih,Nat.succ_add,Nat.add_succ]
    have v (i : Nat) : rate (i+1) = rate i+4 := by
      unfold rate
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,Int.add_right_comm]
    rw [v,Int.natCast_succ,Int.mul_add,Int.mul_one]
    exact rearrange (rate (k+j)) (4*↑j) (delta f (j+1) (k+1)) (delta f j (k+1)) (delta f j k)

theorem transform (f g : Nat → Int) (h : ∀ j, g j = delta f j 0) (n : Nat) :
    F f n = G g n := by
  induction n generalizing f g with
  | zero =>
    unfold F G
    rw [termsZero,termsZero,h 0]
    rfl
  | succ n ih =>
    apply Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n))
    rw [Fstep,Gstep,ih f g h,ih (deriv f) (next g)]
    intro j
    unfold next
    rw [deltaDeriv,Nat.zero_add,h,h]

theorem reflected (M : Int) (s n : Nat) :
    B M s n (-4) = G (fun j => delta (fun k => bin M (s*k)) j 0) n := by
  rw [← transform (fun k => bin M (s*k)) _ (fun _ => rfl)]
  unfold B F
  apply termsEq
  intro i _
  unfold W
  rw [Int.mul_assoc _ (bin _ _),Int.mul_comm (bin _ _)]

theorem deltaOne (M : Int) (j k : Nat) :
    delta (fun i => bin M i) j k = bin (M-j) (k+j) := by
  induction j generalizing k with
  | zero => rw [Int.natCast_zero,Int.sub_zero]; rfl
  | succ j ih =>
    rw [delta,ih,ih,Int.natCast_succ,← Int.sub_sub,Nat.succ_add,Nat.add_succ]
    have t := Int.sub_eq_iff_eq_add.mp (pascal (M-j) (k+j))
    rw [t,Int.add_comm,Int.add_sub_cancel]

theorem reflectionOne (M : Int) (n : Nat) :
    B M 1 n (-4) = terms (fun j => (-1)^(n-j)*central (n-j)*(central j*choose M j)) n := by
  rw [reflected]
  unfold G
  apply termsEq
  intro j _
  have v : delta (fun i => bin M (1*i)) j 0 = choose M j := by
    have hh (t k : Nat) : delta (fun i => bin M (1*i)) t k = delta (fun i => bin M i) t k := by
      induction t generalizing k with
      | zero => rw [delta,delta,Nat.one_mul]
      | succ t ih => rw [delta,delta,ih,ih]
    rw [hh]
    rw [deltaOne,Nat.zero_add]
    rfl
  simp only [v]
  rfl

theorem zeroParameter (s n : Nat) : B 0 s n (-4) = alt n := by
  rw [reflected]
  have z (j k : Nat) : delta (fun i => bin 0 (s*i)) (j+1) k = 0 := by
    induction j generalizing k with
    | zero => rw [delta,delta,delta,zeroBin,zeroBin,Int.sub_self]
    | succ j ih => rw [delta,ih,ih,Int.sub_self]
  unfold G
  simp only
  have h (t : Nat) :
      terms (fun i => alt (n-i)*(central i*delta (fun k => bin 0 (s*k)) i 0)) t = alt n := by
    induction t with
    | zero => rw [termsZero,delta,zeroBin,Int.mul_one]; exact Int.mul_one _
    | succ t it => rw [termsStep,it,z,Int.mul_zero,Int.mul_zero,Int.add_zero]
  exact h _
end Bala
#print axioms Bala.deltaDeriv
#print axioms Bala.transform
#print axioms Bala.reflected
#print axioms Bala.deltaOne
#print axioms Bala.reflectionOne
#print axioms Bala.zeroParameter
#print axioms Bala.rearrange
