module

public import Bala.Arithmetic

@[expose] public section

namespace Bala

def fold (op : Int → Int → Int) (z : Int) (f : Nat → Int) : Nat → Int
  | 0 => z
  | n+1 => op (fold op z f n) (f (n+1))
abbrev sum := fold (· + ·) 0
abbrev prod := fold (· * ·) 1

structure Mon (op : Int → Int → Int) (z : Int) : Prop where
  assoc (x y t) : op (op x y) t = op x (op y t)
  comm (x y) : op x y = op y x
  last (x) : op x z = x
theorem plus : Mon (· + ·) 0 := ⟨Int.add_assoc,Int.add_comm,Int.add_zero⟩
theorem times : Mon (· * ·) 1 := ⟨Int.mul_assoc,Int.mul_comm,Int.mul_one⟩
section
variable {op : Int → Int → Int} {z : Int} (l : Mon op z)
include l
theorem append (f : Nat → Int) (a b : Nat) :
    fold op z f (a+b) = op (fold op z f a) (fold op z (fun i => f (a+i)) b) := by
  induction b with
  | zero => exact (l.last _).symm
  | succ b ih =>
    rw [Nat.add_succ, fold, ih, fold, l.assoc,Nat.add_succ a b]
theorem reverseFold (f : Nat → Int) (n : Nat) :
    fold op z f n = fold op z (fun i => f (n+1-i)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm n 1, append l _ 1 n, Nat.add_comm 1 n, fold,
        fold, fold, l.comm z, l.last, l.comm (f 1), ih]
    rw [Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel_left]
    have aux (i) (hi : i ≤ n) : 1+(n+1-i) = n+1+1-i := by
      rw [Nat.add_comm 1, Nat.succ_sub (Nat.le.step hi)]
    have eq (k) (hk : k ≤ n) :
        fold op z (fun i => f (1+(n+1-i))) k =
        fold op z (fun i => f (n+1+1-i)) k := by
      induction k with
      | zero => rfl
      | succ k ik => rw [fold,fold,ik (Nat.le_of_succ_le hk),aux _ hk]
    rw [eq n (Nat.le_refl _)]
theorem joinFold (f g : Nat → Int) (n : Nat) :
    op (fold op z f n) (fold op z g n) = fold op z (fun i => op (f i) (g i)) n := by
  induction n with
  | zero => exact l.last _
  | succ n ih =>
    rw [fold,fold,fold,← ih,l.assoc,l.assoc,← l.assoc (f _),l.comm (f _),l.assoc]
theorem pairFold (f : Nat → Int) (n : Nat) :
    fold op z f (n+n) = fold op z (fun i => op (f i) (f (n+n+1-i))) n := by
  rw [append l,reverseFold l (fun i => f (n+i)),joinFold l]
  have eq (k) (hk : k ≤ n) :
      fold op z (fun i => op (f i) (f (n+(n+1-i)))) k =
      fold op z (fun i => op (f i) (f (n+n+1-i))) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [fold,fold,ih (Nat.le_of_succ_le hk),← Nat.add_sub_assoc (Nat.le.step hk),Nat.add_succ n n]
  exact eq n (Nat.le_refl _)
end
theorem foldEq {op : Int → Int → Int} {z : Int} {f g : Nat → Int} {n : Nat}
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) : fold op z f n = fold op z g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fold, fold, ih (fun i hi he => h i hi (Nat.le.step he)), h _ (Nat.succ_pos _) (Nat.le_refl _)]

theorem sumMod {d : Int} {f g : Nat → Int} {n : Nat}
    (h : ∀ i, 0 < i → i ≤ n → Mod d (f i) (g i)) : Mod d (sum f n) (sum g n) := by
  induction n with
  | zero => exact Mod.refl _ _
  | succ n ih => exact (ih (fun i hi he => h i hi (Nat.le.step he))).add (h _ (Nat.succ_pos _) (Nat.le_refl _))

theorem sumLeft (x : Int) (f : Nat → Int) (n : Nat) :
    x * sum f n = sum (fun i => x*f i) n := by
  induction n with
  | zero => exact Int.mul_zero _
  | succ n ih =>
    change x * (sum f n + _) = sum _ n + _
    rw [Int.mul_add,ih]

theorem paritySum (f : Nat → Int) (n : Nat) :
    sum f (n+n) = sum (fun i => f (2*i-1)) n + sum (fun i => f (2*i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_add, Nat.add_succ]
    change sum f (n+n) + f (n+n+1) + f (n+n+1+1) =
      (sum _ n + f (2*(n+1)-1)) + (sum _ n + f (2*(n+1)))
    rw [ih,Nat.two_mul, show n+1+(n+1) = n+n+1+1 by rw [Nat.succ_add n (n+1),Nat.add_succ n n], Nat.succ_sub_one]
    rw [Int.add_right_comm _ (sum _ n),Int.add_assoc]
end Bala
#print axioms Bala.plus
#print axioms Bala.times
#print axioms Bala.append
#print axioms Bala.reverseFold
#print axioms Bala.joinFold
#print axioms Bala.pairFold
#print axioms Bala.foldEq
#print axioms Bala.sumMod
#print axioms Bala.sumLeft
#print axioms Bala.paritySum
