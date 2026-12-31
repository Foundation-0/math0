import K9
open Check
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Three
def one (x y z : Bool) := (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

def partition (n r s t : Nat) :=
  all (fun i => all (fun j => Nat.beq i j || one (adj n r i j) (adj n s i j) (adj n t i j))
    (vertices n)) (vertices n)

def Paint (n : Nat) (a b c : Graph) :=
  Simple n a ∧ Simple n b ∧ Simple n c ∧
  ∀ i j, i < n → j < n → i ≠ j → one (a i j) (b i j) (c i j) = true

theorem painted {n r s t : Nat} (h : partition n r s t = true)
    (a : reflected n r = true) (b : reflected n s = true) (c : reflected n t = true) :
    Paint n (adj n r) (adj n s) (adj n t) := by
  refine ⟨simple a, simple b, simple c, ?_⟩
  intro i j hi hj ne
  have z := every (every h i (below hi)) j (below hj)
  cases e : Nat.beq i j with
  | true => exact False.elim (ne (Nat.eq_of_beq_eq_true e))
  | false => rw [e] at z; exact z

def tiny : List Nat → Bool
  | [] => true
  | _ :: xs => short xs

theorem three {x y z : Nat} {xs : List Nat} (h : tiny xs = true)
    (a : x ∈ xs) (b : y ∈ xs) (c : z ∈ xs) (p : x ≠ y) (q : x ≠ z) (r : y ≠ z) : False := by
  cases xs with
  | nil => cases a
  | cons v vs =>
    cases a with
    | head =>
      cases b with
      | head => exact p rfl
      | tail _ b =>
        cases c with
        | head => exact q rfl
        | tail _ c => exact r (two h b c)
    | tail _ a =>
      cases b with
      | tail _ b => exact p (two h a b)
      | head =>
        cases c with
        | head => exact r rfl
        | tail _ c => exact q (two h a c)

def pairTest (n : Nat) (g : Graph) (twoTips : Bool) :=
  all (fun i => all (fun j => Nat.beq i j ||
    (if twoTips then short else tiny) (keep (g j) (keep (g i) (vertices n)))) (vertices n)) (vertices n)

def Square (n : Nat) (g : Graph) :=
  ∀ i j a b, i < n → j < n → a < n → b < n → i ≠ j → a ≠ b →
    g i a = true → g j a = true → g i b = true → g j b = true → False

def Pair (n : Nat) (g : Graph) :=
  ∀ i j x y z, i < n → j < n → x < n → y < n → z < n → i ≠ j → x ≠ y → x ≠ z → y ≠ z →
    g i x = true → g i y = true → g i z = true →
    g j x = true → g j y = true → g j z = true → False

theorem dropEq {x y : Nat} {b : Bool} (ne : x ≠ y) (h : (Nat.beq x y || b) = true) :
    b = true := by
  cases e : Nat.beq x y with
  | true => exact False.elim (ne (Nat.eq_of_beq_eq_true e))
  | false => rw [e] at h; exact h

theorem squareOK {n : Nat} {g : Graph} (h : pairTest n g true = true) : Square n g := by
  intro i j a b hi hj ha hb ne nab ia ja ib jb
  have l := dropEq ne (every (every h i (below hi)) j (below hj))
  exact nab (two l (kept (kept (below ha) ia) ja) (kept (kept (below hb) ib) jb))

theorem pairOK {n : Nat} {g : Graph} (h : pairTest n g false = true) : Pair n g := by
  intro i j x y z hi hj hx hy hz ne p q r ix iy iz jx jy jz
  have l := dropEq ne (every (every h i (below hi)) j (below hj))
  exact three l (kept (kept (below hx) ix) jx) (kept (kept (below hy) iy) jy)
    (kept (kept (below hz) iz) jz) p q r

def Triple (n : Nat) (g : Graph) :=
  ∀ i j k x y z, i < n → j < n → k < n → x < n → y < n → z < n →
    i ≠ j → i ≠ k → j ≠ k → x ≠ y → x ≠ z → y ≠ z →
    g i x = true → g i y = true → g i z = true →
    g j x = true → g j y = true → g j z = true →
    g k x = true → g k y = true → g k z = true → False

def tripRow (n : Nat) (g : Graph) (i : Nat) :=
  all (fun j => Nat.beq i j || all (fun k => Nat.beq i k || (Nat.beq j k ||
    tiny (keep (g k) (keep (g j) (keep (g i) (vertices n)))))) (vertices n)) (vertices n)

theorem tripOK {n : Nat} {g : Graph} (h : all (tripRow n g) (vertices n) = true) :
    Triple n g := by
  intro i j k x y z hi hj hk hx hy hz ij ik jk p q r ix iy iz jx jy jz kx ky kz
  have l := dropEq ij (every (every h i (below hi)) j (below hj))
  have m := dropEq jk (dropEq ik (every l k (below hk)))
  exact three m (kept (kept (kept (below hx) ix) jx) kx)
    (kept (kept (kept (below hy) iy) jy) ky) (kept (kept (kept (below hz) iz) jz) kz) p q r
end Three
#print axioms Three.tripOK
