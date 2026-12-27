import Init

namespace Astra

structure Tile (R : Type) where
  a : R
  b : R
  c : R
  d : R

inductive Op where | add | sub | mul
abbrev Gate := Op × Nat × Nat
open Op

-- Wires 0..7 are A then B. Read by stack offset (0 = newest), then push.
def program : List Gate := [
  (add,7,5), (sub,8,5), (sub,8,7), (sub,2,7), (sub,0,10),
  (add,8,7), (add,8,7), (add,8,7), (add,11,9), (add,3,1),
  (mul,5,0), (mul,17,14), (mul,9,6), (mul,20,6),
  (mul,10,14), (mul,13,7), (mul,15,6), (mul,12,8),
  (add,6,4), (add,0,4), (sub,7,0), (sub,1,5), (add,1,5),
  (sub,5,2), (sub,0,13), (sub,8,3), (sub,0,8)]

def outputs : Tile Nat := ⟨4,5,2,0⟩

-- At each wire record its kind. 1 is A-linear, 2 B-linear, 3 bilinear.
-- Invalid operands or references reject the certificate.
def inspect : List Gate → List Nat → Nat → Nat → Option (Nat × Nat)
  | [], tags, m, s =>
    if [outputs.a,outputs.b,outputs.c,outputs.d].all (fun i => tags.getD i 0 == 3)
    then some (m,s) else none
  | (op,i,j)::rest, tags, m, s =>
    let x := tags.getD i 0
    let y := tags.getD j 0
    match op with
    | mul => if x == 1 && y == 2 then inspect rest (3 :: tags) (m+1) s else none
    | _ => if x != 0 && x == y then inspect rest (x :: tags) m (s+1) else none

theorem bilinear_cost :
    inspect program [2,2,2,2,1,1,1,1] 0 0 = some (8,19) := by decide

section
variable {R : Type} [Lean.Grind.CommRing R]

def step (v : List R) (g : Gate) : List R :=
  let x := v.getD g.2.1 0
  let y := v.getD g.2.2 0
  (match g.1 with | add => x+y | sub => x-y | mul => x*y) :: v

def run (A B : Tile R) : Tile R :=
  let v := program.foldl step [B.d,B.c,B.b,B.a,A.d,A.c,A.b,A.a]
  ⟨v.getD outputs.a 0, v.getD outputs.b 0, v.getD outputs.c 0, v.getD outputs.d 0⟩

def direct (x y : Tile R) : Tile R :=
  ⟨x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d,
   x.a*y.b+x.b*y.a+x.c*y.d+x.d*y.c,
   x.a*y.c+x.b*y.d+x.c*y.a+x.d*y.b,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩

def fast (x y : Tile R) : Tile R :=
  let ac := x.a+x.c
  let ad := x.a-x.d
  let bc := x.b-x.c
  let acd := ac-x.d
  let alt := acd-x.b
  let ef := y.a+y.b
  let fg := y.b+y.c
  let gh := y.c+y.d
  let eg := y.a+y.c
  let all := ef+gh
  let s := x.b*y.a + x.a*fg + acd*y.d
  let t := bc*ef-s
  let u := s-ad*gh
  let v := ac*all
  let w := alt*eg
  ⟨t+v, u, w-t-alt*all, v-u-w⟩

set_option maxRecDepth 4096 in
theorem decode (A B : Tile R) : run A B = fast A B := by rfl

theorem tile_identity (A B : Tile R) : run A B = direct A B := by
  rw [decode]
  unfold fast direct
  dsimp only
  congr 1 <;> grind

def walsh (x : Tile R) : Tile R :=
  ⟨x.a+x.b+(x.c+x.d), x.a-x.b+(x.c-x.d),
   x.a+x.b-(x.c+x.d), x.a-x.b-(x.c-x.d)⟩

def pointwise (x y : Tile R) : Tile R :=
  ⟨x.a*y.a,x.b*y.b,x.c*y.c,x.d*y.d⟩

theorem walsh_fusion (A B : Tile R) :
    walsh (run A B) = pointwise (walsh A) (walsh B) := by
  rw [tile_identity]
  unfold direct pointwise walsh
  dsimp only
  congr 1 <;> grind
end

theorem integers (A B : Tile Int) : run A B = direct A B := tile_identity A B

-- q = squared first coordinate, r = remaining squared mass. In a midrise
-- 4-bit block q <= 225, r >= d-1. Cross multiplication avoids square roots.
theorem axis_bound (q r d : Nat) (hq : q ≤ 225) (hr : d ≤ r+1) :
    (224+d)*q ≤ 225*(q+r) := by
  have h := Nat.mul_le_mul_right q hr
  have h' := Nat.mul_le_mul_left r hq
  rw [Nat.add_mul, Nat.one_mul] at h
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm r 225] at *
  omega

-- For d=16 every such word has axis cosine < 969/1000, so the
-- squared chord at that axis exceeds 31/500, also after any fixed rotation.
theorem lut16_axis (q r : Nat) (hq : q ≤ 225) (hr : 15 ≤ r) :
    1000^2*q < 969^2*(q+r) := by
  have h := axis_bound q r 16 hq (by omega)
  simp only [Nat.mul_add, Nat.add_mul] at *
  omega

#print axioms bilinear_cost
#print axioms decode
#print axioms tile_identity
#print axioms walsh_fusion
#print axioms integers
#print axioms axis_bound
#print axioms lut16_axis
-- Every offset other than the first contributes at least one square.
theorem tail_mass (xs : List Nat) (h : ∀ x ∈ xs, 1 ≤ x) :
    xs.length ≤ (xs.map (fun x => x*x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxx := Nat.mul_le_mul hx hx
    have rest := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem lut16_word (a : Nat) (xs : List Nat)
    (size : xs.length = 15) (ha : a ≤ 15) (h : ∀ x ∈ xs, 1 ≤ x) :
    1000^2*(a*a) < 969^2*(a*a + (xs.map (fun x => x*x)).sum) := by
  exact lut16_axis _ _ (Nat.mul_le_mul ha ha) (size ▸ tail_mass xs h)

#print axioms tail_mass
#print axioms lut16_word

-- Columns reduced modulo two, with the first row in the least significant bit.
-- A linear stage must create each non-input mask on some addition wire.
def uMask : List Nat := [15,2,6,1,13,9,5,15]
def vMask : List Nat := [15,1,3,6,8,12,15,5]
def wMask : List Nat := [4,15,5,15,15,10,9,12]

def needs (xs : List Nat) : List Nat :=
  (xs.filter (fun x => ![0,1,2,4,8].contains x)).eraseDups

-- u, v and wt list the gate results in the two forward input circuits
-- and the transposed output circuit. The edge count for reversing an
-- eight-input, four-output addition circuit with no unused wires is
-- wt.length + 8 = post + 4.
theorem fixed_factor_floor (u v wt : List Nat) (post : Nat)
    (hu : needs uMask ⊆ u) (hv : needs vMask ⊆ v) (hw : needs wMask ⊆ wt)
    (edges : wt.length + 8 = post + 4) :
    19 ≤ u.length + v.length + post := by
  have a := List.Nodup.length_le_of_subset (show (needs uMask).Nodup by decide) hu
  have b := List.Nodup.length_le_of_subset (show (needs vMask).Nodup by decide) hv
  have c := List.Nodup.length_le_of_subset (show (needs wMask).Nodup by decide) hw
  change 5 ≤ u.length at a
  change 5 ≤ v.length at b
  change 5 ≤ wt.length at c
  omega

#print axioms fixed_factor_floor
end Astra
