import Init
set_option maxRecDepth 12000
set_option maxHeartbeats 60000000
namespace Archive
-- Difference sets of the two layers and the cross edges.
def A : List Nat := [7,15,10,12,11]
def B : List Nat := [0,1,3,9]
def C : List Nat := [4,18,5,17,11]
def sums (a b : List Nat) :=
  a.flatMap fun i => b.map fun j => (i+j)%22
def diffs := sums B (B.map (22-·))
def separate (a b : List Nat) := a.all fun i => !(b.contains i)
def covers (a : List Nat) := (List.range 22).all (fun x => a.contains x)
theorem noTriangles :
    separate A (sums A A) && separate C (sums C C) && separate (A++C) diffs = true := by
  decide +kernel
theorem insertions :
    covers (A ++ sums A A ++ diffs) && covers (C ++ sums C C ++ diffs) &&
    covers (B ++ sums A B ++ sums B C) = true := by
  decide +kernel

def edge (i j : Nat) : Bool :=
  let u := min i j
  let v := max i j
  let s := if 22 ≤ u then C else if v < 22 then A else B
  s.contains ((v-u)%22)
def deletion (r : List Nat) : Bool :=
  match r with
  | x::y::l =>
     r.length == 12 && r.all (· < 44) && r.eraseDups.length == 12 &&
     edge x y && l.all (fun i => r.all fun j => !edge i j)
  | _ => false
def edits : List (List Nat) := [
 [0,7,1,4,5,6,33,34,40,41,42,43], [0,10,1,2,18,19,29,30,36,37,38,39],
 [0,11,2,3,6,19,20,30,32,38,39,40], [22,26,6,7,8,9,10,11,12,23,24,25],
 [22,27,1,9,10,14,15,28,29,30,42,43], [22,33,1,3,5,6,7,9,35,41,42,43],
 [0,22,1,4,9,17,18,28,30,36,37,38], [0,23,2,5,18,19,21,26,29,32,35,38],
 [0,25,5,13,14,18,19,24,26,32,33,34], [0,31,2,3,4,5,21,32,38,39,40,41]]
theorem deleteRepresentatives : edits.all deletion = true := by decide +kernel

-- Reachability in the semidirect product of two cyclic groups.
def mul (a b t i j : Nat) :=
  ((i/b + t^(i%b)*(j/b))%a)*b + (i+j)%b
def bits (s : List Nat) := s.foldl (fun n i => n ||| (1 <<< i)) 0
def grow (a b t : Nat) (s l : List Nat) :=
  l.flatMap fun x => (0::s).map fun y => mul a b t x y
def diameterThree (a b t d : Nat) (s : List Nat) :=
  let two := grow a b t s (0::s)
  let full := 2^(a*b)-1
  (t^b%a == 1) && (s.length == d) && (s.eraseDups.length == d) &&
    s.all (fun x => (0 < x && x < a*b) && s.any fun y =>
      mul a b t x y == 0 && mul a b t y x == 0) &&
    bits two != full && bits (grow a b t s two) == full
theorem diameter420 : diameterThree 35 12 2 10 [263, 337, 13, 215, 60, 360, 1, 11, 101, 319] = true := by decide +kernel
theorem diameter981 : diameterThree 109 9 45 14 [617, 913, 166, 590, 766, 863, 709, 902, 11, 583, 658, 800, 25, 830] = true := by decide +kernel
end Archive
