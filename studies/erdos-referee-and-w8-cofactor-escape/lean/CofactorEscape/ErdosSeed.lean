import Init

namespace ErdosSeed

abbrev Point := Nat × Nat × Nat

def middle : List (Nat × Nat) :=
  [(0,2), (1,0),
   (2,2), (2,3), (2,4), (2,5), (2,6),
   (4,1), (4,3), (4,4), (4,5), (4,6), (4,9),
   (5,2), (5,4), (5,6), (5,8),
   (6,3), (6,5), (6,6), (6,8),
   (7,4), (7,6), (7,8), (7,10),
   (8,3), (8,5), (8,8),
   (9,8), (10,6)]

def caps : List (Nat × Nat) :=
  [(5,5), (7,5), (5,7), (3,3)]

def liftLayer (z : Nat) (a : List (Nat × Nat)) :
    List Point :=
  a.map (fun p => (p.1, p.2, z))

def seed : List Point :=
  liftLayer 1 middle ++
  liftLayer 0 caps ++
  liftLayer 2 caps

def pointKey (p : Point) : Nat :=
  p.1 + 11 * p.2.1 + 121 * p.2.2

def absDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

def orientedCode (p q : Point) : Nat :=
  let dx := absDiff p.1 q.1
  let dy := absDiff p.2.1 q.2.1
  let dz := absDiff p.2.2 q.2.2
  let g := Nat.gcd dx (Nat.gcd dy dz)
  let x := (10 * g + p.1 - q.1) / g
  let y := (10 * g + p.2.1 - q.2.1) / g
  let z := (2 * g + p.2.2 - q.2.2) / g
  x + 21 * y + 441 * z

def dirCode (p q : Point) : Nat :=
  if pointKey p < pointKey q then
    orientedCode q p
  else
    orientedCode p q

def rowMask (p : Point) (rest : List Point) : Nat :=
  rest.foldl
    (fun acc q =>
      Nat.lor acc (Nat.shiftLeft 1 (dirCode p q)))
    0

def lossMask : List Point → Nat
  | [] => 0
  | p :: rest =>
    Nat.xor (rowMask p rest) (lossMask rest)

def inBox (p : Point) : Bool :=
  (p.1 ≤ 10) && (p.2.1 ≤ 10) && (p.2.2 ≤ 2)

def seedCertificate : Bool :=
  (seed.length == 38) &&
  (seed.eraseDups.length == 38) &&
  seed.all inBox &&
  (lossMask seed == 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_certificate :
    seedCertificate = true := by
  decide +kernel

theorem count_implication
    (n d s w exterior err : Nat)
    (capacity :
      8 * d + exterior ≤ n + 2 * s + 8 * err)
    (sparse :
      s ≤ 3 * w + err)
    (rank :
      6 * w ≤ exterior + 6 * err) :
    8 * d ≤ n + 16 * err := by
  omega

theorem sampling_constants :
    7 * 64 ^ 2 < 64 ^ 3 ∧
    64 ^ 3 < 64 ^ 6 := by
  decide

theorem construction_count (d : Nat) (hd : 2 ≤ d) :
    30 + 8 * (d - 2) = 8 * d + 14 := by
  omega

end ErdosSeed
