import CliffordT.Cyclotomic

/-!
# Gate lists, exact amplitudes and resource counts

A basis state of `n` wires is a natural number `x < 2^n`; wire `i` is bit `i`.
`amp n gs x y` is the matrix entry `⟨y| U |x⟩`, where `U` applies the literal gate
list `gs` in list order.
-/

namespace CliffordT
open ZOmega

inductive Gate where
  | h (w : Nat)
  | x (w : Nat)
  | cx (c t : Nat)
  | t (w : Nat)
  | tdg (w : Nat)
  | s (w : Nat)
  | sdg (w : Nat)
  | z (w : Nat)
  | ccz (a b c : Nat)
deriving DecidableEq, Repr

/-- Operand list of a gate. -/
def Gate.wires : Gate → List Nat
  | .h w | .x w | .t w | .tdg w | .s w | .sdg w | .z w => [w]
  | .cx c q => [c, q]
  | .ccz a b c => [a, b, c]

/-- `x` with bit `w` replaced by `b`. -/
def setBit (x w : Nat) (b : Bool) : Nat :=
  if x.testBit w = b then x else x ^^^ 2 ^ w

/-- Diagonal factor `ω^k` on the branch where `b` holds. -/
def phase (b : Bool) (k : Nat) : ZOmega := if b then omegaPow k else 1

/-- Numerator of `⟨y| U |x⟩` over `√2^(number of h gates)`, by expanding the first gate. -/
def num : List Gate → Nat → Nat → ZOmega
  | [], x, y => if x = y then 1 else 0
  | .h w :: gs, x, y =>
      num gs (setBit x w false) y + sgn (x.testBit w) * num gs (setBit x w true) y
  | .x w :: gs, x, y => num gs (x ^^^ 2 ^ w) y
  | .cx c t :: gs, x, y => num gs (if x.testBit c then x ^^^ 2 ^ t else x) y
  | .t w :: gs, x, y => phase (x.testBit w) 1 * num gs x y
  | .tdg w :: gs, x, y => phase (x.testBit w) 7 * num gs x y
  | .s w :: gs, x, y => phase (x.testBit w) 2 * num gs x y
  | .sdg w :: gs, x, y => phase (x.testBit w) 6 * num gs x y
  | .z w :: gs, x, y => phase (x.testBit w) 4 * num gs x y
  | .ccz a b c :: gs, x, y =>
      phase (x.testBit a && x.testBit b && x.testBit c) 4 * num gs x y

/-- Number of Hadamard gates. -/
def hCount : List Gate → Nat
  | [] => 0
  | .h _ :: gs => hCount gs + 1
  | _ :: gs => hCount gs

/-- The exact amplitude `⟨y| U |x⟩ ∈ ℚ(ω)` of the gate list `gs` on `n` wires. -/
def amp (_n : Nat) (gs : List Gate) (x y : Nat) : QOmega :=
  divSqrt2Pow (num gs x y) (hCount gs)

/-- Operands are in range and pairwise distinct. -/
def Gate.valid (n : Nat) (g : Gate) : Bool :=
  g.wires.all (fun w => Nat.blt w n) &&
  match g with
  | .cx c q => !Nat.beq c q
  | .ccz a b c => !Nat.beq a b && !Nat.beq a c && !Nat.beq b c
  | _ => true

def Gate.isPhysical : Gate → Bool
  | .ccz _ _ _ => false
  | _ => true

def wellFormed (n : Nat) (gs : List Gate) : Prop := gs.all (Gate.valid n) = true

/-- Well formed and using only `h, x, cx, t, tdg, s, sdg, z`. -/
def physical (n : Nat) (gs : List Gate) : Prop :=
  gs.all (fun g => Gate.valid n g && g.isPhysical) = true

instance (n gs) : Decidable (wellFormed n gs) := inferInstanceAs (Decidable (_ = _))
instance (n gs) : Decidable (physical n gs) := inferInstanceAs (Decidable (_ = _))

def Gate.isT : Gate → Bool
  | .t _ | .tdg _ => true
  | _ => false

def Gate.isCX : Gate → Bool
  | .cx _ _ => true
  | _ => false

/-- Gates that are not unitary.  The syntax has no measurement or reset constructor. -/
def Gate.isMeasurement : Gate → Bool
  | .h _ | .x _ | .cx _ _ | .t _ | .tdg _ | .s _ | .sdg _ | .z _ | .ccz _ _ _ => false

def measurements (gs : List Gate) : Nat := gs.countP Gate.isMeasurement

/-- Largest clock among the wires `ws`; the clock list starts at wire `i`. -/
def maxClock (ws : List Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, c :: cs => if ws.any (Nat.beq i) then Nat.max c (maxClock ws (i + 1) cs)
                  else maxClock ws (i + 1) cs

/-- Set the clock of every wire in `ws` to `v`. -/
def setClocks (ws : List Nat) (v : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, c :: cs => (if ws.any (Nat.beq i) then v else c) :: setClocks ws v (i + 1) cs

/-- One gate: every incident clock becomes the incident maximum, plus one for `t`/`tdg`. -/
def tick (cs : List Nat) (g : Gate) : List Nat :=
  setClocks g.wires (maxClock g.wires 0 cs + if g.isT then 1 else 0) 0 cs

def maxList : List Nat → Nat
  | [] => 0
  | c :: cs => Nat.max c (maxList cs)

/-- T depth from wire clocks that all start at zero. -/
def tDepth (n : Nat) (gs : List Gate) : Nat :=
  maxList (gs.foldl tick (List.replicate n 0))

/-- Number of wires used beyond the first `n`. -/
def extraWires (n : Nat) (gs : List Gate) : Nat :=
  maxList (gs.map (fun g => maxList (g.wires.map (· + 1)))) - n

/-- `(T count, T depth, CNOT count, extra wires)`. -/
def cost (n : Nat) (gs : List Gate) : Nat × Nat × Nat × Nat :=
  (gs.countP Gate.isT, tDepth n gs, gs.countP Gate.isCX, extraWires n gs)

end CliffordT
