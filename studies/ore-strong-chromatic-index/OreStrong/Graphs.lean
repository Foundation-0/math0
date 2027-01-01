import OreStrong.Pigeon

/-!
# The two extremal families

* `complete p q`: the complete bipartite graph `K_{p,q}` on `{0,…,p-1} ∪ {p,…,p+q-1}`.
* `lift a b c d`: the blow-up of the 8-cycle `v₀ v₁ ⋯ v₇` in which `vᵢ` is replaced by an
  independent set of size `w i`, with weights `(a,b,c,d,a,b,c,d)`, and every cycle edge by a
  complete bipartite graph.  It is a double cover of `K_{a+c, b+d}`.
-/

namespace OreStrong

/-- `K_{p,q}`. -/
def complete (p q : Nat) : List Edge :=
  (List.range p).flatMap (fun x => (List.range q).map (fun y => (x, p + y)))

/-- The weight sequence `(a,b,c,d,a,b,c,d)` of the 8-cycle blow-up. -/
def wts (a b c d : Nat) : List Nat := [a, b, c, d, a, b, c, d]

/-- First vertex of class `i`. -/
def base (w : List Nat) (i : Nat) : Nat := (w.take i).foldr (· + ·) 0

/-- Edges of the 8-cycle blow-up, class by class (class `i` joins `vᵢ` to `vᵢ₊₁`). -/
def lift (a b c d : Nat) : List Edge :=
  let w := wts a b c d
  (List.range 8).flatMap (fun i =>
    (List.range (nthC w i)).flatMap (fun x =>
      (List.range (nthC w ((i + 1) % 8))).map (fun y =>
        (base w i + x, base w ((i + 1) % 8) + y))))

/-- Colour table for `lift`: class `i` and class `i + 4` receive the same block of
`wᵢ wᵢ₊₁` colours, edge `(x, y)` of the class getting `offset + x wᵢ₊₁ + y`. -/
def liftColors (a b c d : Nat) : List Nat :=
  let w := wts a b c d
  let off : List Nat := [0, a * b, a * b + b * c, a * b + b * c + c * d]
  (List.range 8).flatMap (fun i =>
    (List.range (nthC w i)).flatMap (fun x =>
      (List.range (nthC w ((i + 1) % 8))).map (fun y =>
        nthC off (i % 4) + x * nthC w ((i + 1) % 8) + y)))

/-- Proper 2-colouring of the blow-up: class parity. -/
def liftSide (a b c d : Nat) (v : Nat) : Bool :=
  let w := wts a b c d
  decide (((List.range 8).filter (fun i => decide (base w i ≤ v))).length % 2 = 0)

/-- Proper 2-colouring of `K_{p,q}`. -/
def completeSide (p : Nat) (v : Nat) : Bool := decide (p ≤ v)

end OreStrong
