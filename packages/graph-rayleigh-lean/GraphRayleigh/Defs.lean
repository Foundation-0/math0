/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

@[expose] public section

/-!
# Sharp Graph Response from Three Observations

Pure Lean 4 (`Init` only; zero external dependencies) specification of Dirichlet's
principle, fraction-free harmonic extension, two-terminal connectivity, Rayleigh
monotonicity with equality characterization, rational contrast response bounds,
exact four-vertex classification (`Feasible ↔ Realized`), and the sharp four-vertex
realizability threshold on finite undirected conductance multigraphs. All rational
denominators are cleared into exact integers.
-/

namespace GraphRayleigh

/-- An undirected conducting edge with nonnegative integer conductance `w`. -/
structure Edge where
  u : Nat
  v : Nat
  w : Nat

/-- A finite undirected conductance multigraph; loops, parallel edges, and zero weights are permitted. -/
abbrev Graph := List Edge

/-- Vertex potentials indexed by arbitrary natural-number labels. -/
abbrev Voltage := Nat → Int

/-- Potential drop across an edge. -/
def drop (e : Edge) (p : Voltage) : Int := p e.u - p e.v

/-- Bilinear Dirichlet conductance form summed over all edges of a multigraph. -/
def form : Graph → Voltage → Voltage → Int
  | [], _, _ => 0
  | e :: es, p, q => (e.w : Int) * drop e p * drop e q + form es p q

/-- Dirichlet energy (power dissipation) of a potential `p` on `g`. -/
def energy (g : Graph) (p : Voltage) : Int := form g p p

/-- Scale all edge conductances by a nonnegative integer factor `n`. -/
def scale (n : Nat) (g : Graph) : Graph := g.map fun e => { e with w := n * e.w }

/-- A variation supported on the finite list `s` of free vertices. -/
def Free (s : List Nat) (v : Voltage) : Prop := ∀ i, i ∉ s → v i = 0

/-- Two potentials share the same pinned boundary values outside `s`. -/
def Agrees (s : List Nat) (p q : Voltage) : Prop := ∀ i, i ∉ s → p i = q i

/-- Weak Kirchhoff equations: `form g p v = 0` for every variation `v` supported on `s`. -/
def Harmonic (g : Graph) (s : List Nat) (p : Voltage) : Prop :=
  ∀ v, Free s v → form g p v = 0

/-- Pointwise potential difference. -/
def diff (p q : Voltage) : Voltage := fun i => p i - q i

/-- Scalar multiple of a potential. -/
def mul (a : Int) (p : Voltage) : Voltage := fun i => a * p i

/-- An undirected walk along edges of strictly positive conductance. -/
inductive Linked (g : Graph) : Nat → Nat → Prop where
  | refl (i : Nat) : Linked g i i
  | edge (e : Edge) (he : e ∈ g) (hw : 0 < e.w) : Linked g e.u e.v
  | symm {i j : Nat} : Linked g i j → Linked g j i
  | trans {i j k : Nat} : Linked g i j → Linked g j k → Linked g i k

/-- Every endpoint of a conducting edge is either free (`∈ s`) or one of the two terminals `a, b`. -/
def Covers (g : Graph) (s : List Nat) (a b : Nat) : Prop :=
  ∀ e, e ∈ g → 0 < e.w →
    (e.u ∈ s ∨ e.u = a ∨ e.u = b) ∧ (e.v ∈ s ∨ e.v = a ∨ e.v = b)

/-- Denominator-cleared contrast mixture `m·g + n·h` corresponding to contrast `t = n / m`. -/
def mix (m n : Nat) (g h : Graph) : Graph := scale m g ++ scale n h

/-- Cleared response gain `energy (m·g + n·h) r - m · energy g p`. -/
def gain (m n : Nat) (g h : Graph) (p r : Voltage) : Int :=
  energy (mix m n g h) r - (m : Int) * energy g p

/-- Cleared slack of the upper response bound. -/
def defect (m n : Nat) (A B D F : Int) : Int :=
  let Y := m * (B - D) + n * (A - 2 * B + D)
  (n * A * Y - (n : Int) * n * (A - B) * (A - B)) - F * Y

/-- Base network for four-vertex synthesis: the grounded arm of a voltage divider. -/
def groundArm (g : Nat) : Graph := [⟨2, 1, g⟩]

/-- Perturbation bundle for four-vertex synthesis: series arm, direct edge, and floating spur. -/
def dividerBundle (h k f : Nat) : Graph := [⟨0, 2, h⟩, ⟨0, 1, k⟩, ⟨0, 3, f⟩]

/-- Realize observations `(A, B, D)` and cleared gain `num / den` on the four-vertex divider-and-spur network. -/
def Attains (m n : Nat) (P A B D den num : Int) : Prop :=
  ∃ (g h k f : Nat) (p q r : Voltage),
    let G := groundArm g
    let H := dividerBundle h k f
    p 0 = P ∧ p 1 = 0 ∧ Agrees [2, 3] p q ∧ Agrees [2, 3] p r ∧
    Harmonic G [2, 3] p ∧ Harmonic (G ++ H) [2, 3] q ∧
    Harmonic (scale m G ++ scale n H) [2, 3] r ∧
    energy G p = 0 ∧ energy H p = A ∧
    energy (G ++ H) q - energy G p = B ∧ energy H q = D ∧
    den * (energy (scale m G ++ scale n H) r - m * energy G p) = num

/-- Division-free feasibility criterion for observations `(A, B, D, F)` at contrast `t = n / m`. -/
def Feasible (m n : Nat) (A B D F : Int) : Prop :=
  let X := m * D + n * (B - D)
  let Y := m * (B - D) + n * (A - 2 * B + D)
  0 ≤ D ∧ D ≤ B ∧ B ≤ A ∧ B * B ≤ A * D ∧
  (B = D → F = n * D) ∧
  (m : Int) * n * B * B ≤ F * X ∧ F * Y ≤ n * A * Y - (n : Int) * n * (A - B) * (A - B)

/-- Realizability of `(A, B, D, F)` on the four-vertex divider-and-spur network up to a positive scale `S` and span `P`. -/
def Realized (m n : Nat) (A B D F : Int) : Prop :=
  ∃ P S : Int, 0 < P ∧ 0 < S ∧ Attains m n P (S * A) (S * B) (S * D) 1 (S * F)

/-- All free endpoints of conducting edges of `k` are confined to a single label `i`. -/
def OneInterior (k : Graph) (s : List Nat) (i : Nat) : Prop :=
  ∀ e, e ∈ k → 0 < e.w → (e.u ∈ s → e.u = i) ∧ (e.v ∈ s → e.v = i)

/-- Every conducting edge of `k` has both endpoints among the three labels `v₀`, `v₁`, `v₂`. -/
def ThreeVertices (k : Graph) (v₀ v₁ v₂ : Nat) : Prop :=
  ∀ e, e ∈ k → 0 < e.w →
    (e.u = v₀ ∨ e.u = v₁ ∨ e.u = v₂) ∧ (e.v = v₀ ∨ e.v = v₁ ∨ e.v = v₂)

end GraphRayleigh

end
