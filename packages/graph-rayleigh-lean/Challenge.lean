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

/-- **Theorem 1 (Dirichlet's principle):** Exact excess energy of every boundary-preserving competitor. -/
theorem dirichlet {g : Graph} {s : List Nat} {p q : Voltage}
    (hp : Harmonic g s p) (hq : Agrees s q p) :
    energy g q - energy g p = energy g (diff q p) := by sorry

/-- **Theorem 2 (Fraction-free harmonic extension):** Existence of a positive denominator and harmonic numerator for any graph, free list, and boundary vector. -/
theorem harmonic_extension (g : Graph) (s : List Nat) (p : Voltage) :
    ∃ (d : Int) (q : Voltage), 0 < d ∧ Agrees s q (mul d p) ∧ Harmonic g s q := by sorry

/-- **Theorem 3 (Common harmonic extension):** Simultaneous integer representatives for three networks on the same pins. -/
theorem common_extension (g h k : Graph) (s : List Nat) (u : Voltage) :
    ∃ (d : Int) (p q r : Voltage), 0 < d ∧ Agrees s p (mul d u) ∧
      Agrees s q p ∧ Agrees s r p ∧ Harmonic g s p ∧ Harmonic h s q ∧ Harmonic k s r := by sorry

/-- **Theorem 4 (Two-terminal positivity):** A harmonic potential with distinct terminal voltages dissipates strictly positive power iff a conducting walk joins them. -/
theorem positive_iff_linked {g : Graph} {s : List Nat} {p : Voltage} {a b : Nat}
    (hp : Harmonic g s p) (hcover : Covers g s a b) (hab : p a ≠ p b) :
    0 < energy g p ↔ Linked g a b := by sorry

/-- **Theorem 5 (Rayleigh monotonicity):** Adding a conductance bundle never decreases Dirichlet energy. -/
theorem rayleigh {g : Graph} (h : Graph) {s : List Nat} {p q : Voltage}
    (hp : Harmonic g s p) (hq : Agrees s q p) :
    energy g p ≤ energy (g ++ h) q := by sorry

/-- **Theorem 6 (Rayleigh equality characterization):** Monotonicity is an equality iff the new harmonic potential has zero drop on every conducting added edge. -/
theorem rayleigh_eq_iff {g h : Graph} {s : List Nat} {p q : Voltage}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p) :
    energy (g ++ h) q = energy g p ↔ ∀ e, e ∈ h → 0 < e.w → q e.u = q e.v := by sorry

/-- **Theorem 7 (Cross-multiplied resistance order):** Homogeneous comparison of effective resistances across differing voltage spans. -/
theorem resistance_order {g : Graph} (h : Graph) {s : List Nat} {p q : Voltage}
    (a b : Int) (hp : Harmonic g s p) (ha : Agrees s (mul a q) (mul b p)) :
    b * b * energy g p ≤ a * a * energy (g ++ h) q := by sorry

/-- **Theorem 8 (Strict resistance monotonicity):** Strict cross-multiplied comparison iff some conducting added edge carries a nonzero drop in the new harmonic potential. -/
theorem resistance_strict_iff {g h : Graph} {s : List Nat} {p q : Voltage} {a b : Int}
    (ha : a ≠ 0) (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (he : Agrees s (mul a q) (mul b p)) :
    b * b * energy g p < a * a * energy (g ++ h) q ↔
      ¬ (∀ e, e ∈ h → 0 < e.w → q e.u = q e.v) := by sorry

/-- **Theorem 9 (Lower contrast response bound):** Sharp lower envelope valid for every trial potential `r` agreeing with `p` on the pins. -/
theorem lower_bound {g h : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}
    (hm : 0 < m) (hn : 0 < n) (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (ha : Agrees s q p) (hr : Agrees s r p) :
    let B := energy (g ++ h) q - energy g p
    let D := energy h q
    (m : Int) * n * B * B ≤ gain m n g h p r * (n * (B - D) + m * D) := by sorry

/-- **Theorem 10 (Upper defect Gram identity):** The upper slack equals the Gram determinant of `p - r` and `q - p` on `mix m n g h`. -/
theorem defect_identity {g h : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    let k := mix m n g h
    defect m n (energy h p) (energy (g ++ h) q - energy g p) (energy h q) (gain m n g h p r) =
      energy k (diff p r) * energy k (diff q p) -
        form k (diff p r) (diff q p) * form k (diff p r) (diff q p) := by sorry

/-- **Theorem 11 (Upper contrast response bound):** Sharp upper envelope from the interior direction `q - p`. -/
theorem upper_bound {g h : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    let A := energy h p
    let B := energy (g ++ h) q - energy g p
    let D := energy h q
    let Y := m * (B - D) + n * (A - 2 * B + D)
    gain m n g h p r * Y ≤ n * A * Y - (n : Int) * n * (A - B) * (A - B) := by sorry

/-- **Theorem 12 (Response interval width identity):** Cleared numerator of the interval width `U / Y - L / X`. -/
theorem width_identity (m n A B D : Int) :
    let X := n * (B - D) + m * D
    let Y := m * (B - D) + n * (A - 2 * B + D)
    X * (n * A * Y - n * n * (A - B) * (A - B)) - Y * (m * n * B * B) =
      n * (n - m) * (n - m) * (B - D) * (A * D - B * B) := by sorry

/-- **Theorem 13 (Single-edge exactness):** A single added edge achieves the lower envelope identically at every contrast. -/
theorem single_edge {g : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}
    (e : Edge) (hp : Harmonic g s p) (hq : Harmonic (g ++ [e]) s q)
    (ha : Agrees s q p) (hr : Harmonic (mix m n g [e]) s r) (hb : Agrees s r p) :
    let B := energy (g ++ [e]) q - energy g p
    let D := energy [e] q
    gain m n g [e] p r * (n * (B - D) + m * D) = (m : Int) * n * B * B := by sorry

/-- **Theorem 14 (Flat response linearity):** Zero redistribution cost (`B = D`) forces exact linear response `F = n · D` at every contrast. -/
theorem flat_response {g h : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p)
    (flat : energy (g ++ h) q - energy g p = energy h q) :
    gain m n g h p r = n * energy h q := by sorry

/-- **Theorem 15 (Sharp extremal pair):** Both interval endpoints are realized at a common terminal span `P > 0` and scale `S > 0` on four vertices whenever `0 < d < b` and `b² ≤ a d`. -/
theorem extremal_pair (a b d : Int) (m n : Nat) (hd : 0 < d) (hx : d < b)
    (hw : b * b ≤ a * d) (hm : 0 < m) (hn : 0 < n) :
    let X := m * d + n * (b - d)
    let Y := m * (b - d) + n * (a - 2 * b + d)
    0 < X ∧ 0 < Y ∧ ∃ P S : Int, 0 < P ∧ 0 < S ∧
      Attains m n P (S * a) (S * b) (S * d) X (S * ((m : Int) * n * b * b)) ∧
      Attains m n P (S * a) (S * b) (S * d) Y
        (S * (n * a * Y - (n : Int) * n * (a - b) * (a - b))) := by sorry

/-- **Theorem 16 (Four-vertex rational interpolation):** Every rational convex mixture `(l · L/X + r · U/Y) / (l + r)` of the sharp bounds is attained on four vertices. -/
theorem four_vertex_interpolation (a b d : Int) (m n l r : Nat) (hd : 0 < d) (hx : d < b)
    (hw : b * b ≤ a * d) (hm : 0 < m) (hn : 0 < n) (hlr : 0 < l + r) :
    let X := m * d + n * (b - d)
    let Y := m * (b - d) + n * (a - 2 * b + d)
    let L := (m : Int) * n * b * b
    let U := n * a * Y - (n : Int) * n * (a - b) * (a - b)
    0 < ((l : Int) + r) * X * Y ∧ ∃ P S : Int, 0 < P ∧ 0 < S ∧
      Attains m n P (S * a) (S * b) (S * d) (((l : Int) + r) * X * Y)
        (S * (l * L * Y + r * U * X)) := by sorry

/-- **Theorem 17 (Necessity on arbitrary networks):** Any finite multigraph experiment satisfies `Feasible` with no size, connectivity, or boundary-rank restriction. -/
theorem feasible_of_network {m n : Nat} {g h : Graph} {s : List Nat} {p q r : Voltage}
    (hm : 0 < m) (hn : 0 < n) (hp : Harmonic g s p)
    (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    Feasible m n (energy h p) (energy (g ++ h) q - energy g p) (energy h q)
      (gain m n g h p r) := by sorry

/-- **Theorem 18 (Exact four-vertex classification):** For any positive rational contrast `n / m`, the feasibility inequalities are both necessary and sufficient for four-vertex realizability. -/
theorem classification {m n : Nat} {A B D F : Int} (hm : 0 < m) (hn : 0 < n) :
    Feasible m n A B D F ↔ Realized m n A B D F := by sorry

/-- **Theorem 19 (Four-vertex compression):** The four scalar observations of any finite multigraph at one positive rational contrast are realized on the four-vertex divider-and-spur network. -/
theorem four_vertex_reduction {m n : Nat} {g h : Graph} {s : List Nat} {p q r : Voltage}
    (hm : 0 < m) (hn : 0 < n) (hp : Harmonic g s p)
    (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    Realized m n (energy h p) (energy (g ++ h) q - energy g p) (energy h q)
      (gain m n g h p r) := by sorry

/-- **Theorem 20 (One-interior saturation):** Any network with at most one active free vertex has identically zero upper defect. -/
theorem one_interior_exact {s : List Nat} {i : Nat} {g h : Graph} {m n : Nat} {p q r : Voltage}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) (hk : OneInterior (mix m n g h) s i) :
    defect m n (energy h p) (energy (g ++ h) q - energy g p)
      (energy h q) (gain m n g h p r) = 0 := by sorry

/-- **Theorem 21 (Sharp four-vertex threshold):** At contrast `2`, `(10, 6, 4, 9)` is realized on four vertices and excludes every one-interior realization at every positive scale. -/
theorem four_vertex_threshold :
    Realized 1 2 10 6 4 9 ∧
    ∀ (g h : Graph) (s : List Nat) (p q r : Voltage) (S : Int), 0 < S →
      Harmonic g s p → Harmonic (g ++ h) s q → Agrees s q p →
      Harmonic (mix 1 2 g h) s r → Agrees s r p →
      energy h p = S * 10 → energy (g ++ h) q - energy g p = S * 6 →
      energy h q = S * 4 → gain 1 2 g h p r = S * 9 →
      ∀ i, ¬ OneInterior (mix 1 2 g h) s i := by sorry

/-- **Theorem 22 (Three-vertex impossibility):** No three-vertex network under any partition into free and pinned vertices can realize `(10, 6, 4, 9)` at contrast `2` at any positive scale. -/
theorem no_three_vertex_realization :
    ∀ (g h : Graph) (s : List Nat) (p q r : Voltage) (S : Int) (v₀ v₁ v₂ : Nat),
      0 < S →
      Harmonic g s p → Harmonic (g ++ h) s q → Agrees s q p →
      Harmonic (mix 1 2 g h) s r → Agrees s r p →
      energy h p = S * 10 → energy (g ++ h) q - energy g p = S * 6 →
      energy h q = S * 4 → gain 1 2 g h p r = S * 9 →
      ¬ ThreeVertices (mix 1 2 g h) v₀ v₁ v₂ := by sorry

end GraphRayleigh

end
