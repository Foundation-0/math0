/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GraphRayleigh.Defs
import GraphRayleigh.Dirichlet
import GraphRayleigh.Extension
import GraphRayleigh.Connectivity
import GraphRayleigh.Rayleigh
import GraphRayleigh.Bounds
import GraphRayleigh.Sharpness
import GraphRayleigh.Extremal
import GraphRayleigh.Classification
import GraphRayleigh.Threshold

@[expose] public section

/-!
# Solution: Sharp Graph Response from Three Observations

Imports the proof-free public definitions in `GraphRayleigh.Defs` together with the
internal proof modules in `GraphRayleigh.*` to discharge all twenty-two target theorems
declared in `Challenge.lean` constructively without axioms or external dependencies.
-/

namespace GraphRayleigh

/-- **Theorem 1 (Dirichlet's principle):** Exact excess energy of every boundary-preserving competitor. -/
theorem dirichlet {g : Graph} {s : List Nat} {p q : Voltage}
    (hp : Harmonic g s p) (hq : Agrees s q p) :
    energy g q - energy g p = energy g (diff q p) :=
  GraphRayleigh.Internal.dirichlet hp hq

/-- **Theorem 2 (Fraction-free harmonic extension):** Existence of a positive denominator and harmonic numerator for any graph, free list, and boundary vector. -/
theorem harmonic_extension (g : Graph) (s : List Nat) (p : Voltage) :
    ∃ (d : Int) (q : Voltage), 0 < d ∧ Agrees s q (mul d p) ∧ Harmonic g s q :=
  GraphRayleigh.Internal.harmonic_extension g s p

/-- **Theorem 3 (Common harmonic extension):** Simultaneous integer representatives for three networks on the same pins. -/
theorem common_extension (g h k : Graph) (s : List Nat) (u : Voltage) :
    ∃ (d : Int) (p q r : Voltage), 0 < d ∧ Agrees s p (mul d u) ∧
      Agrees s q p ∧ Agrees s r p ∧ Harmonic g s p ∧ Harmonic h s q ∧ Harmonic k s r :=
  GraphRayleigh.Internal.common_extension g h k s u

/-- **Theorem 4 (Two-terminal positivity):** A harmonic potential with distinct terminal voltages dissipates strictly positive power iff a conducting walk joins them. -/
theorem positive_iff_linked {g : Graph} {s : List Nat} {p : Voltage} {a b : Nat}
    (hp : Harmonic g s p) (hcover : Covers g s a b) (hab : p a ≠ p b) :
    0 < energy g p ↔ Linked g a b :=
  GraphRayleigh.Internal.positive_iff_linked hp hcover hab

/-- **Theorem 5 (Rayleigh monotonicity):** Adding a conductance bundle never decreases Dirichlet energy. -/
theorem rayleigh {g : Graph} (h : Graph) {s : List Nat} {p q : Voltage}
    (hp : Harmonic g s p) (hq : Agrees s q p) :
    energy g p ≤ energy (g ++ h) q :=
  GraphRayleigh.Internal.rayleigh h hp hq

/-- **Theorem 6 (Rayleigh equality characterization):** Monotonicity is an equality iff the new harmonic potential has zero drop on every conducting added edge. -/
theorem rayleigh_eq_iff {g h : Graph} {s : List Nat} {p q : Voltage}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p) :
    energy (g ++ h) q = energy g p ↔ ∀ e, e ∈ h → 0 < e.w → q e.u = q e.v :=
  GraphRayleigh.Internal.rayleigh_eq_iff hp hq ha

/-- **Theorem 7 (Cross-multiplied resistance order):** Homogeneous comparison of effective resistances across differing voltage spans. -/
theorem resistance_order {g : Graph} (h : Graph) {s : List Nat} {p q : Voltage}
    (a b : Int) (hp : Harmonic g s p) (ha : Agrees s (mul a q) (mul b p)) :
    b * b * energy g p ≤ a * a * energy (g ++ h) q :=
  GraphRayleigh.Internal.resistance_order h a b hp ha

/-- **Theorem 8 (Strict resistance monotonicity):** Strict cross-multiplied comparison iff some conducting added edge carries a nonzero drop in the new harmonic potential. -/
theorem resistance_strict_iff {g h : Graph} {s : List Nat} {p q : Voltage} {a b : Int}
    (ha : a ≠ 0) (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (he : Agrees s (mul a q) (mul b p)) :
    b * b * energy g p < a * a * energy (g ++ h) q ↔
      ¬ (∀ e, e ∈ h → 0 < e.w → q e.u = q e.v) :=
  GraphRayleigh.Internal.resistance_strict_iff ha hp hq he

/-- **Theorem 9 (Lower contrast response bound):** Sharp lower envelope valid for every trial potential `r` agreeing with `p` on the pins. -/
theorem lower_bound {g h : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}
    (hm : 0 < m) (hn : 0 < n) (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (ha : Agrees s q p) (hr : Agrees s r p) :
    let B := energy (g ++ h) q - energy g p
    let D := energy h q
    (m : Int) * n * B * B ≤ gain m n g h p r * (n * (B - D) + m * D) :=
  GraphRayleigh.Internal.lower_bound hm hn hp hq ha hr

/-- **Theorem 10 (Upper defect Gram identity):** The upper slack equals the Gram determinant of `p - r` and `q - p` on `mix m n g h`. -/
theorem defect_identity {g h : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    let k := mix m n g h
    defect m n (energy h p) (energy (g ++ h) q - energy g p) (energy h q) (gain m n g h p r) =
      energy k (diff p r) * energy k (diff q p) -
        form k (diff p r) (diff q p) * form k (diff p r) (diff q p) :=
  GraphRayleigh.Internal.defect_identity hp hq ha hr hb

/-- **Theorem 11 (Upper contrast response bound):** Sharp upper envelope from the interior direction `q - p`. -/
theorem upper_bound {g h : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    let A := energy h p
    let B := energy (g ++ h) q - energy g p
    let D := energy h q
    let Y := m * (B - D) + n * (A - 2 * B + D)
    gain m n g h p r * Y ≤ n * A * Y - (n : Int) * n * (A - B) * (A - B) :=
  GraphRayleigh.Internal.upper_bound hp hq ha hr hb

/-- **Theorem 12 (Response interval width identity):** Cleared numerator of the interval width `U / Y - L / X`. -/
theorem width_identity (m n A B D : Int) :
    let X := n * (B - D) + m * D
    let Y := m * (B - D) + n * (A - 2 * B + D)
    X * (n * A * Y - n * n * (A - B) * (A - B)) - Y * (m * n * B * B) =
      n * (n - m) * (n - m) * (B - D) * (A * D - B * B) :=
  GraphRayleigh.Internal.width_identity m n A B D

/-- **Theorem 13 (Single-edge exactness):** A single added edge achieves the lower envelope identically at every contrast. -/
theorem single_edge {g : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}
    (e : Edge) (hp : Harmonic g s p) (hq : Harmonic (g ++ [e]) s q)
    (ha : Agrees s q p) (hr : Harmonic (mix m n g [e]) s r) (hb : Agrees s r p) :
    let B := energy (g ++ [e]) q - energy g p
    let D := energy [e] q
    gain m n g [e] p r * (n * (B - D) + m * D) = (m : Int) * n * B * B :=
  GraphRayleigh.Internal.single_edge e hp hq ha hr hb

/-- **Theorem 14 (Flat response linearity):** Zero redistribution cost (`B = D`) forces exact linear response `F = n · D` at every contrast. -/
theorem flat_response {g h : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p)
    (flat : energy (g ++ h) q - energy g p = energy h q) :
    gain m n g h p r = n * energy h q :=
  GraphRayleigh.Internal.flat_response hp hq ha hr hb flat

/-- **Theorem 15 (Sharp extremal pair):** Both interval endpoints are realized at a common terminal span `P > 0` and scale `S > 0` on four vertices whenever `0 < d < b` and `b² ≤ a d`. -/
theorem extremal_pair (a b d : Int) (m n : Nat) (hd : 0 < d) (hx : d < b)
    (hw : b * b ≤ a * d) (hm : 0 < m) (hn : 0 < n) :
    let X := m * d + n * (b - d)
    let Y := m * (b - d) + n * (a - 2 * b + d)
    0 < X ∧ 0 < Y ∧ ∃ P S : Int, 0 < P ∧ 0 < S ∧
      Attains m n P (S * a) (S * b) (S * d) X (S * ((m : Int) * n * b * b)) ∧
      Attains m n P (S * a) (S * b) (S * d) Y
        (S * (n * a * Y - (n : Int) * n * (a - b) * (a - b))) :=
  GraphRayleigh.Internal.extremal_pair a b d m n hd hx hw hm hn

/-- **Theorem 16 (Four-vertex rational interpolation):** Every rational convex mixture `(l · L/X + r · U/Y) / (l + r)` of the sharp bounds is attained on four vertices. -/
theorem four_vertex_interpolation (a b d : Int) (m n l r : Nat) (hd : 0 < d) (hx : d < b)
    (hw : b * b ≤ a * d) (hm : 0 < m) (hn : 0 < n) (hlr : 0 < l + r) :
    let X := m * d + n * (b - d)
    let Y := m * (b - d) + n * (a - 2 * b + d)
    let L := (m : Int) * n * b * b
    let U := n * a * Y - (n : Int) * n * (a - b) * (a - b)
    0 < ((l : Int) + r) * X * Y ∧ ∃ P S : Int, 0 < P ∧ 0 < S ∧
      Attains m n P (S * a) (S * b) (S * d) (((l : Int) + r) * X * Y)
        (S * (l * L * Y + r * U * X)) :=
  GraphRayleigh.Internal.four_vertex_interpolation a b d m n l r hd hx hw hm hn hlr

/-- **Theorem 17 (Necessity on arbitrary networks):** Any finite multigraph experiment satisfies `Feasible` with no size, connectivity, or boundary-rank restriction. -/
theorem feasible_of_network {m n : Nat} {g h : Graph} {s : List Nat} {p q r : Voltage}
    (hm : 0 < m) (hn : 0 < n) (hp : Harmonic g s p)
    (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    Feasible m n (energy h p) (energy (g ++ h) q - energy g p) (energy h q)
      (gain m n g h p r) :=
  GraphRayleigh.Internal.feasible_of_network hm hn hp hq ha hr hb

/-- **Theorem 18 (Exact four-vertex classification):** For any positive rational contrast `n / m`, the feasibility inequalities are both necessary and sufficient for four-vertex realizability. -/
theorem classification {m n : Nat} {A B D F : Int} (hm : 0 < m) (hn : 0 < n) :
    Feasible m n A B D F ↔ Realized m n A B D F :=
  GraphRayleigh.Internal.classification hm hn

/-- **Theorem 19 (Four-vertex compression):** The four scalar observations of any finite multigraph at one positive rational contrast are realized on the four-vertex divider-and-spur network. -/
theorem four_vertex_reduction {m n : Nat} {g h : Graph} {s : List Nat} {p q r : Voltage}
    (hm : 0 < m) (hn : 0 < n) (hp : Harmonic g s p)
    (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    Realized m n (energy h p) (energy (g ++ h) q - energy g p) (energy h q)
      (gain m n g h p r) :=
  GraphRayleigh.Internal.four_vertex_reduction hm hn hp hq ha hr hb

/-- **Theorem 20 (One-interior saturation):** Any network with at most one active free vertex has identically zero upper defect. -/
theorem one_interior_exact {s : List Nat} {i : Nat} {g h : Graph} {m n : Nat} {p q r : Voltage}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) (hk : OneInterior (mix m n g h) s i) :
    defect m n (energy h p) (energy (g ++ h) q - energy g p)
      (energy h q) (gain m n g h p r) = 0 :=
  GraphRayleigh.Internal.one_interior_exact hp hq ha hr hb hk

/-- **Theorem 21 (Sharp four-vertex threshold):** At contrast `2`, `(10, 6, 4, 9)` is realized on four vertices and excludes every one-interior realization at every positive scale. -/
theorem four_vertex_threshold :
    Realized 1 2 10 6 4 9 ∧
    ∀ (g h : Graph) (s : List Nat) (p q r : Voltage) (S : Int), 0 < S →
      Harmonic g s p → Harmonic (g ++ h) s q → Agrees s q p →
      Harmonic (mix 1 2 g h) s r → Agrees s r p →
      energy h p = S * 10 → energy (g ++ h) q - energy g p = S * 6 →
      energy h q = S * 4 → gain 1 2 g h p r = S * 9 →
      ∀ i, ¬ OneInterior (mix 1 2 g h) s i :=
  GraphRayleigh.Internal.four_vertex_threshold

/-- **Theorem 22 (Three-vertex impossibility):** No three-vertex network under any partition into free and pinned vertices can realize `(10, 6, 4, 9)` at contrast `2` at any positive scale. -/
theorem no_three_vertex_realization :
    ∀ (g h : Graph) (s : List Nat) (p q r : Voltage) (S : Int) (v₀ v₁ v₂ : Nat),
      0 < S →
      Harmonic g s p → Harmonic (g ++ h) s q → Agrees s q p →
      Harmonic (mix 1 2 g h) s r → Agrees s r p →
      energy h p = S * 10 → energy (g ++ h) q - energy g p = S * 6 →
      energy h q = S * 4 → gain 1 2 g h p r = S * 9 →
      ¬ ThreeVertices (mix 1 2 g h) v₀ v₁ v₂ :=
  GraphRayleigh.Internal.no_three_vertex_realization

end GraphRayleigh

end
