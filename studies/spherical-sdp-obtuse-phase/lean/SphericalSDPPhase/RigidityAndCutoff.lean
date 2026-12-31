import SphericalSDPPhase.FractionalTriple

/-!
# Theorem 2, negative direction, uniqueness, and Theorem 3 (the `m`-point cutoff)

`h = k/d = 1/r`.  Inner products are `-a, -b, -c` with magnitudes `a, b, c ≥ 0`.

* `WelchThreePoint N h` records what a fixed-`N` three-point measure satisfies once it attains the
  Welch value: finitely supported pair and triple measures, marginal consistency, symmetry, and the
  path and triangle moment identities.
* `CliqueHierarchy` records the `l = 0` rooted data of an `m`-point measure at the Welch value.

Both are explicit structures over `Rat`; nothing is postulated, and both are shown inhabited.
-/

namespace SphericalSDP

/-! ## The degree-two rooted addition identity -/

theorem addition_identity {d : Rat} (h0 : d ≠ 0) (h1 : d - 1 ≠ 0) (t u v : Rat) :
    t ^ 2 - 1 / d = d / (d - 1) * (u ^ 2 - 1 / d) * (v ^ 2 - 1 / d) + 2 * u * v * (t - u * v)
      + ((t - u * v) ^ 2 - (1 - u ^ 2) * (1 - v ^ 2) / (d - 1)) := by grind

/-- Normalized form: with `w^2 = (1-u^2)(1-v^2)` and `t = u v + w tau`, the degree-two zonal
polynomial of `R^d` splits into the three rooted harmonics of `R^(d-1)`. -/
theorem addition_identity_normalized {d : Rat} (h1 : d - 1 ≠ 0) (h2 : d - 2 ≠ 0)
    {t u v w tau : Rat} (hw : w ^ 2 = (1 - u ^ 2) * (1 - v ^ 2)) (ht : t = u * v + w * tau) :
    (d * t ^ 2 - 1) / (d - 1)
      = 1 * ((d * u ^ 2 - 1) / (d - 1)) * ((d * v ^ 2 - 1) / (d - 1))
        + 2 * d / (d - 1) * (u * v) * (w * tau)
        + d * (d - 2) / (d - 1) ^ 2 * ((1 - u ^ 2) * (1 - v ^ 2))
          * (((d - 1) * tau ^ 2 - 1) / (d - 2)) := by
  have a := Rat.mul_inv_cancel (d - 1) h1
  have b := Rat.mul_inv_cancel (d - 2) h2
  have c : ((d - 1) ^ 2)⁻¹ = (d - 1)⁻¹ ^ 2 := Rat.inv_eq_of_mul_eq_one (by grind)
  subst ht
  rw [← hw]
  simp only [Rat.div_def, c]
  generalize (d - 1)⁻¹ = i at *
  generalize (d - 2)⁻¹ = j at *
  have e : d * (d - 2) * i ^ 2 * w ^ 2 * (((d - 1) * tau ^ 2 - 1) * j)
      = d * i ^ 2 * w ^ 2 * ((d - 1) * tau ^ 2 - 1) * ((d - 2) * j) := by grind
  rw [e, b]
  grind

/-- For `d ≥ 3` all three coefficients of the normalized identity are strictly positive. -/
theorem addition_coefficients_pos {d : Rat} (hd : 3 ≤ d) :
    0 < (1 : Rat) ∧ 0 < 2 * d / (d - 1) ∧ 0 < d * (d - 2) / (d - 1) ^ 2 :=
  ⟨by decide, div_pos (by grind) (by grind),
    div_pos (Rat.mul_pos (by grind) (by grind)) (Rat.pow_pos (by grind))⟩

/-- `d = 2`: three vectors in the plane have `(t - u v)^2 = (1-u^2)(1-v^2)`, and the third term
disappears. -/
theorem addition_identity_plane {t u v : Rat}
    (hplane : (t - u * v) ^ 2 = (1 - u ^ 2) * (1 - v ^ 2)) :
    t ^ 2 - 1 / 2 = 2 * (u ^ 2 - 1 / 2) * (v ^ 2 - 1 / 2) + 2 * (u * v) * (t - u * v) := by grind

/-! ## Welch-attaining three-point measures -/

/-- Finitely supported fixed-`N` pair and triple measures over distinct points, with magnitudes
`a = |<x,y>|`, `b = |<x,z>|`, `c = |<y,z>|`, satisfying the identities forced by attaining the
Welch value. -/
structure WelchThreePoint (N h : Rat) where
  /-- `(mass, a)` for ordered pairs of distinct points, per point -/
  pair : List (Rat × Rat)
  /-- `(mass, (a, b, c))` for ordered triples of distinct points, per point -/
  triple : List (Rat × (Rat × Rat × Rat))
  pair_mass : ∀ p ∈ pair, 0 ≤ p.1
  pair_mag : ∀ p ∈ pair, 0 ≤ p.2
  triple_mass : ∀ p ∈ triple, 0 ≤ p.1
  triple_mag : ∀ p ∈ triple, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2
  /-- there are `N - 1` other points -/
  total : expect pair (fun _ => 1) = N - 1
  /-- the `(x,y)` marginal of the triple measure is `N - 2` times the pair measure -/
  marginal : ∀ f : Rat → Rat, expect triple (fun p => f p.1) = (N - 2) * expect pair f
  swap12 : ∀ F : Rat → Rat → Rat → Rat,
    expect triple (fun p => F p.2.1 p.1 p.2.2) = expect triple (fun p => F p.1 p.2.1 p.2.2)
  swap23 : ∀ F : Rat → Rat → Rat → Rat,
    expect triple (fun p => F p.1 p.2.2 p.2.1) = expect triple (fun p => F p.1 p.2.1 p.2.2)
  /-- tight frame: `M_2 = h` -/
  second : expect pair (fun a => a ^ 2) = h
  /-- degree-one positivity: `M_1 ≤ 1` -/
  first_le : expect pair (fun a => a) ≤ 1
  /-- path identity `∫ a b^2 = h M_1 - M_3` -/
  path : expect triple (fun p => p.1 * p.2.1 ^ 2)
    = h * expect pair (fun a => a) - expect pair (fun a => a ^ 3)
  /-- triangle identity `∫ a b c = h (1 - h)` -/
  triangle : expect triple (fun p => p.1 * p.2.1 * p.2.2) = h * (1 - h)

namespace WelchThreePoint

variable {N h : Rat} (W : WelchThreePoint N h)

/-- First absolute moment. -/
def M1 : Rat := expect W.pair (fun a => a)
/-- Third absolute moment. -/
def M3 : Rat := expect W.pair (fun a => a ^ 3)

/-- `∫ a (b - c)^2` over distinct triples. -/
def cliqueDefect : Rat := expect W.triple (fun p => p.1 * (p.2.1 - p.2.2) ^ 2)
/-- `∫ a (a - h)^2` over distinct pairs. -/
def levelDefect : Rat := expect W.pair (fun a => a * (a - h) ^ 2)

/-- The master rigidity identity. -/
theorem master_identity :
    1 / 2 * W.cliqueDefect + W.levelDefect + h * (1 + h) * (1 - W.M1) = 0 := by
  have h1 : W.cliqueDefect = expect W.triple (fun p => p.1 * p.2.1 ^ 2)
      + (expect W.triple (fun p => p.1 * p.2.2 ^ 2)
        + (-2) * expect W.triple (fun p => p.1 * p.2.1 * p.2.2)) := by
    rw [← expect_smul, ← expect_add, ← expect_add, cliqueDefect]
    exact expect_congr _ _ _ fun p _ _ => by grind
  have h2 : W.levelDefect = expect W.pair (fun a => a ^ 3)
      + ((-2 * h) * expect W.pair (fun a => a ^ 2) + h ^ 2 * expect W.pair (fun a => a)) := by
    rw [← expect_smul, ← expect_smul, ← expect_add, ← expect_add, levelDefect]
    exact expect_congr _ _ _ fun p _ _ => by grind
  have h3 := W.swap23 (fun a b _ => a * b ^ 2)
  rw [h1, h2, h3, W.path, W.triangle, W.second, M1]
  grind

theorem cliqueDefect_nonneg : 0 ≤ W.cliqueDefect :=
  expect_nonneg _ _ W.triple_mass fun p hp =>
    Rat.mul_nonneg (W.triple_mag p hp).1 (sq_nonneg _)

theorem levelDefect_nonneg : 0 ≤ W.levelDefect :=
  expect_nonneg _ _ W.pair_mass fun p hp => Rat.mul_nonneg (W.pair_mag p hp) (sq_nonneg _)

/-- All three nonnegative terms of the master identity vanish. -/
theorem all_defects_vanish (hh : 0 < h) :
    W.cliqueDefect = 0 ∧ W.levelDefect = 0 ∧ W.M1 = 1 := by
  have a := W.cliqueDefect_nonneg
  have b := W.levelDefect_nonneg
  have c : 0 ≤ 1 - W.M1 := by have := W.first_le; rw [M1]; grind
  have p : 0 < h * (1 + h) := Rat.mul_pos hh (by grind)
  have e := Rat.mul_nonneg (Rat.le_of_lt p) c
  have m := W.master_identity
  have z : h * (1 + h) * (1 - W.M1) = 0 := by grind
  refine ⟨by grind, by grind, ?_⟩
  rcases Rat.mul_eq_zero.mp z with z1 | z1
  · grind
  · grind

theorem third_moment (hh : 0 < h) : W.M3 = h ^ 2 := by
  have m := W.all_defects_vanish hh
  have h2 : W.levelDefect = expect W.pair (fun a => a ^ 3)
      + ((-2 * h) * expect W.pair (fun a => a ^ 2) + h ^ 2 * expect W.pair (fun a => a)) := by
    rw [← expect_smul, ← expect_smul, ← expect_add, ← expect_add, levelDefect]
    exact expect_congr _ _ _ fun p _ _ => by grind
  have h3 := m.2.2
  rw [M1] at h3
  rw [m.2.1, W.second, h3] at h2
  rw [M3]; grind

theorem zero_or_of_mul_sq {a x : Rat} (h : a * x ^ 2 = 0) : a = 0 ∨ x = 0 := by
  rcases Rat.mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (eq_zero_of_sq_eq_zero h)

/-- Pair support collapses to magnitudes `{0, h}`. -/
theorem pair_support (hh : 0 < h) : ∀ p ∈ W.pair, p.1 ≠ 0 → p.2 = 0 ∨ p.2 = h := by
  intro p hp h0
  have z := expect_eq_zero _ (fun a => a * (a - h) ^ 2) W.pair_mass
    (fun p hp => Rat.mul_nonneg (W.pair_mag p hp) (sq_nonneg _)) (W.all_defects_vanish hh).2.1
    p hp h0
  rcases zero_or_of_mul_sq z with z | z
  · exact Or.inl z
  · exact Or.inr (by grind)

theorem five_types {a b c h : Rat} (za : a = 0 ∨ a - h = 0) (zb : b = 0 ∨ b - h = 0)
    (zc : c = 0 ∨ c - h = 0) (ca : a = 0 ∨ b - c = 0) (cb : b = 0 ∨ a - c = 0) :
    (a, b, c) = (h, h, h) ∨ (a, b, c) = (h, 0, 0) ∨ (a, b, c) = (0, h, 0)
      ∨ (a, b, c) = (0, 0, h) ∨ (a, b, c) = (0, 0, 0) := by
  simp only [Prod.mk.injEq]
  grind

/-- A test function `x * y^2` with `x ≥ 0` and zero integral vanishes on the triple support. -/
theorem vanish_on_support (x y : Rat × Rat × Rat → Rat) (hx : ∀ p ∈ W.triple, 0 ≤ x p.2)
    (h0 : expect W.triple (fun p => x p * y p ^ 2) = 0) :
    ∀ p ∈ W.triple, p.1 ≠ 0 → x p.2 = 0 ∨ y p.2 = 0 := fun p hp hne =>
  zero_or_of_mul_sq (expect_eq_zero _ (fun p => x p * y p ^ 2) W.triple_mass
    (fun p hp => Rat.mul_nonneg (hx p hp) (sq_nonneg _)) h0 p hp hne)

/-- Clique equivalence: `<x,y> ≠ 0` forces `|<x,z>| = |<y,z>|`. -/
theorem clique_equivalence (hh : 0 < h) :
    ∀ p ∈ W.triple, p.1 ≠ 0 → p.2.1 = 0 ∨ p.2.2.1 = p.2.2.2 := by
  intro p hp h0
  rcases W.vanish_on_support (fun p => p.1) (fun p => p.2.1 - p.2.2)
    (fun p hp => (W.triple_mag p hp).1) (W.all_defects_vanish hh).1 p hp h0 with z | z
  · exact Or.inl z
  · exact Or.inr (by grind)

/-- Every triple of positive mass is one of the five types of the table. -/
theorem triple_support (hh : 0 < h) : ∀ p ∈ W.triple, p.1 ≠ 0 →
    p.2 = (h, h, h) ∨ p.2 = (h, 0, 0) ∨ p.2 = (0, h, 0) ∨ p.2 = (0, 0, h) ∨ p.2 = (0, 0, 0) := by
  have v := W.all_defects_vanish hh
  have lvl : expect W.triple (fun p => p.1 * (p.1 - h) ^ 2) = 0 := by
    have e := W.marginal (fun a => a * (a - h) ^ 2)
    have e2 : expect W.pair (fun a => a * (a - h) ^ 2) = 0 := v.2.1
    rw [e2, Rat.mul_zero] at e
    exact e
  have lvl2 : expect W.triple (fun p => p.2.1 * (p.2.1 - h) ^ 2) = 0 :=
    (W.swap12 (fun a _ _ => a * (a - h) ^ 2)).trans lvl
  have lvl3 : expect W.triple (fun p => p.2.2 * (p.2.2 - h) ^ 2) = 0 :=
    (W.swap23 (fun _ b _ => b * (b - h) ^ 2)).trans lvl2
  have clq2 : expect W.triple (fun p => p.2.1 * (p.1 - p.2.2) ^ 2) = 0 :=
    (W.swap12 (fun a b c => a * (b - c) ^ 2)).trans v.1
  have na : ∀ p ∈ W.triple, 0 ≤ p.2.1 := fun p hp => (W.triple_mag p hp).1
  have nb : ∀ p ∈ W.triple, 0 ≤ p.2.2.1 := fun p hp => (W.triple_mag p hp).2.1
  have nc : ∀ p ∈ W.triple, 0 ≤ p.2.2.2 := fun p hp => (W.triple_mag p hp).2.2
  intro p hp h0
  exact five_types
    (W.vanish_on_support (fun p => p.1) (fun p => p.1 - h) na lvl p hp h0)
    (W.vanish_on_support (fun p => p.2.1) (fun p => p.2.1 - h) nb lvl2 p hp h0)
    (W.vanish_on_support (fun p => p.2.2) (fun p => p.2.2 - h) nc lvl3 p hp h0)
    (W.vanish_on_support (fun p => p.1) (fun p => p.2.1 - p.2.2) na v.1 p hp h0)
    (W.vanish_on_support (fun p => p.2.1) (fun p => p.1 - p.2.2) nb clq2 p hp h0)

/-- Mass of a pair magnitude. -/
def pairMass (x : Rat) : Rat := expect W.pair (fun a => if a = x then 1 else 0)

/-- Mass of an ordered triple type. -/
def tripleMass (x y z : Rat) : Rat :=
  expect W.triple (fun p => if p = (x, y, z) then 1 else 0)

theorem pairMass_h (hh : 0 < h) : h * W.pairMass h = 1 := by
  have e : expect W.pair (fun a => a ^ 2)
      = h ^ 2 * expect W.pair (fun a => if a = h then 1 else 0) := by
    rw [← expect_smul]
    refine expect_congr _ _ _ fun p hp h0 => ?_
    rcases W.pair_support hh p hp h0 with z | z <;> rw [z]
    · rw [ite_eq_right (by grind)]; grind
    · rw [ite_eq_left rfl]; grind
  rw [W.second] at e
  have e2 : h * (h * W.pairMass h - 1) = 0 := by rw [pairMass]; grind
  rcases Rat.mul_eq_zero.mp e2 with z | z <;> grind

theorem pairMass_zero (hh : 0 < h) : W.pairMass 0 = N - 1 - W.pairMass h := by
  have e : expect W.pair (fun _ => 1) = W.pairMass 0 + W.pairMass h := by
    rw [pairMass, pairMass, ← expect_add]
    refine expect_congr _ _ _ fun p hp h0 => ?_
    rcases W.pair_support hh p hp h0 with z | z <;> rw [z]
    · rw [ite_eq_left rfl, ite_eq_right (by grind)]; grind
    · rw [ite_eq_right (by grind), ite_eq_left rfl]; grind
  rw [W.total] at e
  grind

/-- The forced clique mass, `h^2 * mass(h,h,h) = 1 - h`. -/
theorem tripleMass_hhh (hh : 0 < h) : W.tripleMass h h h = (1 - h) / h ^ 2 := by
  have e : expect W.triple (fun p => p.1 * p.2.1 * p.2.2) = h ^ 3 * W.tripleMass h h h := by
    rw [tripleMass, ← expect_smul]
    refine expect_congr _ _ _ fun p hp h0 => ?_
    have ne : h ≠ 0 := ne_of_pos hh
    have ne' : (0 : Rat) ≠ h := fun e => ne e.symm
    rcases W.triple_support hh p hp h0 with z | z | z | z | z <;> rw [z] <;>
      simp only [Prod.mk.injEq, ne', and_false, false_and, and_self, ite_true, ite_false] <;> grind
  rw [W.triangle] at e
  have p2 : 0 < h ^ 2 := Rat.pow_pos hh
  refine (div_eq_of_eq_mul (ne_of_pos p2) ?_).symm
  have e2 : h * (W.tripleMass h h h * h ^ 2 - (1 - h)) = 0 := by grind
  rcases Rat.mul_eq_zero.mp e2 with z | z <;> grind

theorem tripleMass_hhh_pos (hh : 0 < h) (h1 : h < 1) : 0 < W.tripleMass h h h := by
  rw [W.tripleMass_hhh hh]; exact div_pos (by grind) (Rat.pow_pos hh)

/-- Triples with exactly two nonzero inner products have mass strictly `0`. -/
theorem tripleMass_hh0 (hh : 0 < h) : W.tripleMass h h 0 = 0 := by
  have e : W.tripleMass h h 0 = 0 * expect W.triple (fun _ => 1) := by
    rw [tripleMass, ← expect_smul]
    refine expect_congr _ _ _ fun p hp h0 => ?_
    have ne : h ≠ 0 := ne_of_pos hh
    have ne' : (0 : Rat) ≠ h := fun e => ne e.symm
    rcases W.triple_support hh p hp h0 with z | z | z | z | z <;> rw [z] <;>
      simp only [Prod.mk.injEq, ne, ne', and_false, false_and, and_self, ite_false] <;> grind
  rw [e, Rat.zero_mul]

theorem tripleMass_h00 (hh : 0 < h) :
    W.tripleMass h 0 0 = (N - 2) * W.pairMass h - W.tripleMass h h h := by
  have m := W.marginal (fun a => if a = h then 1 else 0)
  have e : expect W.triple (fun p => if p.1 = h then (1 : Rat) else 0)
      = W.tripleMass h 0 0 + W.tripleMass h h h := by
    rw [tripleMass, tripleMass, ← expect_add]
    refine expect_congr _ _ _ fun p hp h0 => ?_
    have ne : h ≠ 0 := ne_of_pos hh
    have ne' : (0 : Rat) ≠ h := fun e => ne e.symm
    rcases W.triple_support hh p hp h0 with z | z | z | z | z <;> rw [z] <;>
      simp only [Prod.mk.injEq, ne, ne', and_false, false_and, and_self, ite_true, ite_false] <;>
      grind
  rw [e] at m
  rw [pairMass]; grind

theorem tripleMass_000 (hh : 0 < h) :
    W.tripleMass 0 0 0 = (N - 2) * W.pairMass 0 - 2 * W.tripleMass h 0 0 := by
  have m := W.marginal (fun a => if a = 0 then 1 else 0)
  have s1 : W.tripleMass 0 h 0 = W.tripleMass h 0 0 := by
    have s := W.swap12 (fun a b c => if (a, b, c) = (h, 0, 0) then 1 else 0)
    refine Eq.trans ?_ s
    refine expect_congr _ _ _ fun p _ _ => ?_
    obtain ⟨w, a, b, c⟩ := p
    simp only [Prod.mk.injEq]; grind
  have s2 : W.tripleMass 0 0 h = W.tripleMass 0 h 0 := by
    have s := W.swap23 (fun a b c => if (a, b, c) = (0, h, 0) then 1 else 0)
    refine Eq.trans ?_ s
    refine expect_congr _ _ _ fun p _ _ => ?_
    obtain ⟨w, a, b, c⟩ := p
    simp only [Prod.mk.injEq]; grind
  have e : expect W.triple (fun p => if p.1 = 0 then (1 : Rat) else 0)
      = W.tripleMass 0 0 0 + (W.tripleMass 0 h 0 + W.tripleMass 0 0 h) := by
    rw [tripleMass, tripleMass, tripleMass, ← expect_add, ← expect_add]
    refine expect_congr _ _ _ fun p hp h0 => ?_
    have ne : h ≠ 0 := ne_of_pos hh
    have ne' : (0 : Rat) ≠ h := fun e => ne e.symm
    rcases W.triple_support hh p hp h0 with z | z | z | z | z <;> rw [z] <;>
      simp only [Prod.mk.injEq, ne, ne', and_false, false_and, and_self, ite_true, ite_false] <;>
      grind
  rw [e, s2, s1] at m
  rw [pairMass]; grind

/-- **Uniqueness.**  Every Welch-attaining three-point measure has exactly the masses of the table
`T*`: with `r = 1/h` and `b = N - 1 - r` they are
`r, b, r(r-1), 0, r b, b(b-1-r)`, and there is no other support. -/
theorem table_unique (hh : 0 < h) {r b : Rat} (hr : r * h = 1) (hb : b = N - 1 - r) :
    W.pairMass h = r ∧ W.pairMass 0 = b ∧ W.tripleMass h h h = r * (r - 1)
    ∧ W.tripleMass h h 0 = 0 ∧ W.tripleMass h 0 0 = r * b
    ∧ W.tripleMass 0 0 0 = b * (b - 1 - r) := by
  have e1 : W.pairMass h = r := by
    have p := W.pairMass_h hh
    have q : h * (W.pairMass h - r) = 0 := by grind
    rcases Rat.mul_eq_zero.mp q with z | z <;> grind
  have e2 := W.pairMass_zero hh
  have e3 : W.tripleMass h h h = r * (r - 1) := by
    rw [W.tripleMass_hhh hh]
    refine div_eq_of_eq_mul (ne_of_pos (Rat.pow_pos hh)) ?_
    have : r * (r - 1) * h ^ 2 = (r * h) * (r * h - h) := by grind
    rw [this, hr]; grind
  have e4 := W.tripleMass_h00 hh
  have e5 := W.tripleMass_000 hh
  rw [e1] at e2 e4
  rw [e3] at e4
  rw [e2] at e5
  rw [e4] at e5
  exact ⟨e1, by rw [e2, hb], e3, W.tripleMass_hh0 hh, by rw [e4, hb]; grind,
    by rw [e5, hb]; grind⟩

/-! ### The two obstructions for `1/2 < h < 1` -/

/-- Gram feasibility of every triple of positive mass. -/
def GramFeasible : Prop :=
  ∀ p ∈ W.triple, p.1 ≠ 0 → 0 ≤ gram3 (-p.2.1) (-p.2.2.1) (-p.2.2.2)

end WelchThreePoint

theorem gram3_clique (h : Rat) : gram3 (-h) (-h) (-h) = (1 - 2 * h) * (1 + h) ^ 2 := by
  rw [gram3]; grind

theorem gram3_clique_neg {h : Rat} (h1 : 1 / 2 < h) : (1 - 2 * h) * (1 + h) ^ 2 < 0 := by
  have p := Rat.mul_pos (show 0 < 2 * h - 1 by grind) (Rat.pow_pos (n := 2) (show 0 < 1 + h by grind))
  grind

theorem gram3_three_two : (1 - 2 * (2 / 3 : Rat)) * (1 + 2 / 3) ^ 2 = -25 / 27 := by
  decide +kernel

/-- Obstruction (i): positive mass sits on Gram-infeasible triples. -/
theorem WelchThreePoint.not_gramFeasible {N h : Rat} (W : WelchThreePoint N h) (h1 : 1 / 2 < h)
    (h2 : h < 1) : ¬ W.GramFeasible := by
  intro g
  have hh : 0 < h := by grind
  have pos := W.tripleMass_hhh_pos hh h2
  have e : W.tripleMass h h h = 0 * expect W.triple (fun _ => 1) := by
    rw [tripleMass, ← expect_smul]
    refine expect_congr _ _ _ fun p hp h0 => ?_
    have gp := g p hp h0
    have ne : p.2 ≠ (h, h, h) := by
      intro z
      rw [z, gram3_clique] at gp
      have := gram3_clique_neg h1
      grind
    rw [ite_eq_right ne]; grind
  rw [e, Rat.zero_mul] at pos
  exact Rat.lt_irrefl pos

/-- The rooted degree-`j` form evaluated on the indicator of the `h`-shell: diagonal terms `y = z`
contribute `P_j(1) = 1`, and `y ≠ z` contribute `P_j` of the projected inner product. -/
def WelchThreePoint.rootedDiagonal {N h : Rat} (W : WelchThreePoint N h) (D j : Nat) : Rat :=
  W.pairMass h + expect W.triple (fun p =>
    if p.1 = h ∧ p.2.1 = h then gegenbauerP D j ((-p.2.2 - h ^ 2) / (1 - h ^ 2)) else 0)

/-- That form equals `r M_j(1,1)`; no Gram-support hypothesis is used. -/
theorem WelchThreePoint.rootedDiagonal_eq {N h : Rat} (W : WelchThreePoint N h) (hh : 0 < h)
    (h2 : h < 1) (D j : Nat) {r : Rat} (hr : r * h = 1) :
    W.rootedDiagonal D j = r * M11 D j r := by
  have u := W.table_unique hh hr rfl
  have hr0 : 0 < r := by
    have e : r = h⁻¹ := (Rat.inv_eq_of_mul_eq_one (by grind)).symm
    rw [e]; exact Rat.inv_pos.mpr hh
  have hr1 : 0 < r - 1 := by
    have := Rat.mul_pos hr0 (show 0 < 1 - h by grind)
    grind
  have hsq : 0 < (1 - h) * (1 + h) := Rat.mul_pos (by grind) (by grind)
  have tau : (-h - h ^ 2) / (1 - h ^ 2) = -1 / (r - 1) := by
    have c := Rat.mul_inv_cancel (r - 1) (by grind)
    refine div_eq_of_eq_mul (by grind) ?_
    rw [Rat.div_def]
    generalize (r - 1)⁻¹ = i at *
    have q : (r - 1) * ((-h - h ^ 2) - -1 * i * (1 - h ^ 2)) = 0 := by grind
    rcases Rat.mul_eq_zero.mp q with z | z <;> grind
  have e : expect W.triple (fun p =>
      if p.1 = h ∧ p.2.1 = h then gegenbauerP D j ((-p.2.2 - h ^ 2) / (1 - h ^ 2)) else 0)
      = gegenbauerP D j (-1 / (r - 1)) * W.tripleMass h h h := by
    rw [tripleMass, ← expect_smul]
    refine expect_congr _ _ _ fun p hp h0 => ?_
    have ne : h ≠ 0 := ne_of_pos hh
    have ne' : (0 : Rat) ≠ h := fun e => ne e.symm
    rcases W.triple_support hh p hp h0 with z | z | z | z | z <;> rw [z] <;>
      simp only [Prod.mk.injEq, ne', and_false, false_and, and_self, ite_true, ite_false, tau] <;>
      grind
  rw [rootedDiagonal, e, u.1, u.2.2.1, M11]
  grind

theorem degree_three_diagonal_neg {D : Nat} (hD : 2 ≤ D) {r : Rat} (h1 : 1 < r) (h2 : r < 2) :
    M11 D 3 r < 0 := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  rw [(degree_three_entries hD h1 0).2.1]
  refine div_neg_of_neg ?_ (Rat.mul_pos (Rat.pow_pos (by grind)) (by grind))
  have := Rat.mul_pos (Rat.mul_pos (a := (D : Rat) + 2) (b := 2 - r) (by grind) (by grind))
    (show 0 < r by grind)
  grind

/-- Obstruction (ii) in shell coordinates: `0 < s < 1` makes `(D+2)(s-1)(s+1)/(s^2(D-1))`
negative. -/
theorem degree_three_formula_neg {D : Nat} (hD : 2 ≤ D) {s : Rat} (h1 : 0 < s) (h2 : s < 1) :
    ((D : Rat) + 2) * (s - 1) * (s + 1) / (s ^ 2 * ((D : Rat) - 1)) < 0 := by
  have h := degree_three_diagonal_neg hD (r := s + 1) (by grind) (by grind)
  rw [(degree_three_entries hD (r := s + 1) (by grind) 0).2.1] at h
  have e : s + 1 - 1 = s := by grind
  rw [e] at h
  exact h

/-- Obstruction (ii): the rooted degree-three form is negative on the `h`-shell indicator. -/
theorem WelchThreePoint.rooted_degree_three_neg {N h : Rat} (W : WelchThreePoint N h)
    (h1 : 1 / 2 < h) (h2 : h < 1) {D : Nat} (hD : 2 ≤ D) : W.rootedDiagonal D 3 < 0 := by
  have hh : 0 < h := by grind
  have hr : h⁻¹ * h = 1 := Rat.inv_mul_cancel h (ne_of_pos hh)
  have hi : 0 < h⁻¹ := Rat.inv_pos.mpr hh
  rw [W.rootedDiagonal_eq hh h2 D 3 hr]
  have a : 1 < h⁻¹ := by
    have := Rat.mul_pos hi (show 0 < 1 - h by grind); grind
  have b : h⁻¹ < 2 := by
    have := Rat.mul_pos hi (show 0 < 2 * h - 1 by grind); grind
  have := Rat.mul_pos hi (show 0 < -M11 D 3 h⁻¹ by
    have := degree_three_diagonal_neg hD a b; grind)
  grind

/-- **Theorem 2, negative direction.**  For `d/2 < k < d` a Welch-attaining three-point measure
violates both the Gram constraint and the rooted degree-three constraint. -/
theorem no_three_point_attainment {d k : Nat} (h1 : d < 2 * k) (h2 : k < d)
    (W : WelchThreePoint ((d : Rat) + k) ((k : Rat) / d)) :
    ¬ W.GramFeasible ∧ W.rootedDiagonal (d - 1) 3 < 0 := by
  have hd : (0 : Rat) < d := Rat.natCast_pos.mpr (by omega)
  have a : 1 / 2 < (k : Rat) / d := by
    rw [Rat.lt_div_iff hd]
    have h : (d : Rat) < ((2 * k : Nat) : Rat) := Rat.natCast_lt_natCast.mpr h1
    rw [Rat.natCast_mul] at h
    have e : ((2 : Nat) : Rat) = 2 := rfl
    rw [e] at h; grind
  have b : (k : Rat) / d < 1 := by
    rw [Rat.div_lt_iff hd]
    have h : (k : Rat) < d := Rat.natCast_lt_natCast.mpr h2
    grind
  exact ⟨W.not_gramFeasible a b, W.rooted_degree_three_neg a b (by omega)⟩

/-- The structure is inhabited for all `r ≥ 1`, `k ≥ 2`, in particular throughout `1/2 < h < 1`:
the negative theorem is not vacuous, and only the two obstructions exclude the table. -/
def forcedWelch (r k : Rat) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    WelchThreePoint (k * (r + 1)) (1 / r) where
  pair := [(r, 1 / r), ((k - 1) * (r + 1), 0)]
  triple := [(r * (r - 1), (1 / r, 1 / r, 1 / r)),
    (r * ((k - 1) * (r + 1)), (1 / r, 0, 0)), (r * ((k - 1) * (r + 1)), (0, 1 / r, 0)),
    (r * ((k - 1) * (r + 1)), (0, 0, 1 / r)),
    ((k - 1) * (r + 1) * ((k - 2) * (r + 1)), (0, 0, 0))]
  pair_mass := by
    have hb : 0 ≤ (k - 1) * (r + 1) := Rat.mul_nonneg (by grind) (by grind)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with e | e <;> subst e
    · show 0 ≤ r; grind
    · exact hb
  pair_mag := by
    have hi : 0 ≤ 1 / r := div_nonneg (by decide) (by grind)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with e | e <;> subst e
    · exact hi
    · exact Rat.le_refl
  triple_mass := by
    have hb : 0 ≤ (k - 1) * (r + 1) := Rat.mul_nonneg (by grind) (by grind)
    have hb2 : 0 ≤ (k - 2) * (r + 1) := Rat.mul_nonneg (by grind) (by grind)
    have hr0 : 0 ≤ r := by grind
    have hr1 : 0 ≤ r - 1 := by grind
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with e | e | e | e | e <;> subst e
    · exact Rat.mul_nonneg hr0 hr1
    · exact Rat.mul_nonneg hr0 hb
    · exact Rat.mul_nonneg hr0 hb
    · exact Rat.mul_nonneg hr0 hb
    · exact Rat.mul_nonneg hb hb2
  triple_mag := by
    have hi : 0 ≤ 1 / r := div_nonneg (by decide) (by grind)
    have h0 : (0 : Rat) ≤ 0 := Rat.le_refl
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with e | e | e | e | e <;> subst e
    · exact ⟨hi, hi, hi⟩
    · exact ⟨hi, h0, h0⟩
    · exact ⟨h0, hi, h0⟩
    · exact ⟨h0, h0, hi⟩
    · exact ⟨h0, h0, h0⟩
  total := by simp only [expect]; grind
  marginal := by
    intro f
    simp only [expect]
    generalize f (1 / r) = x
    generalize f 0 = y
    grind
  swap12 := by
    intro F
    simp only [expect]
    generalize F (1 / r) 0 0 = x
    generalize F 0 (1 / r) 0 = y
    grind
  swap23 := by
    intro F
    simp only [expect]
    generalize F 0 0 (1 / r) = x
    generalize F 0 (1 / r) 0 = y
    grind
  second := by
    have c := Rat.mul_inv_cancel r (by grind)
    simp only [expect, Rat.div_def]
    generalize r⁻¹ = i at *
    grind
  first_le := by
    have c := Rat.mul_inv_cancel r (by grind)
    simp only [expect, Rat.div_def]
    generalize r⁻¹ = i at *
    grind
  path := by
    have c := Rat.mul_inv_cancel r (by grind)
    simp only [expect, Rat.div_def]
    generalize r⁻¹ = i at *
    grind
  triangle := by
    have c := Rat.mul_inv_cancel r (by grind)
    simp only [expect, Rat.div_def]
    generalize r⁻¹ = i at *
    grind

/-! ### Uniqueness as finite linear algebra -/

/-- The equations of a symmetric table supported on `{1, -h, 0}`: `one` is the diagonal mass,
`pa, p0` the pair masses, and `taaa, taa0, ta00, t000` the masses of one ordered triple of each
type. -/
structure SixTypeTable (N h : Rat) where
  /-- mass of `(1,1,1)` -/
  one : Rat
  /-- mass of `-h` (and of `(1,-h,-h)`) -/
  pa : Rat
  /-- mass of `0` (and of `(1,0,0)`) -/
  p0 : Rat
  /-- mass of `(-h,-h,-h)` -/
  taaa : Rat
  /-- mass of `(-h,-h,0)` -/
  taa0 : Rat
  /-- mass of `(-h,0,0)` -/
  ta00 : Rat
  /-- mass of `(0,0,0)` -/
  t000 : Rat
  diag : one = 1
  count : one + pa + p0 = N
  second : pa * h ^ 2 = h
  path : (taaa + taa0) * h ^ 3 = h * (pa * h) - pa * h ^ 3
  triangle : taaa * h ^ 3 = h * (1 - h)
  marginal_a : taaa + 2 * taa0 + ta00 = (N - 2) * pa
  marginal_0 : taa0 + 2 * ta00 + t000 = (N - 2) * p0

/-- The linear system has exactly one solution. -/
theorem SixTypeTable.unique {N h r b : Rat} (T : SixTypeTable N h) (hr : r * h = 1)
    (hb : b = N - 1 - r) :
    T.one = 1 ∧ T.pa = r ∧ T.p0 = b ∧ T.taaa = r * (r - 1) ∧ T.taa0 = 0 ∧ T.ta00 = r * b
    ∧ T.t000 = b * (b - 1 - r) := by
  obtain ⟨one, pa, p0, taaa, taa0, ta00, t000, e1, e2, e3, e4, e5, e6, e7⟩ := T
  simp only
  have a1 : pa = r := by
    have : pa * (r * h) ^ 2 = r * (r * h) := by grind
    rw [hr] at this; grind
  have a2 : taaa = r * (r - 1) := by
    have : taaa * (r * h) ^ 3 = r * (r * h) * (r - r * h) := by grind
    rw [hr] at this; grind
  have a3 : taa0 = 0 := by
    have : (taaa + taa0) * (r * h) ^ 3 = r * (pa * (r * h) ^ 2) - pa * (r * h) ^ 3 := by grind
    rw [hr] at this; grind
  clear e3 e4 e5
  refine ⟨e1, a1, ?_, a2, a3, ?_, ?_⟩ <;> grind

/-- The solution exists. -/
def forcedTable (r b h : Rat) (hr : r * h = 1) : SixTypeTable (1 + r + b) h where
  one := 1
  pa := r
  p0 := b
  taaa := r * (r - 1)
  taa0 := 0
  ta00 := r * b
  t000 := b * (b - 1 - r)
  diag := rfl
  count := rfl
  second := by grind
  path := by grind
  triangle := by grind
  marginal_a := by grind
  marginal_0 := by grind

/-! ## Theorem 3: the `m`-point hierarchy cutoff -/

/-- `r (r-1) ... (r-n+1)`. -/
def fallingFact (r : Rat) : (n : Nat) → Rat
  | 0 => 1
  | n + 1 => fallingFact r n * (r - n)

/-- The `l = 0` block rooted at `m - 2` points: the total form splits over the clique indicator
`I` of the roots and its complement `1 - I`, and both parts are positive semidefinite. -/
structure RootedLZero (F : Type) where
  /-- the form `B(1; f, g)` -/
  total : F → F → Rat
  /-- the form `B(I; f, g)` -/
  ind : F → F → Rat
  /-- the form `B(1 - I; f, g)` -/
  comp : F → F → Rat
  split : ∀ f g, total f g = ind f g + comp f g
  ind_psd : ∀ f g (x y : Rat), 0 ≤ ind f f * x ^ 2 + 2 * ind f g * x * y + ind g g * y ^ 2
  comp_nonneg : ∀ f, 0 ≤ comp f f

theorem RootedLZero.ind_nonneg {F : Type} (B : RootedLZero F) (f : F) : 0 ≤ B.ind f f := by
  have h := B.ind_psd f f 1 0
  grind

/-- Cauchy-Schwarz from the `2 x 2` positive semidefinite condition. -/
theorem RootedLZero.cauchy_schwarz {F : Type} (B : RootedLZero F) (f g : F) :
    B.ind f g ^ 2 ≤ B.ind f f * B.ind g g := by
  have n1 := B.ind_nonneg f
  have n2 := B.ind_nonneg g
  have hq := B.ind_psd f g
  generalize B.ind f f = p at *
  generalize B.ind g g = q at *
  generalize B.ind f g = c at *
  rcases Rat.le_iff_lt_or_eq.mp n1 with h | h
  · have h1 := hq (-c) p
    have h2 : 0 ≤ p * (p * q - c ^ 2) := by grind
    have := nonneg_of_mul_nonneg h h2
    grind
  · have h1 := hq (-(q + 1) * c) (c ^ 2)
    have h2 := hq (-(q + 1)) c
    rw [← h] at h2 ⊢
    have h3 : 0 ≤ -((q + 2) * c ^ 2) := by grind
    have h4 := sq_nonneg c
    have h5 := Rat.mul_nonneg n2 h4
    grind

/-- If the total form kills `f`, positivity of both parts makes `B(I; f, g) = 0` for all `g`. -/
theorem RootedLZero.ind_orthogonal {F : Type} (B : RootedLZero F) {f : F}
    (h : B.total f f = 0) (g : F) : B.ind f g = 0 := by
  have a := B.ind_nonneg f
  have b := B.comp_nonneg f
  have c := B.split f f
  have z : B.ind f f = 0 := by grind
  have cs := B.cauchy_schwarz f g
  rw [z, Rat.zero_mul] at cs
  exact eq_zero_of_sq_eq_zero (Rat.le_antisymm cs (sq_nonneg _))

/-- The rooted data of a Welch-attaining `m`-point measure.  `E t` is the mass, per point, of
ordered `t`-cliques (all inner products `-h`).  At level `t` the test functions are
`f1 = <x_1, y>^2 - 1/d` and `f2 t`, the indicator that `z` completes the `t - 2` roots to a
`(t-1)`-clique.  In `eval`, `y` runs over all points: `y = x_1`, the other `t - 2` members of the
clique, the points completing it to a `t`-clique, and the remaining ones, which clique equivalence
makes orthogonal to `x_1`. -/
structure CliqueHierarchy (F : Type) (d k : Rat) (m : Nat) where
  /-- clique masses -/
  E : Nat → Rat
  /-- mass of `(t-1)`-cliques together with a point outside every extension -/
  rest : Nat → Rat
  /-- rooted `l = 0` blocks -/
  forms : Nat → RootedLZero F
  /-- the tight-frame test function -/
  f1 : F
  /-- the clique-completion test function -/
  f2 : Nat → F
  one : E 1 = 1
  welch : ∀ t, 2 ≤ t → t ≤ m → (forms t).total f1 f1 = 0
  count : ∀ t, 2 ≤ t → t ≤ m →
    E (t - 1) + ((t : Rat) - 2) * E (t - 1) + E t + rest t = (d + k) * E (t - 1)
  eval : ∀ t, 2 ≤ t → t ≤ m → (forms t).ind f1 (f2 t)
    = (1 - 1 / d) * E (t - 1) + ((k / d) ^ 2 - 1 / d) * (((t : Rat) - 2) * E (t - 1))
      + ((k / d) ^ 2 - 1 / d) * E t + (0 - 1 / d) * rest t

/-- The clique recurrence `E[I_t] = (r - (t-2)) E[I_{t-1}]`. -/
theorem CliqueHierarchy.recurrence {F : Type} {d k : Rat} {m : Nat} (H : CliqueHierarchy F d k m)
    (hd : 0 < d) (hk : 0 < k) {t : Nat} (h2 : 2 ≤ t) (hm : t ≤ m) :
    H.E t = (d / k - ((t : Rat) - 2)) * H.E (t - 1) := by
  have z := (H.forms t).ind_orthogonal (H.welch t h2 hm) (H.f2 t)
  rw [H.eval t h2 hm] at z
  have c := H.count t h2 hm
  have a := Rat.mul_inv_cancel d (by grind)
  have b := Rat.mul_inv_cancel k (by grind)
  simp only [Rat.div_def] at *
  generalize H.E t = e1 at *
  generalize H.E (t - 1) = e0 at *
  generalize H.rest t = o at *
  generalize (t : Rat) = s at *
  generalize d⁻¹ = i at *
  generalize k⁻¹ = j at *
  have co : o = (d + k) * e0 - e0 - (s - 2) * e0 - e1 := by grind
  subst co
  clear c
  -- multiply the orthogonality relation by `d^2 / k^2`
  have y : (e0 * (1 + (s - 2) * (k * i) ^ 2) + (k * i) ^ 2 * e1 - i * (d + k) * e0) = 0 := by grind
  have y2 : (k * j) ^ 2 * (d * i) ^ 2 * e1 = (d * j) ^ 2 * e0 * (i * k + (d * i) - 1)
      - (s - 2) * (k * j) ^ 2 * (d * i) ^ 2 * e0 := by grind
  rw [a, b] at y2
  have y3 : (d * j) ^ 2 * e0 * (i * k + 1 - 1) = d * j * (d * i) * (k * j) * e0 := by grind
  rw [y3, a, b] at y2
  grind

/-- Closed form `E[I_m] = r (r-1) ... (r-m+2)`. -/
theorem CliqueHierarchy.clique_mass {F : Type} {d k : Rat} {m : Nat}
    (H : CliqueHierarchy F d k m) (hd : 0 < d) (hk : 0 < k) :
    ∀ n, n + 1 ≤ m → H.E (n + 1) = fallingFact (d / k) n := by
  intro n
  induction n with
  | zero => intro _; exact H.one
  | succ n ih =>
    intro hm
    have r := H.recurrence hd hk (t := n + 1 + 1) (by omega) hm
    have i := ih (by omega)
    have e : n + 1 + 1 - 1 = n + 1 := by omega
    rw [e, i] at r
    rw [r, fallingFact, Rat.natCast_add, Rat.natCast_add]
    have o : ((1 : Nat) : Rat) = 1 := rfl
    rw [o]; grind

/-- The structure is inhabited at every level, so the cutoff theorem is not vacuous. -/
def forcedHierarchy (d k : Rat) (hd : 0 < d) (hk : 0 < k) (m : Nat) :
    CliqueHierarchy Unit d k m where
  E t := fallingFact (d / k) (t - 1)
  rest t := (d + k) * fallingFact (d / k) (t - 1 - 1) - fallingFact (d / k) (t - 1 - 1)
    - ((t : Rat) - 2) * fallingFact (d / k) (t - 1 - 1) - fallingFact (d / k) (t - 1)
  forms _ := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => by decide +kernel,
    fun _ _ x y => by grind, fun _ => Rat.le_refl⟩
  f1 := ()
  f2 _ := ()
  one := rfl
  welch _ _ _ := rfl
  count t _ _ := by grind
  eval t h2 _ := by
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
    have e1 : n + 2 - 1 = n + 1 := by omega
    have e2 : n + 1 - 1 = n := by omega
    have o : ((2 : Nat) : Rat) = 2 := rfl
    rw [e1, e2, fallingFact, Rat.natCast_add, o]
    have a := Rat.mul_inv_cancel d (by grind)
    have b := Rat.mul_inv_cancel k (by grind)
    simp only [Rat.div_def]
    generalize fallingFact (d * k⁻¹) n = f at *
    generalize (n : Rat) = s at *
    generalize d⁻¹ = i at *
    generalize k⁻¹ = j at *
    have g : 1 * f + (k * i) ^ 2 * (s * f) + (k * i) ^ 2 * (f * (d * j - s))
        - i * ((d + k) * f) = f * (1 + (k * i) * (d * i) * (k * j) - d * i - k * i) := by grind
    rw [a, b] at g
    grind

/-! ### The clique Gram matrix -/

/-- `m`-clique Gram determinant `(1 - (m-1)/r)(1 + 1/r)^(m-1)`. -/
def cliqueDet (r : Rat) (m : Nat) : Rat :=
  (1 - ((m : Rat) - 1) / r) * (1 + 1 / r) ^ (m - 1)

/-- Determinant by Gaussian elimination: pivot times the determinant of the Schur complement. -/
def elimDet : (n : Nat) → (Nat → Nat → Rat) → Rat
  | 0, _ => 1
  | n + 1, M => M 0 0 * elimDet n (fun i j => M (i + 1) (j + 1) - M (i + 1) 0 * M 0 (j + 1) / M 0 0)

/-- The matrix `alpha I + beta J`. -/
def shiftedOnes (alpha beta : Rat) (i j : Nat) : Rat := (if i = j then alpha else 0) + beta

/-- Gram matrix of a clique with all inner products `-1/r`: `(1 + 1/r) I - (1/r) J`. -/
def cliqueGram (r : Rat) : Nat → Nat → Rat := shiftedOnes (1 + 1 / r) (-(1 / r))

theorem cliqueGram_entries (r : Rat) (i j : Nat) :
    cliqueGram r i j = if i = j then 1 else -(1 / r) := by
  rw [cliqueGram, shiftedOnes]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h]; grind
  · rw [ite_eq_right h, ite_eq_right h]; grind

/-- `det(alpha I + beta J) = alpha^n (alpha + (n+1) beta)` in size `n+1`, whenever the pivots are
nonzero. -/
theorem elimDet_shiftedOnes {alpha : Rat} (ha : alpha ≠ 0) :
    ∀ (n : Nat) (beta : Rat), (∀ i, 1 ≤ i → i ≤ n → alpha + (i : Rat) * beta ≠ 0) →
      elimDet (n + 1) (shiftedOnes alpha beta) = alpha ^ n * (alpha + ((n : Rat) + 1) * beta) := by
  intro n
  induction n with
  | zero =>
    intro beta _
    have z : ((0 : Nat) : Rat) = 0 := rfl
    simp only [elimDet, shiftedOnes, ite_true, z]
    grind
  | succ n ih =>
    intro beta hp
    have o : ((1 : Nat) : Rat) = 1 := rfl
    have p1 : alpha + beta ≠ 0 := by
      have := hp 1 (by omega) (by omega); rw [o] at this; grind
    have c := Rat.mul_inv_cancel (alpha + beta) p1
    have schur : (fun i j => shiftedOnes alpha beta (i + 1) (j + 1)
        - shiftedOnes alpha beta (i + 1) 0 * shiftedOnes alpha beta 0 (j + 1)
          / shiftedOnes alpha beta 0 0) = shiftedOnes alpha (alpha * beta * (alpha + beta)⁻¹) := by
      funext i j
      have n1 : ¬ (i + 1 = 0) := by omega
      have n2 : ¬ (0 = j + 1) := by omega
      simp only [shiftedOnes, Nat.add_right_cancel_iff, n1, n2, ite_false, ite_true, Rat.div_def]
      generalize (if i = j then alpha else 0) = e
      generalize (alpha + beta)⁻¹ = l at *
      grind
    have step : ∀ x : Rat, alpha + x * (alpha * beta * (alpha + beta)⁻¹)
        = alpha * (alpha + beta)⁻¹ * (alpha + (x + 1) * beta) := by
      intro x
      generalize (alpha + beta)⁻¹ = l at *
      grind
    have hp' : ∀ i, 1 ≤ i → i ≤ n →
        alpha + (i : Rat) * (alpha * beta * (alpha + beta)⁻¹) ≠ 0 := by
      intro i _ h2 h0
      rw [step] at h0
      have q := hp (i + 1) (by omega) (by omega)
      rw [Rat.natCast_add, o] at q
      rcases Rat.mul_eq_zero.mp h0 with h | h
      · rcases Rat.mul_eq_zero.mp h with h | h
        · exact ha h
        · rw [h] at c; grind
      · exact q h
    have r := ih _ hp'
    rw [elimDet, schur, r, step, Rat.natCast_add, o]
    have e00 : shiftedOnes alpha beta 0 0 = alpha + beta := by
      simp only [shiftedOnes, ite_true]
    rw [e00, Rat.pow_succ]
    generalize alpha ^ n = P
    generalize (alpha + beta)⁻¹ = l at *
    generalize (n : Rat) = x
    have e : (alpha + beta) * (P * (alpha * l * (alpha + (x + 1 + 1) * beta)))
        = ((alpha + beta) * l) * (P * alpha * (alpha + (x + 1 + 1) * beta)) := by grind
    rw [e, c, Rat.one_mul]

/-- The formula `cliqueDet` is the determinant of the clique Gram matrix, for every size `m ≥ 1`
and every `r > 0` that is not one of the integers `1, ..., m-1` (where a pivot vanishes). -/
theorem elimDet_cliqueGram {r : Rat} (hr : 0 < r) (n : Nat)
    (hne : ∀ i : Nat, 1 ≤ i → i ≤ n → r ≠ (i : Rat)) :
    elimDet (n + 1) (cliqueGram r) = cliqueDet r (n + 1) := by
  have c := Rat.mul_inv_cancel r (by grind)
  have hi : 0 < r⁻¹ := Rat.inv_pos.mpr hr
  have o : ((1 : Nat) : Rat) = 1 := rfl
  rcases n with _ | n
  · rw [elimDet, elimDet, cliqueGram_entries, cliqueDet, o]
    simp only [ite_true]
    rw [Rat.pow_zero, Rat.div_def]; grind
  · rw [cliqueGram, elimDet_shiftedOnes (by rw [Rat.div_def]; grind), cliqueDet,
      Rat.natCast_add (n + 1) 1, o]
    · have e : n + 1 + 1 - 1 = n + 1 := by omega
      rw [e]
      simp only [Rat.div_def]
      generalize (1 + 1 * r⁻¹) ^ (n + 1) = P
      generalize ((n + 1 : Nat) : Rat) = x
      generalize r⁻¹ = i at *
      grind
    · intro i h1 h2
      -- the `i`-th pivot numerator is `(1/r)(r - (i - 1))`
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [Rat.natCast_add, o, Rat.div_def]
      intro h0
      have q : r⁻¹ * (r - (j : Rat)) = 0 := by grind
      rcases Rat.mul_eq_zero.mp q with h | h
      · grind
      · rcases Nat.eq_zero_or_pos j with z | z
        · subst z
          have z : ((0 : Nat) : Rat) = 0 := rfl
          rw [z] at h; grind
        · exact hne j z (by omega) (by grind)

/-- Finite sum over `0, ..., n-1`. -/
def sumTo : (n : Nat) → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr {f g : Nat → Rat} : ∀ n, (∀ i, i < n → f i = g i) → sumTo n f = sumTo n g := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [sumTo, sumTo, ih fun i hi => h i (by omega), h n (by omega)]

theorem sumTo_const (c : Rat) (n : Nat) : sumTo n (fun _ => c) = n * c := by
  have o : ((1 : Nat) : Rat) = 1 := rfl
  have z : ((0 : Nat) : Rat) = 0 := rfl
  induction n with
  | zero => rw [sumTo, z, Rat.zero_mul]
  | succ n ih => rw [sumTo, ih, Rat.natCast_add, o]; grind

theorem sumTo_delta (c : Rat) (i : Nat) :
    ∀ n, sumTo n (fun j => if i = j then c else 0) = if i < n then c else 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, ih]
    rcases Nat.lt_trichotomy i n with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega)]; grind
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left (by omega)]; grind
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; grind

theorem sumTo_add (f g : Nat → Rat) (n : Nat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => rw [sumTo, sumTo, sumTo, ih]; grind

/-- Eigenvalue of the all-ones vector: every row of the `m`-clique Gram matrix sums to
`1 - (m-1)/r`. -/
theorem cliqueGram_row_sum (r : Rat) {m i : Nat} (hi : i < m) :
    sumTo m (cliqueGram r i) = 1 - ((m : Rat) - 1) / r := by
  have e : sumTo m (cliqueGram r i)
      = sumTo m (fun j => (if i = j then 1 + 1 / r else 0) + -(1 / r)) := rfl
  rw [e, sumTo_add, sumTo_delta, sumTo_const, ite_eq_left hi]
  simp only [Rat.div_def]; generalize r⁻¹ = l; grind

/-- Eigenvalue `1 + 1/r` on the differences `e_i - e_j` (dimension `m - 1`). -/
theorem cliqueGram_difference (r : Rat) (l i j : Nat) :
    cliqueGram r l i - cliqueGram r l j
      = (1 + 1 / r) * ((if l = i then 1 else 0) - (if l = j then 1 else 0)) := by
  rw [cliqueGram, shiftedOnes, shiftedOnes]
  by_cases h1 : l = i <;> by_cases h2 : l = j <;> simp only [h1, h2, ite_true, ite_false] <;> grind

/-- `1^T G 1 = m (1 - (m-1)/r)`: negativity of the determinant is witnessed by the all-ones vector,
so a clique with `m > r + 1` is not a Gram matrix in any dimension. -/
theorem cliqueGram_ones_form (r : Rat) (m : Nat) :
    sumTo m (fun i => sumTo m (cliqueGram r i)) = m * (1 - ((m : Rat) - 1) / r) := by
  rw [← sumTo_const]
  exact sumTo_congr m fun i hi => cliqueGram_row_sum r hi

/-! ### The cutoff -/

theorem fallingFact_pos {r : Rat} : ∀ n : Nat, (n : Rat) < r + 1 → 0 < fallingFact r n := by
  have o : ((1 : Nat) : Rat) = 1 := rfl
  intro n
  induction n with
  | zero => intro _; rw [fallingFact]; decide
  | succ n ih =>
    intro h
    rw [Rat.natCast_add, o] at h
    exact Rat.mul_pos (ih (by grind)) (by grind)

theorem cliqueDet_neg {r : Rat} (hr : 0 < r) {m : Nat} (h : r + 1 < m) : cliqueDet r m < 0 := by
  have c := Rat.mul_inv_cancel r (by grind)
  have hi : 0 < r⁻¹ := Rat.inv_pos.mpr hr
  rw [cliqueDet, Rat.div_def, Rat.div_def]
  have a : 0 < r⁻¹ * ((m : Rat) - 1 - r) := Rat.mul_pos hi (by grind)
  have p : 0 < (1 + 1 * r⁻¹) ^ (m - 1) := Rat.pow_pos (by grind)
  have q := Rat.mul_pos (show 0 < ((m : Rat) - 1) * r⁻¹ - 1 by grind) p
  generalize (1 + 1 * r⁻¹) ^ (m - 1) = P at *
  grind

theorem cliqueDet_nonneg {r : Rat} (hr : 0 < r) {m : Nat} (h : (m : Rat) ≤ r + 1) :
    0 ≤ cliqueDet r m := by
  have c := Rat.mul_inv_cancel r (by grind)
  have hi : 0 < r⁻¹ := Rat.inv_pos.mpr hr
  rw [cliqueDet, Rat.div_def, Rat.div_def]
  have a : 0 ≤ r⁻¹ * (r - ((m : Rat) - 1)) := Rat.mul_nonneg (Rat.le_of_lt hi) (by grind)
  exact Rat.mul_nonneg (by grind) (Rat.pow_nonneg (by grind))

theorem floor_bounds {d k : Nat} (hk : 1 ≤ k) (h : ¬ k ∣ d) :
    ((d / k : Nat) : Rat) < (d : Rat) / k ∧ (d : Rat) / k < ((d / k : Nat) : Rat) + 1 := by
  have hk' : (0 : Rat) < k := Rat.natCast_pos.mpr hk
  have e := cast_div_mod d k
  have h0 : d % k ≠ 0 := fun z => h (Nat.dvd_of_mod_eq_zero z)
  have a : (0 : Rat) < ((d % k : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h0)
  have b : ((d % k : Nat) : Rat) < k := Rat.natCast_lt_natCast.mpr (Nat.mod_lt _ hk)
  constructor
  · rw [Rat.lt_div_iff hk']; grind
  · rw [Rat.div_lt_iff hk']; grind

/-- **Universal cutoff.**  If `k` does not divide `d` and `q = floor(d/k)`, then at level
`m_cut = q + 2 ≥ 3` the forced clique mass is positive on a Gram-infeasible clique, and at level
`q + 3` the forced clique mass is itself negative. -/
theorem universal_cutoff {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) (h : ¬ k ∣ d) :
    3 ≤ d / k + 2
    ∧ 0 < fallingFact ((d : Rat) / k) (d / k + 2 - 1)
    ∧ cliqueDet ((d : Rat) / k) (d / k + 2) < 0
    ∧ fallingFact ((d : Rat) / k) (d / k + 2) < 0 := by
  have hq : 0 < d / k := Nat.div_pos hkd hk
  have hq' : (0 : Rat) < ((d / k : Nat) : Rat) := Rat.natCast_pos.mpr hq
  obtain ⟨a, b⟩ := floor_bounds hk h
  have o : ((1 : Nat) : Rat) = 1 := rfl
  have o2 : ((2 : Nat) : Rat) = 2 := rfl
  have p : 0 < fallingFact ((d : Rat) / k) (d / k + 1) :=
    fallingFact_pos _ (by rw [Rat.natCast_add, o]; grind)
  refine ⟨by omega, p, cliqueDet_neg (by grind) (by rw [Rat.natCast_add, o2]; grind), ?_⟩
  rw [fallingFact, Rat.natCast_add, o]
  have := Rat.mul_pos p (show 0 < ((d / k : Nat) : Rat) + 1 - (d : Rat) / k by grind)
  grind

/-- At the cutoff, `cliqueDet` is the determinant of the actual Gram matrix. -/
theorem cutoff_det_is_elimDet {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) (h : ¬ k ∣ d) :
    elimDet (d / k + 2) (cliqueGram ((d : Rat) / k)) = cliqueDet ((d : Rat) / k) (d / k + 2) := by
  have hq' : (0 : Rat) < ((d / k : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.div_pos hkd hk)
  obtain ⟨a, b⟩ := floor_bounds hk h
  have o : ((1 : Nat) : Rat) = 1 := rfl
  refine elimDet_cliqueGram (by grind) (d / k + 1) fun i _ _ hi => ?_
  rcases Nat.lt_or_ge (d / k) i with l | l
  · have := cast_le (show d / k + 1 ≤ i from l)
    rw [Rat.natCast_add, o] at this; grind
  · have := cast_le l; grind

/-- **Theorem 3.**  For `1 ≤ k ≤ d` with `k ∤ d`, no Welch-attaining `m`-point data exist for any
`m ≥ q + 2` in which cliques of positive mass are Gram-feasible; and for `m ≥ q + 3` they fail
already because a clique mass would be negative. -/
theorem hierarchy_cutoff {F : Type} {d k m : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) (h : ¬ k ∣ d)
    (H : CliqueHierarchy F (d : Rat) (k : Rat) m) :
    (d / k + 2 ≤ m → ¬ ∀ t, 1 ≤ t → t ≤ m → 0 < H.E t → 0 ≤ cliqueDet ((d : Rat) / k) t)
    ∧ (d / k + 3 ≤ m → ¬ ∀ t, 1 ≤ t → t ≤ m → 0 ≤ H.E t) := by
  obtain ⟨_, p, n, n2⟩ := universal_cutoff hk hkd h
  have hd' : (0 : Rat) < d := Rat.natCast_pos.mpr (by omega)
  have hk' : (0 : Rat) < k := Rat.natCast_pos.mpr hk
  constructor
  · intro hm g
    have e := H.clique_mass hd' hk' (d / k + 1) hm
    have := g (d / k + 2) (by omega) hm (by rw [e]; exact p)
    grind
  · intro hm g
    have e := H.clique_mass hd' hk' (d / k + 2) hm
    have := g (d / k + 3) (by omega) hm
    rw [e] at this
    grind

/-- Sharpness below the cutoff: for `t ≤ q + 1` the forced clique has positive mass and a
nonnegative Gram determinant, so this mechanism gives no obstruction. -/
theorem no_obstruction_below_cutoff {d k t : Nat} (hk : 1 ≤ k) (hkd : k ≤ d)
    (h1 : 1 ≤ t) (ht : t ≤ d / k + 1) :
    0 < fallingFact ((d : Rat) / k) (t - 1) ∧ 0 ≤ cliqueDet ((d : Rat) / k) t := by
  have hd' : (0 : Rat) < d := Rat.natCast_pos.mpr (by omega)
  have hk' : (0 : Rat) < k := Rat.natCast_pos.mpr hk
  have e := cast_div_mod d k
  have m0 : (0 : Rat) ≤ ((d % k : Nat) : Rat) := Rat.natCast_nonneg
  have o : ((1 : Nat) : Rat) = 1 := rfl
  have q : ((d / k : Nat) : Rat) ≤ (d : Rat) / k := by
    refine Rat.le_of_mul_le_mul_right (c := (k : Rat)) ?_ hk'
    rw [Rat.div_mul_cancel (by grind)]; grind
  have t1 := cast_le ht
  rw [Rat.natCast_add, o] at t1
  have t2 : ((t - 1 : Nat) : Rat) = (t : Rat) - 1 := cast_pred h1
  exact ⟨fallingFact_pos _ (by rw [t2]; grind), cliqueDet_nonneg (div_pos hd' hk') (by grind)⟩

/-- If `k ∣ d` there is no cutoff: with `r = q` an integer, forced clique masses are nonnegative at
every level and vanish as soon as the clique would be Gram-infeasible. -/
theorem no_cutoff_of_integer (q : Nat) :
    ∀ n, 0 ≤ fallingFact (q : Rat) n ∧ (q < n → fallingFact (q : Rat) n = 0) := by
  intro n
  rcases Nat.lt_or_ge q n with h | h
  · have z : fallingFact (q : Rat) n = 0 := by
      induction n with
      | zero => omega
      | succ n ih =>
        rw [fallingFact]
        rcases Nat.lt_or_ge q n with l | l
        · rw [ih l, Rat.zero_mul]
        · have e : q = n := by omega
          rw [e]; grind
    exact ⟨by rw [z]; exact Rat.le_refl, fun _ => z⟩
  · have := cast_le h
    exact ⟨Rat.le_of_lt (fallingFact_pos n (by grind)), fun l => absurd l (by omega)⟩

/-! ### Concrete instances -/

/-- `(3,2)`: cutoff at `m = 3`. -/
theorem cutoff_three_two : 3 / 2 + 2 = 3 ∧ fallingFact (3 / 2) 2 = 3 / 4
    ∧ cliqueDet (3 / 2) 3 = -25 / 27 ∧ fallingFact (3 / 2) 3 = -3 / 8 := by decide +kernel

/-- `(5,2)`: cutoff at `m = 4`. -/
theorem cutoff_five_two : 5 / 2 + 2 = 4 ∧ fallingFact (5 / 2) 3 = 15 / 8
    ∧ cliqueDet (5 / 2) 4 = -343 / 625 ∧ fallingFact (5 / 2) 4 = -15 / 16 := by decide +kernel

/-- `(5,2)`: the three-point bound still equals the Welch value `W = 49/5`: the table is
nonnegative, Gram-feasible, attains `W`, and all its rooted forms are nonnegative. -/
theorem five_two_three_point_attains (env : LaplaceEnvelopes 4) :
    welchValue 5 2 = 49 / 5
    ∧ (∀ p ∈ tripleTable (5 / 2) (7 / 2), 0 ≤ p.1 ∧ 0 ≤ gram3 p.2.1 p.2.2.1 p.2.2.2)
    ∧ 7 * expect [(1, 1), ((5 / 2 : Rat), -1 / (5 / 2)), (7 / 2, 0)] (fun t => t ^ 2) = 49 / 5
    ∧ ∀ (j : Nat) (v1 v2 : Rat), 0 ≤ shellForm 4 j (5 / 2) (7 / 2) v1 v2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun j v1 v2 => ?_⟩
  have h := rooted_forms_nonneg (d := 5) (k := 2) (by decide) (by decide) (by decide) env j v1 v2
  rw [params_five_two.1, params_five_two.2] at h
  exact h

/-- `(7,2)`: cutoff at `m = 5`. -/
theorem cutoff_seven_two : 7 / 2 + 2 = 5 ∧ fallingFact (7 / 2) 4 = 105 / 16
    ∧ cliqueDet (7 / 2) 5 = -6561 / 16807 ∧ fallingFact (7 / 2) 5 = -105 / 32 := by decide +kernel

end SphericalSDP
