/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GraphRayleigh.Basic

@[expose] public section

/-! Sharpness of the two response bounds by a common four-vertex synthesis.

The lower construction puts excess initial energy into a floating branch.
The upper construction puts a direct edge in parallel with the series arm.
Both clear the same denominators, including those of the test contrast. -/
open GraphRayleigh.Arith
open GraphRayleigh

namespace GraphRayleigh.Internal

private def pin (P z w : Int) : Voltage
  | 0 => P
  | 2 => z
  | 3 => w
  | _ => 0

private theorem fixed (P z w : Int) : Agrees [2, 3] (pin P 0 0) (pin P z w) := by
  intro i hi
  match i with
  | 0 | 1 | _ + 4 => rfl
  | 2 => exact False.elim (hi (.head _))
  | 3 => exact False.elim (hi (.tail _ (.head _)))

private theorem ground_form (g P z w : Int) (hg : 0 ≤ g) (v : Voltage) :
    form (groundArm g.toNat) (pin P z w) v = g * z * (v 2 - v 1) := by
  obtain ⟨j, rfl⟩ := ieq_ofNat_of_nonneg hg
  change (j : Int) * (z - 0) * (v 2 - v 1) + 0 = _
  rw [isub_eq, show -(0 : Int) = 0 by rfl, iadd_zero, iadd_zero]
  rfl

private theorem bundle_form (h k f P z w : Int)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hf : 0 ≤ f) (v : Voltage) :
    form (dividerBundle h.toNat k.toNat f.toNat) (pin P z w) v =
      h * (P - z) * (v 0 - v 2) + (k * P * (v 0 - v 1) + f * (P - w) * (v 0 - v 3)) := by
  obtain ⟨i, rfl⟩ := ieq_ofNat_of_nonneg hh
  obtain ⟨j, rfl⟩ := ieq_ofNat_of_nonneg hk
  obtain ⟨l, rfl⟩ := ieq_ofNat_of_nonneg hf
  change (i : Int) * (P - z) * (v 0 - v 2) +
    (j * (P - 0) * (v 0 - v 1) + (l * (P - w) * (v 0 - v 3) + 0)) = _
  rw [isub_eq P 0, show -(0 : Int) = 0 by rfl, iadd_zero, iadd_zero]
  rfl

private theorem skip {i j : Nat} {s : List Nat} (h : i ≠ j) (ht : i ∉ s) :
    i ∉ j :: s := fun hm =>
  List.Mem.casesOn (motive := fun l _ => l = j :: s → False) hm
    (fun _ he => h (List.cons.inj he).1)
    (fun _ _ hk he => ht ((List.cons.inj he).2 ▸ hk)) rfl

private theorem pin_ends {v : Voltage} (hv : Free [2, 3] v) : v 0 = 0 ∧ v 1 = 0 :=
  ⟨hv 0 (skip (by decide) (skip (by decide) List.not_mem_nil)),
   hv 1 (skip (by decide) (skip (by decide) List.not_mem_nil))⟩

-- With the spur at potential P its current vanishes. The sole remaining
-- interior equation equates the two currents through vertex 2.
private theorem divider (m n : Nat) (P z w g h k f den : Int)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hk : 0 ≤ k) (hf : 0 ≤ f)
    (hq : g * z = h * (P - z)) (hr : (m : Int) * (g * w) = n * (h * (P - w))) :
    Attains m n P ((h + k + f) * P * P) ((h * (P - z) + k * P) * P)
      (h * (P - z) * (P - z) + k * P * P) den (den * (n * (h * (P - w) + k * P) * P)) := by
  have base : ∀ t, form (groundArm g.toNat) (pin P 0 0) t = 0 := by
    intro t
    rw [ground_form _ _ _ _ hg, imul_zero, izero_mul]
  refine ⟨g.toNat, h.toNat, k.toNat, f.toNat, pin P 0 0, pin P z P, pin P w P,
    rfl, rfl, fixed P z P, fixed P w P, fun t _ => base t, ?_, ?_, base _, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨h0, h1⟩ := pin_ends ht
    rw [form_append, ground_form _ _ _ _ hg, bundle_form _ _ _ _ _ _ hh hk hf, h0, h1, hq]
    iring [h * (P - z), t 2, k * P, f, P, t 3]
  · intro t ht
    obtain ⟨h0, h1⟩ := pin_ends ht
    rw [form_append, form_scale, form_scale, ground_form _ _ _ _ hg,
      bundle_form _ _ _ _ _ _ hh hk hf, h0, h1, ← imul_assoc, hr]
    iring [↑n, h * (P - w), t 2, k * P, f, P, t 3]
  · unfold energy
    rw [bundle_form _ _ _ _ _ _ hh hk hf]
    change h * (P - 0) * (P - 0) + (k * P * (P - 0) + f * (P - 0) * (P - 0)) = _
    iring [h, k, f, P]
  · unfold energy
    rw [form_append, ground_form _ _ _ _ hg, bundle_form _ _ _ _ _ _ hh hk hf, base, hq]
    change h * (P - z) * (z - 0) +
      (h * (P - z) * (P - z) + (k * P * (P - 0) + f * (P - P) * (P - P))) - 0 = _
    iring [h * (P - z), k * P, f, P, z]
  · unfold energy
    rw [bundle_form _ _ _ _ _ _ hh hk hf]
    change h * (P - z) * (P - z) + (k * P * (P - 0) + f * (P - P) * (P - P)) = _
    iring [h * (P - z), k * P, f, P, z]
  · unfold energy
    rw [form_append, form_scale, form_scale, ground_form _ _ _ _ hg,
      bundle_form _ _ _ _ _ _ hh hk hf, base, ← imul_assoc (m : Int) (g * w), hr, imul_zero]
    change den * (n * (h * (P - w)) * (w - 0) +
      n * (h * (P - w) * (P - w) + (k * P * (P - 0) + f * (P - P) * (P - P))) - 0) = _
    iring [↑n, h * (P - w), k * P, f, P, w, den]

-- Set g = R(u+v)² v and h = R(u+v)² u. The factors Q,T clear
-- the voltages of the interior vertex at the two positive contrasts.
private theorem synth (m n : Nat) (u v R k f P Q T : Int)
    (hu : 0 < u) (hv : 0 < v) (hR : 0 < R) (hk : 0 ≤ k) (hf : 0 ≤ f)
    (hq : P = (u + v) * Q) (ht : P = (m * v + n * u) * T) :
    Attains m n P
      ((R * (u + v) * (u + v) * u + k + f) * P * P)
      ((R * u * v * (u + v) + k) * P * P)
      ((R * u * v * v + k) * P * P)
      (m * v + n * u)
      ((n * (m * (R * (u + v) * (u + v) * u) * v + (m * v + n * u) * k)) * P * P) := by
  let L := R * (u + v) * (u + v)
  have hL : 0 < L := imul_pos (imul_pos hR (iadd_pos hu hv)) (iadd_pos hu hv)
  have hq' : P - u * Q = v * Q := by rw [hq]; iring [u, v, Q]
  have ht' : P - (n : Int) * u * T = m * v * T := by rw [ht]; iring [↑m, ↑n, u, v, T]
  have iq : L * v * (u * Q) = L * u * (P - u * Q) := by
    rw [hq']
    iring [L, u, v, Q]
  have it : (m : Int) * (L * v * (n * u * T)) = n * (L * u * (P - n * u * T)) := by
    rw [ht']
    iring [L, u, v, ↑m, ↑n, T]
  have hb : (L * u * (P - u * Q) + k * P) * P = (R * u * v * (u + v) + k) * P * P := by
    rw [hq', hq]
    unfold L
    iring [R, u, v, u + v, Q, k]
  have hd : L * u * (P - u * Q) * (P - u * Q) + k * P * P =
      (R * u * v * v + k) * P * P := by
    rw [hq', hq]
    unfold L
    iring [R, u, v, u + v, Q, k]
  have he : (m * v + n * u) * (n * (L * u * (P - n * u * T) + k * P) * P) =
      (n * (m * (L * u) * v + (m * v + n * u) * k)) * P * P := by
    rw [ht', ht]
    iring [L * u, v, ↑m, ↑n, m * v + n * u, k, T]
  have e := divider m n P (u * Q) (n * u * T) (L * v) (L * u) k f (m * v + n * u)
    (ile_of_lt (imul_pos hL hv)) (ile_of_lt (imul_pos hL hu)) hk hf iq it
  rw [hb, hd, he] at e
  exact e

-- The floating branch costs exactly the moment slack d y - x².
-- Allow a simultaneous direct edge of normalized weight z.
private theorem shifted_cell (m n : Nat) (x y d z P Q T : Int)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (hz : 0 ≤ z) (hw : 0 ≤ d * y - x * x)
    (hq : P = (x + d) * Q) (ht : P = (m * d + n * x) * T) :
    let S := x * d * y * y * P * P
    Attains m n P (S * (y + x + x + d + z)) (S * (x + d + z)) (S * (d + z))
      (m * d + n * x)
      (S * (n * (m * (x + d) * (x + d) + (m * d + n * x) * z))) := by
  let R := y * y
  let S := x * d * y * y * P * P
  let k := x * d * R * z
  have hR : 0 < R := imul_pos hy hy
  have hf := imul_nonneg (ile_of_lt (imul_pos hx hR)) hw
  have hk : 0 ≤ k := imul_nonneg (ile_of_lt (imul_pos (imul_pos hx hd) hR)) hz
  have e := synth m n x d R k (x * R * (d * y - x * x)) P Q T hx hd hR hk hf hq ht
  have ha : (R * (x + d) * (x + d) * x + k + x * R * (d * y - x * x)) * P * P =
      S * (y + x + x + d + z) := by unfold S k R; iring [x, d, y, P, z]
  have hb : (R * x * d * (x + d) + k) * P * P = S * (x + d + z) := by
    unfold S k R
    iring [x, d, y, P, z, x + d]
  have hD : (R * x * d * d + k) * P * P = S * (d + z) := by
    unfold S k R
    iring [x, d, y, P, z]
  have hF : n * (m * (R * (x + d) * (x + d) * x) * d + (m * d + n * x) * k) * P * P =
      S * (n * (m * (x + d) * (x + d) + (m * d + n * x) * z)) := by
    unfold S k R
    iring [x, d, y, P, z, x + d, ↑m, ↑n, m * d + n * x]
  rw [ha, hb, hD, hF] at e
  exact e

private theorem upper_cell (m n : Nat) (x y d P Q T : Int)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (hw : 0 ≤ d * y - x * x)
    (hq : P = (y + x) * Q) (ht : P = (m * x + n * y) * T) :
    let S := x * d * y * y * P * P
    Attains m n P (S * (y + x + x + d)) (S * (x + d)) (S * d) (m * x + n * y)
      (S * (n * (y + x + x + d) * (m * x + n * y) - (n : Int) * n * (y + x) * (y + x))) := by
  let R := x * d
  let S := R * y * y * P * P
  let k := R * y * (d * y - x * x)
  have hR : 0 < R := imul_pos hx hd
  have hk : 0 ≤ k := imul_nonneg (ile_of_lt (imul_pos hR hy)) hw
  have e := synth m n y x R k 0 P Q T hy hx hR hk (ile_refl 0) hq ht
  have ha : (R * (y + x) * (y + x) * y + k + 0) * P * P = S * (y + x + x + d) := by
    unfold S k
    iring [x, d, y, P, R]
  have hb : (R * y * x * (y + x) + k) * P * P = S * (x + d) := by
    unfold S k
    iring [x, d, y, P, R]
  have hD : (R * y * x * x + k) * P * P = S * d := by
    unfold S k
    iring [x, d, y, P, R]
  have hF : n * (m * (R * (y + x) * (y + x) * y) * x + (m * x + n * y) * k) * P * P =
      S * (n * (y + x + x + d) * (m * x + n * y) - (n : Int) * n * (y + x) * (y + x)) := by
    unfold S k
    iring [x, d, y, P, R, ↑m, ↑n]
  rw [ha, hb, hD, hF] at e
  exact e

/-- Sharpness for every admissible triple with strict `B > D > 0`. The two
experiments use the *same* terminal voltage and the same scale `S` for the
three observations. Both response denominators are strictly positive. -/
theorem extremal_pair (a b d : Int) (m n : Nat) (hd : 0 < d) (hx : d < b)
    (hw : b * b ≤ a * d) (hm : 0 < m) (hn : 0 < n) :
    let X := m * d + n * (b - d)
    let Y := m * (b - d) + n * (a - 2 * b + d)
    0 < X ∧ 0 < Y ∧ ∃ P S : Int, 0 < P ∧ 0 < S ∧
      Attains m n P (S * a) (S * b) (S * d) X (S * ((m : Int) * n * b * b)) ∧
      Attains m n P (S * a) (S * b) (S * d) Y
        (S * (n * a * Y - (n : Int) * n * (a - b) * (a - b))) := by
  let x := b - d
  let y := a - 2 * b + d
  have px : 0 < x := isub_pos_of_lt hx
  have pw : 0 ≤ d * y - x * x := by
    rw [show d * y - x * x = a * d - b * b by unfold x y; iring [a, b, d]]
    exact isub_nonneg_of_le hw
  have py : 0 < y := by
    apply ilt_of_mul_lt_mul_right hd
    rw [izero_mul, imul_comm y d]
    exact ilt_of_lt_of_le (imul_pos px px) (ile_of_sub_nonneg pw)
  let X := m * d + n * x
  let Y := m * x + n * y
  have pm := iofNat_pos_of_pos hm
  have pn := iofNat_pos_of_pos hn
  have pX : 0 < X := iadd_pos (imul_pos pm hd) (imul_pos pn px)
  have pY : 0 < Y := iadd_pos (imul_pos pm px) (imul_pos pn py)
  let P := (x + d) * X * (y + x) * Y
  have pP : 0 < P :=
    imul_pos (imul_pos (imul_pos (iadd_pos px hd) pX) (iadd_pos py px)) pY
  have pS := imul_pos (imul_pos (imul_pos (imul_pos (imul_pos px hd) py) py) pP) pP
  refine ⟨pX, pY, P, x * d * y * y * P * P, pP, pS, ?_⟩
  have lo := shifted_cell m n x y d 0 P (X * (y + x) * Y) ((x + d) * (y + x) * Y)
    px py hd (ile_refl 0) pw (by unfold P; iring [x + d, X, y + x, Y])
    (by unfold P; iring [x + d, X, y + x, Y])
  have hi := upper_cell m n x y d P ((x + d) * X * Y) ((x + d) * X * (y + x))
    px py hd pw (by unfold P; iring [x + d, X, y + x, Y])
    (by unfold P; iring [x + d, X, y + x, Y])
  have ha : y + x + x + d = a := by unfold x y; iring [a, b, d]
  have hb : x + d = b := by unfold x; iring [b, d]
  have hj : y + x = a - b := by unfold x y; iring [a, b, d]
  rw [iadd_zero (y + x + x + d), iadd_zero (x + d), iadd_zero d,
    imul_zero (m * d + n * x), iadd_zero (m * (x + d) * (x + d)), ha, hb,
    show n * (m * b * b) = (m : Int) * n * b * b by iring [↑m, ↑n, b]] at lo
  rw [ha, hb, hj] at hi
  exact ⟨lo, hi⟩

-- Removing a direct edge of weight z from a scaled triple translates
-- each observation by z. The determinant condition below is all that
-- is needed for the residual divider.
private theorem translated (a b d c z : Int) (m n : Nat)
    (hx : 0 < b - d) (hy : 0 < a - 2 * b + d) (hc : 0 < c) (hz : 0 ≤ z)
    (hw : 0 ≤ c * (a * d - b * b) - z * (a - 2 * b + d))
    (hm : (0 : Int) < m) (hn : (0 : Int) < n) :
    let X := m * d + n * (b - d)
    ∃ P S : Int, 0 < P ∧ 0 < S ∧
      Attains m n P (S * a) (S * b) (S * d) (c * X - m * z)
        (S * (n * (m * c * b * b + (X - 2 * (m : Int) * b) * z))) := by
  let x := c * (b - d)
  let y := c * (a - 2 * b + d)
  let u := c * d - z
  have px : 0 < x := imul_pos hc hx
  have py : 0 < y := imul_pos hc hy
  have pw : 0 ≤ u * y - x * x := by
    have h := imul_nonneg (ile_of_lt hc) hw
    rw [show u * y - x * x = c * (c * (a * d - b * b) - z * (a - 2 * b + d)) by
          unfold u x y; iring [a, b, c, d, z]]
    exact h
  have pu : 0 < u := by
    apply ilt_of_mul_lt_mul_right py
    rw [izero_mul]
    exact ilt_of_lt_of_le (imul_pos px px) (ile_of_sub_nonneg pw)
  let X := m * d + n * (b - d)
  let Q := m * u + n * x
  let P := (x + u) * Q
  let S := x * u * y * y * P * P
  have pP : 0 < P :=
    imul_pos (iadd_pos px pu) (iadd_pos (imul_pos hm pu) (imul_pos hn px))
  have pS : 0 < S := imul_pos (imul_pos (imul_pos (imul_pos (imul_pos px pu) py) py) pP) pP
  have e := shifted_cell m n x y u z P Q (x + u) px py pu hz pw rfl (imul_comm _ _)
  have ha : y + x + x + u + z = c * a := by unfold x y u; iring [a, b, c, d, z]
  have hb : x + u + z = c * b := by unfold x u; iring [b, c, d, z]
  have hd : u + z = c * d := by unfold u; iring [c, d, z]
  have hQ : m * u + n * x = c * X - m * z := by
    unfold u x X
    iring [↑m, ↑n, c, d, z, b - d]
  have hF : n * (m * (x + u) * (x + u) + (m * u + n * x) * z) =
      c * (n * (m * c * b * b + (X - 2 * (m : Int) * b) * z)) := by
    rw [hQ, show x + u = c * b - z by unfold x u; iring [c, b, d, z]]
    iring [↑n, ↑m, b, c, z, X]
  rw [ha, hb, hd, hF, hQ] at e
  refine ⟨P, S * c, pP, imul_pos pS hc, ?_⟩
  rw [imul_assoc S c a, imul_assoc S c b, imul_assoc S c d, imul_assoc S c]
  exact e

private theorem cancel_response {m n : Nat} {P A B D X Y x : Int} (hx : 0 < x)
    (h : Attains m n P A B D (x * X) (x * Y)) : Attains m n P A B D X Y := by
  obtain ⟨g, h, k, f, p, q, r, p0, p1, aq, ar, hp, hq, hr, e0, ea, eb, ed, eh⟩ := h
  rw [imul_assoc x X] at eh
  exact ⟨g, h, k, f, p, q, r, p0, p1, aq, ar, hp, hq, hr, e0, ea, eb, ed,
    imul_left_cancel_of_ne_zero (ine_of_gt hx) eh⟩

private theorem mix_pos (l r : Nat) {a b : Int} (h : 0 < l + r)
    (ha : 0 < a) (hb : 0 < b) : 0 < l * a + r * b := by
  cases Nat.eq_zero_or_pos l with
  | inl hz =>
    rw [hz, nat_zero_add] at h
    rw [hz, show ((0 : Nat) : Int) = 0 by rfl, izero_mul, izero_add]
    exact imul_pos (iofNat_pos_of_pos h) hb
  | inr hp =>
    have t := iadd_lt_add_of_lt_of_le (imul_pos (iofNat_pos_of_pos hp) ha)
      (imul_nonneg (iofNat_nonneg r) (ile_of_lt hb))
    rw [izero_add] at t
    exact t

/-- Every rational mixture of the sharp bounds is attained on four vertices.
For lower and upper numerators `L, U` and denominators `X, Y`, the normalized
response is `(l·L/X + r·U/Y)/(l+r)`. No increase in the graph size is needed. -/
theorem four_vertex_interpolation (a b d : Int) (m n l r : Nat) (hd : 0 < d) (hx : d < b)
    (hw : b * b ≤ a * d) (hm : 0 < m) (hn : 0 < n) (hlr : 0 < l + r) :
    let X := m * d + n * (b - d)
    let Y := m * (b - d) + n * (a - 2 * b + d)
    let L := (m : Int) * n * b * b
    let U := n * a * Y - (n : Int) * n * (a - b) * (a - b)
    0 < ((l : Int) + r) * X * Y ∧ ∃ P S : Int, 0 < P ∧ 0 < S ∧
      Attains m n P (S * a) (S * b) (S * d) (((l : Int) + r) * X * Y)
        (S * (l * L * Y + r * U * X)) := by
  let x := b - d
  let y := a - 2 * b + d
  let w := a * d - b * b
  let X := m * d + n * x
  let Y := m * x + n * y
  have px : 0 < x := isub_pos_of_lt hx
  have py : 0 < y := by
    apply ilt_of_mul_lt_mul_right hd
    rw [izero_mul, show y * d = x * x + w by unfold x y w; iring [a, b, d]]
    have t := iadd_lt_add_of_lt_of_le (imul_pos px px) (isub_nonneg_of_le hw)
    rw [izero_add] at t
    exact t
  have pm := iofNat_pos_of_pos hm
  have pn := iofNat_pos_of_pos hn
  have pX : 0 < X := iadd_pos (imul_pos pm hd) (imul_pos pn px)
  have pY : 0 < Y := iadd_pos (imul_pos pm px) (imul_pos pn py)
  refine ⟨imul_pos (imul_pos (iofNat_pos_of_pos hlr) pX) pY, ?_⟩
  -- A direct edge z/c changes the denominator as well as the numerator.
  -- The factors xY and Xy compensate for that change.
  let c := l * (x * Y) + r * (X * y)
  let z := r * X * w
  have pc : 0 < c := mix_pos l r hlr (imul_pos px pY) (imul_pos pX py)
  have pz : 0 ≤ z := imul_nonneg (imul_nonneg (iofNat_nonneg r) (ile_of_lt pX))
    (isub_nonneg_of_le hw)
  have pw : 0 ≤ c * w - z * y := by
    rw [show c * w - z * y = l * (x * Y) * w by unfold c z; iring [↑l, ↑r, x, y, X, Y, w]]
    exact imul_nonneg (imul_nonneg (iofNat_nonneg l) (ile_of_lt (imul_pos px pY)))
      (isub_nonneg_of_le hw)
  obtain ⟨P, S, pP, pS, e⟩ := translated a b d c z m n px py pc pz pw pm pn
  refine ⟨P, S, pP, pS, cancel_response px ?_⟩
  have hden : c * X - m * z = x * (((l : Int) + r) * X * Y) := by
    have cross : X * y - m * w = x * Y := by
      unfold X Y w x y
      iring [a, b, d, ↑m, ↑n]
    calc
      _ = l * x * Y * X + r * X * (X * y - m * w) := by
        unfold c z
        iring [x, y, w, X, Y, ↑l, ↑r, ↑m]
      _ = _ := by rw [cross]; iring [x, X, Y, ↑l, ↑r]
  have hnum : S * (n * (m * c * b * b + (X - 2 * (m : Int) * b) * z)) =
      x * (S * (l * ((m : Int) * n * b * b) * Y +
        r * (n * a * Y - (n : Int) * n * (a - b) * (a - b)) * X)) := by
    let U' := a * Y - (n : Int) * (a - b) * (a - b)
    have cross : (m : Int) * y * b * b + (X - 2 * (m : Int) * b) * w = x * U' := by
      unfold U' X Y w x y
      iring [a, b, d, ↑m, ↑n]
    have hinner : (m : Int) * c * b * b + (X - 2 * (m : Int) * b) * z =
        x * (l * ((m : Int) * b * b) * Y + r * U' * X) := by
      calc
        (m : Int) * c * b * b + (X - 2 * (m : Int) * b) * z
          = l * x * Y * ((m : Int) * b * b) +
            r * X * ((m : Int) * y * b * b + (X - 2 * (m : Int) * b) * w) := by
              unfold c z
              iring [x, y, w, X, Y, b, ↑l, ↑r, ↑m]
        _ = l * x * Y * ((m : Int) * b * b) + r * X * (x * U') := by rw [cross]
        _ = x * (l * ((m : Int) * b * b) * Y + r * U' * X) := by
              iring [x, X, Y, b, ↑l, ↑r, ↑m, U']
    have houter : (n : Int) * (l * ((m : Int) * b * b) * Y + r * U' * X) =
        l * ((m : Int) * n * b * b) * Y +
          r * (n * a * Y - (n : Int) * n * (a - b) * (a - b)) * X := by
      have hU : (n : Int) * U' = n * a * Y - (n : Int) * n * (a - b) * (a - b) := by
        unfold U'; iring [↑n, a, b, Y]
      calc
        (n : Int) * (l * ((m : Int) * b * b) * Y + r * U' * X)
          = l * ((m : Int) * n * b * b) * Y + r * ((n : Int) * U') * X := by
              iring [↑n, ↑m, ↑l, ↑r, b, X, Y, U']
        _ = l * ((m : Int) * n * b * b) * Y +
            r * (n * a * Y - (n : Int) * n * (a - b) * (a - b)) * X := by rw [hU]
    rw [hinner]
    calc
      S * ((n : Int) * (x * (l * ((m : Int) * b * b) * Y + r * U' * X)))
        = x * (S * ((n : Int) * (l * ((m : Int) * b * b) * Y + r * U' * X))) := by
            iring [S, ↑n, x, l * ((m : Int) * b * b) * Y + r * U' * X]
      _ = x * (S * (l * ((m : Int) * n * b * b) * Y +
          r * (n * a * Y - (n : Int) * n * (a - b) * (a - b)) * X)) := by rw [houter]
  rw [hden, hnum] at e
  exact e

/-- At `B = D` the entire response comes from a direct edge. An isolated
spur before activation can absorb any remaining `A - D`. -/
theorem flat_cell (a d : Int) (m n : Nat) (hd : 0 ≤ d) (ha : d ≤ a) :
    Attains m n 1 a d d 1 (n * d) := by
  have e := divider m n 1 0 0 0 0 d (a - d) 1
    (ile_refl 0) (ile_refl 0) hd (isub_nonneg_of_le ha) rfl (by iring [↑m, ↑n])
  rw [show (0 + d + (a - d)) * 1 * 1 = a by iring [a, d],
      show (0 * (1 - 0) + d * 1) * 1 = d by iring [d],
      show 0 * (1 - 0) * (1 - 0) + d * 1 * 1 = d by iring [d],
      show 1 * (n * (0 * (1 - 0) + d * 1) * 1) = n * d by iring [↑n, d]] at e
  exact e

end GraphRayleigh.Internal

end
