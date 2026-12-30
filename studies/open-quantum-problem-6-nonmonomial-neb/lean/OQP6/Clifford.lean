import OQP6.CompRing
import OQP6.Group900

/-!
# Weyl operators, order-three Clifford unitaries, and tensor products
-/

set_option linter.unusedSectionVars false

namespace OQP6
open Lean.Grind PDStarRing C3Action
attribute [local instance] Semiring.natCast

universe u
variable {F : Type u} [PDStarRing F]

section weyl
variable {p : Nat} [NeZero p]

/-- A nontrivial additive character of `ℤ/p` with values in `F`. -/
structure Chr (p : Nat) [NeZero p] (F : Type u) [PDStarRing F] where
  e : Fin p → F
  map_zero : e 0 = 1
  map_add : ∀ a b, e (a + b) = e a * e b
  conj_e : ∀ a, conj (e a) = e (-a)
  sum_zero : ∀ k, k ≠ 0 → esum (fun x => e (k * x)) = 0

theorem Chr.unit (χ : Chr p F) (a : Fin p) : χ.e a * conj (χ.e a) = 1 := by
  rw [χ.conj_e, ← χ.map_add, ← χ.map_zero]
  congr 1; grind

/-- Weyl operator `X^a Z^b`: `|y⟩ ↦ χ(b y) |y + a⟩`. -/
def weyl (χ : Chr p F) (u : V p) : Mat (Fin p) F :=
  fun x y => if x = y + u.1 then χ.e (u.2 * y) else 0

theorem ite_mul_ite_sum {α : Type} [Enum α] [DecidableEq α] (c : α) (f g : α → F) :
    esum (fun z => (if z = c then f z else 0) * g z) = f c * g c := by
  refine (esum_congr fun z => ?_).trans (esum_ite c (fun z => f z * g z))
  by_cases h : z = c
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact Semiring.zero_mul _

theorem weyl_mul (χ : Chr p F) (u v : V p) :
    Mat.mul (weyl χ u) (weyl χ v) =
      Mat.smul (χ.e (u.2 * v.1)) (weyl χ (u.1 + v.1, u.2 + v.2)) := by
  funext x y
  show esum (fun z => weyl χ u x z * (if z = y + v.1 then χ.e (v.2 * y) else 0)) = _
  rw [esum_congr (fun z => CommSemiring.mul_comm _ _),
    ite_mul_ite_sum (y + v.1) (fun _ => χ.e (v.2 * y)) (fun z => weyl χ u x z)]
  simp only [weyl, Mat.smul]
  have e : y + v.1 + u.1 = y + (u.1 + v.1) := by grind
  rw [e]
  by_cases h : x = y + (u.1 + v.1)
  · rw [ite_eq_left h, ite_eq_left h, ← χ.map_add, ← χ.map_add]
    congr 1; grind
  · rw [ite_eq_right h, ite_eq_right h, Semiring.mul_zero, Semiring.mul_zero]

theorem weyl_ct_mul (χ : Chr p F) (u v : V p) (x y : Fin p) :
    Mat.mul (Mat.ct (weyl χ u)) (weyl χ v) x y =
      if y + v.1 = x + u.1 then conj (χ.e (u.2 * x)) * χ.e (v.2 * y) else 0 := by
  show esum (fun z => conj (weyl χ u z x) * (if z = y + v.1 then χ.e (v.2 * y) else 0)) = _
  rw [esum_congr (fun z => CommSemiring.mul_comm _ _),
    ite_mul_ite_sum (y + v.1) (fun _ => χ.e (v.2 * y)) (fun z => conj (weyl χ u z x))]
  simp only [weyl, conj_ite]
  by_cases h : y + v.1 = x + u.1
  · rw [ite_eq_left h, ite_eq_left h, CommSemiring.mul_comm]
  · rw [ite_eq_right h, ite_eq_right h, Semiring.mul_zero]

theorem weyl_unitary (χ : Chr p F) (u : V p) : IsUnitary (weyl χ u) := by
  constructor
  · funext x y
    rw [weyl_ct_mul]
    simp only [Mat.one]
    by_cases h : x = y
    · subst h
      simp only [ite_true]
      rw [CommSemiring.mul_comm]; exact χ.unit _
    · have h' : ¬ y + u.1 = x + u.1 := fun e => h (by grind)
      rw [ite_eq_right h, ite_eq_right h']
  · funext x y
    show esum (fun z => (if x = z + u.1 then χ.e (u.2 * z) else 0) * conj (weyl χ u y z)) = _
    have e : ∀ z : Fin p, (x = z + u.1) ↔ (z = x - u.1) := by intro z; constructor <;> grind
    simp only [e]
    rw [ite_mul_ite_sum (x - u.1) (fun z => χ.e (u.2 * z)) (fun z => conj (weyl χ u y z))]
    simp only [weyl, Mat.one, conj_ite]
    by_cases h : x = y
    · have h' : y = x - u.1 + u.1 := by grind
      rw [ite_eq_left h, ite_eq_left h']; exact χ.unit _
    · have h' : ¬ y = x - u.1 + u.1 := fun k => h (by grind)
      rw [ite_eq_right h, ite_eq_right h', Semiring.mul_zero]

theorem weyl_trace (χ : Chr p F) (u v : V p) :
    Mat.tr (Mat.mul (Mat.ct (weyl χ u)) (weyl χ v)) = if u = v then ((p : Nat) : F) else 0 := by
  have e1 : Mat.tr (Mat.mul (Mat.ct (weyl χ u)) (weyl χ v)) =
      esum (fun x : Fin p => if v.1 = u.1 then χ.e ((v.2 - u.2) * x) else 0) := by
    refine esum_congr fun x => ?_
    rw [weyl_ct_mul]
    by_cases h : v.1 = u.1
    · have h' : x + v.1 = x + u.1 := by rw [h]
      rw [ite_eq_left h, ite_eq_left h', χ.conj_e, ← χ.map_add]
      congr 1; grind
    · have h' : ¬ x + v.1 = x + u.1 := fun k => h (by grind)
      rw [ite_eq_right h, ite_eq_right h']
  rw [e1]
  by_cases h1 : v.1 = u.1
  · simp only [h1, ite_true]
    by_cases h2 : v.2 = u.2
    · have h3 : u = v := Prod.ext h1.symm h2.symm
      rw [ite_eq_left h3]
      have e2 : ∀ x : Fin p, χ.e ((v.2 - u.2) * x) = 1 := by
        intro x
        rw [← χ.map_zero]
        congr 1; grind
      rw [esum_congr e2, esum_one, card_fin]
    · have h3 : ¬ u = v := fun k => h2 (by rw [k])
      rw [ite_eq_right h3]
      exact χ.sum_zero _ (fun k => h2 (by grind))
  · have h3 : ¬ u = v := fun k => h1 (by rw [k])
    simp only [h1, h3, ite_false]
    exact esum_zero

theorem weyl_zero (χ : Chr p F) : weyl χ (0, 0) = Mat.one := by
  funext x y
  simp only [weyl, Mat.one]
  have e1 : y + 0 = y := by grind
  have e2 : 0 * y = 0 := by grind
  rw [e1, e2, χ.map_zero]

end weyl

/-! ### Clifford unitaries realizing the `C₃` action -/

/-- Exact data over a coefficient ring `R`, and the finite list of identities to be checked. -/
structure CliffData (p : Nat) [NeZero p] [C3Action p] (R : Type) [CommRing R] (cj : R → R) where
  /-- `p` as an element of `R`. -/
  P : R
  /-- The character. -/
  zp : Fin p → R
  /-- `p` times the unitaries. -/
  N : Fin 3 → Fin p → Fin p → R
  /-- Phases. -/
  ph : Fin 3 → V p → R
  zp_zero : zp 0 = 1
  zp_add : ∀ a b, zp (a + b) = zp a * zp b
  zp_cj : ∀ a, cj (zp a) = zp (-a)
  zp_sum : ∀ k, k ≠ 0 → esum (fun x => zp (k * x)) = 0
  N_mul : ∀ j k x y, esum (fun z => N j x z * N k z y) = P * N (j + k) x y
  N_zero : ∀ x y, N 0 x y = if x = y then P else 0
  N_ct : ∀ j x y, cj (N j y x) = N (-j) x y
  /-- `N_j W_v = ph(j,v) W_{j·v} N_j`, entrywise. -/
  N_W : ∀ j v x y, N j x (y + v.1) * zp (v.2 * y) =
    ph j v * (zp ((act j v).2 * (x - (act j v).1)) * N j (x - (act j v).1) y)
  ph_unit : ∀ j v, ph j v * cj (ph j v) = 1

section cliff
variable {p : Nat} [NeZero p] [C3Action p] {R : Type} [CommRing R]

variable (E : Ev R F) (D : CliffData p R E.cj) (s : F)

theorem Ev.map_esum {α : Type} [Enum α] (f : α → R) :
    E.ev (esum f) = esum (fun a => E.ev (f a)) := by
  unfold esum
  generalize (Enum.elems (α := α)) = l
  induction l with
  | nil => exact E.map_zero
  | cons a l ih => simp only [lsum, E.map_add, ih]

theorem Ev.map_ite (q : Prop) [Decidable q] (a : R) :
    E.ev (if q then a else 0) = if q then E.ev a else 0 := by
  by_cases h : q <;> simp [h, E.map_zero]

/-- The character in `F`. -/
def CliffData.chr (E : Ev R F) (D : CliffData p R E.cj) : Chr p F where
  e a := E.ev (D.zp a)
  map_zero := by rw [D.zp_zero, E.map_one]
  map_add a b := by rw [D.zp_add, E.map_mul]
  conj_e a := by rw [← D.zp_cj, E.map_cj]
  sum_zero k hk := by rw [← E.map_esum, D.zp_sum k hk, E.map_zero]

/-- The Clifford unitaries. -/
def cliff (j : Fin 3) : Mat (Fin p) F := fun x y => s * E.ev (D.N j x y)

variable (hs : s * E.ev D.P = 1) (hsc : conj s = s)
include hs

theorem cliff_mul (j k : Fin 3) : Mat.mul (cliff E D s j) (cliff E D s k) = cliff E D s (j + k) := by
  funext x y
  show esum (fun z => s * E.ev (D.N j x z) * (s * E.ev (D.N k z y))) = s * E.ev (D.N (j + k) x y)
  have e : ∀ z, s * E.ev (D.N j x z) * (s * E.ev (D.N k z y)) =
      (s * s) * E.ev (D.N j x z * D.N k z y) := by intro z; rw [E.map_mul]; grind
  rw [esum_congr e, esum_mul_left, ← E.map_esum, D.N_mul, E.map_mul]
  grind

theorem cliff_zero : cliff E D s 0 = Mat.one := by
  funext x y
  simp only [cliff, D.N_zero, E.map_ite, Mat.one]
  by_cases h : x = y
  · simp only [h, ite_true]; exact hs
  · simp only [h, ite_false]; exact Semiring.mul_zero _

include hsc
theorem cliff_ct (j : Fin 3) : Mat.ct (cliff E D s j) = cliff E D s (-j) := by
  funext x y
  show conj (s * E.ev (D.N j y x)) = s * E.ev (D.N (-j) x y)
  rw [conj_mul, hsc, ← E.map_cj, D.N_ct]

theorem cliff_unitary (j : Fin 3) : IsUnitary (cliff E D s j) := by
  constructor
  · rw [cliff_ct E D s hs hsc, cliff_mul E D s hs, show -j + j = 0 by grind, cliff_zero E D s hs]
  · rw [cliff_ct E D s hs hsc, cliff_mul E D s hs, show j + -j = 0 by grind, cliff_zero E D s hs]

omit hs hsc in
theorem cliff_weyl (j : Fin 3) (v : V p) :
    Mat.mul (cliff E D s j) (weyl (D.chr E) v) =
      Mat.smul (E.ev (D.ph j v)) (Mat.mul (weyl (D.chr E) (act j v)) (cliff E D s j)) := by
  funext x y
  show esum (fun z => s * E.ev (D.N j x z) * (if z = y + v.1 then E.ev (D.zp (v.2 * y)) else 0)) =
    E.ev (D.ph j v) * esum (fun z => (if x = z + (act j v).1 then E.ev (D.zp ((act j v).2 * z))
      else 0) * (s * E.ev (D.N j z y)))
  have e : ∀ z : Fin p, (x = z + (act j v).1) ↔ (z = x - (act j v).1) := by
    intro z; constructor <;> grind
  simp only [e]
  rw [esum_congr (fun z => CommSemiring.mul_comm (s * E.ev (D.N j x z)) _),
    ite_mul_ite_sum (y + v.1) (fun _ => E.ev (D.zp (v.2 * y))) (fun z => s * E.ev (D.N j x z)),
    ite_mul_ite_sum (x - (act j v).1) (fun z => E.ev (D.zp ((act j v).2 * z)))
      (fun z => s * E.ev (D.N j z y))]
  have h := congrArg E.ev (D.N_W j v x y)
  simp only [E.map_mul] at h
  grind

/-- The projective representation of `F_p² ⋊ C₃` in dimension `p`. -/
def repr (g : Sd p) : Mat (Fin p) F := Mat.mul (weyl (D.chr E) g.v) (cliff E D s g.j)

theorem repr_unitary (g : Sd p) : IsUnitary (repr E D s g) :=
  (weyl_unitary _ _).mul (cliff_unitary E D s hs hsc _)

omit hsc in
theorem repr_one : repr E D s 1 = Mat.one := by
  show Mat.mul (weyl _ (0, 0)) (cliff E D s 0) = _
  rw [weyl_zero, cliff_zero E D s hs, Mat.one_mul]

omit hsc in
theorem repr_mul (g h : Sd p) : ∃ w : F, w * conj w = 1 ∧
    Mat.mul (repr E D s g) (repr E D s h) = Mat.smul w (repr E D s (g * h)) := by
  refine ⟨E.ev (D.ph g.j h.v) * (D.chr E).e (g.v.2 * (act g.j h.v).1), ?_, ?_⟩
  · have h1 : E.ev (D.ph g.j h.v) * conj (E.ev (D.ph g.j h.v)) = 1 := by
      rw [← E.map_cj, ← E.map_mul, D.ph_unit, E.map_one]
    have h2 := (D.chr E).unit (g.v.2 * (act g.j h.v).1)
    rw [conj_mul]; grind
  · show Mat.mul (Mat.mul _ _) (Mat.mul _ _) = Mat.smul _ (Mat.mul _ _)
    rw [Mat.mul_assoc, ← Mat.mul_assoc (cliff E D s g.j), cliff_weyl, Mat.smul_mul, Mat.mul_smul,
      Mat.mul_assoc (weyl _ (act g.j h.v)), ← Mat.mul_assoc (weyl _ g.v), weyl_mul, Mat.smul_mul,
      Mat.smul_smul, cliff_mul E D s hs]
    rfl

theorem repr_trace (u v : V p) (j : Fin 3) :
    Mat.tr (Mat.mul (Mat.ct (repr E D s ⟨u, j⟩)) (repr E D s ⟨v, j⟩)) =
      if u = v then ((p : Nat) : F) else 0 := by
  have h := cliff_unitary E D s hs hsc j
  show Mat.tr (Mat.mul (Mat.ct (Mat.mul _ _)) (Mat.mul _ _)) = _
  rw [Mat.ct_mul, Mat.mul_assoc, Mat.tr_mul_comm, Mat.mul_assoc, Mat.mul_assoc, h.2, Mat.mul_one,
    weyl_trace]

end cliff

/-! ### Kronecker products -/

section kron
variable {ι κ : Type} [Enum ι] [Enum κ] [DecidableEq ι] [DecidableEq κ]

/-- Kronecker product. -/
def kron (A : Mat ι F) (B : Mat κ F) : Mat (ι × κ) F := fun x y => A x.1 y.1 * B x.2 y.2

theorem kron_mul (A C : Mat ι F) (B D : Mat κ F) :
    Mat.mul (kron A B) (kron C D) = kron (Mat.mul A C) (Mat.mul B D) := by
  funext x y
  show esum (fun z : ι × κ => A x.1 z.1 * B x.2 z.2 * (C z.1 y.1 * D z.2 y.2)) =
    esum (fun i => A x.1 i * C i y.1) * esum (fun k => B x.2 k * D k y.2)
  rw [esum_prod, ← esum_mul_right]
  refine esum_congr fun i => ?_
  rw [← esum_mul_left]
  exact esum_congr fun k => by grind

theorem kron_ct (A : Mat ι F) (B : Mat κ F) : Mat.ct (kron A B) = kron (Mat.ct A) (Mat.ct B) := by
  funext x y; exact conj_mul _ _

theorem kron_one : kron (Mat.one : Mat ι F) (Mat.one : Mat κ F) = Mat.one := by
  funext x y
  simp only [kron, Mat.one]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2
  · have h : x = y := Prod.ext h1 h2
    simp only [h, ite_true]; exact Semiring.one_mul _
  · have h : ¬ x = y := fun e => h2 (by rw [e])
    simp only [h2, h, ite_false]; exact Semiring.mul_zero _
  · have h : ¬ x = y := fun e => h1 (by rw [e])
    simp only [h1, h, ite_false]; exact Semiring.zero_mul _
  · have h : ¬ x = y := fun e => h1 (by rw [e])
    simp only [h1, h, ite_false]; exact Semiring.zero_mul _

theorem kron_smul (a b : F) (A : Mat ι F) (B : Mat κ F) :
    kron (Mat.smul a A) (Mat.smul b B) = Mat.smul (a * b) (kron A B) := by
  funext x y
  simp only [kron, Mat.smul]; grind

theorem kron_trace (A : Mat ι F) (B : Mat κ F) : Mat.tr (kron A B) = Mat.tr A * Mat.tr B := by
  show esum (fun z : ι × κ => A z.1 z.1 * B z.2 z.2) = esum (fun i => A i i) * esum (fun k => B k k)
  rw [esum_prod, ← esum_mul_right]
  exact esum_congr fun i => esum_mul_left (A i i) (fun k => B k k)

theorem kron_unitary {A : Mat ι F} {B : Mat κ F} (hA : IsUnitary A) (hB : IsUnitary B) :
    IsUnitary (kron A B) := by
  constructor
  · rw [kron_ct, kron_mul, hA.1, hB.1, kron_one]
  · rw [kron_ct, kron_mul, hA.2, hB.2, kron_one]

end kron

end OQP6
