import OQP6.ShiftMultiply
import OQP6.NoSubgroup
import OQP6.Data
import OQP6.Model

/-!
# Open Quantum Problem 6: a nice error basis in dimension 30 that is not monomial

`U_{((u,i),(v,j))} = (W_u S^i) ⊗ (W_v M^j) ⊗ (X^i Z^j) ∈ U(2) ⊗ U(5) ⊗ U(3)`.
-/

set_option linter.unusedSectionVars false

namespace OQP6
open Lean.Grind PDStarRing C3Action
attribute [local instance] Semiring.natCast Ring.intCast

universe u

/-- The scalars needed by the construction: `i = √-1`, `ω = ζ₃`, `ζ₅` and `1/10`, all roots of
unity having modulus one. In `ℂ` take `i`, `e^{2πi/3}`, `e^{2πi/5}` and `1/10`. -/
structure Roots (F : Type u) [PDStarRing F] where
  i : F
  w : F
  z : F
  h : F
  i_sq : i * i = -1
  i_norm : i * conj i = 1
  w_root : 1 + w + w * w = 0
  w_norm : w * conj w = 1
  z_root : 1 + z + z * z + z * z * z + z * z * z * z = 0
  z_norm : z * conj z = 1
  h_inv : h * 10 = 1

namespace Roots
variable {F : Type u} [PDStarRing F] (r : Roots F)

theorem conj_ofNat10 : conj (10 : F) = 10 := by
  have h := conj_natCast (F := F) 10
  rwa [← Semiring.ofNat_eq_natCast] at h

theorem conj_h : conj r.h = r.h := by
  have h1 : conj r.h * 10 = 1 := by
    rw [← conj_ofNat10, ← conj_mul, r.h_inv, conj_one]
  calc conj r.h = conj r.h * (r.h * 10) := by rw [r.h_inv, Semiring.mul_one]
    _ = r.h * (conj r.h * 10) := by grind
    _ = r.h := by rw [h1, Semiring.mul_one]

/-- Evaluation homomorphisms at `i` and `ζ₅`. -/
def E2 : Ev Z4 F := evZ4 r.i r.i_sq r.i_norm
def E5 : Ev Z5 F := evZ5 r.z r.z_root r.z_norm

/-- The cubic character. -/
def chr3 : Chr 3 F where
  e a := match a with | 0 => 1 | 1 => r.w | 2 => r.w * r.w
  map_zero := rfl
  map_add a b := by
    have h := r.w_root
    match a, b with
    | 0, 0 => show (1 : F) = 1 * 1; grind
    | 0, 1 => show r.w = 1 * r.w; grind
    | 0, 2 => show r.w * r.w = 1 * (r.w * r.w); grind
    | 1, 0 => show r.w = r.w * 1; grind
    | 1, 1 => rfl
    | 1, 2 => show (1 : F) = r.w * (r.w * r.w); grind
    | 2, 0 => show r.w * r.w = r.w * r.w * 1; grind
    | 2, 1 => show (1 : F) = r.w * r.w * r.w; grind
    | 2, 2 => show r.w = r.w * r.w * (r.w * r.w); grind
  conj_e a := by
    have h := r.w_root
    have h' := r.w_norm
    match a with
    | 0 => exact conj_one
    | 1 => show conj r.w = r.w * r.w; grind
    | 2 => show conj (r.w * r.w) = r.w; rw [conj_mul]; grind
  sum_zero k hk := by
    have h := r.w_root
    match k, hk with
    | 0, hk => exact absurd rfl hk
    | 1, _ => show (1 : F) + (r.w + (r.w * r.w + 0)) = 0; grind
    | 2, _ => show (1 : F) + (r.w * r.w + (r.w + 0)) = 0; grind

theorem s2 : r.h * 5 * r.E2.ev data2.P = 1 := by
  have h := r.h_inv
  have e : ((2 : Int) : F) = 2 := Ring.intCast_ofNat 2
  show r.h * 5 * (((2 : Int) : F) + ((0 : Int) : F) * r.i) = 1
  rw [e, Ring.intCast_zero]; grind

theorem s5 : r.h * 2 * r.E5.ev data5.P = 1 := by
  have h := r.h_inv
  have e : ((5 : Int) : F) = 5 := Ring.intCast_ofNat 5
  show r.h * 2 * (((5 : Int) : F) + ((0 : Int) : F) * r.z + ((0 : Int) : F) * (r.z * r.z) +
    ((0 : Int) : F) * (r.z * r.z * r.z)) = 1
  rw [e, Ring.intCast_zero]; grind

theorem conj_ofNat (n : Nat) : conj (OfNat.ofNat n : F) = OfNat.ofNat n := by
  rw [Semiring.ofNat_eq_natCast]; exact conj_natCast n

theorem s2c : conj (r.h * 5) = r.h * 5 := by
  rw [conj_mul, r.conj_h, conj_ofNat 5]

theorem s5c : conj (r.h * 2) = r.h * 2 := by
  rw [conj_mul, r.conj_h, conj_ofNat 2]

/-- The two-dimensional projective representation of `A₄ = F₂² ⋊ C₃`. -/
def T2 : Sd 2 → Mat (Fin 2) F := repr r.E2 data2 (r.h * 5)
/-- The five-dimensional projective representation of `F₅² ⋊ C₃`. -/
def T5 : Sd 5 → Mat (Fin 5) F := repr r.E5 data5 (r.h * 2)
/-- The Weyl operators in dimension three. -/
def T3 : V 3 → Mat (Fin 3) F := weyl r.chr3

/-- The nice error basis on `(F² ⊗ F⁵) ⊗ F³`. -/
def U0 (g : G900) : Mat ((Fin 2 × Fin 5) × Fin 3) F :=
  kron (kron (r.T2 g.fst) (r.T5 g.snd)) (r.T3 (g.fst.j, g.snd.j))

theorem U0_unitary (g : G900) : IsUnitary (r.U0 g) :=
  kron_unitary (kron_unitary (repr_unitary _ _ _ r.s2 r.s2c _) (repr_unitary _ _ _ r.s5 r.s5c _))
    (weyl_unitary _ _)

theorem U0_one : r.U0 1 = Mat.one := by
  show kron (kron (r.T2 1) (r.T5 1)) (weyl r.chr3 (0, 0)) = _
  rw [show r.T2 1 = Mat.one from repr_one _ _ _ r.s2, show r.T5 1 = Mat.one from
    repr_one _ _ _ r.s5, weyl_zero, kron_one, kron_one]

theorem U0_mul (g h : G900) : ∃ ω : F, ω * conj ω = 1 ∧
    Mat.mul (r.U0 g) (r.U0 h) = Mat.smul ω (r.U0 (g * h)) := by
  obtain ⟨a, ha, ea⟩ := repr_mul r.E2 data2 (r.h * 5) r.s2 g.fst h.fst
  obtain ⟨b, hb, eb⟩ := repr_mul r.E5 data5 (r.h * 2) r.s5 g.snd h.snd
  have hc := r.chr3.unit (g.snd.j * h.fst.j)
  refine ⟨a * b * r.chr3.e (g.snd.j * h.fst.j), ?_, ?_⟩
  · rw [conj_mul, conj_mul]; grind
  · show Mat.mul (kron (kron (repr _ _ _ _) (repr _ _ _ _)) (weyl _ _))
      (kron (kron (repr _ _ _ _) (repr _ _ _ _)) (weyl _ _)) = _
    rw [kron_mul, kron_mul, ea, eb, weyl_mul, kron_smul, kron_smul]
    rfl

theorem U0_trace (g h : G900) : Mat.tr (Mat.mul (Mat.ct (r.U0 g)) (r.U0 h)) =
    if g = h then ((30 : Nat) : F) else 0 := by
  obtain ⟨⟨u, i⟩, ⟨v, j⟩⟩ := g
  obtain ⟨⟨u', i'⟩, ⟨v', j'⟩⟩ := h
  show Mat.tr (Mat.mul (Mat.ct (kron (kron _ _) (weyl r.chr3 (i, j))))
    (kron (kron _ _) (weyl r.chr3 (i', j')))) = _
  rw [kron_ct, kron_ct, kron_mul, kron_mul, kron_trace, kron_trace, weyl_trace]
  by_cases e : ((i, j) : V 3) = (i', j')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have t2 := repr_trace r.E2 data2 (r.h * 5) r.s2 r.s2c u u' i
    have t5 := repr_trace r.E5 data5 (r.h * 2) r.s5 r.s5c v v' j
    refine (congrArg (· * _) (congr (congrArg _ t2) t5)).trans ?_
    by_cases e1 : u = u'
    · by_cases e2 : v = v'
      · subst e1; subst e2
        simp only [ite_true]
        rw [← Semiring.natCast_mul, ← Semiring.natCast_mul]
      · have n : ¬ (⟨⟨u, i⟩, ⟨v, j⟩⟩ : G900) = ⟨⟨u', i⟩, ⟨v', j⟩⟩ := by
          intro k; injection k with _ k; injection k with k _; exact e2 k
        simp only [e2, n, ite_false]; grind
    · have n : ¬ (⟨⟨u, i⟩, ⟨v, j⟩⟩ : G900) = ⟨⟨u', i⟩, ⟨v', j⟩⟩ := by
        intro k; injection k with k _; injection k with k _; exact e1 k
      simp only [e1, n, ite_false]; grind
  · have n : ¬ (⟨⟨u, i⟩, ⟨v, j⟩⟩ : G900) = ⟨⟨u', i'⟩, ⟨v', j'⟩⟩ := by
      intro k
      injection k with k1 k2; injection k1 with _ k1; injection k2 with _ k2
      exact e (by rw [k1, k2])
    rw [ite_eq_right e, ite_eq_right n]; exact Semiring.mul_zero _

end Roots

/-! ### Transport to `Fin 30` -/

/-- Mixed radix digits. -/
def dig (n : Fin 30) : (Fin 2 × Fin 5) × Fin 3 :=
  ((⟨n.val / 15, by omega⟩, ⟨n.val / 3 % 5, by omega⟩), ⟨n.val % 3, by omega⟩)
/-- Inverse of `dig`. -/
def undig (x : (Fin 2 × Fin 5) × Fin 3) : Fin 30 :=
  ⟨15 * x.1.1.val + 3 * x.1.2.val + x.2.val, by omega⟩

theorem undig_dig (n : Fin 30) : undig (dig n) = n := by
  apply Fin.ext; simp only [undig, dig]; omega
theorem dig_undig (x : (Fin 2 × Fin 5) × Fin 3) : dig (undig x) = x := by
  apply Prod.ext
  · apply Prod.ext
    · apply Fin.ext; simp only [undig, dig]; omega
    · apply Fin.ext; simp only [undig, dig]; omega
  · apply Fin.ext; simp only [undig, dig]; omega

section reindex
variable {F : Type u} [PDStarRing F]

/-- Reindex a matrix along `dig`. -/
def re (A : Mat ((Fin 2 × Fin 5) × Fin 3) F) : Mat (Fin 30) F := fun x y => A (dig x) (dig y)

theorem re_mul (A B : Mat ((Fin 2 × Fin 5) × Fin 3) F) :
    Mat.mul (re A) (re B) = re (Mat.mul A B) := by
  funext x y
  exact esum_bij dig undig undig_dig dig_undig (fun z => A (dig x) z * B z (dig y))

theorem re_one : re (Mat.one : Mat ((Fin 2 × Fin 5) × Fin 3) F) = Mat.one := by
  funext x y
  simp only [re, Mat.one]
  by_cases h : x = y
  · simp only [h, ite_true]
  · have h' : ¬ dig x = dig y := fun e => h (by rw [← undig_dig x, e, undig_dig])
    simp only [h, h', ite_false]

theorem re_trace (A : Mat ((Fin 2 × Fin 5) × Fin 3) F) : Mat.tr (re A) = Mat.tr A :=
  esum_bij dig undig undig_dig dig_undig (fun z => A z z)

theorem re_unitary {A : Mat ((Fin 2 × Fin 5) × Fin 3) F} (h : IsUnitary A) : IsUnitary (re A) := by
  constructor
  · show Mat.mul (re (Mat.ct A)) (re A) = _
    rw [re_mul, h.1, re_one]
  · show Mat.mul (re A) (re (Mat.ct A)) = _
    rw [re_mul, h.2, re_one]

end reindex

section final
variable {F : Type u} [PDStarRing F]

/-- **The counterexample**: 900 unitary `30 × 30` matrices indexed by `(F₂²⋊C₃) × (F₅²⋊C₃)`. -/
def U30 (r : Roots F) (g : G900) : Mat (Fin 30) F := re (r.U0 g)

theorem U30_nice (r : Roots F) : IsNiceErrorBasis (U30 r) := by
  refine ⟨⟨card_G900, fun g => re_unitary (r.U0_unitary g), fun g h => ?_⟩, ?_, fun g h => ?_⟩
  · show Mat.tr (Mat.mul (re (Mat.ct (r.U0 g))) (re (r.U0 h))) = _
    rw [re_mul, re_trace, r.U0_trace]
  · show re (r.U0 1) = _
    rw [r.U0_one, re_one]
  · obtain ⟨w, hw, e⟩ := r.U0_mul g h
    refine ⟨w, hw, ?_⟩
    show Mat.mul (re _) (re _) = _
    rw [re_mul, e]; rfl

theorem U30_not_monomial (r : Roots F) : ¬ IsMonomialBasis (U30 r) :=
  not_monomial_of_no_subgroup (by decide) no_subgroup_order_30 (U30_nice r)

theorem U30_not_shiftAndMultiply (r : Roots F) : ¬ IsShiftAndMultiplyBasis (U30 r) :=
  fun h => U30_not_monomial r (isMonomialBasis_of_isShiftAndMultiplyBasis (U30_nice r) h)

/-- **Klappenecker–Rötteler non-monomiality theorem** over every `F` (in particular `ℂ`)
containing `i`, `ζ₃`, `ζ₅`, `1/10`. -/
theorem exists_non_monomial_nice_error_basis (r : Roots F) :
    ∃ (d : Nat) (_ : 0 < d) (G : Type) (_ : FinGroup G) (_ : DecidableEq G)
      (U : G → Mat (Fin d) F), IsNiceErrorBasis U ∧ ¬ IsMonomialBasis U :=
  ⟨30, by decide, G900, inferInstance, inferInstance, U30 r, U30_nice r, U30_not_monomial r⟩

/-- **Open Quantum Problem 6 has a negative answer**: not every nice error basis is
UEB-equivalent to a shift-and-multiply basis. -/
theorem not_every_nice_error_basis_shift_and_multiply (r : Roots F) :
    ¬ ∀ (d : Nat), 0 < d → ∀ (G : Type) [FinGroup G] [DecidableEq G] (U : G → Mat (Fin d) F),
      IsNiceErrorBasis U → IsShiftAndMultiplyBasis U :=
  fun h => U30_not_shiftAndMultiply r (h 30 (by decide) G900 (U30 r) (U30_nice r))

end final

/-! ### The hypotheses are satisfiable: the exact field `K = ℚ(i)(ω)(ζ₅)` -/

/-- The roots of unity in `K`. -/
def rootsK : Roots K where
  i := ⟨⟨⟨0, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  w := ⟨⟨⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  z := ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  h := ⟨⟨⟨1 / 10, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  i_sq := by decide +kernel
  i_norm := by decide +kernel
  w_root := by decide +kernel
  w_norm := by decide +kernel
  z_root := by decide +kernel
  z_norm := by decide +kernel
  h_inv := by decide +kernel

/-- Unconditional form: over the explicit field `K`. -/
theorem exists_non_monomial_nice_error_basis_K :
    ∃ (d : Nat) (_ : 0 < d) (G : Type) (_ : FinGroup G) (_ : DecidableEq G)
      (U : G → Mat (Fin d) K), IsNiceErrorBasis U ∧ ¬ IsMonomialBasis U :=
  exists_non_monomial_nice_error_basis rootsK

theorem not_every_nice_error_basis_shift_and_multiply_K :
    ¬ ∀ (d : Nat), 0 < d → ∀ (G : Type) [FinGroup G] [DecidableEq G] (U : G → Mat (Fin d) K),
      IsNiceErrorBasis U → IsShiftAndMultiplyBasis U :=
  not_every_nice_error_basis_shift_and_multiply rootsK

end OQP6
