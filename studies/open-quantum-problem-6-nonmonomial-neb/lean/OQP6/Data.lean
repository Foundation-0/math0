import OQP6.Clifford

/-!
# Exact Clifford data for `p = 2` (over `ℤ[i]`) and `p = 5` (over `ℤ[ζ₅]`)

For `p = 2` the order-three unitary is `(-1 - i(X+Y+Z))/2`; for `p = 5` it is
`5^{-1/2} (ζ^{2xy+y²})_{x,y}`, where `√5 = 1 + 2ζ + 2ζ⁴`. All identities are finite and are checked
by kernel reduction.
-/

namespace OQP6
open Lean.Grind C3Action

/-- Entries for `p = 2`: `2, 2S, 2S²`. -/
def N2 (j : Fin 3) (x y : Fin 2) : Z4 :=
  match j with
  | 0 => if x = y then ⟨2, 0⟩ else ⟨0, 0⟩
  | 1 => match x, y with
    | 0, 0 => ⟨-1, -1⟩ | 0, 1 => ⟨-1, -1⟩ | 1, 0 => ⟨1, -1⟩ | 1, 1 => ⟨-1, 1⟩
  | 2 => match x, y with
    | 0, 0 => ⟨-1, 1⟩ | 0, 1 => ⟨1, 1⟩ | 1, 0 => ⟨-1, 1⟩ | 1, 1 => ⟨-1, -1⟩

/-- Phases for `p = 2`. -/
def ph2 (j : Fin 3) (v : V 2) : Z4 :=
  match j, v with
  | 1, (0, 1) => ⟨0, 1⟩ | 1, (1, 1) => ⟨0, -1⟩
  | 2, (1, 0) => ⟨0, 1⟩ | 2, (1, 1) => ⟨0, -1⟩
  | _, _ => ⟨1, 0⟩

def data2 : CliffData 2 Z4 Z4.cj where
  P := ⟨2, 0⟩
  zp a := match a with | 0 => ⟨1, 0⟩ | 1 => ⟨-1, 0⟩
  N := N2
  ph := ph2
  zp_zero := by decide +kernel
  zp_add := by decide +kernel
  zp_cj := by decide +kernel
  zp_sum := by decide +kernel
  N_mul := by decide +kernel
  N_zero := by decide +kernel
  N_ct := by decide +kernel
  N_W := by decide +kernel
  ph_unit := by decide +kernel

/-- Powers of `ζ₅`. -/
def zeta5 (a : Fin 5) : Z5 :=
  match a with
  | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩ | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨-1, -1, -1, -1⟩

/-- `√5 ζ^a`, where `√5 = 1 + 2ζ + 2ζ⁴`. -/
def sqrt5zeta (a : Fin 5) : Z5 :=
  match a with
  | 0 => ⟨-1, 0, -2, -2⟩ | 1 => ⟨2, 1, 2, 0⟩ | 2 => ⟨0, 2, 1, 2⟩ | 3 => ⟨-2, -2, 0, -1⟩
  | 4 => ⟨1, -1, -1, 1⟩

theorem sqrt5zeta_spec : (∀ a, sqrt5zeta a = sqrt5zeta 0 * zeta5 a) ∧
    sqrt5zeta 0 * sqrt5zeta 0 = ⟨5, 0, 0, 0⟩ := by decide +kernel

/-- Entries for `p = 5`: `5, 5M, 5M²`. -/
def N5 (j : Fin 3) (x y : Fin 5) : Z5 :=
  match j with
  | 0 => if x = y then ⟨5, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩
  | 1 => sqrt5zeta (2 * x * y + y * y)
  | 2 => sqrt5zeta (3 * x * y + 4 * x * x)

/-- Phases for `p = 5`. -/
def ph5 (j : Fin 3) (v : V 5) : Z5 :=
  match j with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => zeta5 (4 * v.1 * v.1 + 4 * v.1 * v.2)
  | 2 => zeta5 (v.2 * v.2 + 4 * v.1 * v.2)

theorem N5_mul : ∀ j k x y, esum (fun z => N5 j x z * N5 k z y) = ⟨5, 0, 0, 0⟩ * N5 (j + k) x y := by
  decide +kernel

theorem N5_W : ∀ (j : Fin 3) (v : V 5) (x y : Fin 5),
    N5 j x (y + v.1) * zeta5 (v.2 * y) =
    ph5 j v * (zeta5 ((act j v).2 * (x - (act j v).1)) * N5 j (x - (act j v).1) y) := by
  decide +kernel

def data5 : CliffData 5 Z5 Z5.cj where
  P := ⟨5, 0, 0, 0⟩
  zp := zeta5
  N := N5
  ph := ph5
  zp_zero := by decide +kernel
  zp_add := by decide +kernel
  zp_cj := by decide +kernel
  zp_sum := by decide +kernel
  N_mul := N5_mul
  N_zero := by decide +kernel
  N_ct := by decide +kernel
  N_W := N5_W
  ph_unit := by decide +kernel

end OQP6
