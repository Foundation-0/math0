import TcoreRank.Basic
import TcoreRank.Data

/-!
# The tensors

* `T444`: the 4 × 4 matrix multiplication tensor `Σ e_{ij} ⊗ e_{jk} ⊗ e_{ki}` on
  `Fin 16 × Fin 16 × Fin 16`, with index `4 i + j` for entry `(i, j)`. Contracting its first two
  slots with `vec X` and `vec Y` gives `(X Y)_{ik}` at third index `4 k + i`.
* `TA`: the sum of the 32 integral products.
* `TB = T444 - TA`: the ambient remainder.
* `Tcore`: `TB` restricted to eight selected indices in each slot.
-/

namespace TcoreRank

open Lean.Grind

/-- A vector read from a list, padded with zeros. -/
def vec {n : Nat} (l : List Int) : Fin n → Int := fun i => lget l i.val 0

/-- Factor `m` of each product in a list of products. -/
def fac (L : List (List (List Int))) (m : Nat) {k n : Nat} : Fin k → Fin n → Int :=
  fun r => vec (lget (lget L r.val []) m [])

/-- A tensor read from nested lists. -/
def tab {a b c : Nat} (L : List (List (List Int))) : Tensor Int a b c :=
  fun i j l => lget (lget (lget L i.val []) j.val []) l.val 0

/-- The indicator `[a = n]`. -/
def ind {m : Nat} (a : Fin m) (n : Nat) : Int := if a.val = n then 1 else 0

/-- The 4 × 4 matrix multiplication tensor, a sum of 64 rank-one tensors. -/
def T444 : Tensor Int 16 16 16 := fun a b c =>
  fsum 4 (fun i => fsum 4 (fun j => fsum 4 (fun k =>
    ind a (4 * i.val + j.val) * ind b (4 * j.val + k.val) * ind c (4 * k.val + i.val))))

/-- First, second and third factors of the 32 integral products. -/
def uA : Fin 32 → Fin 16 → Int := fac Data.termsA 0
def vA : Fin 32 → Fin 16 → Int := fac Data.termsA 1
def wA : Fin 32 → Fin 16 → Int := fac Data.termsA 2

/-- The sum of the 32 integral products. -/
def TA : Tensor Int 16 16 16 := fun a b c => fsum 32 (fun r => uA r a * vA r b * wA r c)

/-- The ambient remainder `T444 - TA`. -/
def TB : Tensor Int 16 16 16 := fun a b c => T444 a b c - TA a b c

/-- The selected indices in each slot. -/
def rowSel (m : Nat) : Fin 8 → Fin 16 := fun i =>
  ⟨(lget (lget Data.rowsSel m []) i.val 0) % 16, Nat.mod_lt _ (by decide)⟩

/-- The core: `TB` restricted to the selected indices. -/
def Tcore : Tensor Int 8 8 8 := fun i j l => TB (rowSel 0 i) (rowSel 1 j) (rowSel 2 l)

/-- The selection maps used above are the rows `0,2,3,4,5,7,9,10`, `0,1,3,4,5,6,8,9` and
`0,1,2,4,5,6,9,10`. -/
theorem rowSel_values :
    (List.finRange 8).map (fun i => (rowSel 0 i).val) = [0, 2, 3, 4, 5, 7, 9, 10] ∧
    (List.finRange 8).map (fun i => (rowSel 1 i).val) = [0, 1, 3, 4, 5, 6, 8, 9] ∧
    (List.finRange 8).map (fun i => (rowSel 2 i).val) = [0, 1, 2, 4, 5, 6, 9, 10] := by
  decide

/-- The core is the integer table in the source package. -/
theorem Tcore_table : ∀ i j l, Tcore i j l = tab Data.coreTable i j l := by decide +kernel

end TcoreRank
