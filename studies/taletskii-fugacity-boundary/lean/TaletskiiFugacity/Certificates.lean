import TaletskiiFugacity.LocalScalars

/-!
# The certificates themselves

Each theorem is a closed Boolean computation run by the Lean kernel.
-/

namespace Taletskii

/-- Square-root branch: `lam = (t ^ 2 - 1) / (2 - t ^ 2)`. -/
def sqrtL : List Int := [-1, 0, 1]
def sqrtQ : List Int := [2, 0, -1]
/-- Cube-root branch: `lam = t ^ 3 - 1`. -/
def cubeL : List Int := [-1, 0, 0, 1]
/-- Constant one: unit weight, and the trivial denominator. -/
def oneP : List Int := [1]

def sqrtIvl : Ivl := ⟨1, 1, 123163, 100000⟩
def cubeIvlA : Ivl := ⟨1, 1, 11, 10⟩
def cubeIvlB : Ivl := ⟨11, 10, 6, 5⟩
def cubeIvl : Ivl := ⟨1, 1, 6, 5⟩
def unitIvl : Ivl := ⟨12167, 10000, 1225, 1000⟩

/-! ### The certificates, checked by the kernel -/

theorem sqrt_checks_two : rowsCheck sqrtIvl sqrtL sqrtQ 2 = true := by decide +kernel
theorem sqrt_checks_three : rowsCheck sqrtIvl sqrtL sqrtQ 3 = true := by decide +kernel
theorem sqrt_checks_rest : restCheck sqrtIvl sqrtL sqrtQ = true := by decide +kernel
theorem sqrt_checks : checkAll sqrtIvl sqrtL sqrtQ = true := by
  simp only [checkAll, sqrt_checks_two, sqrt_checks_three, sqrt_checks_rest, Bool.and_self]
theorem cube_checks_low : checkAll cubeIvlA cubeL oneP = true := by decide +kernel
theorem cube_checks_high : checkAll cubeIvlB cubeL oneP = true := by decide +kernel
theorem cube_clique_four : cliqueCheck cubeIvl cubeL oneP 4 = true := by decide +kernel
/-- The unit-weight inequalities hold on the whole bracket, so no fourth root is needed. -/
theorem unit_checks : checkAll unitIvl oneP oneP = true := by decide +kernel

/-! ### Which rows need the refined inequality -/

/-- The 49 rows `(c, d, h)` with `c ∈ {2, 3}`, `d ≤ c + 3` and `h ≤ d`. -/
def allRows : List (Nat × Nat × Nat) :=
  [2, 3].flatMap fun c => (List.range (c + 4)).flatMap fun d =>
    (List.range (d + 1)).map fun h => (c, d, h)

/-- The rows on which the repaired inequality (2') is not certified. -/
def refinedRows (J : Ivl) (L Q : List Int) : List (Nat × Nat × Nat) :=
  allRows.filter fun x => !coarseCheck J L Q x.1 x.2.1 x.2.2

theorem allRows_length : allRows.length = 49 := by decide +kernel

/-- On the square-root branch, 37 rows use (2') and these 12 use (3). -/
theorem sqrt_refinedRows : refinedRows sqrtIvl sqrtL sqrtQ =
    [(2, 3, 0), (2, 3, 1), (2, 4, 0), (2, 4, 1), (2, 4, 2), (2, 5, 0), (2, 5, 1), (2, 5, 2),
      (2, 5, 3), (3, 5, 0), (3, 6, 0), (3, 6, 1)] := by decide +kernel

/-- On the cube-root branch only `(2, 5, 0)` needs (3), and only beyond `t = 11 / 10`. -/
theorem cube_refinedRows : refinedRows cubeIvlA cubeL oneP = [] ∧
    refinedRows cubeIvlB cubeL oneP = [(2, 5, 0)] := by decide +kernel

end Taletskii
