import AbelianWalsh.Orbit

/-
Classification data for the subsets of `F_2^1` up to affine maps, checked by the kernel.
The representatives have at most 1 points; complements give the rest.
-/

namespace AbelianWalsh.Data1

/-- The elementary affine maps as actions on masks. -/
def table : Nat :=
  0x100000002000000010000000000000001000000000000000000000003

theorem table_ok : okTable 1 table = true := by decide +kernel

/-- The representatives with 0 points. -/
def level0 : Level := ⟨1, 0x0,
  [0x100000000000000000000]⟩

/-- The representatives with 1 point. -/
def level1 : Level := ⟨1, 0x1,
  []⟩

/-- The later levels. -/
def levels : List Level :=
  [level1]

/-- Representatives in the five-rule family, with their constructions. -/
def good : List Nat :=
  [0, 1]

def goodCert : List InU :=
  [.lift 0x0 false false false 0, .lift 0x0 true true false 0]

/-- Representatives with an excluded minor, with the way to reach one. -/
def bad : List Nat :=
  []

def badCert : List InBad :=
  []

theorem levels_ok : levelsOk (1 * 2 ^ 1) table (2 ^ 1) level0 levels = true := by decide +kernel

theorem reps_ok : onLevels (either good bad) (level0 :: levels) = true := by decide +kernel

end AbelianWalsh.Data1
