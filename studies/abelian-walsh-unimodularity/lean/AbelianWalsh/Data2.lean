import AbelianWalsh.Orbit

/-
Classification data for the subsets of `F_2^2` up to affine maps, checked by the kernel.
The representatives have at most 2 points; complements give the rest.
-/

namespace AbelianWalsh.Data2

/-- The elementary affine maps as actions on masks. -/
def table : Nat :=
  0x200000004000000010000000a00000002000000080000000200000005000000020000000c00000003000000000000000200000000000000000000000f0000000100000002000000010000000c00000001000000080000000400000003000000010000000a00000005000000000000000100000000000000000000000f

theorem table_ok : okTable 2 table = true := by decide +kernel

/-- The representatives with 0 points. -/
def level0 : Level := ⟨1, 0x0,
  [0x70200000000000000000500000000000000000100000000000000000000]⟩

/-- The representatives with 1 point. -/
def level1 : Level := ⟨1, 0x1,
  [0x20600000000000000070300000000000000000000]⟩

/-- The representatives with 2 points. -/
def level2 : Level := ⟨1, 0x3,
  []⟩

/-- The later levels. -/
def levels : List Level :=
  [level1, level2]

/-- Representatives in the five-rule family, with their constructions. -/
def good : List Nat :=
  [0, 1, 3]

def goodCert : List InU :=
  [.lift 0x1 false false false 0, .lift 0x2 false true false 1, .lift 0x2 false false false 1]

/-- Representatives with an excluded minor, with the way to reach one. -/
def bad : List Nat :=
  []

def badCert : List InBad :=
  []

theorem levels_ok : levelsOk (2 * 2 ^ 2) table (2 ^ 2) level0 levels = true := by decide +kernel

theorem reps_ok : onLevels (either good bad) (level0 :: levels) = true := by decide +kernel

end AbelianWalsh.Data2
