import AbelianWalsh.Orbit

/-
Classification data for the subsets of `F_2^3` up to affine maps, checked by the kernel.
The representatives have at most 4 points; complements give the rest.
-/

namespace AbelianWalsh.Data3

/-- The elementary affine maps as actions on masks. -/
def table : Nat :=
  0x400000090000000090000006600000004000000600000000600000099000000040000003000000003000000cc00000004000000c00000000c00000033000000040000005000000005000000aa00000004000000a00000000a0000005500000004000000f00000000f00000000000000040000000000000000000000ff0000000200000084000000210000005a000000020000004800000012000000a5000000020000000c00000003000000f000000002000000c0000000300000000f000000020000004400000011000000aa0000000200000088000000220000005500000002000000cc0000003300000000000000020000000000000000000000ff0000000100000082000000410000003c000000010000002800000014000000c3000000010000000a00000005000000f000000001000000a0000000500000000f000000010000002200000011000000cc0000000100000088000000440000003300000001000000aa0000005500000000000000010000000000000000000000ff

theorem table_ok : okTable 3 table = true := by decide +kernel

/-- The representatives with 0 points. -/
def level0 : Level := ⟨1, 0x0,
  [
   0x170e0700000000000000170900000000000000110600000000000006170d000000000000000b0500000000000000140f00000000000000140700000000000000000000]⟩

/-- The representatives with 1 point. -/
def level1 : Level := ⟨1, 0x1,
  [
   0xe14000000000000130c0500000000000000071200000000000012060a00000000000000010a000000000000000b0300000000000000000000]⟩

/-- The representatives with 2 points. -/
def level2 : Level := ⟨1, 0x3,
  [0x21400000000000000041400000000000014040c00000000000007170f00000000000000000500000000000000000000]⟩

/-- The representatives with 3 points. -/
def level3 : Level := ⟨1, 0x7,
  [0xb0701000000000000000b01000000000000041201000000000000000001000000000000000000]⟩

/-- The representatives with 4 points. -/
def level4 : Level := ⟨2, 0x170000000f,
  []⟩

/-- The later levels. -/
def levels : List Level :=
  [level1, level2, level3, level4]

/-- Representatives in the five-rule family, with their constructions. -/
def good : List Nat :=
  [0, 1, 3, 7, 15]

def goodCert : List InU :=
  [.lift 0x130e false false false 0, .lift 0xc16 false true false 1, .lift 0x1 false false false 1,
   .lift 0x50d13 true true false 1, .lift 0x0 false false false 3]

/-- Representatives with an excluded minor, with the way to reach one. -/
def bad : List Nat :=
  [23]

def badCert : List InBad :=
  [.here 0xf14 86]

theorem levels_ok : levelsOk (3 * 2 ^ 3) table (2 ^ 3) level0 levels = true := by decide +kernel

theorem reps_ok : onLevels (either good bad) (level0 :: levels) = true := by decide +kernel

end AbelianWalsh.Data3
