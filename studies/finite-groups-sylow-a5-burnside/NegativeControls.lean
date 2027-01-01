import FiniteGroupsSylow

/-!
# Negative controls

Each block states something false or uses a theorem outside its hypotheses. `#guard_msgs` compares
the error with the recorded one, so this file elaborates without output exactly when Lean refuses
all of them. The last two blocks are true statements
about the same certificates.
-/

open FiniteGroupsSylow

/-- The table of `S_3` with the subgroup that a transposition generates. -/
def notNormalInS3 : CertPkg := ⟨7, [[6, 0], [0, 1, 2, 3, 4, 5, 1, 2, 0, 4, 5, 3, 2, 0, 1, 5, 3, 4, 3, 5, 4, 0, 2, 1, 4, 3, 5, 1, 0, 2,
    5, 4, 3, 2, 1, 0], [0, 2, 1, 3, 4, 5], [0, 3]]⟩

-- 1. The class sizes of `A_4` pass the test for simplicity.
/--
error: Tactic `decide` proved that the proposition
  NoDivisorSum 12 [3, 4, 4]
is false
-/
#guard_msgs in
theorem false1 : NoDivisorSum 12 [3, 4, 4] := by decide +kernel

-- 2. The Sylow test settles order 30.
/--
error: Tactic `decide` proved that the proposition
  sylowTest 30 5 2 = true
is false
-/
#guard_msgs in
theorem false2 : sylowTest 30 5 2 = true := by decide +kernel

-- 3. `57` is a prime number.
/--
error: Tactic `decide` proved that the proposition
  IsPrime 57
is false
-/
#guard_msgs in
theorem false3 : IsPrime 57 := by decide +kernel

-- 4. `A_5` is small enough for the theorem about orders below 60.
/--
error: Tactic `decide` proved that the proposition
  60 < 60
is false
-/
#guard_msgs in
theorem false4 : IsSolvable (Alt 5) := solvable_below_60 (by rw [size_A5]; decide)

-- 5. `A_4` is small enough for the converse of Lagrange's theorem.
/--
error: Tactic `decide` proved that the proposition
  12 < 12
is false
-/
#guard_msgs in
theorem false5 : LagrangeConverse (Alt 4) :=
  lagrangeConverse_below_12 (by rw [size_A4]; decide)

-- 6. `S_3` is small enough to be abelian.
/--
error: Tactic `decide` proved that the proposition
  factorial 3 ≤ 5
is false
-/
#guard_msgs in
theorem false6 : IsAbelian (Perm (Fin 3)) :=
  abelian_of_size_le_five (by rw [size_perm_fin]; decide)

-- 7. There are seven necklaces of length 4 with two colours.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 5, fields := [[4, 2, 0, 7], [4, 1, 2, 1]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false7 : check ⟨5, [[4, 2, 0, 7], [4, 1, 2, 1]]⟩ = .ok := by decide +kernel

-- 8. A subgroup of `S_3` with two elements is normal.
/--
error: Tactic `decide` proved that the proposition
  check notNormalInS3 = CheckResult.ok
is false
-/
#guard_msgs in
theorem false8 : check notNormalInS3 = .ok := by decide +kernel

-- 9. Soundness gives something for a refused certificate: `30` by the Sylow test.
/--
error: Tactic `decide` proved that the proposition
  check { kind := 8, fields := [[30, 0, 5, 2, 0]] } = CheckResult.ok
is false
-/
#guard_msgs in
theorem false9 : Valid ⟨8, [[30, 0, 5, 2, 0]]⟩ := check_sound _ (by decide +kernel)

-- 10. `D_4` has a single element of order two.
/--
error: Tactic `decide` proved that the proposition
  (count fun g => g ^ 2 = 1 ∧ ∀ (j : Nat), j < 2 → 0 < j → g ^ j ≠ 1) = 1
is false
-/
#guard_msgs in
theorem false10 : (count fun g : D4 => g ^ 2 = 1 ∧ ∀ j, j < 2 → 0 < j → g ^ j ≠ 1) = 1 :=
  by decide +kernel

-- The eighth block fails for the stated reason.
#guard_msgs in
theorem reason8 : check notNormalInS3 = .fault .notNormal := by decide +kernel

-- There are six necklaces of length 4 with two colours.
#guard_msgs in
theorem true1 : check ⟨5, [[4, 2, 0, 6], [4, 1, 2, 1]]⟩ = .ok := by decide +kernel
