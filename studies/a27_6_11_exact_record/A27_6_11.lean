/-
A(27,6,11) <= 65719: exact cleared-denominator integer certificate core.

Standalone zero-Mathlib Lean 4 file: no imports, no unfinished proofs, no
extra assumptions, no native-code tactics. Every theorem is proved by kernel
`decide` on pure `Nat` arithmetic. Lean.Replay checks the proof terms in
a fresh kernel environment.

Scope.  The Python verifiers in this package reduce the constant-weight code
bound to a finite exact integer computation; this file re-verifies that
integer computation. MANUSCRIPT.md proves the combinatorial reduction.
The Python scripts verify its finite identities and sample the general
variance argument.

The computation.  With C = C(27,8) = 2220075 test sets, mean numerator
165 = C(11,8), LP ceiling 66079, multiplier t = 19/68 and max ratio
H = 800/86411, a code of size M can exist only if

    (1-t)*a*(C-a) + (t/2)*b*(C-b)  <=  H*C*M*(66079-M),

where a = 165*M mod C and b = 330*M mod C are the integer variance floor
residues.  Clearing the full denominator 691288 = lcm(68, 136, 86411) turns
this into the pure integer inequality

    floorSide M  <=  boundSide M

with the definitions below (10166 = 691288/68, 5083 = 691288/136,
6400 = 8*800 = (691288/86411)*800).  The theorems prove:

  * the inequality is violated at every size M in [65720, 66079]
    (`all_excluded`), so no code has 65720 or more words up to the LP
    ceiling, and sizes above the ceiling are excluded by the dual;
  * it holds at M = 65719 (`boundary_65719`), so the method stops exactly
    at the bound 65719;
  * the violation at M = 65720 is exactly 531063658125/1156
    (`deficit_65720`, `deficit_reduced`, `deficit_coprime`), cross-checked
    against the 1156-clearing (`clearing_agree`, `exclusion_1156`);
  * the t = 0 case gives the single-set baseline 65756
    (`prior_all_excluded`, `prior_boundary_65756`).
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

def C : Nat := 2220075
def CAP : Nat := 66079

def floorSide (M : Nat) : Nat :=
  let a := 165 * M % C
  let b := 330 * M % C
  10166 * 49 * a * (C - a) + 5083 * 19 * b * (C - b)

def boundSide (M : Nat) : Nat :=
  6400 * C * M * (CAP - M)

def floorSide0 (M : Nat) : Nat :=
  let a := 165 * M % C
  15249 * a * (C - a)

def boundSide0 (M : Nat) : Nat :=
  160 * C * M * (CAP - M)

-- the 1156-clearing at M = 65720, where b*(C-b) is even and 299 divides C
def a72 : Nat := 165 * 65720 % C
def b72 : Nat := 330 * 65720 % C

def floor1156 : Nat :=
  833 * a72 * (C - a72) + 323 * (b72 * (C - b72) / 2)

def bound1156 : Nat :=
  3200 * (C / 299) * 65720 * (CAP - 65720)

theorem b72_even : (b72 * (C - b72)) % 2 = 0 := by decide

theorem c_divisible : C = 299 * 7425 := by decide

theorem lcd_relation : 691288 = 598 * 1156 := by decide

theorem excluded_65720 : boundSide 65720 < floorSide 65720 := by decide

theorem deficit_65720 : floorSide 65720 - boundSide 65720 = 317576067558750 := by decide

theorem deficit_reduced : floorSide 65720 - boundSide 65720 = 598 * 531063658125 := by decide

theorem deficit_coprime : Nat.gcd 531063658125 1156 = 1 := by decide

theorem boundary_65719 : floorSide 65719 <= boundSide 65719 := by decide

theorem all_excluded : ∀ i : Fin 360, boundSide (65720 + i.val) < floorSide (65720 + i.val) := by
  decide

theorem exclusion_1156 : bound1156 < floor1156 := by decide

theorem deficit_1156 : floor1156 - bound1156 = 531063658125 := by decide

theorem clearing_agree : floorSide 65720 = 598 * floor1156 ∧ boundSide 65720 = 598 * bound1156 := by
  decide

theorem prior_excluded_65757 : boundSide0 65757 < floorSide0 65757 := by decide

theorem prior_boundary_65756 : floorSide0 65756 <= boundSide0 65756 := by decide

theorem prior_all_excluded : ∀ i : Fin 323, boundSide0 (65757 + i.val) < floorSide0 (65757 + i.val) := by
  decide
