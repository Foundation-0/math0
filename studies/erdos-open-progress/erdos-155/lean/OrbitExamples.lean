import Std

/-! Finite rotation tests, using only the Lean standard library. -/
namespace OrbitExamples

def B5 : List Nat := [1,3,4,8,17]
def S3 : List Nat := [0,1,5,11]

def shift (m u v : Nat) (s : List Nat) : List Nat :=
  s.map (fun x => (u*x+v)%m)

/-- Ordered differences with distinct endpoints, reduced modulo m. -/
def differences (m : Nat) (s : List Nat) : List Nat :=
  s.flatMap (fun x => (s.filter (· != x)).map (fun y => (x+m-y)%m))

/-- Test the largest count over all translations in a window of n residues. -/
def maximum (m u n : Nat) (s : List Nat) : Nat :=
  ((List.range m).map fun v => ((shift m u v s).filter (· < n)).length).foldl Nat.max 0

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem bose_five :
    B5.Nodup ∧ (differences 24 B5).Nodup ∧
    (differences 24 (shift 24 7 0 B5)).Nodup ∧
    maximum 24 7 12 B5 = 5 ∧ maximum 24 7 11 B5 = 4 ∧
    maximum 24 7 10 B5 = 4 ∧ maximum 24 7 9 B5 = 3 ∧
    maximum 24 1 8 B5 = 4 ∧ maximum 24 1 7 B5 = 3 := by decide

theorem singer_three :
    S3.Nodup ∧ (differences 13 S3).Nodup ∧
    (differences 13 (shift 13 2 0 S3)).Nodup ∧
    maximum 13 2 7 S3 = 4 ∧ maximum 13 2 6 S3 = 3 ∧
    maximum 13 2 5 S3 = 3 ∧ maximum 13 2 4 S3 = 2 ∧
    maximum 13 1 4 S3 = 3 ∧ maximum 13 1 3 S3 = 2 := by decide

end OrbitExamples

#print axioms OrbitExamples.bose_five
#print axioms OrbitExamples.singer_three
