import Defect.Blocks
namespace Defect
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

-- Walk strictly increasing tuples. Each successful leaf counts one subset.
def visit (l : Nat) : Nat → L → L → Nat
  | 0, _, a => if a.length == l then 1 else 0
  | t+1, r, a => sum r fun i => visit l t (r.filter (fun j => i < j)) (hit a i)

def Design (m s l n sets : Nat) (a : L) : Prop :=
  a.Nodup ∧ a.length = n ∧
  (a.all (fun b => b < 2^m && deg (List.range m) b == s+1)) = true ∧
  visit l s (List.range m) a = sets

theorem sqsEight : Design 8 3 1 14 56 sqs8 := by unfold Design; decide +kernel
theorem sqsTen : Design 10 3 1 30 120 quad := by unfold Design; decide +kernel
theorem sqsSixteen : Design 16 3 1 140 560 sqs16 := by unfold Design; decide +kernel
theorem wittDesign : Design 12 5 1 132 792 witt := by unfold Design; decide +kernel
theorem first : Has 10 3 1 25 100 early := by unfold Has; decide +kernel
theorem layerFour : Has 10 3 1 30 120 quad := by unfold Has; decide +kernel
theorem layerFive : Has 10 3 3 36 180 pent := by unfold Has; decide +kernel
theorem start : Has 10 3 4 52 252 seed := by unfold Has; decide +kernel
theorem atEnd : Has 10 3 3 37 182 endpoint := by unfold Has; decide +kernel
end Defect
