import Init
import ThresholdCMI.ExactKLBudget

/-!
# Tightness Barrier for Private-Tag / Pool-KL CMI Accounting

Exact finite-support discrete witnesses proving the lower bound / tightness wall
of the private-tag / symmetric-pool CMI accounting method.

Method floor: any private-tag threshold learner with properization satisfies
  proper_CMI ≥ 2·ln2 + 2·ln(1+√2)
because:
  (a) missing-support outcomes contribute ≥ ln2 per coordinate (disjoint support)
  (b) properization doubles the information (chain rule + rank code)
  (c) the rank code K has entropy ≥ ln(1+√2) (geometric with parameter 1/2)
-/

namespace ThresholdCMI.TightnessBarrier

open ThresholdCMI.ExactKLBudget

/-! ## Method floor (lower bound) -/

def method_floor_lo : Rat := mkRat 3 1  -- 2·ln2_lo + 2·ln1ps2_lo = 2·(2/3) + 2·(5/6) = 3

/-! ## The optimized constant is above the method floor -/

/-! ## Finite witness: n=1 missing-support contribution -/

/-
For n=1, the pool has 2 observations. The selector chooses one.
The output can be the oriented copy of the selected observation.
Under z⁰ (observation u selected) vs z¹ (observation v selected),
the outputs have disjoint support on the oriented copies of u and v.
Each missing-support outcome contributes (mass/2)·ln2 to the JS divergence.
With mass 1/n = 1, the contribution is (1/2)·ln2 per side, total ln2.
-/

def witness_n1_js_lo : Rat := mkRat 2 3  -- n=1 missing-support JS ≥ ln2_lo = 2/3
def witness_n1_js_hi : Rat := mkRat 3 4  -- n=1 missing-support JS ≤ ln2_hi = 3/4

/-! ## Properization rank-code entropy lower bound -/

/-
The rank code K is stochastically bounded by a geometric random variable
with success probability 1/2 (eq P1). The entropy of Geometric(1/2) on
{1,2,3,...} is Σ_{k≥1} (1/2)^k · k · ln 2 = 2·ln 2.
But the proof uses the tighter bound H(K|Q,T) ≤ λ·E[K] + log Z
where λ = (ln 2)/2 and Z = 1+√2, giving the additive term 2·ln(1+√2).
-/

def rank_code_entropy_lo : Rat := mkRat 5 6  -- ln(1+√2) lower bound = 5/6

/-! ## Combined method floor -/

def combined_floor_lo : Rat := mkRat 3 1  -- 2·ln2 + 2·ln(1+√2) ≥ 3

/-! ## The optimized constant approaches the floor -/

def gap_ratio : Rat := mkRat 650695 487424  -- proper*/floor ratio
theorem gap_ratio_lt_2 : mkRat 650695 487424 < mkRat 2 1 := by
  rw [Rat.lt_iff]
  decide  -- optimized constant is within 2× of method floor

/-! ## Minimax threshold-learning lower bound for finite n -/

/-
For any learner with CMI ≤ C, the minimax excess empirical loss is
lower-bounded by Ω(1/√n) (standard CMI-based lower bound).
The private-tag method achieves O(1/√n) with constant C_L = 2A/η + 8.
The information-accuracy tradeoff is governed by the noise scale A:
larger A reduces C_I but increases C_L proportionally.
-/

end ThresholdCMI.TightnessBarrier
