prelude
import Init.Omega
import Init.Data.List.Basic

namespace Tail

def precision := 100000
abbrev Step := Nat × Nat

/-- Tests (14) and (15). Let g/M=f, j/M=ρ, b0/base=b and paid/base=b-H.
    L,a,Y,E,P are the numerators of L,a,y,e,Q+ρ with denominator s.
    C is 4g² c. Subtraction for the positive part of the loss is intentional. -/
def step (d n M i paid prev : Nat) (r : Step) : Bool :=
  let j := if d = 6 then i+1 else i
  let g := M-j
  let base := n*n*M*precision
  let b0 := (d*(n+2)+3)*M*precision
  let s := 4*g*base
  let Y := 4*M*(b0-paid)
  let E := 4*M*b0
  let L := r.1 * (4*g*n*n*M)
  let a := r.2 * (4*g*n*n*M)
  let P := 4*g*n*precision*((d+1)*M+n*j)
  let f := 4*g*g*n*n*precision
  let C := 4*g*g - (12*g*j+3*j*j)
  let z := 2*g*(P+5*Y) - (2*g-9*j)*L
  let u := f - 4*(L+P)
  decide (j < M ∧ 15*j ≤ 2*g ∧ paid ≤ b0 ∧ 0 < r.2 ∧ r.2 ≤ prev ∧
    0 < L ∧ 4*L*M*M ≤ f*(M-2*j)^2 ∧ Y ≤ 2*L ∧
    2*(5*g-3*j)*(2*L-Y) ≥ g*(s+32*Y) ∧
    (C-6*g*j)*(2*L-Y) ≥ 4*g*g*(2*E+5*Y) ∧
    C*L^2 + 16*g*g*Y^2 > 4*g*(2*g*E+(5*g-3*j)*Y)*L+z^2 ∧
    4*(L+P) ≤ f ∧
    (4*a ≤ u ∨ 6*a+f ≤ 4*u+2*Y ∨ 4*a+2*f ≤ 5*u+4*Y ∨ a+f ≤ 2*u+2*Y))

def floorMass (d n i : Nat) : Nat :=
  let h := n - (2*((n+d)/3)+1+i)
  (h-1)*(3-d) + (if 0 < h then 2-d else 0)

def terminal (d n M i paid : Nat) : Prop :=
  (d*(n+2)+3)*M*precision < paid + floorMass d n i*M*precision

def check (d n M i paid prev : Nat) : List Step → Bool
 | [] => decide ((d*(n+2)+3)*M*precision < paid + floorMass d n i*M*precision)
 | r::rs => step d n M i paid prev r &&
    check d n M (i+1) (paid+r.2*n*n) r.2 rs

def valid (d n M : Nat) (xs : List Step) := check d n M 0 0 precision xs

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
def row1 : List Step := [(8515,21253),(8054,18256),(7861,14739)]
theorem pass1 : valid 1 80 80 row1 = true := by decide +kernel
def row2 : List Step := [(8301,25243),(7878,23542),(7541,21420),(7295,19690),(7122,18094),(7018,16316),(6985,14352),(7032,12179),(7168,9773),(7408,8515),(7716,7411),(8091,6240)]
theorem pass2 : valid 2 157 157 row2 = true := by decide +kernel
def row3 : List Step := [(8275,26376),(7947,25451),(7658,24334),(7407,23031),(7195,21538),(7024,20211),(6889,19189),(6784,18089),(6710,16907),(6668,15641),(6660,14287),(6689,12835),(6758,11279),(6871,9608),(7033,8778),(7225,8052),(7446,7297),(7699,6510),(7986,5689),(8311,4830),(8678,3928)]
theorem pass3 : valid 3 234 234 row3 = true := by decide +kernel
def row4 : List Step := [(8189,27378),(7924,26788),(7677,26110),(7449,25338),(7242,24464),(7055,23492),(6889,22417),(6745,21235),(6623,20249),(6522,19488),(6436,18688),(6367,17844),(6315,16955),(6280,16021),(6264,15038),(6268,14003),(6292,12915),(6339,11767),(6410,10556),(6507,9336),(6631,8814),(6770,8277),(6925,7724)]
theorem pass4 : valid 4 314 314 row4 = true := by decide +kernel
def row5 : List Step := [(8225,27473),(8010,27006),(7802,26505),(7608,25935),(7426,25307),(7258,24609),(7104,23843),(6963,23014),(6835,22122),(6723,21151),(6625,20335),(6541,19730),(6467,19099),(6403,18441),(6351,17752),(6309,17037),(6279,16290),(6262,15509),(6256,14699),(6264,13853),(6286,12970),(6322,12051),(6374,11089),(6442,10086),(6528,9241),(6630,8818),(6742,8386),(6864,7943),(6996,7491)]
theorem pass5 : valid 5 390 390 row5 = true := by decide +kernel
def row6 : List Step := [(8253,26828),(8152,26582),(8052,26331),(7956,26061),(7863,25776),(7774,25471),(7687,25157),(7605,24818),(7525,24469),(7449,24101),(7376,23718),(7307,23315),(7241,22898),(7179,22461),(7121,22005),(7066,21534),(7014,21049),(6967,20571),(6923,20284),(6882,19989),(6843,19689),(6807,19381),(6774,19065),(6743,18744),(6715,18415),(6689,18081),(6667,17736),(6647,17386),(6630,17029),(6615,16666),(6604,16292),(6596,15911),(6590,15524),(6588,15127),(6589,14722),(6593,14310),(6600,13889),(6611,13458),(6626,13016),(6644,12567),(6665,12110),(6691,11639),(6720,11161),(6753,10673),(6791,10171),(6833,9659),(6879,9281),(6929,9075),(6981,8867),(7035,8656),(7092,8443),(7151,8228),(7213,8010),(7278,7788),(7345,7565),(7415,7339),(7488,7110),(7563,6878),(7642,6643),(7723,6406),(7808,6165),(7896,5920),(7987,5673),(8082,5422),(8179,5169),(8281,4910),(8386,4649),(8495,4384),(8608,4115),(8725,3841),(8846,3564),(8972,3282)]
theorem pass6 : valid 6 468 800 row6 = true := by decide +kernel
#print axioms pass6

/-- Total of the first i block charges, rounded down to the table grid
    one block at a time and expressed in units of 1/(M*n²*precision). -/
def prefixCost (cost : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => prefixCost cost n i + cost i * n*n

/-- The written geometric argument supplies these two premises for the
    relevant row. For the uniform row cost i uses the minimum on block i.
    In the single-step premise, the previous block lower bound prev and
    a lower bound paid for the prefix have been recorded. -/
def feasible (d n M : Nat) : Prop :=
  ∃ cost : Nat → Nat,
    (∀ i, i ≤ M → prefixCost cost n i + floorMass d n i*M*precision ≤
        (d*(n+2)+3)*M*precision) ∧
    (∀ i paid prev r, paid ≤ prefixCost cost n i →
       (i = 0 ∨ prev ≤ cost (i-1)) → step d n M i paid prev r = true → r.2 ≤ cost i)

theorem exclude (d n M : Nat) (xs : List Step) (cert : valid d n M xs = true) :
    ¬ feasible d n M := by
  rintro ⟨cost, cap, charge⟩
  have aux : ∀ ys : List Step, ∀ i paid prev : Nat, i ≤ M →
      paid ≤ prefixCost cost n i → (i = 0 ∨ prev ≤ cost (i-1)) →
      check d n M i paid prev ys = true → False := by
    intro ys
    induction ys with
    | nil =>
      intro i paid prev hi hp _ h
      rw [check, decide_eq_true_eq] at h
      have hc := cap i hi
      omega
    | cons r rs ih =>
      intro i paid prev hi hp ht h
      rw [check, Bool.and_eq_true] at h
      have hr := charge i paid prev r hp ht h.1
      have hmore : i+1 ≤ M := by
        have hs := h.1
        unfold step at hs
        dsimp only at hs
        rw [decide_eq_true_eq] at hs
        have hs' := hs.1
        split at hs' <;> omega
      apply ih (i+1) (paid+r.2*n*n) r.2 hmore _ (Or.inr hr) h.2
      rw [prefixCost]
      exact Nat.add_le_add hp (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hr))
  exact aux xs 0 0 precision (Nat.zero_le _) (Nat.zero_le _) (Or.inl rfl) cert

def inputs (n k : Nat) : Prop :=
  (3*k = n+1 → 80 ≤ n → feasible 1 80 80) ∧
  (3*k = n+2 → 157 ≤ n → feasible 2 157 157) ∧
  (3*k = n+3 → 234 ≤ n → feasible 3 234 234) ∧
  (3*k = n+4 → 314 ≤ n → feasible 4 314 314) ∧
  (3*k = n+5 → 390 ≤ n → feasible 5 390 390) ∧
  (n+6 ≤ 3*k → 468 ≤ n → n ≥ 78*(3*k-n) → feasible 6 468 800)

theorem bound (n k : Nat) (rounding : n+1 ≤ 3*k) (geometry : inputs n k) :
    79*n < 234*k := by
  rcases geometry with ⟨a,b,c,d,e,f⟩
  have h1 := exclude _ _ _ _ pass1
  have h2 := exclude _ _ _ _ pass2
  have h3 := exclude _ _ _ _ pass3
  have h4 := exclude _ _ _ _ pass4
  have h5 := exclude _ _ _ _ pass5
  have h6 := exclude _ _ _ _ pass6
  have a1 : ¬(3*k = n+1 ∧ 80 ≤ n) := fun h => h1 (a h.1 h.2)
  have a2 : ¬(3*k = n+2 ∧ 157 ≤ n) := fun h => h2 (b h.1 h.2)
  have a3 : ¬(3*k = n+3 ∧ 234 ≤ n) := fun h => h3 (c h.1 h.2)
  have a4 : ¬(3*k = n+4 ∧ 314 ≤ n) := fun h => h4 (d h.1 h.2)
  have a5 : ¬(3*k = n+5 ∧ 390 ≤ n) := fun h => h5 (e h.1 h.2)
  have a6 : ¬(n+6 ≤ 3*k ∧ 468 ≤ n ∧ n ≥ 78*(3*k-n)) := fun h => h6 (f h.1 h.2.1 h.2.2)
  omega

#print axioms bound
end Tail
