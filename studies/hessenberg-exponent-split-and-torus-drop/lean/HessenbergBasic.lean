import Init

namespace Hessenberg

/-! ## Basic definitions -/

abbrev Vec := Nat → Int
abbrev Mat := Nat → Vec

def sumZ : Nat → Vec → Int
  | 0, _ => 0
  | k+1, f => sumZ k f + f k

def dot (d : Nat) (x y : Vec) : Int := sumZ d (fun i => x i * y i)
def rowMul (d : Nat) (c : Vec) (A : Mat) : Vec :=
  fun j => sumZ d (fun i => c i * A i j)
def span (d : Nat) (A : Mat) (x : Vec) : Prop :=
  ∃ c : Vec, ∀ j, j < d → rowMul d c A j = x j
def axial (i : Nat) (b : Int) : Vec := fun j => if j = i then b else 0
def small (d q : Nat) (x : Vec) : Prop := ∀ i, i < d → (x i).natAbs < q
def nz (d : Nat) (x : Vec) : Prop := ∃ i, i < d ∧ x i ≠ 0

def skip (i j : Nat) : Nat := if j < i then j else j+1
def cut (A : Mat) (i j : Nat) : Mat := fun u v => A (skip i u) (skip j v)

def det : Nat → Mat → Int
  | 0, _ => 1
  | k+1, A => sumZ (k+1) (fun i =>
      (-1 : Int)^(i+k) * A i k * det k (cut A i k))

def M (R m : Nat) : Mat := fun i j =>
  if j = i+1 then 1 else if j ≤ i then
    (-1 : Int)^(i-j) * (m : Int)^(R-(i-j)) else 0

def g (R m : Nat) : Vec := fun j =>
  if j = 0 then 1 else
    (-1 : Int)^j * (m : Int)^(R+1-j) * ((m : Int)^(R+1)+1)^(j-1)

def relation (b h k q : Nat) (A : Mat) : Prop :=
  ∃ x : Vec, nz k x ∧ small k q x ∧
    ∀ i, i < h → (b : Int) ∣ dot k (A i) x
def forces (b h k q : Nat) : Prop := ∀ A : Mat, relation b h k q A
def exactD (b h q k : Nat) : Prop :=
  forces b h k q ∧ ¬ forces b h (k-1) q

def Near (n q : Nat) (a : Int) : Prop :=
  ∃ z : Int, (a - (n : Int)*z).natAbs ≤ q

def packed (d n q B : Nat) (P : Mat) : Prop :=
  ∀ u v, u < B → v < B → u ≠ v →
    ∃ i, i < d ∧ ¬ Near n (q-1) (P u i - P v i)
def modSmall (d n q : Nat) (v : Vec) : Prop :=
  ∀ i, i < d → Near n (q-1) (v i)
def cyclicDrop (d n q : Nat) : Prop :=
  ∀ c : Vec, ∃ t : Nat, 0 < t ∧ t < n ∧
    modSmall d n q (fun i => (t : Int) * c i)

def latticeGoals (R m : Nat) : Prop :=
  let d := R+1
  let q := m^R
  let n := m^(R+1)+1
  let N := n^R
  let A := M R m
  (∀ k, 1 ≤ k → k ≤ d → det k A = ((m : Int)^(d-k) * (n : Int)^(k-1))) ∧
  det R (cut A R 0) = 1 ∧
  (∀ c, small d q (rowMul d c A) → ¬ nz d c) ∧
  (small d (q+1) (A 0) ∧ A 0 0 = (q : Int)) ∧
  (∀ x, span d A x ↔ (N : Int) ∣ dot d x (g R m)) ∧
  (∀ i, i < d → ∀ b, span d A (axial i b) ↔
    ((n : Int)^(if i = 0 then R else d-i)) ∣ b) ∧
  (∀ b, (∀ i, i < d → span d A (axial i b)) ↔ (N : Int) ∣ b) ∧
  exactD N 1 q (R+2)

def torusGoals (R m : Nat) : Prop :=
  let d := R+1
  let q := m^R
  let n := m^(R+1)+1
  (∀ k B P, k ≤ R → packed k n q B P → B ≤ m^k) ∧
  (∀ B P, packed d n q B P → B ≤ n) ∧
  (R = 1 → forces n R d (q+1) ∧ ¬ forces n R d q) ∧
  (2 ≤ R → cyclicDrop d n q ∧ exactD n R q d)

/-! ## skip / cut lemmas -/

theorem skip_lt {i j : Nat} (h : j < i) : skip i j = j := by
  unfold skip; rw [ite_eq_left h]

theorem skip_ge {i j : Nat} (h : ¬ j < i) : skip i j = j+1 := by
  unfold skip; rw [ite_eq_right h]

theorem skip_ne (i j : Nat) : skip i j ≠ i := by
  unfold skip; split <;> omega

theorem skip_injective (i : Nat) : Function.Injective (skip i) := by
  intro a b h
  unfold skip at h
  split at h <;> split at h <;> omega

/-! ### Power identities for (-1 : Int) -/

theorem neg_one_pow_succ (k : Nat) : (-1 : Int)^(k+1) = -((-1 : Int)^k) := by
  rw [Int.pow_succ]
  rw [Int.mul_neg, Int.mul_one]

theorem neg_one_pow_pred {k : Nat} (hk : 0 < k) : (-1 : Int)^(k-1) = -((-1 : Int)^k) := by
  have h := neg_one_pow_succ (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  have h' := congrArg (fun x : Int => -x) h
  rw [Int.neg_neg] at h'
  rw [eq_comm] at h'
  exact h'

/-! ## Entry formulas for M -/

theorem M_superdiag (R m i : Nat) : M R m i (i+1) = 1 := by
  unfold M; rw [ite_eq_left rfl]

theorem M_diag (R m i : Nat) (_hi : i ≤ R) : M R m i i = (m : Int)^R := by
  unfold M
  rw [ite_eq_right (by omega : ¬ i = i+1)]
  rw [ite_eq_left (Nat.le_refl i)]
  rw [Nat.sub_self i]
  simp

theorem M_below (R m i j : Nat) (h : j < i) (_hi : i ≤ R) :
    M R m i j = (-1 : Int)^(i-j) * (m : Int)^(R-(i-j)) := by
  unfold M
  rw [ite_eq_right (by omega : ¬ j = i+1)]
  rw [ite_eq_left (by omega : j ≤ i)]

theorem M_above (R m i j : Nat) (h : i+1 < j) : M R m i j = 0 := by
  unfold M
  rw [ite_eq_right (by omega : ¬ j = i+1)]
  rw [ite_eq_right (by omega : ¬ j ≤ i)]

/-! ### Helper: cancellation identity for below-diagonal entries -/

theorem below_cancel (R m i j : Nat) (hlt : j < i) (hiR : i ≤ R) :
    (-1 : Int)^((i-1)-j) * (m : Int)^(R-((i-1)-j)) + (m : Int) * ((-1 : Int)^(i-j) * (m : Int)^(R-(i-j))) = 0 := by
  let k := i - j
  have hkpos : 0 < k := Nat.sub_pos_of_lt hlt
  have hk_le_R : k ≤ R := Nat.le_trans (Nat.sub_le i j) hiR
  have hsub1 : (i-1)-j = k-1 := by omega
  have hsub2 : R - (k-1) = (R - k) + 1 := by
    rw [Nat.sub_eq_iff_eq_add (by omega : k-1 ≤ R)]
    calc
      R = (R - k) + k := by rw [Nat.sub_add_cancel hk_le_R]
      _ = (R - k) + ((k-1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ = ((R - k) + 1) + (k - 1) := by omega
  have hsub3 : R-(i-j) = R-k := rfl
  have hsub4 : i-j = k := rfl
  rw [hsub1, hsub2, hsub3, hsub4]
  rw [show (m : Int)^((R-k)+1) = (m : Int)^(R-k) * (m : Int) by rw [Int.pow_succ]]
  rw [neg_one_pow_pred hkpos]
  -- goal: (-((-1)^k)) * (m^(R-k) * m) + m * ((-1)^k * m^(R-k)) = 0
  rw [Int.neg_mul]
  -- -((-1)^k * (m^(R-k) * m)) + m * ((-1)^k * m^(R-k)) = 0
  rw [← Int.mul_assoc ((-1 : Int)^k) ((m : Int)^(R-k)) (m : Int)]
  -- -(((-1)^k * m^(R-k)) * m) + m * ((-1)^k * m^(R-k)) = 0
  rw [Int.mul_comm (m : Int) ((-1 : Int)^k * (m : Int)^(R-k))]
  -- -(((-1)^k * m^(R-k)) * m) + ((-1)^k * m^(R-k)) * m = 0
  rw [Int.add_left_neg]

/-! ### The key entry identity -/

theorem entry_identity (R m i j : Nat) (hi : 0 < i) (hiR : i ≤ R) (hj : j < R+1) :
    M R m (i-1) j + (m : Int) * M R m i j =
    (if j = i then ((m : Int)^(R+1) + 1) else if j = i+1 then (m : Int) else 0) := by
  by_cases hji : j = i
  · rw [ite_eq_left hji, hji]
    have h1 : M R m (i-1) i = 1 := by
      have := M_superdiag R m (i-1)
      rw [show (i-1)+1 = i by omega] at this
      exact this
    have h2 : M R m i i = (m : Int)^R := M_diag R m i hiR
    rw [h1, h2]
    rw [Int.pow_succ]
    rw [Int.mul_comm (m : Int) ((m : Int)^R), Int.add_comm]
  · rw [ite_eq_right hji]
    by_cases hji1 : j = i+1
    · rw [ite_eq_left hji1, hji1]
      have h1 : M R m (i-1) (i+1) = 0 := by
        apply M_above; omega
      have h2 : M R m i (i+1) = 1 := M_superdiag R m i
      rw [h1, h2]
      omega
    · rw [ite_eq_right hji1]
      by_cases hlt : j < i
      · by_cases hjeq : j = i-1
        · -- j = i-1: diagonal of row (i-1), below-diagonal of row i
          rw [hjeq]
          have h1 : M R m (i-1) (i-1) = (m : Int)^R := M_diag R m (i-1) (by omega)
          have h2 : M R m i (i-1) = (-1 : Int)^(i-(i-1)) * (m : Int)^(R-(i-(i-1))) :=
            M_below R m i (i-1) (by omega) hiR
          rw [h1, h2]
          have hsub : i-(i-1) = 1 := by omega
          rw [hsub]
          -- goal: m^R + m * ((-1)^1 * m^(R-1)) = 0
          have hneg1 : (-1 : Int)^1 = -1 := by decide
          rw [hneg1]
          -- goal: m^R + m * (-1 * m^(R-1)) = 0
          rw [← Int.mul_assoc (m : Int) (-1) ((m : Int)^(R-1))]
          -- goal: m^R + (m * (-1)) * m^(R-1) = 0
          rw [Int.mul_comm (m : Int) (-1)]
          -- goal: m^R + ((-1) * m) * m^(R-1) = 0
          rw [Int.neg_mul, Int.one_mul]
          -- goal: m^R + (-m) * m^(R-1) = 0
          rw [Int.neg_mul]
          -- goal: m^R + (-(m * m^(R-1))) = 0
          rw [show (m : Int) * (m : Int)^(R-1) = (m : Int)^R by
            rw [Int.mul_comm, ← Int.pow_succ (m : Int) (R-1),
              Nat.succ_eq_add_one (R-1), Nat.sub_add_cancel (by omega : 1 ≤ R)]]
          omega
        · -- j < i-1: both below-diagonal, use cancellation lemma
          have hlt' : j < i-1 := by omega
          have h1 : M R m (i-1) j = (-1 : Int)^((i-1)-j) * (m : Int)^(R-((i-1)-j)) :=
            M_below R m (i-1) j hlt' (by omega)
          have h2 : M R m i j = (-1 : Int)^(i-j) * (m : Int)^(R-(i-j)) :=
            M_below R m i j hlt hiR
          rw [h1, h2]
          exact below_cancel R m i j hlt hiR
      · -- j > i+1
        have hgt : i+1 < j := by omega
        have h1 : M R m (i-1) j = 0 := by
          apply M_above; omega
        have h2 : M R m i j = 0 := M_above R m i j hgt
        rw [h1, h2]
        omega

end Hessenberg
