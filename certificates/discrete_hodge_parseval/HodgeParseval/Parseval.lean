import HodgeParseval.Sum

/-!
# The triangle curl of a matrix and the exact energy identity

`curl A i j k` measures how much a matrix disagrees with a score when one walks around a
triangle. The total squared curl over all ordered triples equals `3 n` times the squared
size of `P (A - Aᵀ) P`, where `P` removes averages. There is no inequality anywhere.
-/

namespace HodgeParseval

abbrev Vec (n : Nat) := Fin n → Rat
abbrev Mat (n : Nat) := Fin n → Fin n → Rat

def transpose {n : Nat} (A : Mat n) : Mat n := fun i j => A j i
def add {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j + B i j
def sub {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j - B i j
def mul {n : Nat} (A B : Mat n) : Mat n := fun i j => sum fun k => A i k * B k j
def one {n : Nat} : Mat n := fun i j => if i = j then 1 else 0

/-- The action of a matrix on a vector. -/
def act {n : Nat} (A : Mat n) (v : Vec n) : Vec n := fun i => sum fun j => A i j * v j

/-- Each entry is minus its mirror image. -/
def IsSkew {n : Nat} (K : Mat n) : Prop := ∀ i j, K i j = -K j i

def IsSymm {n : Nat} (S : Mat n) : Prop := ∀ i j, S i j = S j i

/-- The entrywise inner product of two matrices. -/
def frob {n : Nat} (A B : Mat n) : Rat := sum fun i => sum fun j => A i j * B i j

/-- The averaging matrix, with every entry `1 / n`. -/
def average {n : Nat} : Mat n := fun _ _ => 1 / (n : Rat)

/-- The projector that removes the average: `I - (1/n) 1 1ᵀ`. -/
def proj {n : Nat} : Mat n := sub one average

/-- The matrix `P K P`. -/
def tangentPart {n : Nat} (K : Mat n) : Mat n := mul (mul proj K) proj

/-- The sum of `K` around the triangle `i, j, k`. -/
def cycleSum {n : Nat} (K : Mat n) (i j k : Fin n) : Rat := K i j + K j k + K k i

/-- The triangle curl of a general matrix. It only sees `A - Aᵀ`. -/
def curl {n : Nat} (A : Mat n) (i j k : Fin n) : Rat :=
  (A i j - A j i) + (A j k - A k j) + (A k i - A i k)

/-- The total of a squared triangle quantity over all ordered triples. -/
def tripleEnergy {n : Nat} (w : Fin n → Fin n → Fin n → Rat) : Rat :=
  sum fun i => sum fun j => sum fun k => w i j k ^ 2

def rowSum {n : Nat} (K : Mat n) (i : Fin n) : Rat := sum fun j => K i j

/-! ## The projector -/

theorem mul_one_right {n : Nat} (A : Mat n) (i j : Fin n) : mul A one i j = A i j := by
  unfold mul one
  rw [← sum_pick j (fun k => A i k)]
  exact sum_congr fun k => by split <;> grind

theorem mul_one_left {n : Nat} (A : Mat n) (i j : Fin n) : mul one A i j = A i j := by
  unfold mul one
  rw [← sum_pick i (fun k => A k j)]
  exact sum_congr fun k => by
    by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]

theorem mul_proj {n : Nat} (A : Mat n) (i j : Fin n) :
    mul A proj i j = A i j - rowSum A i / n := by
  have h : mul A proj i j = mul A one i j - sum (fun k => A i k * (1 / (n : Rat))) := by
    unfold mul proj sub average; rw [← sum_sub]; exact sum_congr fun k => by grind
  rw [h, mul_one_right, sum_mul_right]; unfold rowSum; grind

theorem proj_mul {n : Nat} (A : Mat n) (i j : Fin n) :
    mul proj A i j = A i j - (sum fun k => A k j) / n := by
  have h : mul proj A i j = mul one A i j - sum (fun k => (1 / (n : Rat)) * A k j) := by
    unfold mul proj sub average; rw [← sum_sub]; exact sum_congr fun k => by grind
  rw [h, mul_one_left, sum_mul_left]; grind

theorem proj_symm {n : Nat} : IsSymm (proj (n := n)) := fun i j => by
  unfold proj sub one average
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem rowSum_proj {n : Nat} (i : Fin n) : rowSum (proj (n := n)) i = 0 := by
  have hn : (n : Rat) ≠ 0 := natCast_ne_zero (by have := i.isLt; omega)
  have h : rowSum (proj (n := n)) i =
      sum (fun j => if j = i then (1 : Rat) else 0) - sum (fun _ : Fin n => 1 / (n : Rat)) := by
    unfold rowSum proj sub one average
    rw [← sum_sub]
    exact sum_congr fun j => by
      by_cases h : i = j
      · subst h; rfl
      · simp [h, Ne.symm h]
  rw [h, sum_pick i (fun _ => (1 : Rat)), sum_const]; grind

/-- `P` is a projector. -/
theorem proj_idempotent {n : Nat} (i j : Fin n) : mul proj proj i j = proj (n := n) i j := by
  rw [mul_proj, rowSum_proj]; grind

/-! ## Row sums of a skew matrix -/

theorem colSum_skew {n : Nat} {K : Mat n} (hK : IsSkew K) (j : Fin n) :
    (sum fun i => K i j) = -rowSum K j := by
  unfold rowSum; rw [← sum_neg]; exact sum_congr fun i => hK i j

theorem sum_rowSum_skew {n : Nat} {K : Mat n} (hK : IsSkew K) : sum (rowSum K) = 0 := by
  have h : sum (rowSum K) = -sum (rowSum K) := by
    have e : sum (rowSum K) = sum fun j => sum fun i => K i j := by
      unfold rowSum; exact sum_comm _
    have e2 : (sum fun j => sum fun i => K i j) = -sum (rowSum K) := by
      rw [← sum_neg]; exact sum_congr fun j => colSum_skew hK j
    rw [← e2]; exact e
  grind

/-- `P K P` subtracts the difference of the row averages. -/
theorem tangentPart_eq {n : Nat} {K : Mat n} (hK : IsSkew K) (i j : Fin n) :
    tangentPart K i j = K i j - (rowSum K i / n - rowSum K j / n) := by
  have h1 : ∀ i j, mul proj K i j = K i j + rowSum K j * (1 / (n : Rat)) := fun i j => by
    rw [proj_mul, colSum_skew hK]; grind
  have h2 : rowSum (mul proj K) i = rowSum K i := by
    have : rowSum (mul proj K) i = sum fun j => K i j + rowSum K j * (1 / (n : Rat)) :=
      sum_congr fun j => h1 i j
    rw [this, sum_add, sum_mul_right, sum_rowSum_skew hK]
    show rowSum K i + 0 * (1 / (n : Rat)) = rowSum K i
    grind
  unfold tangentPart
  rw [mul_proj, h2, h1]; grind

theorem tangentPart_skew {n : Nat} {K : Mat n} (hK : IsSkew K) : IsSkew (tangentPart K) :=
  fun i j => by rw [tangentPart_eq hK, tangentPart_eq hK, hK i j]; grind

theorem rowSum_tangentPart {n : Nat} {K : Mat n} (hK : IsSkew K) (i : Fin n) :
    rowSum (tangentPart K) i = 0 := by
  have hn : (n : Rat) ≠ 0 := natCast_ne_zero (by have := i.isLt; omega)
  have h : rowSum (tangentPart K) i =
      sum fun j => (K i j - rowSum K i / n) + rowSum K j * (1 / (n : Rat)) :=
    sum_congr fun j => by rw [tangentPart_eq hK]; grind
  rw [h, sum_add, sum_sub, sum_const, sum_mul_right, sum_rowSum_skew hK]
  show rowSum K i - n * (rowSum K i / n) + 0 * (1 / (n : Rat)) = 0
  grind

/-- Averaging the triangle sums over the third corner gives `P K P` back. -/
theorem sum_cycleSum {n : Nat} {K : Mat n} (hK : IsSkew K) (i j : Fin n) :
    (sum fun k => cycleSum K i j k) = n * tangentPart K i j := by
  have hn : (n : Rat) ≠ 0 := natCast_ne_zero (by have := i.isLt; omega)
  have h : (sum fun k => cycleSum K i j k) = sum fun k => (K i j + K j k) + -K i k :=
    sum_congr fun k => by unfold cycleSum; rw [hK k i]
  rw [h, sum_add, sum_add, sum_const, sum_neg, tangentPart_eq hK]
  show n * K i j + rowSum K j + -rowSum K i = _
  grind

/-! ## The energy identity -/

theorem frob_expand {n : Nat} {K : Mat n} (hK : IsSkew K) :
    n * frob (tangentPart K) (tangentPart K) =
      n * frob K K - 2 * sum (fun i => rowSum K i * rowSum K i) := by
  by_cases h0 : n = 0
  · subst h0; simp only [frob, sum]; grind
  have hn := natCast_ne_zero h0
  have hr := sum_rowSum_skew hK
  have hin : ∀ i, (sum fun j => tangentPart K i j * tangentPart K i j) =
      (sum fun j => K i j * K i j) + (2 / n) * (sum fun j => K i j * rowSum K j)
        - (1 / (n : Rat)) * (rowSum K i * rowSum K i)
        + (1 / (n : Rat) ^ 2) * sum (fun j => rowSum K j * rowSum K j) := fun i => by
    have e : ∀ j, tangentPart K i j * tangentPart K i j =
        K i j * K i j + (2 / n) * (K i j * rowSum K j) + (-(2 / n) * rowSum K i) * K i j
          + (1 / (n : Rat) ^ 2) * (rowSum K i * rowSum K i)
          + (-(2 / (n : Rat) ^ 2) * rowSum K i) * rowSum K j
          + (1 / (n : Rat) ^ 2) * (rowSum K j * rowSum K j) := fun j => by
      rw [tangentPart_eq hK]; grind
    rw [sum_congr e]
    simp only [sum_add, sum_mul_left, sum_const]
    have : sum (fun j => K i j) = rowSum K i := rfl
    rw [this, hr]; grind
  have hc : (sum fun i => sum fun j => K i j * rowSum K j) =
      -sum (fun i => rowSum K i * rowSum K i) := by
    rw [sum_comm, ← sum_neg]
    exact sum_congr fun j => by rw [sum_mul_right, colSum_skew hK]; grind
  unfold frob
  rw [sum_congr hin]
  simp only [sum_add, sum_sub, sum_mul_left, sum_const]
  rw [hc]; grind

theorem tripleEnergy_expand {n : Nat} {K : Mat n} (hK : IsSkew K) :
    tripleEnergy (cycleSum K) =
      3 * n * frob K K - 6 * sum (fun i => rowSum K i * rowSum K i) := by
  have sq : (sum fun i => sum fun j => sum fun _ : Fin n => K i j * K i j) = n * frob K K := by
    unfold frob; rw [← sum_mul_left]
    exact sum_congr fun i => by
      rw [← sum_mul_left]; exact sum_congr fun j => sum_const _
  have cr : (sum fun i => sum fun j => sum fun k => K i j * K j k) =
      -sum (fun i => rowSum K i * rowSum K i) := by
    have : ∀ i j, (sum fun k => K i j * K j k) = K i j * rowSum K j := fun i j => sum_mul_left _ _
    rw [sum_congr fun i => sum_congr fun j => this i j, sum_comm, ← sum_neg]
    exact sum_congr fun j => by rw [sum_mul_right, colSum_skew hK]; grind
  have e : ∀ i j k, cycleSum K i j k ^ 2 =
      K i j * K i j + K j k * K j k + K k i * K k i
        + 2 * (K i j * K j k) + 2 * (K j k * K k i) + 2 * (K k i * K i j) := fun i j k => by
    unfold cycleSum; grind
  unfold tripleEnergy
  rw [sum_congr fun i => sum_congr fun j => sum_congr fun k => e i j k]
  simp only [sum_add, sum_mul_left (2 : Rat)]
  have s1 := sum_rotate fun i j k => K i j * K i j
  have s2 := sum_rotate fun i j k => K j k * K j k
  have c1 := sum_rotate fun i j k => K i j * K j k
  have c2 := sum_rotate fun i j k => K j k * K k i
  rw [s2, s1, c2, c1, sq, cr]; grind

/-- **Exact energy identity, triangle sums.** For every skew matrix of every size. -/
theorem parseval {n : Nat} {K : Mat n} (hK : IsSkew K) :
    tripleEnergy (cycleSum K) = 3 * n * frob (tangentPart K) (tangentPart K) := by
  have h1 := frob_expand hK
  have h2 := tripleEnergy_expand hK
  rw [h2]; grind

theorem curl_skew {n : Nat} {K : Mat n} (hK : IsSkew K) (i j k : Fin n) :
    curl K i j k = 2 * cycleSum K i j k := by
  unfold curl cycleSum; rw [hK j i, hK k j, hK i k]; grind

/-- **Exact energy identity, antisymmetrized triangle sums.** The constant is `12 n`. -/
theorem parseval_curl {n : Nat} {K : Mat n} (hK : IsSkew K) :
    tripleEnergy (curl K) = 12 * n * frob (tangentPart K) (tangentPart K) := by
  have e : ∀ i j k, curl K i j k ^ 2 = 4 * cycleSum K i j k ^ 2 := fun i j k => by
    rw [curl_skew hK]; grind
  have h := parseval hK
  unfold tripleEnergy at *
  rw [sum_congr fun i => sum_congr fun j => sum_congr fun k => e i j k]
  simp only [sum_mul_left]
  rw [h]; grind

/-- The difference `A - Aᵀ`. -/
def antisymm {n : Nat} (A : Mat n) : Mat n := fun i j => A i j - A j i

theorem antisymm_skew {n : Nat} (A : Mat n) : IsSkew (antisymm A) := fun i j => by
  unfold antisymm; grind

/-- **The identity for an arbitrary matrix**, with `A - Aᵀ` not halved. -/
theorem parseval_general {n : Nat} (A : Mat n) :
    tripleEnergy (curl A) =
      3 * n * frob (tangentPart (antisymm A)) (tangentPart (antisymm A)) :=
  parseval (antisymm_skew A)

/-- The skew half `(A - Aᵀ) / 2`. -/
def skewHalf {n : Nat} (A : Mat n) : Mat n := fun i j => (A i j - A j i) / 2

theorem skewHalf_skew {n : Nat} (A : Mat n) : IsSkew (skewHalf A) := fun i j => by
  unfold skewHalf; grind

theorem curl_skewHalf {n : Nat} (A : Mat n) (i j k : Fin n) :
    curl (skewHalf A) i j k = curl A i j k := by
  unfold curl skewHalf; grind

/-- **The identity for an arbitrary matrix**, with the skew half. The constant is `12 n`. -/
theorem parseval_general_half {n : Nat} (A : Mat n) :
    tripleEnergy (curl A) =
      12 * n * frob (tangentPart (skewHalf A)) (tangentPart (skewHalf A)) := by
  rw [← parseval_curl (skewHalf_skew A)]
  unfold tripleEnergy
  exact sum_congr fun i => sum_congr fun j => sum_congr fun k => by rw [curl_skewHalf]

end HodgeParseval
