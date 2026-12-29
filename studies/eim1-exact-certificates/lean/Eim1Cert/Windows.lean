import Eim1Cert.Basic
/-!
# How many places to write at once

Costs of writing a sparse picture in windows of `m` places. All statements are cleared of fractions.
-/
namespace Eim1.Windows
open Eim1

/-! ### Silence that clumps

A voice sounds with chance `P/N`. With chance `b/N` it repeats its last place, and otherwise it
draws afresh. -/

/-- Chance of `y` after `x`, times `N^2`. -/
def turn (N P b : Int) (x y : Bool) : Int :=
  (if x = y then b * N else 0) + (N - b) * (if y then P else N - P)
def start (N P : Int) (x : Bool) : Int := if x then P else N - P
/-- Chance of a whole row of places after `x`, times `N^(2 length)`. -/
def rowFrom (N P b : Int) : Bool → List Bool → Int
  | _, [] => 1
  | x, y :: l => turn N P b x y * rowFrom N P b y l
def silent : Nat → List Bool
  | 0 => []
  | m + 1 => false :: silent m

/-- The share of sounding places does not change with time. -/
theorem steady (N P b : Int) : start N P false * turn N P b false true + start N P true * turn N P b true true =
    N * N * start N P true ∧ turn N P b false false + turn N P b false true = N * N := by
  unfold start turn
  simp only [↓reduceIte, Bool.false_eq_true]
  exact ⟨by ring_int [N, P, b], by ring_int [N, P, b]⟩

/-- **A voice is silent for `m + 1` places with chance `s r^m`,** where `s = 1 - p` and
`r = 1 - p (1 - β)`. -/
theorem silence (N P b : Int) (m : Nat) : start N P false * rowFrom N P b false (silent m) =
    (N - P) * (N * N - P * (N - b)) ^ m := by
  have h : ∀ m, rowFrom N P b false (silent m) = (N * N - P * (N - b)) ^ m := by
    intro m
    induction m with
    | zero => exact (Int.pow_zero _).symm
    | succ m ih =>
      show turn N P b false false * rowFrom N P b false (silent m) = _
      rw [ih, Int.pow_succ]
      unfold turn; simp only [↓reduceIte, Bool.false_eq_true]
      generalize (N * N - P * (N - b)) ^ m = x
      ring_int [N, P, b, x]
  rw [h]; rfl

/-! ### The first code: a flag, then the raw places

The cost for `m` places is `A/m + m B` plus a constant. -/

/-- **Doubling pays exactly while `A/B > 2 m^2`.** -/
theorem doubling (A B m : Int) : A + 4 * (m * m) * B < 2 * A + 2 * (m * m) * B ↔ 2 * (m * m) * B < A := by
  constructor
  · intro h; lin_int [A, B, m] [] [h]
  · intro h; lin_int [A, B, m] [] [h]
/-- One place more pays exactly while `A/B > m (m+1)`. The costs are multiplied by `m (m+1)`. -/
theorem one_more (A B m : Int) :
    m * A + (m * (m + 1)) * ((m + 1) * B) < (m + 1) * A + (m * (m + 1)) * (m * B) ↔ m * (m + 1) * B < A := by
  constructor
  · intro h; lin_int [A, B, m] [] [h]
  · intro h; lin_int [A, B, m] [] [h]
/-- With voices in step, the switch from `m` to `2m` comes at the clumping
`β > (2m^2 - 1/(Cp)) / (2m^2 + 1)`. Here `β = b/M` and `p = P/N`. -/
theorem clump_switch (C P N M b m : Int) :
    2 * (m * m) * (C * P * (M - b)) < N * M + C * P * b ↔ 2 * (m * m) * (C * P * M) - N * M < C * P * b * (2 * (m * m) + 1) := by
  constructor
  · intro h; lin_int [C, P, N, M, b, m] [] [h]
  · intro h; lin_int [C, P, N, M, b, m] [] [h]

/-! ### The single dip

When whole lines are never empty the two-level code costs `c/m + 1 - s r^(m-1)` a place. Up to a
factor and a constant that is `(e/C)/m - r^m`, where `r = a/d < 1` and `e/C = c r/s` may be any
positive fraction. -/

/-- `C (1-r) m (m+1) r^m`, times `d^(m+1)`. -/
def pull (C a d m : Nat) : Nat := C * (d - a) * (m * (m + 1)) * a ^ m

/-- One place more costs more exactly when `C (1-r) m (m+1) r^m > e`. -/
theorem rises_iff (C e a d m : Nat) (had : a ≤ d) :
    (((m + 1) * (e * d ^ (m + 1)) + (m * (m + 1)) * C * (d * d ^ m - d * a ^ m) : Nat) : Int) <
      ((m * (e * d ^ (m + 1)) + (m * (m + 1)) * C * (d * d ^ m - a * a ^ m) : Nat) : Int) ↔ e * d ^ (m + 1) < pull C a d m := by
  have h1 : a ^ m ≤ d ^ m := Nat.pow_le_pow_left had m
  have h2 : d * a ^ m ≤ d * d ^ m := Nat.mul_le_mul_left d h1
  have h3 : a * a ^ m ≤ d * d ^ m := Nat.mul_le_mul had h1
  unfold pull
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul (m * (m + 1) * C), Int.natCast_mul (m * (m + 1) * C),
    Int.ofNat_sub h2, Int.ofNat_sub h3]
  generalize e * d ^ (m + 1) = z
  constructor
  · intro h
    apply Int.ofNat_lt.mp
    rw [Int.natCast_mul, Int.natCast_mul (C * (d - a)), Int.natCast_mul C, Int.ofNat_sub had]
    generalize a ^ m = x at *; generalize d ^ m = y at *
    lin_int [] [C, a, d, m, x, y, z] [h]
  · intro h
    have h := Int.ofNat_lt.mpr h
    rw [Int.natCast_mul, Int.natCast_mul (C * (d - a)), Int.natCast_mul C, Int.ofNat_sub had] at h
    generalize a ^ m = x at *; generalize d ^ m = y at *
    lin_int [] [C, a, d, m, x, y, z] [h]

/-- Once the pull stops growing it never grows again. -/
theorem pull_turns {a d m : Nat} (had : a ≤ d) (h : a * (m + 2) ≤ d * m) : a * (m + 3) ≤ d * (m + 1) := by
  lin_int [] [a, d, m] [had, h]

theorem pull_step (C a d m : Nat) : (m + 1) * pull C a d (m + 1) * (d * m) = (m + 1) * (pull C a d m * d) * (a * (m + 2)) := by
  unfold pull; rw [Nat.pow_succ]
  generalize a ^ m = x; generalize d - a = e
  lin_int [] [C, a, d, m, x, e] []

/-- Where the pull has turned, it stays at or below the level it had: `h(m+1) ≤ h(m)` in lowest terms. -/
theorem pull_falls {C a d m : Nat} (hd : 0 < d) (hm : 0 < m) (h : a * (m + 2) ≤ d * m) :
    pull C a d (m + 1) ≤ pull C a d m * d := by
  have s := pull_step C a d m
  have k := Nat.mul_le_mul_left ((m + 1) * (pull C a d m * d)) h
  rw [← s, Nat.mul_right_comm, Nat.mul_right_comm (m + 1) (pull C a d m * d)] at k
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos m) (Nat.mul_pos hd hm))
  rw [Nat.mul_right_comm, Nat.mul_right_comm (m + 1) (d * m) (pull C a d m * d)]
  rw [Nat.mul_right_comm, Nat.mul_right_comm (m + 1) (pull C a d m * d)]; exact k
theorem pull_rises {C a d m : Nat} (hd : 0 < d) (hm : 0 < m) (h : d * m ≤ a * (m + 2)) :
    pull C a d m * d ≤ pull C a d (m + 1) := by
  have s := pull_step C a d m
  have k := Nat.mul_le_mul_left ((m + 1) * (pull C a d m * d)) h
  rw [← s] at k
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos m) (Nat.mul_pos hd hm))
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans k (Nat.le_of_eq ?_))
  · exact Nat.mul_right_comm _ _ _
  · exact Nat.mul_right_comm _ _ _

/-- The cost rises from `m` to `m + 1`. -/
def Rises (C e a d m : Nat) : Prop := e * d ^ (m + 1) < pull C a d m

theorem not_rises_up {C e a d : Nat} (hd : 0 < d) (had : a ≤ d) {j : Nat} (hj : 0 < j) (t : a * (j + 2) ≤ d * j)
    (n : ¬ Rises C e a d j) : ∀ k, a * (j + k + 2) ≤ d * (j + k) ∧ ¬ Rises C e a d (j + k)
  | 0 => ⟨t, n⟩
  | k + 1 => by
    have ⟨t1, n1⟩ := not_rises_up hd had hj t n k
    refine ⟨pull_turns had t1, fun r => n1 ?_⟩
    have f := pull_falls (C := C) hd (Nat.lt_of_lt_of_le hj (Nat.le_add_right j k)) t1
    unfold Rises at *
    apply Nat.lt_of_not_le; intro b
    have := Nat.mul_le_mul_right d b
    rw [Nat.mul_assoc, ← Nat.pow_succ] at this
    exact absurd (Nat.lt_of_lt_of_le r (Nat.le_trans f this)) (Nat.lt_irrefl _)

theorem rises_down {C e a d : Nat} (hd : 0 < d) (had : a ≤ d) {i : Nat} (hi : 0 < i) :
    ∀ k, d * (i + k) ≤ a * (i + k + 2) → Rises C e a d i → Rises C e a d (i + k)
  | 0, _, r => r
  | k + 1, t, r => by
    have t' : d * (i + k) ≤ a * (i + k + 2) := by
      apply Nat.le_of_not_lt; intro q
      have := pull_turns had (Nat.le_of_lt q)
      have q : a * (i + k + 2) < d * (i + k) := q
      have w : d * (i + (k + 1)) = a * (i + (k + 1) + 2) := Nat.le_antisymm t this
      lin_int [] [a, d, i, k] [q, w, had]
    have r1 := rises_down hd had hi k t' r
    have f := pull_rises (C := C) hd (Nat.lt_of_lt_of_le hi (Nat.le_add_right i k)) t'
    unfold Rises at *
    have := Nat.mul_lt_mul_of_pos_right r1 hd
    rw [Nat.mul_assoc, ← Nat.pow_succ] at this
    exact Nat.lt_of_lt_of_le this f

/-- **There is one dip.** The lengths at which the cost rises form an unbroken run. So the cost
falls, rises, and falls again towards the cost of plain sending. -/
theorem single_dip {C e a d i j k : Nat} (hd : 0 < d) (had : a ≤ d) (hi : 0 < i) (hij : i ≤ j) (hjk : j ≤ k)
    (h1 : Rises C e a d i) (h2 : Rises C e a d k) : Rises C e a d j := by
  cases Nat.le_total (a * (j + 2)) (d * j) with
  | inl t =>
    cases Nat.lt_or_ge (e * d ^ (j + 1)) (pull C a d j) with
    | inl r => exact r
    | inr r =>
      obtain ⟨x, q⟩ := Nat.exists_eq_add_of_le hjk
      subst q
      exact absurd h2 (not_rises_up hd had (Nat.lt_of_lt_of_le hi hij) t (Nat.not_lt.mpr r) x).2
  | inr t =>
    obtain ⟨x, q⟩ := Nat.exists_eq_add_of_le hij
    subst q; exact rises_down hd had hi x t h1

/-! ### The second code: the number of dots, then their places -/

def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => bin n k + bin n (k + 1)
/-- One row of Pascal's triangle, as a list. -/
def nextRow : Nat → List Nat → List Nat
  | a, [] => [a]
  | a, b :: l => (a + b) :: nextRow b l
def pascal : Nat → List Nat
  | 0 => [1]
  | n + 1 => match pascal n with
    | [] => []
    | a :: l => a :: nextRow a l
/-- `⌈log2 n⌉`. -/
def clog (n : Nat) : Nat := go n 0 1
where go : Nat → Nat → Nat → Nat
  | 0, k, _ => k
  | f + 1, k, p => bif Nat.ble n p then k else go f (k + 1) (2 * p)

/-- Sum over the row of `C(m,w) h^w t^(m-w) (⌈log m⌉ + ⌈log C(m,w)⌉)`, for `w ≥ 1`. -/
def payload (m h t : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: l, w => (bif Nat.beq w 0 then 0 else c * h ^ w * t ^ (m - w) * (clog m + clog c)) + payload m h t l (w + 1)

/-- The cost for `m` places times `20 m d^m`, for twenty voices. Dots come with chance `h/d`, and
`e` voices are independent of one another (1 or 20). -/
def cost (h d e m : Nat) : Nat × Nat :=
  (d ^ (e * m) + 20 * d ^ (e * m) - 20 * (d - h) ^ (e * m) + 20 * payload m h (d - h) (pascal m) 0 * d ^ (e * m - m), 20 * m * d ^ (e * m))
/-- `f` is the cost in millionths, rounded down. -/
def Floor (c : Nat × Nat) (f : Nat) : Prop := f * c.2 ≤ 10 ^ 6 * c.1 ∧ 10 ^ 6 * c.1 < (f + 1) * c.2
instance (c f) : Decidable (Floor c f) := by unfold Floor; exact inferInstance

/-- **Twenty voices in step, `p = 6/25`.** The costs of 4, 8, 16 and 32 places. -/
theorem in_step : Floor (cost 6 25 1 4) 893718 ∧ Floor (cost 6 25 1 8) 982012 ∧ Floor (cost 6 25 1 16) 958426 ∧
    Floor (cost 6 25 1 32) 891707 := by decide +kernel
/-- One place and two places are cheaper than all of these. -/
theorem in_step_short : Floor (cost 6 25 1 1) 290000 ∧ Floor (cost 6 25 1 2) 629800 := by decide +kernel
/-- **Twenty separate voices, `p = 3/20`.** The cost dips at 4 places, rises at 8, and falls again. -/
theorem separate : Floor (cost 3 20 20 2) 790498 ∧ Floor (cost 3 20 20 4) 764624 ∧ Floor (cost 3 20 20 8) 778016 ∧
    Floor (cost 3 20 20 16) 768370 ∧ Floor (cost 3 20 20 32) 717268 ∧ Floor (cost 3 20 20 64) 674241 := by decide +kernel

/-- For rare dots the second code pays `2 log2 m` bits for each dot. Doubling then pays exactly
while `1/(C p) > 4m`: from 4 to 8 at 16, from 8 to 16 at 32, from 16 to 32 at 64. -/
theorem rare_switch (X m k : Int) : X + (2 * m) * (2 * (k + 1)) < 2 * X + (2 * m) * (2 * k) ↔ 4 * m < X := by
  constructor
  · intro h; lin_int [X, m, k] [] [h]
  · intro h; lin_int [X, m, k] [] [h]

end Eim1.Windows
