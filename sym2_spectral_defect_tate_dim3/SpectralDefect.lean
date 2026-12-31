/-
The sharp second-moment spectral-defect bound.

An operator on an `n`-dimensional space has eigenvalues `λ₁, …, λ_s` together
with `k` further zeros (`n = s + k`). For a reference scalar `c` put

    F = (Σλ - nc)² + 2Σ(λ - c)²,

the second moment of `gᵀ(Λ - c)g` for a standard Gaussian `g`. Then

    (s + 2)·F ≥ 2kc²(n + 2),    i.e.  F ≥ 2kc²(n + 2)/(n - k + 2),

with equality when every retained eigenvalue equals `c(n + 2)/(s + 2)`. The
proof is the exact sum-of-squares identity `defect_identity`. Everything is over
`ℤ`; the bound is homogeneous of degree two in `(λ, c)`, so rational data reduce
to it after clearing a common denominator.
-/

namespace SpectralDefect

/-- Sum of a list. -/
def S : List Int → Int
  | [] => 0
  | x :: xs => x + S xs

/-- Sum of squares of a list. -/
def Y : List Int → Int
  | [] => 0
  | x :: xs => x * x + Y xs

/-- `Σ (αx + β)²`. -/
def affSq (α β : Int) : List Int → Int
  | [] => 0
  | x :: xs => (α * x + β) * (α * x + β) + affSq α β xs

/-- Shift every eigenvalue by `-c`. -/
def shift (c : Int) (l : List Int) : List Int := l.map (fun x => x - c)

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    simpa [Int.neg_mul_neg] using this

theorem affSq_eq (α β : Int) (l : List Int) :
    affSq α β l = α * α * Y l + 2 * α * β * S l + (l.length : Int) * (β * β) := by
  induction l with
  | nil => simp [affSq, Y, S]
  | cons x xs ih => simp only [affSq, Y, S, List.length_cons, ih]; grind

theorem affSq_nonneg (α β : Int) (l : List Int) : 0 ≤ affSq α β l := by
  induction l with
  | nil => simp [affSq]
  | cons x xs ih =>
    simp only [affSq]
    have := sq_nonneg (α * x + β)
    omega

/-- Cauchy–Schwarz: `s·Σx² ≥ (Σx)²`. -/
theorem cauchy_schwarz (l : List Int) : S l * S l ≤ (l.length : Int) * Y l := by
  induction l with
  | nil => simp [S, Y]
  | cons x xs ih =>
    have h := affSq_nonneg 1 (-x) xs
    rw [affSq_eq] at h
    simp only [S, Y, List.length_cons]
    have : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [this]
    grind

theorem S_shift (c : Int) (l : List Int) :
    S (shift c l) = S l - (l.length : Int) * c := by
  induction l with
  | nil => simp [shift, S]
  | cons x xs ih =>
    simp only [shift, List.map_cons, S, List.length_cons] at ih ⊢
    rw [ih]; grind

theorem length_shift (c : Int) (l : List Int) : (shift c l).length = l.length := by
  simp [shift]

/-- The second-moment functional of the retained eigenvalues `l` and `k` zeros. -/
def F (l : List Int) (k : Nat) (c : Int) : Int :=
  (S l - ((l.length : Int) + k) * c) * (S l - ((l.length : Int) + k) * c)
    + 2 * (Y (shift c l) + k * (c * c))

/-- Exact sum-of-squares identity, with `x = λ - c` and `A = Σx - kc`:
`(s + 2)F - 2kc²(n + 2) = Σ(2x + A)² + 2(s·Σx² - (Σx)²)`. -/
theorem defect_identity (l : List Int) (k : Nat) (c : Int) :
    ((l.length : Int) + 2) * F l k c - 2 * k * (c * c) * ((l.length : Int) + k + 2) =
      affSq 2 (S (shift c l) - k * c) (shift c l)
        + 2 * ((l.length : Int) * Y (shift c l) - S (shift c l) * S (shift c l)) := by
  rw [affSq_eq, length_shift]
  have hs := S_shift c l
  simp only [F]
  generalize S (shift c l) = X at hs ⊢
  generalize Y (shift c l) = Yv
  rw [hs]
  grind

/-- The sharp bound `(s + 2)F ≥ 2kc²(n + 2)`. -/
theorem defect_bound (l : List Int) (k : Nat) (c : Int) :
    2 * k * (c * c) * ((l.length : Int) + k + 2) ≤ ((l.length : Int) + 2) * F l k c := by
  have e := defect_identity l k c
  have h1 := affSq_nonneg 2 (S (shift c l) - k * c) (shift c l)
  have h2 := cauchy_schwarz (shift c l)
  rw [length_shift] at h2
  omega

theorem S_replicate (n : Nat) (e : Int) : S (List.replicate n e) = n * e := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [List.replicate_succ, S, ih]; grind

theorem Y_replicate (n : Nat) (e : Int) : Y (List.replicate n e) = n * (e * e) := by
  induction n with
  | zero => simp [Y]
  | succ n ih => simp only [List.replicate_succ, Y, ih]; grind

theorem shift_replicate (n : Nat) (e c : Int) :
    shift c (List.replicate n e) = List.replicate n (e - c) := by
  simp [shift, List.map_replicate]

/-- Equality: if all `s` retained eigenvalues equal `λ₀` with `(s + 2)λ₀ = (n + 2)c`,
then `(s + 2)F = 2kc²(n + 2)`. -/
theorem defect_equality (s k : Nat) (c l0 : Int)
    (h : ((s : Int) + 2) * l0 = ((s : Int) + k + 2) * c) :
    ((s : Int) + 2) * F (List.replicate s l0) k c =
      2 * k * (c * c) * ((s : Int) + k + 2) := by
  have e := defect_identity (List.replicate s l0) k c
  rw [shift_replicate, affSq_eq, S_replicate, Y_replicate, List.length_replicate] at e
  have he : ((s : Int) + 2) * (l0 - c) = (k : Int) * c := by grind
  generalize l0 - c = x at he e
  -- `A = sx - kc = -2x`
  simp only [List.length_replicate] at e
  have hA : (s : Int) * x - k * c = -2 * x := by grind
  rw [hA] at e
  grind

/-- Defect constants as `(n - k + 2)·B = 2kc²(n + 2)` (numerator, denominator).
Symmetric box cap `c = 3` on `[-1, 3]` in dimension `3`: `B = 45/2`; variance-matched
`c = 1`: `5/2`; the binary box `[-2, 2]` in dimension `2`: `32/3`, matched `8/3`.
The two box constants differ by the factor `(45/2)/(32/3) = 135/64`, and at equal
variance the symmetric cap costs the factor `c² = 9`. -/
def defectNum (k c n : Int) : Int := 2 * k * (c * c) * (n + 2)
def defectDen (k n : Int) : Int := n - k + 2

theorem defect_constants :
    (defectNum 1 3 3, defectDen 1 3) = (90, 4) ∧
    (defectNum 1 2 2, defectDen 1 2) = (32, 3) ∧
    defectNum 1 3 3 = 9 * defectNum 1 1 3 ∧
    (defectNum 1 3 3 * defectDen 1 2) * 64 = (defectNum 1 2 2 * defectDen 1 3) * 135 := by
  decide

/-- The coefficient of `c²` for `n = 2, 3`: `8/3, 8` and `5/2, 20/3, 15`. -/
theorem defect_table :
    (defectNum 1 1 2, defectDen 1 2) = (8, 3) ∧ (defectNum 2 1 2, defectDen 2 2) = (16, 2) ∧
    (defectNum 1 1 3, defectDen 1 3) = (10, 4) ∧ (defectNum 2 1 3, defectDen 2 3) = (20, 3) ∧
    (defectNum 3 1 3, defectDen 3 3) = (30, 2) := by
  decide

end SpectralDefect
