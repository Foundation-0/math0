import PolarSubspace.Polar

/-!
# Odd matrix polynomials, the polar factor, and orthogonality

`oddPoly c X = ∑ j, c[j] X (Xᵀ X)^j` for a rational coefficient list `c` and `X` of any size.

* It keeps left and right null spaces, symmetry and skew symmetry, and acts on singular values.
* If `⟨A, B⟩ = 0`, the squared cosine between `A` and the polar factor of `B` is at most
  `1 - s₁² / (r s₂)`. This is attained for every rank `r ≥ 2` and lies strictly below `1 - 1/r`.
* The weights `α / (λ + α)` obey an exact conservation law and a quarter bound.
-/

namespace PolarSubspace

open Mat

variable {m n k r : Nat}

/-! ## Odd polynomials -/

/-- Powers of a square matrix. -/
def matPow (A : Mat n n) : Nat → Mat n n
  | 0 => 1
  | j + 1 => matPow A j * A

/-- The odd power `X (Xᵀ X)^j`. -/
def oddPow (X : Mat m n) (j : Nat) : Mat m n := X * matPow (Xᵀ * X) j

/-- The odd polynomial `∑ j, c[j] X (Xᵀ X)^j`. -/
def oddPoly (c : List Rat) (X : Mat m n) : Mat m n :=
  fun a b => sum fun j : Fin c.length => c[j] * oddPow X j a b

theorem oddPow_zero (X : Mat m n) : oddPow X 0 = X := Mat.mul_one X

theorem oddPow_succ (X : Mat m n) (j : Nat) : oddPow X (j + 1) = oddPow X j * (Xᵀ * X) := by
  simp only [oddPow, matPow, Mat.mul_assoc]

theorem oddPoly_mul (c : List Rat) (X : Mat m n) (V : Mat n k) (a b) :
    (oddPoly c X * V) a b = sum fun j : Fin c.length => c[j] * (oddPow X j * V) a b := by
  simp only [mul_apply, oddPoly]
  rw [sum_congr (fun p => (sum_mul_right _ (V p b)).symm), sum_comm]
  exact sum_congr fun j => by rw [← sum_mul_left]; exact sum_congr fun p => by grind

theorem mul_oddPoly (c : List Rat) (X : Mat m n) (U : Mat k m) (a b) :
    (U * oddPoly c X) a b = sum fun j : Fin c.length => c[j] * (U * oddPow X j) a b := by
  simp only [mul_apply, oddPoly]
  rw [sum_congr (fun p => (sum_mul_left (U a p) _).symm), sum_comm]
  exact sum_congr fun j => by rw [← sum_mul_left]; exact sum_congr fun p => by grind

theorem oddPow_right_null (X : Mat m n) (V : Mat n k) (h : X * V = 0) :
    ∀ j, oddPow X j * V = 0
  | 0 => by rw [oddPow_zero, h]
  | j + 1 => by rw [oddPow_succ, Mat.mul_assoc, Mat.mul_assoc, h, Mat.mul_zero, Mat.mul_zero]

/-- If `X V = 0` then `p(X) V = 0`. -/
theorem oddPoly_right_null (c : List Rat) (X : Mat m n) (V : Mat n k) (h : X * V = 0) :
    oddPoly c X * V = 0 := by
  apply ext; intro a b
  rw [oddPoly_mul]
  exact (sum_congr fun j => by rw [oddPow_right_null X V h]; simp).trans sum_zero

/-- If `Uᵀ X = 0` then `Uᵀ p(X) = 0`. -/
theorem oddPoly_left_null (c : List Rat) (X : Mat m n) (U : Mat m k) (h : Uᵀ * X = 0) :
    Uᵀ * oddPoly c X = 0 := by
  apply ext; intro a b
  rw [mul_oddPoly]
  exact (sum_congr fun j => by
    rw [oddPow, ← Mat.mul_assoc, h, Mat.zero_mul]; simp).trans sum_zero

theorem matPow_comm (A : Mat n n) : ∀ j, A * matPow A j = matPow A j * A
  | 0 => by simp [matPow]
  | j + 1 => by simp only [matPow]; rw [← Mat.mul_assoc, matPow_comm A j]

theorem tr_matPow (A : Mat n n) (h : Aᵀ = A) : ∀ j, (matPow A j)ᵀ = matPow A j
  | 0 => tr_one
  | j + 1 => by simp only [matPow]; rw [tr_mul, tr_matPow A h j, h, matPow_comm]

theorem mul_matPow_comm {A X : Mat n n} (h : X * A = A * X) : ∀ j, X * matPow A j = matPow A j * X
  | 0 => by simp [matPow]
  | j + 1 => by
      simp only [matPow]
      rw [← Mat.mul_assoc, mul_matPow_comm h j, Mat.mul_assoc, h, Mat.mul_assoc]

theorem tr_gram (X : Mat m n) : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [tr_mul, tr_tr]

theorem tr_oddPow_sym {X : Mat n n} (h : Xᵀ = X) (j : Nat) : (oddPow X j)ᵀ = oddPow X j := by
  have hc : X * (Xᵀ * X) = Xᵀ * X * X := by rw [h, Mat.mul_assoc]
  rw [oddPow, tr_mul, tr_matPow _ (tr_gram X), h, mul_matPow_comm]
  rw [h] at hc; exact hc

theorem tr_oddPow_skew {X : Mat n n} (h : Xᵀ = -X) (j : Nat) :
    (oddPow X j)ᵀ = -oddPow X j := by
  have hc : X * (Xᵀ * X) = Xᵀ * X * X := by rw [h, Mat.neg_mul, Mat.mul_neg, Mat.neg_mul, Mat.mul_assoc]
  rw [oddPow, tr_mul, tr_matPow _ (tr_gram X), mul_matPow_comm hc, h, Mat.mul_neg]

/-- An odd polynomial of a symmetric matrix is symmetric. -/
theorem oddPoly_symmetric (c : List Rat) (X : Mat n n) (h : Xᵀ = X) :
    (oddPoly c X)ᵀ = oddPoly c X := by
  apply ext; intro a b
  exact sum_congr fun j => by
    rw [show oddPow X j b a = oddPow X j a b from congrFun (congrFun (tr_oddPow_sym h j) a) b]

/-- An odd polynomial of a skew-symmetric matrix is skew-symmetric. -/
theorem oddPoly_skew (c : List Rat) (X : Mat n n) (h : Xᵀ = -X) :
    (oddPoly c X)ᵀ = -oddPoly c X := by
  apply ext; intro a b
  have : ∀ j : Nat, oddPow X j b a = -oddPow X j a b := fun j =>
    congrFun (congrFun (tr_oddPow_skew h j) a) b
  simp only [tr_apply, neg_apply, oddPoly]
  rw [← sum_neg]
  exact sum_congr fun j => by rw [this]; grind

/-- Apply a list of odd polynomials one after another. -/
def oddIter (cs : List (List Rat)) (X : Mat m n) : Mat m n := cs.foldl (fun Y c => oddPoly c Y) X

theorem oddIter_right_null : ∀ (cs : List (List Rat)) (X : Mat m n) (V : Mat n k), X * V = 0 →
    oddIter cs X * V = 0
  | [], _, _, h => h
  | c :: cs, X, V, h => oddIter_right_null cs (oddPoly c X) V (oddPoly_right_null c X V h)

theorem oddIter_left_null : ∀ (cs : List (List Rat)) (X : Mat m n) (U : Mat m k), Uᵀ * X = 0 →
    Uᵀ * oddIter cs X = 0
  | [], _, _, h => h
  | c :: cs, X, U, h => oddIter_left_null cs (oddPoly c X) U (oddPoly_left_null c X U h)

theorem oddIter_symmetric : ∀ (cs : List (List Rat)) (X : Mat n n), Xᵀ = X →
    (oddIter cs X)ᵀ = oddIter cs X
  | [], _, h => h
  | c :: cs, X, h => oddIter_symmetric cs (oddPoly c X) (oddPoly_symmetric c X h)

theorem oddIter_skew : ∀ (cs : List (List Rat)) (X : Mat n n), Xᵀ = -X →
    (oddIter cs X)ᵀ = -oddIter cs X
  | [], _, h => h
  | c :: cs, X, h => oddIter_skew cs (oddPoly c X) (oddPoly_skew c X h)

/-- The scalar odd polynomial `∑ j, c[j] x^(2j+1)`. -/
def oddScalar (c : List Rat) (x : Rat) : Rat :=
  sum fun j : Fin c.length => c[j] * x ^ (2 * j.val + 1)

theorem oddPow_svd {U : Mat m r} {V : Mat n r} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ : Fin r → Rat) : ∀ j : Nat,
    oddPow (U * diag σ * Vᵀ) j = U * diag (fun i => σ i ^ (2 * j + 1)) * Vᵀ
  | 0 => by
      rw [oddPow_zero]
      have : (fun i => σ i ^ (2 * 0 + 1)) = σ := by funext i; grind
      rw [this]
  | j + 1 => by
      rw [oddPow_succ, oddPow_svd hU hV σ j]
      have g : (U * diag σ * Vᵀ)ᵀ * (U * diag σ * Vᵀ) = V * diag (fun i => σ i * σ i) * Vᵀ := by
        rw [tr_mul, tr_mul, tr_tr, tr_diag, Mat.mul_assoc V, Mat.mul_assoc V, Mat.mul_assoc U,
          Mat.mul_assoc (diag σ), ← Mat.mul_assoc Uᵀ, hU, Mat.one_mul, ← Mat.mul_assoc (diag σ),
          diag_mul_diag]
      rw [g, Mat.mul_assoc (U * _), Mat.mul_assoc V, ← Mat.mul_assoc Vᵀ, hV, Mat.one_mul,
        ← Mat.mul_assoc, Mat.mul_assoc U, diag_mul_diag]
      have : (fun i => σ i ^ (2 * j + 1) * (σ i * σ i)) = fun i => σ i ^ (2 * (j + 1) + 1) := by
        funext i
        rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]; grind
      rw [this]

/-- An odd polynomial acts on the singular values and keeps the singular directions. -/
theorem oddPoly_svd (c : List Rat) {U : Mat m r} {V : Mat n r} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (σ : Fin r → Rat) :
    oddPoly c (U * diag σ * Vᵀ) = U * diag (fun i => oddScalar c (σ i)) * Vᵀ := by
  apply ext; intro a b
  have e : ∀ d : Fin r → Rat, (U * diag d * Vᵀ) a b = sum fun p => d p * (U a p * V b p) := by
    intro d; rw [mul_apply]
    exact sum_congr fun p => by rw [mul_diag]; simp only [tr_apply]; grind
  rw [e]
  simp only [oddPoly, oddScalar]
  rw [sum_congr (fun p => (sum_mul_right _ (U a p * V b p)).symm), sum_comm]
  exact sum_congr fun j => by
    rw [oddPow_svd hU hV, e, ← sum_mul_left]; exact sum_congr fun p => by grind

/-! ## How far orthogonality can fail after taking the polar factor -/

/-- `∑ σ i`. -/
def s1 (σ : Fin r → Rat) : Rat := sum σ

/-- `∑ (σ i)²`. -/
def s2 (σ : Fin r → Rat) : Rat := sum fun i => σ i * σ i

theorem s2_nonneg (σ : Fin r → Rat) : 0 ≤ s2 σ := sum_nonneg _ fun _ => sq_nonneg _

theorem sum_pos_of {f : Fin r → Rat} (hr : 1 ≤ r) (h : ∀ i, 0 < f i) : 0 < sum f := by
  have h1 := le_sum f (fun i => Rat.le_of_lt (h i)) ⟨0, hr⟩
  have h2 := h ⟨0, hr⟩
  grind

/-- For at least two positive numbers the square of the sum exceeds the sum of squares. -/
theorem s2_lt_s1_sq {σ : Fin r → Rat} (hr : 2 ≤ r) (hσ : ∀ i, 0 < σ i) :
    s2 σ < s1 σ * s1 σ := by
  match r, hr, σ, hσ with
  | q + 2, _, σ, hσ =>
    have step : ∀ {q : Nat} (τ : Fin q → Rat), (∀ i, 0 < τ i) → s2 τ ≤ s1 τ * s1 τ := by
      intro q
      induction q with
      | zero => intro τ _; simp only [s1, s2, sum]; grind
      | succ q ih =>
        intro τ h
        have h1 := ih (fun i => τ i.succ) (fun i => h i.succ)
        have h2 : 0 ≤ s1 fun i => τ i.succ := sum_nonneg _ fun i => Rat.le_of_lt (h i.succ)
        have h3 := Rat.mul_nonneg (Rat.le_of_lt (h 0)) h2
        simp only [s1, s2, sum] at *; grind
    have h1 := step (fun i => σ i.succ) (fun i => hσ i.succ)
    have h2 : 0 < s1 fun i => σ i.succ := sum_pos_of (by omega) (fun i => hσ i.succ)
    have h3 := Rat.mul_pos (hσ 0) h2
    simp only [s1, s2, sum] at *; grind

/-- Lagrange form of the constrained Cauchy-Schwarz inequality. If `⟨a, σ⟩ = 0` then
`(∑ a)² s₂ ≤ |a|² (r s₂ - s₁²)`. -/
theorem vector_leak_bound (σ a : Fin r → Rat) (h : (sum fun i => a i * σ i) = 0) :
    s1 a * s1 a * s2 σ ≤ s2 a * ((r : Rat) * s2 σ - s1 σ * s1 σ) := by
  -- the squared length of `s₂ |b|² a - (∑ a) s₂ b`, with `b = s₂ 1 - s₁ σ` orthogonal to `σ`
  have hb : ∀ x y z : Rat, (sum fun i => (x * a i + y + z * σ i) * (x * a i + y + z * σ i)) =
      x * x * s2 a + y * y * r + z * z * s2 σ + 2 * x * y * s1 a + 2 * y * z * s1 σ := by
    intro x y z
    have e : ∀ i, (x * a i + y + z * σ i) * (x * a i + y + z * σ i) =
        x * x * (a i * a i) + ((r : Rat) * 0 + y * y) + z * z * (σ i * σ i) + 2 * x * y * a i +
          2 * y * z * σ i + 2 * x * z * (a i * σ i) := fun i => by grind
    rw [sum_congr e, sum_add, sum_add, sum_add, sum_add, sum_add, sum_mul_left, sum_mul_left,
      sum_mul_left, sum_mul_left, sum_mul_left, h, sum_const]
    simp only [s1, s2]; grind
  have hs := s2_nonneg σ
  by_cases h0 : s2 σ = 0
  · have hz : ∀ i, σ i = 0 := fun i =>
      eq_zero_of_sq (eq_zero_of_sum_eq_zero (fun i => sq_nonneg (σ i)) h0 i)
    have : s1 σ = 0 := (sum_congr hz).trans sum_zero
    rw [h0, this]; grind
  · have hpos : 0 < s2 σ := by grind
    -- choose `x = r s₂ - s₁²`, `y = -(∑ a) s₂`, `z = (∑ a) s₁`
    have h1 := hb ((r : Rat) * s2 σ - s1 σ * s1 σ) (-(s1 a * s2 σ)) (s1 a * s1 σ)
    have h2 : 0 ≤ sum fun i => (((r : Rat) * s2 σ - s1 σ * s1 σ) * a i + -(s1 a * s2 σ) +
        s1 a * s1 σ * σ i) * (((r : Rat) * s2 σ - s1 σ * s1 σ) * a i + -(s1 a * s2 σ) +
        s1 a * s1 σ * σ i) := sum_nonneg _ fun _ => sq_nonneg _
    rw [h1] at h2
    have hc := hb 0 (s2 σ) (-s1 σ)
    have h3 : 0 ≤ sum fun i => (0 * a i + s2 σ + -s1 σ * σ i) * (0 * a i + s2 σ + -s1 σ * σ i) :=
      sum_nonneg _ fun _ => sq_nonneg _
    rw [hc] at h3
    have hD : 0 ≤ (r : Rat) * s2 σ - s1 σ * s1 σ := by
      apply Classical.byContradiction; intro hn
      have := Rat.mul_pos hpos (show 0 < -((r : Rat) * s2 σ - s1 σ * s1 σ) by grind)
      grind
    by_cases hD0 : (r : Rat) * s2 σ - s1 σ * s1 σ = 0
    · -- all `σ i` are equal, so `∑ a = 0`
      have hzero : (sum fun i => (0 * a i + s2 σ + -s1 σ * σ i) *
          (0 * a i + s2 σ + -s1 σ * σ i)) = 0 := by rw [hc]; grind
      have hall : ∀ i, s2 σ + -s1 σ * σ i = 0 := fun i => by
        have := eq_zero_of_sq (eq_zero_of_sum_eq_zero (fun i => sq_nonneg _) hzero i); grind
      have : s2 σ * s1 a = 0 := by
        have e : (sum fun i => s2 σ * a i) = sum fun i => s1 σ * (a i * σ i) :=
          sum_congr fun i => by have := hall i; grind
        rw [sum_mul_left, sum_mul_left, h] at e; simp only [s1] at *; grind
      have : s1 a = 0 := by rcases Rat.mul_eq_zero.mp this with h | h <;> grind
      rw [this, hD0]; grind
    · have hDpos : 0 < (r : Rat) * s2 σ - s1 σ * s1 σ := by grind
      apply Classical.byContradiction; intro hn
      have := Rat.mul_pos hDpos (show 0 < s1 a * s1 a * s2 σ -
        s2 a * ((r : Rat) * s2 σ - s1 σ * s1 σ) by grind)
      grind

/-- The largest squared cosine: `1 - s₁² / (r s₂)`. -/
def leak (σ : Fin r → Rat) : Rat := 1 - s1 σ * s1 σ / ((r : Rat) * s2 σ)

/-- For `r ≥ 2` the largest squared cosine is strictly below `1 - 1/r`. -/
theorem leak_lt {σ : Fin r → Rat} (hr : 2 ≤ r) (hσ : ∀ i, 0 < σ i) : leak σ < 1 - 1 / (r : Rat) := by
  have hr0 : (0 : Rat) < r := natCast_pos (by omega)
  have hs : 0 < s2 σ := sum_pos_of (by omega) fun i => Rat.mul_pos (hσ i) (hσ i)
  have h := s2_lt_s1_sq hr hσ
  have hp := Rat.mul_pos hr0 hs
  unfold leak
  have : 1 / (r : Rat) < s1 σ * s1 σ / ((r : Rat) * s2 σ) := by
    rw [Rat.lt_div_iff hp]; grind
  grind

/-- For `r = 1` the value is `0 = 1 - 1/1`, so the strict bound needs `r ≥ 2`. -/
theorem leak_rank_one {σ : Fin 1 → Rat} (hσ : ∀ i, 0 < σ i) : leak σ = 0 ∧ leak σ = 1 - 1 / (1 : Nat) := by
  have := hσ 0
  have h0 : s1 σ * s1 σ = s2 σ := by simp only [s1, s2, sum]; grind
  have h1 : 0 < s2 σ := sum_pos_of (by omega) fun i => Rat.mul_pos (hσ i) (hσ i)
  have h2 : leak σ = 0 := by
    unfold leak; rw [h0, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]; grind
  exact ⟨h2, by rw [h2, show ((1 : Nat) : Rat) = 1 from rfl]; grind⟩

section Svd

variable {U : Mat m r} {V : Mat n r}

theorem frob_svd (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (d e : Fin r → Rat) :
    frob (U * diag d * Vᵀ) (U * diag e * Vᵀ) = sum fun i => d i * e i := by
  rw [frob_mul_right, tr_tr, Mat.mul_assoc _ Vᵀ V, hV, Mat.mul_one, frob_mul_left,
    ← Mat.mul_assoc, hU, Mat.one_mul, frob_diag_diag]

/-- Coordinates of `A` along the singular pairs. -/
def coord (U : Mat m r) (V : Mat n r) (A : Mat m n) : Fin r → Rat := fun i => (Uᵀ * A * V) i i

theorem frob_coord (A : Mat m n) (d : Fin r → Rat) :
    frob A (U * diag d * Vᵀ) = sum fun i => coord U V A i * d i := by
  rw [frob_comm, frob_mul_right, tr_tr, frob_mul_left, frob_comm, ← Mat.mul_assoc, frob_diag]; rfl

/-- Bessel's inequality for the singular pairs. -/
theorem bessel (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (A : Mat m n) :
    s2 (coord U V A) ≤ frob A A := by
  have h := frob_self_nonneg (A - U * diag (coord U V A) * Vᵀ)
  rw [frob_sub_left, frob_sub_right, frob_sub_right, frob_svd hU hV, frob_comm (U * _ * _) A,
    frob_coord] at h
  simp only [s2]; grind

theorem mul_diag_one : U * diag (fun _ : Fin r => 1) * Vᵀ = U * Vᵀ := by rw [diag_one, Mat.mul_one]

/-- Upper bound. If `A` is orthogonal to `B = U diag(σ) Vᵀ` with polar factor `Q`, then
`⟨A, Q⟩² ≤ (1 - s₁²/(r s₂)) |A|² |Q|²`. Here `U`, `V` have orthonormal columns and `σ > 0`. -/
theorem polar_leak_bound (hr : 1 ≤ r) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {σ : Fin r → Rat}
    (hσ : ∀ i, 0 < σ i) {Q : Mat m n} (hQ : IsPolar (U * diag σ * Vᵀ) Q) (A : Mat m n)
    (hA : frob A (U * diag σ * Vᵀ) = 0) :
    frob A Q * frob A Q ≤ leak σ * (frob A A * frob Q Q) := by
  have e : Q = U * diag (fun _ : Fin r => 1) * Vᵀ := by
    rw [mul_diag_one]; exact hQ.unique (isPolar_svd hU hV hσ)
  have hr0 : (0 : Rat) < r := natCast_pos (by omega)
  have hs : 0 < s2 σ := sum_pos_of hr fun i => Rat.mul_pos (hσ i) (hσ i)
  have hQQ : frob Q Q = r := by
    rw [e, frob_svd hU hV, sum_const]; grind
  have hAQ : frob A Q = s1 (coord U V A) := by
    rw [e, frob_coord]; exact sum_congr fun i => by grind
  rw [frob_coord] at hA
  have h1 := vector_leak_bound σ (coord U V A) hA
  have h2 := bessel hU hV A
  have hD : 0 ≤ (r : Rat) * s2 σ - s1 σ * s1 σ := by
    have h := frob_self_nonneg (diag fun i => s2 σ + -s1 σ * σ i)
    rw [frob_diag_diag, sum_congr (g := fun i => s2 σ * s2 σ + (-2 * s1 σ * s2 σ) * σ i +
      s1 σ * s1 σ * (σ i * σ i)) (fun i => by grind), sum_add, sum_add, sum_mul_left, sum_mul_left,
      sum_const, sum_mul_left] at h
    have h' : 0 ≤ s2 σ * ((r : Rat) * s2 σ) + -2 * s1 σ * s2 σ * s1 σ + s1 σ * s1 σ * s2 σ := h
    apply Classical.byContradiction; intro hn
    have := Rat.mul_pos hs (show 0 < -((r : Rat) * s2 σ - s1 σ * s1 σ) by grind)
    grind
  have h3 := Rat.mul_nonneg (show 0 ≤ frob A A - s2 (coord U V A) by grind) hD
  have hl : leak σ * (frob A A * r) = frob A A * ((r : Rat) * s2 σ - s1 σ * s1 σ) / s2 σ := by
    unfold leak
    generalize s1 σ = x at *
    generalize s2 σ = y at *
    generalize (r : Rat) = z at *
    have hy : y ≠ 0 := by grind
    have hz : z ≠ 0 := by grind
    have e1 : x * x / (z * y) * z = x * x / y := by
      have h1 : z * y ≠ 0 := by intro h; rcases Rat.mul_eq_zero.mp h with h | h <;> contradiction
      have h2 : x * x / (z * y) * (z * y) = x * x := by generalize z * y = w at *; grind
      have h3 : x * x / y * y = x * x := by grind
      have h4 : (x * x / (z * y) * z - x * x / y) * y = 0 := by grind
      rcases Rat.mul_eq_zero.mp h4 with h | h <;> grind
    have e2 : (z * y - x * x) / y = z - x * x / y := by grind
    have e3 : frob A A * (z * y - x * x) / y = frob A A * ((z * y - x * x) / y) := by grind
    rw [e3, e2, ← e1]; grind
  rw [hQQ, hAQ, hl, le_div_iff hs]; grind

/-- The bound is attained for every rank `r ≥ 2` by a nonzero matrix orthogonal to `B`. -/
theorem polar_leak_attained (hr : 2 ≤ r) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {σ : Fin r → Rat}
    (hσ : ∀ i, 0 < σ i) {Q : Mat m n} (hQ : IsPolar (U * diag σ * Vᵀ) Q) :
    ∃ A : Mat m n, A ≠ 0 ∧ frob A (U * diag σ * Vᵀ) = 0 ∧
      frob A Q * frob A Q = leak σ * (frob A A * frob Q Q) := by
  have e : Q = U * diag (fun _ : Fin r => 1) * Vᵀ := by
    rw [mul_diag_one]; exact hQ.unique (isPolar_svd hU hV hσ)
  have hr0 : (0 : Rat) < r := natCast_pos (by omega)
  have hs : 0 < s2 σ := sum_pos_of (by omega) fun i => Rat.mul_pos (hσ i) (hσ i)
  have hs1 : 0 < s1 σ := sum_pos_of (by omega) hσ
  -- any diagonal direction `d ≠ 0` orthogonal to `σ` with the right sum works
  have build : ∀ d : Fin r → Rat, s2 d ≠ 0 → (sum fun i => d i * σ i) = 0 →
      s1 d * s1 d = leak σ * (s2 d * r) → ∃ A : Mat m n, A ≠ 0 ∧
      frob A (U * diag σ * Vᵀ) = 0 ∧ frob A Q * frob A Q = leak σ * (frob A A * frob Q Q) := by
    intro d h0 h1 h2
    refine ⟨U * diag d * Vᵀ, ?_, by rw [frob_svd hU hV, h1], ?_⟩
    · intro h
      have := frob_svd hU hV d d
      rw [h, frob_zero_right] at this; exact h0 this.symm
    · rw [e, frob_svd hU hV, frob_svd hU hV, frob_svd hU hV, sum_const]
      have : (sum fun i => d i * 1) = s1 d := sum_congr fun i => by grind
      rw [this]; simp only [s2] at h2; grind
  have hb : ∀ x y : Rat, (sum fun i => (x + y * σ i) * (x + y * σ i)) =
      (r : Rat) * (x * x) + 2 * x * y * s1 σ + y * y * s2 σ := by
    intro x y
    rw [sum_congr (g := fun i => x * x + 2 * x * y * σ i + y * y * (σ i * σ i)) (fun i => by grind),
      sum_add, sum_add, sum_const, sum_mul_left, sum_mul_left]; rfl
  by_cases hD : (r : Rat) * s2 σ - s1 σ * s1 σ = 0
  · -- all singular values agree: every orthogonal direction gives cosine zero
    have hall : ∀ i, s2 σ + -s1 σ * σ i = 0 := fun i => by
      have hz : (sum fun i => (s2 σ + -s1 σ * σ i) * (s2 σ + -s1 σ * σ i)) = 0 := by
        rw [hb]; grind
      exact eq_zero_of_sq (eq_zero_of_sum_eq_zero (fun i => sq_nonneg _) hz i)
    let p : Fin r := ⟨0, by omega⟩
    let q : Fin r := ⟨1, by omega⟩
    have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; simp [p, q] at this
    have hsig : σ p = σ q := by
      have h1 := hall p; have h2 := hall q
      have : s1 σ * (σ p - σ q) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h | h <;> grind
    have hl : leak σ = 0 := by
      have : s1 σ * s1 σ = (r : Rat) * s2 σ := by grind
      unfold leak; rw [this]; have := Rat.mul_pos hr0 hs; grind
    have two : ∀ f : Fin r → Rat,
        (sum fun i => (if i = p then f i else 0) + -(if i = q then f i else 0)) = f p - f q := by
      intro f; rw [sum_add, sum_neg, sum_pick, sum_pick]; grind
    let d : Fin r → Rat := fun i => (if i = p then 1 else 0) + -(if i = q then 1 else 0)
    refine build d ?_ ?_ ?_
    · intro h
      have := eq_zero_of_sq (eq_zero_of_sum_eq_zero (fun i => sq_nonneg (d i)) h p)
      simp [d, hpq] at this; grind
    · rw [sum_congr (g := fun i => (if i = p then σ i else 0) + -(if i = q then σ i else 0))
        (fun i => by simp only [d]; split <;> split <;> grind), two]; grind
    · have : s1 d = 0 := by
        have := two fun _ => 1
        simp only [s1, d]; grind
      rw [this, hl]; grind
  · refine build (fun i => s2 σ + -s1 σ * σ i) ?_ ?_ ?_
    · simp only [s2] at *; rw [hb]
      intro h
      have h1 : (sum fun i => σ i * σ i) * ((r : Rat) * (sum fun i => σ i * σ i) - s1 σ * s1 σ) = 0 := by
        grind
      rcases Rat.mul_eq_zero.mp h1 with h2 | h2 <;> grind
    · rw [sum_congr (g := fun i => s2 σ * σ i + -s1 σ * (σ i * σ i)) (fun i => by grind), sum_add,
        sum_mul_left, sum_mul_left]
      simp only [s1, s2]; grind
    · have a1 : s1 (fun i => s2 σ + -s1 σ * σ i) = (r : Rat) * s2 σ - s1 σ * s1 σ := by
        simp only [s1]; rw [sum_add, sum_const, sum_mul_left]; grind
      have a2 : s2 (fun i => s2 σ + -s1 σ * σ i) = s2 σ * ((r : Rat) * s2 σ - s1 σ * s1 σ) := by
        have := hb (s2 σ) (-s1 σ)
        have h3 : s2 (fun i => s2 σ + -s1 σ * σ i) =
          sum fun i => (s2 σ + -s1 σ * σ i) * (s2 σ + -s1 σ * σ i) := rfl
        rw [h3, this]; grind
      rw [a1, a2]; unfold leak; grind

/-- The strict form: the squared cosine never reaches `1 - 1/r`. -/
theorem polar_leak_strict (hr : 2 ≤ r) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {σ : Fin r → Rat}
    (hσ : ∀ i, 0 < σ i) {Q : Mat m n} (hQ : IsPolar (U * diag σ * Vᵀ) Q) {A : Mat m n}
    (h0 : A ≠ 0) (hA : frob A (U * diag σ * Vᵀ) = 0) :
    frob A Q * frob A Q < (1 - 1 / (r : Rat)) * (frob A A * frob Q Q) := by
  have h1 := polar_leak_bound (by omega) hU hV hσ hQ A hA
  have hr0 : (0 : Rat) < r := natCast_pos (by omega)
  have hQQ : frob Q Q = r := by
    rw [hQ.unique (isPolar_svd hU hV hσ), ← mul_diag_one, frob_svd hU hV, sum_const]; grind
  have h2 := Rat.mul_pos (frob_self_pos h0) hr0
  have h3 := Rat.mul_pos (show 0 < (1 - 1 / (r : Rat)) - leak σ by have := leak_lt hr hσ; grind) h2
  rw [hQQ] at h1 ⊢; grind

end Svd

/-- One large singular value `M` and `r - 1` equal to one. The value is
`(r-1)(M-1)² / (r (M² + r - 1))`, which tends to `1 - 1/r` as `M` grows. -/
theorem leak_spiked (q : Nat) {M : Rat} (hM0 : 0 < M) :
    leak (Fin.cases M fun _ : Fin q => 1) =
      (q : Rat) * ((M - 1) * (M - 1)) / (((q : Rat) + 1) * (M * M + q)) := by
  have hc : ((q + 1 : Nat) : Rat) = (q : Rat) + 1 := by simp
  have hq : (0 : Rat) ≤ q := by exact_mod_cast Nat.zero_le q
  have hM := sq_nonneg M
  have h := Rat.mul_pos hM0 hM0
  have e1 : s1 (Fin.cases M fun _ : Fin q => 1) = M + q := by
    simp only [s1, sum, Fin.cases_zero, Fin.cases_succ]; rw [sum_const]; grind
  have e2 : s2 (Fin.cases M fun _ : Fin q => 1) = M * M + q := by
    simp only [s2, sum, Fin.cases_zero, Fin.cases_succ]; rw [sum_const]; grind
  have h1 : (q : Rat) + 1 ≠ 0 := by grind
  have h2 : ((q : Rat) + 1) * (M * M + q) ≠ 0 := by
    intro h3; rcases Rat.mul_eq_zero.mp h3 with h4 | h4 <;> grind
  unfold leak; rw [e1, e2, hc]
  generalize hD : ((q : Rat) + 1) * (M * M + q) = D at *
  have e3 : 1 - (M + q) * (M + q) / D = (D - (M + q) * (M + q)) / D := by grind
  have e4 : D - (M + q) * (M + q) = (q : Rat) * ((M - 1) * (M - 1)) := by rw [← hD]; grind
  rw [e3, e4]

/-! ## Explicit witnesses -/

/-- Build a two by two matrix. -/
def mat2 (a b c d : Rat) : Mat 2 2 := fun i j =>
  if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Compare two by two matrices entry by entry. -/
theorem ext2 {A B : Mat 2 2} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0)
    (h11 : A 1 1 = B 1 1) : A = B := by
  apply ext; intro i j
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 1, 0 => exact h10
  | 1, 1 => exact h11

theorem mat2_mul (a b c d a' b' c' d' : Rat) : mat2 a b c d * mat2 a' b' c' d' =
    mat2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  apply ext2 <;> simp [mul_apply, sum, mat2] <;> grind

theorem mat2_tr (a b c d : Rat) : (mat2 a b c d)ᵀ = mat2 a c b d := by
  apply ext2 <;> simp [mat2]

theorem mat2_one : (1 : Mat 2 2) = mat2 1 0 0 1 := by
  apply ext2 <;> simp [mat2, one_apply]

theorem mat2_frob (a b c d a' b' c' d' : Rat) : frob (mat2 a b c d) (mat2 a' b' c' d') =
    a * a' + b * b' + c * c' + d * d' := by
  simp [frob, sum, mat2]; grind

theorem mat2_diag (σ : Fin 2 → Rat) : diag σ = mat2 (σ 0) 0 0 (σ 1) := by
  apply ext2 <;> simp [mat2, diag_apply]

/-- A symmetric two by two matrix with positive trace and determinant is positive semidefinite. -/
theorem psd_mat2 {a b d : Rat} (ht : 0 < a + d) (hd : 0 < a * d - b * b) : PSD (mat2 a b b d) := by
  have ha : 0 < a := by
    apply Classical.byContradiction; intro hn
    have h1 := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ d by grind)
    have h2 := sq_nonneg b
    grind
  intro v
  have e : quad (mat2 a b b d) v =
      ((a * v 0 + b * v 1) * (a * v 0 + b * v 1) + (a * d - b * b) * (v 1 * v 1)) / a := by
    simp [quad, sum, mat2]; grind
  rw [e, le_div_iff ha]
  have h1 := sq_nonneg (a * v 0 + b * v 1)
  have h2 := Rat.mul_nonneg (Rat.le_of_lt hd) (sq_nonneg (v 1))
  grind

/-- Two by two criterion: `Q` orthogonal, `Qᵀ G` symmetric with positive trace and determinant. -/
theorem isPolar_mat2 {G Q : Mat 2 2} {a b d : Rat} (hQ : Qᵀ * Q = 1) (ht : 0 < a + d)
    (hd : 0 < a * d - b * b) (hG : G = Q * mat2 a b b d) : IsPolar G Q := by
  refine isPolar_of_orthogonal (H := mat2 a b b d)
    (X := mat2 (d / (a * d - b * b)) (-b / (a * d - b * b)) (-b / (a * d - b * b))
      (a / (a * d - b * b))) hQ (mat2_tr _ _ _ _) (psd_mat2 ht hd) ?_ hG
  rw [mat2_mul, mat2_one]; congr 1 <;> grind

/-- A rank two example with no zero entries. `A` and `B` are orthogonal, `Q` is the polar factor of
`B`, and the cosine between `A` and `Q` is `6/10 = 3/5`. -/
theorem witness_rank_two :
    ∃ A B Q : Mat 2 2, IsPolar B Q ∧ frob A B = 0 ∧ (∀ i j, B i j ≠ 0) ∧
      frob A A = 50 ∧ frob Q Q = 2 ∧ frob A A * frob Q Q = 10 * 10 ∧ frob A Q = 3 / 5 * 10 := by
  refine ⟨mat2 (321/65) (-176/65) (-272/65) (57/65), mat2 (153/65) (232/65) (8/5) (27/5),
    mat2 (63/65) (16/65) (-16/65) (63/65), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isPolar_mat2 (a := 319/169) (b := 360/169) (d := 1033/169) ?_ (by grind) (by grind) ?_
    · rw [mat2_tr, mat2_mul, mat2_one]; congr 1 <;> grind
    · rw [mat2_mul]; congr 1 <;> grind
  · rw [mat2_frob]; grind
  · intro i j
    match i, j with
    | 0, 0 => simp only [mat2]; grind
    | 0, 1 => simp only [mat2]; grind
    | 1, 0 => simp only [mat2]; grind
    | 1, 1 => simp only [mat2]; grind
  all_goals simp only [mat2_frob]; grind

/-- Four entries as a vector. -/
def vec4 (a b c d : Rat) : Fin 4 → Rat := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem sum_four (f : Fin 4 → Rat) : sum f = f 0 + f 1 + f 2 + f 3 := by
  simp only [sum]
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (0 : Fin 2).succ.succ = (2 : Fin 4) := rfl
  have h3 : (0 : Fin 1).succ.succ.succ = (3 : Fin 4) := rfl
  rw [h1, h2, h3]; grind

/-- A rank four example: singular values `45, 1, 1, 1`, polar factor `I`, cosine `44/52 = 11/13`. -/
theorem witness_rank_four :
    ∃ A B : Mat 4 4, IsPolar B 1 ∧ frob A B = 0 ∧ frob A A * frob (1 : Mat 4 4) 1 = 52 * 52 ∧
      frob A 1 = 11 / 13 * 52 := by
  refine ⟨diag (vec4 (-1) 15 15 15), diag (vec4 45 1 1 1), ?_, ?_, ?_, ?_⟩
  · have h := isPolar_svd (U := (1 : Mat 4 4)) (V := 1) (σ := vec4 45 1 1 1)
      (by rw [tr_one, Mat.mul_one]) (by rw [tr_one, Mat.mul_one])
      (by intro i; unfold vec4; split <;> (try split) <;> (try split) <;> grind)
    rw [tr_one, Mat.mul_one, Mat.mul_one, Mat.one_mul] at h; exact h
  all_goals
    simp only [← diag_one, frob_diag_diag, sum_four]
    simp [vec4]
    try grind

/-- The two values above are the largest possible for their singular values. -/
theorem witnesses_are_maximal :
    leak (Fin.cases 7 fun _ : Fin 1 => 1) = (3 / 5) * (3 / 5) ∧
    leak (Fin.cases 45 fun _ : Fin 3 => 1) = (11 / 13) * (11 / 13) ∧
    leak (Fin.cases 1000 fun _ : Fin 99 => 1) = 98802099 / 100009900 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [leak_spiked _ (by grind)]
  · rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  · rw [show ((3 : Nat) : Rat) = 3 from rfl]; grind
  · rw [show ((99 : Nat) : Rat) = 99 from rfl]; grind

/-! ## Resolvent weights -/

/-- The weight `α / (λ + α)`. -/
def weight (α lam : Rat) : Rat := α / (lam + α)

theorem weight_mul {α lam : Rat} (hα : 0 < α) (hl : 0 ≤ lam) : weight α lam * (lam + α) = α := by
  unfold weight; grind

/-- Conservation law: `∑ λ w + α ∑ w = α r`, with `w = α / (λ + α)`. -/
theorem weight_conservation {α : Rat} (hα : 0 < α) {lam : Fin r → Rat} (hl : ∀ i, 0 ≤ lam i) :
    (sum fun i => lam i * weight α (lam i)) + α * (sum fun i => weight α (lam i)) = α * r := by
  rw [← sum_mul_left, ← sum_add, sum_congr (g := fun _ => α)
    (fun i => by have := weight_mul hα (hl i); grind), sum_const]; grind

/-- `4 α λ ≤ (λ + α)²`. -/
theorem four_mul_le (α lam : Rat) : 4 * α * lam ≤ (lam + α) * (lam + α) := by
  have := sq_nonneg (lam - α); grind

/-- The quarter bound for one eigenvalue, with equality exactly at `λ = α`. -/
theorem weight_quarter {α lam : Rat} (hα : 0 < α) (hl : 0 ≤ lam) :
    lam * (weight α lam * weight α lam) ≤ α / 4 ∧
      (lam * (weight α lam * weight α lam) = α / 4 ↔ lam = α) := by
  have hp : 0 < lam + α := by grind
  have e : α / 4 - lam * (weight α lam * weight α lam) =
      α / 4 * ((lam - α) / (lam + α) * ((lam - α) / (lam + α))) := by unfold weight; grind
  have h := Rat.mul_nonneg (show 0 ≤ α / 4 by grind) (sq_nonneg ((lam - α) / (lam + α)))
  refine ⟨by grind, fun h1 => ?_, fun h1 => ?_⟩
  · have h2 : α / 4 * ((lam - α) / (lam + α) * ((lam - α) / (lam + α))) = 0 := by grind
    rcases Rat.mul_eq_zero.mp h2 with h3 | h3
    · grind
    · have h4 := eq_zero_of_sq h3
      have : lam - α = (lam - α) / (lam + α) * (lam + α) := by grind
      rw [h4] at this; grind
  · subst h1; unfold weight; grind

/-- The squared weight is also at most `α² / λ`, so large eigenvalues are damped. -/
theorem weight_decay {α lam : Rat} (hα : 0 < α) (hl : 0 < lam) :
    lam * (weight α lam * weight α lam) ≤ α * α / lam := by
  have h1 := weight_mul hα (Rat.le_of_lt hl)
  have hp : 0 < lam + α := by grind
  have hw : 0 ≤ weight α lam := div_nonneg (Rat.le_of_lt hα) hp
  rw [le_div_iff hl]
  have h2 := Rat.mul_nonneg hw (Rat.le_of_lt hl)
  have h3 : weight α lam * lam ≤ α := by have := Rat.mul_nonneg hw (Rat.le_of_lt hα); grind
  have h4 := Rat.mul_nonneg h2 (show 0 ≤ α - weight α lam * lam by grind)
  have h5 := Rat.mul_nonneg (Rat.le_of_lt hα) (show 0 ≤ α - weight α lam * lam by grind)
  grind

/-- With the first power of the weight the loss does not vanish. It is `α - α w`, which tends to `α`
for large eigenvalues. -/
theorem weight_plateau {α lam : Rat} (hα : 0 < α) (hl : 0 ≤ lam) :
    lam * weight α lam = α - α * weight α lam := by
  have := weight_mul hα hl; grind

/-- The quarter bound summed over all eigenvalues. -/
theorem weight_quarter_sum {α : Rat} (hα : 0 < α) {lam : Fin r → Rat} (hl : ∀ i, 0 ≤ lam i) :
    (sum fun i => lam i * (weight α (lam i) * weight α (lam i))) ≤ α / 4 * r := by
  have h := sum_nonneg (fun i => α / 4 - lam i * (weight α (lam i) * weight α (lam i)))
    (fun i => by have := (weight_quarter hα (hl i)).1; grind)
  rw [sum_sub, sum_const] at h; grind

/-- Matrix form. If `T` is symmetric and `T (C + α I) T = α I`, then `Δ = Q T` satisfies
`tr(Δ C Δᵀ) + α |Δ|² = α |Q|²`. For a partial isometry `Q` of rank `r` the right side is `α r`. -/
theorem matrix_conservation {α : Rat} {C T : Mat n n} (hT : Tᵀ = T)
    (h : T * (C + α • (1 : Mat n n)) * T = α • (1 : Mat n n)) (Q : Mat m n) :
    frob (Q * T * C) (Q * T) + α * frob (Q * T) (Q * T) = α * frob Q Q := by
  have e : frob (Q * T * (C + α • (1 : Mat n n))) (Q * T) = α * frob Q Q := by
    rw [frob_comm, frob_mul_right, hT, Mat.mul_assoc, Mat.mul_assoc, ← Mat.mul_assoc T, h,
      Mat.mul_smul, Mat.mul_one, frob_smul_right]
  rw [Mat.mul_add, Mat.mul_smul, Mat.mul_one, frob_add_left, frob_smul_left] at e; exact e

/-- The conservation law evaluated at the polar factor of a rank `r` matrix. -/
theorem polar_conservation {α : Rat} {C T : Mat n n} (hT : Tᵀ = T)
    (h : T * (C + α • (1 : Mat n n)) * T = α • (1 : Mat n n)) {U : Mat m r} {V : Mat n r}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {σ : Fin r → Rat} (hσ : ∀ i, 0 < σ i) {Q : Mat m n}
    (hQ : IsPolar (U * diag σ * Vᵀ) Q) :
    frob (Q * T * C) (Q * T) + α * frob (Q * T) (Q * T) = α * r := by
  rw [matrix_conservation hT h, hQ.unique (isPolar_svd hU hV hσ), ← mul_diag_one,
    frob_svd hU hV, sum_const]; grind

/-- Matrix form of the quarter bound, for `C = diag λ` and `S = diag (α / (λ + α))`:
`tr(Q S C S Qᵀ) ≤ (α/4) |Q|²`. -/
theorem matrix_quarter {α : Rat} (hα : 0 < α) {lam : Fin n → Rat} (hl : ∀ i, 0 ≤ lam i)
    (Q : Mat m n) :
    frob (Q * diag (fun i => weight α (lam i)) * diag lam) (Q * diag fun i => weight α (lam i)) ≤
      α / 4 * frob Q Q := by
  have h : 0 ≤ sum fun i => sum fun j =>
      (α / 4 - lam j * (weight α (lam j) * weight α (lam j))) * (Q i j * Q i j) :=
    sum_nonneg _ fun i => sum_nonneg _ fun j => Rat.mul_nonneg
      (by have := (weight_quarter hα (hl j)).1; grind) (sq_nonneg _)
  have e : (sum fun i => sum fun j =>
      (α / 4 - lam j * (weight α (lam j) * weight α (lam j))) * (Q i j * Q i j)) =
      α / 4 * frob Q Q - frob (Q * diag (fun i => weight α (lam i)) * diag lam)
        (Q * diag fun i => weight α (lam i)) := by
    unfold frob
    rw [← sum_mul_left, ← sum_sub]
    exact sum_congr fun i => by
      rw [← sum_mul_left, ← sum_sub]
      exact sum_congr fun j => by rw [mul_diag, mul_diag]; grind
  rw [e] at h; grind

end PolarSubspace
