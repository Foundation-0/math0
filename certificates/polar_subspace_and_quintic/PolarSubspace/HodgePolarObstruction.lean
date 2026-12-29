import PolarSubspace.OddPolySubspace

/-!
# The polar factor mixes symmetric and skew parts

Every square matrix is `G = S + K` with `S` symmetric and `K` skew.
The polar factor of `G` is not the sum of the polar factors of `S` and `K`.

* On `[[s, k], [-k, -s]]` the polar factor ignores the smaller of the two parts completely, and
  jumps when `|s| = |k|`.
* The cubic `G Gᵀ G` couples the parts by an explicit formula.
* A three by three `G` with zero entries at `(2,3)` and `(3,2)` has a polar factor whose skew part is
  `-9/50` there.
-/

namespace PolarSubspace

open Mat

variable {n : Nat}

/-! ## Two by two -/

/-- The quarter turn `[[0, 1], [-1, 0]]`. -/
def J2 : Mat 2 2 := mat2 0 1 (-1) 0

/-- The reflection `diag(1, -1)`. -/
def D2 : Mat 2 2 := mat2 1 0 0 (-1)

/-- The family `[[s, k], [-k, -s]]`. -/
def saddle (s k : Rat) : Mat 2 2 := mat2 s k (-k) (-s)

theorem saddle_symPart (s k : Rat) : symPart (saddle s k) = s • D2 := by
  apply ext2 <;> simp [symPart_apply, saddle, D2, mat2] <;> grind

theorem saddle_skewPart (s k : Rat) : skewPart (saddle s k) = k • J2 := by
  apply ext2 <;> simp [skewPart_apply, saddle, J2, mat2] <;> grind

theorem smul_mat2 (c a b x d : Rat) : c • mat2 a b x d = mat2 (c * a) (c * b) (c * x) (c * d) := by
  apply ext2 <;> simp [mat2]

theorem abs_cases (x : Rat) : (0 ≤ x ∧ x.abs = x) ∨ (x < 0 ∧ x.abs = -x) := by
  unfold Rat.abs; split <;> grind

theorem sq_lt_of_abs_lt {x y : Rat} (h : x.abs < y.abs) : x * x < y * y := by
  have h1 : 0 < y.abs - x.abs := by grind
  have h0 : 0 ≤ x.abs := by rcases abs_cases x with h | h <;> grind
  have h2 := Rat.mul_pos h1 (show 0 < y.abs + x.abs by grind)
  have e : ∀ z : Rat, z.abs * z.abs = z * z := fun z => by
    rcases abs_cases z with h | h <;> rw [h.2] <;> grind
  have := e x; have := e y; grind

/-- For `0 < k` and `|s| < k` the polar factor is the quarter turn. -/
theorem saddle_polar_skew {s k : Rat} (hk : 0 < k) (h : s.abs < k.abs) :
    IsPolar (saddle s k) J2 := by
  have := sq_lt_of_abs_lt h
  refine isPolar_mat2 (a := k) (b := s) (d := k) ?_ (by grind) (by grind) ?_
  · rw [J2, mat2_tr, mat2_mul, mat2_one]; congr 1 <;> grind
  · rw [J2, mat2_mul, saddle]; congr 1 <;> grind

/-- For `0 < s` and `|k| < s` the polar factor is the reflection. -/
theorem saddle_polar_sym {s k : Rat} (hs : 0 < s) (h : k.abs < s.abs) :
    IsPolar (saddle s k) D2 := by
  have := sq_lt_of_abs_lt h
  refine isPolar_mat2 (a := s) (b := k) (d := s) ?_ (by grind) (by grind) ?_
  · rw [D2, mat2_tr, mat2_mul, mat2_one]; congr 1 <;> grind
  · rw [D2, mat2_mul, saddle]; congr 1 <;> grind

theorem neg_saddle (s k : Rat) : -saddle s k = saddle (-s) (-k) := by
  apply ext2 <;> simp [saddle, mat2]

theorem abs_neg' (x : Rat) : (-x).abs = x.abs := by
  rcases abs_cases x with h | h <;> rcases abs_cases (-x) with h' | h' <;> grind

/-- If `|s| < |k|`, the polar factor is skew. It is orthogonal to the symmetric part and pairs with
the skew part to `2 |k|`. -/
theorem symmetric_part_censored {s k : Rat} (h : s.abs < k.abs) {Q : Mat 2 2}
    (hQ : IsPolar (saddle s k) Q) :
    symPart Q = 0 ∧ frob (symPart (saddle s k)) Q = 0 ∧
      frob (skewPart (saddle s k)) Q = 2 * k.abs := by
  have key : Q = J2 ∧ k.abs = k ∨ Q = -J2 ∧ k.abs = -k := by
    rcases abs_cases k with hk | hk
    · refine .inl ⟨hQ.unique (saddle_polar_skew ?_ h), hk.2⟩
      rcases abs_cases s with hs | hs <;> grind
    · refine .inr ⟨?_, hk.2⟩
      have h1 := saddle_polar_skew (s := -s) (k := -k) (by grind) (by rw [abs_neg', abs_neg']; exact h)
      rw [← neg_saddle] at h1
      have h2 := h1.unique hQ.neg
      rw [h2]; apply ext; intro i j; simp
  rw [saddle_symPart, saddle_skewPart]
  rcases key with ⟨e, hk⟩ | ⟨e, hk⟩ <;> subst e <;> rw [hk] <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (apply ext2 <;> simp [symPart_apply, J2, mat2] <;> grind)
    | (simp only [D2, J2, neg_eq, smul_mat2, mat2_frob]; grind)

/-- If `|k| < |s|`, the polar factor is symmetric. It is orthogonal to the skew part and pairs with
the symmetric part to `2 |s|`. -/
theorem skew_part_censored {s k : Rat} (h : k.abs < s.abs) {Q : Mat 2 2}
    (hQ : IsPolar (saddle s k) Q) :
    skewPart Q = 0 ∧ frob (skewPart (saddle s k)) Q = 0 ∧
      frob (symPart (saddle s k)) Q = 2 * s.abs := by
  have key : Q = D2 ∧ s.abs = s ∨ Q = -D2 ∧ s.abs = -s := by
    rcases abs_cases s with hk | hk
    · refine .inl ⟨hQ.unique (saddle_polar_sym ?_ h), hk.2⟩
      rcases abs_cases k with hs | hs <;> grind
    · refine .inr ⟨?_, hk.2⟩
      have h1 := saddle_polar_sym (s := -s) (k := -k) (by grind) (by rw [abs_neg', abs_neg']; exact h)
      rw [← neg_saddle] at h1
      have h2 := h1.unique hQ.neg
      rw [h2]; apply ext; intro i j; simp
  rw [saddle_symPart, saddle_skewPart]
  rcases key with ⟨e, hk⟩ | ⟨e, hk⟩ <;> subst e <;> rw [hk] <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (apply ext2 <;> simp [skewPart_apply, D2, mat2] <;> grind)
    | (simp only [D2, J2, neg_eq, smul_mat2, mat2_frob]; grind)

/-- On the boundary `s = k > 0` the matrix has rank one. Its polar factor is the average of the two
one-sided values. -/
theorem saddle_polar_boundary {s : Rat} (hs : 0 < s) :
    IsPolar (saddle s s) ((1 / 2 : Rat) • (D2 + J2)) := by
  have e : (1 / 2 : Rat) • (D2 + J2) = mat2 (1/2) (1/2) (-1/2) (-1/2) := by
    apply ext2 <;> simp [D2, J2, mat2] <;> grind
  rw [e]
  refine ⟨mat2 s s s s, mat2 (1 / (4 * s)) (1 / (4 * s)) (1 / (4 * s)) (1 / (4 * s)),
    mat2_tr _ _ _ _, ?_, ?_, ?_, ?_⟩
  · intro v
    have e : quad (mat2 s s s s) v = s * ((v 0 + v 1) * (v 0 + v 1)) := by
      simp [quad, sum, mat2]; grind
    rw [e]; exact Rat.mul_nonneg (Rat.le_of_lt hs) (sq_nonneg _)
  · rw [mat2_mul, saddle]; congr 1 <;> grind
  · rw [mat2_tr, mat2_mul, mat2_mul]; congr 1 <;> grind
  · rw [mat2_tr, mat2_mul, mat2_mul]; congr 1 <;> grind

/-- The jump. For every `k > 0` and every `0 < ε`, two values of `s` within `2 ε` of each other
have polar factors that differ by one in the entries `(1,1)` and `(1,2)`. -/
theorem polar_jump {k ε : Rat} (hk : 0 < k) (hε : 0 < ε) :
    ∃ s s' : Rat, 0 < s ∧ s < k ∧ k < s' ∧ s' - s ≤ 2 * ε ∧
      ∀ Q Q', IsPolar (saddle s k) Q → IsPolar (saddle s' k) Q' →
        Q' 0 0 - Q 0 0 = 1 ∧ Q 0 1 - Q' 0 1 = 1 := by
  have hd : ∃ δ : Rat, 0 < δ ∧ δ < k ∧ δ ≤ ε := by
    by_cases h : ε ≤ k / 2
    · exact ⟨ε, hε, by grind, by grind⟩
    · exact ⟨k / 2, by grind, by grind, by grind⟩
  obtain ⟨δ, h1, h2, h3⟩ := hd
  refine ⟨k - δ, k + δ, by grind, by grind, by grind, by grind, ?_⟩
  intro Q Q' hQ hQ'
  have a1 := abs_cases k; have a2 := abs_cases (k - δ); have a3 := abs_cases (k + δ)
  rw [hQ.unique (saddle_polar_skew hk (by grind)), hQ'.unique (saddle_polar_sym (by grind) (by grind))]
  simp only [J2, D2, mat2]; constructor <;> grind

/-- The two numerical cases `(s, k) = (3, 4)` and `(4, 3)`. -/
theorem censoring_examples :
    IsPolar (saddle 3 4) J2 ∧ frob (symPart (saddle 3 4)) J2 = 0 ∧
      frob (symPart (saddle 3 4)) D2 = 6 ∧
    IsPolar (saddle 4 3) D2 ∧ frob (skewPart (saddle 4 3)) D2 = 0 ∧
      frob (skewPart (saddle 4 3)) J2 = 6 := by
  have a3 := abs_cases 3; have a4 := abs_cases 4
  refine ⟨saddle_polar_skew (by grind) (by grind), ?_, ?_,
    saddle_polar_sym (by grind) (by grind), ?_, ?_⟩ <;>
  simp only [saddle_symPart, saddle_skewPart, D2, J2, smul_mat2, mat2_frob] <;> grind

/-- Closed form for positive determinant. With `t = a + d` and `c² = t² + 4 k²`, the polar factor of
`[[a, b + k], [b - k, d]]` is `(t I + 2 k J) / c`. The traceless symmetric part does not appear. -/
theorem polar_two_by_two {a b d k c : Rat} (hdet : 0 < a * d - b * b + k * k) (hc : 0 < c)
    (hc2 : c * c = (a + d) * (a + d) + 4 * (k * k)) :
    IsPolar (mat2 a (b + k) (b - k) d)
      (mat2 ((a + d) / c) (2 * k / c) (-(2 * k) / c) ((a + d) / c)) := by
  have hc0 : c ≠ 0 := by grind
  have hi : (1 / c) * c = 1 := by grind
  have e1 : (a + d) / c = (a + d) * (1 / c) := by grind
  have e2 : 2 * k / c = 2 * k * (1 / c) := by grind
  have e3 : -(2 * k) / c = -(2 * k) * (1 / c) := by grind
  rw [e1, e2, e3]
  generalize 1 / c = u at *
  have hu2 : u * u * ((a + d) * (a + d) + 4 * (k * k)) = 1 := by rw [← hc2]; grind
  refine isPolar_mat2 (a := u * ((a + d) * a - 2 * k * (b - k)))
    (b := u * ((a + d) * b + k * (a - d))) (d := u * (2 * k * (b + k) + (a + d) * d)) ?_ ?_ ?_ ?_
  · rw [mat2_tr, mat2_mul, mat2_one]; congr 1 <;> grind
  · have : u * ((a + d) * a - 2 * k * (b - k)) + u * (2 * k * (b + k) + (a + d) * d) =
      u * ((a + d) * (a + d) + 4 * (k * k)) := by grind
    rw [this, ← hc2]; have : u * (c * c) = c := by grind
    rw [this]; exact hc
  · have : u * ((a + d) * a - 2 * k * (b - k)) * (u * (2 * k * (b + k) + (a + d) * d)) -
        u * ((a + d) * b + k * (a - d)) * (u * ((a + d) * b + k * (a - d))) =
        u * u * ((a + d) * (a + d) + 4 * (k * k)) * (a * d - b * b + k * k) := by grind
    rw [this, hu2]; grind
  · rw [mat2_mul]; congr 1 <;> grind

/-- Changing only the symmetric part from `3 I` to `(15/2) I` changes the skew part of the polar
factor from `4/5` to `8/17`. -/
theorem skew_amplitude_moves :
    IsPolar (mat2 3 4 (-4) 3) (mat2 (3/5) (4/5) (-4/5) (3/5)) ∧
    IsPolar (mat2 (15/2) 4 (-4) (15/2)) (mat2 (15/17) (8/17) (-8/17) (15/17)) := by
  constructor
  · have h := polar_two_by_two (a := 3) (b := 0) (d := 3) (k := 4) (c := 10) (by grind) (by grind)
      (by grind)
    have e1 : mat2 3 (0 + 4) (0 - 4) 3 = mat2 3 4 (-4) 3 := by congr 1 <;> grind
    have e2 : mat2 ((3 + 3) / 10) (2 * 4 / 10) (-(2 * 4) / 10) ((3 + 3) / 10) =
      mat2 (3/5) (4/5) (-4/5) (3/5) := by congr 1 <;> grind
    rw [e1, e2] at h; exact h
  · have h := polar_two_by_two (a := 15/2) (b := 0) (d := 15/2) (k := 4) (c := 17) (by grind)
      (by grind) (by grind)
    have e1 : mat2 (15/2) (0 + 4) (0 - 4) (15/2) = mat2 (15/2) 4 (-4) (15/2) := by
      congr 1 <;> grind
    have e2 : mat2 ((15/2 + 15/2) / 17) (2 * 4 / 17) (-(2 * 4) / 17) ((15/2 + 15/2) / 17) =
      mat2 (15/17) (8/17) (-8/17) (15/17) := by congr 1 <;> grind
    rw [e1, e2] at h; exact h

/-! ## The cubic coupling, every size -/

/-- For symmetric `S` and skew `K`, the symmetric and skew halves of `X Xᵀ X` with `X = S + K`. -/
theorem cubic_split {S K : Mat n n} (hS : Sᵀ = S) (hK : Kᵀ = -K) :
    symPart ((S + K) * (S + K)ᵀ * (S + K)) =
        S * S * S - (S * K * K + K * K * S - K * S * K) ∧
      skewPart ((S + K) * (S + K)ᵀ * (S + K)) =
        -(K * K * K) + (S * S * K + K * S * S - S * K * S) := by
  have e : (S + K) * (S + K)ᵀ * (S + K) =
      (S * S * S - (S * K * K + K * K * S - K * S * K)) +
      (-(K * K * K) + (S * S * K + K * S * S - S * K * S)) := by
    rw [tr_add, hS, hK]
    simp only [Mat.mul_add, Mat.add_mul, Mat.mul_neg, Mat.neg_mul]
    apply ext; intro i j; simp only [add_apply, sub_apply, neg_apply]; grind
  have h1 : (S * S * S - (S * K * K + K * K * S - K * S * K))ᵀ =
      S * S * S - (S * K * K + K * K * S - K * S * K) := by
    simp only [tr_sub, tr_add, tr_mul, hS, hK, Mat.mul_neg, Mat.neg_mul, ← Mat.mul_assoc]
    apply ext; intro i j; simp only [add_apply, sub_apply, neg_apply]; grind
  have h2 : (-(K * K * K) + (S * S * K + K * S * S - S * K * S))ᵀ =
      -(-(K * K * K) + (S * S * K + K * S * S - S * K * S)) := by
    simp only [tr_neg, tr_sub, tr_add, tr_mul, hS, hK, Mat.mul_neg, Mat.neg_mul, ← Mat.mul_assoc]
    apply ext; intro i j; simp only [add_apply, sub_apply, neg_apply]; grind
  rw [e]
  generalize S * S * S - (S * K * K + K * K * S - K * S * K) = A at *
  generalize -(K * K * K) + (S * S * K + K * S * S - S * K * S) = B at *
  constructor <;> apply ext <;> intro i j
  · have a := congrFun (congrFun h1 i) j; have b := congrFun (congrFun h2 i) j
    simp only [symPart_apply, add_apply, tr_apply, neg_apply] at *; grind
  · have a := congrFun (congrFun h1 i) j; have b := congrFun (congrFun h2 i) j
    simp only [skewPart_apply, add_apply, tr_apply, neg_apply] at *; grind

/-! ## Three by three -/

/-- Build a three by three matrix from its rows. -/
def mat3 (a b c d e f g h k : Rat) : Mat 3 3 := fun i j =>
  if i = 0 then (if j = 0 then a else if j = 1 then b else c)
  else if i = 1 then (if j = 0 then d else if j = 1 then e else f)
  else (if j = 0 then g else if j = 1 then h else k)

theorem ext3 {A B : Mat 3 3} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h20 : A 2 0 = B 2 0)
    (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  apply ext; intro i j
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 1, 0 => exact h10
  | 1, 1 => exact h11
  | 1, 2 => exact h12
  | 2, 0 => exact h20
  | 2, 1 => exact h21
  | 2, 2 => exact h22

theorem sum_three (f : Fin 3 → Rat) : sum f = f 0 + f 1 + f 2 := by
  simp only [sum]
  have h1 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have h2 : (0 : Fin 1).succ.succ = (2 : Fin 3) := rfl
  rw [h1, h2]; grind

theorem mat3_mul (a b c d e f g h k a' b' c' d' e' f' g' h' k' : Rat) :
    mat3 a b c d e f g h k * mat3 a' b' c' d' e' f' g' h' k' =
      mat3 (a * a' + b * d' + c * g') (a * b' + b * e' + c * h') (a * c' + b * f' + c * k')
        (d * a' + e * d' + f * g') (d * b' + e * e' + f * h') (d * c' + e * f' + f * k')
        (g * a' + h * d' + k * g') (g * b' + h * e' + k * h') (g * c' + h * f' + k * k') := by
  apply ext3 <;> simp [mul_apply, sum_three, mat3]

theorem mat3_tr (a b c d e f g h k : Rat) :
    (mat3 a b c d e f g h k)ᵀ = mat3 a d g b e h c f k := by
  apply ext3 <;> simp [mat3]

theorem mat3_one : (1 : Mat 3 3) = mat3 1 0 0 0 1 0 0 0 1 := by
  apply ext3 <;> simp [mat3, one_apply]

namespace ThreeByThree

/-- The matrix `G`. The entries `(2,3)` and `(3,2)` are zero. -/
def G : Mat 3 3 := mat3 (28/25) (-60/25) 0 (21/25) (80/25) 0 (120/25) 0 (125/25)

/-- Its polar factor. -/
def Q : Mat 3 3 := mat3 (16/25) (-15/25) (-12/25) (12/25) (20/25) (-9/25) (15/25) 0 (20/25)

/-- Its symmetric positive definite factor. -/
def H : Mat 3 3 := mat3 4 0 3 0 4 0 3 0 4

theorem polar : IsPolar G Q := by
  refine isPolar_of_orthogonal (H := H) (X := mat3 (4/7) 0 (-3/7) 0 (1/4) 0 (-3/7) 0 (4/7))
    ?_ (mat3_tr _ _ _ _ _ _ _ _ _) ?_ ?_ ?_
  · rw [Q, mat3_tr, mat3_mul, mat3_one]; congr 1 <;> grind
  · intro v
    have e : quad H v = 3 * ((v 0 + v 2) * (v 0 + v 2)) + v 0 * v 0 + 4 * (v 1 * v 1) +
        v 2 * v 2 := by
      simp [quad, sum_three, H, mat3]; grind
    have h1 := sq_nonneg (v 0 + v 2); have h2 := sq_nonneg (v 0)
    have h3 := sq_nonneg (v 1); have h4 := sq_nonneg (v 2)
    rw [e]; grind
  · rw [H, mat3_mul, mat3_one]; congr 1 <;> grind
  · rw [G, Q, H, mat3_mul]; congr 1 <;> grind

/-- `G`, its symmetric part and its skew part all vanish at `(2,3)`, but the skew part of the polar
factor of `G` is `-9/50` there. Indices start at zero in the code. -/
theorem new_axis : G 1 2 = 0 ∧ G 2 1 = 0 ∧ symPart G 1 2 = 0 ∧ skewPart G 1 2 = 0 ∧
    ∀ P, IsPolar G P → skewPart P 1 2 = -9 / 50 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [symPart_apply]; simp [G, mat3]; grind
  · rw [skewPart_apply]; simp [G, mat3]; grind
  · intro P hP
    rw [hP.unique polar, skewPart_apply]; simp [Q, mat3]; grind

/-- The symmetric part of `G`. -/
def S : Mat 3 3 := mat3 (28/25) (-39/50) (12/5) (-39/50) (16/5) 0 (12/5) 0 5

/-- The skew part of `G`. -/
def K : Mat 3 3 := mat3 0 (-81/50) (-12/5) (81/50) 0 0 (12/5) 0 0

theorem symPart_G : symPart G = S := by
  apply ext3 <;> rw [symPart_apply] <;> simp [G, S, mat3] <;> grind

theorem skewPart_G : skewPart G = K := by
  apply ext3 <;> rw [skewPart_apply] <;> simp [G, K, mat3] <;> grind

/-- The cubic coupling term `S² K + K S² - S K S` equals `252/25` at `(2,3)`. This is a different
number from the `-9/50` of the polar factor. -/
theorem coupling_entry : (S * S * K + K * S * S - S * K * S) 1 2 = 252 / 25 := by
  simp only [S, K, mat3_mul, add_apply, sub_apply]; simp [mat3]; grind

/-- One step `(3/2) X - (1/2) X Xᵀ X` on `G` already has a nonzero skew entry at `(2,3)`. -/
theorem step_entry : skewPart (oddPoly [3/2, -1/2] G) 1 2 = -126 / 25 := by
  have e : ∀ i j, oddPoly [3/2, -1/2] G i j = 3/2 * G i j + -1/2 * (G * (Gᵀ * G)) i j := by
    intro i j
    have h : oddPoly [3/2, -1/2] G i j =
      3/2 * oddPow G 0 i j + (-1/2 * oddPow G 1 i j + 0) := rfl
    rw [h, oddPow_succ, oddPow_zero]; grind
  rw [skewPart_apply, e, e]
  simp only [G, mat3_tr, mat3_mul]; simp [mat3]; grind

/-- The cube of the symmetric part alone is nonzero at `(2,3)`. So treating the parts separately
keeps the skew entry at zero, but not the symmetric entry. -/
theorem symmetric_cube_entry : (S * S * S) 1 2 = -54522 / 3125 := by
  simp only [S, mat3_mul]; simp [mat3]; grind

end ThreeByThree

/-- A skew three by three matrix. -/
def skew3 (x y z : Rat) : Mat 3 3 := mat3 0 x y (-x) 0 z (-y) (-z) 0

theorem skew3_of {K : Mat 3 3} (h : Kᵀ = -K) : K = skew3 (K 0 1) (K 0 2) (K 1 2) := by
  have a : ∀ i j, K j i = -K i j := fun i j => congrFun (congrFun h i) j
  have a00 := a 0 0; have a11 := a 1 1; have a22 := a 2 2
  apply ext3 <;> simp [skew3, mat3] <;> first | exact a _ _ | grind

theorem skew3_oddPow (x y z : Rat) :
    ∀ j, oddPow (skew3 x y z) j = (x * x + y * y + z * z) ^ j • skew3 x y z
  | 0 => by rw [oddPow_zero]; apply ext; intro i j; rw [smul_apply]; grind
  | j + 1 => by
      rw [oddPow_succ, skew3_oddPow x y z j, Mat.smul_mul]
      have : skew3 x y z * ((skew3 x y z)ᵀ * skew3 x y z) =
          (x * x + y * y + z * z) • skew3 x y z := by
        simp only [skew3, mat3_tr, mat3_mul]
        apply ext3 <;> simp [mat3] <;> grind
      rw [this]; apply ext; intro a b
      simp only [smul_apply]; rw [Rat.pow_succ]; grind

/-- An odd polynomial of a three by three skew matrix is a multiple of that matrix. -/
theorem skew3_oddPoly (c : List Rat) {K : Mat 3 3} (h : Kᵀ = -K) :
    ∃ t : Rat, oddPoly c K = t • K := by
  rw [skew3_of h]
  refine ⟨sum fun j : Fin c.length => c[j] *
    (K 0 1 * K 0 1 + K 0 2 * K 0 2 + K 1 2 * K 1 2) ^ j.val, ?_⟩
  apply ext; intro a b
  simp only [oddPoly, smul_apply]
  rw [← sum_mul_right]
  exact sum_congr fun j => by rw [skew3_oddPow, smul_apply]; grind

/-- Applying one odd polynomial to the symmetric part and another to the skew part never creates a
skew entry where the three by three matrix has none. -/
theorem separate_channels_keep_zero (c d : List Rat) (A : Mat 3 3) {i j : Fin 3}
    (h : skewPart A i j = 0) :
    skewPart (oddPoly c (symPart A) + oddPoly d (skewPart A)) i j = 0 := by
  have h1 := congrFun (congrFun (oddPoly_symmetric c _ (tr_symPart A)) i) j
  have h2 := congrFun (congrFun (oddPoly_skew d _ (tr_skewPart A)) i) j
  obtain ⟨t, ht⟩ := skew3_oddPoly d (tr_skewPart A)
  have h3 : oddPoly d (skewPart A) i j = 0 := by rw [ht, smul_apply, h]; grind
  rw [skewPart_apply]
  simp only [tr_apply, neg_apply, add_apply] at *; grind

end PolarSubspace
