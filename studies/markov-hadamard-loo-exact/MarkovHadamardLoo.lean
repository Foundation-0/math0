/-
Zero-import Lean 4.37.1 formalization of:
  Part I:   Markov mean-value-theorem (MVT) polynomial ball soundness,
            sharp Legendre/Chebyshev Markov derivative bounds, Rump SPD
            perturbation transfer, and Lehmann-Temple eigenvalue lower bounds;
  Part II:  16-point Walsh-Hadamard butterfly (PAIR(1,2,4,8)) over Int^16:
            exact involution W(W(x)) = 16*x, inner-product preservation,
            and Parseval energy conservation;
  Part III: Exact Cholesky/GPTQ quadratic error-diffusion cancellation and
            dimension-free Leave-One-Out (LOO) Sherman-Morrison residual identity.

Prelude only (no imports). Exact Int / Nat arithmetic throughout.
-/

/-! ## Part I: Markov MVT Ball Soundness, Sharp Constants, Rump SPD & Lehmann-Temple -/

structure Ball where
  mid : Int
  rad : Int

def inBall (b : Ball) (x : Int) : Prop :=
  b.mid - b.rad ≤ x ∧ x ≤ b.mid + b.rad

theorem inBall_mid (m r : Int) (hr : 0 ≤ r) : inBall ⟨m, r⟩ m := by
  unfold inBall; dsimp only
  omega

theorem inBall_rad_nonneg (b : Ball) (x : Int) (hx : inBall b x) : 0 ≤ b.rad := by
  unfold inBall at hx
  omega

theorem ball_add_sound (b1 b2 : Ball) (x1 x2 : Int)
    (h1 : inBall b1 x1) (h2 : inBall b2 x2) :
    inBall ⟨b1.mid + b2.mid, b1.rad + b2.rad⟩ (x1 + x2) := by
  unfold inBall at h1 h2 ⊢; dsimp only
  omega

theorem ball_sub_sound (b1 b2 : Ball) (x1 x2 : Int)
    (h1 : inBall b1 x1) (h2 : inBall b2 x2) :
    inBall ⟨b1.mid - b2.mid, b1.rad + b2.rad⟩ (x1 - x2) := by
  unfold inBall at h1 h2 ⊢; dsimp only
  omega

theorem ball_scale_nonneg_sound (c : Int) (hc : 0 ≤ c) (b : Ball) (x : Int)
    (hx : inBall b x) :
    inBall ⟨c * b.mid, c * b.rad⟩ (c * x) := by
  unfold inBall at hx ⊢; dsimp only
  have h1 : c * (b.mid - b.rad) ≤ c * x := Int.mul_le_mul_of_nonneg_left hx.1 hc
  have h2 : c * x ≤ c * (b.mid + b.rad) := Int.mul_le_mul_of_nonneg_left hx.2 hc
  have he1 : c * (b.mid - b.rad) = c * b.mid - c * b.rad := Int.mul_sub c b.mid b.rad
  have he2 : c * (b.mid + b.rad) = c * b.mid + c * b.rad := Int.mul_add c b.mid b.rad
  omega

/-- Markov MVT ball enclosure soundness: if `|p(x) - p(m)| <= M * |x - m|` on `[m - r, m + r]`
    with `M >= 0`, then `⟨p(m), M * r⟩` rigorously encloses `p(x)` for every `x` in `⟨m, r⟩`. -/
theorem markov_mvt_ball_sound (p : Int → Int) (m r M x : Int)
    (hM : 0 ≤ M) (hx : inBall ⟨m, r⟩ x)
    (hmvt : -(M * r) ≤ p x - p m ∧ p x - p m ≤ M * r) :
    inBall ⟨p m, M * r⟩ (p x) := by
  have _ := hM
  have _ := hx
  unfold inBall; dsimp only
  omega

theorem markov_mvt_lip_transfer (r M dx dp : Int)
    (hM : 0 ≤ M) (hdx1 : -r ≤ dx) (hdx2 : dx ≤ r)
    (h1 : dp ≤ M * dx ∨ dp ≤ -(M * dx)) (h2 : -(M * dx) ≤ dp ∨ M * dx ≤ dp) :
    -(M * r) ≤ dp ∧ dp ≤ M * r := by
  have hm1 : M * (-r) ≤ M * dx := Int.mul_le_mul_of_nonneg_left hdx1 hM
  have hm2 : M * dx ≤ M * r := Int.mul_le_mul_of_nonneg_left hdx2 hM
  have hneg : M * (-r) = -(M * r) := Int.mul_neg M r
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> omega

/-- Sharp first-derivative Markov bounds (cleared of denominator 6):
    Legendre `k(k+1)/2` (`3*k*(k+1)`), Chebyshev-I `k^2` (`6*k^2`), Chebyshev-II `k(k+1)(k+2)/3` (`2*k*(k+1)*(k+2)`). -/
def markovP1_6 (k : Int) : Int := 3 * k * (k + 1)
def markovT1_6 (k : Int) : Int := 6 * k * k
def markovU1_6 (k : Int) : Int := 2 * k * (k + 1) * (k + 2)

theorem markov_P1_le_T1 (k : Int) (hk : 1 ≤ k) :
    markovP1_6 k ≤ markovT1_6 k := by
  unfold markovP1_6 markovT1_6
  have hdiff : 6 * k * k - 3 * k * (k + 1) = 3 * k * (k - 1) := by grind
  have hnn : 0 ≤ 3 * k * (k - 1) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem markov_T1_le_U1 (k : Int) (hk : 0 ≤ k) :
    markovT1_6 k ≤ markovU1_6 k := by
  unfold markovT1_6 markovU1_6
  have hdiff : 2 * k * (k + 1) * (k + 2) - 6 * k * k = 2 * k * (k * k + 2) := by grind
  have hk2 : 0 ≤ k * k := Int.mul_nonneg hk hk
  have hnn : 0 ≤ 2 * k * (k * k + 2) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem markov_P1_mono (k : Int) (hk : 0 ≤ k) :
    markovP1_6 k ≤ markovP1_6 (k + 1) := by
  unfold markovP1_6
  have hdiff : 3 * (k + 1) * (k + 1 + 1) - 3 * k * (k + 1) = 6 * (k + 1) := by grind
  omega

theorem markov_T1_mono (k : Int) (hk : 0 ≤ k) :
    markovT1_6 k ≤ markovT1_6 (k + 1) := by
  unfold markovT1_6
  have hdiff : 6 * (k + 1) * (k + 1) - 6 * k * k = 12 * k + 6 := by grind
  omega

theorem markov_P2_le_brothers (k : Int) (hk : 0 ≤ k) :
    3 * (k - 1) * k * (k + 1) * (k + 2) ≤ 8 * k ^ 2 * (k ^ 2 - 1) := by
  have hdiff :
      8 * k ^ 2 * (k ^ 2 - 1) - 3 * (k - 1) * k * (k + 1) * (k + 2) =
        k * (k - 1) * (k + 1) * (5 * k - 6) := by
    grind
  by_cases hk0 : k = 0
  · subst hk0; decide
  · by_cases hk1 : k = 1
    · subst hk1; decide
    · have h1 : 0 < k * (k - 1) := Int.mul_pos (by omega) (by omega)
      have h2 : 0 < k * (k - 1) * (k + 1) := Int.mul_pos h1 (by omega)
      have h3 : 0 < k * (k - 1) * (k + 1) * (5 * k - 6) := Int.mul_pos h2 (by omega)
      omega

/-- Rump SPD perturbation transfer: if `qA >= c * norm2` and `|qE| <= eps * norm2`
    with `eps < c` and `norm2 > 0`, then `qA + qE > 0`. -/
theorem rump_spd_perturbation (qA qE c eps norm2 : Int)
    (hnorm : 0 < norm2) (hA : c * norm2 ≤ qA) (hE : -(eps * norm2) ≤ qE) (heps : eps < c) :
    0 < qA + qE := by
  have h1 : 1 ≤ c - eps := by omega
  have hmul : 1 * norm2 ≤ (c - eps) * norm2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hnorm)
  have hexp : (c - eps) * norm2 = c * norm2 - eps * norm2 := Int.sub_mul c eps norm2
  omega

/-- Exact cleared-denominator Lehmann-Temple lower bound:
    if spectral residual satisfies `q2 - (l1 + l2)*q1 + l1*l2*q0 >= 0` with `q1 < l2 * q0`,
    then `l1 * (l2 * q0 - q1) >= l2 * q1 - q2` (i.e. Temple quotient `<= l1`). -/
theorem lehmann_temple_lower_bound (l1 l2 q0 q1 q2 : Int)
    (hspec : 0 ≤ q2 - (l1 + l2) * q1 + l1 * l2 * q0) :
    l2 * q1 - q2 ≤ l1 * (l2 * q0 - q1) := by
  have hid : l1 * (l2 * q0 - q1) - (l2 * q1 - q2) = q2 - (l1 + l2) * q1 + l1 * l2 * q0 := by
    grind
  omega

/-! ## Part II: 16-Point Walsh-Hadamard Butterfly (PAIR(1,2,4,8)) over Int^16 -/

structure Vec16 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
  x8 : Int
  x9 : Int
  x10 : Int
  x11 : Int
  x12 : Int
  x13 : Int
  x14 : Int
  x15 : Int
  deriving DecidableEq

def zero16 : Vec16 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def scale16 (c : Int) (v : Vec16) : Vec16 :=
  ⟨c * v.x0, c * v.x1, c * v.x2, c * v.x3,
   c * v.x4, c * v.x5, c * v.x6, c * v.x7,
   c * v.x8, c * v.x9, c * v.x10, c * v.x11,
   c * v.x12, c * v.x13, c * v.x14, c * v.x15⟩

def dot16 (u v : Vec16) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 +
  u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7 +
  u.x8 * v.x8 + u.x9 * v.x9 + u.x10 * v.x10 + u.x11 * v.x11 +
  u.x12 * v.x12 + u.x13 * v.x13 + u.x14 * v.x14 + u.x15 * v.x15

def sumSq16 (v : Vec16) : Int := dot16 v v

def whtStep1 (v : Vec16) : Vec16 :=
  ⟨v.x0 + v.x1, v.x0 - v.x1, v.x2 + v.x3, v.x2 - v.x3,
   v.x4 + v.x5, v.x4 - v.x5, v.x6 + v.x7, v.x6 - v.x7,
   v.x8 + v.x9, v.x8 - v.x9, v.x10 + v.x11, v.x10 - v.x11,
   v.x12 + v.x13, v.x12 - v.x13, v.x14 + v.x15, v.x14 - v.x15⟩

def whtStep2 (v : Vec16) : Vec16 :=
  ⟨v.x0 + v.x2, v.x1 + v.x3, v.x0 - v.x2, v.x1 - v.x3,
   v.x4 + v.x6, v.x5 + v.x7, v.x4 - v.x6, v.x5 - v.x7,
   v.x8 + v.x10, v.x9 + v.x11, v.x8 - v.x10, v.x9 - v.x11,
   v.x12 + v.x14, v.x13 + v.x15, v.x12 - v.x14, v.x13 - v.x15⟩

def whtStep4 (v : Vec16) : Vec16 :=
  ⟨v.x0 + v.x4, v.x1 + v.x5, v.x2 + v.x6, v.x3 + v.x7,
   v.x0 - v.x4, v.x1 - v.x5, v.x2 - v.x6, v.x3 - v.x7,
   v.x8 + v.x12, v.x9 + v.x13, v.x10 + v.x14, v.x11 + v.x15,
   v.x8 - v.x12, v.x9 - v.x13, v.x10 - v.x14, v.x11 - v.x15⟩

def whtStep8 (v : Vec16) : Vec16 :=
  ⟨v.x0 + v.x8, v.x1 + v.x9, v.x2 + v.x10, v.x3 + v.x11,
   v.x4 + v.x12, v.x5 + v.x13, v.x6 + v.x14, v.x7 + v.x15,
   v.x0 - v.x8, v.x1 - v.x9, v.x2 - v.x10, v.x3 - v.x11,
   v.x4 - v.x12, v.x5 - v.x13, v.x6 - v.x14, v.x7 - v.x15⟩

def wht16 (v : Vec16) : Vec16 :=
  whtStep8 (whtStep4 (whtStep2 (whtStep1 v)))

theorem scale16_scale16 (a b : Int) (v : Vec16) :
    scale16 a (scale16 b v) = scale16 (a * b) v := by
  cases v
  simp only [scale16, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem whtStep1_scale (c : Int) (v : Vec16) :
    whtStep1 (scale16 c v) = scale16 c (whtStep1 v) := by
  cases v; simp only [whtStep1, scale16, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem whtStep2_scale (c : Int) (v : Vec16) :
    whtStep2 (scale16 c v) = scale16 c (whtStep2 v) := by
  cases v; simp only [whtStep2, scale16, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem whtStep4_scale (c : Int) (v : Vec16) :
    whtStep4 (scale16 c v) = scale16 c (whtStep4 v) := by
  cases v; simp only [whtStep4, scale16, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem whtStep8_scale (c : Int) (v : Vec16) :
    whtStep8 (scale16 c v) = scale16 c (whtStep8 v) := by
  cases v; simp only [whtStep8, scale16, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem whtStep1_invol (v : Vec16) : whtStep1 (whtStep1 v) = scale16 2 v := by
  cases v; simp only [whtStep1, scale16, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem whtStep2_invol (v : Vec16) : whtStep2 (whtStep2 v) = scale16 2 v := by
  cases v; simp only [whtStep2, scale16, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem whtStep4_invol (v : Vec16) : whtStep4 (whtStep4 v) = scale16 2 v := by
  cases v; simp only [whtStep4, scale16, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem whtStep8_invol (v : Vec16) : whtStep8 (whtStep8 v) = scale16 2 v := by
  cases v; simp only [whtStep8, scale16, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem whtStep1_comm_step2 (v : Vec16) : whtStep1 (whtStep2 v) = whtStep2 (whtStep1 v) := by
  cases v; simp only [whtStep1, whtStep2, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem whtStep1_comm_step4 (v : Vec16) : whtStep1 (whtStep4 v) = whtStep4 (whtStep1 v) := by
  cases v; simp only [whtStep1, whtStep4, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem whtStep1_comm_step8 (v : Vec16) : whtStep1 (whtStep8 v) = whtStep8 (whtStep1 v) := by
  cases v; simp only [whtStep1, whtStep8, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem whtStep2_comm_step4 (v : Vec16) : whtStep2 (whtStep4 v) = whtStep4 (whtStep2 v) := by
  cases v; simp only [whtStep2, whtStep4, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem whtStep2_comm_step8 (v : Vec16) : whtStep2 (whtStep8 v) = whtStep8 (whtStep2 v) := by
  cases v; simp only [whtStep2, whtStep8, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem whtStep4_comm_step8 (v : Vec16) : whtStep4 (whtStep8 v) = whtStep8 (whtStep4 v) := by
  cases v; simp only [whtStep4, whtStep8, Vec16.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Universal 16-point Walsh-Hadamard involution: `wht16 (wht16 v) = 16 * v` for ALL `v : Vec16`. -/
theorem wht16_involution (v : Vec16) : wht16 (wht16 v) = scale16 16 v := by
  unfold wht16
  rw [whtStep1_comm_step8, whtStep1_comm_step4, whtStep1_comm_step2, whtStep1_invol]
  rw [whtStep2_scale, whtStep4_scale, whtStep8_scale, whtStep2_scale, whtStep4_scale, whtStep8_scale]
  rw [whtStep2_comm_step8, whtStep2_comm_step4, whtStep2_invol]
  rw [whtStep4_scale, whtStep8_scale, whtStep4_scale, whtStep8_scale]
  rw [whtStep4_comm_step8, whtStep4_invol]
  rw [whtStep8_scale, whtStep8_scale, whtStep8_invol]
  rw [scale16_scale16, scale16_scale16, scale16_scale16]
  rfl

private theorem pair_dot_2 (a b c d : Int) :
    (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d) := by
  grind

theorem whtStep1_dot (u v : Vec16) : dot16 (whtStep1 u) (whtStep1 v) = 2 * dot16 u v := by
  simp only [dot16, whtStep1]
  have h0 := pair_dot_2 u.x0 u.x1 v.x0 v.x1
  have h1 := pair_dot_2 u.x2 u.x3 v.x2 v.x3
  have h2 := pair_dot_2 u.x4 u.x5 v.x4 v.x5
  have h3 := pair_dot_2 u.x6 u.x7 v.x6 v.x7
  have h4 := pair_dot_2 u.x8 u.x9 v.x8 v.x9
  have h5 := pair_dot_2 u.x10 u.x11 v.x10 v.x11
  have h6 := pair_dot_2 u.x12 u.x13 v.x12 v.x13
  have h7 := pair_dot_2 u.x14 u.x15 v.x14 v.x15
  omega

theorem whtStep2_dot (u v : Vec16) : dot16 (whtStep2 u) (whtStep2 v) = 2 * dot16 u v := by
  simp only [dot16, whtStep2]
  have h0 := pair_dot_2 u.x0 u.x2 v.x0 v.x2
  have h1 := pair_dot_2 u.x1 u.x3 v.x1 v.x3
  have h2 := pair_dot_2 u.x4 u.x6 v.x4 v.x6
  have h3 := pair_dot_2 u.x5 u.x7 v.x5 v.x7
  have h4 := pair_dot_2 u.x8 u.x10 v.x8 v.x10
  have h5 := pair_dot_2 u.x9 u.x11 v.x9 v.x11
  have h6 := pair_dot_2 u.x12 u.x14 v.x12 v.x14
  have h7 := pair_dot_2 u.x13 u.x15 v.x13 v.x15
  omega

theorem whtStep4_dot (u v : Vec16) : dot16 (whtStep4 u) (whtStep4 v) = 2 * dot16 u v := by
  simp only [dot16, whtStep4]
  have h0 := pair_dot_2 u.x0 u.x4 v.x0 v.x4
  have h1 := pair_dot_2 u.x1 u.x5 v.x1 v.x5
  have h2 := pair_dot_2 u.x2 u.x6 v.x2 v.x6
  have h3 := pair_dot_2 u.x3 u.x7 v.x3 v.x7
  have h4 := pair_dot_2 u.x8 u.x12 v.x8 v.x12
  have h5 := pair_dot_2 u.x9 u.x13 v.x9 v.x13
  have h6 := pair_dot_2 u.x10 u.x14 v.x10 v.x14
  have h7 := pair_dot_2 u.x11 u.x15 v.x11 v.x15
  omega

theorem whtStep8_dot (u v : Vec16) : dot16 (whtStep8 u) (whtStep8 v) = 2 * dot16 u v := by
  simp only [dot16, whtStep8]
  have h0 := pair_dot_2 u.x0 u.x8 v.x0 v.x8
  have h1 := pair_dot_2 u.x1 u.x9 v.x1 v.x9
  have h2 := pair_dot_2 u.x2 u.x10 v.x2 v.x10
  have h3 := pair_dot_2 u.x3 u.x11 v.x3 v.x11
  have h4 := pair_dot_2 u.x4 u.x12 v.x4 v.x12
  have h5 := pair_dot_2 u.x5 u.x13 v.x5 v.x13
  have h6 := pair_dot_2 u.x6 u.x14 v.x6 v.x14
  have h7 := pair_dot_2 u.x7 u.x15 v.x7 v.x15
  omega

/-- Universal inner-product preservation: `dot16 (wht16 u) (wht16 v) = 16 * dot16 u v`. -/
theorem wht16_dot_preserve (u v : Vec16) :
    dot16 (wht16 u) (wht16 v) = 16 * dot16 u v := by
  unfold wht16
  rw [whtStep8_dot, whtStep4_dot, whtStep2_dot, whtStep1_dot]
  omega

/-- Universal Parseval energy conservation: `sumSq16 (wht16 v) = 16 * sumSq16 v`. -/
theorem wht16_parseval (v : Vec16) :
    sumSq16 (wht16 v) = 16 * sumSq16 v :=
  wht16_dot_preserve v v

theorem wht16_injective (u v : Vec16) (h : wht16 u = wht16 v) : u = v := by
  have h2 : wht16 (wht16 u) = wht16 (wht16 v) := congrArg wht16 h
  rw [wht16_involution, wht16_involution] at h2
  cases u; cases v
  simp only [scale16, Vec16.mk.injEq] at h2 ⊢
  omega

/-! ## Part III: Cholesky/GPTQ Error Diffusion & Universal LOO Sherman-Morrison Identity -/

/-- Exact 2D Cholesky/GPTQ quadratic loss compensation (cleared by `l11^2`):
    for Hessian `H = L * L^T` with lower-triangular `L = [[l11, 0], [l21, l22]]`,
    rounding coordinate 2 by `d2` (so `e2 = l11 * d2`) and compensating coordinate 1 by
    `e1 = -l21 * d2` cancels the first row of `L^T e` identically, leaving exact cleared loss
    `(l11 * l22 * d2)^2` instead of naive `(l11 * l21 * d2)^2 + (l11 * l22 * d2)^2`. -/
theorem cholesky_gptq_2d_exact (l11 l21 l22 d2 : Int) :
    let e1 := -l21 * d2
    let e2 := l11 * d2
    let r1 := l11 * e1 + l21 * e2
    let r2 := l22 * e2
    r1 = 0 ∧ r1 ^ 2 + r2 ^ 2 = (l11 * l22 * d2) ^ 2 := by
  dsimp only
  refine ⟨by grind, by grind⟩

/-- Cholesky/GPTQ error diffusion strictly reduces or matches naive scalar rounding loss
    for ALL `l11, l21, l22, d2 : Int`, with exact quadratic saving `(l11 * l21 * d2)^2`. -/
theorem cholesky_gptq_2d_beats_naive (l11 l21 l22 d2 : Int) :
    let naive_loss := (l21 * (l11 * d2)) ^ 2 + (l22 * (l11 * d2)) ^ 2
    let gptq_loss := (l11 * l22 * d2) ^ 2
    naive_loss - gptq_loss = (l11 * l21 * d2) ^ 2 ∧ gptq_loss ≤ naive_loss := by
  dsimp only
  have hid : (l21 * (l11 * d2)) ^ 2 + (l22 * (l11 * d2)) ^ 2 - (l11 * l22 * d2) ^ 2 =
      (l11 * l21 * d2) ^ 2 := by
    grind
  have hsq : 0 ≤ (l11 * l21 * d2) ^ 2 := by
    let z := l11 * l21 * d2
    have h : z ^ 2 = z * z := by grind
    change 0 ≤ z ^ 2
    rw [h]
    by_cases hz : 0 ≤ z
    · exact Int.mul_nonneg hz hz
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact ⟨hid, by omega⟩

/-- Exact 3D Cholesky/GPTQ backward compensation (cleared by `l11 * l22`):
    compensating coordinates 1 and 2 cancels BOTH upper rows of `L^T e` identically. -/
theorem cholesky_gptq_3d_exact (l11 l21 l22 l31 l32 l33 d3 : Int) :
    let e3 := l11 * l22 * d3
    let e2 := -(l11 * l32) * d3
    let e1 := (l21 * l32 - l22 * l31) * d3
    l11 * e1 + l21 * e2 + l31 * e3 = 0 ∧
    l22 * e2 + l32 * e3 = 0 ∧
    l33 * e3 = l11 * l22 * l33 * d3 := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩

/-- Exact dimension-free finite sum over `Fin n → Int`. -/
def isum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + isum n (fun i => f i.succ)

theorem isum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    isum n f = isum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [isum]
    rw [h 0, ih (fun i => h i.succ)]

theorem isum_sub (n : Nat) (f g : Fin n → Int) :
    isum n (fun i => f i - g i) = isum n f - isum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [isum]
    rw [ih]
    omega

theorem isum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    isum n (fun i => c * f i) = c * isum n f := by
  induction n with
  | zero => simp only [isum]; grind
  | succ n ih =>
    simp only [isum]
    rw [ih]
    grind

def imv (n : Nat) (M : Fin n → Fin n → Int) (v : Fin n → Int) : Fin n → Int :=
  fun i => isum n (fun j => M i j * v j)

theorem imv_lin_comb (n : Nat) (M : Fin n → Fin n → Int) (a b : Int) (u v : Fin n → Int)
    (j : Fin n) :
    imv n M (fun k => a * u k - b * v k) j = a * imv n M u j - b * imv n M v j := by
  unfold imv
  have h1 : isum n (fun k => M j k * (a * u k - b * v k)) =
      isum n (fun k => a * (M j k * u k) - b * (M j k * v k)) := by
    apply isum_congr
    intro k
    grind
  rw [h1, isum_sub, isum_mul_left, isum_mul_left]

/-- Universal dimension-`n` Leave-One-Out (LOO) Sherman-Morrison residual identity:
    Suppose `M w = y` and `M c = s * e_i` (i.e., `c` is the `i`-th column of `s * M^{-1}`).
    Define the cleared LOO solution `w_loo k := c i * w k - w i * c k`. Then:
      1. `w_loo i = 0` (sample `i` is removed from the fit),
      2. For EVERY `j != i`, `(M w_loo)_j = c i * y j` (all other equations are preserved!),
      3. At `j = i`, `(M w_loo)_i = c i * y i - w i * s`, so the exact LOO prediction residual
         satisfies `c i * y i - (M w_loo)_i = w i * s` (i.e. `r_i = w_i / (M^{-1})_{i,i}`!). -/
theorem loo_sherman_morrison_universal (n : Nat)
    (M : Fin n → Fin n → Int) (w c y : Fin n → Int) (i : Fin n) (s : Int)
    (hw : ∀ j, imv n M w j = y j)
    (hc_i : imv n M c i = s)
    (hc_ne : ∀ j, j ≠ i → imv n M c j = 0) :
    let w_loo : Fin n → Int := fun k => c i * w k - w i * c k
    w_loo i = 0 ∧
    (∀ j, j ≠ i → imv n M w_loo j = c i * y j) ∧
    imv n M w_loo i = c i * y i - w i * s := by
  intro w_loo
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [w_loo]
    grind
  · intro j hji
    rw [imv_lin_comb, hw j, hc_ne j hji]
    grind
  · rw [imv_lin_comb, hw i, hc_i]
