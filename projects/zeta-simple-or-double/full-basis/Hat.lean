import Moments
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder Matrix
noncomputable section
namespace Distinct67.FullBasis
open MarkedMixed MarkedGram

def atom (a b : ℕ) (x : ℝ) := (1-x) * (x^a * (1/2-x)^b)
def betaHalf (a b : ℕ) : ℚ := beta01_q a b * (1/2)^(a+b+1)
def wt (a b : ℕ) := betaHalf a b - betaHalf (a+1) b

theorem int_atom (a b : ℕ) :
    (∫ x in (0:ℝ)..1/2, atom a b x) = (wt a b : ℝ) := by
  have e : atom a b = fun x : ℝ => x^a * (1/2-x)^b - x^(a+1) * (1/2-x)^b := by
    funext x
    unfold atom
    ring
  rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow_mul_sub_pow,
    integral_pow_mul_sub_pow]
  unfold wt betaHalf
  push_cast
  rfl

def line (a b x : ℝ) := (1-x)*(a+b*x)
theorem line_integral (a b : ℝ) :
    (∫ x in (0:ℝ)..1, line a b x) = a/2+b/6 := by
  rw [show line a b = fun x : ℝ => a+(b-a)*x+(-b)*x^2+0*x^3+0*x^4 by
        funext x; unfold line; ring, sd2_poly4]
  ring

def correction (j c : ℕ) (x : ℝ) :=
  (1/2)*atom c j x + (((j:ℝ)+1)⁻¹)*atom c (j+1) x +
    (beta01_q c j : ℝ)*atom 0 (c+j+1) x + (tailC j c : ℝ)*atom 0 (c+j+1+1) x
def markedJ (j c : ℕ) : ℚ :=
  mass j c/2 + slope j c/6 + (1/2)*wt c j + ((j:ℚ)+1)⁻¹*wt c (j+1) +
    beta01_q c j*wt 0 (c+j+1) + tailC j c*wt 0 (c+j+1+1)

theorem marked_hat (j c : ℕ) (hj : j ≠ 0) :
    DeltaG (tap j) (mark c) (1/2) 1 (hatLetter 1 0).kern = (markedJ j c : ℝ) := by
  rw [concentrated j c sd2_hatk_conc, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  let g : ℝ → ℝ := fun x => hat 1 0 x * DdG (tap j) (mark c) (1/2) 1 (fun _ => x)
  have e : ∀ w : Fin 1 → ℝ, (hatLetter 1 0).kern.f 1 w * DdG (tap j) (mark c) (1/2) 1 w = g (w 0) := by
    intro w
    have hw : w = fun _ => w 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [sd2_hatk_f1]
    show hat 1 0 (w 0) * DdG (tap j) (mark c) (1/2) 1 w =
      hat 1 0 (w 0) * DdG (tap j) (mark c) (1/2) 1 (fun _ => w 0)
    rw [← hw]
  have hG : ∀ x : ℝ, ¬(0 < x ∧ x ≤ 1) → g x = 0 := by
    intro x hx
    dsimp only [g]
    rw [sd2_hat_eq, ite_eq_right hx, zero_mul]
  let p := line (mass j c) (slope j c)
  have pc : Continuous p := by unfold p line; fun_prop
  have cc : Continuous (correction j c) := by unfold correction atom; fun_prop
  have hp : ∀ x : ℝ, 0 < x → x ≤ 1/2 → g x = p x + correction j c x := by
    intro x h0 h1
    dsimp only [g, p, line, correction, atom]
    rw [sd2_hat_eq, ite_eq_left ⟨h0, by linarith⟩, marked_point j c hj h0.le]
    unfold gap
    rw [min_eq_left h1]
    ring
  have hq : ∀ x : ℝ, 1/2 < x → x ≤ 1 → g x = p x := by
    intro x h0 h1
    dsimp only [g, p, line]
    rw [sd2_hat_eq, ite_eq_left ⟨by linarith, h1⟩, marked_point j c hj (x := x) (by linarith)]
    unfold gap
    rw [min_eq_right h0.le, sub_self, zero_pow hj, zero_pow (Nat.succ_ne_zero _),
      zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _)]
    ring
  rw [show (fun w => (hatLetter 1 0).kern.f 1 w * DdG (tap j) (mark c) (1/2) 1 w) =
    (fun w => g (w 0)) from funext e,
    sd2_setInt_fin1_split g (fun x => p x + correction j c x) p (pc.add cc) pc hG hp hq,
    intervalIntegral.integral_add (pc.intervalIntegrable _ _) (cc.intervalIntegrable _ _),
    add_right_comm, intervalIntegral.integral_add_adjacent_intervals (pc.intervalIntegrable _ _)
      (pc.intervalIntegrable _ _)]
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (1/2) :=
    fun _ hf => hf.intervalIntegrable _ _
  unfold p correction
  rw [line_integral]
  rw [intervalIntegral.integral_add (hc _ (by unfold atom; fun_prop)) (hc _ (by unfold atom; fun_prop)),
    intervalIntegral.integral_add (hc _ (by unfold atom; fun_prop)) (hc _ (by unfold atom; fun_prop)),
    intervalIntegral.integral_add (hc _ (by unfold atom; fun_prop)) (hc _ (by unfold atom; fun_prop))]
  simp only [intervalIntegral.integral_const_mul, int_atom]
  unfold markedJ
  push_cast
  ring

def plain (j : ℕ) (x : ℝ) :=
  (1-x)*((1/2-x+x^2/2-x^2)+(1-x)*(1/2*(1/((j:ℝ)+1))))
def plainR (j : ℕ) (x : ℝ) :=
  ((2:ℝ)^j/2)*atom 0 j x + (2^(j+1)/2/((j:ℝ)+1))*atom 0 (j+1) x
def plainJ (j : ℕ) : ℚ :=
  1/24 + 1/6/((j:ℚ)+1) - (2^j/2*wt 0 j + 2^(j+1)/2/((j:ℚ)+1)*wt 0 (j+1))

theorem plain_hat (j : ℕ) (hj : j ≠ 0) :
    Delta (Polynomial.X ^ j) (1/2) 1 (hatLetter 1 0).kern = (plainJ j : ℝ) := by
  have pc : Continuous (plain j) := by unfold plain; fun_prop
  have rc : Continuous (plainR j) := by unfold plainR atom; fun_prop
  have ip : (∫ x in (0:ℝ)..1, plain j x) = 1/24 + 1/6/((j:ℝ)+1) := by
    let d : ℝ := 1/2/((j:ℝ)+1)
    rw [show plain j = fun x : ℝ => (1/2+d)+(-3/2-2*d)*x+(1/2+d)*x^2+1/2*x^3+0*x^4 by
      funext x; unfold plain d; ring, sd2_poly4]
    unfold d
    ring
  rw [sd2_Delta_hat j hj (fun x => plain j x - plainR j x) (plain j) (pc.sub rc) pc
    (fun x _ _ => by
      simp only [mul_zero, sub_zero, one_pow, plain, plainR, atom, pow_zero, one_mul]
      rw [show 1-2*x = 2*(1/2-x) by ring, mul_pow, mul_pow]
      ring)
    (fun x _ _ => by simp [plain]),
    intervalIntegral.integral_sub (pc.intervalIntegrable _ _) (rc.intervalIntegrable _ _),
    sub_add_eq_add_sub, intervalIntegral.integral_add_adjacent_intervals (pc.intervalIntegrable _ _)
      (pc.intervalIntegrable _ _), ip]
  unfold plainR
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by unfold atom; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold atom; fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_atom, int_atom]
  unfold plainJ
  push_cast
  rfl

def A : DetectorSpec → ℚ
  | .std j => 1/2+1/2*(1/((j:ℚ)+1))
  | .mk1 j c => mass j c
def B : DetectorSpec → ℚ
  | .std j => plainJ j
  | .mk1 j c => markedJ j c
def response (s : DetectorSpec) (t : ℚ) := (1-t)*A s - t*B s

theorem bridge (s : DetectorSpec) (hs : specValid s) (t : ℚ) :
    DeltaSpec s (1/2) 1 (lpKern sd2_L (sd2_v t)) = (response s t : ℝ) := by
  rw [sd2_lpKern_v, DeltaSpec_add_kern hs (by norm_num) one_pos (Kern.regular_one.smul _)
    ((Letter.kern_regular sd2_hat_reg).smul _), DeltaSpec_smul_kern, DeltaSpec_smul_kern]
  cases s with
  | std j =>
    have hj := Nat.one_le_iff_ne_zero.mp (show 1 ≤ j from hs)
    simp only [DeltaSpec, sd2_Delta_one j hj, plain_hat j hj, response, A, B]
    push_cast
    ring
  | mk1 j c =>
    have hj := Nat.one_le_iff_ne_zero.mp (show 1 ≤ j ∧ 1 ≤ c from hs).1
    change (1-(t:ℝ)) * DeltaG (tap j) (mark c) (1/2) 1 1 +
      (-t:ℝ) * DeltaG (tap j) (mark c) (1/2) 1 (hatLetter 1 0).kern = _
    rw [marked_one j c hj, marked_hat j c hj]
    simp only [response, A, B]
    push_cast
    ring
end Distinct67.FullBasis
end
