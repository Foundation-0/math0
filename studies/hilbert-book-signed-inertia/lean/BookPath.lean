import CatZeroCone

noncomputable section
open scoped RealInnerProductSpace
open Classical
namespace HilbertBook
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

structure Seam (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  carrier : Set H
  closed : IsClosed carrier
  zero : 0 ∈ carrier
  add : ∀ {x y}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  scale : ∀ {x} (t : ℝ), 0 ≤ t → x ∈ carrier → t • x ∈ carrier

namespace Seam
variable (Q : Seam H)

theorem attained (x y : H) :
    ∃ p ∈ Q.carrier, ∀ q ∈ Q.carrier, dist x p + dist y p ≤ dist x q + dist y q := by
  let R := dist x 0 + dist y 0
  have hc := (isCompact_closedBall x R).inter_right Q.closed
  have hz : (0 : H) ∈ Metric.closedBall x R ∩ Q.carrier :=
    ⟨Metric.mem_closedBall.mpr (by rw [dist_comm]; exact le_add_of_nonneg_right dist_nonneg), Q.zero⟩
  obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn ⟨0,hz⟩
    (show ContinuousOn (fun p => dist x p + dist y p) _ by fun_prop)
  refine ⟨p,hp.2,fun q hq => ?_⟩
  by_cases e : dist x q ≤ R
  · exact hm ⟨Metric.mem_closedBall.mpr (by rwa [dist_comm]), hq⟩
  exact (hm hz).trans ((le_of_not_ge e).trans (le_add_of_nonneg_right dist_nonneg))

def atQ (x y : H) := (Q.attained x y).choose
def gap (x y : H) := dist x (Q.atQ x y) + dist y (Q.atQ x y)
def low (x y : H) := (‖x‖^2 + ‖y‖^2 - Q.gap x y ^ 2)/2

theorem mem (x y : H) : Q.atQ x y ∈ Q.carrier := (Q.attained x y).choose_spec.1
theorem via (x y : H) {q : H} (hq : q ∈ Q.carrier) :
    Q.gap x y ≤ dist x q + dist y q := (Q.attained x y).choose_spec.2 _ hq
theorem lower (x y : H) : dist x y ≤ Q.gap x y := dist_triangle_right _ _ _
theorem symm (x y : H) : Q.gap x y = Q.gap y x := by
  apply le_antisymm
  · simpa only [gap, add_comm] using Q.via x y (Q.mem y x)
  · simpa only [gap, add_comm] using Q.via y x (Q.mem x y)
theorem onQ {x : H} (hx : x ∈ Q.carrier) (y : H) : Q.gap x y = dist x y := by
  exact le_antisymm (by simpa [dist_comm] using Q.via x y hx) (Q.lower x y)
theorem low_symm (x y : H) : Q.low x y = Q.low y x := by
  rw [low, low, Q.symm, add_comm]
theorem low_on {x : H} (hx : x ∈ Q.carrier) (y : H) : Q.low x y = ⟪x,y⟫ := by
  rw [low, Q.onQ hx, dist_eq_norm, norm_sub_sq_real]; ring

/-- A norm-preserving replacement that increases every seam pairing. -/
def Dominates (t y : H) := ‖t‖ = ‖y‖ ∧ ∀ q ∈ Q.carrier, ⟪y,q⟫ ≤ ⟪t,q⟫

theorem support (x : H) {t y : H} (h : Q.Dominates t y) : Q.low x y ≤ ⟪x,t⟫ := by
  let p := Q.atQ x y
  have he : dist t p ≤ dist y p := by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
      norm_sub_sq_real, norm_sub_sq_real, h.1]
    linarith [h.2 p (Q.mem x y)]
  have hd : dist x t ≤ Q.gap x y :=
    (dist_triangle_right x t p).trans (add_le_add le_rfl he)
  have hu := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_eq_norm, norm_sub_sq_real, h.1] at hu
  unfold low; linarith

theorem low_le (x y : H) : Q.low x y ≤ ⟪x,y⟫ :=
  Q.support x ⟨rfl,fun _ _ => le_rfl⟩

omit [ProperSpace H] in
theorem directional {L K : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 2*t*L ≤ t^2*K) : L ≤ 0 := by
  by_contra! hl
  obtain ⟨t,ht,htk⟩ := exists_pos_mul_lt hl (|K| + L)
  have ht1 : t ≤ 1 := by nlinarith [mul_nonneg (abs_nonneg K) ht.le]
  have hs : t*K < L := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) ht.le]
  nlinarith [h t ht.le ht1, mul_lt_mul_of_pos_left hs ht]

theorem normal {x y p : H} (hp : p ∈ Q.carrier)
    (hm : dist x p + dist y p = Q.gap x y) {q : H} (hq : q ∈ Q.carrier) :
    dist y p * ⟪x-p,q-p⟫ + dist x p * ⟪y-p,q-p⟫ ≤ 0 := by
  let a := dist x p
  let b := dist y p
  apply directional (K := (a+b)*‖q-p‖^2)
  intro t ht ht1
  let r := p + t • (q-p)
  have hr : r ∈ Q.carrier := by
    rw [show r = (1-t) • p + t • q by unfold r; module]
    exact Q.add (Q.scale _ (sub_nonneg.mpr ht1) hp) (Q.scale _ ht hq)
  have he : a+b ≤ dist x r + dist y r := hm.le.trans (Q.via _ _ hr)
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hu : a*b*(a+b) ≤ b*(dist x r)^2 + a*(dist y r)^2 := by
    by_cases hz : a+b = 0
    · rw [hz, mul_zero]; positivity
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz))
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg ha hb) he 2)
      (mul_nonneg ha hb), sq_nonneg (b*dist x r-a*dist y r)]
  have ex (z : H) : dist z r ^ 2 = dist z p ^ 2 - 2*t*⟪z-p,q-p⟫ + t^2*‖q-p‖^2 := by
    rw [dist_eq_norm, show z-r = (z-p)-t • (q-p) by unfold r; abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, dist_eq_norm]; ring
  rw [ex,ex] at hu
  unfold a b at *
  linarith only [hu]
end Seam
end HilbertBook
