import Scalar
import Tables
import Gap311
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Peel
open Finset
set_option maxHeartbeats 3000000

def H : Poly := [0,4,7,1,11,5]
def G : Poly := [2,-2,2,-2,-9,3,-11,-5]
def F : Poly := [0,0,0,-2,0,-2,-2]

def mass (q : ℝ) := ev q A + ev q B + ev q C + 2*ev q D + ev q E
def arch (q : ℝ) := q^2*ev q A + q*ev q B + ev q C + 2*ev q D + ev q E

theorem weights {q : ℝ} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077) :
    0 ≤ ev q A ∧ 0 ≤ ev q B ∧ 0 ≤ ev q C ∧ 0 ≤ ev q D ∧ 0 ≤ ev q E := by
  have h (p : Poly) (ok : below [] p = true) : 0 ≤ ev q p := by
    simpa [ev] using below_sound l u ok
  exact ⟨h A (by decide +kernel), h B (by decide +kernel), h C (by decide +kernel),
    h D (by decide +kernel), h E (by decide +kernel)⟩

theorem affine {q s : ℝ} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
    {b d : ℕ} (hb : b = 9 ∨ b = 10) (hd : d = 5 ∨ d = 6)
    (tr : Trace q (phases b d) 0 0 0 s) :
    q^(b+d)*(q*ev q H) + q^d*ev q G + q*ev q F ≤ q^2*(q-1)*s := by
  have hnn : 0 ≤ q^2*(q-1) := mul_nonneg (sq_nonneg q) (by linarith)
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
  · apply le_trans _ (mul_le_mul_of_nonneg_left (path9_14 l u tr) hnn)
    norm_num [H,G,F,P9_14,ev]; exact le_of_eq (by ring)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (path9_15 l u tr) hnn)
    norm_num [H,G,F,P9_15,ev]; exact le_of_eq (by ring)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (path10_15 l u tr) hnn)
    norm_num [H,G,F,P10_15,ev]; exact le_of_eq (by ring)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (path10_16 l u tr) hnn)
    norm_num [H,G,F,P10_16,ev]; exact le_of_eq (by ring)

theorem combine {q c s : ℝ} (hq : 0 ≤ q)
    (floor : q*ev q H + (1/2)*ev q G + (1/3)*(q*ev q F) ≤ q^2*(q-1)*s)
    (budget : c*arch q + q*(q-1)*s ≤ q*mass q) :
    c * ev q denominator ≤ ev q numerator := by
  have ha : ev q denominator = 6*q*arch q := by
    norm_num [denominator,arch,A,B,C,D,E,ev]; ring
  have hb : ev q numerator = 6*q^2*mass q - 6*q*ev q H - 3*ev q G - 2*q*ev q F := by
    norm_num [numerator,mass,A,B,C,D,E,H,G,F,ev]; ring
  rw [ha,hb]
  linarith only [floor, mul_le_mul_of_nonneg_left budget hq]

/-- A limiting distribution of prime paths. The mass w at a path of
length j is its probability divided by q^j. -/
structure Profile (q c : ℝ) where
  n : ℕ
  b : Fin n → ℕ
  d : Fin n → ℕ
  w : Fin n → ℝ
  s : Fin n → ℝ
  lengths : ∀ i, (b i = 9 ∨ b i = 10) ∧ (d i = 5 ∨ d i = 6)
  paths : ∀ i, Trace q (phases (b i) (d i)) 0 0 0 (s i)
  positive : ∀ i, 0 ≤ w i
  first : ∑ i, w i * q^(b i + d i) = 1
  second : ∑ i, w i * q^(d i) = 1/2
  third : ∑ i, w i = 1/3
  cost : c*arch q + q*(q-1)*(∑ i, w i * s i) ≤ q*mass q

theorem record_bound {q c : ℝ} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
    (pair : 2*c*(q+2) ≤ 5) (m : Profile q c) : c < bound := by
  apply endpoint l u pair
  apply combine (by linarith) _ m.cost
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left
      (affine l u (m.lengths i).1 (m.lengths i).2 (m.paths i)) (m.positive i))
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul] at h
  rw [m.first, m.second, m.third] at h
  simp only [Finset.mul_sum]
  refine le_trans (le_trans (le_of_eq ?_) h) (le_of_eq ?_)
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

end Peel
