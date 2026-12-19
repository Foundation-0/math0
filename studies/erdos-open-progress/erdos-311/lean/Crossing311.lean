import Transfer

/- Erdos #311 six-form relaxation: branch-crossing endpoint.
   Extends the Transfer argument in this study's Lean project with the
   sharper crossing root a_0 = 5/(2(q_0+2)). -/
namespace Crossing311
open Peel Filter
set_option maxHeartbeats 2000000

-- Simultaneous lower bounds on values and divided differences.
def step (n : ℤ) := (if n < 0 then 1077 else 1075) * n / 1000

def floorPair : Poly → ℤ × ℤ
  | [] => (0,0)
  | a::p => let (v,s) := floorPair p
            (a + step v, v + step s)

theorem step_le {q z : ℝ} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
    {n : ℤ} (h : (n : ℝ) ≤ z) : (step n : ℝ) ≤ q*z := by
  have d : 1000 * step n ≤ (if n < 0 then 1077 else 1075) * n := by
    unfold step
    have := Int.emod_nonneg ((if n < 0 then 1077 else 1075)*n) (by decide : (1000 : ℤ) ≠ 0)
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith))
  split at d
  · rename_i hn
    have k : 1000*(step n : ℝ) ≤ 1077*(n : ℝ) := by exact_mod_cast d
    linarith only [k, mul_le_mul_of_nonpos_right u (show (n : ℝ) ≤ 0 by exact_mod_cast hn.le)]
  · rename_i hn
    have k : 1000*(step n : ℝ) ≤ 1075*(n : ℝ) := by exact_mod_cast d
    linarith only [k, mul_le_mul_of_nonneg_right l (show (0 : ℝ) ≤ n by exact_mod_cast le_of_not_gt hn)]

theorem secant {x y : ℝ} (l : 1075 ≤ 1000*x) (u : 1000*y ≤ 1077) (h : x ≤ y)
    (p : Poly) : ((floorPair p).1 : ℝ) ≤ ev x p ∧
    ((floorPair p).2 : ℝ)*(y-x) ≤ ev y p - ev x p := by
  induction p with
  | nil => simp [floorPair, ev]
  | cons a p ih =>
    have v := step_le l (by linarith) ih.1
    have s := step_le (q := y) (by linarith) u (le_refl ((floorPair p).2 : ℝ))
    simp only [floorPair, ev, Int.cast_add]
    constructor
    · exact add_le_add_right v _
    · have t := sub_nonneg.mpr h
      linarith only [mul_le_mul_of_nonneg_right ih.1 t, mul_le_mul_of_nonneg_right s t,
        mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ y by linarith)]

def diff : Poly := [-6000,6000,-6000,-81804,129244,-137682,52318,47098,-14634]

theorem increasing {x y : ℝ} (l : 1075 ≤ 1000*x) (u : 1000*y ≤ 1077) (h : x ≤ y)
    (p : Poly) (ok : 0 ≤ (floorPair p).2) : ev x p ≤ ev y p := by
  have k : (0 : ℝ) ≤ (floorPair p).2 := by exact_mod_cast ok
  exact sub_nonneg.mp ((mul_nonneg k (sub_nonneg.mpr h)).trans (secant l u h p).2)

theorem upper {q c r a : ℝ} (l : 1075 ≤ 1000*q) (ur : 1000*r ≤ 1077)
    (pair : 2*c*(q+2) ≤ 5) (cost : c * ev q denominator ≤ ev q numerator)
    (small : 1000*a ≤ 813) (ha : 0 ≤ a) (b : 5 ≤ 2*a*(r+2))
    (z : ev r numerator ≤ a * ev r denominator) : c ≤ a := by
  have hq : 0 < q := by linarith
  by_cases h : q ≤ r
  · have idn (x : ℝ) : ev x diff = 1000*ev x numerator - 813*ev x denominator := by
      norm_num [diff, numerator, denominator, ev]
      ring
    have inc := increasing l ur h diff (by decide +kernel)
    rw [idn,idn] at inc
    have dv := increasing l ur h denominator (by decide +kernel)
    have pos : 0 < ev q denominator := by norm_num [denominator, ev]; positivity
    apply le_of_mul_le_mul_right _ pos
    linarith only [inc, cost, z, mul_le_mul_of_nonneg_left dv (sub_nonneg.mpr small)]
  · apply le_of_mul_le_mul_right _ (show 0 < q+2 by positivity)
    linarith only [pair,b,mul_le_mul_of_nonneg_left (le_of_not_ge h) ha]

noncomputable def rate : ℝ := 81272134509199891935 / 10^20
noncomputable def cut : ℝ := 1076085075281249684971 / 10^21

theorem decimal {q c : ℝ} (l : 1075 ≤ 1000*q)
    (pair : 2*c*(q+2) ≤ 5) (cost : c * ev q denominator ≤ ev q numerator) :
    c < rate := by
  let a : ℝ := 5/(2*(cut+2))
  have h : c ≤ a := by
    apply upper (r := cut) l _ pair cost <;> norm_num [a,cut,numerator,denominator,ev]
  exact lt_of_le_of_lt h (by norm_num [a,cut,rate])


-- Reuse the Transfer argument through the scalar inequality.
-- This is the same Counts interface, with the sharper endpoint above.
open Finset
theorem fromCounts {q c : ℝ} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
    (m : Counts q c) : c < rate := by
  have hq : 0 < q := by linarith
  have p := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.mul m.rates).mul tendsto_const_nhds)
    (tendsto_const_nhds.add m.negligible) m.pair
  rw [add_zero] at p
  apply decimal l p
  have h := ((m.first.mul_const (q*ev q H)).add
      (m.second.mul_const (ev q G))).add (m.third.mul_const (q*ev q F))
  have g := (m.rates.mul_const (arch q)).const_mul q
  have top := (tendsto_const_nhds (x := q*mass q) |>.add m.negligible).const_mul q
  have lim : q*(c * arch q) +
      (1*(q*ev q H) + (1/2)*ev q G + (1/3)*(q*ev q F)) ≤ q*(q*mass q + 0) := by
    apply le_of_tendsto_of_tendsto (g.add h) top
    filter_upwards [m.cost] with k hk
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left
        (affine l u (m.lengths i).1 (m.lengths i).2 (m.paths i)) (m.positive k i))
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul] at hs
    have eq : (∑ i, m.w k i*q^2*(q-1)*m.s i) = q^2*(q-1)*(∑ i, m.w k i*m.s i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [eq] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left hk hq.le]
  have ha : ev q denominator = 6*q*arch q := by
    norm_num [denominator,arch,A,B,C,D,E,ev]; ring
  have hb : ev q numerator = 6*q^2*mass q - 6*q*ev q H - 3*ev q G - 2*q*ev q F := by
    norm_num [numerator,mass,A,B,C,D,E,H,G,F,ev]; ring
  rw [ha,hb]
  linarith only [lim]

#print axioms upper
#print axioms decimal
#print axioms fromCounts
end Crossing311
