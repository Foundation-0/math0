import Peel
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.OrderClosed

namespace Peel
open Filter Finset
open scoped Topology

/-- A sequence of weighted prime counts. No distributional limit on individual
paths is assumed. The input is the three asymptotic crossing counts, the
averaged gaps in the two spacing inequalities, and the legal prime paths. -/
structure Counts (q c : ℝ) where
  n : ℕ
  b : Fin n → ℕ
  d : Fin n → ℕ
  w : ℕ → Fin n → ℝ
  s : Fin n → ℝ
  lengths : ∀ i, (b i = 9 ∨ b i = 10) ∧ (d i = 5 ∨ d i = 6)
  paths : ∀ i, Trace q (phases (b i) (d i)) 0 0 0 (s i)
  positive : ∀ k i, 0 ≤ w k i
  first : Tendsto (fun k => ∑ i, w k i * q^(b i + d i)) atTop (𝓝 1)
  second : Tendsto (fun k => ∑ i, w k i * q^(d i)) atTop (𝓝 (1/2))
  third : Tendsto (fun k => ∑ i, w k i) atTop (𝓝 (1/3))
  rate : ℕ → ℝ
  rates : Tendsto rate atTop (𝓝 c)
  slack : ℕ → ℝ
  negligible : Tendsto slack atTop (𝓝 0)
  pair : ∀ᶠ k in atTop, 2 * rate k * (q+2) ≤ 5 + slack k
  cost : ∀ᶠ k in atTop, rate k * arch q + q*(q-1)*(∑ i, w k i * s i) ≤ q*mass q + slack k

theorem limit_record {q c : ℝ} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
    (m : Counts q c) : c < bound := by
  have hq : 0 < q := by linarith
  have p := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.mul m.rates).mul tendsto_const_nhds)
    (tendsto_const_nhds.add m.negligible) m.pair
  rw [add_zero] at p
  apply endpoint l u p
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

end Peel
