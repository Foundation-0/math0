module

public import Erdos311.Peel
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

namespace Peel
open Filter Finset
open scoped Topology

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
