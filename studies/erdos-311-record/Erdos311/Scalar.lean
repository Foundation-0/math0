module

public import Erdos311.Paths

@[expose] public section

namespace Peel
set_option maxHeartbeats 2000000

theorem endpoint {q c : ℝ} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
    (pair : 2*c*(q+2) ≤ 5) (h : c * ev q denominator ≤ ev q numerator) :
    c < bound := by
  have hq : 0 < q := by linarith
  by_contra! hc
  have he : q ≤ edge := by
    have h0 := mul_le_mul_of_nonneg_right hc (show 0 ≤ q+2 by positivity)
    unfold bound at h0
    unfold edge
    linarith only [h0,pair]
  have hpos : 0 < ev q denominator := by
    norm_num [denominator, ev]
    positivity
  have hk : 0 ≤ ev q quotient := by
    simpa only [ev] using (below_sound l u (p := []) (r := quotient) (by decide +kernel))
  have hp : 0 ≤ (edge-q)*ev q quotient := mul_nonneg (sub_nonneg.mpr he) hk
  have hneg : 0 ≤ ev q numerator - bound * ev q denominator :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hc hpos.le).trans h)
  have key : (100000000000000000*10000000000000000000^8)*(ev q numerator - bound*ev q denominator)
      + 10000000000000000000*(edge-q)*ev q quotient = -4148842198711511626037085525620084326433085388688573035154598456109692087474526447563465546067707892818803998804144345035319088814579731349976212059089256 := by
    norm_num [bound, edge, quotient, numerator, denominator, ev]
    ring
  linarith only [key,hp,hneg]

end Peel
