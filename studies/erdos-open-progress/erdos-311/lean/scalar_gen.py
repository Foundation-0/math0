"""Generate the exact polynomial division used by the Lean endpoint lemma."""
import json
from pathlib import Path
base = Path(__file__).resolve().parent
data = json.loads((base.parent/'certificate.json').read_text())
a,b = data['bound']
r,_,s = data['bracket']
cs = [b*u-a*v for u,v in zip(data['num']+[0],data['den'])]
ds = []
for i,t in enumerate(cs[:0:-1]):
    ds.append(t * s**i + (r*ds[-1] if ds else 0))
quo = [v*s**j for j,v in enumerate(ds[::-1])]
gap = -(cs[0]*s**8 + r*ds[-1])
(base/'Scalar.lean').write_text(f'''import Paths

namespace Peel
set_option maxHeartbeats 2000000

noncomputable def bound : ℝ := {a}/{b}
noncomputable def edge : ℝ := {r}/{s}
def numerator : Poly := {data['num']}
def denominator : Poly := {data['den']}
def quotient : Poly := {quo}

theorem endpoint {{q c : ℝ}} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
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
  have key : ({b}*{s}^8)*(ev q numerator - bound*ev q denominator)
      + {s}*(edge-q)*ev q quotient = -{gap} := by
    norm_num [bound, edge, quotient, numerator, denominator, ev]
    ring
  linarith only [key,hp,hneg]

end Peel
''')
