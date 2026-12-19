import GraphRayleigh.Bounds

/-! Contrast interpolation. Two boundary responses and one measured bundle
dissipation determine the entire single-edge curve. For many edges the
product of two Gram defects controls the available width. -/
open ContinuumWaveAlgebra
namespace GraphRayleigh

set_option synthInstance.maxSize 512 in
/-- The numerator of the interval width after clearing both denominators.
The factors separate the contrast, old-graph redistribution, and bundle rank. -/
theorem width_identity (m n A B D : Int) :
    let X := n*(B-D) + m*D
    let Y := m*(B-D) + n*(A-2*B+D)
    X*(n*A*Y - n*n*(A-B)*(A-B)) - Y*(m*n*B*B) =
      n*(n-m)*(n-m)*(B-D)*(A*D-B*B) := by
  dsimp only
  iring [m,n,A,B,D]

variable {g h : Graph} {s : List Nat} {p q r : Voltage} {m n : Nat}

theorem scaled_transfer (hp : Harmonic g s p) (hr : Harmonic (mix m n g h) s r)
    (ha : Agrees s r p) : gain m n g h p r = n * form h r p := by
  unfold gain
  rw [← pairing hr ha.symm]
  unfold mix
  rw [form_append, form_scale, form_scale, form_comm g, pairing hp ha]
  iring [↑m, ↑n, energy g p, form h r p]

/-- Reciprocal finite difference between the unit and test contrasts. -/
theorem reciprocity (hq : Harmonic (g ++ h) s q) (hr : Harmonic (mix m n g h) s r)
    (ha : Agrees s r q) :
    energy (mix m n g h) r - m * energy (g ++ h) q = ((n : Int)-m) * form h r q := by
  rw [← pairing hr ha.symm, ← pairing hq ha, form_comm (g ++ h)]
  unfold mix
  rw [form_append, form_scale, form_scale, form_append]
  iring [↑m, ↑n, form g r q, form h r q]

/-- One edge is a rank-one update, hence the lower envelope is exact. The
identity is valid even if the old graph is singular or the edge is a loop. -/
theorem single_edge (e : Edge) (hp : Harmonic g s p) (hq : Harmonic (g ++ [e]) s q)
    (ha : Agrees s q p) (hr : Harmonic (mix m n g [e]) s r) (hb : Agrees s r p) :
    let B := energy (g ++ [e]) q - energy g p
    let D := energy [e] q
    gain m n g [e] p r * (n*(B-D) + m*D) = (m : Int)*n*B*B := by
  let B := energy (g ++ [e]) q - energy g p
  let D := energy [e] q
  let F := gain m n g [e] p r
  let V := form [e] r q
  have step : F - m * B = ((n : Int)-m) * V := by
    have agree : Agrees s r q := fun i hi => (hb i hi).trans (ha i hi).symm
    refine Eq.trans ?_ (reciprocity hq hr agree)
    unfold F gain B
    iring [energy (mix m n g [e]) r, energy g p, energy (g ++ [e]) q, ↑m]
  have rank : F * D = n * B * V := by
    unfold F B V D
    rw [scaled_transfer hp hr hb, transfer hp hq ha]
    change n * ((e.w : Int) * drop e r * drop e p + 0) * (e.w * drop e q * drop e q + 0) =
      n * (e.w * drop e q * drop e p + 0) * (e.w * drop e r * drop e q + 0)
    iring [↑n, ↑e.w, drop e r, drop e p, drop e q]
  apply ieq_of_sub_eq_zero
  change F * (n*(B-D) + m*D) - (m : Int)*n*B*B = 0
  calc
    _ = n*B*(F - m*B) + ((m : Int)-n)*(F*D) := by iring [↑m, ↑n, B, D, F]
    _ = 0 := by rw [step, rank]; iring [↑m, ↑n, B, V]

/-- When the unit experiment has no redistribution cost, the response is
linear at *every* contrast, including the zero-gain case. -/
theorem flat_response (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (ha : Agrees s q p) (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p)
    (flat : energy (g ++ h) q - energy g p = energy h q) :
    gain m n g h p r = n * energy h q := by
  have null : energy g (diff q p) = 0 := by
    rw [rayleigh_gap h hp ha] at flat
    exact iadd_right_cancel (flat.trans (izero_add _).symm)
  have gq : Harmonic g s q := by
    intro v hv
    have eq := null_orthogonal null v
    rw [form_diff] at eq
    exact (ieq_of_sub_eq_zero eq).trans (hp v hv)
  have hh : Harmonic h s q := by
    intro v hv
    have eq := hq v hv
    rw [form_append, gq v hv, izero_add] at eq
    exact eq
  have agree : Agrees s r q := fun i hi => (hb i hi).trans (ha i hi).symm
  have step := reciprocity hq hr agree
  rw [form_comm, pairing hh agree] at step
  calc
    _ = (energy (mix m n g h) r - m * energy (g ++ h) q) +
        m * (energy (g ++ h) q - energy g p) := by
        unfold gain
        iring [↑m, energy (mix m n g h) r, energy (g ++ h) q, energy g p]
    _ = _ := by rw [step, flat]; iring [↑m, ↑n, energy h q]

end GraphRayleigh
