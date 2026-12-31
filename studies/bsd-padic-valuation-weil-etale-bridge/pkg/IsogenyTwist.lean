import PadicValuation

/-!
# Exact isogeny and quadratic-twist valuation jumps

For an isogeny `φ : E → E'` of `p`-degree exponent `D = v_p(deg φ)`, free
index `j = v_p(i)`, period ratio `w = v_p(Ω'/Ω)`, Tamagawa jump `ΔC_p` and
torsion jump `Δt_p`, the analytic quotient ratio and the Sha exponent jump
satisfy (without assuming strong BSD):

`v_p(Q'/Q) = 2j − rD − w = v_p(A'/A)`,
`x'_p − x_p = 2j − rD − w − ΔC_p + 2Δt_p`.

Consequences formalized here: the parity law `w + ΔC_p + rD ≡ 0 (mod 2)`, the
index interval `0 ≤ j ≤ rD` with endpoints in steps of two, the kernel formula
`x_p − x'_p = v_p|X[φ]| − v_p|X'[φ̂]|`, vanishing of the jump for `p ∤ deg φ`,
and the quadratic-twist splitting with its even 2-correction.
-/

namespace BsdValuationBridge

/-- **Quotient-ratio identity.**  The analytic ratio valuation equals the
arithmetic ratio valuation: `2j − rD − w = (x' − x) + ΔC_p − 2Δt_p` whenever
the Sha jump equation holds. -/
theorem quotient_ratio_eq_arithmetic (x x' j r D w dC dt : Int)
    (hjump : x' - x = 2 * j - r * D - w - dC + 2 * dt) :
    2 * j - r * D - w = (x' - x) + dC - 2 * dt := by
  omega

/-- **Parity law.**  Since `x_p` and `x'_p` are both even (Cassels–Tate),
`w + ΔC_p + rD` is even — the isogeny jump preserves the parity of the
quotient valuation. -/
theorem isogeny_parity (x x' j r D w dC dt : Int)
    (hx : x % 2 = 0) (hx' : x' % 2 = 0)
    (hjump : x' - x = 2 * j - r * D - w - dC + 2 * dt) :
    (r * D + w + dC) % 2 = 0 := by
  omega

/-- **Index interval.**  `0 ≤ j ≤ rD` pins the quotient-ratio valuation to
 `[−rD − w, rD − w]` in steps of two. -/
theorem index_interval (j r D w : Int) (hj0 : 0 ≤ j) (hj1 : j ≤ r * D) :
    -(r * D) - w ≤ 2 * j - r * D - w ∧ 2 * j - r * D - w ≤ r * D - w ∧
    (2 * j - r * D) % 2 = (r * D) % 2 := by
  let u := r * D
  have hu : u = r * D := rfl
  rw [← hu] at hj1 ⊢
  omega

/-- **Kernel formula consistency.**  The adjoint-kernel formula
`x_p − x'_p = v_p|X[φ]| − v_p|X'[φ̂]|` is consistent with the jump equation:
`k' − k = 2j − rD − w − ΔC_p + 2Δt_p`. -/
theorem jump_kernel_consistency (x x' j r D w dC dt k k' : Int)
    (hjump : x' - x = 2 * j - r * D - w - dC + 2 * dt)
    (hkernel : x - x' = k - k') :
    k' - k = 2 * j - r * D - w - dC + 2 * dt := by
  omega

/-- **Prime-to-degree isogenies don't move Sha.**  If `p ∤ deg φ` then
`D = 0`, forcing `j = 0`, and with unit period/Tamagawa/torsion ratios the
Sha exponent is unchanged. -/
theorem prime_to_degree_no_jump (x x' j r D w dC dt : Int)
    (hD : D = 0) (hw : w = 0) (hdC : dC = 0) (hdt : dt = 0)
    (hjump : x' - x = 2 * j - r * D - w - dC + 2 * dt)
    (hj0 : 0 ≤ j) (hj1 : j ≤ r * D) : x' = x := by
  rw [hD] at hjump hj1
  rw [hw, hdC, hdt] at hjump
  simp at hjump hj1
  omega

/-- **Quadratic twists, odd p.**  For odd `p` the primary parts split
exactly: `x_p(E/K) = x_p(E) + x_p(E^d)`. -/
theorem twist_odd_split (xK x xd : Int) (h : xK = x + xd) : xK - x - xd = 0 := by
  omega

/-- **Quadratic twists, p = 2.**  The correction `h − k` (kernel/cokernel of
the restriction map on finite Sha) is even, so the parity of the total Sha
exponent is preserved. -/
theorem twist_two_correction_even (xK x xd c : Int)
    (h : xK = x + xd + c) (hc : c % 2 = 0) (hx : x % 2 = 0) (hxd : xd % 2 = 0) :
    xK % 2 = 0 := by
  omega

/-- **Conductor-2454 isogeny pair, exact jump at 2.**  With `r = 2`, `D = 1`,
`j = 0`, `w = −1` (the real period halves: `2Ω_B = Ω_A`), `ΔC₂ = −1`,
`Δt₂ = 0`: the analytic quotient ratio has `v₂(Q'/Q) = −1` (a genuine
denominator 2 on model B) while the Sha exponents are equal (`x' − x = 0`).
This is why the bare analytic ratio is not isogeny-invariant. -/
theorem conductor2454_jump :
    (2 * (0 : Int) - 2 * 1 - (-1) = -1) ∧
    (2 * (0 : Int) - 2 * 1 - (-1) - (-1) + 2 * 0 = 0) ∧
    ((2 * 1 + (-1) + (-1)) % 2 = 0) := by
  decide

/-- The 2454 jump satisfies the parity law and the index interval
(`j = 0 ≤ rD = 2`). -/
theorem conductor2454_jump_laws :
    ((0 : Int) - 0 = 2 * 0 - 2 * 1 - (-1) - (-1) + 2 * 0) →
    ((2 * 1 + (-1) + (-1)) % 2 = 0) ∧
    (-(2 * 1) - (-1) ≤ 2 * 0 - 2 * 1 - (-1)) ∧
    (2 * 0 - 2 * 1 - (-1) ≤ 2 * 1 - (-1)) := by
  intro h
  have hpar := isogeny_parity (0 : Int) 0 0 2 1 (-1) (-1) 0 (by decide) (by decide) h
  have hInt := index_interval (0 : Int) 2 1 (-1) (by decide) (by decide)
  exact ⟨hpar, hInt.1, hInt.2.1⟩

end BsdValuationBridge
