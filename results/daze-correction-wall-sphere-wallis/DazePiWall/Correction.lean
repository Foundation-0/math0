/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace DazePiWall

/-- A seminorm readout on a common positive rational scale. The value at x
is normNumerator x / scale. Only nonnegativity and the reverse triangle
inequality are needed. -/
structure CorrectionSeminorm (E : Type u) [Sub E] where
  scale : Int
  scale_pos : 0 < scale
  normNumerator : E → Int
  nonneg : ∀ x, 0 ≤ normNumerator x
  reverseTriangle : ∀ x y, normNumerator x ≤ normNumerator (x - y) + normNumerator y

/-- Scalar triangle estimate over exact rationals with common denominator D.
A/D, B/D, T/D, R/D are the inlet, return, terminal and residual norms,
and K/D is the contraction constant. Any finite rational data admit such
a scale by taking a common multiple of their denominators. -/
theorem correctionScalarBound (D A B T R K : Int)
    (hD : 0 < D) (ha : D ≤ A) (hk : K < D) (hb : D * B ≤ K * A)
    (htriangle : A ≤ R + T + B) :
    D - K - T ≤ R := by
  have hgap := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ D - K by omega)
  rw [Int.sub_mul, Int.sub_mul, Int.mul_comm K D] at hgap
  have hscaled := Int.mul_le_mul_of_nonneg_left htriangle (Int.le_of_lt hD)
  rw [Int.mul_add, Int.mul_add] at hscaled
  have h : D * (D - K) ≤ D * (R + T) := by
    rw [Int.mul_sub, Int.mul_add]
    omega
  have := Int.le_of_mul_le_mul_left h hD
  omega

/-- With returned = V Θ a and terminal = e_last Φ, the correction is
(a - returned) - terminal. K and phi are numerators on the norm's scale. -/
theorem correctionLowerBound {E : Type u} [Sub E] (N : CorrectionSeminorm E)
    (a returned terminal : E) (K phi : Int)
    (ha : N.scale ≤ N.normNumerator a) (hk : K < N.scale)
    (hreturn : N.scale * N.normNumerator returned ≤ K * N.normNumerator a)
    (hterminal : N.normNumerator terminal = (phi.natAbs : Int)) :
    N.scale - K - (phi.natAbs : Int) ≤ N.normNumerator ((a - returned) - terminal) := by
  have ht₁ := N.reverseTriangle a returned
  have ht₂ := N.reverseTriangle (a - returned) terminal
  rw [hterminal] at ht₂
  exact correctionScalarBound _ _ _ _ _ _ N.scale_pos ha hk hreturn (by omega)

/-- A terminal smaller than the contraction gap forces a positive correction. -/
theorem correctionStrictlyPositive {E : Type u} [Sub E] (N : CorrectionSeminorm E)
    (a returned terminal : E) (K phi : Int)
    (ha : N.scale ≤ N.normNumerator a) (hk : K < N.scale)
    (hreturn : N.scale * N.normNumerator returned ≤ K * N.normNumerator a)
    (hterminal : N.normNumerator terminal = (phi.natAbs : Int))
    (hsmall : (phi.natAbs : Int) < N.scale - K) :
    0 < N.normNumerator ((a - returned) - terminal) := by
  have h := correctionLowerBound N a returned terminal K phi ha hk hreturn hterminal
  omega

/-- Once the terminal is at most half the fixed contraction gap, the
residual is uniformly bounded below by half that gap on the same scale. -/
theorem correctionHalfGap {E : Type u} [Sub E] (N : CorrectionSeminorm E)
    (a returned terminal : E) (K phi : Int)
    (ha : N.scale ≤ N.normNumerator a) (hk : K < N.scale)
    (hreturn : N.scale * N.normNumerator returned ≤ K * N.normNumerator a)
    (hterminal : N.normNumerator terminal = (phi.natAbs : Int))
    (hsmall : 2 * (phi.natAbs : Int) ≤ N.scale - K) :
    N.scale - K ≤ 2 * N.normNumerator ((a - returned) - terminal) := by
  have h := correctionLowerBound N a returned terminal K phi ha hk hreturn hterminal
  omega

end DazePiWall
