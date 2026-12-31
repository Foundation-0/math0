/-
  WittGolayDualityCert — root module for the pure-`Init` Lean 4 certification of the
  explicit ten-variable symmetric binary 3-tensor of symmetric F₂-rank exactly 23
  (Witt/Golay rank-23 rigidity) with its 8+8+7 independent layering and depth bound.

  Everything proved here lives in `Strike06Core.*` and `WittGolay.Rank23`, which use
  only `Init` (no Mathlib, no additional axioms, no `sorry`, no `native_decide`).
-/
import WittGolay.Rank23

export S06.Rank23 (V T SameTensor xs
  V_lt V_gram_zero V_length
  cert4_all R4_length one_not_R4
  moment2 moment4 final_generic
  srank_lower srank_upper srank_eq_23
  layering depth_lower)
