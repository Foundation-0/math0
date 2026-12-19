/-
SPDX-License-Identifier: MIT

Root module for the Strassen Positivstellensatz Converse study:
- `RatQ`: exact unreduced rational arithmetic and denominator clearing (`Init` only)
- `FarkasStrong`: constructive rational Farkas strong dichotomy (certified Fourier-Motzkin
  elimination) and denominator-cleared natural catalytic cone duality
- `StrassenConverse`: complete spectral classification and Positivstellensatz converses
  on `Z2Semiring`, `TensorProfile`, and finite catalytic move cones
- `SumOrGapStrassenBraid`: exact `mm222` rank-7 Strassen vs rank-8 naive certificates,
  power amplification (`7^k < 8^k`), `SumOrGap` Boolean Kronecker additivity braid,
  and five formal sharpness / obstruction counterexamples
-/

import StrassenPositivstellensatz.RatQ
import StrassenPositivstellensatz.FarkasStrong
import StrassenPositivstellensatz.StrassenConverse
import StrassenPositivstellensatz.SumOrGapStrassenBraid
