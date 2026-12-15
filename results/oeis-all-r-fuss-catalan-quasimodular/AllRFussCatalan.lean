/-
Copyright (c) 2026 Foundation-0 / math0 contributors.
Released under Apache 2.0 license.

Root umbrella module for `AllRFussCatalan`:
Unifies OEIS `A355350` (`r = 0`) and OEIS `A355360` (`r = 1`) via the 1-parameter
Lagrange-Burgers compositional flow `A_r(x, y) = A_0(x, y A_r(x, y)^r)` in Pure-`Init` Lean 4.36.0.
-/
import AllRFussCatalan.RatQ
import AllRFussCatalan.FPS
import AllRFussCatalan.LagrangeBurgers
import AllRFussCatalan.QuasimodularRing
import AllRFussCatalan.ColumnsK1ToK8
import AllRFussCatalan.WeierstrassPadic
