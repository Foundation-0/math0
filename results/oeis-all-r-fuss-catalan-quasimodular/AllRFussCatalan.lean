/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

Root umbrella module for `AllRFussCatalan`:
Unifies OEIS `A355350` (`r = 0`) and OEIS `A355360` (`r = 1`) via the 1-parameter
Lagrange-Burgers compositional flow `A_r(x, y) = A_0(x, y A_r(x, y)^r)` in Pure-`Init` Lean 4.36.0.
-/
module

public import AllRFussCatalan.Defs
public import AllRFussCatalan.RatQ
public import AllRFussCatalan.FPS
public import AllRFussCatalan.LagrangeBurgers
public import AllRFussCatalan.QuasimodularRing
public import AllRFussCatalan.ColumnsK1ToK8
public import AllRFussCatalan.Bridge
public import AllRFussCatalan.Sharpness
public import AllRFussCatalan.WeierstrassPadic
