/-
SPDX-License-Identifier: Apache-2.0

GeodesicInterp: Pure-Init Lean 4.36.0 exact algebraic formalization of
spherical parallel-transport operators, dynamical morphism conjugacy vs lax
defects, fiberwise domain non-vacuity, loop holonomy and Gram determinants,
geodesic covariant acceleration vs flat finite-difference artifacts, and
Wishart-regularized pullback metrics with over-smoothing contrast bounds.

Every public theorem across all modules depends on literally [] axioms
(zero propext, zero Classical.choice, zero Quot.sound, zero sorryAx,
zero native_decide).
-/

import GeodesicInterp.ZeroAxiomArith
import GeodesicInterp.ParallelTransport
import GeodesicInterp.FiberwiseDomain
import GeodesicInterp.Holonomy
import GeodesicInterp.CovariantAccel
import GeodesicInterp.WishartPullback
