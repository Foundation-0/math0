import OreStrong.Complete

/-!
# Extremal graphs for the Ore-degree conjecture that are not complete bipartite

For each `θ` from 4 to 10 we exhibit the 8-cycle blow-up `lift a b c d` with
`a + b + c + d = θ` and `(a + c)(b + d) = ⌊θ²/4⌋`.  It is simple and bipartite, has
Ore-degree `θ` and `2⌊θ²/4⌋` edges, its strong chromatic index is exactly `⌊θ²/4⌋`, and,
unlike `K_{p,q}`, it has two edges that do not conflict.  So the bound of
Adnan–Wang Conjecture 1.1 is attained by graphs other than complete bipartite graphs.
Each instance is settled by kernel evaluation (`decide +kernel`) of the Boolean checkers
proved sound in `Basic`, `Pigeon` and `Complete`.
-/

namespace OreStrong

/-- The conclusion proved for each extremal graph `E` with parts given by `side`. -/
def Extremal (E : List Edge) (side : Nat → Bool) (θ : Nat) : Prop :=
  simpleB E = true ∧ bipartiteB E side = true ∧ ore E = θ ∧
  (∀ k, StrongColorable E k ↔ θ * θ / 4 ≤ k)

/-- Not every two edges conflict (so `E` is not a complete bipartite graph). -/
def HasFreePair (E : List Edge) : Prop := ¬ NoTwoFree E

theorem hasFreePair_of (E : List Edge) (a b : Nat) (hab : a < b) (hb : b < E.length)
    (h : conflictB E (nth E a) (nth E b) = false) : HasFreePair E := by
  intro h2
  have := h2 a b hab hb
  rw [h] at this
  exact Bool.false_ne_true this

/-- Generic packaging for an 8-cycle blow-up. -/
theorem lift_extremal (a b c d θ : Nat)
    (hs : simpleB (lift a b c d) = true)
    (hb : bipartiteB (lift a b c d) (liftSide a b c d) = true)
    (ho : ore (lift a b c d) = θ)
    (hk : (a + c) * (b + d) = θ * θ / 4)
    (hcol : checkColoring (lift a b c d) ((a + c) * (b + d)) (liftColors a b c d) = true)
    (h3 : noThreeFreeB (lift a b c d) = true)
    (hlen : (lift a b c d).length = 2 * ((a + c) * (b + d))) :
    Extremal (lift a b c d) (liftSide a b c d) θ := by
  refine ⟨hs, hb, ho, fun k => ?_⟩
  rw [← hk]
  exact exact_of_checks _ _ _ hcol h3 hlen k

/-! ## Ore-degree 7: `K_{3,4}` and a 14-vertex graph attain `χ'_s = 12` -/

/-- `K_{3,4}` is extremal for `θ = 7`. -/
theorem K34_extremal : Extremal (complete 3 4) (completeSide 3) 7 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   fun k => complete_exact 3 4 k⟩

/-- The 14-vertex, 24-edge blow-up `C₈(1,2,3,1,1,2,3,1)` is extremal for `θ = 7`. -/
theorem lift7_extremal : Extremal (lift 1 2 3 1) (liftSide 1 2 3 1) 7 :=
  lift_extremal 1 2 3 1 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lift7_size : (lift 1 2 3 1).length = 24 := by decide +kernel

theorem lift7_free : HasFreePair (lift 1 2 3 1) := by
  apply hasFreePair_of _ 0 12 (by decide) (by decide +kernel)
  decide +kernel

/-- The other 14-vertex extremal graph for `θ = 7`: `C₈(2,2,2,1,2,2,2,1)`.  (Up to
rotating and reflecting the cycle, `lift 1 2 3 1` and `lift 2 2 2 1` are the only blow-ups with
weights of period 4, `a + b + c + d = 7` and `(a + c)(b + d) = 12`.) -/
theorem lift7b_extremal : Extremal (lift 2 2 2 1) (liftSide 2 2 2 1) 7 :=
  lift_extremal 2 2 2 1 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## The family for `θ = 4, …, 10` -/

theorem lift4_extremal : Extremal (lift 1 1 1 1) (liftSide 1 1 1 1) 4 :=
  lift_extremal 1 1 1 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lift5_extremal : Extremal (lift 1 1 2 1) (liftSide 1 1 2 1) 5 :=
  lift_extremal 1 1 2 1 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lift6_extremal : Extremal (lift 1 2 2 1) (liftSide 1 2 2 1) 6 :=
  lift_extremal 1 2 2 1 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lift8_extremal : Extremal (lift 2 2 2 2) (liftSide 2 2 2 2) 8 :=
  lift_extremal 2 2 2 2 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lift9_extremal : Extremal (lift 1 3 3 2) (liftSide 1 3 3 2) 9 :=
  lift_extremal 1 3 3 2 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lift10_extremal : Extremal (lift 2 3 3 2) (liftSide 2 3 3 2) 10 :=
  lift_extremal 2 3 3 2 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OreStrong
