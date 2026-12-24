import HodgeParseval.Sharp

/-!
# Exact examples on two sites

All examples use step size `1`. The damping is `1 / 2` except in `overshoot_grows`.
-/

namespace HodgeParseval

/-- The matrix `diag (1, 0)`. -/
def firstSite : Mat 2 := tilt (1 / 2) (1 / 2) 0
/-- The matrix `diag (0, 1)`. -/
def secondSite : Mat 2 := tilt (1 / 2) (-(1 / 2)) 0
def ones : Vec 2 := fun _ => 1

/-- The product of a step with vectors, in coordinates. -/
theorem step_two (c p q k : Rat) (v : Vec 2) :
    step 1 (1 / 2) (tilt c p q) (turn k) v 0 = (1 / 2 - (c + p)) * v 0 - (q + k) * v 1 ∧
      step 1 (1 / 2) (tilt c p q) (turn k) v 1 = (k - q) * v 0 + (1 / 2 - (c - p)) * v 1 := by
  unfold step
  rw [(act_tilt c p q v).1, (act_tilt c p q v).2, (act_turn k v).1, (act_turn k v).2]
  constructor <;> grind

theorem ones_eq : ones 0 = 1 ∧ ones 1 = 1 := ⟨rfl, rfl⟩

/-- `S K` and `K S` differ, and `K S - S K` is symmetric. -/
theorem firstSite_noncommuting :
    mul firstSite (turn (4 / 5)) ≠ mul (turn (4 / 5)) firstSite ∧
      IsSymm (sub (mul (turn (4 / 5)) firstSite) (mul firstSite (turn (4 / 5)))) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun (congrFun h 0) 1
    revert this; decide +kernel
  · unfold IsSymm; decide +kernel

/-- **Two shrinking pieces, one growing step.** Damping with potential alone multiplies every
squared length by `1/4`. Damping with rotation alone multiplies it by `89/100`. Together they
multiply the squared length of `(1, 1)` by `169/100`. -/
theorem growing_step :
    Admissible flat 1 (4 / 5) firstSite (turn (4 / 5)) ∧
    (∀ v, dot (step 1 (1 / 2) firstSite (turn 0) v) (step 1 (1 / 2) firstSite (turn 0) v) =
      1 / 4 * dot v v) ∧
    (∀ v, dot (step 1 (1 / 2) (tilt 0 0 0) (turn (4 / 5)) v)
        (step 1 (1 / 2) (tilt 0 0 0) (turn (4 / 5)) v) = 89 / 100 * dot v v) ∧
    dot (step 1 (1 / 2) firstSite (turn (4 / 5)) ones)
      (step 1 (1 / 2) firstSite (turn (4 / 5)) ones) = 169 / 100 * dot ones ones := by
  refine ⟨tilt_turn_admissible (by decide +kernel) (by decide +kernel) (by decide +kernel),
    fun v => ?_, fun v => ?_, by decide +kernel⟩ <;>
  · unfold dot; try unfold firstSite
    rw [dot_two, dot_two, (step_two _ _ _ _ v).1, (step_two _ _ _ _ v).2]; grind

/-- The factor `169/100` is the worst case for these bounds: no admissible pair of any size
does worse. -/
theorem growing_step_is_worst {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) {S K : Mat n}
    (hA : Admissible d 1 (4 / 5) S K) (v : Vec n) :
    wdot d (step 1 (1 / 2) S K v) (step 1 (1 / 2) S K v) ≤ 169 / 100 * wdot d v v := by
  have := step_bound hd (by decide +kernel) (by decide +kernel) hA (h := 1) (m := 1 / 2)
    (σ := 13 / 10) (by decide +kernel) (by decide +kernel) v
  grind

/-- **Growth in one step is not divergence.** Repeating the same growing step twice multiplies
every vector by `-39/100`, so the frozen iteration dies out. -/
theorem frozen_step_decays (v : Vec 2) (i : Fin 2) :
    step 1 (1 / 2) firstSite (turn (4 / 5)) (step 1 (1 / 2) firstSite (turn (4 / 5)) v) i =
      -(39 / 100) * v i := by
  have h := step_two (1 / 2) (1 / 2) 0 (4 / 5)
  have hi : i = 0 ∨ i = 1 := by
    have := i.isLt; simp only [Fin.ext_iff]; show i.val = 0 ∨ i.val = 1; omega
  unfold firstSite
  rcases hi with e | e <;> subst e
  · rw [(h _).1, (h v).1, (h v).2]; grind
  · rw [(h _).2, (h v).1, (h v).2]; grind

/-- The potential alternates between the two sites. The rotation stays fixed. -/
def alternating (t : Nat) : Mat 2 := if t % 2 = 0 then firstSite else secondSite

def runaway : Nat → Vec 2
  | 0 => ones
  | t + 1 => step 1 (1 / 2) (alternating t) (turn (4 / 5)) (runaway t)

theorem alternating_admissible (t : Nat) :
    Admissible flat 1 (4 / 5) (alternating t) (turn (4 / 5)) := by
  unfold alternating
  split <;> exact tilt_turn_admissible (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **True divergence with a changing potential.** Every step multiplies the squared length by
exactly `169/100`. -/
theorem runaway_grows (t : Nat) : dot (runaway t) (runaway t) = (169 / 100) ^ t * 2 := by
  have key : ∀ t, (t % 2 = 0 → runaway t 0 = runaway t 1) ∧
      (t % 2 = 1 → runaway t 0 = -runaway t 1) := by
    intro t
    induction t with
    | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ t ih =>
        constructor <;> intro ht
        · have h1 := ih.2 (by omega)
          have e : alternating t = secondSite := by unfold alternating; rw [ite_eq_right (by omega)]
          simp only [runaway]; rw [e]; unfold secondSite
          rw [(step_two _ _ _ _ _).1, (step_two _ _ _ _ _).2, h1]; grind
        · have h1 := ih.1 (by omega)
          have e : alternating t = firstSite := by unfold alternating; rw [ite_eq_left (by omega)]
          simp only [runaway]; rw [e]; unfold firstSite
          rw [(step_two _ _ _ _ _).1, (step_two _ _ _ _ _).2, h1]; grind
  induction t with
  | zero => decide +kernel
  | succ t ih =>
      have h1 : dot (runaway (t + 1)) (runaway (t + 1)) =
          169 / 100 * dot (runaway t) (runaway t) := by
        unfold dot; rw [dot_two, dot_two]
        simp only [runaway]
        by_cases ht : t % 2 = 0
        · have h2 := (key t).1 ht
          have e : alternating t = firstSite := by unfold alternating; rw [ite_eq_left ht]
          rw [e]; unfold firstSite
          rw [(step_two _ _ _ _ _).1, (step_two _ _ _ _ _).2, h2]; grind
        · have h2 := (key t).2 (by omega)
          have e : alternating t = secondSite := by unfold alternating; rw [ite_eq_right ht]
          rw [e]; unfold secondSite
          rw [(step_two _ _ _ _ _).1, (step_two _ _ _ _ _).2, h2]; grind
      rw [h1, ih, Rat.pow_succ]; grind

/-- **Growth without non-commutation.** With damping `9/10`, the identity as potential and
turning rate `4/5`, the matrices commute. Potential alone multiplies squared lengths by `81/100`
and rotation alone by `13/20`, yet together they multiply every squared length by `29/20`. The
potential overshoots here: `h ρ = 1` is larger than `2 (1 - h m) = 1/5`. -/
theorem overshoot_grows :
    mul (tilt 1 0 0) (turn (4 / 5)) = mul (turn (4 / 5)) (tilt 1 0 0) ∧
    (∀ v, dot (step 1 (9 / 10) (tilt 1 0 0) (turn 0) v)
      (step 1 (9 / 10) (tilt 1 0 0) (turn 0) v) = 81 / 100 * dot v v) ∧
    (∀ v, dot (step 1 (9 / 10) (tilt 0 0 0) (turn (4 / 5)) v)
      (step 1 (9 / 10) (tilt 0 0 0) (turn (4 / 5)) v) = 13 / 20 * dot v v) ∧
    ∀ v, dot (step 1 (9 / 10) (tilt 1 0 0) (turn (4 / 5)) v)
      (step 1 (9 / 10) (tilt 1 0 0) (turn (4 / 5)) v) = 29 / 20 * dot v v := by
  refine ⟨?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · have : ∀ i j, mul (tilt 1 0 0) (turn (4 / 5)) i j = mul (turn (4 / 5)) (tilt 1 0 0) i j := by
      decide +kernel
    exact funext fun i => funext fun j => this i j
  all_goals
    unfold dot step
    rw [dot_two, dot_two]
    simp only [(act_tilt _ _ _ v).1, (act_tilt _ _ _ v).2, (act_turn _ v).1, (act_turn _ v).2]
    grind

/-- **A contracting non-commuting pair**, `diag (1/2, 0)` with turning rate `3/5`. The factor
`81/100` holds for every vector and is attained at `(2, 3)`. -/
theorem contracting_step :
    Admissible flat (1 / 2) (3 / 5) (tilt (1 / 4) (1 / 4) 0) (turn (3 / 5)) ∧
    mul (tilt (1 / 4) (1 / 4) 0) (turn (3 / 5)) ≠ mul (turn (3 / 5)) (tilt (1 / 4) (1 / 4) 0) ∧
    (∀ v, dot (step 1 (1 / 2) (tilt (1 / 4) (1 / 4) 0) (turn (3 / 5)) v)
        (step 1 (1 / 2) (tilt (1 / 4) (1 / 4) 0) (turn (3 / 5)) v) ≤ 81 / 100 * dot v v) ∧
    dot (step 1 (1 / 2) (tilt (1 / 4) (1 / 4) 0) (turn (3 / 5)) fun i => if i = 0 then 2 else 3)
        (step 1 (1 / 2) (tilt (1 / 4) (1 / 4) 0) (turn (3 / 5)) fun i => if i = 0 then 2 else 3) =
      81 / 100 * dot (fun i : Fin 2 => if i = 0 then 2 else 3) fun i => if i = 0 then 2 else 3 := by
  have hA : Admissible flat (1 / 2) (3 / 5) (tilt (1 / 4) (1 / 4) 0) (turn (3 / 5)) := by
    have := tilt_turn_admissible (ρ := 1 / 2) (β := 3 / 5) (p := 1 / 4) (q := 0) (k := 3 / 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e : (1 / 2 / 2 : Rat) = 1 / 4 := by decide +kernel
    rwa [e] at this
  refine ⟨hA, fun h => ?_, fun v => ?_, by decide +kernel⟩
  · have := congrFun (congrFun h 0) 1
    revert this; decide +kernel
  · have := step_bound flat_nonneg (by decide +kernel) (by decide +kernel) hA (h := 1)
      (m := 1 / 2) (σ := 9 / 10) (by decide +kernel) (by decide +kernel) v
    unfold dot; grind

/-- **The exact condition is strictly weaker than the separate bound.** With `ρ = 1/2` and
`β = 2/3` the separate bound fails, yet every admissible pair is nonexpansive. -/
theorem exact_condition_gains :
    ¬ ((1 : Rat) * (2 / 3) ^ 2 ≤
        (2 * (1 / 2) - 1 * (1 / 2) ^ 2) * (1 - 1 * (1 / 2) / (2 * (1 - 1 * (1 / 2))))) ∧
      ∀ {n : Nat} {d : Vec n}, (∀ i, 0 ≤ d i) → ∀ {S K : Mat n},
        Admissible d (1 / 2) (2 / 3) S K → ∀ v,
          wdot d (step 1 (1 / 2) S K v) (step 1 (1 / 2) S K v) ≤ wdot d v v :=
  ⟨by decide +kernel, fun hd _ _ hA v => step_nonexpansive hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hA (by decide +kernel) v⟩

end HodgeParseval
