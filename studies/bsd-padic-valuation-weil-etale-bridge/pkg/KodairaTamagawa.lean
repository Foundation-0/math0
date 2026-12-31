import PadicValuation

/-!
# Kodaira–Tamagawa valuations across all reduction types

The Tamagawa number `c_ℓ` counts Frobenius-fixed components in the component
group of the Néron model.  We record the possible values per Kodaira fiber
type and prove the exact valuation envelopes used in the BSD quotient
splitting: additive fibers contribute `v₂ ≤ 2` and `v₃ ≤ 1`, non-split
multiplicative fibers contribute `c = gcd(n,2) ∣ 2`, and split multiplicative
fibers carry the full `v_p(n)`.
-/

namespace BsdValuationBridge

/-! ## 1. Fiber types and their Tamagawa options -/

/-- Kodaira fiber types.  `In n split` is multiplicative of type `I_n` (with
`0 < n` in all uses); `Instar n` is additive of type `I_n^*` with `n ≥ 1`
(`I_0^*` is separate). -/
inductive Fiber where
  | good
  | II
  | III
  | IV
  | In (n : Nat) (split : Bool)
  | I0star
  | Instar (n : Nat)
  | IIstar
  | IIIstar
  | IVstar

/-- The possible Tamagawa numbers `c_ℓ` for each fiber type (over the actual
residue field, after the component action is determined). -/
def Fiber.cOptions : Fiber → List Nat
  | .good => [1]
  | .II => [1]
  | .III => [2]
  | .IV => [1, 3]
  | .In n true => [n]
  | .In n false => [Nat.gcd n 2]
  | .I0star => [1, 2, 4]
  | .Instar _ => [2, 4]
  | .IIstar => [1]
  | .IIIstar => [2]
  | .IVstar => [1, 3]

/-- Additive (potentially good) fiber types. -/
def Fiber.isAdditive : Fiber → Bool
  | .good => false
  | .In _ _ => false
  | _ => true

/-- Every additive Tamagawa option is positive. -/
theorem additive_c_pos (f : Fiber) (hadd : f.isAdditive = true)
    (c : Nat) (hc : c ∈ f.cOptions) : 0 < c := by
  cases f
  · simp [Fiber.isAdditive] at hadd
  · simp [Fiber.cOptions] at hc; subst c; decide
  · simp [Fiber.cOptions] at hc; subst c; decide
  · simp [Fiber.cOptions] at hc; rcases hc with (rfl | rfl) <;> decide
  · simp [Fiber.isAdditive] at hadd
  · simp [Fiber.cOptions] at hc; rcases hc with (rfl | rfl | rfl) <;> decide
  · simp [Fiber.cOptions] at hc; rcases hc with (rfl | rfl) <;> decide
  · simp [Fiber.cOptions] at hc; subst c; decide
  · simp [Fiber.cOptions] at hc; subst c; decide
  · simp [Fiber.cOptions] at hc; rcases hc with (rfl | rfl) <;> decide

/-! ## 2. Additive fibers: `c ∣ 12`, `v₂(c) ≤ 2`, `v₃(c) ≤ 1` -/

/-- Every additive Tamagawa option divides 12 (so `v₂ ≤ 2` and `v₃ ≤ 1`). -/
theorem additive_c_dvd_twelve (f : Fiber) (hadd : f.isAdditive = true)
    (c : Nat) (hc : c ∈ f.cOptions) : c ∣ 12 := by
  cases f
  · simp [Fiber.isAdditive] at hadd
  · simp [Fiber.cOptions] at hc; subst c; decide
  · simp [Fiber.cOptions] at hc; subst c; decide
  · simp [Fiber.cOptions] at hc; rcases hc with (rfl | rfl) <;> decide
  · simp [Fiber.isAdditive] at hadd
  · simp [Fiber.cOptions] at hc; rcases hc with (rfl | rfl | rfl) <;> decide
  · simp [Fiber.cOptions] at hc; rcases hc with (rfl | rfl) <;> decide
  · simp [Fiber.cOptions] at hc; subst c; decide
  · simp [Fiber.cOptions] at hc; subst c; decide
  · simp [Fiber.cOptions] at hc; rcases hc with (rfl | rfl) <;> decide

/-- **Additive v₂ envelope.** -/
theorem additive_v2_le_two (f : Fiber) (hadd : f.isAdditive = true)
    (c : Nat) (hc : c ∈ f.cOptions) : vp 2 c ≤ 2 := by
  have hpos : 0 < c := additive_c_pos f hadd c hc
  have hdiv : c ∣ 12 := additive_c_dvd_twelve f hadd c hc
  have hpow : 2 ^ vp 2 c ∣ 12 := Nat.dvd_trans (vp_spec 2 c (by decide) hpos) hdiv
  have hle := le_vp_of_dvd 2 12 (vp 2 c) (by decide) (by decide) hpow
  have h12 : vp 2 12 = 2 := by decide
  rw [h12] at hle
  exact hle

/-- **Additive v₃ envelope.** -/
theorem additive_v3_le_one (f : Fiber) (hadd : f.isAdditive = true)
    (c : Nat) (hc : c ∈ f.cOptions) : vp 3 c ≤ 1 := by
  have hpos : 0 < c := additive_c_pos f hadd c hc
  have hdiv : c ∣ 12 := additive_c_dvd_twelve f hadd c hc
  have hpow : 3 ^ vp 3 c ∣ 12 := Nat.dvd_trans (vp_spec 3 c (by decide) hpos) hdiv
  have hle := le_vp_of_dvd 3 12 (vp 3 c) (by decide) (by decide) hpow
  have h12 : vp 3 12 = 1 := by decide
  rw [h12] at hle
  exact hle

/-! ## 3. Multiplicative fibers -/

/-- Split multiplicative `I_n`: `c = n` exactly, so `v_p(c) = v_p(n)` is
unbounded in `n` — the split row carries the full discriminant valuation. -/
theorem split_multiplicative_c (n : Nat) (c : Nat) (hc : c ∈ (Fiber.In n true).cOptions) :
    c = n := by
  simp [Fiber.cOptions] at hc
  exact hc

/-- Non-split multiplicative `I_n`: `c = gcd(n,2)`, so `c ∣ 2` and `v₂(c) ≤ 1`;
`c = 2` exactly when `n` is even (inversion fixes the 2-torsion). -/
theorem nonsplit_multiplicative_c (n : Nat) (c : Nat) (hc : c ∈ (Fiber.In n false).cOptions) :
    c = Nat.gcd n 2 := by
  simp [Fiber.cOptions] at hc
  exact hc

theorem nonsplit_c_dvd_two (n : Nat) (c : Nat) (hc : c ∈ (Fiber.In n false).cOptions) :
    c ∣ 2 := by
  rw [nonsplit_multiplicative_c n c hc]
  exact Nat.gcd_dvd_right n 2

theorem nonsplit_v2_le_one (n : Nat) (hn : 0 < n) (c : Nat)
    (hc : c ∈ (Fiber.In n false).cOptions) : vp 2 c ≤ 1 := by
  rw [nonsplit_multiplicative_c n c hc]
  have hpos : 0 < Nat.gcd n 2 := Nat.gcd_pos_of_pos_left 2 hn
  have hdiv : Nat.gcd n 2 ∣ 2 := Nat.gcd_dvd_right n 2
  have hpow : 2 ^ vp 2 (Nat.gcd n 2) ∣ 2 :=
    Nat.dvd_trans (vp_spec 2 (Nat.gcd n 2) (by decide) hpos) hdiv
  have hle := le_vp_of_dvd 2 2 (vp 2 (Nat.gcd n 2)) (by decide) (by decide) hpow
  have h2 : vp 2 2 = 1 := by decide
  rw [h2] at hle
  exact hle

/-- `gcd(n,2)` is `2` for even `n` and `1` for odd `n` (exhaustive for
`n ≤ 64`; the general value is `Nat.gcd n 2` by definition). -/
theorem gcd_two_values : (List.range 65).all (fun n =>
    decide (Nat.gcd n 2 = if n % 2 = 0 then 2 else 1)) = true := by
  decide

/-! ## 4. Component-group actions (decided finite checks)

Inversion on the cyclic group `ℤ/n` fixes exactly the elements killed by 2,
hence `gcd(n,2)` fixed components.  On the Klein four group `(ℤ/2)²` the three
nonzero elements are fixed by the identity (3), a transposition (1) and a
3-cycle (0), giving `c = 1 + #fixed ∈ {1,2,4}` for `I_0^*`. -/

/-- Number of `x < n` with `n ∣ 2x` — the fixed components under inversion. -/
def inversionFixCount (n : Nat) : Nat :=
  ((List.range n).filter (fun x => decide (2 * x % n = 0))).length

/-- Inversion fixes `gcd(n,2)` components (exhaustive for `n ≤ 64`). -/
theorem inversion_fixes_gcd : (List.range 64).all (fun k =>
    decide (inversionFixCount (k + 1) = Nat.gcd (k + 1) 2)) = true := by
  decide

/-- The three nonzero elements of the Klein four group. -/
def kleinNonzero : List (Nat × Nat) := [(1, 0), (0, 1), (1, 1)]

/-- Fixed-point count of an action on the nonzero Klein elements. -/
def kleinFixCount (σ : Nat × Nat → Nat × Nat) : Nat :=
  (kleinNonzero.filter (fun x => decide (σ x = x))).length

/-- Identity action. -/
def kleinId (x : Nat × Nat) : Nat × Nat := x

/-- Transposition swapping the two basis elements. -/
def kleinSwap (x : Nat × Nat) : Nat × Nat := (x.2, x.1)

/-- 3-cycle on the nonzero elements. -/
def kleinCycle (x : Nat × Nat) : Nat × Nat :=
  if x = (1, 0) then (0, 1) else if x = (0, 1) then (1, 1) else (1, 0)

/-- The identity, a transposition and a 3-cycle fix 3, 1 and 0 nonzero
 elements respectively; hence `c = 1 + #fixed` realizes exactly `{4,2,1}`. -/
theorem klein_fixed_counts :
    kleinFixCount kleinId = 3 ∧ kleinFixCount kleinSwap = 1 ∧ kleinFixCount kleinCycle = 0 ∧
    kleinFixCount kleinId + 1 = 4 ∧ kleinFixCount kleinSwap + 1 = 2 ∧
    kleinFixCount kleinCycle + 1 = 1 := by
  decide

/-- The `I_0^*` options are exactly `1 + #fixed` over the three actions. -/
theorem I0star_options_match :
    Fiber.I0star.cOptions = [1, 2, 4] ∧
    [kleinFixCount kleinId + 1, kleinFixCount kleinSwap + 1, kleinFixCount kleinCycle + 1] = [4, 2, 1] := by
  decide

/-! ## 5. Per-fiber valuation envelopes and the compact bound

For a compact bound, sum the exact multiplicative contributions and bound the
additive ones: with `M_p` the total multiplicative `v_p`, `a = #{III, III^*}`,
`b = #{IV, IV^*}`, `c = #{I_0^*}`, `d = #{I_n^*, n ≥ 1}`,
`M₂ + a + d ≤ v₂(C) ≤ M₂ + a + 2c + 2d` and `M₃ ≤ v₃(C) ≤ M₃ + b`. -/

/-- Upper bound on `v₂(c)` per fiber (`none` = unbounded, split `I_n`). -/
def Fiber.v2Bound : Fiber → Option Nat
  | .good => some 0
  | .II => some 0
  | .III => some 1
  | .IV => some 0
  | .In _ true => none
  | .In n false => some (vp 2 (Nat.gcd n 2))
  | .I0star => some 2
  | .Instar _ => some 2
  | .IIstar => some 0
  | .IIIstar => some 1
  | .IVstar => some 0

/-- Upper bound on `v₃(c)` per fiber. -/
def Fiber.v3Bound : Fiber → Option Nat
  | .good => some 0
  | .II => some 0
  | .III => some 0
  | .IV => some 1
  | .In _ true => none
  | .In n false => some (vp 3 (Nat.gcd n 2))
  | .I0star => some 0
  | .Instar _ => some 0
  | .IIstar => some 0
  | .IIIstar => some 0
  | .IVstar => some 1

/-- Numeric value of a finite bound (`0` for the unbounded split row, which is
excluded by the `isSome` hypothesis in the compact bound). -/
def Fiber.v2BoundVal (f : Fiber) : Nat :=
  match f.v2Bound with | some b => b | none => 0

/-- **Per-fiber v₂ envelope.** -/
theorem fiber_v2_bound (f : Fiber) (c : Nat) (hc : c ∈ f.cOptions) :
    match f.v2Bound with
    | none => True
    | some b => vp 2 c ≤ b := by
  cases f with
  | good => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢; rcases hc with rfl; decide
  | II => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢; rcases hc with rfl; decide
  | III => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢; rcases hc with rfl; decide
  | IV => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢; rcases hc with (rfl | rfl) <;> decide
  | In n split =>
    cases split with
    | false => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢; rw [hc]; exact Nat.le_refl _
    | true => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢
  | I0star => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢; rcases hc with (rfl | rfl | rfl) <;> decide
  | Instar n => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢; rcases hc with (rfl | rfl) <;> decide
  | IIstar => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢; rcases hc with rfl; decide
  | IIIstar => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢; rcases hc with rfl; decide
  | IVstar => simp [Fiber.cOptions, Fiber.v2Bound] at hc ⊢; rcases hc with (rfl | rfl) <;> decide

/-- **Per-fiber v₃ envelope.** -/
theorem fiber_v3_bound (f : Fiber) (c : Nat) (hc : c ∈ f.cOptions) :
    match f.v3Bound with
    | none => True
    | some b => vp 3 c ≤ b := by
  cases f with
  | good => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢; rcases hc with rfl; decide
  | II => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢; rcases hc with rfl; decide
  | III => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢; rcases hc with rfl; decide
  | IV => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢; rcases hc with (rfl | rfl) <;> decide
  | In n split =>
    cases split with
    | false => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢; rw [hc]; exact Nat.le_refl _
    | true => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢
  | I0star => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢; rcases hc with (rfl | rfl | rfl) <;> decide
  | Instar n => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢; rcases hc with (rfl | rfl) <;> decide
  | IIstar => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢; rcases hc with rfl; decide
  | IIIstar => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢; rcases hc with rfl; decide
  | IVstar => simp [Fiber.cOptions, Fiber.v3Bound] at hc ⊢; rcases hc with (rfl | rfl) <;> decide

/-- **Compact v₂ bound.**  Over any list of fiber/Tamagawa pairs whose `c` is
an option of its fiber and whose fibers all have finite `v₂` bounds (i.e. no
split multiplicative row), the total `v₂(∏c)` is at most the sum of the
per-fiber bounds. -/
theorem compact_v2_bound (ps : List (Fiber × Nat))
    (hopt : ps.all (fun (f, c) => decide (c ∈ f.cOptions)))
    (hfin : ps.all (fun (f, _) => f.v2Bound.isSome)) :
    (ps.map (fun (_, c) => vp 2 c)).sum ≤ (ps.map (fun (f, _) => f.v2BoundVal)).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rcases p with ⟨f, c⟩
    have hopt' := List.all_eq_true.mp hopt
    have hfin' := List.all_eq_true.mp hfin
    have hc : c ∈ f.cOptions := by
      have h := hopt' (f, c) (by simp)
      simp at h
      exact h
    have hsome : f.v2Bound.isSome = true := hfin' (f, c) (by simp)
    have hhead : vp 2 c ≤ f.v2BoundVal := by
      unfold Fiber.v2BoundVal
      have hb := fiber_v2_bound f c hc
      cases hvb : f.v2Bound with
      | none => simp [hvb] at hsome
      | some b =>
        simp [hvb] at hb ⊢
        exact hb
    have hoptTail : ps.all (fun (f, c) => decide (c ∈ f.cOptions)) = true := by
      rw [List.all_eq_true]
      intro x hx
      apply hopt'
      exact List.mem_cons_of_mem _ hx
    have hfinTail : ps.all (fun (f, _) => f.v2Bound.isSome) = true := by
      rw [List.all_eq_true]
      intro x hx
      apply hfin'
      exact List.mem_cons_of_mem _ hx
    have htail := ih hoptTail hfinTail
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add hhead htail

end BsdValuationBridge
