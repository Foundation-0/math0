/-
  The obstruction on the full Delta = 3 locus and a concrete 3×3×3 witness.

  STR has mode-3 slices I, E₀₁, E₁₀. All three flattenings contain a 3×3 minor equal to 1, so
  over every prime field the flattening ranks are exactly (3,3,3); yet Strassen's commutator is
  E₀₀ − E₁₁ ≠ 0 (mod p), so STR is not a Delta = 3 residue modulo p² for ANY prime p.
-/
import Delta3Lifting.Strassen
import Delta3Lifting.Classification

namespace Delta3Lifting

/-- **Obstruction soundness.** Every Delta = 3 residue modulo p² has Strassen commutator ≡ 0. -/
theorem delta3_obstruction_sound {p : Nat} (hp : NatPrime p) (E : T3) (h : Reach3 (p : Int) E) :
    Mat.Cong p (strassenK E) zeroM :=
  strassenK_L3 ((delta3_mod_p2_iff_branch_classification hp E).1 h)

/-- the witness: slices I, E₀₁, E₁₀ along mode 3 -/
def STR : T3 := fun i j k =>
  if k = 0 then (if i = j then 1 else 0)
  else if k = 1 then (if i = 0 ∧ j = 1 then 1 else 0)
  else (if i = 1 ∧ j = 0 then 1 else 0)

theorem strassenK_STR : strassenK STR = ⟨1, 0, 0, 0, -1, 0, 0, 0, 0⟩ := rfl

/-- 3×3 minors equal to 1 in the mode-1, mode-2 and mode-3 flattenings of STR -/
theorem STR_flattening_minors :
    Mat.det ⟨STR 0 0 0, STR 0 1 0, STR 0 2 0, STR 1 0 0, STR 1 1 0, STR 1 2 0,
      STR 2 0 0, STR 2 1 0, STR 2 2 0⟩ = 1 ∧
    Mat.det ⟨STR 0 0 0, STR 1 0 0, STR 2 0 0, STR 0 1 0, STR 1 1 0, STR 2 1 0,
      STR 0 2 0, STR 1 2 0, STR 2 2 0⟩ = 1 ∧
    Mat.det ⟨STR 0 0 0, STR 0 1 0, STR 1 0 0, STR 0 0 1, STR 0 1 1, STR 1 0 1,
      STR 0 0 2, STR 0 1 2, STR 1 0 2⟩ = 1 := ⟨rfl, rfl, rfl⟩

theorem not_prime_dvd_one {p : Nat} (hp : NatPrime p) : ¬ (p : Int) ∣ 1 := by
  intro h
  have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h
  have := hp.1
  omega

/-- **Concrete obstructed witness.** For every prime p, STR (flattening ranks (3,3,3)) is not
reachable with Delta = 3 modulo p²; hence Delta ≥ 4 although max_i μ_i = 3. -/
theorem STR_not_reach3 {p : Nat} (hp : NatPrime p) : ¬ Reach3 (p : Int) STR := by
  intro h
  have hc := delta3_obstruction_sound hp STR h
  rw [strassenK_STR] at hc
  exact not_prime_dvd_one hp (by have := hc.1; simpa [MEq, zeroM] using this)

theorem prime_two : NatPrime 2 := by
  refine ⟨by decide, fun m hm => ?_⟩
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hm
  match m, hle with
  | 0, _ => exact absurd (Nat.eq_zero_of_zero_dvd hm) (by decide)
  | 1, _ => exact Or.inl rfl
  | 2, _ => exact Or.inr rfl

theorem prime_three : NatPrime 3 := by
  refine ⟨by decide, fun m hm => ?_⟩
  have hle : m ≤ 3 := Nat.le_of_dvd (by decide) hm
  match m, hle with
  | 0, _ => exact absurd (Nat.eq_zero_of_zero_dvd hm) (by decide)
  | 1, _ => exact Or.inl rfl
  | 2, _ => exact absurd hm (by decide)
  | 3, _ => exact Or.inr rfl

theorem STR_not_reach3_mod4 : ¬ Reach3 (2 : Nat) STR := STR_not_reach3 prime_two
theorem STR_not_reach3_mod9 : ¬ Reach3 (3 : Nat) STR := STR_not_reach3 prime_three

/-- the Branch C witness: structure tensor of F[x,y]/(x,y)², e₀₀₀+e₁₀₁+e₀₁₁+e₂₀₂+e₀₂₂ -/
def ALG : T3 := fun i j k =>
  if (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 1) ∨
    (i = 2 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 2) then 1 else 0

def ev (n : Fin 3) : V3 := fun i => if i = n then 1 else 0

theorem ALG_cfam3 (m : Int) : CFam3 m ALG :=
  ⟨ev 0, ev 1, ev 2, ev 0, ev 1, ev 2, ev 0, ev 1, ev 2, fun i j k =>
    MEq.of_eq (by revert i j k; decide)⟩

/-- ALG is a Delta = 3 residue modulo p² for every p (Branch C). -/
theorem ALG_reach3 (p : Int) : Reach3 p ALG := reach3_of_cfam3 p ALG (ALG_cfam3 p)

end Delta3Lifting
