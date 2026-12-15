/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GraphRayleigh.Classification
public import GraphRayleigh.Connectivity

@[expose] public section

/-! Minimality. With at most one active free vertex, the upper determinant
vanishes; with at most one pinned vertex on a three-vertex network, a constant
competitor forces zero response gain. Consequently, the attainable quadruple
`(10, 6, 4, 9)` at contrast `2` cannot be realized on any three-vertex network
under any partition into free and pinned vertices. -/
open GraphRayleigh.Arith
open GraphRayleigh

namespace GraphRayleigh.Internal

variable {k : Graph} {s : List Nat} {i : Nat} {v w : Voltage}

private theorem at_endpoint (hv : Free s v) {j : Nat} (hj : j ∈ s → j = i) :
    v j = mul (v i) (spike i) j := by
  unfold mul spike
  cases Decidable.em (j = i) with
  | inl he => rw [ite_eq_left he, he, imul_one]
  | inr hn =>
    rw [ite_eq_right hn, imul_zero]
    exact hv j (fun h => hn (hj h))

private theorem on_line (hk : OneInterior k s i) (hv : Free s v) (w : Voltage) :
    form k v w = v i * form k (spike i) w := by
  have hz : energy k (diff v (mul (v i) (spike i))) = 0 := by
    apply (energy_zero_iff _ _).mpr
    intro e he hw
    obtain ⟨hu, ht⟩ := hk e he hw
    exact (isub_eq_zero_of_eq (at_endpoint hv hu)).trans
      (isub_eq_zero_of_eq (at_endpoint hv ht)).symm
  have eq := null_orthogonal hz w
  rw [form_diff, form_mul] at eq
  exact ieq_of_sub_eq_zero eq

private theorem rank_one (hk : OneInterior k s i) (hv : Free s v) (hw : Free s w) :
    energy k v * energy k w - form k v w * form k v w = 0 := by
  unfold energy
  rw [on_line hk hv, on_line hk hw, on_line hk hv, form_comm k (spike i) v,
    form_comm k (spike i) w, on_line hk hv, on_line hk hw]
  iring [v i, w i, form k (spike i) (spike i)]

/-- Any graph with at most one active interior vertex saturates the upper bound. -/
theorem one_interior_exact {g h : Graph} {m n : Nat} {p q r : Voltage}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) (hk : OneInterior (mix m n g h) s i) :
    defect m n (energy h p) (energy (g ++ h) q - energy g p)
      (energy h q) (gain m n g h p r) = 0 := by
  rw [defect_identity hp hq ha hr hb]
  exact rank_one hk (agrees_free (agrees_symm hb)) (agrees_free ha)

private theorem defect_scale (m n : Nat) (A B D F S : Int) :
    defect m n (S * A) (S * B) (S * D) (S * F) = S * S * defect m n A B D F := by
  have hy : m * (S * B - S * D) + n * (S * A - 2 * (S * B) + S * D) =
      S * (m * (B - D) + n * (A - 2 * B + D)) := by
    iring [↑m, ↑n, S, A, B, D]
  unfold defect
  dsimp only
  rw [hy]
  iring [↑n, S, A, B, F, m * (B - D) + n * (A - 2 * B + D)]

/-- Four vertices suffice and one active interior vertex cannot suffice in general.
At contrast `2`, the attainable data `(10, 6, 4, 9)` have upper defect `2`,
surviving all positive rescalings. -/
theorem four_vertex_threshold :
    Realized 1 2 10 6 4 9 ∧
    ∀ (g h : Graph) (s : List Nat) (p q r : Voltage) (S : Int), 0 < S →
      Harmonic g s p → Harmonic (g ++ h) s q → Agrees s q p →
      Harmonic (mix 1 2 g h) s r → Agrees s r p →
      energy h p = S * 10 → energy (g ++ h) q - energy g p = S * 6 →
      energy h q = S * 4 → gain 1 2 g h p r = S * 9 →
      ∀ i, ¬ OneInterior (mix 1 2 g h) s i := by
  constructor
  · apply (classification (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1)).mp
    exact ⟨Int.NonNeg.mk 4, Int.NonNeg.mk 2, Int.NonNeg.mk 4, Int.NonNeg.mk 4,
      fun h => False.elim (ine_of_gt (show (4 : Int) < 6 from Int.NonNeg.mk 1) h),
      Int.NonNeg.mk 0, Int.NonNeg.mk 2⟩
  · intro g h s p q r S pos hp hq ha hr hb eA eB eD eF i hk
    have bad := one_interior_exact hp hq ha hr hb hk
    rw [eA, eB, eD, eF, defect_scale] at bad
    have two : 0 < defect 1 2 10 6 4 9 := Int.NonNeg.mk 1
    exact ine_of_gt (imul_pos (imul_pos pos pos) two) bad

private theorem zero_gain_of_constant_competitor {g h : Graph} {s : List Nat}
    {p q : Voltage} {v₀ v₁ v₂ : Nat} (val : Int)
    (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (ht : ThreeVertices (mix 1 2 g h) v₀ v₁ v₂)
    (h0 : v₀ ∉ s → p v₀ = val) (h1 : v₁ ∉ s → p v₁ = val) (h2 : v₂ ∉ s → p v₂ = val) :
    energy (g ++ h) q - energy g p ≤ 0 := by
  letI : ∀ j : Nat, Decidable (j ∈ s) := fun j => member j s
  let c : Voltage := fun j => if j ∈ s then val else p j
  have hcp : Agrees s c p := fun _ hj => ite_eq_right hj
  have hcq : Agrees s c q := fun j hj => (hcp j hj).trans (ha j hj).symm
  have hc_on : ∀ j, (j = v₀ ∨ j = v₁ ∨ j = v₂) → c j = val := by
    intro j hj
    cases member j s with
    | isTrue hm => exact ite_eq_left hm
    | isFalse hm =>
      rw [hcp j hm]
      cases hj with
      | inl e0 => subst j; exact h0 hm
      | inr hr =>
        cases hr with
        | inl e1 => subst j; exact h1 hm
        | inr e2 => subst j; exact h2 hm
  have hmix0 : energy (mix 1 2 g h) c = 0 := by
    apply (energy_zero_iff (mix 1 2 g h) c).mpr
    intro e he hw
    obtain ⟨hu, hv⟩ := ht e he hw
    exact (hc_on e.u hu).trans (hc_on e.v hv).symm
  rw [mix_energy, show ((1 : Nat) : Int) = 1 from rfl, ione_mul] at hmix0
  have htwo_nonneg : 0 ≤ ((2 : Nat) : Int) * energy h c :=
    imul_nonneg (iofNat_nonneg 2) (energy_nonneg h c)
  have hz := sum_zero (energy_nonneg g c) htwo_nonneg hmix0
  have hh0 : energy h c = 0 :=
    imul_left_cancel_of_ne_zero (ine_of_gt (iofNat_pos_of_pos (Nat.zero_lt_succ 1)))
      (hz.2.trans (imul_zero _).symm)
  have hgh0 : energy (g ++ h) c = 0 := by
    rw [energy_sum, hz.1, hh0, izero_add]
  have hq0 : energy (g ++ h) q ≤ 0 := by
    have hm := minimum hq hcq
    rw [hgh0] at hm
    exact hm
  have hle : energy (g ++ h) q ≤ energy g p := ile_trans hq0 (energy_nonneg g p)
  have h1 := iadd_le_add_right hle (-energy g p)
  rw [← isub_eq, ← isub_eq, isub_self] at h1
  exact h1

/-- No three-vertex network under any partition into free and pinned vertices
can realize the scaled data `(10, 6, 4, 9)` at contrast `2`. -/
theorem no_three_vertex_realization :
    ∀ (g h : Graph) (s : List Nat) (p q r : Voltage) (S : Int) (v₀ v₁ v₂ : Nat),
      0 < S →
      Harmonic g s p → Harmonic (g ++ h) s q → Agrees s q p →
      Harmonic (mix 1 2 g h) s r → Agrees s r p →
      energy h p = S * 10 → energy (g ++ h) q - energy g p = S * 6 →
      energy h q = S * 4 → gain 1 2 g h p r = S * 9 →
      ¬ ThreeVertices (mix 1 2 g h) v₀ v₁ v₂ := by
  intro g h s p q r S v₀ v₁ v₂ pos hp hq ha hr hb eA eB eD eF ht
  have noOne := four_vertex_threshold.2 g h s p q r S pos hp hq ha hr hb eA eB eD eF
  have posB : 0 < energy (g ++ h) q - energy g p := by
    rw [eB]
    exact imul_pos pos (iofNat_pos_of_pos (Nat.zero_lt_succ 5))
  have mkOne : ∀ i, (v₀ ∈ s → v₀ = i) → (v₁ ∈ s → v₁ = i) → (v₂ ∈ s → v₂ = i) → False := by
    intro i h0 h1 h2
    refine noOne i fun e he hw => ?_
    obtain ⟨hu, hv⟩ := ht e he hw
    refine ⟨fun hms => ?_, fun hms => ?_⟩
    · cases hu with
      | inl e0 => rw [e0] at hms ⊢; exact h0 hms
      | inr hr' =>
        cases hr' with
        | inl e1 => rw [e1] at hms ⊢; exact h1 hms
        | inr e2 => rw [e2] at hms ⊢; exact h2 hms
    · cases hv with
      | inl e0 => rw [e0] at hms ⊢; exact h0 hms
      | inr hr' =>
        cases hr' with
        | inl e1 => rw [e1] at hms ⊢; exact h1 hms
        | inr e2 => rw [e2] at hms ⊢; exact h2 hms
  cases member v₀ s with
  | isFalse n0 =>
    cases member v₁ s with
    | isFalse n1 =>
      exact mkOne v₂ (fun h => False.elim (n0 h)) (fun h => False.elim (n1 h)) (fun _ => rfl)
    | isTrue m1 =>
      cases member v₂ s with
      | isFalse n2 =>
        exact mkOne v₁ (fun h => False.elim (n0 h)) (fun _ => rfl) (fun h => False.elim (n2 h))
      | isTrue m2 =>
        have hle := zero_gain_of_constant_competitor (p v₀) hq ha ht
          (fun _ => rfl) (fun h => False.elim (h m1)) (fun h => False.elim (h m2))
        exact ilt_irrefl _ (ilt_of_lt_of_le posB hle)
  | isTrue m0 =>
    cases member v₁ s with
    | isFalse n1 =>
      cases member v₂ s with
      | isFalse n2 =>
        exact mkOne v₀ (fun _ => rfl) (fun h => False.elim (n1 h)) (fun h => False.elim (n2 h))
      | isTrue m2 =>
        have hle := zero_gain_of_constant_competitor (p v₁) hq ha ht
          (fun h => False.elim (h m0)) (fun _ => rfl) (fun h => False.elim (h m2))
        exact ilt_irrefl _ (ilt_of_lt_of_le posB hle)
    | isTrue m1 =>
      cases member v₂ s with
      | isFalse n2 =>
        have hle := zero_gain_of_constant_competitor (p v₂) hq ha ht
          (fun h => False.elim (h m0)) (fun h => False.elim (h m1)) (fun _ => rfl)
        exact ilt_irrefl _ (ilt_of_lt_of_le posB hle)
      | isTrue m2 =>
        have hle := zero_gain_of_constant_competitor 0 hq ha ht
          (fun h => False.elim (h m0)) (fun h => False.elim (h m1)) (fun h => False.elim (h m2))
        exact ilt_irrefl _ (ilt_of_lt_of_le posB hle)

end GraphRayleigh.Internal

end
