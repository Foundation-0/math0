/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import AllRFussCatalan.Bridge

@[expose] public section

/-!
# Sharpness results: seed spectral gap, `Σ₁`-coefficient law, Fuss–Catalan roots, `Δ` onset

Proved directly on the public `Rat` / `QPoly` API on top of `AllRFussCatalan.Bridge` and
exported under their public names by `Solution.lean`:

* `weight12_decompositions_unique_proof` — both weight-12 decompositions
  `ℚ E₁₂ ⊕ ℚ Δ ⊕ θ(M̃₁₀)` and `ℚ E₁₂ ⊕ ℚ Δ ⊕ E₂ · M̃₁₀` are direct sums: the `E₁₂`-coefficient,
  the `Δ`-coefficient, and the weight-10 remainder of an element are uniquely determined.
* `k13_ramanujan_delta_decomp1_rfree_proof` & `k13_ramanujan_delta_decomp2_rfree_proof` —
  the canonical parameter-free decompositions of the top-weight element `(1/13) Ψ_{13,6}`.
* `k13_delta_onset_sharp_proof` — columns `k ≤ 12` have weight `≤ 10` (no room for `Δ`), the
  weight-12 slice of column 13 is the `r`-independent element `(1/13) Ψ_{13,6}`, and every
  decomposition of that slice has exactly the coefficients of Theorems 4a/4b.
* `sigma1_coefficient_all_columns_proof` — `Ψ_{k,1} = -(k/24) E₂` for every `k`, hence the
  `Σ₁`-coefficient of column `k ≥ 3` is `β_k(r)^{k-3} / (k-3)!` for every `r`.
* `quasimodular_seed_spectral_gap_proof` — the quasimodular seed `Φ` is `(1 - u)^{-1} + E`
  with `E₀ = E₁ = E₂ = 0` and `E₃ = Σ₁ ≠ 0` (spectral gap exactly `g = 3`), linking Theorem 1b
  directly to the `k = 6` onset of Theorem 3c.
* `fussCatalan_eq_zero_iff_proof` & `root_collapse_dichotomy_vs_fussCatalan_iff_proof` — for
  `k ≥ 1`, `C_k(r) = 0` iff `r = s/k - 1` with `0 ≤ s < k - 1`, strengthening Theorem 3d to an
  exact characterisation of all Fuss–Catalan roots.

The linear algebra over `Rat` is discharged by core `grind`; no external dependencies.
-/

namespace FussCatalanBridge

open FussCatalanQuasimodular

/-! ### Uniqueness of the two weight-12 decompositions -/

/-- The only exponent triples of weight 10 are the five monomials
    `E₂⁵, E₂³E₄, E₂E₄², E₂²E₆, E₄E₆`. -/
theorem monWeight_eq_ten_cases (a b c : Nat) (h : monWeight (a, b, c) = 10) :
    (a = 5 ∧ b = 0 ∧ c = 0) ∨ (a = 3 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
    (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1) := by
  unfold monWeight at h
  simp only at h
  omega

/-- A weight-10 homogeneous element is determined by its five weight-10 coefficients. -/
theorem isHomog_ten_ext {P P' : QPoly} (hP : QPoly.isHomog 10 P) (hP' : QPoly.isHomog 10 P')
    (h500 : P (5, 0, 0) = P' (5, 0, 0)) (h310 : P (3, 1, 0) = P' (3, 1, 0))
    (h120 : P (1, 2, 0) = P' (1, 2, 0)) (h201 : P (2, 0, 1) = P' (2, 0, 1))
    (h011 : P (0, 1, 1) = P' (0, 1, 1)) : P = P' := by
  funext ⟨a, b, c⟩
  by_cases hw : monWeight (a, b, c) = 10
  · rcases monWeight_eq_ten_cases a b c hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h500
    · exact h310
    · exact h120
    · exact h201
    · exact h011
  · have h1 : P (a, b, c) = 0 := Decidable.byContradiction fun hne => hw (hP _ hne)
    have h2 : P' (a, b, c) = 0 := Decidable.byContradiction fun hne => hw (hP' _ hne)
    rw [h1, h2]

theorem decomp1_apply (a b : Rat) (P : QPoly) (m : Mon) :
    QPoly.add (QPoly.add (QPoly.smul a E12) (QPoly.smul b Delta)) (QPoly.theta P) m =
      a * E12 m + b * Delta m + QPoly.theta P m := rfl

theorem decomp2_apply (a b : Rat) (Q : QPoly) (m : Mon) :
    QPoly.add (QPoly.add (QPoly.smul a E12) (QPoly.smul b Delta)) (QPoly.mul QPoly.E2 Q) m =
      a * E12 m + b * Delta m + QPoly.mul QPoly.E2 Q m := rfl

/-- **Theorem 4c:** both weight-12 decompositions are direct sums.

    Proof: evaluate the hypothesis at the seven weight-12 monomials
    `E₂⁶, E₂⁴E₄, E₂²E₄², E₄³, E₂³E₆, E₂E₄E₆, E₆²`; this is an invertible `7 × 7` rational linear
    system in `(a - a', b - b', P - P')` (determinants `-175/2985984` and `-1/1728`). -/
theorem weight12_decompositions_unique_proof (a b a' b' : Rat) (P P' : QPoly)
    (hP : QPoly.isHomog 10 P) (hP' : QPoly.isHomog 10 P') :
    (QPoly.add (QPoly.add (QPoly.smul a E12) (QPoly.smul b Delta)) (QPoly.theta P) =
      QPoly.add (QPoly.add (QPoly.smul a' E12) (QPoly.smul b' Delta)) (QPoly.theta P') →
        a = a' ∧ b = b' ∧ P = P') ∧
    (QPoly.add (QPoly.add (QPoly.smul a E12) (QPoly.smul b Delta)) (QPoly.mul QPoly.E2 P) =
      QPoly.add (QPoly.add (QPoly.smul a' E12) (QPoly.smul b' Delta)) (QPoly.mul QPoly.E2 P') →
        a = a' ∧ b = b' ∧ P = P') := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e600 := congrFun h (6, 0, 0)
    have e410 := congrFun h (4, 1, 0)
    have e220 := congrFun h (2, 2, 0)
    have e030 := congrFun h (0, 3, 0)
    have e301 := congrFun h (3, 0, 1)
    have e111 := congrFun h (1, 1, 1)
    have e002 := congrFun h (0, 0, 2)
    rw [decomp1_apply, decomp1_apply] at e600 e410 e220 e030 e301 e111 e002
    simp [E12, Delta, QPoly.theta, QPoly.add, QPoly.smul, QPoly.sub, QPoly.mono]
      at e600 e410 e220 e030 e301 e111 e002
    have h500 : P (5, 0, 0) = P' (5, 0, 0) := by grind
    have h310 : P (3, 1, 0) = P' (3, 1, 0) := by grind
    have h201 : P (2, 0, 1) = P' (2, 0, 1) := by grind
    have h120 : P (1, 2, 0) = P' (1, 2, 0) := by grind
    have h011 : P (0, 1, 1) = P' (0, 1, 1) := by grind
    exact ⟨by grind, by grind, isHomog_ten_ext hP hP' h500 h310 h120 h201 h011⟩
  · have e600 := congrFun h (6, 0, 0)
    have e410 := congrFun h (4, 1, 0)
    have e220 := congrFun h (2, 2, 0)
    have e030 := congrFun h (0, 3, 0)
    have e301 := congrFun h (3, 0, 1)
    have e111 := congrFun h (1, 1, 1)
    have e002 := congrFun h (0, 0, 2)
    rw [decomp2_apply, decomp2_apply] at e600 e410 e220 e030 e301 e111 e002
    simp [E12, Delta, QPoly.mul, ratSum, QPoly.E2, QPoly.add, QPoly.smul, QPoly.sub, QPoly.mono]
      at e600 e410 e220 e030 e301 e111 e002
    exact ⟨by grind, by grind,
      isHomog_ten_ext hP hP' (by grind) (by grind) (by grind) (by grind) (by grind)⟩

/-! ### Sharp `Δ` onset at `k = 13` -/

/-- **Theorem 4d:** columns `k ≤ 12` have weight `≤ 10`; the weight-12 slice of column 13 is
    `(1/13) Ψ_{13,6}` for every `r`; and every decomposition of that slice in either canonical
    form has exactly the coefficients of Theorems 4a/4b. -/
theorem k13_delta_onset_sharp_proof (r : Rat) :
    (∀ k : Nat, k ≤ 12 → QPoly.isWeightLe 10 (masterFormula r k)) ∧
    QPoly.weightProj 12 (masterFormula r 13) = QPoly.smul ((13 : Rat)⁻¹) (psiCoeff 13 6) ∧
    (∀ a b : Rat, ∀ P : QPoly, QPoly.isHomog 10 P →
      QPoly.weightProj 12 (masterFormula r 13) =
        QPoly.add (QPoly.add (QPoly.smul a E12) (QPoly.smul b Delta)) (QPoly.theta P) →
      a = (231 : Rat) / 54525952 ∧ b = -(109967 : Rat) / 150450048000) ∧
    (∀ a b : Rat, ∀ Q : QPoly, QPoly.isHomog 10 Q →
      QPoly.weightProj 12 (masterFormula r 13) =
        QPoly.add (QPoly.add (QPoly.smul a E12) (QPoly.smul b Delta)) (QPoly.mul QPoly.E2 Q) →
      a = (162443 : Rat) / 86082335539200 ∧ b = (32539 : Rat) / 40120012800) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    cases k with
    | zero =>
      intro m hm
      by_cases hm0 : m = (0, 0, 0)
      · rw [hm0]; decide
      · exact absurd (by simp [masterFormula, QPoly.one, QPoly.mono, hm0]) hm
    | succ n =>
      intro m hm
      have h := (masterFormula_weight_grading_and_critical_parity_proof r).1 n m hm
      omega
  · have h := (masterFormula_weight_grading_and_critical_parity_proof r).2.1 12 6 (by decide)
    rw [h]
    congr 1
    simp [fact, Rat.div_def]
  · intro a b P hP h
    obtain ⟨P₀, hP₀, h₀⟩ := k13_ramanujan_delta_decomp1_proof r
    have hu := (weight12_decompositions_unique_proof a b _ _ P P₀ hP hP₀).1 (h.symm.trans h₀)
    exact ⟨hu.1, hu.2.1⟩
  · intro a b Q hQ h
    obtain ⟨Q₀, hQ₀, h₀⟩ := k13_ramanujan_delta_decomp2_proof r
    have hu := (weight12_decompositions_unique_proof a b _ _ Q Q₀ hQ hQ₀).2 (h.symm.trans h₀)
    exact ⟨hu.1, hu.2.1⟩

/-- Parameter-free Theorem 4a: Kaneko–Zagier derivative decomposition of `(1/13) Ψ_{13,6}`. -/
theorem k13_ramanujan_delta_decomp1_rfree_proof :
    ∃ P : QPoly, QPoly.isHomog 10 P ∧
      QPoly.smul ((13 : Rat)⁻¹) (psiCoeff 13 6) =
        QPoly.add (QPoly.add (QPoly.smul ((231 : Rat) / 54525952) E12)
          (QPoly.smul (-(109967 : Rat) / 150450048000) Delta)) (QPoly.theta P) := by
  obtain ⟨P, hP, h⟩ := k13_ramanujan_delta_decomp1_proof 0
  rw [(k13_delta_onset_sharp_proof 0).2.1] at h
  exact ⟨P, hP, h⟩

/-- Parameter-free Theorem 4b: depth-filtration decomposition of `(1/13) Ψ_{13,6}`. -/
theorem k13_ramanujan_delta_decomp2_rfree_proof :
    ∃ Q : QPoly, QPoly.isHomog 10 Q ∧
      QPoly.smul ((13 : Rat)⁻¹) (psiCoeff 13 6) =
        QPoly.add (QPoly.add (QPoly.smul ((162443 : Rat) / 86082335539200) E12)
          (QPoly.smul ((32539 : Rat) / 40120012800) Delta)) (QPoly.mul QPoly.E2 Q) := by
  obtain ⟨Q, hQ, h⟩ := k13_ramanujan_delta_decomp2_proof 0
  rw [(k13_delta_onset_sharp_proof 0).2.1] at h
  exact ⟨Q, hQ, h⟩

/-! ### Universal `Σ₁`-coefficient law -/

open AllRFussCatalan in
/-- `Ψ_{k,0} = 1` for every `k` (internal `QMod` form). -/
theorem psiCoeff_zero_right (k : Nat) : Quasimodular.psiCoeff k 0 = Quasimodular.QMod.one := by
  unfold Quasimodular.psiCoeff
  rw [FPS.pow_zero_at, FPS.invUnit_zero]
  induction k with
  | zero => rfl
  | succ n ih => rw [CommQAlg.pow_succ, ih, CommQAlg.one_mul]

open AllRFussCatalan in
/-- `Ψ_{k,1} = k · Ψ_{1,1}` for every `k` (internal `QMod` form), by induction on `k` from
    `Ψ_{k+1,1} = Ψ_{k,0} Ψ_{1,1} + Ψ_{k,1} Ψ_{1,0}`. -/
theorem psiCoeff_one_right (k : Nat) :
    Quasimodular.psiCoeff k 1 = Quasimodular.QMod.smulQ (RatQ.ofNat k) Columns.psi_1_1 := by
  induction k with
  | zero => exact (Quasimodular.QMod.zero_smulQ Columns.psi_1_1).symm
  | succ n ih =>
    rw [Columns.psiCoeff_add n 1 1, CommQAlg.finSum_succ, CommQAlg.finSum_succ,
      CommQAlg.finSum_zero, CommQAlg.zero_add]
    change Quasimodular.QMod.add
        (Quasimodular.QMod.mul (Quasimodular.psiCoeff n 0) (Quasimodular.psiCoeff 1 1))
        (Quasimodular.QMod.mul (Quasimodular.psiCoeff n 1) (Quasimodular.psiCoeff 1 0)) = _
    rw [psiCoeff_zero_right, ih, Columns.psiCoeff_1_1, Columns.psiCoeff_1_0]
    change Quasimodular.QMod.add (Quasimodular.QMod.mul Quasimodular.QMod.one Columns.psi_1_1)
        (Quasimodular.QMod.mul (Quasimodular.QMod.smulQ (RatQ.ofNat n) Columns.psi_1_1)
          Quasimodular.QMod.one) = _
    rw [Quasimodular.QMod.mul_one, Quasimodular.QMod.one_mul, RatQ.ofNat_add n 1,
      Quasimodular.QMod.add_smulQ, Quasimodular.QMod.add_comm]
    exact congrArg (Quasimodular.QMod.add _) (Quasimodular.QMod.one_smulQ Columns.psi_1_1).symm

open AllRFussCatalan in
theorem psi_1_1_eq : Columns.psi_1_1 =
    Quasimodular.QMod.smulQ (RatQ.ofFrac (-1) 24) Quasimodular.QMod.E2 := by decide

theorem qpoly_smul_smul (a b : Rat) (p : QPoly) :
    QPoly.smul a (QPoly.smul b p) = QPoly.smul (a * b) p := by
  funext m; exact (Rat.mul_assoc a b (p m)).symm

/-- `Ψ_{k,1} = -(k/24) E₂` for every `k`. -/
theorem psiCoeff_one_right_qpoly (k : Nat) :
    psiCoeff k 1 = QPoly.smul (-(k : Rat) / 24) QPoly.E2 := by
  rw [← qModToQPoly_psiCoeff, psiCoeff_one_right, psi_1_1_eq, qModToQPoly_smul, qModToQPoly_smul,
    ofRatQ_ofNat, ofRatQ_ofFrac (-1) 24 (Nat.succ_pos 23), qModToQPoly_E2, qpoly_smul_smul]
  congr 1
  grind

/-- The weight-2 slice of `Σ₁ = (1 - E₂)/24` is `-(1/24) E₂`. -/
theorem weightProj_two_Sigma1 :
    QPoly.weightProj 2 Sigma1 = QPoly.smul (-(1 : Rat) / 24) QPoly.E2 := by
  funext ⟨a, b, c⟩
  simp only [QPoly.weightProj, Sigma1, QPoly.smul, QPoly.sub, QPoly.one, QPoly.E2, QPoly.mono,
    monWeight]
  by_cases h1 : (a, b, c) = (1, 0, 0)
  · simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    simp; grind
  · by_cases h0 : (a, b, c) = (0, 0, 0)
    · simp only [Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl, rfl⟩ := h0
      simp
    · simp [h1, h0]; grind

/-- **Theorem 3e:** `Ψ_{k,1} = -(k/24) E₂` for every `k`, and for every column `k = m + 3 ≥ 3`
    and every `r` the weight-2 slice of `F_{r,k}` is `β_k(r)^{k-3} / (k-3)!` times the weight-2
    slice of `Σ₁`. -/
theorem sigma1_coefficient_all_columns_proof (r : Rat) :
    (∀ k : Nat, psiCoeff k 1 = QPoly.smul (-(k : Rat) / 24) QPoly.E2) ∧
    (∀ m : Nat, QPoly.weightProj 2 (masterFormula r (m + 3)) =
      QPoly.smul (betaK r (m + 3) ^ m / ((fact m : Nat) : Rat)) (QPoly.weightProj 2 Sigma1)) := by
  refine ⟨psiCoeff_one_right_qpoly, fun m => ?_⟩
  have h := (masterFormula_weight_grading_and_critical_parity_proof r).2.1 (m + 2) 1 (by omega)
  have hsub : m + 2 - 2 * 1 = m := by omega
  rw [hsub] at h
  rw [h, psiCoeff_one_right_qpoly, weightProj_two_Sigma1, qpoly_smul_smul, qpoly_smul_smul]
  congr 1
  have hk : ((m + 2 + 1 : Nat) : Rat) ≠ 0 := by
    intro h0; have := Rat.natCast_eq_zero_iff.mp h0; omega
  rw [Rat.natCast_mul]
  grind

/-! ### Spectral gap `g = 3` of the quasimodular seed -/

/-- **Theorem 3f:** the unique quasimodular seed has spectral gap exactly `3` with leading defect
    `Σ₁`, and Theorem 1b's quadratic onset at `k = 6` holds for the Master Formula. -/
theorem quasimodular_seed_spectral_gap_proof (r : Rat) (Φ : FPS QPoly) (hΦ : IsPhiQM Φ) :
    FPS.VanishesBelow 3 (FPS.sub Φ (FPS.oneSubInvPow 1)) ∧
    FPS.sub Φ (FPS.oneSubInvPow 1) 3 = Sigma1 ∧
    Sigma1 ≠ QPoly.zero ∧
    masterFormula r 6 = QPoly.add (QPoly.add (QPoly.smul (fussCatalan r 6) QPoly.one)
        (FPS.mul (FPS.oneSubInvPow (r * 6)) (FPS.sub Φ (FPS.oneSubInvPow 1)) 6))
      (QPoly.smul (3 * r) (QPoly.mul Sigma1 Sigma1)) := by
  have hΦeq : Φ = mapFPS AllRFussCatalan.Quasimodular.phiQM := funext (isPhiQM_unique Φ hΦ)
  have heQM : FPS.sub Φ (FPS.oneSubInvPow 1) = mapFPS AllRFussCatalan.Quasimodular.eQM := by
    rw [hΦeq]
    unfold AllRFussCatalan.Quasimodular.eQM
    rw [mapFPS_sub, mapFPS_oneSubInvPow, ofRatQ_one]
  rw [heQM]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    change qModToQPoly (AllRFussCatalan.Quasimodular.eQM n) = QPoly.zero
    rw [AllRFussCatalan.Quasimodular.eQM_vanishesBelow3 n hn]
    exact qModToQPoly_zero
  · change qModToQPoly (AllRFussCatalan.Quasimodular.eQM 3) = Sigma1
    rw [AllRFussCatalan.Quasimodular.eQM_3_eq_Sigma1, qModToQPoly_Sigma1]
  · intro h
    have h100 := congrFun h (1, 0, 0)
    simp [Sigma1, QPoly.smul, QPoly.sub, QPoly.one, QPoly.E2, QPoly.mono, QPoly.zero] at h100
    grind
  · rw [← ofRatQ_toRatQ r, ← qModToQPoly_masterFormula,
      AllRFussCatalan.Quasimodular.masterFormula_6_eq_lagrangeBurgers_gap3 (toRatQ r)]
    have hmul6 := congrFun (mapFPS_mul
      (AllRFussCatalan.FPS.oneSubInvPow (toRatQ r * AllRFussCatalan.RatQ.ofNat 6))
      AllRFussCatalan.Quasimodular.eQM) 6
    rw [mapFPS_oneSubInvPow, ofRatQ_mul, ofRatQ_ofNat] at hmul6
    change qModToQPoly (AllRFussCatalan.FPS.mul
      (AllRFussCatalan.FPS.oneSubInvPow (toRatQ r * AllRFussCatalan.RatQ.ofNat 6))
      AllRFussCatalan.Quasimodular.eQM 6) = _ at hmul6
    rw [qModToQPoly_add, qModToQPoly_add, qModToQPoly_smul, qModToQPoly_smul, qModToQPoly_mul,
      qModToQPoly_Sigma1, qModToQPoly_one, ofRatQ_fussCatalan, ofRatQ_mul, ofRatQ_ofNat, hmul6]
    rfl

/-! ### Exact Fuss–Catalan root characterisation (`↔`) -/

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by simp [fact]
  | n + 1 => by
    have := fact_pos n
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos n) this

/-- A falling factorial `x (x - 1) ⋯ (x - n + 1)` vanishes exactly at `x = 0, 1, …, n - 1`. -/
theorem fallingFact_eq_zero_iff (x : Rat) : ∀ n : Nat,
    fallingFact x n = 0 ↔ ∃ m : Nat, m < n ∧ x = (m : Rat)
  | 0 => by simp [fallingFact]
  | n + 1 => by
    rw [fallingFact, Rat.mul_eq_zero, fallingFact_eq_zero_iff x n]
    constructor
    · rintro (⟨m, hm, rfl⟩ | h)
      · exact ⟨m, by omega, rfl⟩
      · exact ⟨n, by omega, by grind⟩
    · rintro ⟨m, hm, rfl⟩
      by_cases h : m < n
      · exact Or.inl ⟨m, h, rfl⟩
      · have : m = n := by omega
        subst this
        exact Or.inr (by grind)

theorem fussCatalan_eq_zero_iff_proof (r : Rat) (k : Nat) (hk : 0 < k) :
    fussCatalan r k = 0 ↔ ∃ s : Nat, s < k - 1 ∧ r = (s : Rat) / (k : Rat) - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : ((n + 1 : Nat) : Rat) ≠ 0 := by
    intro h; have := Rat.natCast_eq_zero_iff.mp h; omega
  have hf : ((fact n : Nat) : Rat) ≠ 0 := by
    intro h; have := Rat.natCast_eq_zero_iff.mp h; have := fact_pos n; omega
  have key : fussCatalan r (n + 1) = 0 ↔ fallingFact ((r + 1) * ((n + 1 : Nat) : Rat)) n = 0 := by
    simp only [fussCatalan, binomQ]
    constructor
    · intro h; grind
    · intro h; rw [h]; grind
  rw [key, fallingFact_eq_zero_iff]
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, by grind⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, by grind⟩

/-- Strengthened Theorem 3d with exact `↔` characterisation of Fuss–Catalan roots. -/
theorem root_collapse_dichotomy_vs_fussCatalan_iff_proof (r : Rat) :
    (((1 : Rat) / 2) * betaK r 5 ^ 2 = ((1 : Rat) / 8) * (10 * r + 7) ^ 2) ∧
    (((1 : Rat) / 6) * betaK r 6 ^ 3 = ((4 : Rat) / 3) * (3 * r + 2) ^ 3) ∧
    (∀ k : Nat, 0 < k → (fussCatalan r k = 0 ↔ ∃ s : Nat, s < k - 1 ∧ r = (s : Rat) / (k : Rat) - 1)) :=
  ⟨(root_collapse_dichotomy_vs_fussCatalan_proof r).1,
   (root_collapse_dichotomy_vs_fussCatalan_proof r).2.1,
   fun k hk => fussCatalan_eq_zero_iff_proof r k hk⟩

end FussCatalanBridge

end
