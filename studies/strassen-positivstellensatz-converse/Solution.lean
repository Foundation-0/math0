/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import StrassenPositivstellensatz.Defs
import StrassenPositivstellensatz.Bridge

@[expose] public section

namespace StrassenConverse

theorem concrete_semirings_valid :
    IsPreorderedCommSemiring Z2Semiring.ops ∧ IsPreorderedCommSemiring TensorProfile.ops :=
  StrassenBridge.concrete_semirings_valid

theorem catalytic_obstruction_sound {α : Type} {S : PreorderedSemiringOps α}
    (φ : RatSpectralPoint S) {x y z : α} (hcat : S.le (S.mul x z) (S.mul y z))
    (hz : 0 < φ.eval z) : φ.eval x ≤ φ.eval y :=
  StrassenBridge.catalytic_obstruction_sound φ hcat hz

theorem single_power_catalyst_sound {α : Type} {S : PreorderedSemiringOps α}
    (φ : RatSpectralPoint S) {x y z : α} {n : Nat} (hn : 1 ≤ n)
    (hpow : S.le (S.mul (S.pow x n) z) (S.mul (S.pow y n) z))
    (hz : 0 < φ.eval z) : φ.eval x ≤ φ.eval y :=
  StrassenBridge.single_power_catalyst_sound φ hn hpow hz

theorem asymptotic_amortization_sound {α : Type} {S : PreorderedSemiringOps α}
    (φ : RatSpectralPoint S) {x y z w : α} (hz : 0 < φ.eval z)
    (hamort : ∀ n : Nat, 1 ≤ n → S.le (S.mul (S.pow x n) z) (S.mul (S.pow y n) w)) :
    φ.eval x ≤ φ.eval y :=
  StrassenBridge.asymptotic_amortization_sound φ hz hamort

theorem farkas_strong_dichotomy {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) :
    (FarkasPrimal A b ∨ FarkasDual A b) ∧ ¬ (FarkasPrimal A b ∧ FarkasDual A b) :=
  StrassenBridge.farkas_strong_dichotomy A b

theorem farkas_iff_not_dual {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) :
    FarkasPrimal A b ↔ ¬ FarkasDual A b :=
  StrassenBridge.farkas_iff_not_dual A b

theorem conic_farkas_duality {m n : Nat} (M : Fin m → Fin n → Rat) (c : Fin n → Rat) :
    (ConicCertificate M c ↔ ¬ ConicSeparator M c) ∧ (ConicCertificate M c ∨ ConicSeparator M c) :=
  StrassenBridge.conic_farkas_duality M c

theorem nat_cone_farkas_duality {m n : Nat} (u v : Fin m → Fin n → Nat) (x y : Fin n → Nat) :
    (NatCatalyticCert u v x y ↔ ¬ NatConeSeparator u v x y) ∧
    (NatCatalyticCert u v x y ∨ NatConeSeparator u v x y) :=
  StrassenBridge.nat_cone_farkas_duality u v x y

theorem z2_spectral_classification :
    (∃ φ : RatSpectralPoint Z2Semiring.ops, ∀ x : Z2Semiring, φ.eval x = ((x.even + x.odd : Nat) : Rat)) ∧
    (∀ (φ : RatSpectralPoint Z2Semiring.ops) (x : Z2Semiring), φ.eval x = ((x.even + x.odd : Nat) : Rat)) :=
  StrassenBridge.z2_spectral_classification

theorem z2_catalytic_positivstellensatz_converse (x y : Z2Semiring) :
    ((∀ φ : RatSpectralPoint Z2Semiring.ops, φ.eval x ≤ φ.eval y) ↔
      Z2Semiring.ops.le (Z2Semiring.ops.mul x Z2Semiring.catalyst) (Z2Semiring.ops.mul y Z2Semiring.catalyst)) ∧
    ((∀ φ : RatSpectralPoint Z2Semiring.ops, φ.eval x ≤ φ.eval y) ↔
      ∀ n : Nat, Z2Semiring.ops.le
        (Z2Semiring.ops.mul (Z2Semiring.ops.pow x n) Z2Semiring.catalyst)
        (Z2Semiring.ops.mul (Z2Semiring.ops.pow y n) Z2Semiring.catalyst)) :=
  StrassenBridge.z2_catalytic_positivstellensatz_converse x y

theorem tensor_spectral_classification :
    (∀ j : Fin 4, ∃ φ : RatSpectralPoint TensorProfile.ops, ∀ x : TensorProfile, φ.eval x = ((x.coord j : Nat) : Rat)) ∧
    (∀ φ : RatSpectralPoint TensorProfile.ops, ∃ j : Fin 4, ∀ x : TensorProfile, φ.eval x = ((x.coord j : Nat) : Rat)) :=
  StrassenBridge.tensor_spectral_classification

theorem tensor_positivstellensatz_converse (x y : TensorProfile) :
    ((∀ φ : RatSpectralPoint TensorProfile.ops, φ.eval x ≤ φ.eval y) ↔ TensorProfile.ops.le x y) ∧
    ((∀ φ : RatSpectralPoint TensorProfile.ops, φ.eval x ≤ φ.eval y) ↔
      ∃ z w : TensorProfile, (∀ φ : RatSpectralPoint TensorProfile.ops, 0 < φ.eval z) ∧
        ∀ n : Nat, 1 ≤ n → TensorProfile.ops.le
          (TensorProfile.ops.mul (TensorProfile.ops.pow x n) z)
          (TensorProfile.ops.mul (TensorProfile.ops.pow y n) w)) :=
  StrassenBridge.tensor_positivstellensatz_converse x y

theorem catalytic_cone_positivstellensatz {m : Nat} (u v : Fin m → TensorProfile) (x y : TensorProfile) :
    ((∀ w : Fin 4 → Rat, (∀ j, 0 ≤ w j) →
      (∀ k : Fin m, TensorProfile.weightedSpectral w (u k) ≤ TensorProfile.weightedSpectral w (v k)) →
      TensorProfile.weightedSpectral w x ≤ TensorProfile.weightedSpectral w y) ↔
      TensorProfile.CatalyticConeDom u v x y) ∧
    (TensorProfile.SpectralConeSeparator u v x y ∨ TensorProfile.CatalyticConeDom u v x y) ∧
    ¬ (TensorProfile.SpectralConeSeparator u v x y ∧ TensorProfile.CatalyticConeDom u v x y) :=
  StrassenBridge.catalytic_cone_positivstellensatz u v x y

theorem finite_power_catalytic_positivstellensatz {m : Nat} (r : Nat)
    (u v : Fin m → TensorProfile) (x y : TensorProfile) :
    (∀ w : Fin 4 → Rat, (∀ j, 0 ≤ w j) →
      (∀ k : Fin m, TensorProfile.weightedSpectral w (TensorProfile.ops.pow (u k) r) ≤
        TensorProfile.weightedSpectral w (TensorProfile.ops.pow (v k) r)) →
      TensorProfile.weightedSpectral w (TensorProfile.ops.pow x r) ≤
      TensorProfile.weightedSpectral w (TensorProfile.ops.pow y r)) ↔
    TensorProfile.CatalyticConeDom (fun k => TensorProfile.ops.pow (u k) r)
      (fun k => TensorProfile.ops.pow (v k) r) (TensorProfile.ops.pow x r) (TensorProfile.ops.pow y r) :=
  StrassenBridge.finite_power_catalytic_positivstellensatz r u v x y

theorem mm222_rank_certificates_and_powers :
    (∀ {R : Nat} (c : MatMul22RankCert R) (a b : Fin 4 → Int) (k : Fin 4), c.eval a b k = mm222Eval a b k) ∧
    Nonempty (MatMul22RankCert 7) ∧ Nonempty (MatMul22RankCert 8) ∧
    (∀ φ : RatSpectralPoint TensorProfile.ops, φ.eval mm222Profile ≤ (7 : Rat)) ∧
    (∀ k : Nat, 1 ≤ k →
      (TensorProfile.ops.pow mm222Profile k).rankBound < (TensorProfile.ops.pow mm222NaiveProfile k).rankBound) ∧
    ((TensorProfile.ops.pow mm222Profile 3).rankBound = 343 ∧ (TensorProfile.ops.pow mm222NaiveProfile 3).rankBound = 512 ∧
     (TensorProfile.ops.pow mm222Profile 4).rankBound = 2401 ∧ (TensorProfile.ops.pow mm222NaiveProfile 4).rankBound = 4096 ∧
     (TensorProfile.ops.pow mm222Profile 5).rankBound = 16807 ∧ (TensorProfile.ops.pow mm222NaiveProfile 5).rankBound = 32768) :=
  StrassenBridge.mm222_rank_certificates_and_powers

theorem boolean_kron_id_rank_additive_and_derange3 :
    (∀ {m n : Nat} (N : Nat) (B : BoolMat m n), matWeight (kronBool (idBoolMat N) B) = N * matWeight B) ∧
    (∀ {m n r : Nat} (N : Nat) (B : BoolMat m n), HasSumRankLe B r → HasSumRankLe (kronBool (idBoolMat N) B) (N * r)) ∧
    (∀ {m n r : Nat} (N : Nat) (B : BoolMat m n), (∀ k < r, ¬ HasSumRankLe B k) → ∀ k < N * r, ¬ HasSumRankLe (kronBool (idBoolMat N) B) k) ∧
    (matWeight derange3 = 6 ∧ HasSumRankLe derange3 3 ∧ (∀ k < 3, ¬ HasSumRankLe derange3 k)) ∧
    (∀ N : Nat, matWeight (kronBool (idBoolMat N) derange3) = 6 * N ∧ HasSumRankLe (kronBool (idBoolMat N) derange3) (3 * N) ∧
      (∀ k < 3 * N, ¬ HasSumRankLe (kronBool (idBoolMat N) derange3) k) ∧
      ∀ φ : RatSpectralPoint TensorProfile.ops, φ.eval ⟨3 * N, 3 * N, 6 * N, 3 * N⟩ = (N : Rat) * φ.eval ⟨3, 3, 6, 3⟩) :=
  StrassenBridge.boolean_kron_id_rank_additive_and_derange3

theorem two_move_pareto_boundary :
    (∀ a b : Nat, TensorProfile.CatalyticConeDom move2U move2V ⟨0, 0, 1, 1⟩ ⟨a, b, 0, 0⟩ ↔ 19 ≤ a ∧ 19 ≤ b) ∧
    TensorProfile.CatalyticConeDom move2U move2V ⟨0, 0, 1, 1⟩ ⟨19, 19, 0, 0⟩ ∧
    TensorProfile.SpectralConeSeparator move2U move2V ⟨0, 0, 1, 1⟩ ⟨18, 18, 0, 0⟩ :=
  StrassenBridge.two_move_pareto_boundary

theorem z2_parity_and_zero_catalyst_obstructions :
    ((∀ φ : RatSpectralPoint Z2Semiring.ops, φ.eval ⟨0, 2⟩ ≤ φ.eval ⟨3, 0⟩) ∧
     (∀ n : Nat, Z2Semiring.ops.le (Z2Semiring.ops.mul (Z2Semiring.ops.pow ⟨0, 2⟩ n) Z2Semiring.catalyst)
       (Z2Semiring.ops.mul (Z2Semiring.ops.pow ⟨3, 0⟩ n) Z2Semiring.catalyst)) ∧
     (∀ k : Nat, ¬ Z2Semiring.ops.le (Z2Semiring.ops.pow ⟨0, 2⟩ (2 * k + 1)) (Z2Semiring.ops.pow ⟨3, 0⟩ (2 * k + 1)))) ∧
    ((∀ n : Nat, TensorProfile.ops.le (TensorProfile.ops.mul (TensorProfile.ops.pow mm222NaiveProfile n) ⟨1, 1, 1, 0⟩)
       (TensorProfile.ops.mul (TensorProfile.ops.pow mm222Profile n) ⟨1, 1, 1, 0⟩)) ∧
     ∃ φ : RatSpectralPoint TensorProfile.ops, φ.eval mm222Profile < φ.eval mm222NaiveProfile) :=
  StrassenBridge.z2_parity_and_zero_catalyst_obstructions

theorem signed_and_nonsubmult_obstructions :
    (signedChar Z2Semiring.ops.zero = 0 ∧ signedChar Z2Semiring.ops.one = 1 ∧
     (∀ a b, signedChar (Z2Semiring.ops.add a b) = signedChar a + signedChar b) ∧
     (∀ a b, signedChar (Z2Semiring.ops.mul a b) = signedChar a * signedChar b) ∧ signedChar ⟨0, 1⟩ < 0 ∧
     (Z2Semiring.ops.le ⟨1, 0⟩ ⟨1, 2⟩ ∧ signedChar ⟨1, 2⟩ < signedChar ⟨1, 0⟩) ∧
     (signedChar ⟨0, 3⟩ < signedChar ⟨2, 0⟩ ∧
      signedChar (Z2Semiring.ops.mul ⟨2, 0⟩ ⟨2, 0⟩) < signedChar (Z2Semiring.ops.mul ⟨0, 3⟩ ⟨0, 3⟩))) ∧
    ((∀ x, 0 ≤ avgFunctional x) ∧ avgFunctional TensorProfile.ops.zero = 0 ∧ avgFunctional TensorProfile.ops.one = 1 ∧
     (∀ x y, avgFunctional (TensorProfile.ops.add x y) = avgFunctional x + avgFunctional y) ∧
     (∀ x y, TensorProfile.ops.le x y → avgFunctional x ≤ avgFunctional y) ∧
     avgFunctional mm222Profile * avgFunctional mm222Profile < avgFunctional (TensorProfile.ops.pow mm222Profile 2) ∧
     avgFunctional (TensorProfile.ops.pow mm222Profile 1) < avgFunctional (TensorProfile.ops.pow (TensorProfile.ops.smul 6 TensorProfile.ops.one) 1) ∧
     avgFunctional (TensorProfile.ops.pow mm222Profile 2) < avgFunctional (TensorProfile.ops.pow (TensorProfile.ops.smul 6 TensorProfile.ops.one) 2) ∧
     avgFunctional (TensorProfile.ops.pow mm222Profile 3) < avgFunctional (TensorProfile.ops.pow (TensorProfile.ops.smul 6 TensorProfile.ops.one) 3) ∧
     avgFunctional (TensorProfile.ops.pow (TensorProfile.ops.smul 6 TensorProfile.ops.one) 4) < avgFunctional (TensorProfile.ops.pow mm222Profile 4)) :=
  StrassenBridge.signed_and_nonsubmult_obstructions

theorem farkas_scaling_necessity_and_boundary_obstruction :
    (∀ q : Fin 1 → Nat, ¬ TensorProfile.ops.le
      (TensorProfile.ops.add (TensorProfile.ops.smul 1 ⟨0, 0, 0, 1⟩) (TensorProfile.sumProfile (fun k => TensorProfile.ops.smul (q k) (move1V k))))
      (TensorProfile.ops.add (TensorProfile.ops.smul 1 ⟨2, 2, 2, 0⟩) (TensorProfile.sumProfile (fun k => TensorProfile.ops.smul (q k) (move1U k))))) ∧
    TensorProfile.CatalyticConeDom move1U move1V ⟨0, 0, 0, 1⟩ ⟨2, 2, 2, 0⟩ ∧
    (∀ w : Fin 4 → Rat, (∀ j, 0 ≤ w j) →
      (∀ k : Fin 1, TensorProfile.weightedSpectral w (move1U k) ≤ TensorProfile.weightedSpectral w (move1V k)) →
      TensorProfile.weightedSpectral w ⟨0, 0, 0, 1⟩ ≤ TensorProfile.weightedSpectral w ⟨2, 2, 2, 0⟩) ∧
    TensorProfile.SpectralConeSeparator move1U move1V ⟨0, 0, 0, 2⟩ ⟨1, 1, 1, 0⟩ ∧
    ¬ TensorProfile.CatalyticConeDom move1U move1V ⟨0, 0, 0, 2⟩ ⟨1, 1, 1, 0⟩ :=
  StrassenBridge.farkas_scaling_necessity_and_boundary_obstruction

end StrassenConverse

end
