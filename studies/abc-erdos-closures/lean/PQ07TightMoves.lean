import StrassenPositivstellensatz.StrassenConverse

/-! Tight constraints for the finite-power PQ-07 converse.
The two orientations of each equality get independent natural multiplicities. -/
namespace StrassenPositivstellensatz.TensorProfile

def withTight {m k : Nat} (u : Fin m → TensorProfile) (a b : Fin k → TensorProfile) :
    Fin (m + (k + k)) → TensorProfile :=
  Fin.addCases (motive := fun _ => TensorProfile) u
    (Fin.addCases (motive := fun _ => TensorProfile) a b)

theorem finite_power_tight_moves {m k : Nat} (r : Nat)
    (u v : Fin m → TensorProfile) (a b : Fin k → TensorProfile) (x y : TensorProfile) :
    (∀ w : Fin 4 → RatQ,
      (∀ j, RatQ.le RatQ.zero (w j)) →
      (∀ i, RatQ.le (weightedSpectral w (pow (u i) r)) (weightedSpectral w (pow (v i) r))) →
      (∀ i, RatQ.eqv (weightedSpectral w (pow (a i) r)) (weightedSpectral w (pow (b i) r))) →
      RatQ.le (weightedSpectral w (pow x r)) (weightedSpectral w (pow y r))) ↔
    CatalyticConeDom (fun i => pow (withTight u a b i) r) (fun i => pow (withTight v b a i) r)
      (pow x r) (pow y r) := by
  rw [← finite_power_catalytic_positivstellensatz r (withTight u a b) (withTight v b a)]
  constructor
  · intro h w hw moves
    apply h w hw
    · intro i
      simpa only [withTight, Fin.addCases_left] using moves (Fin.castAdd (k+k) i)
    · intro i
      apply RatQ.le_antisymm_eqv
      · simpa only [withTight, Fin.addCases_right, Fin.addCases_left] using
          moves (Fin.natAdd m (Fin.castAdd k i))
      · simpa only [withTight, Fin.addCases_right] using moves (Fin.natAdd m (Fin.natAdd k i))
  · intro h w hw moves tight
    apply h w hw
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [withTight, Fin.addCases_left] using moves i
    | right i =>
      induction i using Fin.addCases with
      | left i => simpa only [withTight, Fin.addCases_right, Fin.addCases_left] using
          RatQ.le_of_eqv (tight i)
      | right i => simpa only [withTight, Fin.addCases_right] using
          RatQ.le_of_eqv (RatQ.eqv_symm (tight i))

#print axioms finite_power_tight_moves
end StrassenPositivstellensatz.TensorProfile
