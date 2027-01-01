/-
  Kernel-checked censuses of 2×2×2 tensors (by `decide +kernel`, no native code):
  over F₂ exactly 12 of 256 tensors are outside sigma_2 ∪ Tan (244 inside), while Cayley's
  hyperdeterminant is odd on 120; over F₃ exactly 864 of 6561 are outside (5697 inside).
-/
import Delta2SegreTangent.Criterion

namespace Delta2SegreTangent

/-- the 2×2×2 tensor over {0,1} with binary digits of `n` (entry (i,j,k) is digit 4i+2j+k) -/
def bin2 (n : Nat) : T222 := fun i j k => ((n / 2 ^ (4 * i.val + 2 * j.val + k.val)) % 2 : Nat)

/-- the 2×2×2 tensor over {0,1,2} with ternary digits of `n` -/
def tern3 (n : Nat) : T222 := fun i j k => ((n / 3 ^ (4 * i.val + 2 * j.val + k.val)) % 3 : Nat)

theorem prime_three : NatPrime 3 := by
  refine ⟨by decide, fun m hm => ?_⟩
  have hle : m ≤ 3 := Nat.le_of_dvd (by decide) hm
  have : m ≠ 0 := by
    rintro rfl
    exact absurd (Nat.eq_zero_of_zero_dvd hm) (by decide)
  have : m ≠ 2 := by
    rintro rfl
    exact absurd hm (by decide)
  omega

/-- F₂: a 2×2×2 tensor is outside sigma_2 ∪ Tan iff all three pencil coefficients are odd -/
theorem not_secTan_two_iff (T : T222) :
    ¬ SecTan 2 T ↔ (qA T % 2 = 1 ∧ qB T % 2 = 1 ∧ qC T % 2 = 1) := by
  have e : SecTan 2 T ↔ Isotropic 2 T := secTan_iff_isotropic prime_two T
  rw [e, isotropic_two_iff]
  omega

/-- F₃: a 2×2×2 tensor is outside sigma_2 ∪ Tan iff its hyperdeterminant is ≡ 2 (a non-square) -/
theorem not_secTan_three_iff (T : T222) : ¬ SecTan 3 T ↔ cayley T % 3 = 2 := by
  have e : SecTan 3 T ↔ ∃ d : Int, (3 : Int) ∣ cayley T - d * d :=
    (secTan_iff_isotropic prime_three T).trans
      (isotropic_iff_cayley_square prime_three (by decide) T)
  rw [e]
  constructor
  · intro h
    have h0 : ¬ ((3 : Int) ∣ cayley T - 0 * 0) := fun hd => h ⟨0, hd⟩
    have h1 : ¬ ((3 : Int) ∣ cayley T - 1 * 1) := fun hd => h ⟨1, hd⟩
    omega
  · intro h ⟨d, hd⟩
    have hsq : (d * d) % 3 = 0 ∨ (d * d) % 3 = 1 := by
      rw [Int.mul_emod]
      have : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases this with h' | h' | h' <;> rw [h'] <;> decide
    omega

theorem census_f2_excluded :
    (List.range 256).countP (fun n => qA (bin2 n) % 2 == 1 && qB (bin2 n) % 2 == 1 &&
      qC (bin2 n) % 2 == 1) = 12 := by decide +kernel

theorem census_f2_cayley_odd :
    (List.range 256).countP (fun n => cayley (bin2 n) % 2 == 1) = 120 := by decide +kernel

theorem census_f3_excluded :
    (List.range 6561).countP (fun n => cayley (tern3 n) % 3 == 2) = 864 := by decide +kernel

theorem census_f3_cayley_nonzero :
    (List.range 6561).countP (fun n => cayley (tern3 n) % 3 != 0) = 4320 := by decide +kernel

end Delta2SegreTangent
