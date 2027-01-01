import SimplicialTopology.Soundness
import SimplicialTopology.StoredParity0
import SimplicialTopology.StoredParity1
import SimplicialTopology.StoredParity2
import SimplicialTopology.MutantData0
import SimplicialTopology.MutantData1
import SimplicialTopology.MutantData2
import SimplicialTopology.MutantData3
import SimplicialTopology.MutantData4
import SimplicialTopology.MutantData5
import SimplicialTopology.MutantData6
import SimplicialTopology.MutantData7
import SimplicialTopology.MutantData8
import SimplicialTopology.MutantData9
import SimplicialTopology.MutantData10
import SimplicialTopology.MutantData11

/-!
# Stored certificates, random corruptions and what they prove

The kernel evaluates the checker on every stored certificate and on every
random corruption, and finds the verdict and fault code computed by the
Python program. Accepted certificates prove their claims by `check_sound`.
-/

namespace SimplicialTopology

/-- All corruptions with their verdicts. -/
def mutantRows : List (Cert × List Edit × Nat) :=
  mutants0 ++ mutants1 ++ mutants2 ++ mutants3 ++ mutants4 ++ mutants5 ++ mutants6 ++ mutants7
    ++ mutants8 ++ mutants9 ++ mutants10 ++ mutants11

/-- **Parity.** The Lean kernel and the Python program give the same verdict, fault code included,
on all stored certificates and all random corruptions. -/
theorem parity : (∀ r ∈ storedRows, verdict r.1 = r.2) ∧
    ∀ r ∈ mutantRows, verdict (applyAll r.1 r.2.1) = r.2.2 := by
  have key : ∀ {L : List (Cert × List Edit × Nat)},
      L.all (fun r => verdict (applyAll r.1 r.2.1) == r.2.2) = true →
        ∀ r ∈ L, verdict (applyAll r.1 r.2.1) = r.2.2 :=
    fun h r hr => beq_iff_eq.1 (List.all_eq_true.1 h r hr)
  have hs : storedRows.all (fun r => verdict r.1 == r.2) = true := by
    simp only [storedRows, List.all_append, stored0_parity, stored1_parity, stored2_parity,
      Bool.and_self]
  refine ⟨fun r hr => beq_iff_eq.1 (List.all_eq_true.1 hs r hr), ?_⟩
  apply key
  simp only [mutantRows, List.all_append, mutants0_parity, mutants1_parity, mutants2_parity, mutants3_parity, mutants4_parity,
    mutants5_parity, mutants6_parity, mutants7_parity, mutants8_parity, mutants9_parity,
    mutants10_parity, mutants11_parity, Bool.and_self]

/-- Number of stored certificates, of accepted ones, and of corruptions. -/
theorem counts : storedRows.length = 138 ∧
    (storedRows.filter (fun r => r.2 == 0)).length = 94 ∧ mutantRows.length = 1200 := by
  decide +kernel

/-- Every stored certificate with verdict zero proves its claim. -/
theorem stored_claims : ∀ r ∈ storedRows, r.2 = 0 → Claim r.1 := fun r hr h =>
  verdict_sound r.1 ((parity.1 r hr).trans h)

/-- Every corruption that is still accepted proves its (new) claim. -/
theorem mutant_claims : ∀ r ∈ mutantRows, r.2.2 = 0 → Claim (applyAll r.1 r.2.1) := fun r hr h =>
  verdict_sound _ ((parity.2 r hr).trans h)

end SimplicialTopology
