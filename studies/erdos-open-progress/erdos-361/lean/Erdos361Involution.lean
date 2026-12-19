import Init.Data.List
import Init.Omega

namespace Erdos361

/-- A list independent for an involution contains no matched pair. -/
def PairIndependent {α : Type} (φ : α → α) (A : List α) : Prop :=
  ∀ z ∈ A, φ z ∉ A

/-- A finite universe decomposed into distinct two-element involution pairs. -/
inductive InvolutionPairs {α : Type} [BEq α] (φ : α → α) : List α → Prop where
  | nil : InvolutionPairs φ []
  | cons {z : α} {zs : List α} :
      z ∉ zs →
      φ z ∈ zs →
      φ z ≠ z →
      InvolutionPairs φ (zs.erase (φ z)) →
      InvolutionPairs φ (z :: zs)

theorem not_mem_erase_self {α : Type} [BEq α] [LawfulBEq α]
    (a : α) (l : List α) (hl : l.Nodup) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons b l ih =>
      have hnodup := List.nodup_cons.mp hl
      by_cases h : b = a
      · subst b
        simp [hnodup.1]
      · have hbe : ¬(b == a) = true := by
          simpa only [beq_iff_eq] using h
        simp [List.erase_cons_tail hbe, Ne.symm h, ih hnodup.2]

theorem ne_of_mem_erase {α : Type} [BEq α] [LawfulBEq α]
    {a b : α} {l : List α} (hl : l.Nodup) (h : a ∈ l.erase b) : a ≠ b := by
  intro hab
  subst a
  exact not_mem_erase_self b l hl h

/-- At most one point per pair gives the exact half-density upper bound. -/
theorem independent_length_two_mul_le {α : Type} [BEq α] [LawfulBEq α]
    {φ : α → α} {U A : List α}
    (hU : InvolutionPairs φ U) (hA : A.Nodup)
    (hsub : A ⊆ U) (hind : PairIndependent φ A) :
    2 * A.length ≤ U.length := by
  induction hU generalizing A with
  | nil =>
      have hnil : A = [] := List.eq_nil_of_subset_nil hsub
      simp [hnil]
  | @cons z zs hznot hzmem hzne hpair ih =>
      let U' := zs.erase (φ z)
      let A' := (A.erase z).erase (φ z)
      have hA'nodup : A'.Nodup := (hA.erase z).erase (φ z)
      have hA'sub : A' ⊆ U' := by
        intro x hx
        have hxA : x ∈ A := List.mem_of_mem_erase (List.mem_of_mem_erase hx)
        have hxU : x ∈ z :: zs := hsub hxA
        have hxz : x ≠ z := ne_of_mem_erase hA (List.mem_of_mem_erase hx)
        have hxφ : x ≠ φ z := ne_of_mem_erase (hA.erase z) hx
        rcases List.mem_cons.mp hxU with rfl | hxzs
        · exact (hxz rfl).elim
        · exact (List.mem_erase_of_ne hxφ).mpr hxzs
      have hA'ind : PairIndependent φ A' := by
        intro x hx hφx
        apply hind x (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
        exact List.mem_of_mem_erase (List.mem_of_mem_erase hφx)
      have ih' := ih hA'nodup hA'sub hA'ind
      have hUlen : U'.length + 2 = (z :: zs).length := by
        dsimp [U']
        rw [List.length_erase]
        simp only [hzmem, ↓reduceIte]
        have : 0 < zs.length := List.length_pos_iff.mpr (by
          intro hnil
          rw [hnil] at hzmem
          exact List.not_mem_nil hzmem)
        omega
      have hAlen : A.length ≤ A'.length + 1 := by
        by_cases hz : z ∈ A
        · by_cases hφ : φ z ∈ A
          · exact (hind z hz hφ).elim
          · have hφ' : φ z ∉ A.erase z := by
              intro h
              exact hφ (List.mem_of_mem_erase h)
            simp only [A', List.length_erase, hz, hφ', ↓reduceIte]
            have : 0 < A.length := List.length_pos_iff.mpr (by
              intro hnil
              rw [hnil] at hz
              exact List.not_mem_nil hz)
            omega
        · by_cases hφ : φ z ∈ A
          · have hφ' : φ z ∈ A.erase z := (List.mem_erase_of_ne hzne).mpr hφ
            simp only [A', List.length_erase, hz, hφ', ↓reduceIte]
            have : 0 < A.length := List.length_pos_iff.mpr (by
              intro hnil
              rw [hnil] at hφ
              exact List.not_mem_nil hφ)
            omega
          · have hφ' : φ z ∉ A.erase z := by
              intro h
              exact hφ (List.mem_of_mem_erase h)
            simp only [A', List.length_erase, hz, hφ', ↓reduceIte]
            omega
      dsimp [U', A'] at ih' hAlen hUlen
      simp only [List.length_cons] at hUlen ⊢
      omega

/-- A closed, duplicate-free universe for a fixed-point-free involution pairs up. -/
theorem involutionPairs_of_closed {α : Type} [BEq α] [LawfulBEq α]
    (φ : α → α) (U : List α) (hU : U.Nodup) (hclosed : ∀ z ∈ U, φ z ∈ U)
    (hinv : ∀ z ∈ U, φ (φ z) = z) (hfixed : ∀ z ∈ U, φ z ≠ z) :
    InvolutionPairs φ U :=
  match U with
  | [] => InvolutionPairs.nil
  | z :: zs =>
    have hnodup := List.nodup_cons.mp hU
    have hzφ : φ z ∈ zs := by
      rcases List.mem_cons.mp (hclosed z (by simp)) with h | h
      · exact (hfixed z (by simp) h).elim
      · exact h
    have h_erase_closed : ∀ x ∈ zs.erase (φ z), φ x ∈ zs.erase (φ z) := by
      intro x hx
      have hxzs : x ∈ zs := List.mem_of_mem_erase hx
      have hxne : x ≠ φ z := ne_of_mem_erase hnodup.2 hx
      have hφxU : φ x ∈ z :: zs := hclosed x (by simp [hxzs])
      have hφxzs : φ x ∈ zs := by
        rcases List.mem_cons.mp hφxU with h | h
        · have : x = φ z := by
            have := congrArg φ h
            rw [hinv x (by simp [hxzs])] at this
            exact this
          exact (hxne this).elim
        · exact h
      have hφxne : φ x ≠ φ z := by
        intro h
        have : x = z := by
          have := congrArg φ h
          rw [hinv x (by simp [hxzs]), hinv z (by simp)] at this
          exact this
        subst x
        exact hnodup.1 hxzs
      exact (List.mem_erase_of_ne hφxne).mpr hφxzs
    have h_erase_inv : ∀ x ∈ zs.erase (φ z), φ (φ x) = x := by
      intro x hx
      apply hinv x
      simp [List.mem_of_mem_erase hx]
    have h_erase_fixed : ∀ x ∈ zs.erase (φ z), φ x ≠ x := by
      intro x hx
      apply hfixed x
      simp [List.mem_of_mem_erase hx]
    InvolutionPairs.cons hnodup.1 hzφ (hfixed z (by simp))
      (involutionPairs_of_closed φ (zs.erase (φ z))
        (hnodup.2.erase (φ z)) h_erase_closed h_erase_inv h_erase_fixed)
termination_by U.length
decreasing_by
  simp_wf
  rw [List.length_erase]
  have hzφ : φ z ∈ zs := by
    rcases List.mem_cons.mp (hclosed z (by simp)) with h | h
    · exact (hfixed z (by simp) h).elim
    · exact h
  simp [hzφ]
  omega

/-- The half-density bound for any closed finite fixed-point-free involution universe. -/
theorem closed_involution_length_two_mul_le {α : Type} [BEq α] [LawfulBEq α]
    (φ : α → α) (hinv : ∀ z, φ (φ z) = z) (hfixed : ∀ z, φ z ≠ z)
    {U A : List α} (hU : U.Nodup) (hclosed : ∀ z ∈ U, φ z ∈ U)
    (hA : A.Nodup) (hsub : A ⊆ U) (hind : PairIndependent φ A) :
    2 * A.length ≤ U.length :=
  independent_length_two_mul_le
    (involutionPairs_of_closed φ U hU hclosed (fun z _ => hinv z) (fun z _ => hfixed z)) hA hsub hind

/-- Corollary of `closed_involution_length_two_mul_le`: the hypothesis is stated for two
matchings φ and ψ, but only the φ-independence is used (the proof applies the previous theorem
to `hind.1`); ψ plays no role, so this says nothing specific about two matchings. -/
theorem union_two_matchings_length_two_mul_le {α : Type} [BEq α] [LawfulBEq α]
    (φ ψ : α → α)
    (hφinv : ∀ z, φ (φ z) = z) (hφfixed : ∀ z, φ z ≠ z)
    {U A : List α} (hU : U.Nodup) (hφclosed : ∀ z ∈ U, φ z ∈ U)
    (hA : A.Nodup) (hsub : A ⊆ U)
    (hind : PairIndependent φ A ∧ PairIndependent ψ A) :
    2 * A.length ≤ U.length :=
  closed_involution_length_two_mul_le φ hφinv hφfixed hU hφclosed hA hsub hind.1

/-- The constructive Q3 interval [floor(2N/3), N]. -/
def q3Interval (N : Nat) : List Nat :=
  List.range' (2 * N / 3) (N - 2 * N / 3 + 1) 1

theorem mem_q3Interval {N x : Nat} : x ∈ q3Interval N ↔
    2 * N / 3 ≤ x ∧ x ≤ N := by
  constructor
  · intro hx
    rw [q3Interval, List.mem_range'] at hx
    rcases hx with ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    rw [q3Interval, List.mem_range']
    refine ⟨x - 2 * N / 3, ?_, ?_⟩
    · omega
    · omega

theorem q3Interval_nodup (N : Nat) : (q3Interval N).Nodup := by
  exact List.nodup_range' 1 (by simp)

theorem q3Interval_length (N : Nat) :
    (q3Interval N).length = (N + 2) / 3 + 1 := by
  rw [q3Interval, List.length_range']
  omega

/-- No sublist of the Q3 interval has sum 2N when N ≥ 16. -/
theorem q3Interval_avoids_two_mul (N : Nat) (hN : 16 ≤ N) :
    ∀ B : List Nat, B.Sublist (q3Interval N) → B.sum ≠ 2 * N := by
  intro B hB hsum
  have hBnodup : B.Nodup := hB.nodup (q3Interval_nodup N)
  have hmem : ∀ x ∈ B, 2 * N / 3 ≤ x ∧ x ≤ N := by
    intro x hx
    exact mem_q3Interval.mp (hB.subset hx)
  cases B with
  | nil => simp at hsum; omega
  | cons x B =>
      cases B with
      | nil =>
          have hx := hmem x (by simp)
          simp at hsum
          omega
      | cons y B =>
          cases B with
          | nil =>
              have hx := hmem x (by simp)
              have hy := hmem y (by simp)
              have hxy : x ≠ y := by
                have h := List.nodup_cons.mp hBnodup
                intro heq
                subst y
                exact h.1 (by simp)
              simp at hsum
              omega
          | cons z rest =>
              have hx := hmem x (by simp)
              have hy := hmem y (by simp)
              have hz := hmem z (by simp)
              have hxy : x ≠ y := by
                have h := List.nodup_cons.mp hBnodup
                intro heq
                subst y
                exact h.1 (by simp)
              have hxz : x ≠ z := by
                have h := List.nodup_cons.mp hBnodup
                have htail := List.nodup_cons.mp h.2
                intro heq
                subst z
                exact h.1 (by simp)
              have hyz : y ≠ z := by
                have h := List.nodup_cons.mp hBnodup
                have htail := List.nodup_cons.mp h.2
                intro heq
                subst z
                exact htail.1 (by simp)
              simp only [List.sum_cons] at hsum
              have hgap : 2 * N < 3 * (2 * N / 3) + 3 := by omega
              omega

/-- The interval has exactly ceil(N/3)+1 elements. -/
theorem q3_lower_bound (N : Nat) (hN : 16 ≤ N) :
    (∀ B : List Nat, B.Sublist (q3Interval N) → B.sum ≠ 2 * N) ∧
    (q3Interval N).length = (N + 2) / 3 + 1 :=
  ⟨q3Interval_avoids_two_mul N hN, q3Interval_length N⟩

#print axioms Erdos361.closed_involution_length_two_mul_le
#print axioms Erdos361.union_two_matchings_length_two_mul_le
#print axioms Erdos361.q3_lower_bound

end Erdos361
