/-
  Dividing a sum of rank-one matrices by a prime does not increase the rank mod p.

  `prime_divisible_sum_rank_le`: if Σ_{q ∈ L} q.1 ⊗ q.2 = p·N over Z (entrywise) with p prime,
  then N has rank at most |L| over F_p, i.e. N ≡ Σ_{q ∈ L'} q.1 ⊗ q.2 (mod p) for some L' with
  |L'| ≤ |L|. Index types are arbitrary; everything is integer arithmetic.
-/
import PrimeModP2Lifting.Core
import PrimeModP2Lifting.Prime

namespace PrimeModP2Lifting

def msum {α β : Type} (L : List ((α → Int) × (β → Int))) (i : α) (j : β) : Int :=
  (L.map fun q => q.1 i * q.2 j).sum

/-- `N` has rank at most `k` modulo `p` -/
def PRankLe {α β : Type} (p : Nat) (N : α → β → Int) (k : Nat) : Prop :=
  ∃ L' : List ((α → Int) × (β → Int)), L'.length ≤ k ∧ ∀ i j, (p : Int) ∣ N i j - msum L' i j

theorem msum_nil {α β : Type} (i : α) (j : β) :
    msum ([] : List ((α → Int) × (β → Int))) i j = 0 := rfl

theorem msum_cons {α β : Type} (q : (α → Int) × (β → Int)) (L : List ((α → Int) × (β → Int)))
    (i : α) (j : β) : msum (q :: L) i j = q.1 i * q.2 j + msum L i j := by
  simp only [msum, List.map_cons, List.sum_cons]

theorem PRankLe_mono {α β : Type} {p : Nat} {N : α → β → Int} {k m : Nat} (h : PRankLe p N k)
    (hkm : k ≤ m) : PRankLe p N m := by
  obtain ⟨L', hl, hL'⟩ := h
  exact ⟨L', by omega, hL'⟩

/-- shearing the first factors by a fixed row -/
theorem msum_shear {α β : Type} (L : List ((α → Int) × (β → Int))) (A : α → Int) (i0 i : α)
    (j : β) :
    msum (L.map fun q => ((fun i => q.1 i - q.1 i0 * A i), q.2)) i j =
      msum L i j - A i * msum L i0 j := by
  induction L with
  | nil => simp [msum]
  | cons q L ih =>
    rw [List.map_cons, msum_cons, msum_cons, msum_cons, ih]
    dsimp only
    rw [Int.sub_mul, Int.mul_add]
    have e : q.1 i0 * A i * q.2 j = A i * (q.1 i0 * q.2 j) := by
      rw [Int.mul_comm (q.1 i0) (A i), Int.mul_assoc]
    omega

/-- peel step when the head left factor is divisible by p -/
theorem peel_divisible {α β : Type} {p : Nat} (n : Nat)
    (ih : ∀ (L : List ((α → Int) × (β → Int))), L.length = n →
      ∀ N : α → β → Int, (∀ i j, msum L i j = p * N i j) → PRankLe p N n)
    (A : α → Int) (W : β → Int) (L : List ((α → Int) × (β → Int))) (hLn : L.length = n)
    (N : α → β → Int) (hrow : ∀ i j, A i * W j + msum L i j = p * N i j)
    (hA : ∀ i, (p : Int) ∣ A i) : PRankLe p N (n + 1) := by
  have hA' : ∀ i, A i = p * (A i / p) := fun i => (Int.mul_ediv_cancel' (hA i)).symm
  obtain ⟨L'', hlen, hL''⟩ := ih L hLn (fun i j => N i j - (A i / p) * W j) (by
    intro i j
    have h1 := hrow i j
    have h2 : A i * W j = p * ((A i / p) * W j) := by
      rw [← Int.mul_assoc, ← hA' i]
    rw [Int.mul_sub]
    omega)
  refine ⟨((fun i => A i / p), W) :: L'', by simp only [List.length_cons]; omega,
    fun i j => ?_⟩
  have e : N i j - msum (((fun i => A i / p), W) :: L'') i j =
      (N i j - (A i / p) * W j) - msum L'' i j := by
    rw [msum_cons]; dsimp only; omega
  rw [e]; exact hL'' i j

/-- shear-and-peel step when some entry of the head left factor is a unit mod p -/
theorem peel_unit {α β : Type} {p : Nat} (n : Nat)
    (ih : ∀ (L : List ((α → Int) × (β → Int))), L.length = n →
      ∀ N : α → β → Int, (∀ i j, msum L i j = p * N i j) → PRankLe p N n)
    (A : α → Int) (W : β → Int) (L : List ((α → Int) × (β → Int))) (hLn : L.length = n)
    (N : α → β → Int) (hrow : ∀ i j, A i * W j + msum L i j = p * N i j)
    (i0 : α) (u : Int) (hu : (p : Int) ∣ u * A i0 - 1) : PRankLe p N (n + 1) := by
  -- row i0 forces p ∣ W + u·(Σ_s A_s(i0) W_s)
  have hev : ∀ j, (p : Int) ∣ W j + u * msum L i0 j := by
    intro j
    obtain ⟨c, hc⟩ := hu
    have h1 := hrow i0 j
    refine ⟨u * N i0 j - c * W j, ?_⟩
    have e1 : u * (A i0 * W j + msum L i0 j) = u * ((p : Int) * N i0 j) := by rw [h1]
    have e2 : (u * A i0 - 1) * W j = (p : Int) * c * W j := by rw [hc]
    grind
  obtain ⟨W', hW'⟩ : ∃ W' : β → Int, ∀ j, W j + u * msum L i0 j = p * W' j :=
    ⟨fun j => (W j + u * msum L i0 j) / p, fun j => (Int.mul_ediv_cancel' (hev j)).symm⟩
  -- shear: A_s ← A_s − A_s(i0)·(u·A)
  obtain ⟨L₁, hL₁len, hL₁sum⟩ : ∃ L₁ : List ((α → Int) × (β → Int)), L₁.length = n ∧
      ∀ i j, msum L₁ i j = msum L i j - (u * A i) * msum L i0 j :=
    ⟨L.map fun q => ((fun i => q.1 i - q.1 i0 * (u * A i)), q.2),
      by rw [List.length_map]; exact hLn, fun i j => msum_shear L (fun i => u * A i) i0 i j⟩
  obtain ⟨L'', hlen, hL''⟩ := ih L₁ hL₁len (fun i j => N i j - A i * W' j) (by
    intro i j
    have h1 := hL₁sum i j
    have h2 := hrow i j
    have h3 : A i * W j + (u * A i) * msum L i0 j = p * (A i * W' j) := by
      rw [Int.mul_comm u (A i), Int.mul_assoc, ← Int.mul_add, hW' j, Int.mul_left_comm]
    rw [Int.mul_sub]
    omega)
  refine ⟨(A, W') :: L'', by simp only [List.length_cons]; omega, fun i j => ?_⟩
  have e : N i j - msum ((A, W') :: L'') i j = (N i j - A i * W' j) - msum L'' i j := by
    rw [msum_cons]; dsimp only; omega
  rw [e]; exact hL'' i j

theorem prime_divisible_sum_rank_le_aux {α β : Type} {p : Nat} (hp : IsPrime p) (n : Nat) :
    ∀ (L : List ((α → Int) × (β → Int))), L.length = n →
      ∀ N : α → β → Int, (∀ i j, msum L i j = p * N i j) → PRankLe p N n := by
  induction n with
  | zero =>
    intro L hL N h
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero hL
    subst hL0
    refine ⟨[], Nat.le_refl _, fun i j => ?_⟩
    have := h i j
    rw [msum_nil] at this ⊢
    have hN : N i j = 0 := by
      rcases Int.mul_eq_zero.1 this.symm with h0 | h0
      · exact absurd h0 hp.ne_zero
      · exact h0
    exact ⟨0, by omega⟩
  | succ n ih =>
    intro L hL N h
    rcases L with _ | ⟨⟨A, W⟩, L⟩
    · simp at hL
    have hLn : L.length = n := by simp only [List.length_cons] at hL; omega
    have hrow : ∀ i j, A i * W j + msum L i j = p * N i j := by
      intro i j; have := h i j; rw [msum_cons] at this; exact this
    by_cases hA : ∀ i, (p : Int) ∣ A i
    · exact peel_divisible n ih A W L hLn N hrow hA
    · obtain ⟨i0, hi0⟩ := exists_not_of_not_forall hA
      obtain ⟨u, hu⟩ := inv_mod_prime hp hi0
      exact peel_unit n ih A W L hLn N hrow i0 u hu

/-- **Division lemma.** If a sum of |L| integer rank-one matrices is p·N entrywise with p prime,
then N has rank at most |L| modulo p. -/
theorem prime_divisible_sum_rank_le {α β : Type} {p : Nat} (hp : IsPrime p)
    (L : List ((α → Int) × (β → Int))) (N : α → β → Int) (h : ∀ i j, msum L i j = p * N i j) :
    PRankLe p N L.length :=
  prime_divisible_sum_rank_le_aux hp L.length L rfl N h

end PrimeModP2Lifting
