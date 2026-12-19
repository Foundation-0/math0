import Mathlib

/-!
The ABC hypothesis below unfolds the definition of radical in
google-deepmind/formal-conjectures, Wikipedia/ABC.lean.
Copyright 2025 The Formal Conjectures Authors, Apache-2.0.
-/
open UniqueFactorizationMonoid Filter

namespace Wave4

def FCAbc : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) < c}.Finite

private lemma pairwise {a b : ℕ} (h : a.Coprime b) :
    ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime := by
  have hac := Nat.coprime_self_add_right.mpr h
  have hbc := Nat.coprime_add_self_right.mpr h.symm
  intro x hx y hy hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> first
    | exact (hne rfl).elim
    | assumption
    | exact h.symm
    | exact hac.symm
    | exact hbc.symm

/-- A loss of c^δ permits a linear radical bound, with no coprimality
requirement. The gcd is paid for by the unreduced difference b. -/
theorem gap (habc : FCAbc) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
      (c : ℝ) ≤ K * (radical (a*c) : ℕ) * b * (c : ℝ) ^ δ := by
  obtain ⟨M,hM⟩ := (habc (δ/3) (by positivity)).bddAbove
  let K := (M.2.2 : ℝ) + 1
  have hK : 1 ≤ K := by unfold K; simp
  have pk : 0 < K := by linarith
  refine ⟨K,hK,?_⟩
  rintro a b _ ha hb rfl
  obtain ⟨x,y,hxy,hx,hy⟩ := Nat.exists_coprime a b
  let g := a.gcd b
  change a = x * g at hx
  change b = y * g at hy
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have px : 0 < x := Nat.pos_of_mul_pos_right (hx ▸ ha : 0 < x * g)
  have py : 0 < y := Nat.pos_of_mul_pos_right (hy ▸ hb : 0 < y * g)
  have hz : a+b = (x+y)*g := by rw [add_mul, ← hx, ← hy]
  have le : x+y ≤ a+b := hz.symm ▸ Nat.le_mul_of_pos_right _ hg
  let R := radical (x*y*(x+y))
  have pR : (1 : ℝ) ≤ R := by exact_mod_cast Nat.radical_pos _
  have pc : (1 : ℝ) ≤ (↑(a+b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a+b)
  have main : (↑(x+y : ℕ) : ℝ) ≤ K * R * (↑(a+b : ℕ) : ℝ) ^ δ := by
    by_cases h : (R : ℝ) ^ (1 + δ/3) < ↑(x+y : ℕ)
    · have mem : (x,y,x+y) ∈ {(a,b,c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
          ({a,b,c} : Set ℕ).Pairwise Nat.Coprime ∧ a+b = c ∧
          (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ/3) < c} :=
        ⟨px,py,by omega,pairwise hxy,rfl,by simpa [R,Nat.radical_eq_prod_primeFactors] using h⟩
      have sm : x+y ≤ M.2.2 := (hM mem).2.2
      calc
        _ ≤ (M.2.2 : ℝ) := by exact_mod_cast sm
        _ ≤ K := by unfold K; linarith
        _ ≤ K * R := le_mul_of_one_le_right (by linarith) pR
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow pc hδ.le)
    · have rle : (R : ℝ) ≤ (↑(a+b : ℕ) : ℝ) ^ 3 := by
        suffices R ≤ (a+b)^3 by exact_mod_cast this
        refine (Nat.radical_le_self_iff.mpr (by positivity : x*y*(x+y) ≠ 0)).trans ?_
        rw [show (a+b)^3 = (a+b)*(a+b)*(a+b) by ring]
        gcongr <;> omega
      apply (le_of_not_gt h).trans
      rw [Real.rpow_add (by linarith : (0:ℝ) < R), Real.rpow_one]
      have e : ((↑(a+b : ℕ) : ℝ) ^ 3) ^ (δ/3) = (↑(a+b : ℕ) : ℝ) ^ δ := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num; ring_nf
      exact mul_le_mul (le_mul_of_one_le_left (by positivity) hK)
        ((Real.rpow_le_rpow (by positivity) rle (by positivity)).trans_eq e)
        (by positivity) (by positivity)
  have rd : R ≤ radical (a*(a+b)) * y := by
    apply Nat.le_of_dvd (mul_pos (Nat.radical_pos _) py)
    unfold R
    rw [mul_right_comm]
    have dv : x*(x+y) ∣ a*(a+b) := mul_dvd_mul (dvd_of_mul_right_eq g hx.symm)
      (dvd_of_mul_right_eq g hz.symm)
    exact radical_mul_dvd.trans (mul_dvd_mul (radical_dvd_radical dv (by positivity)) radical_dvd_self)
  calc
    _ = (↑(x+y : ℕ) : ℝ) * g := by exact_mod_cast hz
    _ ≤ K * R * (↑(a+b : ℕ) : ℝ) ^ δ * g := by gcongr
    _ ≤ K * (↑(radical (a*(a+b)) * y : ℕ) : ℝ) * (↑(a+b : ℕ) : ℝ) ^ δ * g := by gcongr
    _ = _ := by rw [Nat.cast_mul, show (b : ℝ) = y * (g : ℝ) by exact_mod_cast hy]; ring

end Wave4
