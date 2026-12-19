import Upper

open Finset Nat Filter
noncomputable section
namespace Erdos1073
/-- Polynomial-sized semiprimes at their own witness. -/
def LocalPair (K u : ℕ) : Prop := Pair u ∧ ∃ n : ℕ, u ∣ n ! + 1 ∧ u ≤ n^K

/-- The opposite range is summable for Ks ≥ 4. -/
theorem far_mass {s : ℝ} (hs : 0 < s) (K : ℕ) (hk : 4 ≤ (K:ℝ)*s) :
    Mass (fun u => Pair u ∧ ¬LocalPair K u) s := by
  classical
  let f := fun n : ℕ => (n:ℝ)^(-(2:ℝ))
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hn : ∀ i, 0 ≤ f i := fun i => Real.rpow_nonneg (by positivity) _
  refine ⟨∑' i, f i,tsum_nonneg hn,?_⟩
  intro t ht
  let X := t.sup id + 1
  let b := fun n : ℕ => (n ! + 1).primeFactors
  let V := (Icc 1 X).sigma (fun n => b n ×ˢ b n)
  let g := fun z : (Σ _n : ℕ, ℕ × ℕ) => (z.1:ℝ)^(-(4:ℝ))
  have aux : ∑ u ∈ t, w s u ≤ ∑ z ∈ V, g z := by
    refine cover _ _ _ _ (fun z => z.2.1 * z.2.2) (by intro z; unfold g; positivity) ?_
    intro u hu
    obtain ⟨hpair,hfar⟩ := ht u hu
    obtain ⟨h1,hnp,n,hd⟩ := hpair.1
    have hnn : 0 < n := by
      by_contra! h
      have he := Nat.le_of_dvd (by positivity) hd
      rw [show n=0 by omega,factorial_zero] at he
      exact hnp ((show u=2 by omega).symm ▸ Nat.prime_two)
    have hsmall : n^K < u := lt_of_not_ge fun h => hfar ⟨hpair,n,hd,h⟩
    obtain ⟨p,q,hp,hq,e⟩ := hpair.2
    have hnx : n ≤ X := by
      have hlt := Erdos1073Partial.sq_le_of_composite h1 hnp hd
      have ub : u ≤ t.sup id := le_sup (f:=id) hu
      unfold X; nlinarith
    rw [e] at hd
    refine ⟨⟨n,p,q⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hnn,hnx⟩,mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right _ _).trans hd,by omega⟩,
       Nat.mem_primeFactors.mpr ⟨hq,(dvd_mul_left _ _).trans hd,by omega⟩⟩⟩,e.symm,?_⟩
    refine (wmono hs (by positivity) hsmall.le).trans ?_
    change ((↑(n^K:ℕ):ℝ)^(-s)) ≤ (n:ℝ)^(-(4:ℝ))
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnn) (by linarith)
  refine aux.trans ?_
  refine le_trans ?_ (hf.sum_le_tsum (Icc 1 X) (fun i _ => hn i))
  unfold V
  rw [sum_sigma]
  refine sum_le_sum fun n hn' => ?_
  have hn0 : 0 < n := (mem_Icc.mp hn').1
  simp only [g,sum_const,card_product,nsmul_eq_mul, Nat.cast_mul]
  calc
    _ ≤ ((n:ℝ)*n) * (n:ℝ)^(-(4:ℝ)) := by
      have hle : (#(b n):ℝ) ≤ n := by exact_mod_cast factorial_prime_count hn0
      gcongr
    _ = _ := by
      rw [← sq, ← Real.rpow_two, ← Real.rpow_add (by positivity : 0 < (n:ℝ))]
      norm_num [f]

/-- Exact reduction to all fixed polynomial windows. -/
theorem polynomial_iff : Small Good ↔ ∀ K, Small (LocalPair K) := by
  rw [erdos1073_iff]
  constructor
  · intro h K s hs
    filter_upwards [h s hs] with X hx
    refine le_trans ?_ hx
    exact_mod_cast (card_le_card (show sectionOf (LocalPair K) X ⊆ sectionOf Pair X by
      intro u hu
      exact mem_section.mpr ⟨(mem_section.mp hu).1,(mem_section.mp hu).2.1⟩))
  intro h
  apply small_of_mass (fun _ hp => lt_trans Nat.zero_lt_one hp.1.1)
  intro s hs
  obtain ⟨K,hK⟩ := exists_nat_gt (4/s)
  obtain ⟨C,hc,hC⟩ := far_mass hs K ((div_lt_iff₀ hs).mp hK).le
  obtain ⟨D,hd,hD⟩ := mass_of_small (fun _ hl => lt_trans Nat.zero_lt_one hl.1.1.1) (h K) hs
  classical
  refine ⟨D+C,by positivity,fun t ht => ?_⟩
  rw [← sum_filter_add_sum_filter_not t (LocalPair K)]
  exact add_le_add (hD _ fun _ hu => (mem_filter.mp hu).2)
    (hC _ fun u hu => ⟨ht u (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩)

#print axioms polynomial_iff
end Erdos1073
