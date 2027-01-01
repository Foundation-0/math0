import OAI.Rational

/-!
Uniform rational enclosures for the pulse constants from openai/math.
For exp(q), search for a sufficiently narrow interval with lower endpoint
(1+q/j)^j and upper endpoint (1-q/j)^(-j). Both bounds converge for
arbitrary q. For pi, use successive partial sums of the Leibniz series.
-/

namespace OAI.BalancedTransport
open RationalCoding Filter
open scoped Topology
noncomputable section

private def lowerExp (q : ℚ) (j : ℕ) : ℚ := (1 + q / j) ^ j

private theorem lowerExp_comp : Computable₂ lowerExp :=
  .mk <| ratPow.comp
    (ratAdd.comp (.const 1) (ratDiv.comp Computable.fst (ratNat.comp Computable.snd)))
    Computable.snd

private theorem lowerExp_bound {q : ℚ} {j : ℕ} (hj : (0:ℚ) < j)
    (hq : -q < (j:ℚ)) : (lowerExp q j : ℝ) ≤ Real.exp (q:ℝ) := by
  have h : (0:ℝ) < j := by exact_mod_cast hj
  have hq' : -(q:ℝ) < (j:ℝ) := by exact_mod_cast hq
  simp only [lowerExp, Rat.cast_pow, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_natCast]
  calc
    _ ≤ Real.exp ((q:ℝ) / j) ^ j := by
      apply pow_le_pow_left₀
      · rw [← neg_le_iff_add_nonneg', le_div_iff₀ h]
        linarith
      · rw [add_comm]
        exact Real.add_one_le_exp _
    _ = _ := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ h.ne']

private def goodExp (p : ℚ × ℕ) (j : ℕ) : Prop :=
  (0:ℚ) < j ∧ -p.1 < j ∧ p.1 < j ∧
    (lowerExp (-p.1) j)⁻¹ - lowerExp p.1 j ≤ ((2:ℚ)⁻¹)^p.2

private theorem goodExp_exists (p : ℚ × ℕ) : ∃ j, goodExp p j := by
  have hlim : Tendsto (fun j => ((lowerExp (-p.1) j : ℝ))⁻¹ - (lowerExp p.1 j : ℝ))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_one_add_div_pow_exp (-(p.1:ℝ))).inv₀
      (Real.exp_ne_zero _)).sub (Real.tendsto_one_add_div_pow_exp (p.1:ℝ))
    simpa [lowerExp, Real.exp_neg] using h
  have herr : 0 < error p.2 := by unfold error; positivity
  have hq : Tendsto (fun n : ℕ => (n:ℚ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨j,hj,hm,hp,he⟩ := ((hq.eventually (eventually_gt_atTop 0)).and
    ((hq.eventually (eventually_gt_atTop (-p.1))).and
      ((hq.eventually (eventually_gt_atTop p.1)).and
        (hlim.eventually (gt_mem_nhds herr))))).exists
  refine ⟨j,hj,hm,hp,?_⟩
  unfold error at he
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact he.le

private theorem check_and {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred (fun a => P a ∧ Q a) := by
  classical
  refine (Computable.of_eq (Computable.cond hP.decide hQ.decide (.const false)) (g := fun a => decide (P a ∧ Q a)) ?_).computablePred
  intro a
  by_cases h : P a <;> simp [h]

private theorem goodExp_comp : ComputablePred (fun p : (ℚ × ℕ) × ℕ => goodExp p.1 p.2) := by
  have q := Computable.fst.comp (Computable.fst (α := ℚ × ℕ) (β := ℕ))
  have n := Computable.snd.comp (Computable.fst (α := ℚ × ℕ) (β := ℕ))
  have j := Computable.snd (α := ℚ × ℕ) (β := ℕ)
  have u := lowerExp_comp.comp (ratNeg.comp q) j
  have l := lowerExp_comp.comp q j
  have t := ratPow.comp (.const (2:ℚ)⁻¹) n
  refine check_and ?_ (check_and ?_ (check_and ?_ ?_))
  · exact (ratLt.comp (.const 0) (ratNat.comp j)).computablePred
  · exact (ratLt.comp (ratNeg.comp q) (ratNat.comp j)).computablePred
  · exact (ratLt.comp q (ratNat.comp j)).computablePred
  · exact (ratLe.comp (ratSub.comp (ratInv.comp u) l) t).computablePred

theorem exp_name : ∃ E : ℚ × ℕ → ℚ, Computable E ∧
    ∀ q : ℚ, RealName (fun n => E (q,n)) (Real.exp (q : ℝ)) := by
  classical
  let index (p : ℚ × ℕ) := Nat.find (goodExp_exists p)
  have hi : Computable index := by
    have hc : Computable₂ (fun p j => decide (goodExp p j)) := .mk goodExp_comp.decide
    refine (Partrec.rfind hc.partrec₂).of_eq_tot ?_
    intro p
    refine Nat.mem_rfind.mpr ⟨?_,?_⟩
    · exact Part.mem_some_iff.mpr (decide_eq_true (Nat.find_spec (goodExp_exists p))).symm
    · intro j hj
      exact Part.mem_some_iff.mpr (decide_eq_false (Nat.find_min (goodExp_exists p) hj)).symm
  refine ⟨fun p => lowerExp p.1 (index p), lowerExp_comp.comp Computable.fst hi, ?_⟩
  intro q n
  let j := index (q,n)
  have h : goodExp (q,n) j := Nat.find_spec (goodExp_exists (q,n))
  obtain ⟨hj,hm,hp,he⟩ := h
  have hl : (lowerExp q j : ℝ) ≤ Real.exp (q:ℝ) := lowerExp_bound hj hm
  have hu : (lowerExp (-q) j : ℝ) ≤ (Real.exp (q:ℝ))⁻¹ := by
    rw [← Real.exp_neg, ← Rat.cast_neg]
    exact lowerExp_bound hj (by simpa using hp)
  have hpos : (0:ℝ) < (lowerExp (-q) j : ℝ) := by
    have hj' : (0:ℝ) < j := by exact_mod_cast hj
    have hq' : (q:ℝ) < j := by exact_mod_cast hp
    simp only [lowerExp, Rat.cast_pow, Rat.cast_add, Rat.cast_one, Rat.cast_div,
      Rat.cast_neg, Rat.cast_natCast]
    apply pow_pos
    rw [← neg_lt_iff_pos_add, ← neg_div, neg_neg, div_lt_iff₀ hj']
    linarith
  have hub := one_div_le_one_div_of_le hpos hu
  simp only [one_div, inv_inv] at hub
  have he' : ((lowerExp (-q) j : ℝ))⁻¹ - lowerExp q j ≤ error n := by
    unfold error
    rw [← Rat.cast_le (K := ℝ)] at he
    push_cast at he
    exact he
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (sub_le_sub_right hub _).trans he'

end
end OAI.BalancedTransport

namespace OAI.BalancedTransport
open RationalCoding Finset
noncomputable section

private def term (j : ℕ) : ℚ := (-1 : ℚ)^j / ((2:ℚ)*j+1)

private theorem term_comp : Computable term :=
  ratDiv.comp (ratPow.comp (.const (-1)) Computable.id)
    (ratAdd.comp (ratMul.comp (.const 2) ratNat) (.const 1))

private theorem leibniz_comp : Computable (fun k => ∑ i ∈ range k, term i) := by
  refine (Computable.nat_rec (h := fun (_ : ℕ) (s : ℕ × ℚ) => s.2 + term s.1)
    Computable.id (.const 0) (.mk (ratAdd.comp (Computable.snd.comp Computable.snd)
      (term_comp.comp (Computable.fst.comp Computable.snd))))).of_eq ?_
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

private theorem pow_two_comp : Computable (fun j : ℕ => (2:ℕ)^j) := by
  refine (Computable.nat_rec (h := fun (_ : ℕ) (s : ℕ × ℕ) => s.2 * 2)
    Computable.id (.const 1) (.mk (Primrec.nat_mul.to_comp.comp
      (Computable.snd.comp Computable.snd) (.const 2)))).of_eq ?_
  intro n
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem pi_name : ComputableReal Real.pi := by
  refine ⟨fun n => 4 * ∑ i ∈ range (2 * 2^n), term i, ratMul.comp (.const 4)
    (leibniz_comp.comp (Primrec.nat_mul.to_comp.comp (.const 2) pow_two_comp)), ?_⟩
  intro n
  let k := (2:ℕ)^n
  have h : Antitone (fun i : ℕ => ((2 : ℝ)*i+1)⁻¹) := by
    intro i j hij
    dsimp only
    gcongr
  have h₁ := h.alternating_series_le_tendsto Real.tendsto_sum_pi_div_four k
  have h₂ := h.tendsto_le_alternating_series Real.tendsto_sum_pi_div_four k
  rw [sum_range_succ] at h₂
  rw [show (-1:ℝ)^(2*k) = 1 by simp, one_mul] at h₂
  have he : 4 * (2 * (↑(2*k) : ℝ) + 1)⁻¹ ≤ error n := by
    simp only [k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, error, inv_pow]
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, term, Rat.cast_inv,
    Rat.cast_neg, Rat.cast_pow, Rat.cast_one, Rat.cast_add, Rat.cast_natCast,
    div_eq_mul_inv]
  apply abs_le.mpr
  change -error n ≤ 4 * (∑ i ∈ range (2*k), (-1:ℝ)^i * ((2:ℝ)*i+1)⁻¹) - Real.pi ∧ _
  constructor <;> linarith [show 0 ≤ error n by unfold error; positivity]

end
end OAI.BalancedTransport
