import RamseyFractions
import RamseyCompletion

/- It suffices to track just two families of evaluations under left
   translation. No inverse of a copy is used as a path. -/
namespace OAI.EuclideanRamsey

variable {s d : ℕ} {shape : Fin s → Fin s → ℝ} {H : Type} [Group H]

private def Both (shape : Fin s → Fin s → ℝ) (p : Fin s → H) (q : ℝ)
    (w : Fin s → H → LetterGroup) (m : ℕ) : Prop :=
  ∀ g, Paths shape (fun i => w i g) m ∧ Paths shape (fun i => w i (g*p i)) (q*m)

private theorem both_unit {p : Fin s → H} {q : ℝ} (x : LetterGroup) :
    Both shape p q (fun _ _ => x) 0 := by
  intro g
  rw [Nat.cast_zero,mul_zero]
  exact ⟨.common x,.common x⟩

private theorem both_mul {p : Fin s → H} {q : ℝ}
    (w z : Fin s → H → LetterGroup) (m n : ℕ)
    (hw : Both shape p q w m) (hz : Both shape p q z n) :
    Both shape p q (fun i h => w i h * z i h) (m+n) := by
  intro g
  rw [Nat.cast_add,mul_add]
  exact ⟨.mul (hw g).1 (hz g).1,.mul (hw g).2 (hz g).2⟩

private theorem both_shift {p : Fin s → H} {q : ℝ}
    (w : Fin s → H → LetterGroup) (m : ℕ) (g : H) (hw : Both shape p q w m) :
    Both shape p q (fun i h => w i (g*h)) m := by
  intro h
  simpa only [mul_assoc] using hw (g*h)

private theorem correct_both [Fintype H] (a : Fin s → Space d) (ha : Function.Injective a)
    (p : Fin s → H) (q : ℝ) (f : Fin s → H → Letters)
    (hf : Both (fun i j => dist (a i) (a j) ^ 2) p q (fun i h => FreeGroup.of (f i h)) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (z : Fin s → LetterGroup) (m t r : ℝ), 0 < m ∧ 0 ≤ t ∧ t+r ≤ s*(δ*m) ∧
      Paths (fun i j => dist (a i) (a j) ^ 2) z (m+t) ∧
      Paths (fun i j => dist (a i) (a j) ^ 2) z (q*m+r) := by
  let A := fun i j => dist (a i) (a j) ^ 2
  let W := Both A p q
  obtain ⟨w,k,hk,hw,hN⟩ := average_depth differences W both_unit both_mul both_shift
    _ hf (fun _ _ _ => difference_mem _ _) s
  obtain ⟨z,m,hm,hz,hb⟩ := average_budget (pathBudget A) W both_unit both_mul both_shift
    hk hw (fun i g h => finite_budget a ha i _ (hN i g h)) hδ
  obtain ⟨u,v,t,r,hu,hv,ht,hr,he⟩ :=
    join_budgets (x := fun i => z i 1) (y := fun i => z i (1*p i))
      (fun i => hb i _ _)
  refine ⟨_,m,t,r,by exact_mod_cast hm,ht,hr,.mul (hz 1).1 hu,?_⟩
  rw [funext he]
  exact .mul (hz 1).2 hv

theorem scales_of_permutations (a : Fin s → Space d) (ha : Function.Injective a)
    (h : PermutedCopies (fun i j => dist (a i) (a j) ^ 2)) :
    TwoScales (fun i j => dist (a i) (a j) ^ 2) := by
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let ε := 1 / (n:ℝ) / 2
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨D,x,p,q,hq,hlt,hx,hp⟩ := h ε hε
  let f (i : Fin s) (g : Equiv.Perm (Fin D)) := padSpace (permuteSpace g (x i))
  have hf : Both (fun i j => dist (a i) (a j) ^ 2) p q
      (fun i g => FreeGroup.of (f i g)) 1 := by
    intro g
    rw [Nat.cast_one,mul_one]
    constructor
    · refine .copy (fun i => f i g) 1 zero_le_one (fun i j => ?_)
      simp only [f,finiteSq_padSpace,dist_permuteSpace,hx,one_mul]
    · refine .copy (fun i => f i (g*p i)) q hq (fun i j => ?_)
      simp only [f,finiteSq_padSpace,permuteSpace_mul,dist_permuteSpace,hp]
  let δ := ε / ((s:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨z,m,t,r,hm,ht,hr,h1,h2⟩ := correct_both a ha p q f hf hδ
  have hmt := add_pos_of_pos_of_nonneg hm ht
  refine ⟨z,m+t,q*m+r,hmt,(div_lt_iff₀ hmt).mpr ?_,h1,h2⟩
  have hs : (s:ℝ)*δ ≤ ε := by
    have he : δ * ((s:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hδ]
  have hq' : q + (s:ℝ)*δ < 1/(n:ℝ) := by unfold ε at hs hlt; linarith
  linarith only [mul_lt_mul_of_pos_right hq' hm,hr,ht,
    mul_nonneg (show 0 ≤ 1/(n:ℝ) by positivity) ht]

theorem ramsey_of_balanced_rows (a : Fin s → Space d) (ha : Function.Injective a)
    (h : BalancedRows a) : Ramsey a :=
  ramsey_of_scales a (scales_of_permutations a ha (permutedCopies_of_rows a h))

end OAI.EuclideanRamsey
