import OQP6.Matrix

/-!
# The monomiality obstruction

If a nice error basis is monomial, its index group has a subgroup of order `d` on which the
projective cocycle is a coboundary. The proof uses only Bessel's inequality.
-/

set_option linter.unusedSectionVars false

namespace OQP6
open Lean.Grind PDStarRing
attribute [local instance] Semiring.natCast

universe u
variable {F : Type u} [PDStarRing F]

/-- **Bessel's inequality** for the coordinate vector at `x₀`: if the vectors `v g` are pairwise
orthogonal of squared length `D`, then `∑ g, |v g x₀|² ≤ D`. -/
theorem bessel {X G : Type} [Enum X] [DecidableEq X] [Enum G] [DecidableEq G] (v : G → X → F)
    (D n : Nat) (hD : 0 < D)
    (orth : ∀ g h, esum (fun x => v g x * conj (v h x)) = if g = h then (D : F) else 0) (x0 : X)
    (hn : esum (fun g => v g x0 * conj (v g x0)) = (n : F)) : n ≤ D := by
  refine Classical.byContradiction fun hlt => ?_
  obtain ⟨k, hk⟩ : ∃ k, n = D + (k + 1) := ⟨n - D - 1, by omega⟩
  let P : X → F := fun x => esum fun g => conj (v g x0) * v g x
  have hP0 : P x0 = (n : F) := by
    rw [← hn]; exact esum_congr fun g => CommSemiring.mul_comm _ _
  have hPP : esum (fun x => P x * conj (P x)) = (D : F) * n := by
    have e1 : ∀ x, P x * conj (P x) =
        esum fun g => esum fun h => (conj (v g x0) * v h x0) * (v g x * conj (v h x)) := by
      intro x
      show esum _ * conj (esum _) = _
      rw [conj_esum, ← esum_mul_right]
      refine esum_congr fun g => ?_
      rw [← esum_mul_left]
      refine esum_congr fun h => ?_
      rw [conj_mul, conj_conj]; grind
    have e2 : ∀ g, esum (fun x => esum fun h =>
        (conj (v g x0) * v h x0) * (v g x * conj (v h x))) = D * (v g x0 * conj (v g x0)) := by
      intro g
      rw [esum_swap]
      refine Eq.trans (esum_congr
        (g := fun h => if g = h then (conj (v g x0) * v h x0) * (D : F) else 0) ?_) ?_
      · intro h
        rw [esum_mul_left, orth]
        by_cases e : g = h
        · simp only [e, ite_true]
        · simp only [e, ite_false]; exact Semiring.mul_zero _
      · rw [esum_ite' g (fun h => (conj (v g x0) * v h x0) * (D : F))]; grind
    rw [esum_congr e1, esum_swap, esum_congr e2, esum_mul_left, hn]
  let R : X → F := fun x => (if x = x0 then (D : F) else 0) - P x
  have hRR : esum (fun x => R x * conj (R x)) = (D : F) * D - D * n := by
    have e1 : ∀ x, R x * conj (R x) =
        (if x = x0 then ((D : F) * D - D * conj (P x) - D * P x) else 0) + P x * conj (P x) := by
      intro x
      have hs : R x = (if x = x0 then (D : F) else 0) + -(P x) := Ring.sub_eq_add_neg _ _
      have hc : conj (R x) = (if x = x0 then (D : F) else 0) + -(conj (P x)) := by
        rw [hs, conj_add, conj_neg, conj_ite, conj_natCast]
      rw [hc, hs]
      by_cases e : x = x0
      · simp only [e, ite_true]; grind
      · simp only [e, ite_false]; grind
    rw [esum_congr e1, esum_add, hPP,
      esum_ite x0 (fun x => (D : F) * D - D * conj (P x) - D * P x), hP0, conj_natCast]
    grind
  have hz : lsum ((Enum.elems (α := X)).map R ++ List.replicate (D * (k + 1)) (1 : F))
      (fun a => a * conj a) = 0 := by
    rw [lsum_append, lsum_replicate, conj_one]
    have e : lsum ((Enum.elems (α := X)).map R) (fun a => a * conj a) =
        esum (fun x => R x * conj (R x)) := by
      unfold esum
      generalize (Enum.elems (α := X)) = l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, lsum, ih]
    rw [e, hRR, hk, Semiring.natCast_mul, Semiring.natCast_add D (k + 1)]
    grind
  have h1 : (1 : F) = 0 := by
    refine definite' _ hz 1 (List.mem_append.mpr (Or.inr ?_))
    rw [List.mem_replicate]
    exact ⟨Nat.mul_ne_zero (by omega) (by omega), rfl⟩
  exact one_ne_zero h1

/-- If `f ≤ D` and `∑ f = (length) * D`, then `f = D` everywhere. -/
theorem lsum_saturated {α : Type} (l : List α) (f : α → Nat) (D : Nat) (hf : ∀ a, f a ≤ D) :
    lsum l f ≤ l.length * D ∧ (lsum l f = l.length * D → ∀ a ∈ l, f a = D) := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih =>
    simp only [lsum, List.length_cons, Nat.succ_mul]
    have h1 := hf a
    have h2 := ih.1
    refine ⟨by omega, fun h b hb => ?_⟩
    have ha : f a = D := by omega
    have hl : lsum l f = l.length * D := by omega
    rcases List.mem_cons.mp hb with e | hb
    · rw [e]; exact ha
    · exact ih.2 hl b hb

theorem esum_saturated {α : Type} [Enum α] (f : α → Nat) (D : Nat) (hf : ∀ a, f a ≤ D)
    (h : esum f = card α * D) (a : α) : f a = D :=
  (lsum_saturated Enum.elems f D hf).2 h a (Enum.complete a)

/-- Partition count: `∑ⱼ #{g | s g = j} = #G`. -/
theorem esum_count_fiber {α β : Type} [Enum α] [Enum β] [DecidableEq β] (s : α → β) :
    esum (fun j => count (fun g => s g = j)) = card α := by
  rw [esum_congr (fun j => count_eq_esum (fun g => s g = j)), esum_swap]
  have e : ∀ g : α, esum (fun j : β => if s g = j then 1 else 0) = 1 :=
    fun g => esum_ite' (s g) (fun _ => 1)
  rw [esum_congr e]
  exact esum_one (α := α) (F := Nat)

section main
variable {d : Nat} {G : Type} [FinGroup G] [DecidableEq G]

/-- **Main obstruction theorem.** If a nice error basis `U` with cocycle `ω` is (unitarily
equivalent to) a monomial basis, then the index group `G` has a subgroup `H` of order `d`
together with `χ : H → {|z| = 1}` such that `χ h₁ * χ h₂ = ω h₁ h₂ * χ (h₁ h₂)` on `H`. -/
theorem nice_monomial_implies_trivial_cocycle_subgroup (hd : 0 < d) {U : G → Mat (Fin d) F}
    (hU : IsNiceErrorBasis U) (ω : G → G → F)
    (hω : ∀ g h, Mat.mul (U g) (U h) = Mat.smul (ω g h) (U (g * h)))
    (hmono : IsMonomialBasis U) :
    ∃ (H : Subgroup G) (χ : G → F), H.order = d ∧
      (∀ h, H.carrier h → χ h * conj (χ h) = 1) ∧
      ∀ h₁ h₂, H.carrier h₁ → H.carrier h₂ → χ h₁ * χ h₂ = ω h₁ h₂ * χ (h₁ * h₂) := by
  obtain ⟨⟨hcard, huni, htr⟩, hone, hproj⟩ := hU
  obtain ⟨V, hV, hmon⟩ := hmono
  let M : G → Mat (Fin d) F := fun g => Mat.mul (Mat.mul V (U g)) (Mat.ct V)
  have hsandwich : ∀ A B : Mat (Fin d) F,
      Mat.mul (Mat.mul (Mat.mul V A) (Mat.ct V)) (Mat.mul (Mat.mul V B) (Mat.ct V)) =
        Mat.mul (Mat.mul V (Mat.mul A B)) (Mat.ct V) := by
    intro A B
    rw [Mat.mul_assoc (Mat.mul V A), Mat.mul_assoc V B, ← Mat.mul_assoc (Mat.ct V) V, hV.1,
      Mat.one_mul, ← Mat.mul_assoc, Mat.mul_assoc V A B]
  have hMM : ∀ g h (w : F), Mat.mul (U g) (U h) = Mat.smul w (U (g * h)) →
      Mat.mul (M g) (M h) = Mat.smul w (M (g * h)) := by
    intro g h w e
    show Mat.mul (Mat.mul _ _) (Mat.mul _ _) = _
    rw [hsandwich, e, Mat.mul_smul, Mat.smul_mul]
  have hM1 : M 1 = Mat.one := by
    show Mat.mul (Mat.mul V (U 1)) (Mat.ct V) = _
    rw [hone, Mat.mul_one, hV.2]
  have hctM : ∀ g, Mat.ct (M g) = Mat.mul (Mat.mul V (Mat.ct (U g))) (Mat.ct V) := by
    intro g
    show Mat.ct (Mat.mul (Mat.mul V (U g)) (Mat.ct V)) = _
    rw [Mat.ct_mul, Mat.ct_mul, Mat.ct_ct, ← Mat.mul_assoc]
  have hMtr : ∀ g h, Mat.tr (Mat.mul (Mat.ct (M g)) (M h)) = if g = h then (d : F) else 0 := by
    intro g h
    rw [hctM]
    show Mat.tr (Mat.mul _ (Mat.mul (Mat.mul V (U h)) (Mat.ct V))) = _
    rw [hsandwich, Mat.tr_mul_comm, ← Mat.mul_assoc, hV.1, Mat.one_mul, htr]
  have hMu : ∀ g, IsUnitary (M g) := fun g => (hV.mul (huni g)).mul hV.ct
  obtain ⟨σ, hσ⟩ := Classical.axiomOfChoice hmon
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice hσ
  have hMe : ∀ g i j, M g i j = if j = (σ g).toFun i then c g i else 0 := fun g => (hc g).2
  have hcn : ∀ g i, c g i * conj (c g i) = 1 := by
    intro g i
    have h := congrFun (congrFun (hMu g).2 i) i
    simp only [Mat.mul, Mat.ct, Mat.one, ite_true] at h
    rw [← h]
    refine ((esum_congr ?_).trans (esum_ite ((σ g).toFun i) (fun _ => c g i * conj (c g i)))).symm
    intro j
    rw [hMe]
    by_cases e : j = (σ g).toFun i
    · simp only [e, ite_true]
    · simp only [e, ite_false]; exact Semiring.zero_mul _
  -- the matrices, viewed as vectors indexed by positions
  have horth : ∀ g h, esum (fun x : Fin d × Fin d => M g x.1 x.2 * conj (M h x.1 x.2)) =
      if g = h then (d : F) else 0 := by
    intro g h
    have e : esum (fun x : Fin d × Fin d => M g x.1 x.2 * conj (M h x.1 x.2)) =
        Mat.tr (Mat.mul (M g) (Mat.ct (M h))) := by rw [esum_prod]; rfl
    rw [e, Mat.tr_mul_comm, hMtr]
    by_cases k : g = h
    · simp [k]
    · simp [k, Ne.symm k]
  let i0 : Fin d := ⟨0, hd⟩
  let n : Fin d → Nat := fun j => count (fun g => (σ g).toFun i0 = j)
  have hle : ∀ j, n j ≤ d := by
    intro j
    refine bessel (fun g (x : Fin d × Fin d) => M g x.1 x.2) d (n j) hd horth (i0, j) ?_
    show _ = ((count _ : Nat) : F)
    rw [count_cast]
    refine esum_congr fun g => ?_
    show M g i0 j * conj (M g i0 j) = _
    rw [hMe]
    by_cases e : j = (σ g).toFun i0
    · rw [ite_eq_left e, ite_eq_left e.symm, hcn]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; exact Semiring.zero_mul _
  have hsum : esum n = card (Fin d) * d := by
    rw [card_fin]
    have h := esum_count_fiber (fun g : G => (σ g).toFun i0)
    rw [hcard, Nat.pow_two] at h
    exact h
  have hn0 : n i0 = d := esum_saturated n d hle hsum i0
  have hdiag : ∀ g, (σ g).toFun i0 = i0 → M g i0 i0 = c g i0 := by
    intro g e; rw [hMe, ite_eq_left e.symm]
  have hmem : ∀ g, M g i0 i0 ≠ 0 → (σ g).toFun i0 = i0 := by
    intro g h
    refine Classical.byContradiction fun e => h ?_
    rw [hMe, ite_eq_right (Ne.symm e)]
  have hunit : ∀ g, (σ g).toFun i0 = i0 → M g i0 i0 * conj (M g i0 i0) = 1 := by
    intro g e; rw [hdiag g e]; exact hcn g i0
  have hentry : ∀ g h, (σ g).toFun i0 = i0 →
      Mat.mul (M g) (M h) i0 i0 = M g i0 i0 * M h i0 i0 := by
    intro g h e
    show esum (fun j => M g i0 j * M h j i0) = _
    refine (esum_congr ?_).trans (esum_ite i0 (fun j => M g i0 i0 * M h j i0))
    intro j
    by_cases k : j = i0
    · rw [ite_eq_left k, k]
    · rw [ite_eq_right k, hMe, e, ite_eq_right k]; exact Semiring.zero_mul _
  have hprod : ∀ a b, (σ a).toFun i0 = i0 → (σ b).toFun i0 = i0 →
      M a i0 i0 * M b i0 i0 = ω a b * M (a * b) i0 i0 := by
    intro a b ha _
    rw [← hentry a b ha, hMM a b _ (hω a b)]; rfl
  refine ⟨⟨fun g => (σ g).toFun i0 = i0, ?_, ?_, ?_⟩, fun g => M g i0 i0, hn0, hunit, hprod⟩
  · apply hmem
    rw [hM1]
    simp only [Mat.one, ite_true]
    exact one_ne_zero
  · intro a b ha hb
    apply hmem
    intro h0
    have h := hprod a b ha hb
    rw [h0, Semiring.mul_zero] at h
    have u1 := hunit a ha
    have u2 := hunit b hb
    apply one_ne_zero (F := F)
    calc (1 : F) = (M a i0 i0 * conj (M a i0 i0)) * (M b i0 i0 * conj (M b i0 i0)) := by
          rw [u1, u2, Semiring.one_mul]
      _ = (M a i0 i0 * M b i0 i0) * (conj (M a i0 i0) * conj (M b i0 i0)) := by grind
      _ = 0 := by rw [h, Semiring.zero_mul]
  · intro a ha
    apply hmem
    intro h0
    obtain ⟨w, hw, e⟩ := hproj a a⁻¹
    have h := congrFun (congrFun (hMM _ _ _ e) i0) i0
    rw [hentry a _ ha, h0, Semiring.mul_zero, FinGroup.mul_inv, hM1] at h
    simp only [Mat.smul, Mat.one, ite_true] at h
    rw [Semiring.mul_one] at h
    exact unit_ne_zero hw h.symm

/-- Group-theoretic corollary: if `G` has no subgroup of order `d`, no nice error basis indexed
by `G` is monomial. -/
theorem not_monomial_of_no_subgroup (hd : 0 < d) (hG : ∀ H : Subgroup G, H.order ≠ d)
    {U : G → Mat (Fin d) F} (hU : IsNiceErrorBasis U) : ¬ IsMonomialBasis U := by
  intro hm
  have h : ∀ p : G × G, ∃ w : F, Mat.mul (U p.1) (U p.2) = Mat.smul w (U (p.1 * p.2)) := by
    intro p; obtain ⟨w, _, e⟩ := hU.2.2 p.1 p.2; exact ⟨w, e⟩
  obtain ⟨ω, hω⟩ := Classical.axiomOfChoice h
  obtain ⟨H, _, hH, _⟩ :=
    nice_monomial_implies_trivial_cocycle_subgroup hd hU (fun g h => ω (g, h))
      (fun g h => hω (g, h)) hm
  exact hG H hH

end main
end OQP6
