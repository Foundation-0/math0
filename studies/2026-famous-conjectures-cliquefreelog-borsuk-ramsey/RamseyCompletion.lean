import RamseyFit

namespace OAI.EuclideanRamsey
noncomputable section
variable {s d D : ℕ}

/-- Permute the coordinates of a Euclidean vector by a left action. -/
def permuteSpace (g : Equiv.Perm (Fin D)) (x : Space D) : Space D :=
  WithLp.toLp 2 fun i => x (g.symm i)

theorem permuteSpace_apply (g : Equiv.Perm (Fin D)) (x : Space D) (i : Fin D) :
    permuteSpace g x i = x (g.symm i) := rfl

theorem permuteSpace_mul (g h : Equiv.Perm (Fin D)) (x : Space D) :
    permuteSpace (g * h) x = permuteSpace g (permuteSpace h x) := rfl

theorem permuteSpace_one (x : Space D) :
    permuteSpace 1 x = x := by ext; rfl

theorem dist_permuteSpace (g : Equiv.Perm (Fin D)) (x y : Space D) :
    dist (permuteSpace g x) (permuteSpace g y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
  exact Fintype.sum_equiv g.symm _ _ fun _ => rfl

/-- A pair of configurations at two scales with matching coordinate multisets. -/
def PermutedCopies (shape : Fin s → Fin s → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (D : ℕ) (x : Fin s → Space D) (p : Fin s → Equiv.Perm (Fin D)) (q : ℝ),
    0 ≤ q ∧ q < ε ∧ (∀ i j, dist (x i) (x j) ^ 2 = shape i j) ∧
    ∀ i j, dist (permuteSpace (p i) (x i)) (permuteSpace (p j) (x j)) ^ 2 = q * shape i j

variable {N : ℕ}

def rowValue (u : Fin d → ℝ) (v : ℝ) (x : Space d) : ℝ :=
  v + ∑ k, u k * x k

/-- Equal multiplicities for every evaluation, a signed second moment equal to
    the identity on gradients and arbitrarily small negative trace. -/
def BalancedRows (a : Fin s → Space d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u v : Fin N → Fin d → ℝ) (b c : Fin N → ℝ),
    (∀ i t, Nat.card {r // rowValue (u r) (b r) (a i) = t} =
            Nat.card {r // rowValue (v r) (c r) (a i) = t}) ∧
    (∀ k l, (∑ r, u r k * u r l) - (∑ r, v r k * v r l) = if k = l then 1 else 0) ∧
    (∑ r, ∑ k, v r k ^ 2) < ε

private theorem perm_of_counts {ι : Type} [Fintype ι] (f g : ι → ℝ)
    (h : ∀ t, Nat.card {i // f i = t} = Nat.card {i // g i = t}) :
    ∃ p : Equiv.Perm ι, ∀ i, f (p i) = g i := by
  classical
  let e (t : ℝ) : {i // g i = t} ≃ {i // f i = t} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using (h t).symm)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private def rowSq (u : Fin N → Fin d → ℝ) (z : Fin d → ℝ) : ℝ :=
  ∑ r, (∑ k, u r k * z k) ^ 2

private theorem rowSq_expand (u : Fin N → Fin d → ℝ) (z : Fin d → ℝ) :
    rowSq u z = ∑ k, ∑ l, (∑ r, u r k * u r l) * z k * z l := by
  simp only [rowSq, sq, Fintype.sum_mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  ring

private theorem rowSq_diff (u v : Fin N → Fin d → ℝ) (z : Fin d → ℝ)
    (h : ∀ k l, (∑ r, u r k * u r l) - (∑ r, v r k * v r l) =
      if k = l then 1 else 0) :
    rowSq u z - rowSq v z = ∑ k, z k ^ 2 := by
  rw [rowSq_expand, rowSq_expand]
  simp only [← Finset.sum_sub_distrib, ← sub_mul, h, ite_mul, one_mul, zero_mul]
  simp [sq]

/-- Lagrange's identity with ordered pairs of coordinates. -/
private theorem complementary_squares (u z : Fin d → ℝ) :
    ∑ k, ∑ l, ((u k * z l - u l * z k) / Real.sqrt 2) ^ 2 =
      (∑ k, u k ^ 2) * (∑ l, z l ^ 2) - (∑ k, u k * z k) ^ 2 := by
  have he (k l : Fin d) :
      ((u k * z l - u l * z k) / Real.sqrt 2) ^ 2 =
      (u k ^ 2 * z l ^ 2 + u l ^ 2 * z k ^ 2) / 2 - u k * z k * (u l * z l) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hs : (∑ k, ∑ l, u l ^ 2 * z k ^ 2) = ∑ k, ∑ l, u k ^ 2 * z l ^ 2 :=
    Finset.sum_comm
  rw [show (∑ k, u k * z k) ^ 2 = (∑ k, u k * z k) * (∑ k, u k * z k) by ring,
      Fintype.sum_mul_sum, Fintype.sum_mul_sum]
  simp only [he, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hs]
  ring

private def wedge (v : Fin N → Fin d → ℝ) (x : Space d)
    (t : Fin N × Fin d × Fin d) : ℝ :=
  (v t.1 t.2.1 * x t.2.2 - v t.1 t.2.2 * x t.2.1) / Real.sqrt 2

private theorem wedge_total (v : Fin N → Fin d → ℝ) (x y : Space d) :
    (∑ t, (wedge v x t - wedge v y t) ^ 2) =
      (∑ r, ∑ k, v r k ^ 2) * dist x y ^ 2 - rowSq v (fun k => x k - y k) := by
  let z := fun k => x k - y k
  have he (r : Fin N) (k l : Fin d) :
      wedge v x (r,k,l) - wedge v y (r,k,l) =
        (v r k * z l - v r l * z k) / Real.sqrt 2 := by
    dsimp [wedge,z]
    ring
  have hd : dist x y ^ 2 = ∑ l, z l ^ 2 := by
    simp only [PiLp.dist_sq_eq_of_L2, Real.dist_eq, sq_abs, z]
  rw [hd, Finset.sum_mul, rowSq, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  simp only [he]
  exact complementary_squares (v r) z

private abbrev Slots (N d : ℕ) := Fin N ⊕ (Fin N × Fin d × Fin d)

private def extendRows (u v : Fin N → Fin d → ℝ) (b : Fin N → ℝ)
    (x : Space d) : Slots N d → ℝ :=
  Sum.elim (fun r => rowValue (u r) (b r) x) (wedge v x)

private theorem extend_total (u v : Fin N → Fin d → ℝ) (b : Fin N → ℝ) (x y : Space d) :
    (∑ t, (extendRows u v b x t - extendRows u v b y t) ^ 2) =
      (rowSq u (fun k => x k - y k) - rowSq v (fun k => x k - y k)) +
        (∑ r, ∑ k, v r k ^ 2) * dist x y ^ 2 := by
  have h (r : Fin N) : rowValue (u r) (b r) x - rowValue (u r) (b r) y =
      ∑ k, u r k * (x k - y k) := by
    simp only [rowValue, add_sub_add_left_eq_sub, mul_sub, Finset.sum_sub_distrib]
  rw [Fintype.sum_sum_type]
  simp only [extendRows, Sum.elim_inl, Sum.elim_inr, h, wedge_total, rowSq]
  ring

private theorem extend_perm (u v : Fin N → Fin d → ℝ) (b c : Fin N → ℝ) (x : Space d)
    (h : ∀ t, Nat.card {r // rowValue (u r) (b r) x = t} =
             Nat.card {r // rowValue (v r) (c r) x = t}) :
    ∃ p : Equiv.Perm (Slots N d), ∀ t, extendRows u v b x (p t) = extendRows v v c x t := by
  obtain ⟨p,hp⟩ := perm_of_counts (fun r => rowValue (u r) (b r) x)
    (fun r => rowValue (v r) (c r) x) h
  refine ⟨Equiv.sumCongr p (Equiv.refl _), ?_⟩
  rintro (r|t)
  · exact hp r
  · rfl

variable {ι : Type} [Fintype ι]

private def normalizeRows (τ : ℝ) (w : ι → ℝ) : Space (Fintype.card ι) :=
  WithLp.toLp 2 fun i => w ((Fintype.equivFin ι).symm i) / Real.sqrt (1 + τ)

private theorem normalize_dist (τ : ℝ) (hτ : 0 ≤ τ) (w z : ι → ℝ) :
    dist (normalizeRows τ w) (normalizeRows τ z) ^ 2 =
      (∑ t, (w t - z t) ^ 2) / (1 + τ) := by
  rw [PiLp.dist_sq_eq_of_L2, Finset.sum_div]
  apply Fintype.sum_equiv (Fintype.equivFin ι).symm
  intro k
  dsimp [normalizeRows]
  rw [Real.dist_eq, sq_abs, ← sub_div, div_pow, Real.sq_sqrt (by positivity)]

private theorem normalize_perm (τ : ℝ) (w z : ι → ℝ)
    (h : ∃ p : Equiv.Perm ι, ∀ t, w (p t) = z t) :
    ∃ p : Equiv.Perm (Fin (Fintype.card ι)),
      permuteSpace p (normalizeRows τ w) = normalizeRows τ z := by
  obtain ⟨p,hp⟩ := h
  refine ⟨((Fintype.equivFin ι).permCongr p).symm, ?_⟩
  ext k
  rw [permuteSpace_apply, Equiv.symm_symm, Equiv.permCongr_apply]
  simp only [normalizeRows, WithLp.ofLp_toLp, Equiv.symm_apply_apply, hp]

/-- Complete the signed Gram identity by adding the same coordinate minors
    to both lists. The resulting squared scales are one and τ/(1+τ),
    where τ is the actual negative trace. -/
theorem permutedCopies_of_rows (a : Fin s → Space d) (h : BalancedRows a) :
    PermutedCopies (fun i j => dist (a i) (a j) ^ 2) := by
  intro ε hε
  obtain ⟨N,u,v,b,c,he,hg,ht⟩ := h ε hε
  let τ := ∑ r, ∑ k, v r k ^ 2
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hp : 0 < 1 + τ := by positivity
  let f := fun i => extendRows u v b (a i)
  let g := fun i => extendRows v v c (a i)
  choose p hperm using fun i => normalize_perm τ (f i) (g i) (extend_perm u v b c (a i) (he i))
  refine ⟨Fintype.card (Slots N d), fun i => normalizeRows τ (f i), p, τ / (1 + τ),
    div_nonneg hτ hp.le, ?_, ?_, ?_⟩
  · apply (div_lt_iff₀ hp).mpr
    change τ < ε at ht
    nlinarith
  · intro i j
    rw [normalize_dist _ hτ, div_eq_iff hp.ne']
    dsimp only [f]
    rw [extend_total, rowSq_diff _ _ _ hg]
    have hd : dist (a i) (a j) ^ 2 = ∑ k, (a i k - a j k) ^ 2 := by
      simp only [PiLp.dist_sq_eq_of_L2, Real.dist_eq, sq_abs]
    rw [← hd]
    unfold τ
    ring
  · intro i j
    rw [hperm, hperm, normalize_dist _ hτ]
    dsimp only [g]
    rw [extend_total, sub_self, zero_add]
    unfold τ
    ring

end
end OAI.EuclideanRamsey
