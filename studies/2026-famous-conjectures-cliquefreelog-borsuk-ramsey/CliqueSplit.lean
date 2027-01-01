import CliqueWeights

/- Every old incidence determines the copy of its center. This makes
   projection injective on oriented edges. A triangle has a lift whenever
   its two incidences at each center determine the same copy. -/

namespace OAI.CliqueFreeLog
noncomputable section

variable {V : Type} [DecidableEq V] {N : V → Finset V} {w : V → ℝ} {C L : ℝ}

private def splitN (N : V → Finset V) (f : V → V → Finset V)
    (a : V × Finset V) : Finset (V × Finset V) :=
  ((N a.1).filter fun v => a.2 = f a.1 v).image fun v => (v, f v a.1)

private theorem mem_split {f : V → V → Finset V} {a b : V × Finset V} :
    b ∈ splitN N f a ↔ b.1 ∈ N a.1 ∧ a.2 = f a.1 b.1 ∧ b.2 = f b.1 a.1 := by
  rcases b with ⟨v,t⟩
  simp [splitN, eq_comm, and_assoc]

private theorem split_cap (f : V → V → Finset V) (hL : 0 ≤ L)
    (hcap : ∀ u v, v ∈ N u → mass w ((N u).filter fun z => f u v = f u z) ≤ L)
    (a : V × Finset V) :
    mass (fun v => w v.1) (splitN N f a) ≤ L := by
  let S := (N a.1).filter fun v => a.2 = f a.1 v
  have hi : Set.InjOn (fun v => (v, f v a.1)) (S : Set V) :=
    fun _ _ _ _ he => congrArg Prod.fst he
  unfold mass splitN
  rw [Finset.sum_image hi]
  change mass w S ≤ L
  rcases S.eq_empty_or_nonempty with he | ⟨v,hv⟩
  · simpa [he,mass] using hL
  obtain ⟨hn,hf⟩ := Finset.mem_filter.mp hv
  unfold S
  rw [hf]
  exact hcap _ _ hn

private def arcs (N : V → Finset V) (S J : Finset V) : Finset (V × V) :=
  (S ×ˢ J).filter fun e => e.2 ∈ N e.1

private theorem links_arcs (N : V → Finset V) (w : V → ℝ) (S J : Finset V) :
    links N w S J = ∑ e ∈ arcs N S J, w e.1 * w e.2 := by
  rw [arcs, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [mass, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.mul_sum, Finset.sum_filter]

private theorem mem_arcs {S J : Finset V} {e : V × V} :
    e ∈ arcs N S J ↔ e.1 ∈ S ∧ e.2 ∈ J ∧ e.2 ∈ N e.1 := by
  simp [arcs, and_assoc]

private theorem split_links (hw : ∀ v, 0 < w v) (N : V → Finset V)
    (f : V → V → Finset V) (S J : Finset (V × Finset V)) :
    links (splitN N f) (fun v => w v.1) S J ≤
      links N w (S.image Prod.fst) (J.image Prod.fst) := by
  let p : (V × Finset V) × (V × Finset V) → V × V := fun e => (e.1.1, e.2.1)
  have hi : Set.InjOn p (arcs (splitN N f) S J : Set _) := by
    intro e he d hd h
    obtain ⟨_,ha,hb⟩ := mem_split.mp (mem_arcs.mp he).2.2
    obtain ⟨_,hc,hd'⟩ := mem_split.mp (mem_arcs.mp hd).2.2
    have h1 : e.1.1 = d.1.1 := (Prod.mk.inj h).1
    have h2 : e.2.1 = d.2.1 := (Prod.mk.inj h).2
    exact Prod.ext (Prod.ext h1 (by rw [ha,hc,h1,h2])) (Prod.ext h2 (by rw [hb,hd',h1,h2]))
  have hs : (arcs (splitN N f) S J).image p ⊆ arcs N (S.image Prod.fst) (J.image Prod.fst) := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1,h2,ha⟩ := mem_arcs.mp hd
    exact mem_arcs.mpr ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2,
      (mem_split.mp ha).1⟩
  rw [links_arcs, links_arcs]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => w e.1 * w e.2) hs
    (fun _ _ _ => mul_nonneg (hw _).le (hw _).le)
  rw [Finset.sum_image hi] at h
  exact h

private theorem split_good (hg : Good N w C) (hc : 0 ≤ C) (f : V → V → Finset V) :
    Good (splitN N f) (fun v => w v.1) C := by
  refine ⟨?_, fun v => hg.pos v.1, fun v => hg.one v.1, ?_⟩
  · intro u v hu
    obtain ⟨h,ha,hb⟩ := mem_split.mp hu
    exact mem_split.mpr ⟨hg.symm _ _ h,hb,ha⟩
  intro x hx S J hS hJ
  have hm (A : Finset (V × Finset V)) :
      mass w (A.image Prod.fst) ≤ mass (fun v => w v.1) A :=
    Finset.sum_image_le_of_nonneg fun v _ => (hg.pos v).le
  apply (split_links hg.pos N f S J).trans
  apply (hg.bound x hx _ _ ((hm S).trans hS) ((hm J).trans hJ)).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hm S) (mul_nonneg hc (by linarith))) _

variable [Fintype V]

private theorem links_edges (N : V → Finset V) (w : V → ℝ) :
    links N w Finset.univ Finset.univ = edges N w := by
  simp [links,edges]

private theorem split_edges (hw : ∀ v, 0 < w v) (N : V → Finset V) (f : V → V → Finset V) :
    edges (splitN N f) (fun v => w v.1) ≤ edges N w := by
  have h : (Finset.univ : Finset (V × Finset V)).image Prod.fst = Finset.univ := by
    ext v
    exact iff_of_true (Finset.mem_image.mpr ⟨(v, ∅), Finset.mem_univ _, rfl⟩) (Finset.mem_univ _)
  simpa only [h, links_edges] using split_links hw N f Finset.univ Finset.univ

private def cycles (N : V → Finset V) : Finset (V × V × V) :=
  Finset.univ.filter fun t =>
    t.2.1 ∈ N t.1 ∧ t.2.2 ∈ N t.2.1 ∧ t.2.2 ∈ N t.1

private theorem mem_cycles {t : V × V × V} :
    t ∈ cycles N ↔ t.2.1 ∈ N t.1 ∧ t.2.2 ∈ N t.2.1 ∧ t.2.2 ∈ N t.1 := by
  simp [cycles]

private theorem cycle_sum (N : V → Finset V) (F : V × V × V → ℝ) :
    ∑ t ∈ cycles N, F t = ∑ u, ∑ v ∈ N u, ∑ z ∈ N v ∩ N u, F (u,v,z) := by
  rw [cycles, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type]
  have hv : N u = Finset.univ.filter fun v => v ∈ N u := by ext v; simp
  conv_rhs => arg 1; rw [hv]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v ∈ N u
  · have hz : N v ∩ N u = Finset.univ.filter fun z => z ∈ N v ∧ z ∈ N u := by ext z; simp
    simp only [h, true_and, ite_true, hz, Finset.sum_filter]
  · simp [h]

private def cost (w : V → ℝ) (t : V × V × V) := w t.1 * (w t.2.1 * w t.2.2)

private theorem tris_cycles (N : V → Finset V) (w : V → ℝ) :
    tris N w = ∑ t ∈ cycles N, cost w t := by
  rw [cycle_sum]
  simp only [tris,links,mass,cost,Finset.mul_sum]

private def charge (w : V → ℝ) (f : V → V → Finset V) (t : V × V × V) :=
  if f t.1 t.2.1 = f t.1 t.2.2 then 0 else cost w t

private theorem charge_loss (N : V → Finset V) (w : V → ℝ) (f : V → V → Finset V) :
    ∑ t ∈ cycles N, charge w f t = ∑ u, w u * loss N w u (f u) := by
  rw [cycle_sum]
  simp only [loss, mass, charge, cost, Finset.mul_sum, Finset.sum_filter, ne_eq, ite_not, mul_ite, mul_zero]

private def rot (t : V × V × V) := (t.2.1, t.2.2, t.1)

private theorem rot_mem (hg : Good N w C) {t : V × V × V} (h : t ∈ cycles N) :
    rot t ∈ cycles N := by
  obtain ⟨h1,h2,h3⟩ := mem_cycles.mp h
  exact mem_cycles.mpr ⟨h2,hg.symm _ _ h3,hg.symm _ _ h1⟩

private theorem rot_sum (hg : Good N w C) (F : V × V × V → ℝ) :
    ∑ t ∈ cycles N, F (rot t) = ∑ t ∈ cycles N, F t := by
  exact Finset.sum_nbij' rot (fun t => rot (rot t)) (fun _ => rot_mem hg)
    (fun _ ht => rot_mem hg (rot_mem hg ht)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

omit [DecidableEq V] [Fintype V] in
private theorem cost_rot (w : V → ℝ) (t : V × V × V) : cost w (rot t) = cost w t := by
  simp only [cost,rot]
  ring

private def survives (f : V → V → Finset V) (t : V × V × V) : Prop :=
  f t.1 t.2.1 = f t.1 t.2.2 ∧ f t.2.1 t.2.2 = f t.2.1 t.1 ∧ f t.2.2 t.1 = f t.2.2 t.2.1

private instance (f : V → V → Finset V) (t : V × V × V) : Decidable (survives f t) := by
  unfold survives
  infer_instance

omit [Fintype V] in
private theorem charge_cover (hw : ∀ v, 0 < w v) (f : V → V → Finset V) (t : V × V × V) :
    cost w t ≤ (if survives f t then cost w t else 0) +
      (charge w f t + charge w f (rot t) + charge w f (rot (rot t))) := by
  have hh : 0 ≤ cost w t :=
    mul_nonneg (hw _).le (mul_nonneg (hw _).le (hw _).le)
  simp only [charge,cost_rot]
  by_cases ha : f t.1 t.2.1 = f t.1 t.2.2 <;>
    by_cases hb : f t.2.1 t.2.2 = f t.2.1 t.1 <;>
    by_cases hc : f t.2.2 t.1 = f t.2.2 t.2.1 <;>
    simp only [rot, survives, ha, hb, hc, and_true, and_false, ite_true, ite_false] <;> linarith

private def liftCycle (f : V → V → Finset V) (t : V × V × V) :=
  ((t.1, f t.1 t.2.1), (t.2.1, f t.2.1 t.2.2), (t.2.2, f t.2.2 t.1))

private theorem lift_mem {f : V → V → Finset V} {t : V × V × V}
    (h : t ∈ cycles N) (hs : survives f t) : liftCycle f t ∈ cycles (splitN N f) := by
  obtain ⟨h1,h2,h3⟩ := mem_cycles.mp h
  obtain ⟨ha,hb,hc⟩ := hs
  exact mem_cycles.mpr ⟨mem_split.mpr ⟨h1,rfl,hb⟩,mem_split.mpr ⟨h2,rfl,hc⟩,
    mem_split.mpr ⟨h3,ha,rfl⟩⟩

private theorem lifted_le (N : V → Finset V) (hw : ∀ v, 0 < w v) (f : V → V → Finset V) :
    ∑ t ∈ cycles N, (if survives f t then cost w t else 0) ≤
      tris (splitN N f) (fun v => w v.1) := by
  let A := (cycles N).filter (survives f)
  have hi : Set.InjOn (liftCycle f) (A : Set _) := by
    intro e _ d _ he
    exact congrArg (fun t : (V × Finset V) × (V × Finset V) × (V × Finset V) =>
      (t.1.1,t.2.1.1,t.2.2.1)) he
  have hs : A.image (liftCycle f) ⊆ cycles (splitN N f) := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hd1,hd2⟩ := Finset.mem_filter.mp hd
    exact lift_mem hd1 hd2
  rw [tris_cycles, ← Finset.sum_filter]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := cost (fun v => w v.1)) hs
    (fun _ _ _ => mul_nonneg (hw _).le (mul_nonneg (hw _).le (hw _).le))
  rw [Finset.sum_image hi] at h
  exact h

private theorem split_tris (hg : Good N w C) (f : V → V → Finset V) :
    tris N w ≤ tris (splitN N f) (fun v => w v.1) + 3 * ∑ u, w u * loss N w u (f u) := by
  have h := Finset.sum_le_sum (s := cycles N) fun t _ => charge_cover hg.pos f t
  rw [← tris_cycles, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    rot_sum hg (fun t => charge w f (rot t)), rot_sum hg, charge_loss] at h
  linarith [lifted_le N hg.pos f]

theorem split_graph (hg : Good N w C) (hc : 0 ≤ C)
    (f : V → V → Finset V) (hL : 0 ≤ L)
    (hcap : ∀ u v, v ∈ N u → mass w ((N u).filter fun z => f u v = f u z) ≤ L) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (P : W → Finset W) (q : W → ℝ),
      Good P q C ∧ (∀ u, mass q (P u) ≤ L) ∧ edges P q ≤ edges N w ∧
        tris N w ≤ tris P q + 3 * ∑ u, w u * loss N w u (f u) := by
  exact ⟨V × Finset V, inferInstance, inferInstance, splitN N f, fun v => w v.1,
    split_good hg hc f, split_cap f hL hcap, split_edges hg.pos N f, split_tris hg f⟩

end
end OAI.CliqueFreeLog
