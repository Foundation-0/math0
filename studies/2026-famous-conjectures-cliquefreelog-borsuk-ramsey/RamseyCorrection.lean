import Mathlib

/- Isolating a single coordinate by fractions of endpoints. The induction
   controls only a specified set of the other coordinates. -/

namespace OAI.EuclideanRamsey
open scoped commutatorElement

variable {s : ℕ} {G : Type} [Group G]

def correctionSeries (N : Subgroup G) : ℕ → Subgroup G
  | 0 => N
  | n+1 => ⁅correctionSeries N n, correctionSeries N n⁆

instance correctionSeries_normal (N : Subgroup G) [N.Normal] (n : ℕ) :
    (correctionSeries N n).Normal := by
  induction n with
  | zero => rw [correctionSeries]; infer_instance
  | succ n ih => rw [correctionSeries]; exact Subgroup.commutator_normal _ _

theorem correctionSeries_le (N : Subgroup G) (n : ℕ) : correctionSeries N n ≤ N := by
  induction n with
  | zero => rw [correctionSeries]
  | succ n ih => rw [correctionSeries]; exact (Subgroup.commutator_le_self _).trans ih

section

variable {M : (Fin s → G) → Prop} {N : Subgroup G}
  (hc : ∀ x, M (fun _ => x)) (hm : ∀ u v, M u → M v → M (u * v))
  (hp : ∀ i j : Fin s, i ≠ j → ∀ x ∈ N, ∃ u, M u ∧ u i = x ∧ u j = 1)
  (hi : ∀ i j : Fin s, i ≠ j → ∀ u, M u → ∃ v, M v ∧ v i = (u i)⁻¹ ∧ v j = (u j)⁻¹)

/-- A quotient realizing prescribed coordinates only on T. -/
private def Frac (M : (Fin s → G) → Prop) (T : Finset (Fin s)) (x : Fin s → G) : Prop :=
  ∃ u v, M u ∧ M v ∧ ∀ j ∈ T, u j * (v j)⁻¹ = x j

private theorem frac_inv {T : Finset (Fin s)} {x : Fin s → G} (fx : Frac M T x) :
    Frac M T x⁻¹ := by
  obtain ⟨u,v,hu,hv,hx⟩ := fx
  refine ⟨v,u,hv,hu,fun j hj => ?_⟩
  simp only [Pi.inv_apply, ← hx j hj, mul_inv_rev, inv_inv]

include hm in
private theorem frac_mul {T : Finset (Fin s)} {x y : Fin s → G} (fx : Frac M T x)
    (fy : Frac M T y)
    (hb : ∀ v, M v → ∃ b, M b ∧ ∀ j ∈ T, y j = 1 ∨ b j = (v j)⁻¹) :
    Frac M T (x * y) := by
  obtain ⟨u,v,hu,hv,hx⟩ := fx
  obtain ⟨c,d,hu',hv',hy⟩ := fy
  obtain ⟨b,mb,hb⟩ := hb v hv
  refine ⟨u * b * c,v * b * d,hm _ _ (hm _ _ hu mb) hu',hm _ _ (hm _ _ hv mb) hv',
    fun j hj => ?_⟩
  simp only [Pi.mul_apply, ← hx j hj]
  rcases hb j hj with h | h
  · have he : c j = d j := mul_inv_eq_one.mp ((hy j hj).trans h)
    rw [h,he]
    group
  · rw [h, ← hy j hj]
    group

private def isolated (M : (Fin s → G) → Prop)
    (hc : ∀ x, M (fun _ => x)) (hm : ∀ u v, M u → M v → M (u * v))
    (i : Fin s) (S : Finset (Fin s)) : Subgroup G where
  carrier := {a | Frac M (insert i S) (fun j => if j = i then a else 1)}
  one_mem' := by
    refine ⟨fun _ => 1,fun _ => 1,hc 1,hc 1,fun j _ => ?_⟩
    simp
  inv_mem' := by
    intro a ha
    change Frac M (insert i S) (fun j => if j = i then a else 1) at ha
    change Frac M (insert i S) (fun j => if j = i then a⁻¹ else 1)
    have he : (fun j => if j = i then a else (1:G))⁻¹ =
      (fun j => if j = i then a⁻¹ else (1:G)) := by
        ext j
        by_cases h : j = i <;> simp [h]
    rw [← he]
    exact frac_inv ha
  mul_mem' := by
    intro a b ha hb
    change Frac M (insert i S) (fun j => if j = i then a else 1) at ha
    change Frac M (insert i S) (fun j => if j = i then b else 1) at hb
    change Frac M (insert i S) (fun j => if j = i then a*b else 1)
    have eq : (fun j => if j = i then a*b else (1:G)) =
        (fun j => if j = i then a else (1:G)) * (fun j => if j = i then b else (1:G)) := by
      ext j
      by_cases h : j = i <;> simp [h]
    rw [eq]
    apply frac_mul hm ha hb
    intro v _
    refine ⟨fun _ => (v i)⁻¹,hc _,fun j _ => ?_⟩
    by_cases h : j = i
    · exact .inr (by rw [h])
    · exact .inl (by simp [h])

include hm hi in
private theorem frac_pair_mul {i k : Fin s} (hik : i ≠ k) {S : Finset (Fin s)}
    {x y : Fin s → G}
    (fx : Frac M (insert i S) x) (fy : Frac M (insert i S) y)
    (hy : ∀ j ∈ S, j ≠ k → y j = 1) : Frac M (insert i S) (x * y) := by
  apply frac_mul hm fx fy
  intro v hv
  obtain ⟨b,hb,hi',hk⟩ := hi i k hik v hv
  refine ⟨b,hb,fun j hj => ?_⟩
  rcases Finset.mem_insert.mp hj with rfl | h
  · exact .inr hi'
  · by_cases he : j = k
    · exact .inr (he.symm ▸ hk)
    · exact .inl (hy j h he)

private theorem realize_pair {i k : Fin s} {S : Finset (Fin s)} (his : i ∉ S)
    {a : G} (ha : a ∈ isolated M hc hm i (S.erase k)) :
    ∃ x, Frac M (insert i S) x ∧ x i = a ∧ ∀ j ∈ S, j ≠ k → x j = 1 := by
  obtain ⟨u,v,hu,hv,h⟩ := ha
  refine ⟨fun j => u j * (v j)⁻¹,⟨u,v,hu,hv,fun _ _ => rfl⟩,?_,?_⟩
  · simpa using h i (Finset.mem_insert_self _ _)
  · intro j hj hjk
    have hji : j ≠ i := fun e => his (e ▸ hj)
    simpa [hji] using h j (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hjk,hj⟩))

include hi in
private theorem isolated_step {i j k : Fin s} {S : Finset (Fin s)} (his : i ∉ S)
    (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) :
    ⁅isolated M hc hm i (S.erase j), isolated M hc hm i (S.erase k)⁆ ≤
      isolated M hc hm i S := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  obtain ⟨x,hx,hxi,sx⟩ := realize_pair hc hm his ha
  obtain ⟨y,hy,hyi,sy⟩ := realize_pair hc hm his hb
  have hij : i ≠ j := fun e => his (e.symm ▸ hj)
  have hik : i ≠ k := fun e => his (e.symm ▸ hk)
  have xy := frac_pair_mul hm hi hik hx hy sy
  have xyx := frac_pair_mul hm hi hij xy (frac_inv hx)
    (fun t ht hne => by simp [sx t ht hne])
  have xyxy := frac_pair_mul hm hi hik xyx (frac_inv hy)
    (fun t ht hne => by simp [sy t ht hne])
  obtain ⟨u,v,hu,hv,he⟩ := xyxy
  refine ⟨u,v,hu,hv,fun t ht => ?_⟩
  rw [he t ht]
  by_cases hti : t = i
  · simp [hti,hxi,hyi,commutatorElement_def]
  have hts := (Finset.mem_insert.mp ht).resolve_left hti
  by_cases htj : t = j
  · have htk : t ≠ k := htj.symm ▸ hjk
    simp [hti,sy t hts htk]
  · simp [hti,sx t hts htj]

include hp in
private theorem isolated_small {i : Fin s} {S : Finset (Fin s)}
    (his : i ∉ S) (hs : S.card ≤ 1) : N ≤ isolated M hc hm i S := by
  intro a ha
  by_cases h : S.Nonempty
  · obtain ⟨j,hj⟩ := h
    obtain ⟨u,hu,hi',hj'⟩ := hp i j (fun e => his (e.symm ▸ hj)) a ha
    refine ⟨u,fun _ => 1,hu,hc 1,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hks
    · simp [hi']
    · have he : k ≠ i := fun e => his (e ▸ hks)
      have hjk : k = j := Finset.card_le_one.mp hs k hks j hj
      have huk : u k = 1 := hjk.symm ▸ hj'
      simp [huk,he]
  · refine ⟨fun _ => a,fun _ => 1,hc _,hc _,fun k hk => ?_⟩
    have he : k = i := (Finset.mem_insert.mp hk).resolve_right (fun hk' => h ⟨_,hk'⟩)
    simp [he]

include hp hi in
private theorem isolated_aux (i : Fin s) (n : ℕ) (S : Finset (Fin s))
    (his : i ∉ S) (hs : S.card ≤ n+1) : correctionSeries N n ≤ isolated M hc hm i S := by
  induction n generalizing S with
  | zero =>
    rw [correctionSeries]
    exact isolated_small hc hm hp his hs
  | succ n ih =>
    by_cases h : S.card ≤ 1
    · exact (correctionSeries_le N _).trans (isolated_small hc hm hp his h)
    obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have step (m : Fin s) (h : m ∈ S) :
        correctionSeries N n ≤ isolated M hc hm i (S.erase m) := by
      apply ih _ (fun he => his (Finset.mem_of_mem_erase he))
      rw [Finset.card_erase_of_mem h]
      omega
    rw [correctionSeries]
    exact (Subgroup.commutator_mono (step _ hj) (step _ hk)).trans
      (isolated_step hc hm hi his hj hk hjk)

include hc hm hp hi in
/-- At derived depth s, any selected entry is a fraction with every other
    coordinate equal to the group identity. -/
theorem correction_fraction (i : Fin s) (x : G) (hx : x ∈ correctionSeries N s) :
    ∃ u v, M u ∧ M v ∧ ∀ j, u j * (v j)⁻¹ = if j = i then x else 1 := by
  have hsize : (Finset.univ.erase i).card ≤ s+1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨u,v,hu,hv,he⟩ := isolated_aux hc hm hp hi i s _ (Finset.notMem_erase _ _) hsize hx
  refine ⟨u,v,hu,hv,fun j => he j ?_⟩
  simp

end
end OAI.EuclideanRamsey
