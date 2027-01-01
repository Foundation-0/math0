import RamseyCorrection

/- Multiplying all the translates of a row in a fixed order improves its
   congruence by one derived step after normalization. Each previously
   obtained congruence on another row persists. -/

namespace OAI.EuclideanRamsey
open scoped commutatorElement

variable {s : ℕ} {G H : Type} [Group G] [Group H]

theorem average_product (W : (Fin s → H → G) → ℕ → Prop)
    (unitW : ∀ x : G, W (fun _ _ => x) 0)
    (mulW : ∀ w z m n, W w m → W z n → W (fun i h => w i h * z i h) (m+n))
    (shiftW : ∀ w m g, W w m → W (fun i h => w i (g*h)) m)
    {w : Fin s → H → G} {m : ℕ} (hw : W w m) (L : List H) :
    W (fun i h => (L.map (fun g => w i (g*h))).prod) (L.length * m) := by
  induction L with
  | nil => simpa using unitW 1
  | cons g L ih =>
    simp only [List.length_cons, Nat.succ_mul, Nat.add_comm (L.length * m) m,
      List.map_cons, List.prod_cons]
    exact mulW _ _ _ _ (shiftW _ _ g hw) ih

private theorem avg_congr (N : Subgroup G) [N.Normal] (x y : G) :
    x * y⁻¹ ∈ N ↔ QuotientGroup.mk' N x = QuotientGroup.mk' N y := by
  rw [← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem.symm

private theorem avg_preserve (N : Subgroup G) [N.Normal] (v : H → G)
    (hv : ∀ g h, v g * (v h)⁻¹ ∈ N) (L : List H) (a b : H) :
    (L.map (fun g => v (g*a))).prod * (L.map (fun g => v (g*b))).prod⁻¹ ∈ N := by
  rw [avg_congr, map_list_prod, map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left
    (fun g _ => (avg_congr N _ _).mp (hv (g*a) (g*b))))

variable [Fintype H]

private theorem avg_perm (a : H) :
    ((Finset.univ : Finset H).toList.map (fun g => g*a)).Perm Finset.univ.toList := by
  apply (List.perm_ext_iff_of_nodup
    (Finset.univ.nodup_toList.map (Equiv.mulRight a).injective)
    Finset.univ.nodup_toList).mpr
  intro b
  exact iff_of_true (List.mem_map.mpr ⟨b*a⁻¹, by simp, by simp⟩) (by simp)

private theorem avg_improve (N : Subgroup G) [N.Normal] (v : H → G)
    (hv : ∀ g, v g ∈ N) (a b : H) :
    (Finset.univ.toList.map (fun g => v (g*a))).prod *
      (Finset.univ.toList.map (fun g => v (g*b))).prod⁻¹ ∈ ⁅N,N⁆ := by
  let q := QuotientGroup.mk' ⁅N,N⁆
  have hc (g h : H) : Commute (q (v g)) (q (v h)) := by
    change q (v g) * q (v h) = q (v h) * q (v g)
    rw [← map_mul, ← map_mul]
    apply (avg_congr ⁅N,N⁆ _ _).mp
    rw [mul_inv_rev, ← mul_assoc]
    exact Subgroup.commutator_mem_commutator (hv _) (hv _)
  rw [avg_congr, map_list_prod, map_list_prod, List.map_map, List.map_map]
  have p := ((avg_perm a).trans (avg_perm b).symm).map (q ∘ v)
  rw [List.map_map, List.map_map] at p
  apply p.prod_eq'
  exact List.pairwise_map.mpr (List.pairwise_of_forall (fun g h => hc (g*a) (h*a)))

theorem average_depth (N : Subgroup G) [N.Normal] (W : (Fin s → H → G) → ℕ → Prop)
    (unitW : ∀ x : G, W (fun _ _ => x) 0)
    (mulW : ∀ w z m n, W w m → W z n → W (fun i h => w i h * z i h) (m+n))
    (shiftW : ∀ w m g, W w m → W (fun i h => w i (g*h)) m)
    (f : Fin s → H → G) (hf : W f 1) (hN : ∀ i g h, f i g * (f i h)⁻¹ ∈ N) (depth : ℕ) :
    ∃ w m, 0 < m ∧ W w m ∧ ∀ i g h, w i g * (w i h)⁻¹ ∈ correctionSeries N depth := by
  induction depth with
  | zero => exact ⟨f,1,by decide,hf,hN⟩
  | succ n ih =>
    have step (S : Finset (Fin s)) :
        ∃ w m, 0 < m ∧ W w m ∧
          (∀ i g h, w i g * (w i h)⁻¹ ∈ correctionSeries N n) ∧
          (∀ i ∈ S, ∀ g h, w i g * (w i h)⁻¹ ∈ correctionSeries N (n+1)) := by
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨w,m,hm,hw,hn⟩ := ih
        exact ⟨w,m,hm,hw,hn,by simp⟩
      | @insert i S _ hS =>
        obtain ⟨w,m,hm,hw,hn,hs⟩ := hS
        let v (j : Fin s) (g : H) := w j g * (w i 1)⁻¹
        have hv : W v m := mulW _ _ _ _ hw (unitW _)
        have hd (j : Fin s) (g h : H) :
            v j g * (v j h)⁻¹ = w j g * (w j h)⁻¹ := by
          unfold v
          group
        refine ⟨_,_,?_,average_product W unitW mulW shiftW hv Finset.univ.toList,?_,?_⟩
        · simpa using Nat.mul_pos (Fintype.card_pos (α := H)) hm
        · exact fun j => avg_preserve _ (v j) (fun g h => by rw [hd]; exact hn j g h) _
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | h
          · rw [correctionSeries]
            exact avg_improve _ _ (fun g => hn _ g 1)
          · exact avg_preserve _ (v j) (fun g k => by rw [hd]; exact hs j h g k) _
    obtain ⟨w,m,hm,hw,_,hs⟩ := step Finset.univ
    exact ⟨w,m,hm,hw,fun i => hs i (Finset.mem_univ i)⟩

end OAI.EuclideanRamsey
