import CliqueWeights
import CliqueFreeStationary

/- A maximizer has small weighted edge sums between arbitrary sets,
   including overlapping sets. All edges in links are oriented. -/

namespace OAI.CliqueFreeLog
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def part (w : V → ℝ) (A : Finset V) (v : V) :=
  if v ∈ A then w v else 0

private theorem cross_part (w : V → ℝ) (A B : Finset V) :
    cross G (part w A) (part w B) = links (fun u => G.neighborFinset u) w A B := by
  unfold cross part links mass
  simp only [Finset.sum_ite_mem, ite_mul, zero_mul, Finset.univ_inter]

theorem inside_links (w : V → ℝ) (v : V) :
    cross G (inside G w v) (inside G w v) =
      links (fun u => G.neighborFinset u) w (G.neighborFinset v) (G.neighborFinset v) := by
  have he : inside G w v = part w (G.neighborFinset v) := by
    ext
    simp [inside,part]
  rw [he, cross_part]

private theorem quadratic (w : V → ℝ) (A B : Finset V) (k : ℝ) :
    let d : V → ℝ := fun v => k * part w A v - part w B v
    cross G d d = k^2 * links (fun u => G.neighborFinset u) w A A + links (fun u => G.neighborFinset u) w B B
      - 2*k * links (fun u => G.neighborFinset u) w A B := by
  intro d
  have h (q : V → ℝ) :
      cross G d q = k * cross G (part w A) q - cross G (part w B) q := by
    simp only [cross, d, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h, cross_symm G (part w A) d, cross_symm G (part w B) d, h, h,
    cross_symm G (part w B) (part w A)]
  simp only [cross_part]
  ring

private theorem raise_erase (w : V → ℝ) (hw : w ∈ Set.Icc (0 : V → ℝ) 1)
    (hm : IsMaxOn (potential G) (Set.Icc 0 1) w)
    (A B : Finset V) (hd : Disjoint A B) (k : ℝ) (hk : 0 ≤ k) :
    k * links (fun u => G.neighborFinset u) w A B ≤
      k * mass w A * Real.log (1+k) + mass w B +
        (k^2 * links (fun u => G.neighborFinset u) w A A + links (fun u => G.neighborFinset u) w B B) / 2 := by
  let q (v : V) := if v ∈ A then (1+k)*w v else if v ∈ B then 0 else w v
  have hp (v : V) : 0 < w v := by rw [stationary G w hw hm]; exact Real.exp_pos _
  have hq : 0 ≤ q := by
    intro v
    have h := hp v
    change 0 ≤ q v
    unfold q
    split_ifs <;> positivity
  have hdif : q - w = fun v => k * part w A v - part w B v := by
    funext v
    by_cases ha : v ∈ A
    · have hb : v ∉ B := Finset.disjoint_left.mp hd ha
      simp only [q, Pi.sub_apply, part, ha, hb, ite_true, ite_false]
      ring
    · by_cases hb : v ∈ B <;> simp [q,part,ha,hb]
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1+k by positivity)
  have hterm (v : V) : q v * Real.log (q v / w v) - q v + w v ≤
      k * part w A v * Real.log (1+k) + part w B v := by
    by_cases ha : v ∈ A
    · have hb : v ∉ B := Finset.disjoint_left.mp hd ha
      simp only [q, part, ha, hb, ite_true, ite_false, mul_div_cancel_right₀ _ (hp v).ne']
      linarith [mul_le_mul_of_nonneg_left hl (hp v).le]
    · by_cases hb : v ∈ B <;> simp [q,part,ha,hb,(hp v).ne']
  have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ => hterm v
  conv_rhs at hs => rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hpart (S : Finset V) : ∑ v, part w S v = mass w S := by
    simp only [part, mass, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hpart,hpart] at hs
  have hv := variation_nonneg G w hw hm q hq
  rw [hdif, quadratic] at hv
  linarith

private theorem sparse (w : V → ℝ) (hp : ∀ v, 0 < w v) (δ : ℝ) (hδ : 0 < δ)
    (h1 : δ ≤ 1) (r : ℕ) (A : Finset V)
    (hf : ∀ t ⊆ A, ¬G.IsNClique r t) :
    ∃ H ⊆ A, δ^r * mass w A ≤ mass w H ∧
      ∀ v ∈ H, mass w (G.neighborFinset v ∩ H) ≤ δ * mass w H := by
  induction r generalizing A with
  | zero =>
    exact (hf ∅ (Finset.empty_subset _) (SimpleGraph.isNClique_empty.mpr rfl)).elim
  | succ r ih =>
    by_cases h : ∀ v ∈ A, mass w (G.neighborFinset v ∩ A) ≤ δ * mass w A
    · exact ⟨A,Finset.Subset.refl _,mul_le_of_le_one_left (mass_nn hp A)
        (pow_le_one₀ hδ.le h1),h⟩
    push Not at h
    obtain ⟨v,hv,hm⟩ := h
    let B := G.neighborFinset v ∩ A
    have hB : B ⊆ A := Finset.inter_subset_right
    have hfB : ∀ t ⊆ B, ¬G.IsNClique r t := by
      intro t ht hcl
      exact hf (insert v t) (Finset.insert_subset hv (ht.trans hB))
        (hcl.insert fun y hy => (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (ht hy)).1)
    obtain ⟨H,hH,hmH,hs⟩ := ih B hfB
    refine ⟨H,hH.trans hB,?_,hs⟩
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hm.le (pow_nonneg hδ.le _)).trans hmH

omit [Fintype V] in
private theorem links_le {N : V → Finset V} {w : V → ℝ} (hp : ∀ v, 0 < w v)
    {S J : Finset V} {L : ℝ} (h : ∀ v ∈ S, mass w (N v ∩ J) ≤ L) :
    links N w S J ≤ L * mass w S := by
  rw [mul_comm]
  unfold links mass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (h v hv) (hp v).le

omit [Fintype V] in
private theorem lower_remove {N : V → Finset V} {w : V → ℝ} (hp : ∀ v, 0 < w v)
    {H J : Finset V} {L : ℝ} (h : ∀ v ∈ H, L < mass w (N v ∩ J))
    (hs : ∀ v ∈ H, mass w (N v ∩ H) ≤ 1) :
    (L-1)*mass w H ≤ links N w H (J \ H) := by
  unfold links mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have he : mass w ((N v ∩ J) ∩ H) + mass w (N v ∩ (J \ H)) = mass w (N v ∩ J) := by
    rw [← Finset.inter_sdiff_assoc]
    exact Finset.sum_inter_add_sum_sdiff _ _ w
  have hle : mass w ((N v ∩ J) ∩ H) ≤ mass w (N v ∩ H) :=
    mass_mono hp (by intro y hy; simp only [Finset.mem_inter] at *; exact ⟨hy.1.1,hy.2⟩)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (hp v).le
  change L - 1 ≤ mass w _
  linarith [h v hv, hs v hv]

private theorem perturbed_cost {k L δ m R x D E P Q : ℝ}
    (hk : 0 < k) (hL : 1 < L) (hx : 1 ≤ x)
    (he : k*m = L^3) (he' : δ * (L^3)^2 = L^2)
    (hl : Real.log (1+k) ≤ (D-4)*x)
    (hR : R ≤ L) (hP : P ≤ δ * m * m) (hQ : Q ≤ L^2)
    (hE : (D*x-1)*m ≤ E)
    (hv : k*E ≤ k*m*Real.log (1+k) + R + (k^2*P+Q)/2) : False := by
  have hkm : k^2*P ≤ L^2 := calc
    _ ≤ k^2*(δ*m*m) := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
    _ = δ*(k*m)^2 := by ring
    _ = _ := by rw [he,he']
  have heL : (D*x-1)*L^3 ≤ k*E := by
    rw [← he, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hE hk.le
  rw [he] at hv
  have hL0 : 0 < L := by linarith
  have hlo := mul_le_mul_of_nonneg_left hl (show 0 ≤ L^3 by positivity)
  have h1 : L < L^2 := by nlinarith
  have h2 : L^2 < L^3 := by nlinarith [mul_lt_mul_of_pos_right hL (sq_pos_of_pos hL0)]
  linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ L^3 by positivity)]

private theorem scale_bounds {x m : ℝ} (r : ℕ) (hx : 1 ≤ x)
    (hm : Real.exp (-4*x)^r * Real.exp (-2*x) ≤ m) (hm' : m ≤ Real.exp x) :
    0 < m ∧ 0 < Real.exp x ^ 3 / m ∧
    Real.log (1 + Real.exp x ^ 3 / m) ≤ (4*(r : ℝ)+10-4)*x := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  refine ⟨hm0,by positivity,?_⟩
  have he : Real.exp x ^ 3 = Real.exp (3*x) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hu : 1 ≤ Real.exp x ^ 3 / m := by
    rw [one_le_div hm0,he]
    exact hm'.trans (Real.exp_le_exp.mpr (by linarith))
  have hb : Real.exp x ^ 3 / m ≤ Real.exp ((4*(r : ℝ)+5)*x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add] at hm
    refine (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hm).trans ?_
    rw [he,← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [show (4*(r : ℝ)+10-4)*x = x+(4*(r : ℝ)+5)*x by ring, Real.exp_add]
  exact (show 1 + Real.exp x ^ 3 / m ≤ 2 * (Real.exp x ^ 3 / m) by linarith).trans
    (mul_le_mul h2 hb (by positivity) (Real.exp_pos _).le)

private theorem heavy_small (w : V → ℝ) (hw : w ∈ Set.Icc (0 : V → ℝ) 1)
    (hm : IsMaxOn (potential G) (Set.Icc 0 1) w)
    (r : ℕ) (hf : G.CliqueFree r) (x : ℝ) (hx : 1 ≤ x)
    (A J : Finset V) (ha : mass w A ≤ Real.exp x) (hj : mass w J ≤ Real.exp x)
    (hd : ∀ v ∈ A, (4*(r : ℝ)+10)*x < mass w (G.neighborFinset v ∩ J)) :
    mass w A < Real.exp (-2*x) := by
  by_contra! hbig
  have hp (v : V) : 0 < w v := by rw [stationary G w hw hm]; exact Real.exp_pos _
  let δ := Real.exp (-4*x)
  let L := Real.exp x
  let N := fun v => G.neighborFinset v
  have hd0 : 0 < δ := Real.exp_pos _
  have hd1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨H,hH,hmH,hs⟩ := sparse G w hp δ hd0 hd1 r A (fun t _ => hf t)
  let m := mass w H
  have hmL : m ≤ L := (mass_mono hp hH).trans ha
  obtain ⟨hm0,hk,hl⟩ := scale_bounds r hx
    ((mul_le_mul_of_nonneg_left hbig (pow_nonneg hd0.le r)).trans hmH) hmL
  let k := L^3/m
  let B := J \ H
  have hB : mass w B ≤ L := (mass_mono hp Finset.sdiff_subset).trans hj
  have hb : links N w B B ≤ L^2 := by
    refine (links_le hp (L := L) (fun _ _ =>
      (mass_mono hp Finset.inter_subset_right).trans hB)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
  have hs' (v : V) (hv : v ∈ H) : mass w (N v ∩ H) ≤ 1 := by
    refine (hs v hv).trans ((mul_le_mul_of_nonneg_left hmL hd0.le).trans ?_)
    unfold δ L
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hlo := lower_remove (N := N) hp (H := H) (J := J) (fun v hv => hd v (hH hv)) hs'
  have he : δ * (L^3)^2 = L^2 := by
    unfold δ L
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    norm_num
    ring
  have hL : 1 < L := Real.one_lt_exp_iff.mpr (by linarith)
  exact perturbed_cost hk hL hx (div_mul_cancel₀ _ hm0.ne') he hl hB
    (links_le (N := N) hp hs) hb hlo
    (raise_erase G w hw hm H B (Finset.disjoint_left.mpr fun {_} ha hb => (Finset.mem_sdiff.mp hb).2 ha) k hk.le)

theorem good_max (w : V → ℝ) (hw : w ∈ Set.Icc (0 : V → ℝ) 1)
    (hm : IsMaxOn (potential G) (Set.Icc 0 1) w) (r : ℕ) (hf : G.CliqueFree r) :
    Good (fun v => G.neighborFinset v) w (4*(r : ℝ)+10) := by
  have hp (v : V) : 0 < w v := by rw [stationary G w hw hm]; exact Real.exp_pos _
  refine ⟨fun u v h => (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm,
    hp,hw.2,?_⟩
  intro x hx S J hS hJ
  let N := fun v => G.neighborFinset v
  let D := 4*(r : ℝ)+10
  let A := S.filter fun v => D*x < mass w (N v ∩ J)
  have ha : A ⊆ S := Finset.filter_subset _ _
  have hA := heavy_small G w hw hm r hf x hx A J ((mass_mono hp ha).trans hS) hJ
    (fun _ hv => (Finset.mem_filter.mp hv).2)
  have hbad : links N w A J ≤ Real.exp (-x) := by
    refine (links_le hp (L := Real.exp x) (fun _ _ =>
      (mass_mono hp Finset.inter_subset_right).trans hJ)).trans ?_
    refine (mul_le_mul_of_nonneg_left hA.le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, show x + -2*x = -x by ring]
  have hgood : links N w (S \ A) J ≤ D*x*mass w S := by
    have hD : 0 ≤ D*x := mul_nonneg (by unfold D; positivity) (by linarith)
    refine (links_le hp (L := D*x) ?_).trans
      (mul_le_mul_of_nonneg_left (mass_mono hp Finset.sdiff_subset) hD)
    intro v hv
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hv
    exact le_of_not_gt fun h => h2 (Finset.mem_filter.mpr ⟨h1,h⟩)
  have he : links N w (S \ A) J + links N w A J = links N w S J :=
    Finset.sum_sdiff ha
  rw [← show links N w (S \ A) J + links N w A J =
    links (fun v => G.neighborFinset v) w S J from he]
  exact add_le_add hgood hbad

end
end OAI.CliqueFreeLog
