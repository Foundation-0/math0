import OAI.ContractGraph

/-! Matching laws with equal crossing marginals can be coupled on the
crossing edge. Labels are preserved even when two endpoints coincide
after contraction with those of other edges. -/

namespace OAI.MatchingEntropy
noncomputable section
open Finset

namespace ShoreGlue

section Coupling

variable {I J E : Type*} [Fintype I] [Fintype J] [DecidableEq E]

def mass (s : I → E) (p : I → ℝ) (e : E) : ℝ := ∑ i with s i = e, p i

def joint (s : I → E) (t : J → E) (p : I → ℝ) (q : J → ℝ) (i : I) (j : J) : ℝ :=
  if t j = s i then p i / mass s p (s i) * q j else 0

lemma joint_nonneg {s : I → E} {t : J → E} {p : I → ℝ} {q : J → ℝ}
    (hp : p ∈ probabilitySimplex I) (hq : q ∈ probabilitySimplex J) (i : I) (j : J) :
    0 ≤ joint s t p q i j := by
  unfold joint
  split
  · exact mul_nonneg (div_nonneg (hp.1 i) (sum_nonneg fun k _ => hp.1 k)) (hq.1 j)
  · exact le_rfl

lemma joint_symm {s : I → E} {t : J → E} {p : I → ℝ} {q : J → ℝ}
    (hm : mass s p = mass t q) (i : I) (j : J) :
    joint s t p q i j = joint t s q p j i := by
  unfold joint
  by_cases h : t j = s i
  · rw [ite_eq_left h, ite_eq_left h.symm, hm, h]
    ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma joint_row {s : I → E} {t : J → E} {p : I → ℝ} {q : J → ℝ}
    (hp : p ∈ probabilitySimplex I) (hm : mass s p = mass t q) (i : I) :
    ∑ j, joint s t p q i j = p i := by
  unfold joint
  rw [← sum_filter, ← mul_sum]
  change p i / mass s p (s i) * mass t q (s i) = _
  rw [← hm]
  by_cases h : p i = 0
  · simp [h]
  · have hpos : 0 < mass s p (s i) := by
      apply lt_of_lt_of_le (lt_of_le_of_ne (hp.1 i) (Ne.symm h))
      exact single_le_sum (fun k _ => hp.1 k) (by simp)
    exact div_mul_cancel₀ _ hpos.ne'

/-- Only compatible pairs must produce points of C. Each output coordinate
may use either marginal of the coupling. -/
lemma couple {s : I → E} {t : J → E} {p : I → ℝ} {q : J → ℝ}
    (hp : p ∈ probabilitySimplex I) (hq : q ∈ probabilitySimplex J)
    (hm : mass s p = mass t q) {C : Set (E → ℝ)} (hc : Convex ℝ C)
    (z : I × J → E → ℝ) (hz : ∀ i j, s i = t j → z (i,j) ∈ C)
    (x : E → ℝ)
    (hx : ∀ e, (∃ u : I → ℝ, (∑ i, p i * u i) = x e ∧
        ∀ i j, s i = t j → z (i,j) e = u i) ∨
      (∃ v : J → ℝ, (∑ j, q j * v j) = x e ∧
        ∀ i j, s i = t j → z (i,j) e = v j)) :
    x ∈ C := by
  let w (a : I × J) := joint s t p q a.1 a.2
  let ok (a : I × J) := s a.1 = t a.2
  have compat (a : I × J) (ha : w a ≠ 0) : ok a := by
    by_contra hn
    exact ha (ite_eq_right (Ne.symm hn))
  have htot : ∑ a with ok a, w a = 1 := by
    rw [sum_filter_of_ne (fun a _ => compat a), Fintype.sum_prod_type]
    simp only [w, joint_row hp hm, hp.2]
  have h := hc.sum_mem (fun a _ => joint_nonneg hp hq (s := s) (t := t) a.1 a.2)
    htot (z := z) (fun a ha => hz _ _ (mem_filter.mp ha).2)
  have heq : ∑ a with ok a, w a • z a = x := by
    rw [sum_filter_of_ne (by
      intro a _ ha
      exact compat a (fun hwa => ha (by rw [hwa, zero_smul])))]
    funext e
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    simp only [w, Pi.smul_apply, smul_eq_mul]
    rcases hx e with ⟨u,hu,he⟩ | ⟨v,hv,he⟩
    · rw [← hu]
      apply sum_congr rfl
      intro i _
      calc
        _ = ∑ j, joint s t p q i j * u i := by
          refine sum_congr rfl fun j _ => ?_
          by_cases hij : s i = t j
          · rw [he i j hij]
          · simp [joint, Ne.symm hij]
        _ = _ := by rw [← sum_mul, joint_row hp hm]
    · rw [← hv, sum_comm]
      apply sum_congr rfl
      intro j _
      calc
        _ = ∑ i, joint t s q p j i * v j := by
          refine sum_congr rfl fun i _ => ?_
          rw [joint_symm hm]
          by_cases hij : s i = t j
          · rw [he i j hij]
          · simp [joint, hij]
        _ = _ := by rw [← sum_mul, joint_row hq hm.symm]
  exact heq ▸ h

end Coupling


section Matching

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : LooplessGraph V E) {A B : Finset V}

def chosen {A : Finset V} (M : (contract G A).Matching) : ↥(retained G A) :=
  Classical.choose (M.property none).exists

def label {A : Finset V} (M : (contract G A).Matching) : E := (chosen G M).val

def liftSet {A : Finset V} (M : (contract G A).Matching) : Finset E :=
  M.val.image Subtype.val

omit [Fintype V] [DecidableEq E] in
lemma chosen_spec (M : (contract G A).Matching) :
    chosen G M ∈ M.val ∧ (contract G A).Incident none (chosen G M) :=
  Classical.choose_spec (M.property none).exists

omit [Fintype V] in
lemma lift_mem (M : (contract G A).Matching) {e : E} (he : e ∈ retained G A) :
    e ∈ liftSet G M ↔ (⟨e,he⟩ : ↥(retained G A)) ∈ M.val := by
  rw [liftSet, mem_image]
  constructor
  · rintro ⟨⟨a,ha⟩,hm,rfl⟩
    exact hm
  · exact fun h => ⟨_,h,rfl⟩

omit [Fintype V] [DecidableEq E] in
lemma incident_some (v : V) (hv : v ∈ A) (e : ↥(retained G A)) :
    (contract G A).Incident (some ⟨v,hv⟩) e ↔ G.Incident v e.val := by
  simp [LooplessGraph.Incident, contract]

omit [DecidableEq E] in
lemma incident_none (h : B = Aᶜ) (e : ↥(retained G A)) :
    (contract G A).Incident none e ↔ e.val ∈ retained G B := by
  simp [LooplessGraph.Incident, contract, h]

omit [DecidableEq E] in
lemma label_retained (h : B = Aᶜ) (M : (contract G A).Matching) :
    label G M ∈ retained G A ∧ label G M ∈ retained G B :=
  ⟨(chosen G M).property, (incident_none G h _).mp (chosen_spec G M).2⟩

omit [DecidableEq E] in
lemma label_iff (h : B = Aᶜ) (M : (contract G A).Matching) {e : E}
    (he : e ∈ retained G A) (hf : e ∈ retained G B) :
    label G M = e ↔ (⟨e,he⟩ : ↥(retained G A)) ∈ M.val := by
  constructor
  · intro heq
    have hc : chosen G M = ⟨e,he⟩ := Subtype.ext heq
    rw [← hc]
    exact (chosen_spec G M).1
  · intro hm
    have hc := (M.property none).unique (chosen_spec G M)
      (show (⟨e,he⟩ : ↥(retained G A)) ∈ M.val ∧
        (contract G A).Incident none ⟨e,he⟩ from ⟨hm, (incident_none G h _).mpr hf⟩)
    exact congrArg Subtype.val hc

lemma mass_label (h : B = Aᶜ) {x : E → ℝ} {p : (contract G A).Matching → ℝ}
    (hp : p ∈ (contract G A).feasibleLaws (fun e => x e.val)) (e : E) :
    mass (label G (A := A)) p e =
      if e ∈ retained G A ∧ e ∈ retained G B then x e else 0 := by
  by_cases he : e ∈ retained G A ∧ e ∈ retained G B
  · rw [ite_eq_left he, mass, sum_filter]
    have hw := congrFun hp.2 (⟨e,he.1⟩ : ↥(retained G A))
    change ∑ M, p M * (contract G A).indicator M ⟨e,he.1⟩ = x e at hw
    rw [← hw]
    refine sum_congr rfl fun M _ => ?_
    simp [label_iff G h M he.1 he.2, LooplessGraph.indicator]
  · rw [ite_eq_right he, mass]
    apply sum_eq_zero
    intro M hM
    have hm := (mem_filter.mp hM).2
    exact False.elim (he (hm ▸ label_retained G h M))

lemma union_mem (h : B = Aᶜ) (M : (contract G A).Matching) (N : (contract G B).Matching)
    (hs : label G M = label G N) {e : E} (he : e ∈ retained G A) :
    e ∈ liftSet G M ∪ liftSet G N ↔ (⟨e,he⟩ : ↥(retained G A)) ∈ M.val := by
  rw [mem_union, lift_mem G M he]
  refine or_iff_left_of_imp ?_
  intro hn
  have hf : e ∈ retained G B := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hn
    exact k.property
  have h' : A = Bᶜ := by simp [h]
  exact (label_iff G h M he hf).mp
    (hs.trans ((label_iff G h' N hf he).mpr ((lift_mem G N hf).mp hn)))

omit [Fintype V] [DecidableEq E] in
lemma retained_incident {v : V} (hv : v ∈ A) {e : E} (hi : G.Incident v e) :
    e ∈ retained G A := by
  apply (mem_retained G).mpr
  rcases hi with h|h
  · exact Or.inl (h.symm ▸ hv)
  · exact Or.inr (h.symm ▸ hv)

lemma vertex (h : B = Aᶜ) (M : (contract G A).Matching) (N : (contract G B).Matching)
    (hs : label G M = label G N) {v : V} (hv : v ∈ A) :
    ∃! e, e ∈ liftSet G M ∪ liftSet G N ∧ G.Incident v e := by
  obtain ⟨k,⟨hk,hi⟩,hu⟩ := M.property (some ⟨v,hv⟩)
  refine ⟨k.val, ⟨(union_mem G h M N hs k.property).mpr hk,
    (incident_some G v hv k).mp hi⟩, ?_⟩
  rintro e ⟨he,hev⟩
  have hr := retained_incident G hv hev
  have heq := hu ⟨e,hr⟩ ⟨(union_mem G h M N hs hr).mp he,
    (incident_some G v hv _).mpr hev⟩
  exact congrArg Subtype.val heq

lemma matching (M : (contract G A).Matching) (N : (contract G Aᶜ).Matching)
    (hs : label G M = label G N) :
    G.IsPerfectMatching (liftSet G M ∪ liftSet G N) := by
  intro v
  by_cases hv : v ∈ A
  · exact vertex G rfl M N hs hv
  · rw [union_comm]
    exact vertex G (compl_compl A).symm N M hs.symm (mem_compl.mpr hv)

end Matching
end ShoreGlue

open ShoreGlue

/-- Glue both contracted laws with their common distribution on crossing
labels. No lower bound on any individual edge weight is needed. -/
theorem glue_contract {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : LooplessGraph V E) (x : E → ℝ) (A : Finset V)
    (hL : (fun e : ↥(retained G A) => x e.val) ∈ (contract G A).polytope)
    (hR : (fun e : ↥(retained G Aᶜ) => x e.val) ∈ (contract G Aᶜ).polytope) :
    x ∈ G.polytope := by
  obtain ⟨p,hp⟩ := feasible_of_polytope _ hL
  obtain ⟨q,hq⟩ := feasible_of_polytope _ hR
  have hm : mass (label G) p = mass (label G) q := by
    funext e
    rw [mass_label G (B := Aᶜ) rfl hp e, mass_label G (compl_compl A).symm hq e]
    simp only [and_comm]
  let z := fun a : (contract G A).Matching × (contract G Aᶜ).Matching =>
    fun e => if e ∈ liftSet G a.1 ∪ liftSet G a.2 then (1 : ℝ) else 0
  refine couple hp.1 hq.1 hm (convex_convexHull ℝ _) z ?_ x ?_
  · intro M N he
    exact subset_convexHull ℝ _ ⟨⟨_, matching G M N he⟩, rfl⟩
  · intro e
    by_cases h : e ∈ retained G A
    · left
      refine ⟨fun M => (contract G A).indicator M ⟨e,h⟩, congrFun hp.2 ⟨e,h⟩, ?_⟩
      intro M N he
      simp only [z, union_mem G rfl M N he h, LooplessGraph.indicator]
    · right
      have hr : e ∈ retained G Aᶜ := by
        rw [mem_retained] at h ⊢
        exact Or.inl (mem_compl.mpr (fun hl => h (Or.inl hl)))
      refine ⟨fun N => (contract G Aᶜ).indicator N ⟨e,hr⟩, congrFun hq.2 ⟨e,hr⟩, ?_⟩
      intro M N he
      dsimp only [z, LooplessGraph.indicator]
      rw [union_comm]
      simp only [union_mem G (compl_compl A).symm N M he.symm hr]

end
end OAI.MatchingEntropy
