import Init

/-
Pure `Init` relation algebra on NOR and composition, plus the exact integral
Schur coercivity criterion for symmetric 2×2 and coupled 3×3 forms.

Converse is characterized by the Peirce rotation
`(R ; T) ∩ U = ∅ ↔ (Rᵀ ; U) ∩ T = ∅`,
and equivalently by the pair of off-diagonal laws
`R ; ¬S ⊆ ¬Id` and `S ; ¬R ⊆ ¬Id`.
The pair `R ; ¬S ⊆ ¬Id` together with `¬S ; R ⊆ ¬Id` is only the inclusion `Rᵀ ⊆ S`.
-/

namespace RelAlgRigidityAndSchur

abbrev Rel (α : Type) := α → α → Prop

def nor {α : Type} (R S : Rel α) : Rel α :=
  fun x y => ¬ (R x y ∨ S x y)

def comp {α : Type} (R S : Rel α) : Rel α :=
  fun x z => ∃ y, R x y ∧ S y z

def neg {α : Type} (R : Rel α) : Rel α :=
  nor R R

def bor {α : Type} (R S : Rel α) : Rel α :=
  neg (nor R S)

def band {α : Type} (R S : Rel α) : Rel α :=
  nor (neg R) (neg S)

def bimp {α : Type} (R S : Rel α) : Rel α :=
  bor (neg R) S

def bot {α : Type} (R : Rel α) : Rel α :=
  band R (neg R)

def top {α : Type} (R : Rel α) : Rel α :=
  bor R (neg R)

def IdRel (α : Type) : Rel α :=
  fun x y => x = y

def conv {α : Type} (R : Rel α) : Rel α :=
  fun x y => R y x

def univ {α : Type} : Rel α :=
  fun _ _ => True

def delta {α : Type} (a : α) : Rel α :=
  fun x y => x = a ∧ y = a

def point {α : Type} (a b : α) : Rel α :=
  fun x y => x = a ∧ y = b

theorem relExt {α : Type} {R S : Rel α} (h : ∀ x y, R x y ↔ S x y) : R = S := by
  funext x y
  exact propext (h x y)

theorem neg_iff {α : Type} (R : Rel α) (x y : α) : neg R x y ↔ ¬ R x y := by
  constructor
  · intro h hr
    exact h (Or.inl hr)
  · intro h hrs
    rcases hrs with hr | hr
    · exact h hr
    · exact h hr

theorem bor_iff {α : Type} (R S : Rel α) (x y : α) : bor R S x y ↔ R x y ∨ S x y := by
  constructor
  · intro h
    exact Classical.not_not.mp (fun hn => h (Or.inl hn))
  · intro hrs hn
    rcases hn with hn | hn
    · exact hn hrs
    · exact hn hrs

theorem band_iff {α : Type} (R S : Rel α) (x y : α) : band R S x y ↔ R x y ∧ S x y := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · apply Classical.byContradiction
      intro hn
      exact h (Or.inl ((neg_iff R x y).mpr hn))
    · apply Classical.byContradiction
      intro hn
      exact h (Or.inr ((neg_iff S x y).mpr hn))
  · intro hrs hors
    rcases hrs with ⟨hr, hs⟩
    rcases hors with hn | hn
    · exact (neg_iff R x y).mp hn hr
    · exact (neg_iff S x y).mp hn hs

theorem bimp_iff {α : Type} (R S : Rel α) (x y : α) : bimp R S x y ↔ (R x y → S x y) := by
  unfold bimp
  rw [bor_iff, neg_iff]
  constructor
  · intro h hr
    rcases h with hn | hs
    · exact absurd hr hn
    · exact hs
  · intro h
    by_cases hr : R x y
    · exact Or.inr (h hr)
    · exact Or.inl hr

theorem bot_iff {α : Type} (R : Rel α) (x y : α) : bot R x y ↔ False := by
  unfold bot
  rw [band_iff, neg_iff]
  constructor
  · intro hrs
    exact hrs.2 hrs.1
  · intro hf
    exact False.elim hf

theorem top_iff {α : Type} (R : Rel α) (x y : α) : top R x y ↔ True := by
  unfold top
  rw [bor_iff, neg_iff]
  constructor
  · intro _
    trivial
  · intro _
    by_cases h : R x y
    · exact Or.inl h
    · exact Or.inr h

theorem bot_indep {α : Type} (R S : Rel α) : bot R = bot S := by
  apply relExt
  intro x y
  exact (bot_iff R x y).trans (bot_iff S x y).symm

theorem top_indep {α : Type} (R S : Rel α) : top R = top S := by
  apply relExt
  intro x y
  exact (top_iff R x y).trans (top_iff S x y).symm

structure PreservesNor {α β : Type} (J : Rel α → Rel β) : Prop where
  map_nor : ∀ R S, J (nor R S) = nor (J R) (J S)

theorem PreservesNor.map_neg {α β : Type} {J : Rel α → Rel β}
    (h : PreservesNor J) (R : Rel α) : J (neg R) = neg (J R) := by
  unfold neg
  exact h.map_nor R R

theorem PreservesNor.map_bor {α β : Type} {J : Rel α → Rel β}
    (h : PreservesNor J) (R S : Rel α) : J (bor R S) = bor (J R) (J S) := by
  unfold bor
  rw [h.map_neg (nor R S), h.map_nor R S]

theorem PreservesNor.map_band {α β : Type} {J : Rel α → Rel β}
    (h : PreservesNor J) (R S : Rel α) : J (band R S) = band (J R) (J S) := by
  unfold band
  rw [h.map_nor (neg R) (neg S), h.map_neg R, h.map_neg S]

theorem PreservesNor.map_bimp {α β : Type} {J : Rel α → Rel β}
    (h : PreservesNor J) (R S : Rel α) : J (bimp R S) = bimp (J R) (J S) := by
  unfold bimp
  rw [h.map_bor (neg R) S, h.map_neg R]

theorem PreservesNor.map_bot {α β : Type} {J : Rel α → Rel β}
    (h : PreservesNor J) (R : Rel α) : J (bot R) = bot (J R) := by
  unfold bot
  rw [h.map_band R (neg R), h.map_neg R]

theorem PreservesNor.map_top {α β : Type} {J : Rel α → Rel β}
    (h : PreservesNor J) (R : Rel α) : J (top R) = top (J R) := by
  unfold top
  rw [h.map_bor R (neg R), h.map_neg R]

theorem subset_iff_band_neg_bot {α : Type} (R S : Rel α) :
    (∀ x y, R x y → S x y) ↔ band R (neg S) = bot R := by
  constructor
  · intro h
    apply relExt
    intro x y
    constructor
    · intro hb
      rcases (band_iff R (neg S) x y).mp hb with ⟨hr, hns⟩
      exact absurd (h x y hr) ((neg_iff S x y).mp hns)
    · intro hb
      exact False.elim ((bot_iff R x y).mp hb)
  · intro h x y hr
    apply Classical.byContradiction
    intro hns
    have hb : band R (neg S) x y :=
      (band_iff R (neg S) x y).mpr ⟨hr, (neg_iff S x y).mpr hns⟩
    have heq : band R (neg S) x y = bot R x y := congrFun (congrFun h x) y
    exact (bot_iff R x y).mp (Eq.mp heq hb)

theorem PreservesNor.map_subset {α β : Type} {J : Rel α → Rel β}
    (h : PreservesNor J) (R S : Rel α) (hs : ∀ x y, R x y → S x y) :
    ∀ x y, J R x y → J S x y := by
  have hband : band R (neg S) = bot R := (subset_iff_band_neg_bot R S).mp hs
  have htrans : band (J R) (neg (J S)) = bot (J R) := by
    calc
      band (J R) (neg (J S)) = band (J R) (J (neg S)) := by rw [h.map_neg S]
      _ = J (band R (neg S)) := (h.map_band R (neg S)).symm
      _ = J (bot R) := congrArg J hband
      _ = bot (J R) := h.map_bot R
  exact (subset_iff_band_neg_bot (J R) (J S)).mpr htrans

theorem disjoint_iff_band_bot {α : Type} (R S : Rel α) :
    (∀ x y, ¬ (R x y ∧ S x y)) ↔ band R S = bot R := by
  constructor
  · intro h
    apply relExt
    intro x y
    constructor
    · intro hb
      exact absurd ((band_iff R S x y).mp hb) (h x y)
    · intro hb
      exact False.elim ((bot_iff R x y).mp hb)
  · intro h x y hrs
    have hb : band R S x y := (band_iff R S x y).mpr hrs
    have heq : band R S x y = bot R x y := congrFun (congrFun h x) y
    exact (bot_iff R x y).mp (Eq.mp heq hb)

theorem PreservesNor.map_disjoint {α β : Type} {J : Rel α → Rel β}
    (h : PreservesNor J) (R S : Rel α) (hd : ∀ x y, ¬ (R x y ∧ S x y)) :
    ∀ x y, ¬ (J R x y ∧ J S x y) := by
  have hband : band R S = bot R := (disjoint_iff_band_bot R S).mp hd
  have htrans : band (J R) (J S) = bot (J R) := by
    calc
      band (J R) (J S) = J (band R S) := (h.map_band R S).symm
      _ = J (bot R) := congrArg J hband
      _ = bot (J R) := h.map_bot R
  exact (disjoint_iff_band_bot (J R) (J S)).mpr htrans

theorem comp_id_left {α : Type} (R : Rel α) : comp (IdRel α) R = R := by
  apply relExt
  intro x z
  constructor
  · intro hex
    rcases hex with ⟨y, hxy, hyz⟩
    subst hxy
    exact hyz
  · intro h
    exact ⟨x, rfl, h⟩

theorem comp_id_right {α : Type} (R : Rel α) : comp R (IdRel α) = R := by
  apply relExt
  intro x z
  constructor
  · intro hex
    rcases hex with ⟨y, hxy, hyz⟩
    subst hyz
    exact hxy
  · intro h
    exact ⟨z, h, rfl⟩

theorem id_is_two_sided {α : Type} (R : Rel α) :
    comp (IdRel α) R = R ∧ comp R (IdRel α) = R :=
  ⟨comp_id_left R, comp_id_right R⟩

def IsLeftUnit {α : Type} (U : Rel α) : Prop :=
  ∀ R, comp U R = R

def IsTwoSidedUnit {α : Type} (U : Rel α) : Prop :=
  (∀ R, comp U R = R) ∧ (∀ R, comp R U = R)

theorem id_is_left_unit {α : Type} : IsLeftUnit (IdRel α) :=
  fun R => comp_id_left R

theorem id_is_two_sided_unit {α : Type} : IsTwoSidedUnit (IdRel α) :=
  ⟨fun R => comp_id_left R, fun R => comp_id_right R⟩

theorem left_unit_unique {α : Type} {U : Rel α} (h : IsLeftUnit U) : U = IdRel α := by
  have h1 : comp U (IdRel α) = IdRel α := h (IdRel α)
  have h2 : comp U (IdRel α) = U := comp_id_right U
  exact h2.symm.trans h1

theorem two_sided_unit_unique {α : Type} {U : Rel α} (h : IsTwoSidedUnit U) : U = IdRel α :=
  left_unit_unique h.1

theorem surj_comp_hom_preserves_id {α β : Type} (J : Rel α → Rel β)
    (hC : ∀ R S, J (comp R S) = comp (J R) (J S))
    (hSurj : ∀ S, ∃ R, J R = S) : J (IdRel α) = IdRel β := by
  apply left_unit_unique
  intro S
  rcases hSurj S with ⟨R, hR⟩
  have h := hC (IdRel α) R
  rw [comp_id_left R] at h
  rw [hR] at h
  exact h.symm

theorem conv_offdiag_right {α : Type} (R S : Rel α) :
    (∀ x z, comp R (neg S) x z → x ≠ z) ↔ (∀ x y, R x y → S y x) := by
  constructor
  · intro h x y hr
    apply Classical.byContradiction
    intro hns
    exact h x x ⟨y, hr, (neg_iff S y x).mpr hns⟩ rfl
  · intro h x z hc heq
    rcases hc with ⟨y, hr, hns⟩
    subst heq
    exact (neg_iff S y x).mp hns (h x y hr)

theorem conv_offdiag_left {α : Type} (R S : Rel α) :
    (∀ x z, comp (neg S) R x z → x ≠ z) ↔ (∀ x y, R y x → S x y) := by
  constructor
  · intro h x y hr
    apply Classical.byContradiction
    intro hns
    exact h x x ⟨y, (neg_iff S x y).mpr hns, hr⟩ rfl
  · intro h x z hc heq
    rcases hc with ⟨y, hns, hr⟩
    subst heq
    exact (neg_iff S x y).mp hns (h x y hr)

/-- The two off-diagonal laws suggested as a converse test are the same inclusion. -/
theorem brief_offdiag_pair_is_one_inclusion {α : Type} (R S : Rel α) :
    ((∀ x z, comp R (neg S) x z → x ≠ z) ∧ (∀ x z, comp (neg S) R x z → x ≠ z)) ↔
      (∀ x y, R x y → S y x) := by
  constructor
  · intro h
    exact (conv_offdiag_right R S).mp h.1
  · intro h
    refine ⟨(conv_offdiag_right R S).mpr h, ?_⟩
    exact (conv_offdiag_left R S).mpr (fun x y hr => h y x hr)

theorem one_inclusion_does_not_fix_conv :
    ∃ (α : Type) (R S : Rel α), (∀ x y, R x y → S y x) ∧ ¬ (∀ x y, S x y ↔ R y x) := by
  refine ⟨Bool, (fun _ _ => False), (fun _ _ => True), ?_, ?_⟩
  · intro _ _ hr
    exact False.elim hr
  · intro h
    exact (h true false).mp trivial

theorem conv_eq_iff {α : Type} (R S : Rel α) :
    (∀ x y, S x y ↔ R y x) ↔
      ((∀ x z, comp R (neg S) x z → x ≠ z) ∧ (∀ x z, comp S (neg R) x z → x ≠ z)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact (conv_offdiag_right R S).mpr (fun x y hr => (h y x).mpr hr)
    · exact (conv_offdiag_right S R).mpr (fun x y hs => (h x y).mp hs)
  · intro h x y
    constructor
    · intro hs
      exact (conv_offdiag_right S R).mp h.2 x y hs
    · intro hr
      exact (conv_offdiag_right R S).mp h.1 y x hr

theorem schroeder {α : Type} (R T U : Rel α) :
    (∀ x z, ¬ (comp R T x z ∧ U x z)) ↔
      (∀ y z, ¬ (comp (conv R) U y z ∧ T y z)) := by
  constructor
  · intro h y z hboth
    rcases hboth with ⟨hc, ht⟩
    rcases hc with ⟨x, hconv, hu⟩
    exact h x z ⟨⟨y, hconv, ht⟩, hu⟩
  · intro h x z hboth
    rcases hboth with ⟨hc, hu⟩
    rcases hc with ⟨y, hr, ht⟩
    exact h y z ⟨⟨x, hr, hu⟩, ht⟩

theorem conv_unique_of_schroeder {α : Type} (R S : Rel α)
    (h : ∀ T U, (∀ x z, ¬ (comp R T x z ∧ U x z)) ↔
      (∀ y z, ¬ (comp S U y z ∧ T y z))) :
    ∀ a b, S a b ↔ R b a := by
  intro a b
  let T : Rel α := fun y z => y = a ∧ z = a
  let U : Rel α := fun x z => x = b ∧ z = a
  have hTU := h T U
  have hLeft : (∀ x z, ¬ (comp R T x z ∧ U x z)) ↔ ¬ R b a := by
    constructor
    · intro hd hr
      apply hd b a
      exact ⟨⟨a, hr, rfl, rfl⟩, rfl, rfl⟩
    · intro hnr x z hboth
      rcases hboth with ⟨hc, hxb, hza⟩
      rcases hc with ⟨y, hr, hya, _⟩
      subst hxb
      subst hza
      subst hya
      exact hnr hr
  have hRight : (∀ y z, ¬ (comp S U y z ∧ T y z)) ↔ ¬ S a b := by
    constructor
    · intro hd hs
      apply hd a a
      exact ⟨⟨b, hs, rfl, rfl⟩, rfl, rfl⟩
    · intro hns y z hboth
      rcases hboth with ⟨hc, hya, hza⟩
      rcases hc with ⟨x, hs, hxb, _⟩
      subst hya
      subst hza
      subst hxb
      exact hns hs
  constructor
  · intro hs
    apply Classical.not_not.mp
    intro hnr
    exact (hRight.mp (hTU.mp (hLeft.mpr hnr))) hs
  · intro hr
    apply Classical.not_not.mp
    intro hns
    exact (hLeft.mp (hTU.mpr (hRight.mpr hns))) hr

theorem offdiag_iff_band_id_bot {α : Type} (P : Rel α) :
    (∀ x z, P x z → x ≠ z) ↔ band P (IdRel α) = bot (IdRel α) := by
  constructor
  · intro h
    apply relExt
    intro x z
    constructor
    · intro hb
      rcases (band_iff P (IdRel α) x z).mp hb with ⟨hp, hid⟩
      exact absurd hid (h x z hp)
    · intro hb
      exact False.elim ((bot_iff (IdRel α) x z).mp hb)
  · intro h x z hp heq
    have hb : band P (IdRel α) x z := (band_iff P (IdRel α) x z).mpr ⟨hp, heq⟩
    have heqP : band P (IdRel α) x z = bot (IdRel α) x z := congrFun (congrFun h x) z
    exact (bot_iff (IdRel α) x z).mp (Eq.mp heqP hb)

theorem conv_preserved {α β : Type} (J : Rel α → Rel β)
    (hN : PreservesNor J)
    (hC : ∀ R S, J (comp R S) = comp (J R) (J S))
    (hI : J (IdRel α) = IdRel β) (R : Rel α) :
    J (conv R) = conv (J R) := by
  let S : Rel α := conv R
  have hchar := (conv_eq_iff R S).mp (fun x y => Iff.rfl)
  have e1 : band (comp R (neg S)) (IdRel α) = bot (IdRel α) :=
    (offdiag_iff_band_id_bot _).mp hchar.1
  have e2 : band (comp S (neg R)) (IdRel α) = bot (IdRel α) :=
    (offdiag_iff_band_id_bot _).mp hchar.2
  have transport (P : Rel α) (e : band P (IdRel α) = bot (IdRel α)) :
      band (J P) (IdRel β) = bot (IdRel β) := by
    have hJ := congrArg J e
    rw [hN.map_band P (IdRel α), hN.map_bot (IdRel α), hI] at hJ
    exact hJ
  have je1 : band (comp (J R) (neg (J S))) (IdRel β) = bot (IdRel β) := by
    have hJP : J (comp R (neg S)) = comp (J R) (neg (J S)) := by
      rw [hC R (neg S), hN.map_neg S]
    rw [← hJP]
    exact transport (comp R (neg S)) e1
  have je2 : band (comp (J S) (neg (J R))) (IdRel β) = bot (IdRel β) := by
    have hJP : J (comp S (neg R)) = comp (J S) (neg (J R)) := by
      rw [hC S (neg R), hN.map_neg R]
    rw [← hJP]
    exact transport (comp S (neg R)) e2
  apply relExt
  intro x y
  exact ((conv_eq_iff (J R) (J S)).mpr
    ⟨(offdiag_iff_band_id_bot _).mpr je1, (offdiag_iff_band_id_bot _).mpr je2⟩) x y

theorem delta_subset_id {α : Type} (a : α) : ∀ x y, delta a x y → IdRel α x y := by
  intro x y h
  exact h.1.trans h.2.symm

theorem delta_rect {α : Type} (a : α) :
    comp (comp (delta a) univ) (delta a) = delta a := by
  apply relExt
  intro x y
  constructor
  · intro h
    rcases h with ⟨q, hcomp, hdq⟩
    rcases hdq with ⟨_hq, hy⟩
    rcases hcomp with ⟨p, hdp, _hu⟩
    rcases hdp with ⟨hx, _hp⟩
    exact ⟨hx, hy⟩
  · intro h
    rcases h with ⟨hx, hy⟩
    exact ⟨a, ⟨a, ⟨⟨hx, rfl⟩, trivial⟩⟩, ⟨rfl, hy⟩⟩

theorem corner_eval {α : Type} (E : Rel α) (a b x y : α) :
    comp (comp (delta a) E) (delta b) x y ↔ x = a ∧ y = b ∧ E a b := by
  constructor
  · intro h
    rcases h with ⟨q, hcomp, hdq⟩
    rcases hdq with ⟨hq, hy⟩
    rcases hcomp with ⟨p, hdp, hep⟩
    rcases hdp with ⟨hx, hp⟩
    subst hp
    subst hq
    exact ⟨hx, hy, hep⟩
  · intro h
    rcases h with ⟨hx, hy, he⟩
    exact ⟨b, ⟨a, ⟨⟨hx, rfl⟩, he⟩⟩, ⟨rfl, hy⟩⟩

theorem point_as_corners {α : Type} (a b : α) :
    comp (comp (delta a) univ) (delta b) = point a b := by
  apply relExt
  intro x y
  constructor
  · intro h
    rcases h with ⟨q, hcomp, hdq⟩
    rcases hdq with ⟨hq, hy⟩
    rcases hcomp with ⟨p, hdp, _hu⟩
    rcases hdp with ⟨hx, hp⟩
    subst hp
    subst hq
    exact ⟨hx, hy⟩
  · intro h
    rcases h with ⟨hx, hy⟩
    exact ⟨b, ⟨a, ⟨⟨hx, rfl⟩, trivial⟩⟩, ⟨rfl, hy⟩⟩

theorem univ_eq_top_id {α : Type} : (univ : Rel α) = top (IdRel α) := by
  apply relExt
  intro x y
  constructor
  · intro _
    exact (top_iff (IdRel α) x y).mpr trivial
  · intro _
    trivial

theorem map_univ {α β : Type} {J : Rel α → Rel β}
    (hN : PreservesNor J) (hI : J (IdRel α) = IdRel β) :
    J (univ : Rel α) = (univ : Rel β) := by
  calc
    J univ = J (top (IdRel α)) := by rw [univ_eq_top_id]
    _ = top (J (IdRel α)) := hN.map_top (IdRel α)
    _ = top (IdRel β) := by rw [hI]
    _ = univ := univ_eq_top_id.symm

theorem singleton_diag_of_rect {α : Type} (D : Rel α)
    (hSub : ∀ x y, D x y → x = y)
    (hRect : comp (comp D univ) D = D)
    (hNe : ∃ a, D a a) : ∃ a, D = delta a := by
  rcases hNe with ⟨a, ha⟩
  refine ⟨a, relExt ?_⟩
  intro x y
  constructor
  · intro hxy
    have hxyeq : x = y := hSub x y hxy
    have hxx : D x x := by
      cases hxyeq
      exact hxy
    have hcomp : comp (comp D univ) D a x := ⟨x, ⟨a, ha, trivial⟩, hxx⟩
    have hDx : D a x := Eq.mp (congrFun (congrFun hRect a) x) hcomp
    have hax : a = x := hSub a x hDx
    exact ⟨hax.symm, hxyeq.symm.trans hax.symm⟩
  · intro h
    rcases h with ⟨hx, hy⟩
    subst hx
    subst hy
    exact ha

theorem delta_ne_bot {α : Type} (a : α) : delta a ≠ bot (IdRel α) := by
  intro h
  have heq : delta a a a = bot (IdRel α) a a := congrFun (congrFun h a) a
  exact (bot_iff (IdRel α) a a).mp (Eq.mp heq ⟨rfl, rfl⟩)

theorem image_of_delta_is_delta {α β : Type} (J : Rel α → Rel β)
    (hN : PreservesNor J)
    (hC : ∀ R S, J (comp R S) = comp (J R) (J S))
    (hI : J (IdRel α) = IdRel β) (a : α)
    (hNe : ∃ x y, J (delta a) x y) : ∃ b, J (delta a) = delta b := by
  apply singleton_diag_of_rect
  · intro x y hxy
    have hsub := hN.map_subset (delta a) (IdRel α) (delta_subset_id a) x y hxy
    rw [hI] at hsub
    exact hsub
  · have hrect := congrArg J (delta_rect a)
    rw [hC (comp (delta a) univ) (delta a), hC (delta a) univ, map_univ hN hI] at hrect
    exact hrect
  · rcases hNe with ⟨x, y, hxy⟩
    have hxyeq : x = y := by
      have hsub := hN.map_subset (delta a) (IdRel α) (delta_subset_id a) x y hxy
      rw [hI] at hsub
      exact hsub
    cases hxyeq
    exact ⟨x, hxy⟩

theorem injective_image_of_delta_is_delta {α β : Type} (J : Rel α → Rel β)
    (hN : PreservesNor J)
    (hC : ∀ R S, J (comp R S) = comp (J R) (J S))
    (hI : J (IdRel α) = IdRel β)
    (hInj : ∀ R S, J R = J S → R = S) (a : α) : ∃ b, J (delta a) = delta b := by
  have hNe : ∃ x y, J (delta a) x y := by
    apply Classical.byContradiction
    intro hempty
    have hbot : J (delta a) = bot (IdRel β) := by
      apply relExt
      intro x y
      constructor
      · intro hxy
        exact False.elim (hempty ⟨x, y, hxy⟩)
      · intro hb
        exact False.elim ((bot_iff (IdRel β) x y).mp hb)
    have hsame : J (delta a) = J (bot (IdRel α)) := by
      rw [hbot, hN.map_bot (IdRel α), hI]
    exact delta_ne_bot a (hInj (delta a) (bot (IdRel α)) hsame)
  exact image_of_delta_is_delta J hN hC hI a hNe

noncomputable def inducedPoint {α β : Type} (J : Rel α → Rel β)
    (h : ∀ a, ∃ b, J (delta a) = delta b) (a : α) : β :=
  Classical.choose (h a)

theorem inducedPoint_spec {α β : Type} (J : Rel α → Rel β)
    (h : ∀ a, ∃ b, J (delta a) = delta b) (a : α) :
    J (delta a) = delta (inducedPoint J h a) :=
  Classical.choose_spec (h a)

theorem delta_inj {α : Type} {a b : α} (h : delta a = delta b) : a = b := by
  have heq : delta a a a = delta b a a := congrFun (congrFun h a) a
  exact (Eq.mp heq ⟨rfl, rfl⟩).1

theorem fo_membership {α β : Type} (J : Rel α → Rel β)
    (hN : PreservesNor J)
    (hC : ∀ R S, J (comp R S) = comp (J R) (J S))
    (hI : J (IdRel α) = IdRel β)
    (j : α → β) (hDelta : ∀ a, J (delta a) = delta (j a))
    (E : Rel α) (a b : α) : E a b ↔ J E (j a) (j b) := by
  let C : Rel α := comp (comp (delta a) E) (delta b)
  have hCJ : J C = comp (comp (delta (j a)) (J E)) (delta (j b)) := by
    unfold C
    rw [hC (comp (delta a) E) (delta b), hC (delta a) E, hDelta a, hDelta b]
  have hPoint : J (point a b) = point (j a) (j b) := by
    calc
      J (point a b) = J (comp (comp (delta a) univ) (delta b)) := by
        rw [← point_as_corners a b]
      _ = comp (comp (J (delta a)) (J univ)) (J (delta b)) := by
        rw [hC (comp (delta a) univ) (delta b), hC (delta a) univ]
      _ = comp (comp (delta (j a)) univ) (delta (j b)) := by
        rw [hDelta a, hDelta b, map_univ hN hI]
      _ = point (j a) (j b) := point_as_corners (j a) (j b)
  constructor
  · intro he
    have hCpt : C = point a b := by
      apply relExt
      intro x y
      constructor
      · intro hc
        rcases (corner_eval E a b x y).mp hc with ⟨hx, hy, _⟩
        exact ⟨hx, hy⟩
      · intro hp
        rcases hp with ⟨hx, hy⟩
        exact (corner_eval E a b x y).mpr ⟨hx, hy, he⟩
    have hJpt : J C = point (j a) (j b) := by rw [hCpt, hPoint]
    have hAt : J C (j a) (j b) := by rw [hJpt]; exact ⟨rfl, rfl⟩
    rw [hCJ] at hAt
    exact ((corner_eval (J E) (j a) (j b) (j a) (j b)).mp hAt).2.2
  · intro hJE
    apply Classical.byContradiction
    intro hn
    have hCbot : C = bot (IdRel α) := by
      apply relExt
      intro x y
      constructor
      · intro hc
        rcases (corner_eval E a b x y).mp hc with ⟨_, _, he⟩
        exact absurd he hn
      · intro hb
        exact False.elim ((bot_iff (IdRel α) x y).mp hb)
    have hJbot : J C = bot (IdRel β) := by rw [hCbot, hN.map_bot (IdRel α), hI]
    have hAt : comp (comp (delta (j a)) (J E)) (delta (j b)) (j a) (j b) :=
      (corner_eval (J E) (j a) (j b) (j a) (j b)).mpr ⟨rfl, rfl, hJE⟩
    have hFalse : bot (IdRel β) (j a) (j b) := by
      rw [← hJbot, hCJ]
      exact hAt
    exact (bot_iff (IdRel β) (j a) (j b)).mp hFalse

theorem induced_point_preserves_membership {α β : Type} (J : Rel α → Rel β)
    (hN : PreservesNor J)
    (hC : ∀ R S, J (comp R S) = comp (J R) (J S))
    (hI : J (IdRel α) = IdRel β)
    (h : ∀ a, ∃ b, J (delta a) = delta b)
    (E : Rel α) (a b : α) :
    E a b ↔ J E (inducedPoint J h a) (inducedPoint J h b) :=
  fo_membership J hN hC hI (inducedPoint J h) (inducedPoint_spec J h) E a b

theorem fixed_edge_preserves_membership {α : Type} (J : Rel α → Rel α)
    (hN : PreservesNor J)
    (hC : ∀ R S, J (comp R S) = comp (J R) (J S))
    (hI : J (IdRel α) = IdRel α)
    (j : α → α) (hDelta : ∀ a, J (delta a) = delta (j a))
    (E : Rel α) (hE : J E = E) (a b : α) : E a b ↔ E (j a) (j b) := by
  have hmem := fo_membership J hN hC hI j hDelta E a b
  rw [hE] at hmem
  exact hmem

inductive SpanTerm
  | ofE
  | ofET
  | binor : SpanTerm → SpanTerm → SpanTerm
  | bicomp : SpanTerm → SpanTerm → SpanTerm

def evalSpan {α : Type} (E : Rel α) : SpanTerm → Rel α
  | .ofE => E
  | .ofET => conv E
  | .binor t u => nor (evalSpan E t) (evalSpan E u)
  | .bicomp t u => comp (evalSpan E t) (evalSpan E u)

def IsTwin {α : Type} (E : Rel α) (u v : α) : Prop :=
  u ≠ v ∧ (∀ z, E u z ↔ E v z) ∧ (∀ z, E z u ↔ E z v)

theorem twin_invariant {α : Type} {E : Rel α} {u v : α} (h : IsTwin E u v) (t : SpanTerm) :
    ∀ z, (evalSpan E t u z ↔ evalSpan E t v z) ∧ (evalSpan E t z u ↔ evalSpan E t z v) := by
  induction t with
  | ofE =>
    intro z
    exact ⟨h.2.1 z, h.2.2 z⟩
  | ofET =>
    intro z
    exact ⟨h.2.2 z, h.2.1 z⟩
  | binor t1 t2 ih1 ih2 =>
    intro z
    constructor
    · have h1 := (ih1 z).1
      have h2 := (ih2 z).1
      constructor
      · intro hn hor
        rcases hor with ht | hs
        · exact hn (Or.inl (h1.mpr ht))
        · exact hn (Or.inr (h2.mpr hs))
      · intro hn hor
        rcases hor with ht | hs
        · exact hn (Or.inl (h1.mp ht))
        · exact hn (Or.inr (h2.mp hs))
    · have h1 := (ih1 z).2
      have h2 := (ih2 z).2
      constructor
      · intro hn hor
        rcases hor with ht | hs
        · exact hn (Or.inl (h1.mpr ht))
        · exact hn (Or.inr (h2.mpr hs))
      · intro hn hor
        rcases hor with ht | hs
        · exact hn (Or.inl (h1.mp ht))
        · exact hn (Or.inr (h2.mp hs))
  | bicomp t1 t2 ih1 ih2 =>
    intro z
    constructor
    · constructor
      · intro hex
        rcases hex with ⟨y, hty, hsy⟩
        exact ⟨y, (ih1 y).1.mp hty, hsy⟩
      · intro hex
        rcases hex with ⟨y, hty, hsy⟩
        exact ⟨y, (ih1 y).1.mpr hty, hsy⟩
    · constructor
      · intro hex
        rcases hex with ⟨y, hty, hsy⟩
        exact ⟨y, hty, (ih2 y).2.mp hsy⟩
      · intro hex
        rcases hex with ⟨y, hty, hsy⟩
        exact ⟨y, hty, (ih2 y).2.mpr hsy⟩

theorem twin_blocks_id {α : Type} {E : Rel α} {u v : α}
    (h : IsTwin E u v) (t : SpanTerm) : evalSpan E t ≠ IdRel α := by
  intro heq
  have hiff := (twin_invariant h t u).1
  have hLu : evalSpan E t u u := by
    rw [heq]
    rfl
  have hv : v = u := by
    have hRv : evalSpan E t v u := hiff.mp hLu
    rw [heq] at hRv
    exact hRv
  exact h.1 hv.symm

theorem twin_free_necessary {α : Type} (E : Rel α) (u v : α)
    (hId : ∃ t, evalSpan E t = IdRel α) : ¬ IsTwin E u v := by
  intro h
  rcases hId with ⟨t, ht⟩
  exact twin_blocks_id h t ht

abbrev FinRel (n : Nat) := Fin n → Fin n → Bool

def bnor {n : Nat} (R S : FinRel n) : FinRel n :=
  fun x y => !(R x y || S x y)

def natAnyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p k || natAnyBelow k p

def finLift {n : Nat} (p : Fin n → Bool) (i : Nat) : Bool :=
  if h : i < n then p ⟨i, h⟩ else false

def finAny {n : Nat} (p : Fin n → Bool) : Bool :=
  natAnyBelow n (finLift p)

def bcomp {n : Nat} (R S : FinRel n) : FinRel n :=
  fun x z => finAny (fun y => R x y && S y z)

def bconv {n : Nat} (R : FinRel n) : FinRel n :=
  fun x y => R y x

def bId {n : Nat} : FinRel n :=
  fun x y => decide (x = y)

def evalFin {n : Nat} (E : FinRel n) : SpanTerm → FinRel n
  | .ofE => E
  | .ofET => bconv E
  | .binor t u => bnor (evalFin E t) (evalFin E u)
  | .bicomp t u => bcomp (evalFin E t) (evalFin E u)

def FinTwin {n : Nat} (E : FinRel n) (u v : Fin n) : Prop :=
  u ≠ v ∧ (∀ z, E u z = E v z) ∧ (∀ z, E z u = E z v)

theorem natAnyBelow_congr (n : Nat) {p q : Nat → Bool} (h : ∀ i, p i = q i) :
    natAnyBelow n p = natAnyBelow n q := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc
      natAnyBelow (k + 1) p = (p k || natAnyBelow k p) := rfl
      _ = (q k || natAnyBelow k q) := by rw [h k, ih]
      _ = natAnyBelow (k + 1) q := rfl

theorem finLift_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) (i : Nat) :
    finLift p i = finLift q i := by
  unfold finLift
  by_cases hi : i < n
  · rw [dite_eq_left hi, dite_eq_left hi]
    exact h ⟨i, hi⟩
  · rw [dite_eq_right hi, dite_eq_right hi]

theorem finAny_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    finAny p = finAny q := by
  unfold finAny
  exact natAnyBelow_congr n (fun i => finLift_congr h i)

theorem fin_twin_invariant {n : Nat} {E : FinRel n} {u v : Fin n}
    (h : FinTwin E u v) (t : SpanTerm) :
    (∀ z, evalFin E t u z = evalFin E t v z) ∧
      (∀ z, evalFin E t z u = evalFin E t z v) := by
  induction t with
  | ofE =>
    exact ⟨h.2.1, h.2.2⟩
  | ofET =>
    exact ⟨h.2.2, h.2.1⟩
  | binor t1 t2 ih1 ih2 =>
    refine ⟨?_, ?_⟩
    · intro z
      show bnor (evalFin E t1) (evalFin E t2) u z = bnor (evalFin E t1) (evalFin E t2) v z
      unfold bnor
      rw [ih1.1 z, ih2.1 z]
    · intro z
      show bnor (evalFin E t1) (evalFin E t2) z u = bnor (evalFin E t1) (evalFin E t2) z v
      unfold bnor
      rw [ih1.2 z, ih2.2 z]
  | bicomp t1 t2 ih1 ih2 =>
    refine ⟨?_, ?_⟩
    · intro z
      show bcomp (evalFin E t1) (evalFin E t2) u z = bcomp (evalFin E t1) (evalFin E t2) v z
      unfold bcomp
      apply finAny_congr
      intro y
      rw [ih1.1 y]
    · intro z
      show bcomp (evalFin E t1) (evalFin E t2) z u = bcomp (evalFin E t1) (evalFin E t2) z v
      unfold bcomp
      apply finAny_congr
      intro y
      rw [ih2.2 y]

theorem fin_twin_blocks_id {n : Nat} {E : FinRel n} {u v : Fin n}
    (h : FinTwin E u v) (t : SpanTerm) : evalFin E t ≠ bId := by
  intro heq
  have hrow := (fin_twin_invariant h t).1 u
  rw [heq] at hrow
  have htrue : bId u u = true := by
    unfold bId
    exact (decide_eq_true_iff).mpr rfl
  have hfalse : bId v u = false := by
    unfold bId
    exact (decide_eq_false_iff_not).mpr (fun hv => h.1 hv.symm)
  have htf : true = false := htrue.symm.trans (hrow.trans hfalse)
  exact absurd htf (by decide : true ≠ false)

theorem fin_twin_free_necessary {n : Nat} (E : FinRel n) (u v : Fin n)
    (hId : ∃ t, evalFin E t = bId) : ¬ FinTwin E u v := by
  intro h
  rcases hId with ⟨t, ht⟩
  exact fin_twin_blocks_id h t ht

def quad2 (A B C x y : Int) : Int :=
  A * x * x + 2 * B * x * y + C * y * y

def disc2 (A B C : Int) : Int :=
  A * C - B * B

def quad3 (a b c d e f x y z : Int) : Int :=
  a * x * x + b * y * y + c * z * z + 2 * d * x * y + 2 * e * x * z + 2 * f * y * z

def det3 (a b c d e f : Int) : Int :=
  a * b * c + 2 * d * e * f - a * f * f - b * e * e - c * d * d

theorem mul_self_nonneg (t : Int) : 0 ≤ t * t := by
  have h : 0 ≤ t ^ 2 := Int.sq_nonneg t
  rwa [Int.pow_succ, Int.pow_one] at h

theorem mul_self_pos {t : Int} (ht : t ≠ 0) : 0 < t * t := by
  rcases Int.lt_trichotomy t 0 with h | h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact absurd h ht
  · exact Int.mul_pos h h

theorem schur2_congruence (A B C x y : Int) :
    A * quad2 A B C x y =
      (A * x + B * y) * (A * x + B * y) + disc2 A B C * (y * y) := by
  unfold quad2 disc2
  grind

theorem quad2_at_axis (A B C : Int) : quad2 A B C 1 0 = A := by
  unfold quad2
  grind

theorem quad2_at_schur_vector (A B C : Int) :
    quad2 A B C (-B) A = A * disc2 A B C := by
  unfold quad2 disc2
  grind

theorem quad2_pos_of_sylvester {A B C : Int} (hA : 0 < A) (hD : 0 < disc2 A B C)
    {x y : Int} (hne : x ≠ 0 ∨ y ≠ 0) : 0 < quad2 A B C x y := by
  by_cases hy0 : y = 0
  · have hx : x ≠ 0 := by
      rcases hne with hx | hy
      · exact hx
      · exact absurd hy0 hy
    have hQ : quad2 A B C x 0 = A * (x * x) := by
      unfold quad2
      grind
    rw [hy0, hQ]
    exact Int.mul_pos hA (mul_self_pos hx)
  · have hsum : 0 < (A * x + B * y) * (A * x + B * y) + disc2 A B C * (y * y) :=
      Int.add_pos_of_nonneg_of_pos (mul_self_nonneg _) (Int.mul_pos hD (mul_self_pos hy0))
    rw [← schur2_congruence A B C x y] at hsum
    exact Int.pos_of_mul_pos_right hsum hA

theorem sylvester_of_quad2_pos {A B C : Int}
    (h : ∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < quad2 A B C x y) :
    0 < A ∧ 0 < disc2 A B C := by
  have hone : (1 : Int) ≠ 0 := by decide
  have hA : 0 < A := by
    rw [← quad2_at_axis A B C]
    exact h 1 0 (Or.inl hone)
  have hvec : (-B) ≠ 0 ∨ A ≠ 0 := Or.inr (Int.ne_of_gt hA)
  have hmul : 0 < A * disc2 A B C := by
    rw [← quad2_at_schur_vector A B C]
    exact h (-B) A hvec
  exact ⟨hA, Int.pos_of_mul_pos_right hmul hA⟩

theorem quad2_strict_coercive_iff (A B C : Int) :
    (0 < A ∧ 0 < disc2 A B C) ↔
      (∀ x y : Int, x ≠ 0 ∨ y ≠ 0 → 0 < quad2 A B C x y) := by
  constructor
  · intro h x y hne
    exact quad2_pos_of_sylvester h.1 h.2 hne
  · intro h
    exact sylvester_of_quad2_pos h

theorem schur3_reduce (a b c d e f x y z : Int) :
    a * quad3 a b c d e f x y z =
      (a * x + d * y + e * z) * (a * x + d * y + e * z) +
        quad2 (a * b - d * d) (a * f - d * e) (a * c - e * e) y z := by
  unfold quad3 quad2
  grind

theorem schur_disc_factor (a b c d e f : Int) :
    disc2 (a * b - d * d) (a * f - d * e) (a * c - e * e) = a * det3 a b c d e f := by
  unfold disc2 det3
  grind

theorem quad3_at_axis (a b c d e f : Int) : quad3 a b c d e f 1 0 0 = a := by
  unfold quad3
  grind

theorem quad3_at_pivot (a b c d e f : Int) :
    quad3 a b c d e f (-d) a 0 = a * (a * b - d * d) := by
  unfold quad3
  grind

theorem schur3_linear_vanishes (a b d e f : Int) :
    a * (d * f - b * e) + d * (d * e - a * f) + e * (a * b - d * d) = 0 := by
  grind

theorem schur3_second_vanishes (a b d e f : Int) :
    (a * b - d * d) * (d * e - a * f) + (a * f - d * e) * (a * b - d * d) = 0 := by
  grind

theorem quad3_on_cofactor (a b c d e f : Int) (ha : a ≠ 0) (hp : a * b - d * d ≠ 0) :
    quad3 a b c d e f (d * f - b * e) (d * e - a * f) (a * b - d * d) =
      (a * b - d * d) * det3 a b c d e f := by
  let x : Int := d * f - b * e
  let y : Int := d * e - a * f
  let z : Int := a * b - d * d
  let P : Int := a * b - d * d
  let R : Int := a * f - d * e
  let Q : Int := quad3 a b c d e f x y z
  have hz : z = P := rfl
  have hL : a * x + d * y + e * z = 0 :=
    schur3_linear_vanishes a b d e f
  have hM : P * y + R * z = 0 :=
    schur3_second_vanishes a b d e f
  have hRed := schur3_reduce a b c d e f x y z
  have hAQ : a * Q = quad2 P R (a * c - e * e) y z := by
    have hL0 : (a * x + d * y + e * z) * (a * x + d * y + e * z) = 0 := by
      rw [hL, Int.zero_mul]
    rw [show Q = quad3 a b c d e f x y z from rfl, hRed, hL0, Int.zero_add]
  have h2 := schur2_congruence P R (a * c - e * e) y z
  have hM0 : (P * y + R * z) * (P * y + R * z) = 0 := by
    rw [hM, Int.zero_mul]
  have hPQ2 : P * quad2 P R (a * c - e * e) y z =
      disc2 P R (a * c - e * e) * (z * z) := by
    rw [h2, hM0, Int.zero_add]
  have hdisc : disc2 P R (a * c - e * e) = a * det3 a b c d e f :=
    schur_disc_factor a b c d e f
  have hstep : P * (a * Q) = (a * det3 a b c d e f) * (z * z) := by
    calc
      P * (a * Q) = P * quad2 P R (a * c - e * e) y z := by rw [hAQ]
      _ = disc2 P R (a * c - e * e) * (z * z) := hPQ2
      _ = (a * det3 a b c d e f) * (z * z) := by rw [hdisc]
  have hassoc : P * (a * Q) = a * (P * Q) := by
    grind
  rw [hassoc] at hstep
  have hcancelA : P * Q = det3 a b c d e f * (z * z) := by
    have hrew : a * (P * Q) = a * (det3 a b c d e f * (z * z)) := by
      calc
        a * (P * Q) = (a * det3 a b c d e f) * (z * z) := hstep
        _ = a * (det3 a b c d e f * (z * z)) := by grind
    exact Int.eq_of_mul_eq_mul_left ha hrew
  rw [hz] at hcancelA
  have haligned : P * Q = P * (det3 a b c d e f * P) := by
    calc
      P * Q = det3 a b c d e f * (P * P) := hcancelA
      _ = (det3 a b c d e f * P) * P := by grind
      _ = P * (det3 a b c d e f * P) := by grind
  have hQ : Q = det3 a b c d e f * P := Int.eq_of_mul_eq_mul_left hp haligned
  calc
    Q = det3 a b c d e f * P := hQ
    _ = P * det3 a b c d e f := by grind

theorem quad3_pos_of_sylvester {a b c d e f : Int}
    (ha : 0 < a) (hp : 0 < a * b - d * d) (hd : 0 < det3 a b c d e f)
    {x y z : Int} (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0 < quad3 a b c d e f x y z := by
  let P : Int := a * b - d * d
  let R : Int := a * f - d * e
  let S : Int := a * c - e * e
  have hdisc : 0 < disc2 P R S := by
    have hmul : 0 < a * det3 a b c d e f := Int.mul_pos ha hd
    rwa [← schur_disc_factor a b c d e f] at hmul
  by_cases hyz : y = 0 ∧ z = 0
  · rcases hyz with ⟨hy, hz⟩
    have hx : x ≠ 0 := by
      rcases hne with hx | hy0 | hz0
      · exact hx
      · exact absurd hy hy0
      · exact absurd hz hz0
    have hQ : quad3 a b c d e f x 0 0 = a * (x * x) := by
      unfold quad3
      grind
    rw [hy, hz, hQ]
    exact Int.mul_pos ha (mul_self_pos hx)
  · have hyzOr : y ≠ 0 ∨ z ≠ 0 := by
      by_cases hy : y = 0
      · exact Or.inr (fun hz => hyz ⟨hy, hz⟩)
      · exact Or.inl hy
    have hQs : 0 < quad2 P R S y z := quad2_pos_of_sylvester hp hdisc hyzOr
    have hsum : 0 < (a * x + d * y + e * z) * (a * x + d * y + e * z) + quad2 P R S y z :=
      Int.add_pos_of_nonneg_of_pos (mul_self_nonneg _) hQs
    have hred := schur3_reduce a b c d e f x y z
    rw [← hred] at hsum
    exact Int.pos_of_mul_pos_right hsum ha

theorem sylvester_of_quad3_pos {a b c d e f : Int}
    (h : ∀ x y z, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < quad3 a b c d e f x y z) :
    0 < a ∧ 0 < a * b - d * d ∧ 0 < det3 a b c d e f := by
  have hone : (1 : Int) ≠ 0 := by decide
  have ha : 0 < a := by
    rw [← quad3_at_axis a b c d e f]
    exact h 1 0 0 (Or.inl hone)
  have hpMul : 0 < a * (a * b - d * d) := by
    rw [← quad3_at_pivot a b c d e f]
    exact h (-d) a 0 (Or.inr (Or.inl (Int.ne_of_gt ha)))
  have hp : 0 < a * b - d * d := Int.pos_of_mul_pos_right hpMul ha
  have hQ : 0 < quad3 a b c d e f (d * f - b * e) (d * e - a * f) (a * b - d * d) :=
    h (d * f - b * e) (d * e - a * f) (a * b - d * d)
      (Or.inr (Or.inr (Int.ne_of_gt hp)))
  have hval := quad3_on_cofactor a b c d e f (Int.ne_of_gt ha) (Int.ne_of_gt hp)
  have hmul : 0 < (a * b - d * d) * det3 a b c d e f := by
    rw [← hval]
    exact hQ
  exact ⟨ha, hp, Int.pos_of_mul_pos_right hmul hp⟩

/-- Generic 3×3 symmetric integer form: strict positivity is equivalent to positive leading principal minors. -/
theorem quad3_coercive_iff (a b c d e f : Int) :
    (0 < a ∧ 0 < a * b - d * d ∧ 0 < det3 a b c d e f) ↔
      (∀ x y z : Int, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < quad3 a b c d e f x y z) := by
  constructor
  · intro h x y z hne
    exact quad3_pos_of_sylvester h.1 h.2.1 h.2.2 hne
  · intro h
    exact sylvester_of_quad3_pos h

end RelAlgRigidityAndSchur
