import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OAI

universe u

noncomputable section

namespace MetricEntropyDuality

open Filter Topology
open scoped BigOperators Pointwise

abbrev RealSpace (ι : Type u) := ι → ℝ

def pairing {ι : Type u} [Fintype ι] (x y : RealSpace ι) : ℝ :=
  ∑ i, x i * y i

def cube (ι : Type u) : Set (RealSpace ι) :=
  {x | ∀ i, |x i| ≤ 1}

def polar {ι : Type u} [Fintype ι] (K : Set (RealSpace ι)) : Set (RealSpace ι) :=
  {y | ∀ x ∈ K, pairing x y ≤ 1}

def Covers {ι : Type u} {M : ℕ} (A B : Set (RealSpace ι))
    (centers : Fin M → RealSpace ι) : Prop :=
  ∀ x ∈ A, ∃ j, x - centers j ∈ B

def Coverable {ι : Type u} (A B : Set (RealSpace ι)) : Prop :=
  ∃ M : ℕ, ∃ centers : Fin M → RealSpace ι, Covers A B centers

def coveringNumber {ι : Type u} (A B : Set (RealSpace ι)) : ℕ :=
  sInf {M : ℕ | ∃ centers : Fin M → RealSpace ι, Covers A B centers}

structure IsSymmetricConvexBody {ι : Type u} [Fintype ι]
    (K : Set (RealSpace ι)) : Prop where
  isCompact : IsCompact K
  convex : Convex ℝ K
  symmetric : ∀ x, x ∈ K ↔ -x ∈ K
  interior_nonempty : (interior K).Nonempty

-- uncompiled_source
-- The challenge definitions above are from upstream ComparatorChallenges.
-- All finite dimensions used in the construction are chosen before the covers.

open Finset

private lemma cover_pos {ι : Type} {U V : Set (RealSpace ι)}
    (hc : Coverable U V) (hz : (0 : RealSpace ι) ∈ U) :
    0 < coveringNumber U V := by
  let S := {m : ℕ | ∃ c : Fin m → RealSpace ι, Covers U V c}
  have hs : S.Nonempty := hc
  obtain ⟨c, h⟩ := Nat.sInf_mem hs
  obtain ⟨j, _⟩ := h 0 hz
  exact lt_of_le_of_lt (Nat.zero_le j.val) j.isLt

private lemma net {ι : Type} [Fintype ι] {K : Set (RealSpace ι)}
    (hk : IsCompact K) {e : ℝ} (he : 0 < e) :
    ∃ m : ℕ, ∃ c : Fin m → RealSpace ι, ∀ x ∈ K, ∃ j, ‖x - c j‖ ≤ e := by
  obtain ⟨t, _, ht, hs⟩ := finite_cover_balls_of_compact hk he
  letI := ht.fintype
  let f := Fintype.equivFin t
  refine ⟨_, fun j => (f.symm j).val, ?_⟩
  intro x hx
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨hzt, h⟩ := Set.mem_iUnion.mp hz
  refine ⟨f ⟨z, hzt⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply, dist_eq_norm] using
    (Metric.mem_ball.mp h).le

private abbrev Mass (n : ℕ) := ↥(polar (cube (Fin n)))

private lemma unit_mass {n : ℕ} (w : Mass n) : ∑ j, |w.val j| ≤ 1 := by
  let x := fun j => if 0 ≤ w.val j then (1 : ℝ) else -1
  have hx : x ∈ cube (Fin n) := by
    intro j
    unfold x
    split <;> simp
  refine le_trans (le_of_eq ?_) (w.property x hx)
  unfold pairing
  apply sum_congr rfl
  intro j _
  unfold x
  split
  · rename_i h
    simp [abs_of_nonneg h]
  · rename_i h
    simp [abs_of_neg (lt_of_not_ge h)]

private lemma pairing_diff {n : ℕ} (x : RealSpace (Fin n)) (a : ℝ) (w z : Mass n) :
    pairing x (a • (w.val - z.val)) = a * (pairing x w.val - pairing x z.val) := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

private lemma pair_le {n : ℕ} (x : RealSpace (Fin n)) (w : Mass n) :
    |pairing x w.val| ≤ ‖x‖ := by
  calc
    _ ≤ ∑ j, |x j * w.val j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖x‖ * |w.val j| := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using norm_le_pi_norm x j) (abs_nonneg _)
    _ ≤ ‖x‖ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (norm_nonneg x) (unit_mass w)

/- Intersect a closed ball with the constraints imposed by code collisions.
This avoids transporting a convex hull or selecting a decoder point in its range. -/
set_option maxHeartbeats 1000000 in
private lemma body_of_code {n : ℕ} {X C : Type} [Fintype X] [Fintype C]
    {a : ℝ} (ha : 1 ≤ a) (R : X → RealSpace (Fin n)) (code : Mass n → C)
    (hb : ∀ x, ‖R x‖ ≤ 3)
    (hs : ∀ x y, x ≠ y → ∃ j, R x j - R y j = 3)
    (he : ∀ w z, code w = code z → ∀ x,
      |a * (pairing (R x) w.val - pairing (R x) z.val)| ≤ 1) :
    ∃ K : Set (RealSpace (Fin n)), IsSymmetricConvexBody K ∧
      Coverable K (cube (Fin n)) ∧
      Coverable (polar (cube (Fin n))) (a⁻¹ • polar K) ∧
      Fintype.card X ≤ coveringNumber K (cube (Fin n)) ∧
      coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K) ≤ Fintype.card C := by
  classical
  have ha0 : 0 < a := by linarith
  let D := fun w z : Mass n => a • (w.val - z.val)
  let K := Metric.closedBall (0 : RealSpace (Fin n)) 3 ∩
    ⋂ w : Mass n, ⋂ z : Mass n, ⋂ _ : code w = code z,
      {x | |pairing x (D w z)| ≤ 1}
  have mem (x) : x ∈ K ↔ ‖x‖ ≤ 3 ∧ ∀ w z, code w = code z → |pairing x (D w z)| ≤ 1 := by
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq,
      Metric.mem_closedBall, dist_zero_right]
  have hk : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_right ?_
    refine isClosed_iInter fun w => isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le (Continuous.abs ?_) continuous_const
    change Continuous (fun x : RealSpace (Fin n) => ∑ j, x j * D w z j)
    exact continuous_finsetSum univ fun j _ => (continuous_apply j).mul continuous_const
  have body : IsSymmetricConvexBody K := by
    refine ⟨hk, ?_, ?_, ?_⟩
    · intro x hx y hy c d hc hd hcd
      obtain ⟨hx₁, hx₂⟩ := (mem x).mp hx
      obtain ⟨hy₁, hy₂⟩ := (mem y).mp hy
      refine (mem _).mpr ⟨?_, ?_⟩
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd]
        calc
          _ ≤ c * 3 + d * 3 := add_le_add (mul_le_mul_of_nonneg_left hx₁ hc)
            (mul_le_mul_of_nonneg_left hy₁ hd)
          _ = 3 := by rw [← add_mul, hcd, one_mul]
      · intro w z h
        have e : pairing (c • x + d • y) (D w z) =
            c * pairing x (D w z) + d * pairing y (D w z) := by
          simp only [pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            sum_add_distrib, mul_sum, mul_assoc]
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
        exact (add_le_add (mul_le_of_le_one_right hc (hx₂ w z h))
          (mul_le_of_le_one_right hd (hy₂ w z h))).trans hcd.le
    · intro x
      simp only [mem, norm_neg, pairing, Pi.neg_apply, neg_mul, sum_neg_distrib, abs_neg]
    · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
      refine Metric.mem_nhds_iff.mpr ⟨(2 * a)⁻¹, by positivity, ?_⟩
      intro x hx
      have hx' : ‖x‖ < (2 * a)⁻¹ := by simpa [Metric.mem_ball] using hx
      have h2 : ‖x‖ * (2 * a) ≤ 1 := by
        calc
          _ ≤ (2 * a)⁻¹ * (2 * a) := mul_le_mul_of_nonneg_right hx'.le (by positivity)
          _ = _ := inv_mul_cancel₀ (by positivity)
      refine (mem x).mpr ⟨?_, ?_⟩
      · nlinarith only [h2, mul_le_mul_of_nonneg_left ha (norm_nonneg x)]
      intro w z _
      unfold D
      rw [pairing_diff, abs_mul, abs_of_pos ha0]
      calc
        _ ≤ a * (‖x‖ + ‖x‖) := mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (pair_le x w) (pair_le x z))) ha0.le
        _ ≤ 1 := by nlinarith
  obtain ⟨m, c, hcov⟩ := net hk zero_lt_one
  have hp : Coverable K (cube (Fin n)) := by
    refine ⟨m, c, ?_⟩
    intro x hx
    obtain ⟨j, hj⟩ := hcov x hx
    refine ⟨j, fun i => ?_⟩
    simpa using (norm_le_pi_norm (x - c j) i).trans hj
  let f := Fintype.equivFin C
  have cent (k : C) : ∃ y : RealSpace (Fin n), ∀ w, code w = k → w.val - y ∈ a⁻¹ • polar K := by
    by_cases h : ∃ z, code z = k
    · obtain ⟨z, rfl⟩ := h
      refine ⟨z.val, fun w hw => ⟨D w z, ?_, inv_smul_smul₀ ha0.ne' _⟩⟩
      intro x hx
      exact (le_abs_self _).trans (((mem x).mp hx).2 w z hw)
    · exact ⟨0, fun w hw => (h ⟨w, hw⟩).elim⟩
  choose y hy using cent
  have hdual : Covers (polar (cube (Fin n))) (a⁻¹ • polar K)
      (fun j => y (f.symm j)) := by
    intro w hw
    refine ⟨f (code ⟨w, hw⟩), ?_⟩
    simpa only [Equiv.symm_apply_apply] using hy (code ⟨w, hw⟩) ⟨w, hw⟩ rfl
  refine ⟨K, body, hp, ⟨_, _, hdual⟩, ?_, ?_⟩
  · let S := {m : ℕ | ∃ c : Fin m → RealSpace (Fin n), Covers K (cube (Fin n)) c}
    have hsne : S.Nonempty := hp
    obtain ⟨v, hv⟩ := Nat.sInf_mem hsne
    have hR (x : X) : R x ∈ K := by
      refine (mem _).mpr ⟨hb x, ?_⟩
      intro w z h
      unfold D
      rw [pairing_diff]
      exact he w z h x
    choose k hkc using fun x => hv (R x) (hR x)
    have hi : Function.Injective k := by
      intro x y hxy
      by_contra hne
      obtain ⟨j, hj⟩ := hs x y hne
      have h₁ := abs_le.mp (hkc x j)
      have h₂ := abs_le.mp (hkc y j)
      simp only [Pi.sub_apply, hxy] at h₁ h₂
      linarith
    change Fintype.card X ≤ sInf S
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective k hi
  · unfold coveringNumber
    exact Nat.sInf_le ⟨_, hdual⟩

/- A family of partitions. The construction works over the natural numbers.
At a new level we stack r arrays, record a small integer linear combination,
and append the preceding labels of every array. A collision of two different
arrays costs one free coefficient in the small integer linear combination. -/

private def Walk {X : Type} (R : X → X → Prop) : ℕ → X → X → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, R x z ∧ Walk R k z y

private lemma walk_map {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (hf : ∀ x y, R x y → S (f x) (f y)) {k : ℕ} {x y : X}
    (h : Walk R k x y) : Walk S k (f x) (f y) := by
  induction k generalizing x with
  | zero => exact congrArg f (show x = y from h)
  | succ k ih =>
    obtain ⟨z, hx, hz⟩ := h
    exact ⟨f z, hf _ _ hx, ih hz⟩

private def Link {X I Q : Type} (L : I → X → Q) (B : Finset I) (x y : X) : Prop :=
  ∃ i, i ∉ B ∧ L i x = L i y

private abbrev Form (A : Type) := (A → ℕ) →+ ℕ

private def Project {A : Type} {r m : ℕ} (u : Fin r → Fin m)
    (x : Fin r × A → ℕ) : A → ℕ :=
  ∑ l : Fin r, (u l).val • (fun t => x (l, t))

set_option maxHeartbeats 1000000 in
private lemma collision_bound {A : Type} {r m : ℕ}
    (x y : Fin r × A → ℕ) (hxy : x ≠ y)
    (B : Finset (Fin r → Fin m))
    (hb : ∀ u ∈ B, Project u x = Project u y) :
    B.card * m ≤ Fintype.card (Fin r → Fin m) := by
  classical
  obtain ⟨⟨l, t⟩, hlt⟩ := Function.ne_iff.mp hxy
  let f := fun p : ↥B × Fin m => Function.update p.1.val l p.2
  have inj : Function.Injective f := by
    rintro ⟨⟨u, hu⟩, i⟩ ⟨⟨v, hv⟩, j⟩ he
    change Function.update u l i = Function.update v l j at he
    have hij : i = j := by simpa using congrFun he l
    have ho (k : Fin r) (h : k ≠ l) : u k = v k := by
      simpa [Function.update_of_ne h] using congrFun he k
    let W := (univ : Finset (Fin r)).erase l
    have rest (z : Fin r × A → ℕ) :
        ∑ k ∈ W, (u k).val * z (k, t) = ∑ k ∈ W, (v k).val * z (k, t) := by
      apply sum_congr rfl
      intro k hk
      rw [ho k (mem_erase.mp hk).1]
    have splitSum (w : Fin r → Fin m) (z : Fin r × A → ℕ) :
        Project w z t = (∑ k ∈ W, (w k).val * z (k, t)) + (w l).val * z (l, t) := by
      simp only [Project, sum_apply, Pi.smul_apply, Nat.nsmul_eq_mul]
      exact (sum_erase_add _ _ (mem_univ l)).symm
    have eu := congrFun (hb u hu) t
    have ev := congrFun (hb v hv) t
    rw [splitSum, splitSum, rest x, rest y] at eu
    rw [splitSum, splitSum] at ev
    have e : ((u l).val : ℤ) = (v l).val := by
      have nz : (x (l,t) : ℤ) - y (l,t) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hlt)
      have eq : ((u l).val : ℤ) * x (l,t) + (v l).val * (y (l,t) : ℤ) =
          (u l).val * (y (l,t) : ℤ) + (v l).val * (x (l,t) : ℤ) := by
        exact_mod_cast (show (u l).val * x (l,t) + (v l).val * y (l,t) =
          (u l).val * y (l,t) + (v l).val * x (l,t) by omega)
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (((u l).val : ℤ) - (v l).val) *
        ((x (l,t) : ℤ) - y (l,t)) = 0 by linarith)).resolve_right nz
    have huv : u = v := by
      funext k
      by_cases hk : k = l
      · subst k
        exact Fin.ext (by exact_mod_cast e)
      exact ho k hk
    subst v
    subst j
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

private def stacked {A I J : Type} {m r : ℕ} (L : I → J → Form A) :
    ((Fin r → Fin m) × I) → (A ⊕ (Fin r × J)) → Form (Fin r × A)
  | (u, _), .inl t =>
    { toFun := fun x => Project u x t
      map_zero' := by
        simp only [Project, sum_apply, Pi.smul_apply, Pi.zero_apply, Nat.nsmul_eq_mul,
          mul_zero, sum_const_zero]
      map_add' := by
        intro x y
        simp only [Project, sum_apply, Pi.smul_apply, Pi.add_apply, Nat.nsmul_eq_mul,
          mul_add, sum_add_distrib] }
  | (_, i), .inr (l, j) =>
    (L i j).comp
      { toFun := fun x t => x (l, t)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }

private def evalLabel {A I J : Type} (L : I → J → Form A) (i : I)
    (x : A → ℕ) (j : J) : ℕ := L i j x

private def Separates {A I J : Type} [Fintype I] (h m : ℕ) (L : I → J → Form A) :=
  ∀ x y, x ≠ y → ∃ B : Finset I, B.card * m ≤ Fintype.card I ∧
    ¬ Walk (Link (evalLabel L) B) h x y

set_option maxHeartbeats 1000000 in
private lemma grow {A I J : Type} [Fintype I] {h m r : ℕ} {L : I → J → Form A}
    (hL : Separates h (2 * m * Fintype.card (Fin r → Fin (2 * m))) L) :
    Separates (h+1) m (stacked (r := r) (m := 2*m) L) := by
  classical
  intro x y hxy
  let U := Fin r → Fin (2*m)
  let B := univ.filter fun u : U => Project u x = Project u y
  have hB := collision_bound x y hxy B fun _ hu => (mem_filter.mp hu).2
  have existsC (u : U) : ∃ C : Finset I,
      C.card * (2 * m * Fintype.card U) ≤ Fintype.card I ∧
      (u ∉ B → ¬ Walk (Link (evalLabel L) C) h (Project u x) (Project u y)) := by
    by_cases hu : u ∈ B
    · exact ⟨∅, by simp, fun hn => (hn hu).elim⟩
    obtain ⟨C, hc, hw⟩ := hL (Project u x) (Project u y) fun he =>
      hu (mem_filter.mpr ⟨mem_univ _, he⟩)
    exact ⟨C, hc, fun _ => hw⟩
  choose C hc hw using existsC
  let D := univ.biUnion C
  have hD : D.card * (2 * m * Fintype.card U) ≤ Fintype.card U * Fintype.card I := by
    calc
      _ ≤ (∑ u, (C u).card) * (2 * m * Fintype.card U) :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ u, (C u).card * (2 * m * Fintype.card U) := sum_mul _ _ _
      _ ≤ ∑ _ : U, Fintype.card I := sum_le_sum fun u _ => hc u
      _ = _ := by simp
  let E := (B ×ˢ (univ : Finset I)) ∪ ((univ : Finset U) ×ˢ D)
  refine ⟨E, ?_, ?_⟩
  · have he : E.card ≤ B.card * Fintype.card I + Fintype.card U * D.card := by
      refine (card_union_le _ _).trans ?_
      simp only [card_product, card_univ, le_refl]
    change E.card * m ≤ Fintype.card (U × I)
    rw [Fintype.card_prod]
    have hb : B.card * (2 * m) ≤ Fintype.card U := hB
    nlinarith only [Nat.mul_le_mul_right m he, Nat.mul_le_mul_right (Fintype.card I) hb, hD]
  · rintro ⟨z, ⟨⟨u, i⟩, hu, he⟩, hz⟩
    have hub : u ∉ B := fun h => hu (mem_union.mpr
      (Or.inl (mem_product.mpr ⟨h, mem_univ i⟩)))
    have he' : Project u x = Project u z := funext fun t => congrFun he (.inl t)
    apply hw u hub
    rw [he']
    refine walk_map (Project u) ?_ hz
    rintro v w ⟨⟨u', j⟩, hj, h⟩
    have hjc : j ∉ C u := fun hj' => hj (mem_union.mpr (Or.inr
      (mem_product.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨u, mem_univ _, hj'⟩⟩)))
    refine ⟨j, hjc, ?_⟩
    funext k
    change L j k (Project u v) = L j k (Project u w)
    simp only [Project, map_sum, map_nsmul]
    refine sum_congr rfl fun l _ => congrArg (fun n : ℕ => (u l).val • n) ?_
    exact congrFun h (.inr (l, k))

set_option maxHeartbeats 1000000 in
private theorem partition (h m N : ℕ) (hm : 0 < m) :
    ∃ (A I J : Type) (_ : Fintype A) (_ : Fintype I) (_ : Fintype J),
      0 < Fintype.card I ∧ Fintype.card J * N < Fintype.card A ∧
      ∃ L : I → J → Form A, Separates h m L := by
  classical
  induction h generalizing m N with
  | zero =>
    refine ⟨Unit, Unit, Empty, inferInstance, inferInstance, inferInstance,
      by simp, by simp, fun _ j => j.elim, ?_⟩
    intro x y hxy
    exact ⟨∅, by simp, hxy⟩
  | succ h ih =>
    let r := 2 * N + 1
    let U := Fin r → Fin (2 * m)
    have hU : 0 < Fintype.card U := by
      unfold U
      rw [Fintype.card_fun, Fintype.card_fin]
      positivity
    obtain ⟨A, I, J, fA, fI, fJ, hi, hd, L, hL⟩ :=
      ih (2*m*Fintype.card U) (2*N) (by positivity)
    refine ⟨Fin r × A, U × I, A ⊕ (Fin r × J), inferInstance, inferInstance,
      inferInstance, ?_, ?_, stacked (r := r) (m := 2*m) L, grow hL⟩
    · rw [Fintype.card_prod]
      exact Nat.mul_pos hU hi
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have hr : 0 < r := by unfold r; omega
      have hr' : 2 * N < r := by unfold r; omega
      nlinarith only [Nat.mul_lt_mul_of_pos_left hd hr,
        Nat.mul_lt_mul_of_pos_right hr' ((Nat.zero_le _).trans_lt hd)]

private lemma walk_add {X : Type} {R : X → X → Prop} {x y z : X} {k l : ℕ}
    (h : Walk R k x y) (h' : Walk R l y z) : Walk R (k+l) x z := by
  induction k generalizing x with
  | zero =>
    rw [zero_add, show x = y from h]
    exact h'
  | succ k ih =>
    obtain ⟨w, hx, hw⟩ := h
    rw [Nat.succ_add]
    exact ⟨w, hx, ih hw⟩

private lemma walk_symm {X : Type} {R : X → X → Prop} (hs : ∀ x y, R x y → R y x)
    {x y : X} {k : ℕ} (h : Walk R k x y) : Walk R k y x := by
  induction k generalizing x with
  | zero => exact (show x = y from h).symm
  | succ k ih =>
    obtain ⟨w, hx, hw⟩ := h
    exact walk_add (ih hw) (show Walk R 1 w x from ⟨x, hs _ _ hx, rfl⟩)

private lemma walk_le {X : Type} {R : X → X → Prop} (hr : ∀ x, R x x)
    {x y : X} {k l : ℕ} (hkl : k ≤ l) (h : Walk R k x y) : Walk R l x y := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ⟨x, hr x, ih⟩

private def radius : ℕ → ℕ
  | 0 => 0
  | k+1 => radius k + (radius k + 1 + radius k) + 1

private lemma radius_mono : Monotone radius := by
  apply monotone_nat_of_le_succ
  intro k
  rw [radius]
  omega

private abbrev Small (I : Type) [Fintype I] (s : ℕ) :=
  {B : Finset I // B.card * s ≤ Fintype.card I}

private lemma survives {I : Type} [Fintype I] [Nonempty I] {s : ℕ}
    (hs : 1 < s) (B : Small I s) : ∃ i, i ∉ B.val := by
  classical
  by_contra! h
  have he : B.val = univ := Finset.eq_univ_of_forall h
  have hb := B.property
  rw [he, card_univ] at hb
  have hi : 0 < Fintype.card I := Fintype.card_pos
  exact (not_lt_of_ge hb) (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hs hi)

open scoped Classical

private def hit {X : Type} (R : X → X → Prop) (k : ℕ) (x y : X) : ℝ :=
  if Walk R k x y then 1 else 0

private lemma hit_bounds {X : Type} (R : X → X → Prop) (k : ℕ) (x y : X) :
    0 ≤ hit R k x y ∧ hit R k x y ≤ 1 := by
  unfold hit
  split <;> simp

private lemma hit_mono {X : Type} {R : X → X → Prop} (hr : ∀ x, R x x)
    {k l : ℕ} (hkl : k ≤ l) (x y : X) : hit R k x y ≤ hit R l x y := by
  by_cases h : Walk R k x y
  · simp [hit, h, walk_le hr hkl h]
  · simpa only [hit, if_neg h] using (hit_bounds R l x y).1

private lemma replace_ball {X : Type} {R : X → X → Prop} (hs : ∀ x y, R x y → R y x)
    {v z w : X} {j : ℕ} (hv : Walk R (radius j) v z) (hw : R z w) (x : X) :
    |hit R (radius j) v x - hit R (radius j + 1 + radius j) w x| ≤
      hit R (radius (j+1)) v x - hit R (radius j) v x := by
  let k := radius j + 1 + radius j
  have lo (h : Walk R (radius j) v x) : Walk R k w x :=
    walk_add (walk_symm hs (walk_add hv (show Walk R 1 z w from ⟨w, hw, rfl⟩))) h
  have hi (h : Walk R k w x) : Walk R (radius (j+1)) v x := by
    rw [radius, show radius j + (radius j + 1 + radius j) + 1 =
      radius j + 1 + k by unfold k; omega]
    exact walk_add (walk_add hv (show Walk R 1 z w from ⟨w, hw, rfl⟩)) h
  by_cases h : Walk R (radius j) v x
  · have hm := lo h
    have hh := hi hm
    unfold k at hm
    simp [hit, h, hm, hh]
  by_cases hm : Walk R k w x
  · have hh := hi hm
    unfold k at hm
    simp [hit, h, hm, hh]
  · unfold k at hm
    simpa [hit, h, hm] using (hit_bounds R (radius (j+1)) v x).1

/- Choose at most s pivots. Every assigned column contains its pivot.
The remaining columns have small mass at every row. -/
private lemma pivots {n : ℕ} {X : Type} [Nonempty X]
    (w : Mass n) (P : Fin n → X → Prop) (e : ℝ) (he : 0 ≤ e)
    (k : ℕ) (A : Finset (Fin n)) (ha : (∑ t, if t ∈ A then |w.val t| else 0) ≤ k * e) :
    ∃ p : Fin k → X, ∃ f : Fin n → Option (Fin k),
      (∀ t l, f t = some l → P t (p l)) ∧
      ∀ x, (∑ t, if t ∈ A ∧ f t = none ∧ P t x then |w.val t| else 0) ≤ e := by
  induction k generalizing A with
  | zero =>
    refine ⟨Fin.elim0, fun _ => none, by simp, fun x => ?_⟩
    refine le_trans (sum_le_sum ?_) (ha.trans (by simpa using he))
    intro t _
    by_cases ht : t ∈ A <;> by_cases hh : P t x <;> simp [ht, hh, abs_nonneg]
  | succ k ih =>
    by_cases hd : ∀ x, (∑ t, if t ∈ A ∧ P t x then |w.val t| else 0) ≤ e
    · exact ⟨fun _ => Classical.arbitrary X, fun _ => none, by simp, by simpa using hd⟩
    push Not at hd
    obtain ⟨x, hx⟩ := hd
    let U := A.filter fun t => ¬ P t x
    have hu : (∑ t, if t ∈ U then |w.val t| else 0) ≤ k * e := by
      have eq : (∑ t, if t ∈ U then |w.val t| else 0) +
          (∑ t, if t ∈ A ∧ P t x then |w.val t| else 0) =
          (∑ t, if t ∈ A then |w.val t| else 0) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro t _
        by_cases ht : P t x <;> simp [U, ht]
      rw [Nat.cast_succ, add_mul, one_mul] at ha
      linarith
    obtain ⟨p, f, hf, hr⟩ := ih U hu
    let g := fun t => if P t x then some (0 : Fin (k+1)) else (f t).map Fin.succ
    refine ⟨Fin.cons x p, g, ?_, ?_⟩
    · intro t l hl
      by_cases ht : P t x
      · simp [g, ht] at hl
        subst l
        simpa using ht
      · cases h : f t with
        | none => simp [g, ht, h] at hl
        | some i =>
          simp [g, ht, h] at hl
          subst l
          simpa using hf t i h
    · intro y
      refine le_trans (le_of_eq ?_) (hr y)
      apply sum_congr rfl
      intro t _
      cases hft : f t <;> by_cases ht : P t x <;> simp [U, g, ht, hft]

private lemma index_choice {n s : ℕ} {I : Type} [Fintype I] [Nonempty I]
    (w : Mass n) (B : Fin n → Small I s) (hs : 0 < (s : ℝ)) :
    ∃ i, (∑ t, if i ∈ (B t).val then |w.val t| else 0) ≤ (s : ℝ)⁻¹ := by
  by_contra! h
  have hu : (univ : Finset I).Nonempty := ⟨Classical.arbitrary I, mem_univ _⟩
  have hlt := sum_lt_sum_of_nonempty hu fun i _ => h i
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at hlt
  have bound (t : Fin n) :
      (∑ i : I, if i ∈ (B t).val then |w.val t| else 0) ≤
        (Fintype.card I : ℝ) * (s : ℝ)⁻¹ * |w.val t| := by
    have hcard : ((B t).val.card : ℝ) * s ≤ Fintype.card I := by
      exact_mod_cast (B t).property
    rw [← div_eq_mul_inv]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hs).mpr hcard) (abs_nonneg (w.val t))
  refine (not_lt_of_ge ((sum_le_sum (s := univ) (fun t _ => bound t)).trans ?_)) hlt
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (unit_mass w)

private abbrev Box (I : Type) [Fintype I] (s : ℕ) := Fin s × Small I s

private def weight {n : ℕ} {D : Type} (w : Mass n) (f : Fin n → Option D) (d : D) : ℝ :=
  ∑ t, if f t = some d then w.val t else 0

private lemma weight_norm {n : ℕ} {D : Type} [Fintype D] (w : Mass n) (f : Fin n → Option D) :
    ‖weight w f‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
  intro d
  rw [Real.norm_eq_abs]
  unfold weight
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (unit_mass w))
  intro t _
  by_cases h : f t = some d <;> simp [h, abs_nonneg]

private lemma weight_sum {n : ℕ} {D : Type} [Fintype D] (w : Mass n)
    (f : Fin n → Option D) (g : D → ℝ) :
    (∑ d, weight w f d * g d) =
      ∑ t, w.val t * ((f t).elim 0 g) := by
  simp only [weight, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  cases h : f t with
  | none => simp
  | some d =>
    rw [sum_eq_single d]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

private lemma weight_error {D : Type} [Fintype D] (c d g : RealSpace D)
    {e : ℝ} (he : 0 ≤ e)
    (h : ‖c - d‖ ≤ e / ((Fintype.card D : ℝ) + 1)) (hg : ∀ i, |g i| ≤ 1) :
    |(∑ i, c i * g i) - ∑ i, d i * g i| ≤ e := by
  let a := e / ((Fintype.card D : ℝ) + 1)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : D, a := by
      apply sum_le_sum
      intro i _
      rw [← sub_mul, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hg i)).trans ?_
      simpa [a] using (norm_le_pi_norm (c-d) i).trans h
    _ ≤ e := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      calc
        _ ≤ ((Fintype.card D : ℝ) + 1) * a := mul_le_mul_of_nonneg_right
          (by linarith) (by unfold a; positivity)
        _ = e := by unfold a; field_simp

private abbrev Stage (s m : ℕ) (Q : Type) := (Fin s → Q) × Fin m

private def column {I X Q : Type} [Fintype I] {s n : ℕ} (L : I → X → Q)
    (V : Fin n → X × Small I s) (j : ℕ) (x : X) (t : Fin n) : ℝ :=
  hit (Link L (V t).2.val) (radius j) (V t).1 x

private def decode {I X Q : Type} [Fintype I] [Nonempty X] {s m : ℕ}
    (L : I → X → Q) (c : Fin m → RealSpace (Box I s)) (i : I) (j : ℕ)
    (k : Stage s m Q) (x : X) : ℝ :=
  ∑ d : Box I s, c k.2 d * hit (Link L d.2.val) (radius j + 1 + radius j)
    (Function.invFun (L i) (k.1 d.1)) x

private def score {I X Q : Type} [Fintype I] {s n : ℕ} (L : I → X → Q)
    (V : Fin n → X × Small I s) (w : Mass n) (x : X) (j : ℕ) : ℝ :=
  ∑ t, w.val t * column L V j x t

private def massAt {I X Q : Type} [Fintype I] {s n : ℕ} (L : I → X → Q)
    (V : Fin n → X × Small I s) (w : Mass n) (x : X) (j : ℕ) : ℝ :=
  ∑ t, |w.val t| * column L V j x t

private lemma link_refl {I X Q : Type} [Fintype I] [Nonempty I] {s : ℕ}
    (hs : 1 < s) (L : I → X → Q) (B : Small I s) (x : X) : Link L B.val x x := by
  obtain ⟨i, hi⟩ := survives hs B
  exact ⟨i, hi, rfl⟩

private lemma link_symm {I X Q : Type} (L : I → X → Q) (B : Finset I)
    (x y : X) : Link L B x y → Link L B y x := by
  rintro ⟨i, hi, h⟩
  exact ⟨i, hi, h.symm⟩

private def Grid {I : Type} [Fintype I] {s m : ℕ} (c : Fin m → RealSpace (Box I s)) : Prop :=
  ∀ z ∈ Metric.closedBall (0 : RealSpace (Box I s)) 1, ∃ j,
    ‖z - c j‖ ≤ (s : ℝ)⁻¹ / ((Fintype.card (Box I s) : ℝ) + 1)

set_option maxHeartbeats 1000000 in
private lemma code_stage {I X Q : Type} [Fintype I] [Nonempty I] [Nonempty X] {s n m : ℕ}
    (hs : 1 < s) (L : I → X → Q) (V : Fin n → X × Small I s)
    {c : Fin m → RealSpace (Box I s)} (hc : Grid c)
    (w : Mass n) (i : I)
    (hi : (∑ t, if i ∈ (V t).2.val then |w.val t| else 0) ≤ (s : ℝ)⁻¹)
    (j : ℕ) : ∃ k : Stage s m Q, ∀ x,
      |score L V w x j - decode L c i j k x| ≤
        3 * (s : ℝ)⁻¹ + (massAt L V w x (j+1) - massAt L V w x j) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  let e := (s : ℝ)⁻¹
  have he : 0 ≤ e := by unfold e; positivity
  let P := fun (t : Fin n) (x : X) => Walk (Link L (V t).2.val) (radius j) (V t).1 x
  obtain ⟨p, f, hf, hr⟩ := pivots w P e he s univ (by
    simpa [e, mul_inv_cancel₀ hs'.ne'] using unit_mass w)
  let A := fun t => if i ∈ (V t).2.val then (none : Option (Box I s))
    else (f t).map (fun l => (l, (V t).2))
  obtain ⟨b, hb⟩ := hc (weight w A) (by
    simpa only [Metric.mem_closedBall, dist_zero_right] using weight_norm w A)
  let u := fun l => L i (p l)
  refine ⟨(u,b), ?_⟩
  intro x
  let g := fun d : Box I s => hit (Link L d.2.val) (radius j + 1 + radius j)
    (Function.invFun (L i) (u d.1)) x
  have hg (d : Box I s) : |g d| ≤ 1 := by
    have h : 0 ≤ g d ∧ g d ≤ 1 := hit_bounds _ _ _ _
    rw [abs_of_nonneg h.1]
    exact h.2
  have herr := weight_error _ _ g he hb hg
  rw [weight_sum] at herr
  let a := fun t => if i ∈ (V t).2.val then |w.val t| else 0
  let r := fun t => if t ∈ (univ : Finset (Fin n)) ∧ f t = none ∧ P t x then |w.val t| else 0
  have per (t : Fin n) :
      |w.val t * column L V j x t - w.val t * ((A t).elim 0 g)| ≤
        (a t + r t) + (|w.val t| * column L V (j+1) x t - |w.val t| * column L V j x t) := by
    rw [← mul_sub, abs_mul, ← mul_sub]
    have hm : column L V j x t ≤ column L V (j+1) x t :=
      hit_mono (link_refl hs L (V t).2) (radius_mono (Nat.le_succ j)) _ _
    have hδ := mul_nonneg (abs_nonneg (w.val t)) (sub_nonneg.mpr hm)
    have ht : 0 ≤ column L V j x t ∧ column L V j x t ≤ 1 := hit_bounds _ _ _ _
    have ha : 0 ≤ a t := by unfold a; split <;> simp [abs_nonneg]
    have hres : 0 ≤ r t := by unfold r; split <;> simp [abs_nonneg]
    by_cases hd : i ∈ (V t).2.val
    · have h₀ : (A t).elim 0 g = 0 := by simp [A, hd]
      rw [h₀, sub_zero, abs_of_nonneg ht.1]
      refine (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans ?_
      have hea : a t = |w.val t| := if_pos hd
      rw [hea]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hres) hδ
    cases hft : f t with
    | none =>
      have h₀ : (A t).elim 0 g = 0 := by simp [A, hd, hft]
      rw [h₀, sub_zero, abs_of_nonneg ht.1]
      have her : |w.val t| * column L V j x t = r t := by
        change |w.val t| * (if P t x then 1 else 0) = r t
        by_cases hpt : P t x <;> simp [r, hft, hpt]
      rw [her]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left ha) hδ
    | some l =>
      have hh : Link L (V t).2.val (p l) (Function.invFun (L i) (u l)) :=
        ⟨i, hd, (Function.invFun_eq (f := L i) (b := u l) ⟨p l, rfl⟩).symm⟩
      have h₀ : (A t).elim 0 g = g (l, (V t).2) := by simp [A, hd, hft]
      rw [h₀]
      exact le_add_of_nonneg_of_le (add_nonneg ha hres)
        (mul_le_mul_of_nonneg_left (replace_ball (j := j) (link_symm L _) (hf t l hft) hh x)
          (abs_nonneg _))
  have ha : (∑ t, a t) ≤ e := hi
  have hr' : (∑ t, r t) ≤ e := hr x
  have hper := sum_le_sum (s := univ) fun t _ => per t
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib] at hper
  change |score L V w x j - ∑ d, c b d * g d| ≤ _
  refine (abs_sub_le _ (∑ t, w.val t * ((A t).elim 0 g)) _).trans ?_
  have hfirst : |score L V w x j - ∑ t, w.val t * ((A t).elim 0 g)| ≤
      ((∑ t, a t) + ∑ t, r t) + (massAt L V w x (j+1) - massAt L V w x j) := by
    unfold score
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans hper
  refine (add_le_add hfirst herr).trans ?_
  change _ ≤ 3 * e + _
  linarith only [ha, hr']

private lemma telescoping {s : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin s, (f (j.val + 1) - f j.val)) = f s - f 0 := by
  have h₁ := Fin.sum_univ_castSucc (fun j : Fin (s+1) => f j.val)
  have h₂ := Fin.sum_univ_succ (fun j : Fin (s+1) => f j.val)
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ] at h₁ h₂
  rw [sum_sub_distrib]
  linarith

private abbrev Message (I Q : Type) (s m : ℕ) := I × (Fin s → Stage s m Q)

private def recover {I X Q : Type} [Fintype I] [Nonempty X] {s m : ℕ}
    (L : I → X → Q) (c : Fin m → RealSpace (Box I s)) (k : Message I Q s m)
    (x : X) : ℝ :=
  ∑ j : Fin s, decode L c k.1 j.val (k.2 j) x

private lemma encode {I X Q : Type} [Fintype I] [Nonempty I] [Nonempty X] {s n m : ℕ}
    (hs : 1 < s) (L : I → X → Q) (V : Fin n → X × Small I s)
    {c : Fin m → RealSpace (Box I s)} (hc : Grid c)
    (w : Mass n) : ∃ k : Message I Q s m, ∀ x,
      |(∑ j : Fin s, score L V w x j.val) - recover L c k x| ≤ 4 := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  obtain ⟨i, hi⟩ := index_choice w (fun t => (V t).2) hs'
  choose k hk using fun j : Fin s => code_stage hs L V hc w i hi j.val
  refine ⟨(i,k), ?_⟩
  intro x
  unfold recover
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hk j x).trans ?_)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, telescoping]
  have hm : massAt L V w x s ≤ 1 := by
    refine (sum_le_sum ?_).trans (unit_mass w)
    intro t _
    exact mul_le_of_le_one_right (abs_nonneg _) (hit_bounds _ _ _ _).2
  have hn : 0 ≤ massAt L V w x 0 :=
    sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (hit_bounds _ _ _ _).1
  rw [mul_left_comm, mul_inv_cancel₀ hs'.ne', mul_one]
  linarith

private def rows {I X Q : Type} [Fintype I] {s n : ℕ} (L : I → X → Q)
    (V : Fin n → X × Small I s) (x : X) : RealSpace (Fin n) :=
  fun t => (3 * (s : ℝ)⁻¹) * ∑ j : Fin s, column L V j.val x t

private lemma rows_bound {I X Q : Type} [Fintype I] {s n : ℕ} (hs : 1 < s)
    (L : I → X → Q) (V : Fin n → X × Small I s) (x : X) : ‖rows L V x‖ ≤ 3 := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr ?_
  intro t
  have h₀ : 0 ≤ ∑ j : Fin s, column L V j.val x t :=
    sum_nonneg fun _ _ => (hit_bounds _ _ _ _).1
  have h₁ : (∑ j : Fin s, column L V j.val x t) ≤ ∑ _ : Fin s, (1 : ℝ) :=
    sum_le_sum fun _ _ => (hit_bounds _ _ _ _).2
  unfold rows
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 3 * (s : ℝ)⁻¹) h₀)]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3 * (s : ℝ)⁻¹)).trans ?_
  simp [mul_assoc, inv_mul_cancel₀ hs'.ne']

private lemma rows_separate {I X Q : Type} [Fintype I] [Nonempty I] {s n : ℕ} (hs : 1 < s)
    (L : I → X → Q) (V : Fin n → X × Small I s) (hV : Function.Surjective V)
    (sep : ∀ x y, x ≠ y → ∃ B : Small I s, ¬ Walk (Link L B.val) (radius s) x y)
    (x y : X) (hxy : x ≠ y) : ∃ t, rows L V x t - rows L V y t = 3 := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  obtain ⟨B, hB⟩ := sep x y hxy
  obtain ⟨t, ht⟩ := hV (x,B)
  have h₁ (j : Fin s) : column L V j.val x t = 1 := by
    have h : Walk (Link L B.val) (radius j.val) x x :=
      walk_le (link_refl hs L B) (Nat.zero_le _) (show Walk _ 0 x x from rfl)
    simp [column, ht, hit, h]
  have h₀ (j : Fin s) : column L V j.val y t = 0 := by
    have h : ¬ Walk (Link L B.val) (radius j.val) x y :=
      fun he => hB (walk_le (link_refl hs L B) (radius_mono j.isLt.le) he)
    simp [column, ht, hit, h]
  refine ⟨t, ?_⟩
  simp [rows, h₁, h₀, mul_assoc, inv_mul_cancel₀ hs'.ne']

private lemma score_sum {I X Q : Type} [Fintype I] {s n : ℕ}
    (L : I → X → Q) (V : Fin n → X × Small I s) (w : Mass n) (x : X) :
    pairing (rows L V x) w.val = 3 * (s : ℝ)⁻¹ * ∑ j : Fin s, score L V w x j.val := by
  unfold pairing rows score
  conv =>
    rhs
    rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro t _
  conv =>
    rhs
    rw [← mul_sum]
  ring

private lemma collision_small {I X Q : Type} [Fintype I] [Nonempty I] [Nonempty X]
    {s n m : ℕ} {a : ℝ} (ha : 1 ≤ a) (hs : 1 < s) (hsa : 24 * a ≤ (s : ℝ))
    (L : I → X → Q) (V : Fin n → X × Small I s)
    {c : Fin m → RealSpace (Box I s)} (hc : Grid c) :
    ∃ code : Mass n → Message I Q s m, ∀ w z, code w = code z → ∀ x,
      |a * (pairing (rows L V x) w.val - pairing (rows L V x) z.val)| ≤ 1 := by
  choose code hcode using encode hs L V hc
  refine ⟨code, ?_⟩
  intro w z he x
  have hs' : 0 < (s : ℝ) := by linarith
  have ha' : 0 < a := by linarith
  let S := fun u => ∑ j : Fin s, score L V u x j.val
  have hw : |S w - recover L c (code z) x| ≤ 4 := by rw [← he]; exact hcode w x
  have hz : |recover L c (code z) x - S z| ≤ 4 := by rw [abs_sub_comm]; exact hcode z x
  have hd : |S w - S z| ≤ 8 := (abs_sub_le _ _ _).trans
    ((add_le_add hw hz).trans (by norm_num))
  rw [score_sum L V w, score_sum L V z, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos ha', abs_of_pos (by positivity : 0 < 3 * (s : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 3 * (s : ℝ)⁻¹)) ha'.le).trans ?_
  calc
    _ = (24 * a) / s := by rw [div_eq_mul_inv]; ring
    _ ≤ 1 := (div_le_one hs').mpr hsa

private lemma bounded_labels {A I J : Type} [Fintype I] [Fintype J] (L : I → J → Form A) :
    ∃ C : ℕ, ∀ p : ℕ, 0 < p → ∀ i j (x : A → Fin p),
      L i j (fun t => (x t).val) < C * p := by
  let b := fun i j => L i j (fun _ => 1)
  let C := ∑ i, ∑ j, b i j
  refine ⟨C+1, ?_⟩
  intro p hp i j x
  have hb : b i j ≤ C := by
    refine le_trans (single_le_sum (f := b i) (fun _ _ => Nat.zero_le _) (mem_univ j)) ?_
    exact single_le_sum (f := fun i => ∑ j, b i j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hxy : (fun t => (x t).val) + (fun t => p - (x t).val) =
      p • (fun _ : A => (1 : ℕ)) := by
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, Nat.nsmul_eq_mul, mul_one]
    exact Nat.add_sub_of_le (x t).isLt.le
  have h := congrArg (L i j) hxy
  rw [map_add, map_nsmul, Nat.nsmul_eq_mul] at h
  calc
    _ ≤ p * b i j := le_trans (Nat.le_add_right _ _) h.le
    _ < (C + 1) * p := by
      rw [mul_comm (C+1)]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le hb) hp

private theorem discrete {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {s C p : ℕ} {L : I → J → Form A} (hL : Separates (radius s) s L)
    (hb : ∀ i j (x : A → Fin p), L i j (fun t => (x t).val) < C * p) :
    ∃ M : I → (A → Fin p) → (J → Fin (C*p)), ∀ x y, x ≠ y →
      ∃ B : Small I s, ¬ Walk (Link M B.val) (radius s) x y := by
  let f := fun (x : A → Fin p) (t : A) => (x t).val
  let M := fun (i : I) (x : A → Fin p) (j : J) =>
    (⟨L i j (f x), hb i j x⟩ : Fin (C*p))
  refine ⟨M, ?_⟩
  intro x y hxy
  have hne : f x ≠ f y := fun h => hxy (funext fun t => Fin.ext (congrFun h t))
  obtain ⟨B, hB, hw⟩ := hL _ _ hne
  refine ⟨⟨B,hB⟩, fun h => hw (walk_map f ?_ h)⟩
  rintro u v ⟨i, hi, he⟩
  exact ⟨i, hi, funext fun j => congrArg Fin.val (congrFun he j)⟩

private theorem parameter {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    (m C s B : ℕ) (hd : Fintype.card J * (s*s*B) < Fintype.card A) :
    ∃ p : ℕ, 0 < p ∧
      Fintype.card (Message I (J → Fin (C*p)) s m) ^ B < Fintype.card (A → Fin p) := by
  let u := Fintype.card I * ((C ^ Fintype.card J) ^ s * m) ^ s
  let p := u ^ B + 2
  have hp : 0 < p := by unfold p; omega
  refine ⟨p, hp, ?_⟩
  have eq : Fintype.card (Message I (J → Fin (C*p)) s m) ^ B =
      u ^ B * p ^ (Fintype.card J * (s*s*B)) := by
    simp only [Message, Stage, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      u, mul_pow, ← pow_mul, Nat.mul_assoc]
    ring
  rw [eq, Fintype.card_fun, Fintype.card_fin]
  calc
    _ < p * p ^ (Fintype.card J * (s*s*B)) :=
      Nat.mul_lt_mul_of_pos_right (by unfold p; omega) (by positivity)
    _ ≤ p ^ Fintype.card A := by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right hp hd

set_option maxHeartbeats 1000000 in
private lemma arrayCoverData (a b : ℝ) (ha : 1 ≤ a) :
    ∃ n : ℕ, ∃ K : Set (RealSpace (Fin n)), 0 < n ∧ IsSymmetricConvexBody K ∧
      Coverable K (cube (Fin n)) ∧
      Coverable (polar (cube (Fin n))) (a⁻¹ • polar K) ∧
      coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K) ^ ⌈b⌉₊ <
        coveringNumber K (cube (Fin n)) := by
  let s := ⌈24 * a⌉₊
  have hsa : 24 * a ≤ (s : ℝ) := Nat.le_ceil _
  have hs : 1 < s := by exact_mod_cast (show (1 : ℝ) < (s : ℝ) by linarith)
  obtain ⟨A, I, J, fA, fI, fJ, hi, hd, L, hL⟩ :=
    partition (radius s) s (s*s*⌈b⌉₊) (by omega)
  letI : Nonempty I := Fintype.card_pos_iff.mp hi
  have hs' : 0 < (s : ℝ) := by linarith
  have hnet : ∃ m : ℕ, ∃ c : Fin m → RealSpace (Box I s), Grid c :=
    net (isCompact_closedBall (0 : RealSpace (Box I s)) 1)
      (e := (s : ℝ)⁻¹ / ((Fintype.card (Box I s) : ℝ) + 1)) (by positivity)
  obtain ⟨m,c,hc⟩ := hnet
  obtain ⟨C, hC⟩ := bounded_labels L
  obtain ⟨p, hp, hpow⟩ := parameter (I := I) m C s ⌈b⌉₊ hd
  obtain ⟨M,hM⟩ := discrete hL (hC p hp)
  let X := A → Fin p
  letI : Nonempty (A → Fin p) := ⟨fun _ => ⟨0,hp⟩⟩
  letI : Nonempty (Small I s) := ⟨⟨∅, by simp⟩⟩
  let n := Fintype.card (X × Small I s)
  let V : Fin n ≃ X × Small I s := (Fintype.equivFin _).symm
  obtain ⟨code, he⟩ := collision_small ha hs hsa M V hc
  obtain ⟨K, hK, hp', hd', hlo, hup⟩ := body_of_code ha (rows M V) code
    (rows_bound hs M V) (rows_separate hs M V V.surjective hM) he
  exact ⟨n, K, Fintype.card_pos, hK, hp', hd',
    lt_of_le_of_lt (Nat.pow_le_pow_left hup _) (lt_of_lt_of_le hpow hlo)⟩

theorem exists_entropy_duality_counterexample_with_covers
    (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ n : ℕ, 0 < n ∧ ∃ K : Set (RealSpace (Fin n)),
      IsSymmetricConvexBody K ∧
      Coverable K (cube (Fin n)) ∧
      Coverable (polar (cube (Fin n))) (a⁻¹ • polar K) ∧
      b * Real.log (coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K) : ℝ) <
        Real.log (coveringNumber K (cube (Fin n)) : ℝ) := by
  obtain ⟨n, K, hn, hK, hp, hd, hpow⟩ := arrayCoverData a b ha
  refine ⟨n, hn, K, hK, hp, hd, ?_⟩
  let d := coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K)
  let m := coveringNumber K (cube (Fin n))
  have hd0 : 0 < d := cover_pos hd (by simp [polar, pairing])
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd0
  have hlt : (d : ℝ) ^ ⌈b⌉₊ < (m : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow] at hlog
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Nat.le_ceil b) (Real.log_nonneg hd1)) hlog

end MetricEntropyDuality

end

end OAI
