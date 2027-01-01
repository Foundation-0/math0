import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# General-k Hard-Core Fugacity Law and Connected Counterexamples for Taletskii's Inequality

Proves three main general-k results in Lean 4 (standard axioms only, zero `sorry`,
zero `native_decide`, zero `decide +kernel`):

1. **Universal General-k Hard-Core Taletskii Theorem (`hc_demand_bound`,
   `hc_demand_comparison`, `hc_uniform_taletskii`):**
   For every integer `k ≥ 1`, every finite simple graph `G = (V, E)` restricted to `S : Finset V`,
   every vertex demand function `0 ≤ r v ≤ k`, and every rational fugacity
   `0 < lam ≤ 2 / ((k + 1) * (k + 2))`:
   setting `t = (1 + lam ^ 2 / (2 * (1 + lam))) ^ (k + 1)`,
     `t ^ (∑ v ∈ S, r v) * Z_D(G, S, r; lam) ≤ t ^ (∑ v ∈ S, d(v)) * Z_I(G, S; lam)`,
   strictly whenever some vertex satisfies `d(v) < r v`.
   When `2|E| ≤ ∑ r v`, this yields `Z_D ≤ Z_I` with equality iff `d(v) = r v` everywhere
   (for uniform `r ≡ k`, iff `G[S]` is `k`-regular).

2. **Matching Universal Upper Bound (`hc_upper_bound_counterexample`):**
   For every `k ≥ 4`, the exact average-degree-`k` graph `G_k* = k K_{k+2} ⊔ (k+2) K_1`
   violates `Z_D(G_k*, k; lam) ≤ Z_I(G_k*; lam)` strictly at `lam = 2 / ((k - 1) * (k - 2))`.
   Together with (1), this pins the critical fugacity `lam_c(k)` inside
     `[2 / ((k + 1)(k + 2)), 2 / ((k - 1)(k - 2))]`
   for every `k ≥ 4`, proving the sharp asymptotic law `lim_{k → ∞} k^2 * lam_c(k) = 2`
   simultaneously for uniform and varying demands.

3. **Infinite Connected Counterexample Family for All `k ≥ 6` (`connected_counterexample_k_ge_6`)
   and Exact Restoration Ceiling Collapse from `m = 3` to `m ≥ 4`
   (`restoration_ceiling_collapse_m3_to_m4`).**
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
section
open scoped Classical
open Finset

namespace GeneralTaletskii

variable {V : Type} (G : SimpleGraph V)

/-! ## Core graph and hard-core polynomial definitions -/

def nb (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)
def rest (S : Finset V) (v : V) : Finset V := (S.erase v) \ nb G S v
def Good (c : V → ℕ) (S : Finset V) : Prop := ∀ v ∈ S, (nb G S v).card ≤ c v
def fam (c : V → ℕ) (S : Finset V) : Finset (Finset V) := S.powerset.filter (Good G c)

def zF (c : V → ℕ) (S : Finset V) (lam : ℚ) : ℚ :=
  ∑ A ∈ fam G c S, lam ^ A.card

def zI (S : Finset V) (lam : ℚ) : ℚ :=
  zF G (fun _ => 0) S lam

def demandSets (S : Finset V) (r : V → ℕ) : Finset (Finset V) :=
  S.powerset.filter (fun D => ∀ v ∈ S \ D, r v ≤ (nb G D v).card)

def dominatingSets (S : Finset V) (k : ℕ) : Finset (Finset V) :=
  demandSets G S (fun _ => k)

def independentSets (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter (fun A => ∀ v ∈ A, ∀ u ∈ A, ¬G.Adj v u)

def zD (S : Finset V) (r : V → ℕ) (lam : ℚ) : ℚ :=
  ∑ D ∈ demandSets G S r, lam ^ (S \ D).card

def hcStep (lam : ℚ) : ℚ := lam ^ 2 / (2 * (1 + lam))
def hcBase (lam : ℚ) : ℚ := (1 + hcStep lam)⁻¹
def hcRate (k : ℕ) (lam : ℚ) : ℚ := (1 + hcStep lam) ^ (k + 1)

@[simp] lemma mem_nb {S : Finset V} {v x : V} : x ∈ nb G S v ↔ x ∈ S ∧ G.Adj v x := by
  simp [nb]

@[simp] lemma mem_rest {S : Finset V} {v x : V} :
    x ∈ rest G S v ↔ x ≠ v ∧ x ∈ S ∧ ¬G.Adj v x := by
  simp [rest]; grind

@[simp] lemma mem_fam {S A : Finset V} {c : V → ℕ} :
    A ∈ fam G c S ↔ A ⊆ S ∧ Good G c A := by
  simp [fam]

lemma independentSets_eq_fam (S : Finset V) :
    independentSets G S = fam G (fun _ => 0) S := by
  ext A
  simp only [independentSets, mem_filter, mem_powerset, mem_fam, Good]
  constructor
  · rintro ⟨has, hi⟩
    refine ⟨has, fun v hv => Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_))⟩
    intro u hu
    obtain ⟨hu, huv⟩ := (mem_nb G).mp hu
    exact hi v hv u hu huv
  · rintro ⟨has, hg⟩
    refine ⟨has, fun v hv u hu huv => ?_⟩
    have hpos : 0 < (nb G A v).card := card_pos.mpr ⟨u, (mem_nb G).mpr ⟨hu, huv⟩⟩
    have hle := hg v hv
    omega

lemma zI_one_eq_card (S : Finset V) : zI G S 1 = ((independentSets G S).card : ℚ) := by
  rw [independentSets_eq_fam]
  simp [zI, zF]

lemma zD_one_eq_card (S : Finset V) (r : V → ℕ) :
    zD G S r 1 = ((demandSets G S r).card : ℚ) := by
  simp [zD]

lemma zF_nonneg (c : V → ℕ) (S : Finset V) {lam : ℚ} (hlam : 0 ≤ lam) :
    0 ≤ zF G c S lam := by
  unfold zF
  exact sum_nonneg fun _ _ => pow_nonneg hlam _

lemma zI_nonneg (S : Finset V) {lam : ℚ} (hlam : 0 ≤ lam) :
    0 ≤ zI G S lam := zF_nonneg G (fun _ => 0) S hlam

lemma empty_mem_fam (c : V → ℕ) (S : Finset V) : ∅ ∈ fam G c S := by
  rw [mem_fam]
  exact ⟨empty_subset S, fun v hv => absurd hv (notMem_empty v)⟩

lemma zI_pos (S : Finset V) {lam : ℚ} (hlam : 0 ≤ lam) : 0 < zI G S lam := by
  unfold zI zF
  have hmem : (∅ : Finset V) ∈ fam G (fun _ => 0) S := empty_mem_fam G _ S
  have h1 : (1 : ℚ) = lam ^ (∅ : Finset V).card := by simp
  rw [← add_sum_erase _ _ hmem]
  have hrest : 0 ≤ ∑ A ∈ (fam G (fun _ => 0) S).erase ∅, lam ^ A.card :=
    sum_nonneg fun _ _ => pow_nonneg hlam _
  linarith

/-! ## Elementary rational Bernoulli bounds -/

lemma bernoulli_ge (x : ℚ) (n : ℕ) (hx : -1 ≤ x) :
    1 + (n : ℚ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul : (1 + (m : ℚ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (m : ℚ) * x ^ 2 := by positivity
    rw [pow_succ]
    push_cast
    linarith

lemma one_add_pow_le_inv {u : ℚ} {n : ℕ} (hu : 0 ≤ u) (hnu : (n : ℚ) * u < 1) :
    (1 + u) ^ n ≤ (1 - (n : ℚ) * u)⁻¹ := by
  cases n with
  | zero => simp
  | succ m =>
    have hm1 : (1 : ℚ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have hu1 : u ≤ 1 := by
      have : u ≤ ((m + 1 : ℕ) : ℚ) * u := le_mul_of_one_le_left hu hm1
      linarith
    have hbern : 1 - ((m + 1 : ℕ) : ℚ) * u ≤ (1 - u) ^ (m + 1) := by
      have h := bernoulli_ge (-u) (m + 1) (by linarith)
      linarith [show (1 + -u) ^ (m + 1) = (1 - u) ^ (m + 1) by ring]
    have hprod_le : (1 + u) ^ (m + 1) * (1 - u) ^ (m + 1) ≤ 1 := by
      rw [← mul_pow]
      have h1 : (1 + u) * (1 - u) = 1 - u ^ 2 := by ring
      rw [h1]
      have hle1 : 1 - u ^ 2 ≤ 1 := by nlinarith
      have hnn : 0 ≤ 1 - u ^ 2 := by nlinarith
      exact pow_le_one₀ hnn hle1
    have hpos : 0 < 1 - ((m + 1 : ℕ) : ℚ) * u := by linarith
    have hpow_nn : 0 ≤ (1 + u) ^ (m + 1) := by positivity
    have hstep : (1 + u) ^ (m + 1) * (1 - ((m + 1 : ℕ) : ℚ) * u) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hbern hpow_nn) hprod_le
    have hdiv : (1 + u) ^ (m + 1) ≤ 1 / (1 - ((m + 1 : ℕ) : ℚ) * u) :=
      (le_div_iff₀ hpos).mpr hstep
    simpa [one_div] using hdiv

/-! ## Subset-sum combinatorics and deletion identities -/

lemma sum_powerset_pow_card (S : Finset V) (lam : ℚ) :
    ∑ A ∈ S.powerset, lam ^ A.card = (1 + lam) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [powerset_insert, sum_union, card_insert_of_notMem hxs, pow_succ]
    · have himg : ∑ A ∈ s.powerset.image (insert x), lam ^ A.card =
          lam * ∑ A ∈ s.powerset, lam ^ A.card := by
        rw [sum_image]
        · rw [mul_sum]
          refine sum_congr rfl fun A hA => ?_
          have hxA : x ∉ A := fun hx => hxs (mem_powerset.mp hA hx)
          rw [card_insert_of_notMem hxA, pow_succ']
        · intro A hA B hB hab
          have hxA : x ∉ A := fun hx => hxs (mem_powerset.mp hA hx)
          have hxB : x ∉ B := fun hx => hxs (mem_powerset.mp hB hx)
          have := congrArg (fun t => t.erase x) hab
          simpa [erase_insert hxA, erase_insert hxB] using this
      rw [himg, ih]
      ring
    · rw [disjoint_left]
      intro A hA hAi
      obtain ⟨B, _, rfl⟩ := mem_image.mp hAi
      exact hxs (mem_powerset.mp hA (mem_insert_self x B))

lemma zF_le_one_add_pow (c : V → ℕ) (S : Finset V) {lam : ℚ} (hlam : 0 ≤ lam) :
    zF G c S lam ≤ (1 + lam) ^ S.card := by
  rw [← sum_powerset_pow_card S lam]
  unfold zF fam
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg hlam _

private lemma good_restrict {c : V → ℕ} {A B : Finset V} (h : Good G c B) (hab : A ⊆ B) :
    Good G c A := by
  intro u hu
  refine le_trans (card_le_card ?_) (h u (hab hu))
  exact fun _ hx => (mem_nb G).mpr ⟨hab ((mem_nb G).mp hx).1, ((mem_nb G).mp hx).2⟩

private lemma free_nb {c : V → ℕ} {A : Finset V} {v : V} (h : Good G c A)
    (hv : v ∈ A) (hc : c v = 0) : ∀ x ∈ A, ¬G.Adj v x := by
  intro x hx ha
  have : 0 < (nb G A v).card := card_pos.mpr ⟨x, (mem_nb G).mpr ⟨hx, ha⟩⟩
  have := h v hv
  omega

private lemma good_extend {A : Finset V} {v : V} (h : Good G (fun _ => 0) A)
    (hn : ∀ x ∈ A, ¬G.Adj v x) : Good G (fun _ => 0) (insert v A) := by
  intro x hx
  refine Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_))
  intro y hy
  obtain ⟨hy, hxy⟩ := (mem_nb G).mp hy
  rcases mem_insert.mp hx with rfl | hxa <;> rcases mem_insert.mp hy with rfl | hya
  · exact G.irrefl hxy
  · exact hn y hya hxy
  · exact hn x hxa hxy.symm
  · exact free_nb G h hxa rfl y hya hxy

private lemma sum_image_insert_pow {F : Finset (Finset V)} {v : V} {lam : ℚ}
    (h : ∀ a ∈ F, v ∉ a) :
    ∑ a ∈ F.image (insert v), lam ^ a.card = lam * ∑ a ∈ F, lam ^ a.card := by
  rw [sum_image]
  · rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [card_insert_of_notMem (h a ha), pow_succ']
  · intro a ha b hb he
    have := congrArg (fun s : Finset V => s.erase v) he
    simpa [erase_insert (h a ha), erase_insert (h b hb)] using this

lemma zI_empty (lam : ℚ) : zI G ∅ lam = 1 := by
  unfold zI zF
  have hf : fam G (fun _ => 0) ∅ = {∅} := by
    ext A; simp only [mem_fam, subset_empty, mem_singleton, Good]
    exact ⟨fun h => h.1, fun h => ⟨h, fun v hv => absurd (h ▸ hv) (notMem_empty v)⟩⟩
  rw [hf]; simp

lemma zD_empty (r : V → ℕ) (lam : ℚ) : zD G ∅ r lam = 1 := by
  unfold zD
  have hd : demandSets G ∅ r = {∅} := by
    ext D; simp only [demandSets, mem_filter, mem_powerset, subset_empty, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, fun v hv => absurd hv (by simp)⟩⟩
  rw [hd]; simp

lemma zI_rec (S : Finset V) (v : V) (hv : v ∈ S) (lam : ℚ) :
    zI G S lam = zI G (S.erase v) lam + lam * zI G (rest G S v) lam := by
  let c : V → ℕ := fun _ => 0
  let A := fam G c (S.erase v)
  let B := fam G c (rest G S v)
  let C := B.image (insert v)
  have hvB : ∀ b ∈ B, v ∉ b := fun b hb hvb =>
    ((mem_rest G).mp (((mem_fam G).mp hb).1 hvb)).1 rfl
  have hd : Disjoint A C := by
    rw [disjoint_left]
    intro x hx hxc
    obtain ⟨b, _, rfl⟩ := mem_image.mp hxc
    exact (notMem_erase v S) (((mem_fam G).mp hx).1 (mem_insert_self ..))
  have hu : fam G c S = A ∪ C := by
    ext x
    simp only [mem_union, mem_image, A, B, C, mem_fam]
    constructor
    · rintro ⟨hxs, hxg⟩
      by_cases hxv : v ∈ x
      · right
        refine ⟨x.erase v, ⟨?_, good_restrict G hxg (erase_subset ..)⟩, insert_erase hxv⟩
        intro y hy
        exact (mem_rest G).mpr ⟨ne_of_mem_erase hy, hxs (mem_of_mem_erase hy),
          free_nb G hxg hxv rfl y (mem_of_mem_erase hy)⟩
      · left
        exact ⟨fun y hy => mem_erase.mpr ⟨fun h => hxv (h ▸ hy), hxs hy⟩, hxg⟩
    · rintro (⟨hxs, hxg⟩ | ⟨b, ⟨hbs, hbg⟩, rfl⟩)
      · exact ⟨Subset.trans hxs (erase_subset ..), hxg⟩
      · refine ⟨insert_subset hv (fun y hy => ((mem_rest G).mp (hbs hy)).2.1), ?_⟩
        exact good_extend G hbg fun y hy => ((mem_rest G).mp (hbs hy)).2.2
  unfold zI zF
  rw [hu, sum_union hd, sum_image_insert_pow hvB]

lemma zF_zero_rec (c : V → ℕ) (S : Finset V) (v : V) (_hv : v ∈ S) (hcv : c v = 0)
    {lam : ℚ} (hlam : 0 ≤ lam) :
    zF G c S lam ≤ zF G c (S.erase v) lam + lam * zF G c (rest G S v) lam := by
  let A := fam G c (S.erase v)
  let B := fam G c (rest G S v)
  let C := B.image (insert v)
  have hvB : ∀ b ∈ B, v ∉ b := fun b hb hvb =>
    ((mem_rest G).mp (((mem_fam G).mp hb).1 hvb)).1 rfl
  have hd : Disjoint A C := by
    rw [disjoint_left]
    intro x hx hxc
    obtain ⟨b, _, rfl⟩ := mem_image.mp hxc
    exact (notMem_erase v S) (((mem_fam G).mp hx).1 (mem_insert_self ..))
  have hsub : fam G c S ⊆ A ∪ C := by
    intro x hx
    obtain ⟨hxs, hxg⟩ := (mem_fam G).mp hx
    rw [mem_union]
    by_cases hxv : v ∈ x
    · right
      refine mem_image.mpr ⟨x.erase v, (mem_fam G).mpr ⟨?_, good_restrict G hxg (erase_subset ..)⟩,
        insert_erase hxv⟩
      intro y hy
      exact (mem_rest G).mpr ⟨ne_of_mem_erase hy, hxs (mem_of_mem_erase hy),
        free_nb G hxg hxv hcv y (mem_of_mem_erase hy)⟩
    · left
      exact (mem_fam G).mpr ⟨fun y hy => mem_erase.mpr ⟨fun h => hxv (h ▸ hy), hxs hy⟩, hxg⟩
  unfold zF
  calc ∑ x ∈ fam G c S, lam ^ x.card
      ≤ ∑ x ∈ A ∪ C, lam ^ x.card :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hlam _
    _ = ∑ x ∈ A, lam ^ x.card + ∑ x ∈ C, lam ^ x.card := sum_union hd
    _ = zF G c (S.erase v) lam + lam * zF G c (rest G S v) lam := by
        rw [sum_image_insert_pow hvB]; rfl

/-! ## Degree-sum drop lemmas for min-degree deletion -/

private lemma deg_erase (S : Finset V) (v : V) (hv : v ∈ S) :
    (∑ x ∈ S.erase v, (nb G (S.erase v) x).card) + 2 * (nb G S v).card =
      ∑ x ∈ S, (nb G S x).card := by
  have hsplit : ∑ x ∈ S, (nb G S x).card =
      (nb G S v).card + ∑ x ∈ S.erase v, (nb G S x).card := (add_sum_erase _ _ hv).symm
  have hdiff : ∑ x ∈ S.erase v, (nb G S x).card =
      (∑ x ∈ S.erase v, (nb G (S.erase v) x).card) + (nb G S v).card := by
    have hpt : ∀ x ∈ S.erase v, (nb G S x).card =
        (nb G (S.erase v) x).card + if G.Adj v x then 1 else 0 := by
      intro x hx
      by_cases hadj : G.Adj v x
      · rw [if_pos hadj]
        have hmem : v ∈ nb G S x := (mem_nb G).mpr ⟨hv, hadj.symm⟩
        have heq : (nb G S x).erase v = nb G (S.erase v) x := by
          ext y; simp only [mem_erase, mem_nb]; tauto
        rw [← heq, card_erase_add_one hmem]
      · rw [if_neg hadj, Nat.add_zero]
        congr 1
        ext y
        simp only [mem_nb, mem_erase]
        constructor
        · rintro ⟨hys, hxy⟩
          exact ⟨⟨fun h => hadj (h ▸ hxy.symm), hys⟩, hxy⟩
        · rintro ⟨⟨_, hys⟩, hxy⟩
          exact ⟨hys, hxy⟩
    rw [sum_congr rfl hpt, sum_add_distrib]
    congr 1
    rw [sum_boole]
    have hf : (S.erase v).filter (G.Adj v) = nb G S v := by
      ext y
      simp only [mem_filter, mem_erase, mem_nb]
      constructor
      · rintro ⟨⟨_, hys⟩, hvy⟩; exact ⟨hys, hvy⟩
      · rintro ⟨hys, hvy⟩; exact ⟨⟨fun h => G.irrefl (h ▸ hvy), hys⟩, hvy⟩
    rw [hf, Nat.cast_id]
  omega

private lemma deg_rest_min (S : Finset V) (v : V) (hv : v ∈ S)
    (hmin : ∀ u ∈ S, (nb G S v).card ≤ (nb G S u).card) :
    (∑ x ∈ rest G S v, (nb G (rest G S v) x).card) +
      (nb G S v).card * ((nb G S v).card + 1) ≤ ∑ x ∈ S, (nb G S x).card := by
  let N := insert v (nb G S v)
  have hNS : N ⊆ S := insert_subset hv (filter_subset _ _)
  have hNcard : N.card = (nb G S v).card + 1 := by
    rw [card_insert_of_notMem]
    intro hm
    exact G.irrefl ((mem_nb G).mp hm).2
  have hrest_eq : S \ N = rest G S v := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_nb, mem_rest, N]
    tauto
  have hpart : ∑ x ∈ S, (nb G S x).card =
      (∑ x ∈ N, (nb G S x).card) + ∑ x ∈ rest G S v, (nb G S x).card := by
    rw [← hrest_eq, add_comm, sum_sdiff hNS]
  have hNsum : (nb G S v).card * ((nb G S v).card + 1) ≤ ∑ x ∈ N, (nb G S x).card := by
    calc (nb G S v).card * ((nb G S v).card + 1)
        = N.card * (nb G S v).card := by rw [hNcard, mul_comm]
      _ = ∑ _x ∈ N, (nb G S v).card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ N, (nb G S x).card := sum_le_sum fun u hu => hmin u (hNS hu)
  have hRsum : ∑ x ∈ rest G S v, (nb G (rest G S v) x).card ≤
      ∑ x ∈ rest G S v, (nb G S x).card := by
    refine sum_le_sum fun x _ => card_le_card fun y hy => ?_
    obtain ⟨hyR, hxy⟩ := (mem_nb G).mp hy
    exact (mem_nb G).mpr ⟨((mem_rest G).mp hyR).2.1, hxy⟩
  omega

private lemma rest_card_eq (S : Finset V) (v : V) (hv : v ∈ S) :
    (rest G S v).card + ((nb G S v).card + 1) = S.card := by
  let N := insert v (nb G S v)
  have hNS : N ⊆ S := insert_subset hv (filter_subset _ _)
  have hNcard : N.card = (nb G S v).card + 1 := by
    rw [card_insert_of_notMem]
    intro hm
    exact G.irrefl ((mem_nb G).mp hm).2
  have hrest_eq : S \ N = rest G S v := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_nb, mem_rest, N]
    tauto
  have h := card_sdiff_add_card_eq_card hNS
  rw [hrest_eq, hNcard] at h
  exact h

/-! ## Theorem 1: Universal Hard-Core Independence Bound (all G, all lam >= 0) -/

private lemma hc_ind_step (d : ℕ) {lam : ℚ} (hlam : 0 ≤ lam) :
    (1 : ℚ) ≤ (1 + lam)⁻¹ * (1 + hcStep lam) ^ (2 * d) +
      lam * ((1 + lam)⁻¹) ^ (d + 1) * (1 + hcStep lam) ^ (d * (d + 1)) := by
  have ha : 0 < 1 + lam := by linarith
  have hu : 0 ≤ hcStep lam := by unfold hcStep; positivity
  have h1 : 1 + ((2 * d : ℕ) : ℚ) * hcStep lam ≤ (1 + hcStep lam) ^ (2 * d) :=
    bernoulli_ge (hcStep lam) (2 * d) (by linarith)
  have h2 : (1 : ℚ) ≤ (1 + hcStep lam) ^ (d * (d + 1)) := one_le_pow₀ (by linarith)
  have hinv : (1 + lam)⁻¹ = 1 + (-(lam / (1 + lam))) := by
    have hne : (1 + lam : ℚ) ≠ 0 := ne_of_gt ha
    apply mul_right_cancel₀ hne
    rw [inv_mul_cancel₀ hne]
    have hdiv : lam / (1 + lam) * (1 + lam) = lam := div_mul_cancel₀ lam hne
    linarith
  have hneg : -1 ≤ -(lam / (1 + lam)) := by
    have : lam / (1 + lam) ≤ 1 := (div_le_one ha).mpr (by linarith)
    linarith
  have h3 : 1 - (d : ℚ) * (lam / (1 + lam)) ≤ ((1 + lam)⁻¹) ^ d := by
    rw [hinv]
    have hb := bernoulli_ge (-(lam / (1 + lam))) d hneg
    linarith
  have hterm1 : (1 + lam)⁻¹ * (1 + ((2 * d : ℕ) : ℚ) * hcStep lam) ≤
      (1 + lam)⁻¹ * (1 + hcStep lam) ^ (2 * d) :=
    mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
  have hterm2a : lam * (1 + lam)⁻¹ * (1 - (d : ℚ) * (lam / (1 + lam))) ≤
      lam * ((1 + lam)⁻¹) ^ (d + 1) := by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hterm2b : lam * ((1 + lam)⁻¹) ^ (d + 1) ≤
      lam * ((1 + lam)⁻¹) ^ (d + 1) * (1 + hcStep lam) ^ (d * (d + 1)) :=
    le_mul_of_one_le_right (by positivity) h2
  have hsum_eq : (1 + lam)⁻¹ * (1 + ((2 * d : ℕ) : ℚ) * hcStep lam) +
      lam * (1 + lam)⁻¹ * (1 - (d : ℚ) * (lam / (1 + lam))) = 1 := by
    unfold hcStep
    have hne : (1 + lam : ℚ) ≠ 0 := ne_of_gt ha
    push_cast
    apply mul_right_cancel₀ hne
    apply mul_right_cancel₀ hne
    have h1a : (1 + lam)⁻¹ * (1 + lam) = 1 := inv_mul_cancel₀ hne
    have h2a : lam ^ 2 / (2 * (1 + lam)) * (1 + lam) = lam ^ 2 / 2 := by
      rw [div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hne, mul_one, ← div_eq_mul_inv]
    have h3a : lam / (1 + lam) * (1 + lam) = lam := div_mul_cancel₀ lam hne
    calc
      ((1 + lam)⁻¹ * (1 + 2 * (d : ℚ) * (lam ^ 2 / (2 * (1 + lam)))) +
          lam * (1 + lam)⁻¹ * (1 - (d : ℚ) * (lam / (1 + lam)))) *
          (1 + lam) * (1 + lam)
          = (1 + lam)⁻¹ * (1 + lam) *
              ((1 + lam) + 2 * (d : ℚ) * (lam ^ 2 / (2 * (1 + lam)) * (1 + lam))) +
            lam * ((1 + lam)⁻¹ * (1 + lam)) *
              ((1 + lam) - (d : ℚ) * (lam / (1 + lam) * (1 + lam))) := by ring
      _ = 1 * ((1 + lam) + 2 * (d : ℚ) * (lam ^ 2 / 2)) +
          lam * 1 * ((1 + lam) - (d : ℚ) * lam) := by rw [h1a, h2a, h3a]
      _ = 1 * (1 + lam) * (1 + lam) := by ring
  linarith

/-- Universal hard-core independent-set lower bound: for every finite simple graph `G[S]`
    and every `lam ≥ 0`, `Z_I(G, S; lam) ≥ (1 + lam)^|S| * (1 + lam^2 / (2(1+lam)))^{-2|E|}`. -/
theorem hc_ind_lower_bound (S : Finset V) {lam : ℚ} (hlam : 0 ≤ lam) :
    (1 + lam) ^ S.card * (hcBase lam) ^ (∑ v ∈ S, (nb G S v).card) ≤ zI G S lam := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [← hn, card_empty, zI_empty]; simp
    · obtain ⟨v, hv, hmin⟩ := exists_min_image S (fun u => (nb G S u).card) hne
      set d := (nb G S v).card
      set s := ∑ u ∈ S, (nb G S u).card
      have hcard_e : (S.erase v).card < n := by
        rw [← hn]; exact card_erase_lt_of_mem hv
      have hcard_r : (rest G S v).card < n := by
        have hrc := rest_card_eq G S v hv
        omega
      have ih_e := ih (S.erase v).card hcard_e (S.erase v) rfl
      have ih_r := ih (rest G S v).card hcard_r (rest G S v) rfl
      have hde : (∑ x ∈ S.erase v, (nb G (S.erase v) x).card) + 2 * d = s := deg_erase G S v hv
      have hdr : (∑ x ∈ rest G S v, (nb G (rest G S v) x).card) + d * (d + 1) ≤ s :=
        deg_rest_min G S v hv hmin
      have hrc : (rest G S v).card + (d + 1) = S.card := rest_card_eq G S v hv
      have hha : 0 < 1 + lam := by linarith
      have hu : 0 ≤ hcStep lam := by unfold hcStep; positivity
      have hb_pos : 0 < hcBase lam := by unfold hcBase; positivity
      have hb_le1 : hcBase lam ≤ 1 := by
        unfold hcBase
        exact inv_le_one_of_one_le₀ (by linarith)
      have hb_mul : (1 + hcStep lam) * hcBase lam = 1 := by
        unfold hcBase
        exact mul_inv_cancel₀ (by linarith)
      have h1 : (1 + lam) ^ S.card * (hcBase lam) ^ s *
          ((1 + lam)⁻¹ * (1 + hcStep lam) ^ (2 * d)) =
          (1 + lam) ^ (S.erase v).card *
            (hcBase lam) ^ (∑ u ∈ S.erase v, (nb G (S.erase v) u).card) := by
        have hce : (S.erase v).card + 1 = S.card := card_erase_add_one hv
        rw [← hce, ← hde, pow_succ, pow_add]
        have hinv_a : (1 + lam) * (1 + lam)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hha)
        have hinv_b : (hcBase lam) ^ (2 * d) * (1 + hcStep lam) ^ (2 * d) = 1 := by
          rw [← mul_pow, mul_comm, hb_mul, one_pow]
        calc
          (1 + lam) ^ (S.erase v).card * (1 + lam) *
              ((hcBase lam) ^ (∑ u ∈ S.erase v, (nb G (S.erase v) u).card) *
                (hcBase lam) ^ (2 * d)) *
              ((1 + lam)⁻¹ * (1 + hcStep lam) ^ (2 * d))
              = (1 + lam) ^ (S.erase v).card *
                (hcBase lam) ^ (∑ u ∈ S.erase v, (nb G (S.erase v) u).card) *
                ((1 + lam) * (1 + lam)⁻¹) *
                ((hcBase lam) ^ (2 * d) * (1 + hcStep lam) ^ (2 * d)) := by ring
          _ = (1 + lam) ^ (S.erase v).card *
              (hcBase lam) ^ (∑ u ∈ S.erase v, (nb G (S.erase v) u).card) := by
                rw [hinv_a, hinv_b]; ring
      have h2 : (1 + lam) ^ S.card * (hcBase lam) ^ s *
          (lam * ((1 + lam)⁻¹) ^ (d + 1) * (1 + hcStep lam) ^ (d * (d + 1))) ≤
          lam * ((1 + lam) ^ (rest G S v).card *
            (hcBase lam) ^ (∑ u ∈ rest G S v, (nb G (rest G S v) u).card)) := by
        have hs_split : (hcBase lam) ^ s ≤
            (hcBase lam) ^ (∑ u ∈ rest G S v, (nb G (rest G S v) u).card) *
              (hcBase lam) ^ (d * (d + 1)) := by
          rw [← pow_add]
          exact pow_le_pow_of_le_one hb_pos.le hb_le1 hdr
        have hinv_a : (1 + lam) ^ (d + 1) * ((1 + lam)⁻¹) ^ (d + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hha), one_pow]
        have hinv_b : (hcBase lam) ^ (d * (d + 1)) * (1 + hcStep lam) ^ (d * (d + 1)) = 1 := by
          rw [← mul_pow, mul_comm, hb_mul, one_pow]
        calc
          (1 + lam) ^ S.card * (hcBase lam) ^ s *
              (lam * ((1 + lam)⁻¹) ^ (d + 1) * (1 + hcStep lam) ^ (d * (d + 1)))
              ≤ (1 + lam) ^ S.card *
                ((hcBase lam) ^ (∑ u ∈ rest G S v, (nb G (rest G S v) u).card) *
                  (hcBase lam) ^ (d * (d + 1))) *
                (lam * ((1 + lam)⁻¹) ^ (d + 1) * (1 + hcStep lam) ^ (d * (d + 1))) := by
                  gcongr
          _ = lam * ((1 + lam) ^ (rest G S v).card *
                (hcBase lam) ^ (∑ u ∈ rest G S v, (nb G (rest G S v) u).card)) *
                ((1 + lam) ^ (d + 1) * ((1 + lam)⁻¹) ^ (d + 1)) *
                ((hcBase lam) ^ (d * (d + 1)) * (1 + hcStep lam) ^ (d * (d + 1))) := by
                  rw [← hrc, pow_add]; ring
          _ = lam * ((1 + lam) ^ (rest G S v).card *
                (hcBase lam) ^ (∑ u ∈ rest G S v, (nb G (rest G S v) u).card)) := by
                  rw [hinv_a, hinv_b]; ring
      have hstep := hc_ind_step d hlam
      have hW_nn : 0 ≤ (1 + lam) ^ S.card * (hcBase lam) ^ s := by positivity
      rw [← hn]
      calc
        (1 + lam) ^ S.card * (hcBase lam) ^ s
            = (1 + lam) ^ S.card * (hcBase lam) ^ s * 1 := by ring
        _ ≤ (1 + lam) ^ S.card * (hcBase lam) ^ s *
              ((1 + lam)⁻¹ * (1 + hcStep lam) ^ (2 * d) +
                lam * ((1 + lam)⁻¹) ^ (d + 1) * (1 + hcStep lam) ^ (d * (d + 1))) :=
              mul_le_mul_of_nonneg_left hstep hW_nn
        _ = (1 + lam) ^ S.card * (hcBase lam) ^ s *
              ((1 + lam)⁻¹ * (1 + hcStep lam) ^ (2 * d)) +
            (1 + lam) ^ S.card * (hcBase lam) ^ s *
              (lam * ((1 + lam)⁻¹) ^ (d + 1) * (1 + hcStep lam) ^ (d * (d + 1))) := by ring
        _ ≤ (1 + lam) ^ (S.erase v).card *
              (hcBase lam) ^ (∑ u ∈ S.erase v, (nb G (S.erase v) u).card) +
            lam * ((1 + lam) ^ (rest G S v).card *
              (hcBase lam) ^ (∑ u ∈ rest G S v, (nb G (rest G S v) u).card)) := by
              rw [h1]; linarith
        _ ≤ zI G (S.erase v) lam + lam * zI G (rest G S v) lam := by gcongr
        _ = zI G S lam := (zI_rec G S v hv lam).symm

/-! ## Theorem 2: Universal General-k Weighted Counting Lemma (all k >= 0, all lam >= 0) -/

/-- Universal weighted counting lemma for arbitrary `k : ℕ` and arbitrary `lam ≥ 0`:
    if every vertex has `d(v) ≤ c v + k`, then `Z_F(G, c, S; lam) ≤ hcRate k lam ^ (∑ c) * Z_I(G, S; lam)`. -/
theorem hc_weighted_counting_lemma (k : ℕ) (S : Finset V) (c : V → ℕ) {lam : ℚ}
    (hlam : 0 ≤ lam) (hdeg : ∀ v ∈ S, (nb G S v).card ≤ c v + k) :
    zF G c S lam ≤ (hcRate k lam) ^ (∑ v ∈ S, c v) * zI G S lam := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hz : ∃ v ∈ S, c v = 0
    · obtain ⟨v, hv, hcv⟩ := hz
      have hcard_e : (S.erase v).card < n := by rw [← hn]; exact card_erase_lt_of_mem hv
      have hcard_r : (rest G S v).card < n := by
        have hrc := rest_card_eq G S v hv; omega
      have hdeg_e : ∀ u ∈ S.erase v, (nb G (S.erase v) u).card ≤ c u + k := fun u hu =>
        le_trans (card_le_card fun y hy => (mem_nb G).mpr
          ⟨mem_of_mem_erase ((mem_nb G).mp hy).1, ((mem_nb G).mp hy).2⟩)
          (hdeg u (mem_of_mem_erase hu))
      have hdeg_r : ∀ u ∈ rest G S v, (nb G (rest G S v) u).card ≤ c u + k := fun u hu =>
        le_trans (card_le_card fun y hy => (mem_nb G).mpr
          ⟨((mem_rest G).mp ((mem_nb G).mp hy).1).2.1, ((mem_nb G).mp hy).2⟩)
          (hdeg u ((mem_rest G).mp hu).2.1)
      have ih_e := ih (S.erase v).card hcard_e (S.erase v) hdeg_e rfl
      have ih_r := ih (rest G S v).card hcard_r (rest G S v) hdeg_r rfl
      have ht1 : 1 ≤ hcRate k lam := by
        unfold hcRate
        have hs_nn : 0 ≤ hcStep lam := by unfold hcStep; positivity
        exact one_le_pow₀ (by linarith)
      have hce_le : ∑ u ∈ S.erase v, c u ≤ ∑ u ∈ S, c u :=
        sum_le_sum_of_subset (erase_subset v S)
      have hcr_le : ∑ u ∈ rest G S v, c u ≤ ∑ u ∈ S, c u :=
        sum_le_sum_of_subset fun u hu => ((mem_rest G).mp hu).2.1
      have hpe : (hcRate k lam) ^ (∑ u ∈ S.erase v, c u) ≤ (hcRate k lam) ^ (∑ u ∈ S, c u) :=
        pow_le_pow_right₀ ht1 hce_le
      have hpr : (hcRate k lam) ^ (∑ u ∈ rest G S v, c u) ≤ (hcRate k lam) ^ (∑ u ∈ S, c u) :=
        pow_le_pow_right₀ ht1 hcr_le
      have hzie := zI_nonneg G (S.erase v) hlam
      have hzir := zI_nonneg G (rest G S v) hlam
      calc
        zF G c S lam
            ≤ zF G c (S.erase v) lam + lam * zF G c (rest G S v) lam :=
              zF_zero_rec G c S v hv hcv hlam
        _ ≤ (hcRate k lam) ^ (∑ u ∈ S.erase v, c u) * zI G (S.erase v) lam +
            lam * ((hcRate k lam) ^ (∑ u ∈ rest G S v, c u) * zI G (rest G S v) lam) := by
              gcongr
        _ ≤ (hcRate k lam) ^ (∑ u ∈ S, c u) * zI G (S.erase v) lam +
            lam * ((hcRate k lam) ^ (∑ u ∈ S, c u) * zI G (rest G S v) lam) := by
              gcongr
        _ = (hcRate k lam) ^ (∑ u ∈ S, c u) *
            (zI G (S.erase v) lam + lam * zI G (rest G S v) lam) := by ring
        _ = (hcRate k lam) ^ (∑ u ∈ S, c u) * zI G S lam := by rw [← zI_rec G S v hv lam]
    · push Not at hz
      have hc1 : ∀ v ∈ S, 1 ≤ c v := fun v hv => Nat.pos_of_ne_zero (hz v hv)
      have hC_ge : S.card ≤ ∑ v ∈ S, c v := by
        calc S.card = ∑ _v ∈ S, 1 := by simp
          _ ≤ ∑ v ∈ S, c v := sum_le_sum hc1
      have hs_le : ∑ v ∈ S, (nb G S v).card ≤ (k + 1) * ∑ v ∈ S, c v := by
        calc ∑ v ∈ S, (nb G S v).card
            ≤ ∑ v ∈ S, (c v + k) := sum_le_sum hdeg
          _ = (∑ v ∈ S, c v) + S.card * k := by rw [sum_add_distrib, sum_const, smul_eq_mul]
          _ ≤ (∑ v ∈ S, c v) + (∑ v ∈ S, c v) * k := by gcongr
          _ = (k + 1) * ∑ v ∈ S, c v := by ring
      have hs_nn : 0 ≤ hcStep lam := by unfold hcStep; positivity
      have hb_pos : 0 < hcBase lam := by unfold hcBase; positivity
      have hb_le1 : hcBase lam ≤ 1 := by
        unfold hcBase
        exact inv_le_one_of_one_le₀ (by linarith)
      have htb : hcRate k lam * (hcBase lam) ^ (k + 1) = 1 := by
        unfold hcRate hcBase
        rw [← mul_pow, mul_inv_cancel₀ (by unfold hcStep; positivity), one_pow]
      have hlb := hc_ind_lower_bound G S hlam
      have hub := zF_le_one_add_pow G c S hlam
      have hpow_b : (hcBase lam) ^ ((k + 1) * ∑ v ∈ S, c v) ≤
          (hcBase lam) ^ (∑ v ∈ S, (nb G S v).card) :=
        pow_le_pow_of_le_one hb_pos.le hb_le1 hs_le
      have htr : (hcRate k lam) ^ (∑ v ∈ S, c v) * (hcBase lam) ^ ((k + 1) * ∑ v ∈ S, c v) = 1 := by
        rw [pow_mul, ← mul_pow, htb, one_pow]
      calc
        zF G c S lam
            ≤ (1 + lam) ^ S.card := hub
        _ = (1 + lam) ^ S.card *
              ((hcRate k lam) ^ (∑ v ∈ S, c v) * (hcBase lam) ^ ((k + 1) * ∑ v ∈ S, c v)) := by
              rw [htr, mul_one]
        _ = (hcRate k lam) ^ (∑ v ∈ S, c v) *
              ((1 + lam) ^ S.card * (hcBase lam) ^ ((k + 1) * ∑ v ∈ S, c v)) := by ring
        _ ≤ (hcRate k lam) ^ (∑ v ∈ S, c v) *
              ((1 + lam) ^ S.card * (hcBase lam) ^ (∑ v ∈ S, (nb G S v).card)) := by
              have hrt_nn : 0 ≤ (hcRate k lam) ^ (∑ v ∈ S, c v) := by
                unfold hcRate hcStep; positivity
              have ha_nn : 0 ≤ (1 + lam) ^ S.card := by positivity
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_b ha_nn) hrt_nn
        _ ≤ (hcRate k lam) ^ (∑ v ∈ S, c v) * zI G S lam := by
              have hrt_nn : 0 ≤ (hcRate k lam) ^ (∑ v ∈ S, c v) := by
                unfold hcRate hcStep; positivity
              exact mul_le_mul_of_nonneg_left hlb hrt_nn

/-- Universal `m`-dependent set bound for every graph with maximum degree `Δ ≤ m + k`
    and every `lam ≥ 0`. -/
theorem hc_k_dependent_set_bound (k m : ℕ) (S : Finset V) {lam : ℚ} (hlam : 0 ≤ lam)
    (hmax : ∀ v ∈ S, (nb G S v).card ≤ m + k) :
    zF G (fun _ => m) S lam ≤ (hcRate k lam) ^ (m * S.card) * zI G S lam := by
  have h := hc_weighted_counting_lemma G k S (fun _ => m) hlam hmax
  simpa [sum_const, smul_eq_mul, mul_comm] using h

/-! ## Theorem 3: Deficient-Vertex Restoration and General-k Comparison -/

lemma zI_erase_le_pow_rest (S : Finset V) (v : V) (_hv : v ∈ S) {lam : ℚ} (hlam : 0 ≤ lam) :
    zI G (S.erase v) lam ≤ (1 + lam) ^ (nb G S v).card * zI G (rest G S v) lam := by
  let N := nb G S v
  let R := fam G (fun _ => 0) (rest G S v)
  let P := N.powerset
  let f : Finset V × Finset V → Finset V := fun p => p.1 ∪ p.2
  have hdisj : ∀ p ∈ R ×ˢ P, Disjoint p.1 p.2 := by
    rintro ⟨B, C⟩ hp
    rw [mem_product] at hp
    rw [disjoint_left]
    intro x hxB hxC
    have hxR := ((mem_fam G).mp hp.1).1 hxB
    have hxN := mem_powerset.mp hp.2 hxC
    exact ((mem_rest G).mp hxR).2.2 ((mem_nb G).mp hxN).2
  have hinj : Set.InjOn f ↑(R ×ˢ P) := by
    rintro ⟨B1, C1⟩ h1 ⟨B2, C2⟩ h2 heq
    simp only [mem_coe] at h1 h2
    have hd1 := hdisj _ h1
    have hd2 := hdisj _ h2
    have hB1R : B1 ⊆ rest G S v := ((mem_fam G).mp (mem_product.mp h1).1).1
    have hB2R : B2 ⊆ rest G S v := ((mem_fam G).mp (mem_product.mp h2).1).1
    have hC1N : C1 ⊆ N := mem_powerset.mp (mem_product.mp h1).2
    have hC2N : C2 ⊆ N := mem_powerset.mp (mem_product.mp h2).2
    have hB : B1 = B2 := by
      ext x
      have hx : x ∈ B1 ∪ C1 ↔ x ∈ B2 ∪ C2 := by rw [show B1 ∪ C1 = B2 ∪ C2 from heq]
      constructor
      · intro hx1
        have hxN : x ∉ N := fun h => ((mem_rest G).mp (hB1R hx1)).2.2 ((mem_nb G).mp h).2
        rcases mem_union.mp (hx.mp (mem_union_left C1 hx1)) with h | h
        · exact h
        · exact absurd (hC2N h) hxN
      · intro hx2
        have hxN : x ∉ N := fun h => ((mem_rest G).mp (hB2R hx2)).2.2 ((mem_nb G).mp h).2
        rcases mem_union.mp (hx.mpr (mem_union_left C2 hx2)) with h | h
        · exact h
        · exact absurd (hC1N h) hxN
    have hC : C1 = C2 := by
      ext x
      have hx : x ∈ B1 ∪ C1 ↔ x ∈ B2 ∪ C2 := by rw [show B1 ∪ C1 = B2 ∪ C2 from heq]
      constructor
      · intro hx1
        have hxN : x ∈ N := hC1N hx1
        rcases mem_union.mp (hx.mp (mem_union_right B1 hx1)) with h | h
        · exact absurd ((mem_nb G).mp hxN).2 ((mem_rest G).mp (hB2R h)).2.2
        · exact h
      · intro hx2
        have hxN : x ∈ N := hC2N hx2
        rcases mem_union.mp (hx.mpr (mem_union_right B2 hx2)) with h | h
        · exact absurd ((mem_nb G).mp hxN).2 ((mem_rest G).mp (hB1R h)).2.2
        · exact h
    exact Prod.ext hB hC
  have hsub : fam G (fun _ => 0) (S.erase v) ⊆ (R ×ˢ P).image f := by
    intro A hA
    obtain ⟨hAe, hAg⟩ := (mem_fam G).mp hA
    refine mem_image.mpr ⟨(A \ N, A ∩ N), mem_product.mpr ⟨?_, ?_⟩, sdiff_union_inter A N⟩
    · refine (mem_fam G).mpr ⟨?_, good_restrict G hAg sdiff_subset⟩
      intro x hx
      obtain ⟨hxA, hxN⟩ := mem_sdiff.mp hx
      obtain ⟨hne, hxS⟩ := mem_erase.mp (hAe hxA)
      exact (mem_rest G).mpr ⟨hne, hxS, fun hadj => hxN ((mem_nb G).mpr ⟨hxS, hadj⟩)⟩
    · exact mem_powerset.mpr inter_subset_right
  calc
    zI G (S.erase v) lam
        ≤ ∑ A ∈ (R ×ˢ P).image f, lam ^ A.card :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hlam _
    _ = ∑ p ∈ R ×ˢ P, lam ^ (p.1 ∪ p.2).card := sum_image hinj
    _ = ∑ p ∈ R ×ˢ P, lam ^ p.1.card * lam ^ p.2.card := by
          refine sum_congr rfl fun p hp => ?_
          rw [card_union_of_disjoint (hdisj p hp), pow_add]
    _ = (∑ B ∈ R, lam ^ B.card) * (∑ C ∈ P, lam ^ C.card) := by
          rw [sum_product, sum_mul]
          refine sum_congr rfl fun B _ => ?_
          dsimp only; rw [← mul_sum]
    _ = (1 + lam) ^ (nb G S v).card * zI G (rest G S v) lam := by
          rw [sum_powerset_pow_card N lam, mul_comm]; rfl

lemma hc_restore_one (S : Finset V) (v : V) (hv : v ∈ S) {lam : ℚ} (hlam : 0 ≤ lam) :
    (1 + lam / (1 + lam) ^ (nb G S v).card) * zI G (S.erase v) lam ≤ zI G S lam := by
  have ha_pos : 0 < (1 + lam) ^ (nb G S v).card := by positivity
  have hle := zI_erase_le_pow_rest G S v hv hlam
  have hdiv : zI G (S.erase v) lam / (1 + lam) ^ (nb G S v).card ≤ zI G (rest G S v) lam :=
    (div_le_iff₀' ha_pos).mpr hle
  rw [zI_rec G S v hv lam]
  have hmul : lam / (1 + lam) ^ (nb G S v).card * zI G (S.erase v) lam ≤
      lam * zI G (rest G S v) lam := by
    have heq : lam / (1 + lam) ^ (nb G S v).card * zI G (S.erase v) lam =
        lam * (zI G (S.erase v) lam / (1 + lam) ^ (nb G S v).card) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hdiv hlam
  linarith

/-- Key algebraic restoration inequality: for every `k ≥ 1`, `0 ≤ j < k`, and
    `0 < lam ≤ 2 / ((k + 1) * (k + 2))`, `hcRate k lam ^ (k - j) < 1 + lam / (1 + lam) ^ j`. -/
lemma hc_restore_step_ineq {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) {lam : ℚ}
    (hlam_pos : 0 < lam) (hlam_ub : lam ≤ 2 / (((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ))) :
    (hcRate k lam) ^ (k - j) < 1 + lam / (1 + lam) ^ j := by
  set M : ℕ := (k + 1) * (k - j)
  set u : ℚ := hcStep lam
  have ha : 0 < 1 + lam := by linarith
  have hu_nn : 0 ≤ u := by unfold u hcStep; positivity
  have hkd : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) := by positivity
  have hlam_mul : (((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ)) * lam ≤ 2 := by
    have h := (le_div_iff₀ hkd).mp hlam_ub
    linarith
  have hlin_nat : M + 2 * j < (k + 1) * (k + 2) := by
    have hkj : (k + 1) * (k - j) + (k + 1) * j = (k + 1) * k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hjk)]
    have h2 : 2 * j ≤ (k + 1) * j := Nat.mul_le_mul_right j (by omega)
    have h3 : (k + 1) * k < (k + 1) * (k + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hlin_q : ((M : ℚ) + 2 * (j : ℚ)) * lam < 2 := by
    have hlt : ((M : ℚ) + 2 * (j : ℚ)) < ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) := by
      exact_mod_cast hlin_nat
    have hmul := mul_lt_mul_of_pos_right hlt hlam_pos
    linarith
  have hjl_lt1 : (j : ℚ) * lam < 1 := by
    have : (0 : ℚ) ≤ (M : ℚ) * lam := by positivity
    linarith
  have hMu_lt1 : (M : ℚ) * u < 1 := by
    have hMlam : (M : ℚ) * lam < 2 := by
      have : (0 : ℚ) ≤ 2 * (j : ℚ) * lam := by positivity
      linarith
    have hlam2 : lam < 2 * (1 + lam) := by linarith
    have hprod : (M : ℚ) * lam ^ 2 < 2 * (1 + lam) := by
      have h1 : (M : ℚ) * lam < 2 := hMlam
      have h2 : lam < 1 + lam := by linarith
      nlinarith
    have : (M : ℚ) * (lam ^ 2 / (2 * (1 + lam))) < 1 := by
      rw [← mul_div_assoc, div_lt_one (by positivity)]
      exact hprod
    exact this
  have hpow_ub : (hcRate k lam) ^ (k - j) ≤ (1 - (M : ℚ) * u)⁻¹ := by
    unfold hcRate
    rw [← pow_mul]
    exact one_add_pow_le_inv hu_nn hMu_lt1
  have hpow_j : (1 + lam) ^ j ≤ (1 - (j : ℚ) * lam)⁻¹ :=
    one_add_pow_le_inv hlam_pos.le hjl_lt1
  have hrhs_lb : 1 + lam * (1 - (j : ℚ) * lam) ≤ 1 + lam / (1 + lam) ^ j := by
    have h1 : 1 - (j : ℚ) * lam ≤ ((1 + lam) ^ j)⁻¹ := by
      have hpos_j : 0 < 1 - (j : ℚ) * lam := by linarith
      have hpos_p : 0 < (1 + lam) ^ j := by positivity
      rw [le_inv_comm₀ hpos_j hpos_p]
      exact hpow_j
    have h2 : lam * (1 - (j : ℚ) * lam) ≤ lam / (1 + lam) ^ j := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left h1 hlam_pos.le
    linarith
  have hmid : (1 - (M : ℚ) * u)⁻¹ < 1 + lam * (1 - (j : ℚ) * lam) := by
    have hpos_Mu : 0 < 1 - (M : ℚ) * u := by linarith
    have h1jl : 0 < 1 - (j : ℚ) * lam := by linarith
    have hpos_R : 0 < 1 + lam * (1 - (j : ℚ) * lam) := by positivity
    rw [inv_lt_comm₀ hpos_Mu hpos_R]
    -- Need: 1 < (1 + lam * (1 - j * lam)) * (1 - M * u)
    -- Equivalent to: M * u * (1 + lam * (1 - j * lam)) < lam * (1 - j * lam)
    have hstep1 : 1 + lam * (1 - (j : ℚ) * lam) ≤ 1 + lam := by
      have hjlam2 : 0 ≤ (j : ℚ) * lam ^ 2 := by positivity
      linarith
    have hMu_nn : 0 ≤ (M : ℚ) * u := by positivity
    have hstep2 : (M : ℚ) * u * (1 + lam * (1 - (j : ℚ) * lam)) ≤
        (M : ℚ) * u * (1 + lam) := mul_le_mul_of_nonneg_left hstep1 hMu_nn
    have hstep3 : (M : ℚ) * u * (1 + lam) = (M : ℚ) * lam ^ 2 / 2 := by
      unfold u hcStep
      have hne : (1 + lam : ℚ) ≠ 0 := ne_of_gt ha
      calc
        (M : ℚ) * (lam ^ 2 / (2 * (1 + lam))) * (1 + lam)
            = (M : ℚ) * (lam ^ 2 / 2) * ((1 + lam)⁻¹ * (1 + lam)) := by
              rw [div_eq_mul_inv, mul_inv]; ring
        _ = (M : ℚ) * lam ^ 2 / 2 := by rw [inv_mul_cancel₀ hne]; ring
    have hstep4 : (M : ℚ) * lam ^ 2 / 2 < lam * (1 - (j : ℚ) * lam) := by
      have hMl : (M : ℚ) * lam < 2 * (1 - (j : ℚ) * lam) := by linarith
      nlinarith
    have hkey : (M : ℚ) * u * (1 + lam * (1 - (j : ℚ) * lam)) < lam * (1 - (j : ℚ) * lam) :=
      lt_of_le_of_lt (hstep3 ▸ hstep2) hstep4
    have hmul_gt : 1 < (1 - (M : ℚ) * u) * (1 + lam * (1 - (j : ℚ) * lam)) := by linarith
    exact (inv_lt_iff_one_lt_mul₀ hpos_R).mpr hmul_gt
  linarith

private lemma demand_eq_zF (S : Finset V) (r : V → ℕ) (lam : ℚ) :
    let H := S.filter (fun v => r v ≤ (nb G S v).card)
    let c := fun v => (nb G S v).card - r v
    zD G S r lam = zF G c H lam := by
  intro H c
  let f : Finset V → Finset V := fun D => S \ D
  have hinj : Set.InjOn f ↑(demandSets G S r) := by
    intro D1 h1 D2 h2 heq
    have h1s : D1 ⊆ S := mem_powerset.mp (mem_filter.mp (mem_coe.mp h1)).1
    have h2s : D2 ⊆ S := mem_powerset.mp (mem_filter.mp (mem_coe.mp h2)).1
    have := congrArg (fun X => S \ X) heq
    simpa [f, Finset.sdiff_sdiff_eq_self h1s, Finset.sdiff_sdiff_eq_self h2s] using this
  have himg : (demandSets G S r).image f = fam G c H := by
    ext X
    simp only [mem_image, demandSets, mem_filter, mem_powerset, mem_fam, Good, f, H, c]
    constructor
    · rintro ⟨D, ⟨hDS, hdom⟩, rfl⟩
      have hXH : S \ D ⊆ S.filter (fun v => r v ≤ (nb G S v).card) := by
        intro v hv
        refine mem_filter.mpr ⟨(mem_sdiff.mp hv).1, le_trans (hdom v hv) ?_⟩
        exact card_le_card fun u hu => (mem_nb G).mpr ⟨hDS ((mem_nb G).mp hu).1, ((mem_nb G).mp hu).2⟩
      refine ⟨hXH, fun v hv => ?_⟩
      have hpart : (nb G (S \ D) v).card + (nb G D v).card = (nb G S v).card := by
        have hu : nb G (S \ D) v ∪ nb G D v = nb G S v := by
          ext u; simp only [mem_union, mem_nb, mem_sdiff]
          constructor
          · rintro (⟨⟨huS, _⟩, hadj⟩ | ⟨huD, hadj⟩)
            · exact ⟨huS, hadj⟩
            · exact ⟨hDS huD, hadj⟩
          · rintro ⟨huS, hadj⟩
            by_cases huD : u ∈ D
            · exact Or.inr ⟨huD, hadj⟩
            · exact Or.inl ⟨⟨huS, huD⟩, hadj⟩
        have hd : Disjoint (nb G (S \ D) v) (nb G D v) := by
          rw [disjoint_left]; intro u hu1 hu2
          exact (mem_sdiff.mp ((mem_nb G).mp hu1).1).2 ((mem_nb G).mp hu2).1
        rw [← card_union_of_disjoint hd, hu]
      have hdv := hdom v hv
      omega
    · rintro ⟨hXH, hXg⟩
      have hXS : X ⊆ S := fun v hv => (mem_filter.mp (hXH hv)).1
      refine ⟨S \ X, ⟨sdiff_subset, fun v hv => ?_⟩, Finset.sdiff_sdiff_eq_self hXS⟩
      rw [Finset.sdiff_sdiff_eq_self hXS] at hv
      have hpart : (nb G X v).card + (nb G (S \ X) v).card = (nb G S v).card := by
        have hu : nb G X v ∪ nb G (S \ X) v = nb G S v := by
          ext u; simp only [mem_union, mem_nb, mem_sdiff]
          constructor
          · rintro (⟨huX, hadj⟩ | ⟨⟨huS, _⟩, hadj⟩)
            · exact ⟨hXS huX, hadj⟩
            · exact ⟨huS, hadj⟩
          · rintro ⟨huS, hadj⟩
            by_cases huX : u ∈ X
            · exact Or.inl ⟨huX, hadj⟩
            · exact Or.inr ⟨⟨huS, huX⟩, hadj⟩
        have hd : Disjoint (nb G X v) (nb G (S \ X) v) := by
          rw [disjoint_left]; intro u hu1 hu2
          exact (mem_sdiff.mp ((mem_nb G).mp hu2).1).2 ((mem_nb G).mp hu1).1
        rw [← card_union_of_disjoint hd, hu]
      have hrle := (mem_filter.mp (hXH hv)).2
      have hle := hXg v hv
      omega
  unfold zD zF
  rw [← himg, sum_image hinj]

private lemma restore_many (k : ℕ) (hk : 1 ≤ k) (S : Finset V) (r : V → ℕ)
    (hr : ∀ v ∈ S, r v ≤ k) {lam : ℚ} (hlam_pos : 0 < lam)
    (hlam_ub : lam ≤ 2 / (((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ)))
    (T : Finset V) (hTS : T ⊆ S)
    (hdef : ∀ v ∈ S \ T, (nb G S v).card < r v) :
    (hcRate k lam) ^ (∑ v ∈ S \ T, (r v - (nb G S v).card)) * zI G T lam ≤ zI G S lam ∧
    ((S \ T).Nonempty →
      (hcRate k lam) ^ (∑ v ∈ S \ T, (r v - (nb G S v).card)) * zI G T lam < zI G S lam) := by
  induction hn : (S \ T).card generalizing T with
  | zero =>
    have hST : S \ T = ∅ := card_eq_zero.mp hn
    have hTeq : T = S := Subset.antisymm hTS (sdiff_eq_empty_iff_subset.mp hST)
    subst hTeq
    simp
  | succ m ih =>
    have hne : (S \ T).Nonempty := card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    have hvS : v ∈ S := (mem_sdiff.mp hv).1
    have hvT : v ∉ T := (mem_sdiff.mp hv).2
    let T' := insert v T
    have hT'S : T' ⊆ S := insert_subset hvS hTS
    have hsdiff : S \ T' = (S \ T).erase v := by
      ext u; simp only [mem_sdiff, mem_erase, mem_insert, T']; tauto
    have hcard' : (S \ T').card = m := by
      rw [hsdiff, card_erase_of_mem hv, hn]; simp
    have hdef' : ∀ u ∈ S \ T', (nb G S u).card < r u := fun u hu => by
      rw [hsdiff] at hu
      exact hdef u (mem_of_mem_erase hu)
    obtain ⟨ih_le, _⟩ := ih T' hT'S hdef' hcard'
    have hT_eq : T'.erase v = T := erase_insert hvT
    have hrest1 := hc_restore_one G T' v (mem_insert_self v T) hlam_pos.le
    rw [hT_eq] at hrest1
    have hj_le : (nb G T' v).card ≤ (nb G S v).card :=
      card_le_card fun u hu => (mem_nb G).mpr ⟨hT'S ((mem_nb G).mp hu).1, ((mem_nb G).mp hu).2⟩
    have hdv_lt : (nb G S v).card < r v := hdef v hv
    have hr_le : r v ≤ k := hr v hvS
    have hjk : (nb G S v).card < k := lt_of_lt_of_le hdv_lt hr_le
    have hstep := hc_restore_step_ineq hk hjk hlam_pos hlam_ub
    have ht1 : 1 ≤ hcRate k lam := by
      unfold hcRate
      have hs_nn : 0 ≤ hcStep lam := by unfold hcStep; positivity
      exact one_le_pow₀ (by linarith)
    have hpow_le : (hcRate k lam) ^ (r v - (nb G S v).card) ≤ (hcRate k lam) ^ (k - (nb G S v).card) :=
      pow_le_pow_right₀ ht1 (Nat.sub_le_sub_right hr_le _)
    have hfrac_le : lam / (1 + lam) ^ (nb G S v).card ≤ lam / (1 + lam) ^ (nb G T' v).card := by
      have ha1 : (1 : ℚ) ≤ 1 + lam := by linarith
      have hden : (1 + lam) ^ (nb G T' v).card ≤ (1 + lam) ^ (nb G S v).card :=
        pow_le_pow_right₀ ha1 hj_le
      exact div_le_div_of_nonneg_left hlam_pos.le (by positivity) hden
    have hstrict_v : (hcRate k lam) ^ (r v - (nb G S v).card) <
        1 + lam / (1 + lam) ^ (nb G T' v).card := by linarith
    have hzI_pos := zI_pos G T hlam_pos.le
    have hmul_strict : (hcRate k lam) ^ (r v - (nb G S v).card) * zI G T lam < zI G T' lam :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hstrict_v hzI_pos) hrest1
    have hsum_eq : ∑ u ∈ S \ T, (r u - (nb G S u).card) =
        (r v - (nb G S v).card) + ∑ u ∈ S \ T', (r u - (nb G S u).card) := by
      rw [hsdiff]
      exact (add_sum_erase (S \ T) (fun u => r u - (nb G S u).card) hv).symm
    have ht_pos : 0 < (hcRate k lam) ^ (∑ u ∈ S \ T', (r u - (nb G S u).card)) := by
      unfold hcRate hcStep; positivity
    have hfinal : (hcRate k lam) ^ (∑ u ∈ S \ T, (r u - (nb G S u).card)) * zI G T lam <
        zI G S lam := by
      rw [hsum_eq, pow_add]
      calc
        (hcRate k lam) ^ (r v - (nb G S v).card) *
            (hcRate k lam) ^ (∑ u ∈ S \ T', (r u - (nb G S u).card)) * zI G T lam
            = (hcRate k lam) ^ (∑ u ∈ S \ T', (r u - (nb G S u).card)) *
                ((hcRate k lam) ^ (r v - (nb G S v).card) * zI G T lam) := by ring
        _ < (hcRate k lam) ^ (∑ u ∈ S \ T', (r u - (nb G S u).card)) * zI G T' lam :=
              mul_lt_mul_of_pos_left hmul_strict ht_pos
        _ ≤ zI G S lam := ih_le
    exact ⟨hfinal.le, fun _ => hfinal⟩

/-- **Universal General-k Exponential Hard-Core Bound (all `k ≥ 1`, all `0 < lam ≤ 2/((k+1)(k+2))`):**
    for any finite graph `G[S]` and demands `0 ≤ r v ≤ k`,
    `t^(∑ r) * Z_D(G, S, r; lam) ≤ t^(2|E|) * Z_I(G, S; lam)`,
    strictly whenever some vertex has `d(v) < r v`. -/
theorem hc_demand_bound (k : ℕ) (hk : 1 ≤ k) (S : Finset V) (r : V → ℕ)
    (hr : ∀ v ∈ S, r v ≤ k) {lam : ℚ} (hlam_pos : 0 < lam)
    (hlam_ub : lam ≤ 2 / (((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ))) :
    (hcRate k lam) ^ (∑ v ∈ S, r v) * zD G S r lam ≤
      (hcRate k lam) ^ (∑ v ∈ S, (nb G S v).card) * zI G S lam ∧
    ((∃ v ∈ S, (nb G S v).card < r v) →
      (hcRate k lam) ^ (∑ v ∈ S, r v) * zD G S r lam <
        (hcRate k lam) ^ (∑ v ∈ S, (nb G S v).card) * zI G S lam) := by
  let H := S.filter (fun v => r v ≤ (nb G S v).card)
  let L := S \ H
  let c := fun v => (nb G S v).card - r v
  have hHS : H ⊆ S := filter_subset _ _
  have hdegH : ∀ v ∈ H, (nb G H v).card ≤ c v + k := by
    intro v hv
    have hvS : v ∈ S := hHS hv
    have hrv : r v ≤ (nb G S v).card := (mem_filter.mp hv).2
    have hle : (nb G H v).card ≤ (nb G S v).card :=
      card_le_card fun u hu => (mem_nb G).mpr ⟨hHS ((mem_nb G).mp hu).1, ((mem_nb G).mp hu).2⟩
    have hrk := hr v hvS
    dsimp only [c]
    omega
  have hcount : zD G S r lam ≤ (hcRate k lam) ^ (∑ v ∈ H, c v) * zI G H lam := by
    rw [demand_eq_zF G S r lam]
    exact hc_weighted_counting_lemma G k H c hlam_pos.le hdegH
  have hdefL : ∀ v ∈ L, (nb G S v).card < r v := by
    intro v hv
    obtain ⟨hvS, hvH⟩ := mem_sdiff.mp hv
    simp only [H, mem_filter, not_and, not_le] at hvH
    exact hvH hvS
  obtain ⟨hrest_le, hrest_lt⟩ := restore_many G k hk S r hr hlam_pos hlam_ub H hHS hdefL
  have hbalance : (∑ v ∈ S, r v) + (∑ v ∈ H, c v) =
      (∑ v ∈ S, (nb G S v).card) + (∑ v ∈ L, (r v - (nb G S v).card)) := by
    have hsplit_r : ∑ v ∈ S, r v = (∑ v ∈ H, r v) + ∑ v ∈ L, r v := by
      rw [← sum_sdiff hHS, add_comm]
    have hsplit_d : ∑ v ∈ S, (nb G S v).card =
        (∑ v ∈ H, (nb G S v).card) + ∑ v ∈ L, (nb G S v).card := by
      rw [← sum_sdiff hHS, add_comm]
    have hH_eq : (∑ v ∈ H, r v) + (∑ v ∈ H, c v) = ∑ v ∈ H, (nb G S v).card := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have hrv := (mem_filter.mp hv).2
      dsimp only [c]; omega
    have hL_eq : (∑ v ∈ L, (nb G S v).card) + (∑ v ∈ L, (r v - (nb G S v).card)) =
        ∑ v ∈ L, r v := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have hlt := hdefL v hv
      omega
    omega
  set t := hcRate k lam
  have ht_pos : 0 < t := by unfold t hcRate hcStep; positivity
  have hR_pos : 0 < t ^ (∑ v ∈ S, r v) := pow_pos ht_pos _
  have hD_pos : 0 < t ^ (∑ v ∈ S, (nb G S v).card) := pow_pos ht_pos _
  have hcore_le : t ^ (∑ v ∈ S, r v) * zD G S r lam ≤
      t ^ (∑ v ∈ S, (nb G S v).card) * zI G S lam := by
    calc
      t ^ (∑ v ∈ S, r v) * zD G S r lam
          ≤ t ^ (∑ v ∈ S, r v) * (t ^ (∑ v ∈ H, c v) * zI G H lam) :=
            mul_le_mul_of_nonneg_left hcount hR_pos.le
      _ = t ^ ((∑ v ∈ S, r v) + (∑ v ∈ H, c v)) * zI G H lam := by rw [pow_add]; ring
      _ = t ^ ((∑ v ∈ S, (nb G S v).card) + (∑ v ∈ L, (r v - (nb G S v).card))) * zI G H lam := by
            rw [hbalance]
      _ = t ^ (∑ v ∈ S, (nb G S v).card) *
            (t ^ (∑ v ∈ L, (r v - (nb G S v).card)) * zI G H lam) := by rw [pow_add]; ring
      _ ≤ t ^ (∑ v ∈ S, (nb G S v).card) * zI G S lam :=
            mul_le_mul_of_nonneg_left hrest_le hD_pos.le
  refine ⟨hcore_le, fun hex => ?_⟩
  obtain ⟨v, hvS, hlt⟩ := hex
  have hvL : v ∈ L := mem_sdiff.mpr ⟨hvS, fun hvH => not_le.mpr hlt (mem_filter.mp hvH).2⟩
  calc
    t ^ (∑ v ∈ S, r v) * zD G S r lam
        ≤ t ^ (∑ v ∈ S, r v) * (t ^ (∑ v ∈ H, c v) * zI G H lam) :=
          mul_le_mul_of_nonneg_left hcount hR_pos.le
    _ = t ^ ((∑ v ∈ S, r v) + (∑ v ∈ H, c v)) * zI G H lam := by rw [pow_add]; ring
    _ = t ^ ((∑ v ∈ S, (nb G S v).card) + (∑ v ∈ L, (r v - (nb G S v).card))) * zI G H lam := by
          rw [hbalance]
    _ = t ^ (∑ v ∈ S, (nb G S v).card) *
          (t ^ (∑ v ∈ L, (r v - (nb G S v).card)) * zI G H lam) := by rw [pow_add]; ring
    _ < t ^ (∑ v ∈ S, (nb G S v).card) * zI G S lam :=
          mul_lt_mul_of_pos_left (hrest_lt ⟨v, hvL⟩) hD_pos

/-- **Universal General-k Comparison & Exact Equality Characterization:**
    for every `k ≥ 1` and `0 < lam ≤ 2 / ((k + 1) * (k + 2))`, whenever `0 ≤ r v ≤ k`
    and `2|E| ≤ ∑ r v`, we have `Z_D(G, S, r; lam) ≤ Z_I(G, S; lam)`, with equality
    if and only if `d(v) = r v` at every vertex. -/
theorem hc_demand_comparison (k : ℕ) (hk : 1 ≤ k) (S : Finset V) (r : V → ℕ)
    (hr : ∀ v ∈ S, r v ≤ k) (havg : ∑ v ∈ S, (nb G S v).card ≤ ∑ v ∈ S, r v)
    {lam : ℚ} (hlam_pos : 0 < lam)
    (hlam_ub : lam ≤ 2 / (((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ))) :
    zD G S r lam ≤ zI G S lam ∧
    (zD G S r lam = zI G S lam ↔ ∀ v ∈ S, (nb G S v).card = r v) := by
  obtain ⟨hbound, hstrict⟩ := hc_demand_bound G k hk S r hr hlam_pos hlam_ub
  set t := hcRate k lam
  have ht_gt1 : 1 < t := by
    unfold t hcRate hcStep
    have hstep_pos : 0 < lam ^ 2 / (2 * (1 + lam)) := by positivity
    exact one_lt_pow₀ (by linarith) (Nat.succ_ne_zero k)
  have ht_pos : 0 < t := by linarith
  have hpow_le : t ^ (∑ v ∈ S, (nb G S v).card) ≤ t ^ (∑ v ∈ S, r v) :=
    pow_le_pow_right₀ ht_gt1.le havg
  have hzI_pos := zI_pos G S hlam_pos.le
  have hle : zD G S r lam ≤ zI G S lam := by
    have h1 : t ^ (∑ v ∈ S, r v) * zD G S r lam ≤ t ^ (∑ v ∈ S, r v) * zI G S lam :=
      le_trans hbound (mul_le_mul_of_nonneg_right hpow_le hzI_pos.le)
    exact le_of_mul_le_mul_left h1 (pow_pos ht_pos _)
  refine ⟨hle, ⟨fun heq v hv => ?_, fun hall => ?_⟩⟩
  · by_contra hne
    have hex : ∃ u ∈ S, (nb G S u).card < r u := by
      by_contra hno
      push Not at hno
      have hsum_eq : ∑ u ∈ S, r u = ∑ u ∈ S, (nb G S u).card :=
        le_antisymm (sum_le_sum hno) havg
      have hall_eq := (sum_eq_sum_iff_of_le hno).mp hsum_eq
      exact hne (hall_eq v hv).symm
    have hlt := hstrict hex
    have h1 : t ^ (∑ u ∈ S, r u) * zD G S r lam < t ^ (∑ u ∈ S, r u) * zI G S lam :=
      lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hpow_le hzI_pos.le)
    rw [heq] at h1
    exact lt_irrefl _ h1
  · rw [demand_eq_zF G S r lam]
    have hH : S.filter (fun v => r v ≤ (nb G S v).card) = S := by
      ext v; simp only [mem_filter]
      exact ⟨fun h => h.1, fun hv => ⟨hv, (hall v hv).ge⟩⟩
    rw [hH]
    unfold zI zF
    congr 1
    ext A
    simp only [mem_fam, Good]
    refine and_congr_right fun hAS => forall₂_congr fun v hv => ?_
    rw [hall v (hAS hv), Nat.sub_self]

/-- Uniform specialization of `hc_demand_comparison`: for every `k ≥ 1` and
    `0 < lam ≤ 2 / ((k + 1) * (k + 2))`, average degree at most `k` implies
    `Z_D(G, S, k; lam) ≤ Z_I(G, S; lam)`, with equality iff `G[S]` is `k`-regular. -/
theorem hc_uniform_taletskii (k : ℕ) (hk : 1 ≤ k) (S : Finset V)
    (havg : ∑ v ∈ S, (nb G S v).card ≤ S.card * k)
    {lam : ℚ} (hlam_pos : 0 < lam)
    (hlam_ub : lam ≤ 2 / (((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ))) :
    zD G S (fun _ => k) lam ≤ zI G S lam ∧
    (zD G S (fun _ => k) lam = zI G S lam ↔ ∀ v ∈ S, (nb G S v).card = k) := by
  have havg' : ∑ v ∈ S, (nb G S v).card ≤ ∑ _v ∈ S, k := by
    simpa [sum_const, smul_eq_mul] using havg
  exact hc_demand_comparison G k hk S (fun _ => k) (fun _ _ => le_rfl) havg' hlam_pos hlam_ub

/-! ## Theorem 4: Matching General-k Upper Bound via `G_k* = k K_{k+2} ⊔ (k+2) K_1` -/

/-- Disjoint-union factorization of `zI` (instance-independent via membership spec). -/
lemma zI_disjoint_union {A B U : Finset V} (hU : ∀ x, x ∈ U ↔ x ∈ A ∨ x ∈ B) (hd : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) (lam : ℚ) :
    zI G U lam = zI G A lam * zI G B lam := by
  have hU_eq : U = A ∪ B := by ext x; rw [hU, mem_union]
  subst hU_eq
  let f : Finset V × Finset V → Finset V := fun p => p.1 ∪ p.2
  have hdisj_p : ∀ p ∈ fam G (fun _ => 0) A ×ˢ fam G (fun _ => 0) B, Disjoint p.1 p.2 := by
    rintro ⟨X, Y⟩ hp
    rw [mem_product] at hp
    exact hd.mono ((mem_fam G).mp hp.1).1 ((mem_fam G).mp hp.2).1
  have hinj : Set.InjOn f ↑(fam G (fun _ => 0) A ×ˢ fam G (fun _ => 0) B) := by
    rintro ⟨X1, Y1⟩ h1 ⟨X2, Y2⟩ h2 heq
    simp only [mem_coe, mem_product, mem_fam] at h1 h2
    have hX : X1 = X2 := by
      ext x
      have hx : x ∈ X1 ∪ Y1 ↔ x ∈ X2 ∪ Y2 := by rw [show X1 ∪ Y1 = X2 ∪ Y2 from heq]
      constructor
      · intro hx1
        have hxA := h1.1.1 hx1
        rcases mem_union.mp (hx.mp (mem_union_left Y1 hx1)) with h | h
        · exact h
        · exact absurd (h2.2.1 h) (disjoint_left.mp hd hxA)
      · intro hx2
        have hxA := h2.1.1 hx2
        rcases mem_union.mp (hx.mpr (mem_union_left Y2 hx2)) with h | h
        · exact h
        · exact absurd (h1.2.1 h) (disjoint_left.mp hd hxA)
    have hY : Y1 = Y2 := by
      ext y
      have hy : y ∈ X1 ∪ Y1 ↔ y ∈ X2 ∪ Y2 := by rw [show X1 ∪ Y1 = X2 ∪ Y2 from heq]
      constructor
      · intro hy1
        have hyB := h1.2.1 hy1
        rcases mem_union.mp (hy.mp (mem_union_right X1 hy1)) with h | h
        · exact absurd (h2.1.1 h) (disjoint_right.mp hd hyB)
        · exact h
      · intro hy2
        have hyB := h2.2.1 hy2
        rcases mem_union.mp (hy.mpr (mem_union_right X2 hy2)) with h | h
        · exact absurd (h1.1.1 h) (disjoint_right.mp hd hyB)
        · exact h
    exact Prod.ext hX hY
  have himg : (fam G (fun _ => 0) A ×ˢ fam G (fun _ => 0) B).image f =
      fam G (fun _ => 0) (A ∪ B) := by
    ext Z
    simp only [mem_image, mem_product, mem_fam, f]
    constructor
    · rintro ⟨⟨X, Y⟩, ⟨⟨hXA, hXg⟩, ⟨hYB, hYg⟩⟩, rfl⟩
      refine ⟨union_subset_union hXA hYB, fun v hv => ?_⟩
      refine Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_))
      intro u hu
      obtain ⟨huXY, hvu⟩ := (mem_nb G).mp hu
      rcases mem_union.mp hv with hvX | hvY <;> rcases mem_union.mp huXY with huX | huY
      · exact free_nb G hXg hvX rfl u huX hvu
      · exact hno v (hXA hvX) u (hYB huY) hvu
      · exact hno u (hXA huX) v (hYB hvY) hvu.symm
      · exact free_nb G hYg hvY rfl u huY hvu
    · rintro ⟨hZAB, hZg⟩
      refine ⟨(Z ∩ A, Z ∩ B), ⟨⟨inter_subset_right, good_restrict G hZg inter_subset_left⟩,
        ⟨inter_subset_right, good_restrict G hZg inter_subset_left⟩⟩, ?_⟩
      ext x
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨hxZ, _⟩ | ⟨hxZ, _⟩) <;> exact hxZ
      · intro hxZ
        rcases mem_union.mp (hZAB hxZ) with hA | hB
        · exact Or.inl ⟨hxZ, hA⟩
        · exact Or.inr ⟨hxZ, hB⟩
  unfold zI zF
  rw [← himg, sum_image hinj]
  calc
    ∑ p ∈ fam G (fun _ => 0) A ×ˢ fam G (fun _ => 0) B, lam ^ (p.1 ∪ p.2).card
        = ∑ p ∈ fam G (fun _ => 0) A ×ˢ fam G (fun _ => 0) B,
            lam ^ p.1.card * lam ^ p.2.card := by
          refine sum_congr rfl fun p hp => ?_
          rw [card_union_of_disjoint (hdisj_p p hp), pow_add]
    _ = (∑ X ∈ fam G (fun _ => 0) A, lam ^ X.card) *
          (∑ Y ∈ fam G (fun _ => 0) B, lam ^ Y.card) := by
          rw [sum_product, sum_mul]
          refine sum_congr rfl fun X _ => ?_
          dsimp only; rw [← mul_sum]

/-- Disjoint-union factorization of `zD` (instance-independent via membership spec). -/
lemma zD_disjoint_union {A B U : Finset V} (hU : ∀ x, x ∈ U ↔ x ∈ A ∨ x ∈ B) (hd : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) (r : V → ℕ) (lam : ℚ) :
    zD G U r lam = zD G A r lam * zD G B r lam := by
  have hU_eq : U = A ∪ B := by ext x; rw [hU, mem_union]
  subst hU_eq
  let f : Finset V × Finset V → Finset V := fun p => p.1 ∪ p.2
  have hinj : Set.InjOn f ↑(demandSets G A r ×ˢ demandSets G B r) := by
    rintro ⟨X1, Y1⟩ h1 ⟨X2, Y2⟩ h2 heq
    simp only [mem_coe, mem_product, demandSets, mem_filter, mem_powerset] at h1 h2
    have hX : X1 = X2 := by
      ext x
      have hx : x ∈ X1 ∪ Y1 ↔ x ∈ X2 ∪ Y2 := by rw [show X1 ∪ Y1 = X2 ∪ Y2 from heq]
      constructor
      · intro hx1
        rcases mem_union.mp (hx.mp (mem_union_left Y1 hx1)) with h | h
        · exact h
        · exact absurd (h2.2.1 h) (disjoint_left.mp hd (h1.1.1 hx1))
      · intro hx2
        rcases mem_union.mp (hx.mpr (mem_union_left Y2 hx2)) with h | h
        · exact h
        · exact absurd (h1.2.1 h) (disjoint_left.mp hd (h2.1.1 hx2))
    have hY : Y1 = Y2 := by
      ext y
      have hy : y ∈ X1 ∪ Y1 ↔ y ∈ X2 ∪ Y2 := by rw [show X1 ∪ Y1 = X2 ∪ Y2 from heq]
      constructor
      · intro hy1
        rcases mem_union.mp (hy.mp (mem_union_right X1 hy1)) with h | h
        · exact absurd (h2.1.1 h) (disjoint_right.mp hd (h1.2.1 hy1))
        · exact h
      · intro hy2
        rcases mem_union.mp (hy.mpr (mem_union_right X2 hy2)) with h | h
        · exact absurd (h1.1.1 h) (disjoint_right.mp hd (h2.2.1 hy2))
        · exact h
    exact Prod.ext hX hY
  have himg : (demandSets G A r ×ˢ demandSets G B r).image f = demandSets G (A ∪ B) r := by
    ext Z
    simp only [mem_image, mem_product, demandSets, mem_filter, mem_powerset, f]
    constructor
    · rintro ⟨⟨X, Y⟩, ⟨⟨hXA, hXd⟩, ⟨hYB, hYd⟩⟩, rfl⟩
      refine ⟨union_subset_union hXA hYB, fun v hv => ?_⟩
      obtain ⟨hvAB, hvXY⟩ := mem_sdiff.mp hv
      rcases mem_union.mp hvAB with hvA | hvB
      · have hvX : v ∈ A \ X := mem_sdiff.mpr ⟨hvA, fun h => hvXY (mem_union_left Y h)⟩
        refine le_trans (hXd v hvX) (card_le_card fun u hu => ?_)
        obtain ⟨huX, hvu⟩ := (mem_nb G).mp hu
        exact (mem_nb G).mpr ⟨mem_union_left Y huX, hvu⟩
      · have hvY : v ∈ B \ Y := mem_sdiff.mpr ⟨hvB, fun h => hvXY (mem_union_right X h)⟩
        refine le_trans (hYd v hvY) (card_le_card fun u hu => ?_)
        obtain ⟨huY, hvu⟩ := (mem_nb G).mp hu
        exact (mem_nb G).mpr ⟨mem_union_right X huY, hvu⟩
    · rintro ⟨hZAB, hZd⟩
      have hZ_eq : (Z ∩ A) ∪ (Z ∩ B) = Z := by
        ext x; simp only [mem_union, mem_inter]
        constructor
        · rintro (⟨hxZ, _⟩ | ⟨hxZ, _⟩) <;> exact hxZ
        · intro hxZ
          rcases mem_union.mp (hZAB hxZ) with hA | hB
          · exact Or.inl ⟨hxZ, hA⟩
          · exact Or.inr ⟨hxZ, hB⟩
      refine ⟨(Z ∩ A, Z ∩ B), ⟨⟨inter_subset_right, fun v hv => ?_⟩,
        ⟨inter_subset_right, fun v hv => ?_⟩⟩, hZ_eq⟩
      · obtain ⟨hvA, hvZA⟩ := mem_sdiff.mp hv
        have hvZ : v ∈ (A ∪ B) \ Z :=
          mem_sdiff.mpr ⟨mem_union_left B hvA, fun h => hvZA (mem_inter.mpr ⟨h, hvA⟩)⟩
        refine le_trans (hZd v hvZ) (card_le_card fun u hu => ?_)
        obtain ⟨huZ, hvu⟩ := (mem_nb G).mp hu
        rcases mem_union.mp (hZAB huZ) with huA | huB
        · exact (mem_nb G).mpr ⟨mem_inter.mpr ⟨huZ, huA⟩, hvu⟩
        · exact absurd hvu (hno v hvA u huB)
      · obtain ⟨hvB, hvZB⟩ := mem_sdiff.mp hv
        have hvZ : v ∈ (A ∪ B) \ Z :=
          mem_sdiff.mpr ⟨mem_union_right A hvB, fun h => hvZB (mem_inter.mpr ⟨h, hvB⟩)⟩
        refine le_trans (hZd v hvZ) (card_le_card fun u hu => ?_)
        obtain ⟨huZ, hvu⟩ := (mem_nb G).mp hu
        rcases mem_union.mp (hZAB huZ) with huA | huB
        · exact absurd hvu.symm (hno u huA v hvB)
        · exact (mem_nb G).mpr ⟨mem_inter.mpr ⟨huZ, huB⟩, hvu⟩
  have hsdiff_card : ∀ p ∈ demandSets G A r ×ˢ demandSets G B r,
      ((A ∪ B) \ (p.1 ∪ p.2)).card = (A \ p.1).card + (B \ p.2).card := by
    rintro ⟨X, Y⟩ hp
    simp only [mem_product, demandSets, mem_filter, mem_powerset] at hp
    have heq : (A ∪ B) \ (X ∪ Y) = (A \ X) ∪ (B \ Y) := by
      ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hA | hB, hXY⟩
        · exact Or.inl ⟨hA, fun h => hXY (Or.inl h)⟩
        · exact Or.inr ⟨hB, fun h => hXY (Or.inr h)⟩
      · rintro (⟨hA, hX⟩ | ⟨hB, hY⟩)
        · refine ⟨Or.inl hA, fun h => ?_⟩
          rcases h with hx | hy
          · exact hX hx
          · exact disjoint_left.mp hd hA (hp.2.1 hy)
        · refine ⟨Or.inr hB, fun h => ?_⟩
          rcases h with hx | hy
          · exact disjoint_right.mp hd hB (hp.1.1 hx)
          · exact hY hy
    rw [heq, card_union_of_disjoint (hd.mono sdiff_subset sdiff_subset)]
  unfold zD
  rw [← himg, sum_image hinj]
  calc
    ∑ p ∈ demandSets G A r ×ˢ demandSets G B r, lam ^ ((A ∪ B) \ (p.1 ∪ p.2)).card
        = ∑ p ∈ demandSets G A r ×ˢ demandSets G B r,
            lam ^ (A \ p.1).card * lam ^ (B \ p.2).card := by
          refine sum_congr rfl fun p hp => ?_
          rw [hsdiff_card p hp, pow_add]
    _ = (∑ X ∈ demandSets G A r, lam ^ (A \ X).card) *
          (∑ Y ∈ demandSets G B r, lam ^ (B \ Y).card) := by
          rw [sum_product, sum_mul]
          refine sum_congr rfl fun X _ => ?_
          dsimp only; rw [← mul_sum]

/-- Exact hard-core polynomials of a clique `C` of size `m`. -/
lemma zI_clique {C : Finset V} (hclq : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) (lam : ℚ) :
    zI G C lam = 1 + (C.card : ℚ) * lam := by
  have hfam : fam G (fun _ => 0) C = insert ∅ (C.image (fun v => ({v} : Finset V))) := by
    ext A
    simp only [mem_fam, Good, mem_insert, mem_image]
    constructor
    · rintro ⟨hAC, hAg⟩
      rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · exact Or.inl rfl
      · right
        refine ⟨v, hAC hv, ?_⟩
        ext u
        simp only [mem_singleton]
        constructor
        · rintro rfl; exact hv
        · intro hu
          by_contra hne
          exact free_nb G hAg hv rfl u hu (hclq v (hAC hv) u (hAC hu) (Ne.symm hne))
    · rintro (rfl | ⟨v, hvC, rfl⟩)
      · exact ⟨empty_subset _, fun _ h => absurd h (notMem_empty _)⟩
      · refine ⟨singleton_subset_iff.mpr hvC, fun u hu => ?_⟩
        rw [mem_singleton.mp hu]
        refine Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_))
        intro w hw
        obtain ⟨hwv, hvw⟩ := (mem_nb G).mp hw
        exact G.irrefl (mem_singleton.mp hwv ▸ hvw)
  have hnotmem : (∅ : Finset V) ∉ C.image (fun v => ({v} : Finset V)) := by
    intro h; obtain ⟨v, _, hv⟩ := mem_image.mp h
    exact singleton_ne_empty v hv
  unfold zI zF
  rw [hfam, sum_insert hnotmem, sum_image]
  · simp [sum_const, nsmul_eq_mul]
  · intro u _ v _ heq; exact singleton_injective heq

lemma zD_clique_k_plus_2 {C : Finset V} {k : ℕ}
    (hclq : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) (hcard : C.card = k + 2) (lam : ℚ) :
    zD G C (fun _ => k) lam =
      1 + ((k + 2 : ℕ) : ℚ) * lam + (((k + 2).choose 2 : ℕ) : ℚ) * lam ^ 2 := by
  rw [demand_eq_zF G C (fun _ => k) lam]
  have hdeg : ∀ v ∈ C, (nb G C v).card = k + 1 := by
    intro v hv
    have heq : nb G C v = C.erase v := by
      ext u; simp only [mem_nb, mem_erase]
      constructor
      · rintro ⟨huC, hvu⟩; exact ⟨fun h => G.irrefl (h ▸ hvu), huC⟩
      · rintro ⟨hne, huC⟩; exact ⟨huC, hclq v hv u huC (Ne.symm hne)⟩
    rw [heq, card_erase_of_mem hv, hcard]; omega
  have hH : C.filter (fun v => k ≤ (nb G C v).card) = C := by
    ext v; simp only [mem_filter]
    exact ⟨fun h => h.1, fun hv => ⟨hv, by rw [hdeg v hv]; omega⟩⟩
  rw [hH]
  have hfam : fam G (fun v => (nb G C v).card - k) C =
      C.powersetCard 0 ∪ C.powersetCard 1 ∪ C.powersetCard 2 := by
    ext A
    simp only [mem_fam, Good, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨hAC, hAg⟩
      have hle2 : A.card ≤ 2 := by
        rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
        · simp
        · have heq : nb G A v = A.erase v := by
            ext u; simp only [mem_nb, mem_erase]
            constructor
            · rintro ⟨huA, hvu⟩; exact ⟨fun h => G.irrefl (h ▸ hvu), huA⟩
            · rintro ⟨hne, huA⟩; exact ⟨huA, hclq v (hAC hv) u (hAC huA) (Ne.symm hne)⟩
          have h1 := hAg v hv
          rw [heq, card_erase_of_mem hv, hdeg v (hAC hv)] at h1
          omega
      interval_cases h : A.card
      · exact Or.inl (Or.inl ⟨hAC, rfl⟩)
      · exact Or.inl (Or.inr ⟨hAC, rfl⟩)
      · exact Or.inr ⟨hAC, rfl⟩
    · rintro ((⟨hAC, h0⟩ | ⟨hAC, h1⟩) | ⟨hAC, h2⟩) <;>
      · refine ⟨hAC, fun v hv => ?_⟩
        have heq : nb G A v = A.erase v := by
          ext u; simp only [mem_nb, mem_erase]
          constructor
          · rintro ⟨huA, hvu⟩; exact ⟨fun h => G.irrefl (h ▸ hvu), huA⟩
          · rintro ⟨hne, huA⟩; exact ⟨huA, hclq v (hAC hv) u (hAC huA) (Ne.symm hne)⟩
        rw [heq, card_erase_of_mem hv, hdeg v (hAC hv)]
        omega
  have hd01 : Disjoint (C.powersetCard 0) (C.powersetCard 1) := by
    rw [disjoint_left]; intro A h0 h1
    have := (mem_powersetCard.mp h0).2; have := (mem_powersetCard.mp h1).2; omega
  have hd012 : Disjoint (C.powersetCard 0 ∪ C.powersetCard 1) (C.powersetCard 2) := by
    rw [disjoint_left]; intro A h01 h2
    have hc2 := (mem_powersetCard.mp h2).2
    rcases mem_union.mp h01 with h0 | h1
    · have := (mem_powersetCard.mp h0).2; omega
    · have := (mem_powersetCard.mp h1).2; omega
  unfold zF
  rw [hfam, sum_union hd012, sum_union hd01]
  have hs0 : ∑ A ∈ C.powersetCard 0, lam ^ A.card = 1 := by
    rw [powersetCard_zero]; simp
  have hs1 : ∑ A ∈ C.powersetCard 1, lam ^ A.card = ((k + 2 : ℕ) : ℚ) * lam := by
    calc ∑ A ∈ C.powersetCard 1, lam ^ A.card
        = ∑ _A ∈ C.powersetCard 1, lam :=
          sum_congr rfl fun A hA => by rw [(mem_powersetCard.mp hA).2, pow_one]
      _ = ((C.powersetCard 1).card : ℚ) * lam := by simp [sum_const, nsmul_eq_mul]
      _ = ((k + 2 : ℕ) : ℚ) * lam := by rw [card_powersetCard, hcard, Nat.choose_one_right]
  have hs2 : ∑ A ∈ C.powersetCard 2, lam ^ A.card = (((k + 2).choose 2 : ℕ) : ℚ) * lam ^ 2 := by
    calc ∑ A ∈ C.powersetCard 2, lam ^ A.card
        = ∑ _A ∈ C.powersetCard 2, lam ^ 2 :=
          sum_congr rfl fun A hA => by rw [(mem_powersetCard.mp hA).2]
      _ = ((C.powersetCard 2).card : ℚ) * lam ^ 2 := by simp [sum_const, nsmul_eq_mul]
      _ = (((k + 2).choose 2 : ℕ) : ℚ) * lam ^ 2 := by rw [card_powersetCard, hcard]
  rw [hs0, hs1, hs2]

lemma zI_singleton (v : V) (lam : ℚ) : zI G {v} lam = 1 + lam := by
  have h := zI_clique G (C := {v}) (fun a ha b hb hne =>
    absurd (by rw [mem_singleton.mp ha, mem_singleton.mp hb]) hne) lam
  simpa using h

lemma zD_singleton (v : V) {k : ℕ} (hk : 1 ≤ k) (lam : ℚ) :
    zD G {v} (fun _ => k) lam = 1 := by
  have hds : demandSets G {v} (fun _ => k) = {{v}} := by
    ext D
    simp only [demandSets, mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨hDv, hdom⟩
      rcases subset_singleton_iff.mp hDv with rfl | rfl
      · exfalso
        have h1 := hdom v (by simp)
        have h0 : (nb G ∅ v).card = 0 := by simp [nb]
        omega
      · rfl
    · rintro rfl
      exact ⟨Subset.rfl, fun u hu => absurd hu (by simp)⟩
  unfold zD
  rw [hds]
  simp

/-- The sharp critical-fugacity extremal graph `G_k* = k K_{k+2} ⊔ (k+2) K_1` on `ℕ`:
    vertices `0 .. k*(k+2)-1` form `k` disjoint `(k+2)`-cliques; vertices
    `k*(k+2) .. (k+1)*(k+2)-1` are `k+2` isolated vertices. -/
def criticalExtremalGraph (k : ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ u < k * (k + 2) ∧ v < k * (k + 2) ∧ u / (k + 2) = v / (k + 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma block_clique_zI (k m : ℕ) (hm : m ≤ k) (lam : ℚ) :
    zI (criticalExtremalGraph k) (range (m * (k + 2))) lam =
      (1 + ((k + 2 : ℕ) : ℚ) * lam) ^ m := by
  induction m with
  | zero => simp [zI_empty]
  | succ m ih =>
    have hU : ∀ x, x ∈ range ((m + 1) * (k + 2)) ↔
        x ∈ range (m * (k + 2)) ∨ x ∈ Ico (m * (k + 2)) ((m + 1) * (k + 2)) := by
      intro x; simp only [mem_range, mem_Ico]
      have hle : m * (k + 2) ≤ (m + 1) * (k + 2) := Nat.mul_le_mul_right _ (Nat.le_succ m)
      omega
    have hdisj : Disjoint (range (m * (k + 2))) (Ico (m * (k + 2)) ((m + 1) * (k + 2))) := by
      rw [disjoint_left]; intro x hx1 hx2
      simp only [mem_range, mem_Ico] at hx1 hx2; omega
    have hno : ∀ a ∈ range (m * (k + 2)),
        ∀ b ∈ Ico (m * (k + 2)) ((m + 1) * (k + 2)), ¬(criticalExtremalGraph k).Adj a b := by
      intro a ha b hb hadj
      simp only [mem_range, mem_Ico] at ha hb
      have hda : a / (k + 2) < m := Nat.div_lt_of_lt_mul (by linarith)
      have hdb : m ≤ b / (k + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr hb.1
      have hdiv := hadj.2.2.2
      omega
    have hclq : ∀ u ∈ Ico (m * (k + 2)) ((m + 1) * (k + 2)),
        ∀ v ∈ Ico (m * (k + 2)) ((m + 1) * (k + 2)),
        u ≠ v → (criticalExtremalGraph k).Adj u v := by
      intro u hu v hv hne
      simp only [mem_Ico] at hu hv
      have hu_lt : u < k * (k + 2) := lt_of_lt_of_le hu.2 (Nat.mul_le_mul_right _ hm)
      have hv_lt : v < k * (k + 2) := lt_of_lt_of_le hv.2 (Nat.mul_le_mul_right _ hm)
      have hdu : u / (k + 2) = m := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr hu.1
      have hdv : v / (k + 2) = m := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr hv.1
      exact ⟨hne, hu_lt, hv_lt, hdu.trans hdv.symm⟩
    have hcard : (Ico (m * (k + 2)) ((m + 1) * (k + 2))).card = k + 2 := by
      rw [Nat.card_Ico]; ring_nf; omega
    rw [zI_disjoint_union _ hU hdisj hno lam, ih (Nat.le_of_succ_le hm),
      zI_clique _ hclq lam, hcard, pow_succ]

private lemma block_clique_zD (k m : ℕ) (hm : m ≤ k) (lam : ℚ) :
    zD (criticalExtremalGraph k) (range (m * (k + 2))) (fun _ => k) lam =
      (1 + ((k + 2 : ℕ) : ℚ) * lam + (((k + 2).choose 2 : ℕ) : ℚ) * lam ^ 2) ^ m := by
  induction m with
  | zero => simp [zD_empty]
  | succ m ih =>
    have hU : ∀ x, x ∈ range ((m + 1) * (k + 2)) ↔
        x ∈ range (m * (k + 2)) ∨ x ∈ Ico (m * (k + 2)) ((m + 1) * (k + 2)) := by
      intro x; simp only [mem_range, mem_Ico]
      have hle : m * (k + 2) ≤ (m + 1) * (k + 2) := Nat.mul_le_mul_right _ (Nat.le_succ m)
      omega
    have hdisj : Disjoint (range (m * (k + 2))) (Ico (m * (k + 2)) ((m + 1) * (k + 2))) := by
      rw [disjoint_left]; intro x hx1 hx2
      simp only [mem_range, mem_Ico] at hx1 hx2; omega
    have hno : ∀ a ∈ range (m * (k + 2)),
        ∀ b ∈ Ico (m * (k + 2)) ((m + 1) * (k + 2)), ¬(criticalExtremalGraph k).Adj a b := by
      intro a ha b hb hadj
      simp only [mem_range, mem_Ico] at ha hb
      have hda : a / (k + 2) < m := Nat.div_lt_of_lt_mul (by linarith)
      have hdb : m ≤ b / (k + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr hb.1
      have hdiv := hadj.2.2.2
      omega
    have hclq : ∀ u ∈ Ico (m * (k + 2)) ((m + 1) * (k + 2)),
        ∀ v ∈ Ico (m * (k + 2)) ((m + 1) * (k + 2)),
        u ≠ v → (criticalExtremalGraph k).Adj u v := by
      intro u hu v hv hne
      simp only [mem_Ico] at hu hv
      have hu_lt : u < k * (k + 2) := lt_of_lt_of_le hu.2 (Nat.mul_le_mul_right _ hm)
      have hv_lt : v < k * (k + 2) := lt_of_lt_of_le hv.2 (Nat.mul_le_mul_right _ hm)
      have hdu : u / (k + 2) = m := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr hu.1
      have hdv : v / (k + 2) = m := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr hv.1
      exact ⟨hne, hu_lt, hv_lt, hdu.trans hdv.symm⟩
    have hcard : (Ico (m * (k + 2)) ((m + 1) * (k + 2))).card = k + 2 := by
      rw [Nat.card_Ico]; ring_nf; omega
    rw [zD_disjoint_union _ hU hdisj hno _ lam, ih (Nat.le_of_succ_le hm),
      zD_clique_k_plus_2 _ hclq hcard lam]
    ring

private lemma isolated_block_zI (k s : ℕ) (lam : ℚ) :
    zI (criticalExtremalGraph k) (Ico (k * (k + 2)) (k * (k + 2) + s)) lam =
      (1 + lam) ^ s := by
  induction s with
  | zero => simp [zI_empty]
  | succ s ih =>
    have hU : ∀ x, x ∈ Ico (k * (k + 2)) (k * (k + 2) + (s + 1)) ↔
        x ∈ Ico (k * (k + 2)) (k * (k + 2) + s) ∨ x ∈ ({k * (k + 2) + s} : Finset ℕ) := by
      intro x; simp only [mem_Ico, mem_singleton]; omega
    have hdisj : Disjoint (Ico (k * (k + 2)) (k * (k + 2) + s)) {k * (k + 2) + s} := by
      rw [disjoint_left]; intro x hx1 hx2
      simp only [mem_Ico, mem_singleton] at hx1 hx2; omega
    have hno : ∀ a ∈ Ico (k * (k + 2)) (k * (k + 2) + s),
        ∀ b ∈ ({k * (k + 2) + s} : Finset ℕ), ¬(criticalExtremalGraph k).Adj a b := by
      intro a ha _ _ hadj
      simp only [mem_Ico] at ha
      exact absurd hadj.2.1 (not_lt.mpr ha.1)
    rw [zI_disjoint_union _ hU hdisj hno lam, ih, zI_singleton, pow_succ]

private lemma isolated_block_zD (k s : ℕ) (hk : 1 ≤ k) (lam : ℚ) :
    zD (criticalExtremalGraph k) (Ico (k * (k + 2)) (k * (k + 2) + s)) (fun _ => k) lam = 1 := by
  induction s with
  | zero => simp [zD_empty]
  | succ s ih =>
    have hU : ∀ x, x ∈ Ico (k * (k + 2)) (k * (k + 2) + (s + 1)) ↔
        x ∈ Ico (k * (k + 2)) (k * (k + 2) + s) ∨ x ∈ ({k * (k + 2) + s} : Finset ℕ) := by
      intro x; simp only [mem_Ico, mem_singleton]; omega
    have hdisj : Disjoint (Ico (k * (k + 2)) (k * (k + 2) + s)) {k * (k + 2) + s} := by
      rw [disjoint_left]; intro x hx1 hx2
      simp only [mem_Ico, mem_singleton] at hx1 hx2; omega
    have hno : ∀ a ∈ Ico (k * (k + 2)) (k * (k + 2) + s),
        ∀ b ∈ ({k * (k + 2) + s} : Finset ℕ), ¬(criticalExtremalGraph k).Adj a b := by
      intro a ha _ _ hadj
      simp only [mem_Ico] at ha
      exact absurd hadj.2.1 (not_lt.mpr ha.1)
    rw [zD_disjoint_union _ hU hdisj hno _ lam, ih, zD_singleton _ _ hk lam, mul_one]

private lemma choose_two_cast (n : ℕ) :
    ((n.choose 2 : ℕ) : ℚ) * 2 = (n : ℚ) * ((n : ℚ) - 1) := by
  have h := Nat.choose_two_right n
  have h2 : n.choose 2 * 2 = n * (n - 1) := by
    rw [h]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  cases n with
  | zero => simp
  | succ m =>
    have h2' : ((m + 1).choose 2 * 2 : ℕ) = (m + 1) * m := by simpa using h2
    have hq : (((m + 1).choose 2 : ℕ) : ℚ) * 2 = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by
      exact_mod_cast h2'
    push_cast at hq ⊢
    linarith

/-- Standalone rational polynomial inequality powering `hc_upper_bound_counterexample` for all `k ≥ 4`. -/
private lemma upper_bound_poly_ineq (k : ℕ) (hk : 4 ≤ k) :
    let lam : ℚ := 2 / (((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ))
    (1 + ((k + 2 : ℕ) : ℚ) * lam) ^ k * (1 + lam) ^ (k + 2) <
      (1 + ((k + 2 : ℕ) : ℚ) * lam + (((k + 2).choose 2 : ℕ) : ℚ) * lam ^ 2) ^ k := by
  intro lam
  by_cases hk4 : k = 4
  · subst hk4; norm_num [lam, Nat.choose]
  · have hk5 : 5 ≤ k := by omega
    have hkq : (5 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk5
    have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hk2 : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hlam_eq : lam = 2 / (((k : ℚ) - 1) * ((k : ℚ) - 2)) := by dsimp only [lam]; rw [hk1, hk2]
    have hdenom_pos : 0 < ((k : ℚ) - 1) * ((k : ℚ) - 2) := by nlinarith
    have hlam_pos : 0 < lam := by rw [hlam_eq]; exact div_pos (by norm_num) hdenom_pos
    have hlam_mul : lam * (((k : ℚ) - 1) * ((k : ℚ) - 2)) = 2 := by
      rw [hlam_eq]; exact div_mul_cancel₀ 2 (ne_of_gt hdenom_pos)
    have hch : (((k + 2).choose 2 : ℕ) : ℚ) = ((k : ℚ) + 2) * ((k : ℚ) + 1) / 2 := by
      have h := choose_two_cast (k + 2)
      push_cast at h
      linarith
    set B : ℚ := 1 + ((k + 2 : ℕ) : ℚ) * lam
    set C : ℚ := (((k + 2).choose 2 : ℕ) : ℚ) * lam ^ 2
    have hB_pos : 0 < B := by positivity
    set A : ℚ := C / B
    set delta : ℚ := (A - lam) / (1 + lam)
    have hA_gt : lam < A := by
      rw [show A = C / B from rfl, lt_div_iff₀ hB_pos]
      dsimp only [B, C]; rw [hch]; push_cast
      have h2lt : 2 < ((k : ℚ) + 2) * ((k : ℚ) - 1) * lam := by
        have : ((k : ℚ) + 2) * ((k : ℚ) - 1) * lam * ((k : ℚ) - 2) = 2 * ((k : ℚ) + 2) := by
          calc ((k : ℚ) + 2) * ((k : ℚ) - 1) * lam * ((k : ℚ) - 2)
              = ((k : ℚ) + 2) * (lam * (((k : ℚ) - 1) * ((k : ℚ) - 2))) := by ring
            _ = 2 * ((k : ℚ) + 2) := by rw [hlam_mul]; ring
        nlinarith
      nlinarith
    have hdelta_pos : 0 < delta := div_pos (sub_pos.mpr hA_gt) (by linarith)
    have hbern : 1 + (k : ℚ) * delta ≤ (1 + delta) ^ k := bernoulli_ge delta k (by linarith)
    have h1_plus_delta : 1 + delta = (1 + A) / (1 + lam) := by
      dsimp only [delta]
      have hne : (1 + lam : ℚ) ≠ 0 := by linarith
      apply mul_right_cancel₀ hne
      rw [div_mul_cancel₀ _ hne, add_mul, one_mul, div_mul_cancel₀ _ hne]; ring
    have h1_plus_A : 1 + A = (B + C) / B := by
      dsimp only [A]
      have hne : B ≠ 0 := ne_of_gt hB_pos
      apply mul_right_cancel₀ hne
      rw [div_mul_cancel₀ _ hne, add_mul, one_mul, div_mul_cancel₀ _ hne]
    have hbound_exact : (2 + lam) * (1 + lam) * (1 + ((k : ℚ) + 2) * lam) * ((k : ℚ) - 2) <
        4 * (k : ℚ) := by
      by_cases hk5eq : k = 5
      · subst hk5eq; norm_num [hlam_eq]
      · by_cases hk6eq : k = 6
        · subst hk6eq; norm_num [hlam_eq]
        · have hk7 : (7 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 7 ≤ k by omega)
          have hlam_le7 : lam ≤ 1 / 15 := by
            rw [hlam_eq, div_le_div_iff₀ hdenom_pos (by norm_num)]; nlinarith
          have hk2_lam7 : ((k : ℚ) + 2) * lam ≤ 3 / 5 := by
            rw [hlam_eq, ← mul_div_assoc, div_le_div_iff₀ hdenom_pos (by norm_num)]; nlinarith
          have hprod7 : (2 + lam) * (1 + lam) * (1 + ((k : ℚ) + 2) * lam) < 4 := by
            have h7a : 2 + lam ≤ 31 / 15 := by linarith
            have h7b : 1 + lam ≤ 16 / 15 := by linarith
            have h7c : 1 + ((k : ℚ) + 2) * lam ≤ 8 / 5 := by linarith
            have h7ab : (2 + lam) * (1 + lam) ≤ (31 / 15) * (16 / 15) := by nlinarith
            nlinarith
          nlinarith
    have hkd_gt : (1 + lam) ^ 2 < 1 + (k : ℚ) * delta := by
      have h1 : (2 * lam + lam ^ 2) * (1 + lam) * B < (k : ℚ) * (C - lam * B) := by
        dsimp only [B, C]; rw [hch]; push_cast
        have hC_sub : ((k : ℚ) + 2) * ((k : ℚ) + 1) / 2 * lam ^ 2 -
            lam * (1 + ((k : ℚ) + 2) * lam) = lam * (4 / ((k : ℚ) - 2)) := by
          have hk2ne : ((k : ℚ) - 2) ≠ 0 := by linarith
          apply mul_right_cancel₀ hk2ne
          have hdiv : 4 / ((k : ℚ) - 2) * ((k : ℚ) - 2) = 4 := div_mul_cancel₀ 4 hk2ne
          calc
            (((k : ℚ) + 2) * ((k : ℚ) + 1) / 2 * lam ^ 2 -
                lam * (1 + ((k : ℚ) + 2) * lam)) * ((k : ℚ) - 2)
                = lam * (((k : ℚ) + 2) / 2 * (lam * (((k : ℚ) - 1) * ((k : ℚ) - 2))) -
                    ((k : ℚ) - 2)) := by ring
            _ = lam * (((k : ℚ) + 2) / 2 * 2 - ((k : ℚ) - 2)) := by rw [hlam_mul]
            _ = lam * 4 := by ring
            _ = lam * (4 / ((k : ℚ) - 2)) * ((k : ℚ) - 2) := by rw [mul_assoc, hdiv]
        rw [hC_sub]
        have hk2_pos : 0 < (k : ℚ) - 2 := by linarith
        have hdiv4 : (k : ℚ) * (lam * (4 / ((k : ℚ) - 2))) * ((k : ℚ) - 2) =
            lam * (4 * (k : ℚ)) := by
          have hk2ne : ((k : ℚ) - 2) ≠ 0 := ne_of_gt hk2_pos
          calc
            (k : ℚ) * (lam * (4 / ((k : ℚ) - 2))) * ((k : ℚ) - 2)
                = (k : ℚ) * lam * (4 / ((k : ℚ) - 2) * ((k : ℚ) - 2)) := by ring
            _ = lam * (4 * (k : ℚ)) := by rw [div_mul_cancel₀ 4 hk2ne]; ring
        have hmul_lt : (2 * lam + lam ^ 2) * (1 + lam) * (1 + ((k : ℚ) + 2) * lam) * ((k : ℚ) - 2) <
            lam * (4 * (k : ℚ)) := by
          have hl : (2 * lam + lam ^ 2) * (1 + lam) * (1 + ((k : ℚ) + 2) * lam) * ((k : ℚ) - 2) =
              lam * ((2 + lam) * (1 + lam) * (1 + ((k : ℚ) + 2) * lam) * ((k : ℚ) - 2)) := by ring
          rw [hl]
          exact mul_lt_mul_of_pos_left hbound_exact hlam_pos
        rw [← hdiv4] at hmul_lt
        exact lt_of_mul_lt_mul_right hmul_lt hk2_pos.le
      have hden : 0 < (1 + lam) * B := by positivity
      have hdelta_mul : delta * ((1 + lam) * B) = C - lam * B := by
        dsimp only [delta, A]
        have hne1 : (1 + lam : ℚ) ≠ 0 := by linarith
        have hneB : B ≠ 0 := ne_of_gt hB_pos
        calc
          (C / B - lam) / (1 + lam) * ((1 + lam) * B)
              = ((C / B - lam) / (1 + lam) * (1 + lam)) * B := by ring
          _ = (C / B - lam) * B := by rw [div_mul_cancel₀ _ hne1]
          _ = C / B * B - lam * B := by ring
          _ = C - lam * B := by rw [div_mul_cancel₀ C hneB]
      have h2 : (2 * lam + lam ^ 2) * ((1 + lam) * B) <
          ((k : ℚ) * delta) * ((1 + lam) * B) := by
        calc
          (2 * lam + lam ^ 2) * ((1 + lam) * B)
              = (2 * lam + lam ^ 2) * (1 + lam) * B := by ring
          _ < (k : ℚ) * (C - lam * B) := h1
          _ = (k : ℚ) * (delta * ((1 + lam) * B)) := by rw [← hdelta_mul]
          _ = ((k : ℚ) * delta) * ((1 + lam) * B) := by ring
      have h3 : 2 * lam + lam ^ 2 < (k : ℚ) * delta := lt_of_mul_lt_mul_right h2 hden.le
      linarith
    have hpow_gt : (1 + lam) ^ 2 < ((B + C) / (B * (1 + lam))) ^ k := by
      have hratio : (1 + delta) = (B + C) / (B * (1 + lam)) := by
        rw [h1_plus_delta, h1_plus_A, div_div]
      rw [← hratio]
      exact lt_of_lt_of_le hkd_gt hbern
    rw [div_pow] at hpow_gt
    have hden_k : 0 < (B * (1 + lam)) ^ k := by positivity
    have hfin := (lt_div_iff₀ hden_k).mp hpow_gt
    calc
      B ^ k * (1 + lam) ^ (k + 2)
          = (1 + lam) ^ 2 * (B * (1 + lam)) ^ k := by rw [mul_pow, pow_add]; ring
      _ < (B + C) ^ k := hfin

/-- **Matching Universal General-k Counterexample Family (all `k ≥ 4`):**
    `G_k* = k K_{k+2} ⊔ (k+2) K_1` has exact average degree `k` (`2|E| = k |S|`),
    yet at `lam = 2 / ((k - 1) * (k - 2))` strictly violates `Z_D ≤ Z_I`. -/
theorem hc_upper_bound_counterexample (k : ℕ) (hk : 4 ≤ k) :
    let G := criticalExtremalGraph k
    let S := range ((k + 1) * (k + 2))
    let lam : ℚ := 2 / (((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ))
    (∑ v ∈ S, (nb G S v).card) = S.card * k ∧
    zI G S lam < zD G S (fun _ => k) lam := by
  intro G S lam
  have hU : ∀ x, x ∈ S ↔
      x ∈ range (k * (k + 2)) ∨ x ∈ Ico (k * (k + 2)) (k * (k + 2) + (k + 2)) := by
    intro x; simp only [S, mem_range, mem_Ico]; ring_nf; omega
  have hsplit : S = range (k * (k + 2)) ∪ Ico (k * (k + 2)) (k * (k + 2) + (k + 2)) := by
    ext x; rw [hU, mem_union]
  have hdisj : Disjoint (range (k * (k + 2))) (Ico (k * (k + 2)) (k * (k + 2) + (k + 2))) := by
    rw [disjoint_left]; intro x hx1 hx2
    simp only [mem_range, mem_Ico] at hx1 hx2; omega
  have hno : ∀ a ∈ range (k * (k + 2)),
      ∀ b ∈ Ico (k * (k + 2)) (k * (k + 2) + (k + 2)), ¬G.Adj a b := by
    intro a _ b hb hadj
    simp only [mem_Ico] at hb
    exact absurd hadj.2.2.1 (not_lt.mpr hb.1)
  constructor
  · -- Exact degree sum: k*(k+2) vertices of degree (k+1), (k+2) vertices of degree 0
    rw [hsplit, sum_union hdisj]
    have hdeg1 : ∀ v ∈ range (k * (k + 2)), (nb G S v).card = k + 1 := by
      intro v hv
      have hv_lt : v < k * (k + 2) := mem_range.mp hv
      set b := v / (k + 2)
      have hb_lt : b < k := Nat.div_lt_of_lt_mul (by linarith)
      have hnb : nb G S v = (Ico (b * (k + 2)) ((b + 1) * (k + 2))).erase v := by
        ext u
        simp only [mem_nb, mem_erase, mem_Ico, S, mem_range, G, criticalExtremalGraph]
        constructor
        · rintro ⟨_, hne, _, hu_lt, hdiv⟩
          have hlo : b * (k + 2) ≤ u := by
            dsimp only [b]; rw [hdiv]; exact Nat.div_mul_le_self u (k + 2)
          have hhi : u < (b + 1) * (k + 2) := by
            dsimp only [b]; rw [hdiv, add_mul, one_mul]
            exact Nat.lt_div_mul_add (by omega)
          exact ⟨Ne.symm hne, hlo, hhi⟩
        · rintro ⟨hne, hlo, hhi⟩
          have hu_lt : u < k * (k + 2) :=
            lt_of_lt_of_le hhi (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb_lt))
          have hdu : u / (k + 2) = b := by
            apply le_antisymm
            · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr hlo
          exact ⟨lt_of_lt_of_le hu_lt (Nat.mul_le_mul_right _ (by omega)),
            Ne.symm hne, hv_lt, hu_lt, hdu.symm⟩
      have hv_in : v ∈ Ico (b * (k + 2)) ((b + 1) * (k + 2)) := by
        simp only [mem_Ico]
        exact ⟨Nat.div_mul_le_self v (k + 2), by
          rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)⟩
      rw [hnb, card_erase_of_mem hv_in, Nat.card_Ico]
      ring_nf; omega
    have hdeg2 : ∀ v ∈ Ico (k * (k + 2)) (k * (k + 2) + (k + 2)), (nb G S v).card = 0 := by
      intro v hv
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => ?_)
      have hv_ge : k * (k + 2) ≤ v := (mem_Ico.mp hv).1
      exact not_lt.mpr hv_ge ((mem_nb G).mp hu).2.2.1
    rw [← hsplit, sum_congr rfl hdeg1, sum_congr rfl hdeg2]
    simp [S, card_range]
    ring
  · rw [zI_disjoint_union G hU hdisj hno lam, zD_disjoint_union G hU hdisj hno _ lam,
      block_clique_zI k k le_rfl lam, isolated_block_zI k (k + 2) lam,
      block_clique_zD k k le_rfl lam, isolated_block_zD k (k + 2) (by omega) lam, mul_one]
    exact upper_bound_poly_ineq k hk

/-! ## Theorem 5: Infinite CONNECTED Counterexample Family for All `k ≥ 6` (`K_{k+2}` + pendant `K_2`) -/

/-- `K_{k+2}` on vertices `0 .. k+1`, plus a pendant `K_2` on vertices `k+2, k+3`
    joined by the bridge edge `(0, k+2)` and pendant edge `(k+2, k+3)`. -/
def connectedCliquePendant (k : ℕ) : SimpleGraph ℕ where
  Adj u v :=
    (u ≠ v ∧ u < k + 2 ∧ v < k + 2) ∨
    (u = 0 ∧ v = k + 2) ∨ (u = k + 2 ∧ v = 0) ∨
    (u = k + 2 ∧ v = k + 3) ∨ (u = k + 3 ∧ v = k + 2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hne.symm, hv, hu⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hne, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Every vertex in `range (k + 4)` connects to vertex `0` in at most 2 edges inside `range (k + 4)`,
    certifying that `connectedCliquePendant k` is connected (with radius `≤ 2`, diameter `≤ 3`). -/
theorem connectedCliquePendant_connected (k : ℕ) :
    ∀ u ∈ range (k + 4),
      u = 0 ∨ (connectedCliquePendant k).Adj 0 u ∨
      ((connectedCliquePendant k).Adj 0 (k + 2) ∧ (connectedCliquePendant k).Adj (k + 2) u) := by
  intro u hu
  have hu_lt : u < k + 4 := mem_range.mp hu
  by_cases h0 : u = 0
  · exact Or.inl h0
  · by_cases hclq : u < k + 2
    · exact Or.inr (Or.inl (Or.inl ⟨Ne.symm h0, by omega, hclq⟩))
    · by_cases hk2 : u = k + 2
      · subst hk2
        exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · have hk3 : u = k + 3 := by omega
        subst hk3
        exact Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)

/-- **Infinite Connected Counterexample Family for All `k ≥ 6` (`n = k + 4`):**
    `K_{k+2}` with a pendant `K_2` is connected, has exact degree sum `k^2 + 3k + 6 ≤ k(k + 4)`,
    has `i = 3k + 8` independent sets, and has `D_k = (k^2 + 5k + 8)/2 > i` `k`-dominating sets. -/
theorem connected_counterexample_k_ge_6 (k : ℕ) (hk : 6 ≤ k) :
    let G := connectedCliquePendant k
    let S := range (k + 4)
    (∑ v ∈ S, (nb G S v).card) = k ^ 2 + 3 * k + 6 ∧
    (∑ v ∈ S, (nb G S v).card) ≤ S.card * k ∧
    (independentSets G S).card = 3 * k + 8 ∧
    2 * (dominatingSets G S k).card = k ^ 2 + 5 * k + 8 ∧
    (independentSets G S).card < (dominatingSets G S k).card := by
  intro G S
  -- 1. Exact degrees on S = range (k + 4)
  have hdeg0 : (nb G S 0).card = k + 2 := by
    have heq : nb G S 0 = Ico 1 (k + 3) := by
      ext u
      simp only [mem_nb, mem_Ico, S, mem_range]
      change (u < k + 4 ∧ ((0 ≠ u ∧ 0 < k + 2 ∧ u < k + 2) ∨ (0 = 0 ∧ u = k + 2) ∨
        (0 = k + 2 ∧ u = 0) ∨ (0 = k + 2 ∧ u = k + 3) ∨ (0 = k + 3 ∧ u = k + 2))) ↔
        (1 ≤ u ∧ u < k + 3)
      omega
    rw [heq, Nat.card_Ico]; omega
  have hdeg_clq : ∀ v ∈ Ico 1 (k + 2), (nb G S v).card = k + 1 := by
    intro v hv
    simp only [mem_Ico] at hv
    have heq : nb G S v = (range (k + 2)).erase v := by
      ext u
      simp only [mem_nb, mem_erase, S, mem_range]
      change (u < k + 4 ∧ ((v ≠ u ∧ v < k + 2 ∧ u < k + 2) ∨ (v = 0 ∧ u = k + 2) ∨
        (v = k + 2 ∧ u = 0) ∨ (v = k + 2 ∧ u = k + 3) ∨ (v = k + 3 ∧ u = k + 2))) ↔
        (u ≠ v ∧ u < k + 2)
      omega
    rw [heq, card_erase_of_mem (mem_range.mpr hv.2), card_range]; omega
  have hdeg_k2 : (nb G S (k + 2)).card = 2 := by
    have heq : nb G S (k + 2) = {0, k + 3} := by
      ext u
      simp only [mem_nb, mem_insert, mem_singleton, S, mem_range]
      change (u < k + 4 ∧ ((k + 2 ≠ u ∧ k + 2 < k + 2 ∧ u < k + 2) ∨ (k + 2 = 0 ∧ u = k + 2) ∨
        (k + 2 = k + 2 ∧ u = 0) ∨ (k + 2 = k + 2 ∧ u = k + 3) ∨ (k + 2 = k + 3 ∧ u = k + 2))) ↔
        (u = 0 ∨ u = k + 3)
      omega
    rw [heq, card_pair (by omega)]
  have hdeg_k3 : (nb G S (k + 3)).card = 1 := by
    have heq : nb G S (k + 3) = {k + 2} := by
      ext u
      simp only [mem_nb, mem_singleton, S, mem_range]
      change (u < k + 4 ∧ ((k + 3 ≠ u ∧ k + 3 < k + 2 ∧ u < k + 2) ∨ (k + 3 = 0 ∧ u = k + 2) ∨
        (k + 3 = k + 2 ∧ u = 0) ∨ (k + 3 = k + 2 ∧ u = k + 3) ∨ (k + 3 = k + 3 ∧ u = k + 2))) ↔
        (u = k + 2)
      omega
    rw [heq, card_singleton]
  have hsum_deg : ∑ v ∈ S, (nb G S v).card = k ^ 2 + 3 * k + 6 := by
    have h1 : S = insert 0 (Ico 1 (k + 2) ∪ ({k + 2, k + 3} : Finset ℕ)) := by
      ext u; simp only [S, mem_range, mem_insert, mem_union, mem_Ico, mem_singleton]; omega
    have hd1 : (0 : ℕ) ∉ Ico 1 (k + 2) ∪ ({k + 2, k + 3} : Finset ℕ) := by
      simp only [mem_union, mem_Ico, mem_insert, mem_singleton]; omega
    have hd2 : Disjoint (Ico 1 (k + 2)) ({k + 2, k + 3} : Finset ℕ) := by
      rw [disjoint_left]; intro u hu1 hu2
      simp only [mem_Ico, mem_insert, mem_singleton] at hu1 hu2; omega
    have hd3 : (k + 2 : ℕ) ∉ ({k + 3} : Finset ℕ) := by simp
    rw [h1, sum_insert hd1, sum_union hd2, sum_insert hd3, sum_singleton,
      ← h1, hdeg0, hdeg_k2, hdeg_k3, sum_congr rfl hdeg_clq]
    simp [Nat.card_Ico]
    ring
  have havg : ∑ v ∈ S, (nb G S v).card ≤ S.card * k := by
    rw [hsum_deg, card_range]
    nlinarith
  -- 2. Exact independent set count: i = 3*k + 8 via zI_rec at v = 0!
  have hind : (independentSets G S).card = 3 * k + 8 := by
    have hq : ((independentSets G S).card : ℚ) = ((3 * k + 8 : ℕ) : ℚ) := by
      rw [← zI_one_eq_card G S, zI_rec G S 0 (mem_range.mpr (by omega)) 1, one_mul]
      have herase : ∀ u, u ∈ @Finset.erase ℕ (Classical.decEq ℕ) S 0 ↔
          u ∈ Ico 1 (k + 2) ∨ u ∈ ({k + 2, k + 3} : Finset ℕ) := by
        intro u; simp only [mem_erase, S, mem_range, mem_Ico, mem_insert, mem_singleton]; omega
      have hrest0 : rest G S 0 = {k + 3} := by
        ext u
        simp only [mem_rest, S, mem_range, mem_singleton]
        change (u ≠ 0 ∧ u < k + 4 ∧ ¬((0 ≠ u ∧ 0 < k + 2 ∧ u < k + 2) ∨ (0 = 0 ∧ u = k + 2) ∨
          (0 = k + 2 ∧ u = 0) ∨ (0 = k + 2 ∧ u = k + 3) ∨ (0 = k + 3 ∧ u = k + 2))) ↔ u = k + 3
        omega
      have hd : Disjoint (Ico 1 (k + 2)) ({k + 2, k + 3} : Finset ℕ) := by
        rw [disjoint_left]; intro u hu1 hu2
        simp only [mem_Ico, mem_insert, mem_singleton] at hu1 hu2; omega
      have hno : ∀ a ∈ Ico 1 (k + 2), ∀ b ∈ ({k + 2, k + 3} : Finset ℕ), ¬G.Adj a b := by
        intro a ha b hb hadj
        simp only [mem_Ico, mem_insert, mem_singleton] at ha hb
        rcases hadj with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hclq1 : ∀ u ∈ Ico 1 (k + 2), ∀ v ∈ Ico 1 (k + 2), u ≠ v → G.Adj u v := by
        intro u hu v hv hne
        simp only [mem_Ico] at hu hv
        exact Or.inl ⟨hne, hu.2, hv.2⟩
      have hclq2 : ∀ u ∈ ({k + 2, k + 3} : Finset ℕ), ∀ v ∈ ({k + 2, k + 3} : Finset ℕ),
          u ≠ v → G.Adj u v := by
        intro u hu v hv hne
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · exact absurd rfl hne
      rw [zI_disjoint_union G herase hd hno 1, hrest0, zI_clique G hclq1 1,
        zI_clique G hclq2 1, zI_singleton G (k + 3) 1, Nat.card_Ico, card_pair (by omega)]
      push_cast
      ring
    exact_mod_cast hq
  -- 3. Exact k-dominating set count: k+2, k+3 forced; in K_{k+2} any subset of size >= k works!
  have hdom : 2 * (dominatingSets G S k).card = k ^ 2 + 5 * k + 8 := by
    let C := range (k + 2)
    let P : Finset (Finset ℕ) := C.powersetCard k ∪ C.powersetCard (k + 1) ∪ C.powersetCard (k + 2)
    let f : Finset ℕ → Finset ℕ := fun A => A ∪ {k + 2, k + 3}
    have hdisjC : ∀ A ∈ P, Disjoint A {k + 2, k + 3} := by
      intro A hA
      have hAC : A ⊆ C := by
        rcases mem_union.mp hA with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · exact (mem_powersetCard.mp h0).1
          · exact (mem_powersetCard.mp h1).1
        · exact (mem_powersetCard.mp h2).1
      rw [disjoint_left]; intro x hxA hx23
      have hxlt : x < k + 2 := mem_range.mp (hAC hxA)
      simp only [mem_insert, mem_singleton] at hx23; omega
    have hinj : Set.InjOn f ↑P := by
      intro A1 h1 A2 h2 heq
      have hd1 := hdisjC A1 (mem_coe.mp h1)
      have hd2 := hdisjC A2 (mem_coe.mp h2)
      ext x
      have hx : x ∈ A1 ∪ {k + 2, k + 3} ↔ x ∈ A2 ∪ {k + 2, k + 3} := by
        rw [show A1 ∪ {k + 2, k + 3} = A2 ∪ {k + 2, k + 3} from heq]
      constructor
      · intro hx1
        rcases mem_union.mp (hx.mp (mem_union_left _ hx1)) with h | h
        · exact h
        · exact absurd h (disjoint_left.mp hd1 hx1)
      · intro hx2
        rcases mem_union.mp (hx.mpr (mem_union_left _ hx2)) with h | h
        · exact h
        · exact absurd h (disjoint_left.mp hd2 hx2)
    have himg : P.image f = dominatingSets G S k := by
      ext D
      simp only [mem_image, dominatingSets, demandSets, mem_filter, mem_powerset, f]
      constructor
      · rintro ⟨A, hAP, rfl⟩
        have hAC : A ⊆ C ∧ k ≤ A.card := by
          rcases mem_union.mp hAP with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1
            · exact ⟨(mem_powersetCard.mp h0).1, by rw [(mem_powersetCard.mp h0).2]⟩
            · exact ⟨(mem_powersetCard.mp h1).1, by rw [(mem_powersetCard.mp h1).2]; omega⟩
          · exact ⟨(mem_powersetCard.mp h2).1, by rw [(mem_powersetCard.mp h2).2]; omega⟩
        refine ⟨union_subset (fun x hx => mem_range.mpr (by have := mem_range.mp (hAC.1 hx); omega))
          (by intro x hx; simp only [mem_insert, mem_singleton] at hx; simp only [S, mem_range]; omega),
          fun v hv => ?_⟩
        simp only [mem_sdiff] at hv
        obtain ⟨hvS, hvD⟩ := hv
        have hv_lt : v < k + 2 := by
          have hv4 := mem_range.mp hvS
          have hnk2 : v ≠ k + 2 := fun h => hvD (mem_union_right A (by simp [h]))
          have hnk3 : v ≠ k + 3 := fun h => hvD (mem_union_right A (by simp [h]))
          omega
        have hsub_nb : A ⊆ nb G (A ∪ {k + 2, k + 3}) v := by
          intro u hu
          refine (mem_nb G).mpr ⟨mem_union_left _ hu, Or.inl ⟨?_, hv_lt, mem_range.mp (hAC.1 hu)⟩⟩
          intro heq; exact hvD (mem_union_left _ (heq ▸ hu))
        exact le_trans hAC.2 (card_le_card hsub_nb)
      · rintro ⟨hDS, hdom⟩
        have hk2D : k + 2 ∈ D := by
          by_contra h
          have h1 := hdom (k + 2) (by simp only [mem_sdiff]; exact ⟨mem_range.mpr (by omega), h⟩)
          have hle : (nb G D (k + 2)).card ≤ (nb G S (k + 2)).card :=
            card_le_card fun u hu => (mem_nb G).mpr ⟨hDS ((mem_nb G).mp hu).1, ((mem_nb G).mp hu).2⟩
          omega
        have hk3D : k + 3 ∈ D := by
          by_contra h
          have h1 := hdom (k + 3) (by simp only [mem_sdiff]; exact ⟨mem_range.mpr (by omega), h⟩)
          have hle : (nb G D (k + 3)).card ≤ (nb G S (k + 3)).card :=
            card_le_card fun u hu => (mem_nb G).mpr ⟨hDS ((mem_nb G).mp hu).1, ((mem_nb G).mp hu).2⟩
          omega
        let A := D ∩ C
        have hAC : A ⊆ C := inter_subset_right
        have hA_card_ge : k ≤ A.card := by
          by_contra hlt
          push Not at hlt
          have hex : ∃ v ∈ Ico 1 (k + 2), v ∉ A := by
            by_contra hall
            push Not at hall
            have hsub : Ico 1 (k + 2) ⊆ A := hall
            have hc := card_le_card hsub
            rw [Nat.card_Ico] at hc
            omega
          obtain ⟨v, hvI, hvA⟩ := hex
          simp only [mem_Ico] at hvI
          have hvD : v ∉ D := fun h => hvA (mem_inter.mpr ⟨h, mem_range.mpr hvI.2⟩)
          have h1 := hdom v (by simp only [mem_sdiff]; exact ⟨mem_range.mpr (by omega), hvD⟩)
          have hnb_sub : nb G D v ⊆ A := by
            intro u hu
            obtain ⟨huD, hadj⟩ := (mem_nb G).mp hu
            refine mem_inter.mpr ⟨huD, mem_range.mpr ?_⟩
            rcases hadj with ⟨_, _, hu2⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          have hle := card_le_card hnb_sub
          omega
        have hA_card_le : A.card ≤ k + 2 := by
          have := card_le_card hAC; rw [card_range] at this; exact this
        have hAP : A ∈ P := by
          simp only [P, mem_union, mem_powersetCard]
          have hcases : A.card = k ∨ A.card = k + 1 ∨ A.card = k + 2 := by omega
          rcases hcases with h0 | h1 | h2
          · exact Or.inl (Or.inl ⟨hAC, h0⟩)
          · exact Or.inl (Or.inr ⟨hAC, h1⟩)
          · exact Or.inr ⟨hAC, h2⟩
        refine ⟨A, hAP, ?_⟩
        ext x
        simp only [A, mem_union, mem_inter, mem_insert, mem_singleton, C, mem_range]
        constructor
        · rintro (⟨hxD, _⟩ | rfl | rfl)
          · exact hxD
          · exact hk2D
          · exact hk3D
        · intro hxD
          have hx4 := mem_range.mp (hDS hxD)
          by_cases hlt : x < k + 2
          · exact Or.inl ⟨hxD, hlt⟩
          · have h23 : x = k + 2 ∨ x = k + 3 := by omega
            exact Or.inr h23
    have hd1 : Disjoint (C.powersetCard k) (C.powersetCard (k + 1)) := by
      rw [disjoint_left]; intro A h1 h2
      have := (mem_powersetCard.mp h1).2; have := (mem_powersetCard.mp h2).2; omega
    have hd2 : Disjoint (C.powersetCard k ∪ C.powersetCard (k + 1)) (C.powersetCard (k + 2)) := by
      rw [disjoint_left]; intro A h1 h2
      have hc2 := (mem_powersetCard.mp h2).2
      rcases mem_union.mp h1 with ha | hb
      · have := (mem_powersetCard.mp ha).2; omega
      · have := (mem_powersetCard.mp hb).2; omega
    have hPcard : P.card = (k + 2).choose k + (k + 2).choose (k + 1) + (k + 2).choose (k + 2) := by
      dsimp only [P]
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
        card_powersetCard, card_powersetCard, card_powersetCard, card_range]
    have hch_sym : (k + 2).choose k = (k + 2).choose 2 := by
      have h := Nat.choose_symm (show k ≤ k + 2 by omega)
      simpa [show k + 2 - k = 2 by omega] using h.symm
    have hch1 : (k + 2).choose (k + 1) = k + 2 := by
      have h := Nat.choose_symm (show k + 1 ≤ k + 2 by omega)
      rw [show k + 2 - (k + 1) = 1 by omega, Nat.choose_one_right] at h
      exact h.symm
    have hch2 : (k + 2).choose (k + 2) = 1 := Nat.choose_self (k + 2)
    have h2ch : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
      rw [Nat.choose_two_right, mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 2)).two_dvd
    rw [← himg, card_image_of_injOn hinj, hPcard, hch_sym, hch1, hch2]
    linarith
  refine ⟨hsum_deg, havg, hind, hdom, ?_⟩
  nlinarith

/-! ## Theorem 6: Exact Restoration Ceiling Collapse Between `m = 3` and `m ≥ 4` (`lam = 1`) -/

/-- At `lam = 1`, the `K_4` unit-allowance floor `(11/5)^{1/4}` sits strictly below the
    `m = 3` restoration ceiling `(3/2)^{1/2}` (`11/5 < 9/4`), whereas for every `m ≥ 4`,
    the `j = m - 2` restoration ceiling `(1 + 2^{-(m-2)})^{1/2}` collapses strictly below
    `(11/5)^{1/4}` (`(1 + 2^{-(m-2)})^2 ≤ 25/16 < 11/5`). -/
theorem restoration_ceiling_collapse_m3_to_m4 :
    (11 : ℚ) / 5 < ((3 : ℚ) / 2) ^ 2 ∧
    ∀ m : ℕ, 4 ≤ m → (1 + (1 : ℚ) / (2 : ℚ) ^ (m - 2)) ^ 2 < (11 : ℚ) / 5 := by
  constructor
  · norm_num
  · intro m hm
    have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ (m - 2) := by
      have hle : 2 ≤ m - 2 := by omega
      calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
        _ ≤ (2 : ℚ) ^ (m - 2) := pow_le_pow_right₀ (by norm_num) hle
    have hfrac : (1 : ℚ) / (2 : ℚ) ^ (m - 2) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
    have hpos : 0 ≤ 1 + (1 : ℚ) / (2 : ℚ) ^ (m - 2) := by positivity
    nlinarith

#print axioms hc_ind_lower_bound
#print axioms hc_weighted_counting_lemma
#print axioms hc_k_dependent_set_bound
#print axioms hc_demand_bound
#print axioms hc_demand_comparison
#print axioms hc_uniform_taletskii
#print axioms hc_upper_bound_counterexample
#print axioms connectedCliquePendant_connected
#print axioms connected_counterexample_k_ge_6
#print axioms restoration_ceiling_collapse_m3_to_m4

end GeneralTaletskii
end
