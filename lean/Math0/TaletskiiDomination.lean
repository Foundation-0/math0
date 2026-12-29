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
# Sharp threshold for Taletskii's domination inequality

D. S. Taletskii, Sbornik Mathematics 214 (2023), 1627–1650,
doi:10.4213/sm9870e, §1. The author proved k = 1, 2.
The two-clique counterexamples for k ≥ 4 are due to Muhammad Ahmad Jalil,
https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples .

The new positive direction includes k = 3 and allows demands varying by vertex.
Every graph is restricted to a finite vertex set S. All degrees refer to that
restriction unless the set in question is given explicitly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
section
open scoped Classical
open Finset

/-! ## Counting subsets under local degree constraints -/

namespace Astra63

variable {V : Type} (G : SimpleGraph V)

def nb (S : Finset V) (v : V) := S.filter (G.Adj v)
def rest (S : Finset V) (v : V) := (S.erase v) \ nb G S v
def Good (c : V → ℕ) (S : Finset V) : Prop := ∀ v ∈ S, (nb G S v).card ≤ c v
def fam (c : V → ℕ) (S : Finset V) := S.powerset.filter (Good G c)
def cnt (c : V → ℕ) (S : Finset V) : ℚ := (fam G c S).card
def ind (S : Finset V) : ℚ := cnt G (fun _ => 0) S
def t : ℚ := 11/9
def wt (c : V → ℕ) (S : Finset V) : ℚ := t ^ (∑ x ∈ S, c x)

@[simp] lemma mem_nb {S : Finset V} {v x : V} : x ∈ nb G S v ↔ x ∈ S ∧ G.Adj v x := by simp [nb]
@[simp] lemma mem_rest {S : Finset V} {v x : V} :
    x ∈ rest G S v ↔ x ≠ v ∧ x ∈ S ∧ ¬G.Adj v x := by
  simp [rest]; grind
@[simp] lemma mem_fam {S A : Finset V} {c : V → ℕ} :
    A ∈ fam G c S ↔ A ⊆ S ∧ Good G c A := by simp [fam]
lemma ind_nonneg (S : Finset V) : 0 ≤ ind G S := by unfold ind cnt; positivity
lemma cnt_nonneg (c : V → ℕ) (S : Finset V) : 0 ≤ cnt G c S := by unfold cnt; positivity
lemma ind_mono {S T : Finset V} (h : S ⊆ T) : ind G S ≤ ind G T := by
  unfold ind cnt
  exact_mod_cast card_le_card (show fam G (fun _ => 0) S ⊆ fam G (fun _ => 0) T from
    fun _ ha => (mem_fam G).mpr ⟨Subset.trans ((mem_fam G).mp ha).1 h, ((mem_fam G).mp ha).2⟩)
end Astra63

/-! ## Deletion identities and bounds -/

namespace Astra63
variable {V : Type} (G : SimpleGraph V)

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

private lemma insert_card {A : Finset (Finset V)} {v : V} (h : ∀ a ∈ A, v ∉ a) :
    (A.image (fun a => insert v a)).card = A.card := by
  apply card_image_of_injOn
  intro a ha b hb he
  have := congrArg (fun s : Finset V => s.erase v) he
  simpa [erase_insert (h a ha), erase_insert (h b hb)] using this

lemma ind_rec (S : Finset V) (v : V) (hv : v ∈ S) :
    ind G S = ind G (S.erase v) + ind G (rest G S v) := by
  let c : V → ℕ := fun _ => 0
  let A := fam G c (S.erase v)
  let B := fam G c (rest G S v)
  let C := B.image (fun a => insert v a)
  have hd : Disjoint A C := by
    apply disjoint_left.mpr
    intro x hx hxc
    obtain ⟨b, _, rfl⟩ := mem_image.mp hxc
    exact (notMem_erase v S) (((mem_fam G).mp hx).1 (mem_insert_self ..))
  have he : fam G c S = A ∪ C := by
    ext x
    rw [mem_union]
    constructor
    · intro hx
      obtain ⟨hs, hg⟩ := (mem_fam G).mp hx
      by_cases h : v ∈ x
      · right
        refine mem_image.mpr ⟨x.erase v, (mem_fam G).mpr ⟨?_,
          good_restrict G hg (erase_subset ..)⟩, insert_erase h⟩
        intro y hy
        obtain ⟨hne, hy⟩ := mem_erase.mp hy
        exact (mem_rest G).mpr ⟨hne, hs hy, free_nb G hg h rfl y hy⟩
      · left
        exact (mem_fam G).mpr ⟨fun y hy => mem_erase.mpr ⟨by grind, hs hy⟩, hg⟩
    · rintro (hx | hx)
      · obtain ⟨hs, hg⟩ := (mem_fam G).mp hx
        exact (mem_fam G).mpr ⟨Subset.trans hs (erase_subset ..), hg⟩
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
        obtain ⟨hs, hg⟩ := (mem_fam G).mp hb
        refine (mem_fam G).mpr ⟨insert_subset hv ?_, good_extend G hg ?_⟩
        · exact fun x h => ((mem_rest G).mp (hs h)).2.1
        · exact fun x h => ((mem_rest G).mp (hs h)).2.2
  have hh : C.card = B.card := insert_card fun _ hb h =>
    ((mem_rest G).mp (((mem_fam G).mp hb).1 h)).1 rfl
  change ((fam G c S).card : ℚ) = A.card + (B.card : ℚ)
  rw [he, card_union_of_disjoint hd, hh, Nat.cast_add]


private lemma without_vertex {c : V → ℕ} {S A : Finset V} {v : V}
    (ha : A ∈ fam G c S) (hv : v ∉ A) : A ∈ fam G c (S.erase v) := by
  obtain ⟨hs, hg⟩ := (mem_fam G).mp ha
  exact (mem_fam G).mpr ⟨fun x hx => mem_erase.mpr ⟨by grind, hs hx⟩, hg⟩

private lemma isolated_vertex {c : V → ℕ} {S A : Finset V} {v : V}
    (ha : A ∈ fam G c S) (hv : v ∈ A) (hn : ∀ y ∈ A, ¬ G.Adj v y) :
    A ∈ (fam G c (rest G S v)).image (fun B => insert v B) := by
  obtain ⟨hs, hg⟩ := (mem_fam G).mp ha
  refine mem_image.mpr ⟨A.erase v, (mem_fam G).mpr ⟨?_,
    good_restrict G hg (erase_subset ..)⟩, insert_erase hv⟩
  intro y hy
  obtain ⟨hyv, hy⟩ := mem_erase.mp hy
  exact (mem_rest G).mpr ⟨hyv, hs hy, hn y hy⟩

lemma zero_rec (c : V → ℕ) (S : Finset V) (v : V) (_hv : v ∈ S) (hc : c v = 0) :
    cnt G c S ≤ cnt G c (S.erase v) + cnt G c (rest G S v) := by
  have hs : fam G c S ⊆ fam G c (S.erase v) ∪
      (fam G c (rest G S v)).image (fun B => insert v B) := by
    intro A ha
    apply mem_union.mpr
    by_cases h : v ∈ A
    · exact .inr (isolated_vertex G ha h (free_nb G ((mem_fam G).mp ha).2 h hc))
    · exact .inl (without_vertex G ha h)
  unfold cnt
  exact_mod_cast le_trans (card_le_card hs)
    (le_trans (card_union_le ..) (Nat.add_le_add_left card_image_le _))

lemma one_rec (c : V → ℕ) (S : Finset V) (v : V) (_hv : v ∈ S) (hc : c v = 1) :
    cnt G c S ≤ cnt G c (S.erase v) + cnt G c (rest G S v) +
      ∑ u ∈ nb G S v, cnt G c (if c u = 1 then rest G S v \ nb G S u else rest G S v) := by
  let T := fun u => if c u = 1 then rest G S v \ nb G S u else rest G S v
  let A := fam G c (S.erase v)
  let B := (fam G c (rest G S v)).image (fun x => insert v x)
  let C := fun u => (fam G c (T u)).image (fun x => insert v (insert u x))
  have hs : fam G c S ⊆ (A ∪ B) ∪ (nb G S v).biUnion C := by
    intro X hX
    rw [mem_union, mem_union]
    by_cases h : v ∈ X
    · by_cases hn : ∀ y ∈ X, ¬ G.Adj v y
      · exact .inl (.inr (isolated_vertex G hX h hn))
      · right
        push Not at hn
        obtain ⟨u, hu, hvu⟩ := hn
        obtain ⟨hxs, hg⟩ := (mem_fam G).mp hX
        have huv : u ≠ v := by rintro rfl; exact G.irrefl hvu
        refine mem_biUnion.mpr ⟨u, (mem_nb G).mpr ⟨hxs hu, hvu⟩, ?_⟩
        refine mem_image.mpr ⟨(X.erase v).erase u, (mem_fam G).mpr ⟨?_,
          good_restrict G hg (Subset.trans (erase_subset ..) (erase_subset ..))⟩, ?_⟩
        · intro y hy
          obtain ⟨hyu, hy⟩ := mem_erase.mp hy
          obtain ⟨hyv, hy⟩ := mem_erase.mp hy
          have hyr : y ∈ rest G S v := by
            refine (mem_rest G).mpr ⟨hyv, hxs hy, fun hvy => hyu ?_⟩
            exact card_le_one.mp ((hg v h).trans_eq hc) y ((mem_nb G).mpr ⟨hy, hvy⟩)
              u ((mem_nb G).mpr ⟨hu, hvu⟩)
          unfold T
          split
          · rename_i hcu
            refine mem_sdiff.mpr ⟨hyr, fun hyb => hyv ?_⟩
            exact card_le_one.mp ((hg u hu).trans_eq hcu) y
              ((mem_nb G).mpr ⟨hy, ((mem_nb G).mp hyb).2⟩)
              v ((mem_nb G).mpr ⟨h, hvu.symm⟩)
          · exact hyr
        · rw [insert_erase (mem_erase.mpr ⟨huv, hu⟩), insert_erase h]
    · exact .inl (.inl (without_vertex G hX h))
  have hbound : (fam G c S).card ≤ A.card + (fam G c (rest G S v)).card +
      ∑ u ∈ nb G S v, (fam G c (T u)).card := by
    refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
    · exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    · exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  unfold cnt
  exact_mod_cast hbound


lemma ind_lower (S : Finset V) (v : V) (_hv : v ∈ S) :
    ind G (S.erase v) ≥ ind G (rest G S v) +
      ∑ u ∈ nb G S v, ind G (rest G S v \ nb G S u) := by
  let c := fun _ : V => (0 : ℕ)
  let R := rest G S v
  let T := fun u => R \ nb G S u
  let A := fam G c R
  let C := fun u => (fam G c (T u)).image (fun x => insert u x)
  have hs : A ∪ (nb G S v).biUnion C ⊆ fam G c (S.erase v) := by
    intro X hX
    rcases mem_union.mp hX with h | h
    · obtain ⟨hxr, hg⟩ := (mem_fam G).mp h
      refine (mem_fam G).mpr ⟨?_, hg⟩
      intro y hy
      obtain ⟨hne, hy, _⟩ := (mem_rest G).mp (hxr hy)
      exact mem_erase.mpr ⟨hne, hy⟩
    · obtain ⟨u, hu, h⟩ := mem_biUnion.mp h
      obtain ⟨Y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨hus, hvu⟩ := (mem_nb G).mp hu
      have huv : u ≠ v := by rintro rfl; exact G.irrefl hvu
      obtain ⟨hyt, hg⟩ := (mem_fam G).mp hy
      refine (mem_fam G).mpr ⟨insert_subset (mem_erase.mpr ⟨huv, hus⟩) ?_, good_extend G hg ?_⟩
      · intro y hy
        obtain ⟨hne, hy, _⟩ := (mem_rest G).mp (mem_sdiff.mp (hyt hy)).1
        exact mem_erase.mpr ⟨hne, hy⟩
      · intro y hy huy
        obtain ⟨hyr, hny⟩ := mem_sdiff.mp (hyt hy)
        exact hny ((mem_nb G).mpr ⟨((mem_rest G).mp hyr).2.1, huy⟩)
  have hd : Disjoint A ((nb G S v).biUnion C) := by
    refine disjoint_left.mpr ?_
    intro X hA hB
    obtain ⟨u, hu, h⟩ := mem_biUnion.mp hB
    obtain ⟨Y, _, rfl⟩ := mem_image.mp h
    exact ((mem_rest G).mp (((mem_fam G).mp hA).1 (mem_insert_self ..))).2.2
      ((mem_nb G).mp hu).2
  have hp : (↑(nb G S v) : Set V).PairwiseDisjoint C := by
    intro i hi j _ hij
    refine disjoint_left.mpr ?_
    intro X hI hJ
    obtain ⟨Y, _, rfl⟩ := mem_image.mp hI
    obtain ⟨Z, hz, heq⟩ := mem_image.mp hJ
    have hm : i ∈ insert j Z := heq.symm ▸ mem_insert_self ..
    have hiz : i ∈ Z := (mem_insert.mp hm).resolve_left hij
    have hir : i ∈ R := (mem_sdiff.mp (((mem_fam G).mp hz).1 hiz)).1
    exact ((mem_rest G).mp hir).2.2 ((mem_nb G).mp hi).2
  have hsize : ∀ u ∈ nb G S v, (C u).card = (fam G c (T u)).card := by
    intro u hu
    apply insert_card
    intro Y hy huy
    have hur : u ∈ R := (mem_sdiff.mp (((mem_fam G).mp hy).1 huy)).1
    exact ((mem_rest G).mp hur).2.2 ((mem_nb G).mp hu).2
  have hbound := card_le_card hs
  rw [card_union_of_disjoint hd, card_biUnion hp, sum_congr rfl hsize] at hbound
  unfold ind cnt
  exact_mod_cast hbound

end Astra63

/-! ## Independent sets and the case of allowances at least two -/

namespace Astra63
variable {V : Type} (G : SimpleGraph V)

private def ba : ℚ := 153/100
private def bb : ℚ := 974/1000
private def degreeSum (S : Finset V) : ℕ := ∑ x ∈ S, (nb G S x).card

private lemma base_num (d : ℕ) :
    1 ≤ 1 / (ba * bb ^ (2*d)) + 1 / (ba ^ (d+1) * bb ^ (d*(d+1))) := by
  by_cases hd : 9 ≤ d
  · have hb : 0 < bb := by norm_num [bb]
    have ha : 0 < ba := by norm_num [ba]
    have h : ba * bb ^ (2*d) ≤ 1 :=
      calc
        _ ≤ ba * bb ^ 18 := by
          apply mul_le_mul_of_nonneg_left _ ha.le
          exact pow_le_pow_of_le_one hb.le (by norm_num [bb]) (by omega)
        _ ≤ _ := by norm_num [ba, bb]
    exact le_add_of_le_of_nonneg ((le_div_iff₀ (by positivity)).mpr (by simpa using h))
      (by positivity)
  · interval_cases d <;> norm_num [ba, bb]

private lemma base_erase_degree (S : Finset V) (x : V) (hx : x ∈ S) :
    degreeSum G (S.erase x) + 2 * (nb G S x).card = degreeSum G S := by
  have ee (v : V) : (nb G (S.erase x) v).card + (if G.Adj x v then 1 else 0) =
      (nb G S v).card := by
    have hn : nb G (S.erase x) v = (nb G S v).erase x := by
      ext w; simp; tauto
    rw [hn]
    split_ifs with h
    · exact card_erase_add_one ((mem_nb G).mpr ⟨hx, h.symm⟩)
    · have h' : x ∉ nb G S v := fun hm => h ((mem_nb G).mp hm).2.symm
      simp [erase_eq_of_notMem h']
  have hs := sum_congr (s₁ := S.erase x) rfl (fun v _ => ee v)
  rw [sum_add_distrib, ← sum_filter] at hs
  have hn : (S.erase x).filter (G.Adj x) = nb G S x := by
    ext w
    simp only [mem_filter, mem_erase, mem_nb]
    grind [SimpleGraph.irrefl]
  rw [hn, sum_const, smul_eq_mul, mul_one] at hs
  unfold degreeSum
  have ht := sum_erase_add _ (fun v => (nb G S v).card) hx
  omega

private lemma base_rest_degree (S : Finset V) (x : V) (hx : x ∈ S)
    (hm : ∀ y ∈ S, (nb G S x).card ≤ (nb G S y).card) :
    (rest G S x).card + ((nb G S x).card+1) = S.card ∧
    degreeSum G (rest G S x) + (nb G S x).card * ((nb G S x).card+1) ≤ degreeSum G S := by
  let R := rest G S x
  have hs : R ⊆ S := fun _ hy => ((mem_rest G).mp hy).2.1
  have hdiff : S \ R = insert x (nb G S x) := by
    ext v
    simp only [R, mem_sdiff, mem_rest, mem_insert, mem_nb]
    grind
  have hc : (S \ R).card = (nb G S x).card+1 := by
    rw [hdiff, card_insert_of_notMem (by simp)]
  constructor
  · have h1 := card_sdiff_of_subset hs
    have h2 := card_le_card hs
    change R.card + _ = _
    omega
  · have h1 : degreeSum G R ≤ ∑ v ∈ R, (nb G S v).card := by
      apply sum_le_sum
      intro v _
      apply card_le_card
      intro y hy
      exact (mem_nb G).mpr ⟨hs ((mem_nb G).mp hy).1, ((mem_nb G).mp hy).2⟩
    have h2 : (nb G S x).card * ((nb G S x).card+1) ≤
        ∑ v ∈ S \ R, (nb G S v).card := by
      calc
        _ = ∑ _v ∈ S \ R, (nb G S x).card := by simp [hc, mul_comm]
        _ ≤ _ := sum_le_sum (fun y hy => hm y (mem_sdiff.mp hy).1)
    rw [add_comm, degreeSum, degreeSum, ← sum_sdiff (f := fun v => (nb G S v).card) hs]
    exact Nat.add_le_add h2 h1

private lemma base_shift {R S : Finset V} {j k : ℕ}
    (hc : R.card + j = S.card)
    (hd : degreeSum G R + k ≤ degreeSum G S)
    (h : ba ^ R.card * bb ^ degreeSum G R ≤ ind G R) :
    (ba ^ S.card * bb ^ degreeSum G S) * (1 / (ba ^ j * bb ^ k)) ≤ ind G R := by
  have ha : 0 < ba := by norm_num [ba]
  have hb : 0 < bb := by norm_num [bb]
  refine le_trans ?_ h
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ba ^ S.card * bb ^ (degreeSum G R + k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le (by norm_num [bb]) hd) (by positivity)
    _ = _ := by rw [← hc, pow_add, pow_add]; ring

private lemma base_bound (S : Finset V) :
    ba ^ S.card * bb ^ degreeSum G S ≤ ind G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨x,hx,hm⟩ := exists_min_image S (fun x => (nb G S x).card) he
      have he := base_erase_degree G S x hx
      obtain ⟨hr1,hr2⟩ := base_rest_degree G S x hx hm
      have hp : rest G S x ⊂ S := by
        refine ⟨fun _ hy => ((mem_rest G).mp hy).2.1, fun h => ?_⟩
        exact ((mem_rest G).mp (h hx)).1 rfl
      have h1 := base_shift G (card_erase_add_one hx) he.le
        (ih (S.erase x) (erase_ssubset hx))
      rw [pow_one] at h1
      have h2 := base_shift G hr1 hr2 (ih (rest G S x) hp)
      rw [ind_rec G S x hx]
      refine le_trans ?_ (add_le_add h1 h2)
      rw [← mul_add]
      have ha : 0 < ba := by norm_num [ba]
      have hb : 0 < bb := by norm_num [bb]
      exact le_mul_of_one_le_right (by positivity) (base_num _)
    · have hs : S = ∅ := not_nonempty_iff_eq_empty.mp he
      subst S
      simp [degreeSum, ind, cnt, fam]
      exact ⟨∅, by simp [Good]⟩

lemma base_high (c : V → ℕ) (S : Finset V) (hc : ∀ v ∈ S, 2 ≤ c v)
    (hd : ∀ v ∈ S, (nb G S v).card ≤ c v + 3) :
    cnt G c S ≤ wt c S * ind G S := by
  have ha : 0 < ba := by norm_num [ba]
  have hb : 0 < bb := by norm_num [bb]
  have ht : 0 < t := by norm_num [t]
  have hu : cnt G c S ≤ 2 ^ S.card := by
    have hh := card_le_card (show fam G c S ⊆ S.powerset from filter_subset _ _)
    rw [card_powerset] at hh
    unfold cnt
    exact_mod_cast hh
  have hm : degreeSum G S ≤ (∑ x ∈ S, c x) + 3 * S.card := by
    have h := sum_le_sum hd
    simpa [sum_add_distrib, degreeSum, Nat.mul_comm] using h
  have hl : 2 * S.card ≤ ∑ x ∈ S, c x := by
    have h := sum_le_sum hc
    simpa [Nat.mul_comm] using h
  unfold wt
  apply le_trans hu
  calc
    _ ≤ ((t*bb)^2 * ba * bb^3)^S.card :=
      pow_le_pow_left₀ (by norm_num) (by norm_num [t,ba,bb]) _
    _ = (t*bb)^(2*S.card) * ba^S.card * bb^(3*S.card) := by
      rw [mul_pow, mul_pow, pow_mul, pow_mul]
    _ ≤ (t*bb)^(∑ x ∈ S, c x) * ba^S.card * bb^(3*S.card) := by
      have h := pow_le_pow_right₀ (show 1 ≤ t*bb by norm_num [t,bb]) hl
      gcongr
    _ = t^(∑ x ∈ S, c x) * (ba^S.card * bb^((∑ x ∈ S, c x)+3*S.card)) := by
      rw [mul_pow, pow_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (base_bound G S)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le (by norm_num [bb]) hm)
        (by positivity)

end Astra63

/-! ## Closed neighborhoods at degrees two and three -/

namespace Astra63
variable {V : Type} (G : SimpleGraph V)

private lemma cnt_split (c : V → ℕ) (T N : Finset V) :
    cnt G c T ≤ cnt G c N * cnt G c (T \ N) := by
  unfold cnt
  rw [← Nat.cast_mul, ← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun A => (A ∩ N, A \ N))
  · intro A hA
    obtain ⟨h, g⟩ := (mem_fam G).mp hA
    have mon : ∀ B ⊆ A, Good G c B := by
      intro B hB v hv
      exact le_trans (card_le_card (filter_subset_filter _ hB)) (g v (hB hv))
    exact mem_product.mpr ⟨(mem_fam G).mpr ⟨inter_subset_right, mon _ inter_subset_left⟩,
      (mem_fam G).mpr ⟨sdiff_subset_sdiff h (Subset.refl N), mon _ sdiff_subset⟩⟩
  · intro A _ B _ he
    change (A ∩ N, A \ N) = (B ∩ N, B \ N) at he
    simp only [Prod.mk.injEq] at he
    ext x
    have h1 := Finset.ext_iff.mp he.1 x
    have h2 := Finset.ext_iff.mp he.2 x
    simp only [mem_inter, mem_sdiff] at h1 h2
    tauto

lemma exceptional (c : V → ℕ) (S : Finset V) (v : V) (hv : v ∈ S) (hc : c v = 1)
    (hd : (nb G S v).card = 2 ∨ (nb G S v).card = 3)
    (hm : ∀ u ∈ S, c u = 1 → (nb G S v).card ≤ (nb G S u).card)
    (hall : ∀ u ∈ nb G S v, c u = 1)
    (hclosed : ∀ u ∈ nb G S v, rest G S v \ nb G S u = rest G S v)
    (ih : cnt G c (rest G S v) ≤ wt c (rest G S v) * ind G (rest G S v)) :
    cnt G c S ≤ wt c S * ind G S := by
  let N := nb G S v
  let R := rest G S v
  have hns : N ⊆ S.erase v := by
    intro u hu
    obtain ⟨hs, h⟩ := (mem_nb G).mp hu
    exact mem_erase.mpr ⟨h.ne.symm, hs⟩
  have hwt : wt c S = wt c R * t ^ (N.card + 1) := by
    have hh : ∑ u ∈ N, c u = N.card := by
      rw [sum_congr rfl hall]
      simp [N]
    have he := sum_sdiff (f := c) hns
    unfold wt
    rw [← sum_erase_add _ c hv, ← he, hh, hc, add_assoc, pow_add]
    rfl
  have hcap : cnt G c N + 1 + (N.card : ℚ) ≤ t ^ (N.card + 1) * (1 + N.card + 1 : ℚ) := by
    have hsub : fam G c N ⊆ N.powerset := filter_subset ..
    change N.card = 2 ∨ N.card = 3 at hd
    rcases hd with hd | hd
    · have hb := card_le_card hsub
      rw [card_powerset, hd] at hb
      have hq : cnt G c N ≤ 4 := by unfold cnt; exact_mod_cast hb
      rw [hd]
      norm_num [t]
      linarith
    · have hbad : N ∉ fam G c N := by
        intro h
        obtain ⟨u, hu⟩ := card_pos.mp (show 0 < N.card by omega)
        have hgood := ((mem_fam G).mp h).2 u hu
        have hdeg := hm u ((mem_nb G).mp hu).1 (hall u hu)
        have hsub' : nb G S u ⊆ insert v (nb G N u) := by
          intro w hw
          obtain ⟨hwS, huw⟩ := (mem_nb G).mp hw
          by_cases hwv : w = v
          · exact mem_insert.mpr (.inl hwv)
          · refine mem_insert.mpr (.inr ((mem_nb G).mpr ⟨?_, huw⟩))
            by_contra hn
            have hwr : w ∈ rest G S v := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwv, hwS⟩, hn⟩
            exact disjoint_left.mp (Finset.sdiff_eq_self_iff_disjoint.mp (hclosed u hu))
              hwr ((mem_nb G).mpr ⟨hwS, huw⟩)
        have hdeg' := (card_le_card hsub').trans (card_insert_le ..)
        rw [hall u hu] at hgood
        change N.card ≤ _ at hdeg
        omega
      have hb := card_lt_card ((ssubset_iff_of_subset hsub).mpr
        ⟨N, mem_powerset.mpr (Subset.refl _), hbad⟩)
      rw [card_powerset, hd] at hb
      have hq : cnt G c N ≤ 7 := by unfold cnt; exact_mod_cast (show (fam G c N).card ≤ 7 by omega)
      rw [hd]
      norm_num [t]
      linarith
  have hind : (1 + (N.card : ℚ) + 1) * ind G R ≤ ind G S := by
    have hh := ind_lower G S v hv
    rw [sum_congr rfl (fun u hu => congrArg (ind G) (hclosed u hu)), sum_const, nsmul_eq_mul] at hh
    rw [ind_rec G S v hv]
    change ind G R + (N.card : ℚ) * ind G R ≤ ind G (S.erase v) at hh
    change _ ≤ ind G (S.erase v) + ind G R
    linarith
  have hcnt : cnt G c S ≤ (cnt G c N + 1 + (N.card : ℚ)) * cnt G c R := by
    have hh := one_rec G c S v hv hc
    have he (u : V) (hu : u ∈ nb G S v) :
        cnt G c (if c u = 1 then rest G S v \ nb G S u else rest G S v) = cnt G c R := by
      rw [if_pos (hall u hu), hclosed u hu]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul] at hh
    have hs : cnt G c (S.erase v) ≤ cnt G c N * cnt G c R := cnt_split G c _ N
    change _ ≤ cnt G c (S.erase v) + cnt G c R + (N.card : ℚ) * cnt G c R at hh
    linarith
  have ht : 0 ≤ t := by norm_num [t]
  have hw : 0 ≤ wt c R := pow_nonneg ht _
  rw [hwt]
  calc
    _ ≤ _ := hcnt
    _ ≤ (t ^ (N.card + 1) * (1 + (N.card : ℚ) + 1)) * (wt c R * ind G R) :=
      mul_le_mul hcap ih (cnt_nonneg G c R) (by positivity)
    _ = wt c R * t ^ (N.card + 1) * ((1 + (N.card : ℚ) + 1) * ind G R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hind (by positivity)

end Astra63

/-! ## The weighted estimate by induction -/

namespace Astra63
variable {V : Type} (G : SimpleGraph V)

private lemma tpos : 0 < t := by norm_num [t]
private lemma tone : 1 ≤ t := by norm_num [t]
private lemma wpos (c : V → ℕ) (S : Finset V) : 0 < wt c S := pow_pos tpos _
private lemma wmono (c : V → ℕ) {S T : Finset V} (h : S ⊆ T) : wt c S ≤ wt c T :=
  pow_le_pow_right₀ tone (sum_le_sum_of_subset h)

private lemma rmv_one (c : V → ℕ) {S T : Finset V} (h : S ⊆ T)
    (hs : S ≠ T) (hp : ∀ x ∈ T, 1 ≤ c x) : wt c S * t ≤ wt c T := by
  unfold wt
  rw [← pow_succ]
  apply pow_le_pow_right₀ tone
  obtain ⟨x, hx, hx'⟩ := (ssubset_iff_of_subset h).mp (Finset.ssubset_iff_subset_ne.mpr ⟨h, hs⟩)
  have hle := sum_le_sum_of_subset (f := c) (show insert x S ⊆ T from insert_subset hx h)
  rw [sum_insert hx'] at hle
  have := hp x hx
  omega

private lemma nb_sub_er (S : Finset V) (v : V) : nb G S v ⊆ S.erase v := by
  intro u hu
  obtain ⟨h, a⟩ := (mem_nb G).mp hu
  exact mem_erase.mpr ⟨a.ne.symm, h⟩

private def q (d b : ℕ) : ℚ := max (t - 1) (1 / t ^ (d + b))
private def bonus (d b : ℕ) : ℚ :=
  if b = 0 ∧ (d = 2 ∨ d = 3) then q d b - q d b / t else 0

private lemma rate (d b : ℕ) (hd : d ≤ 4) (hb : b ≤ d) :
    q d b * (1 + (b : ℚ)) + (↑(d - b) : ℚ) * (q d b - (t - 1)) - bonus d b ≤
      t + (t - 1) := by
  have tbl : ∀ i j : Fin 5, j.val ≤ i.val →
      q i.val j.val * (1 + (j.val : ℚ)) + (↑(i.val - j.val) : ℚ) *
        (q i.val j.val - (t - 1)) - bonus i.val j.val ≤ t + (t - 1) := by
    decide +kernel
  exact tbl ⟨d, by omega⟩ ⟨b, by omega⟩ hb

private lemma weight_drop (c : V → ℕ) (S : Finset V) (v : V) (hp : ∀ x ∈ S, 1 ≤ c x) :
    wt c (rest G S v) ≤ wt c (S.erase v) * q (nb G S v).card
      ((nb G S v).filter fun u => c u ≠ 1).card := by
  let N := nb G S v
  let B := N.filter fun u => c u ≠ 1
  have hn : N.card + B.card ≤ ∑ u ∈ N, c u := by
    calc
      _ = ∑ u ∈ N, (1 + if c u ≠ 1 then 1 else 0) := by
        rw [sum_add_distrib, ← sum_filter]; simp [B]
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        have := hp u ((mem_nb G).mp hu).1
        split <;> omega
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (wpos c (S.erase v)).le)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos tpos _)]
  unfold wt
  rw [← pow_add]
  apply pow_le_pow_right₀ tone
  rw [← sum_sdiff (f := c) (nb_sub_er G S v)]
  exact Nat.add_le_add_left hn _

private lemma save_sum (N : Finset V) (f g : V → ℚ) (p : ℚ)
    (h : ∀ u ∈ N, f u ≤ g u)
    (hs : p = 0 ∨ ∃ u ∈ N, f u + p ≤ g u) :
    (∑ u ∈ N, f u) + p ≤ ∑ u ∈ N, g u := by
  rcases hs with rfl | ⟨u, hu, he⟩
  · simpa using sum_le_sum h
  · rw [← sum_erase_add N f hu, ← sum_erase_add N g hu, add_assoc]
    exact add_le_add (sum_le_sum fun _ hy => h _ (mem_of_mem_erase hy)) he

private def price (Q : ℚ) (k : ℕ) : ℚ := if k = 1 then Q - (t - 1) else Q

private lemma prices (c : V → ℕ) (N : Finset V) (Q : ℚ) :
    ∑ u ∈ N, price Q (c u) =
      (((N.filter fun u => c u ≠ 1).card : ℚ) * Q +
        ↑(N.card - (N.filter fun u => c u ≠ 1).card) * (Q - (t - 1))) := by
  let B := N.filter fun u => c u ≠ 1
  have hb : B ⊆ N := filter_subset _ _
  have h₁ : ∑ u ∈ B, price Q (c u) = (B.card : ℚ) * Q := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun u hu => if_neg (mem_filter.mp hu).2
  have h₂ : ∑ u ∈ N \ B, price Q (c u) = (↑(N.card - B.card) : ℚ) * (Q - (t-1)) := by
    rw [← card_sdiff_of_subset hb, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro u hu
    apply if_pos
    by_contra hn
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, hn⟩)
  rw [← sum_sdiff (f := fun u => price Q (c u)) hb, h₁, h₂, add_comm]

private lemma branch_cost (c : V → ℕ) (R P : Finset V) (k : ℕ) (W Q : ℚ)
    (hp : P ⊆ R) (hw : 0 ≤ W) (hq : t - 1 ≤ Q)
    (hwt : wt c R ≤ W * Q)
    (hr : cnt G c R ≤ wt c R * ind G R)
    (hi : cnt G c P ≤ wt c P * ind G P) :
    cnt G c (if k = 1 then P else R) ≤
      W * (price Q k * ind G R + (t - 1) * ind G P) := by
  have ht := sub_nonneg.mpr tone
  unfold price
  split
  · have h₁ := mul_le_mul_of_nonneg_right ((wmono c hp).trans hwt) (ind_nonneg G P)
    have h₂ := mul_le_mul_of_nonneg_left (ind_mono G hp)
      (mul_nonneg hw (sub_nonneg.mpr hq))
    linarith only [hi,h₁,h₂]
  · have h₁ := mul_le_mul_of_nonneg_right hwt (ind_nonneg G R)
    have h₂ := mul_nonneg hw (mul_nonneg ht (ind_nonneg G P))
    linarith only [hr,h₁,h₂]

private lemma branch_gain (c : V → ℕ) (R P : Finset V) (W Q : ℚ)
    (hp : P ⊆ R) (hne : P ≠ R) (hpos : ∀ x ∈ R, 1 ≤ c x)
    (hw : 0 ≤ W) (hq : t - 1 ≤ Q / t)
    (hwt : wt c R ≤ W * Q)
    (hi : cnt G c P ≤ wt c P * ind G P) :
    cnt G c P + W * ((Q - Q / t) * ind G R) ≤
      W * (price Q 1 * ind G R + (t - 1) * ind G P) := by
  have h₀ : wt c P ≤ W * (Q / t) := by
    rw [← mul_div_assoc, le_div_iff₀ tpos]
    exact (rmv_one c hp hne hpos).trans hwt
  have h₁ := mul_le_mul_of_nonneg_right h₀ (ind_nonneg G P)
  have h₂ := mul_le_mul_of_nonneg_left (ind_mono G hp) (mul_nonneg hw (sub_nonneg.mpr hq))
  rw [price, if_pos rfl]
  linarith only [hi,h₁,h₂]


-- Sum the three kinds of branches. All weights are rational.
private lemma collect_bound (A B W Q P J F E : ℚ)
    (hw : 0 ≤ W) (hb : 0 ≤ B)
    (hl : B + J ≤ A) (hc : Q + P - E ≤ t + (t - 1))
    (hs : F + W * (E * B) ≤ W * (P * B + (t - 1) * J)) :
    W*A + W*Q*B + F ≤ W*t*(A+B) := by
  have h₁ := mul_le_mul_of_nonneg_left hl (mul_nonneg hw (sub_nonneg.mpr tone))
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg hw hb)
  linarith only [hs, h₁, h₂]


private lemma cap_one (c : V → ℕ) (S : Finset V) (v : V) (hv : v ∈ S)
    (hc : c v = 1) (hd : (nb G S v).card ≤ 4)
    (hm : ∀ u ∈ S, c u = 1 → (nb G S v).card ≤ (nb G S u).card)
    (hpos : ∀ u ∈ S, 1 ≤ c u)
    (ih : ∀ T ⊂ S, cnt G c T ≤ wt c T * ind G T) :
    cnt G c S ≤ wt c S * ind G S := by
  let N := nb G S v
  let R := rest G S v
  let P := fun u => R \ nb G S u
  let d := N.card
  let b := (N.filter fun u => c u ≠ 1).card
  let W := wt c (S.erase v)
  let Q := q d b
  have hw := (wpos c (S.erase v)).le
  have hb : b ≤ d := card_le_card (filter_subset ..)
  have hr : R ⊂ S :=
    ⟨fun _ hy => ((mem_rest G).mp hy).2.1, fun h => ((mem_rest G).mp (h hv)).1 rfl⟩
  have hP (u : V) : P u ⊆ R := sdiff_subset
  have ip (u : V) := ih (P u) (lt_of_le_of_lt (hP u) hr)
  have iw : wt c R ≤ W * Q := weight_drop G c S v hpos
  have hR := ih R hr
  have hW : wt c S = W * t := by
    unfold W wt
    rw [← sum_erase_add _ c hv, hc, pow_succ]
  by_cases bad : (b = 0 ∧ (d = 2 ∨ d = 3)) ∧ (∀ u ∈ N, P u = R)
  · have hall : ∀ u ∈ N, c u = 1 := by
      intro u hu
      by_contra hn
      have : 0 < b := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hn⟩⟩
      exact this.ne' bad.1.1
    exact exceptional G c S v hv hc bad.1.2 hm hall bad.2 hR
  let f := fun u => cnt G c (if c u = 1 then P u else R)
  let g := fun u => W * (price Q (c u) * ind G R + (t-1) * ind G (P u))
  have hsum : (∑ u ∈ N, f u) + W * (bonus d b * ind G R) ≤ ∑ u ∈ N, g u := by
    apply save_sum
    · intro u _
      exact branch_cost G c R (P u) (c u) W Q (hP u) hw (le_max_left ..) iw hR (ip u)
    by_cases need : b = 0 ∧ (d = 2 ∨ d = 3)
    · right
      have notclosed : ¬∀ u ∈ N, P u = R := fun h => bad ⟨need, h⟩
      push Not at notclosed
      obtain ⟨u, hu, hu'⟩ := notclosed
      have cu : c u = 1 := by
        by_contra hn
        have : 0 < b := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hn⟩⟩
        exact this.ne' need.1
      have hq : t - 1 ≤ Q / t := by
        unfold Q
        rw [need.1]
        rcases need.2 with he | he <;> rw [he] <;> norm_num [q, t, max_def]
      refine ⟨u, hu, ?_⟩
      dsimp only [f, g]
      rw [cu, if_pos rfl, bonus, if_pos need]
      exact branch_gain G c R (P u) W Q (hP u) hu' (fun x hx => hpos x (hr.1 hx)) hw hq iw (ip u)
    · left
      simp [bonus, need]
  have hsum' : (∑ u ∈ N, f u) + W * (bonus d b * ind G R) ≤ W *
      ((∑ u ∈ N, price Q (c u)) * ind G R + (t - 1) * ∑ u ∈ N, ind G (P u)) := by
    simpa only [g, ← mul_sum, sum_add_distrib, ← sum_mul] using hsum
  have hrate : Q + (∑ u ∈ N, price Q (c u)) - bonus d b ≤ t + (t-1) := by
    rw [prices]
    change Q + (↑b * Q + ↑(d-b) * (Q - (t-1))) - bonus d b ≤ t + (t-1)
    unfold Q
    linarith only [rate d b hd hb]
  refine (one_rec G c S v hv hc).trans ?_
  rw [hW, ind_rec G S v hv]
  refine (add_le_add (add_le_add (ih (S.erase v) (erase_ssubset hv))
    (hR.trans (mul_le_mul_of_nonneg_right iw (ind_nonneg G R)))) le_rfl).trans ?_
  exact collect_bound _ _ W Q _ _ _ _ hw (ind_nonneg G R)
    (ind_lower G S v hv) hrate hsum'


/-- Weighted comparison for all local degree allowances, including zero. -/
theorem high (c : V → ℕ) (S : Finset V) (hd : ∀ v ∈ S, (nb G S v).card ≤ c v + 3) :
    cnt G c S ≤ wt c S * ind G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have smaller : ∀ T ⊂ S, cnt G c T ≤ wt c T * ind G T := by
      intro T ht
      apply ih T ht
      intro v hv
      exact (card_le_card (filter_subset_filter _ ht.1)).trans (hd v (ht.1 hv))
    by_cases hz : ∃ v ∈ S, c v = 0
    · obtain ⟨v,hv,hc⟩ := hz
      have hr : rest G S v ⊂ S :=
        ⟨fun _ hy => ((mem_rest G).mp hy).2.1, fun h => ((mem_rest G).mp (h hv)).1 rfl⟩
      rw [ind_rec G S v hv, mul_add]
      refine (zero_rec G c S v hv hc).trans (add_le_add ?_ ?_)
      · exact (smaller _ (erase_ssubset hv)).trans
          (mul_le_mul_of_nonneg_right (wmono c (erase_subset ..)) (ind_nonneg ..))
      · exact (smaller _ hr).trans
          (mul_le_mul_of_nonneg_right (wmono c hr.1) (ind_nonneg ..))
    have hp : ∀ u ∈ S, 1 ≤ c u := fun u hu =>
      Nat.one_le_iff_ne_zero.mpr (fun h => hz ⟨u, hu, h⟩)
    by_cases h : (S.filter fun v => c v = 1).Nonempty
    · obtain ⟨v,hv,hm⟩ := exists_min_image _ (fun v => (nb G S v).card) h
      obtain ⟨hs,hc⟩ := mem_filter.mp hv
      have hh := hd v hs
      exact cap_one G c S v hs hc (by omega)
        (fun u hu he => hm u (mem_filter.mpr ⟨hu,he⟩)) hp smaller
    · apply base_high G c S _ hd
      intro u hu
      have hne : c u ≠ 1 := fun he => h ⟨u,mem_filter.mpr ⟨hu,he⟩⟩
      have := hp u hu
      omega

end Astra63

/-! ## Domination with nonconstant vertex demands -/

namespace Astra63
variable {V : Type} (G : SimpleGraph V)

/-- Subsets D of S meeting the demands of every vertex in S outside D. -/
def demandSets (S : Finset V) (r : V → ℕ) :=
  S.powerset.filter (fun D => ∀ v ∈ S \ D, r v ≤ (nb G D v).card)

def dominatingSets (S : Finset V) (k : ℕ) := demandSets G S (fun _ => k)

def independentOn (I : Finset V) : Prop := ∀ v ∈ I, ∀ w ∈ I, ¬G.Adj v w

/-- All independent subsets of the induced graph on S, including the empty set. -/
def independentSets (S : Finset V) :=
  S.powerset.filter (independentOn G)

lemma independent_card (S : Finset V) :
    ((independentSets G S).card : ℚ) = ind G S := by
  have he : independentSets G S = fam G (fun _ => 0) S := by
    ext I
    rw [mem_fam, independentSets, mem_filter, mem_powerset]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h v hv
      apply Nat.le_zero.mpr
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact h v hv w ((mem_nb G).mp hw).1 ((mem_nb G).mp hw).2
    · intro h v hv w hw hadj
      have hp := card_pos.mpr (show (nb G I v).Nonempty from
        ⟨w, (mem_nb G).mpr ⟨hw, hadj⟩⟩)
      exact (not_lt.mpr (h v hv)) hp
  rw [he]
  rfl

private lemma nb_total {S D : Finset V} (h : D ⊆ S) (v : V) :
    (nb G (S \ D) v).card + (nb G D v).card = (nb G S v).card := by
  have he : nb G (S \ D) v = nb G S v \ nb G D v := by
    ext
    simp only [mem_nb, mem_sdiff]
    tauto
  rw [he]
  exact card_sdiff_add_card_eq_card (fun _ hx =>
    (mem_nb G).mpr ⟨h ((mem_nb G).mp hx).1, ((mem_nb G).mp hx).2⟩)

/-- Taking complements turns domination into an internal degree bound. -/
lemma demand_count (S : Finset V) (r : V → ℕ) :
    ((demandSets G S r).card : ℚ) =
      cnt G (fun v => (nb G S v).card - r v) (S.filter fun v => r v ≤ (nb G S v).card) := by
  unfold cnt
  congr 1
  apply card_bij (fun D _ => S \ D)
  · intro D hD
    obtain ⟨hsub, hdom⟩ := mem_filter.mp hD
    have hdeg := nb_total G (mem_powerset.mp hsub)
    apply (mem_fam G).mpr
    constructor
    · intro v hv
      exact mem_filter.mpr ⟨(mem_sdiff.mp hv).1, by
        have := hdeg v
        have := hdom v hv
        omega⟩
    · intro v hv
      have := hdeg v
      have := hdom v hv
      change _ ≤ (nb G S v).card - r v
      omega
  · intro D hD E hE he
    have hh := congrArg (fun A => S \ A) he
    exact (Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hD).1)).symm.trans
      (hh.trans (Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hE).1)))
  · intro A hA
    obtain ⟨hsub, hcap⟩ := (mem_fam G).mp hA
    have hs : A ⊆ S := Subset.trans hsub (filter_subset ..)
    have he := Finset.sdiff_sdiff_eq_self hs
    refine ⟨S \ A, mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, ?_⟩, he⟩
    rw [he]
    intro v hv
    have h₁ := (mem_filter.mp (hsub hv)).2
    have h₂ : (nb G A v).card ≤ (nb G S v).card - r v := hcap v hv
    have h₃ := nb_total G hs v
    omega

lemma exact_demands (S : Finset V) (r : V → ℕ) (hr : ∀ v ∈ S, (nb G S v).card = r v) :
    (demandSets G S r).card = (independentSets G S).card := by
  have he : ((demandSets G S r).card : ℚ) = (independentSets G S).card := by
    rw [independent_card, demand_count, filter_true_of_mem (fun v hv => (hr v hv).ge)]
    have h : fam G (fun v => (nb G S v).card - r v) S = fam G (fun _ => 0) S := by
      ext A
      rw [mem_fam, mem_fam]
      refine and_congr_right fun hs => ?_
      unfold Good
      exact forall_congr' (fun v => forall_congr' fun hv => by simp [hr v (hs hv)])
    unfold ind cnt
    rw [h]
  exact_mod_cast he

private lemma independent_pos (S : Finset V) : 0 < ind G S := by
  unfold ind cnt
  exact_mod_cast card_pos.mpr ⟨∅, (mem_fam G).mpr ⟨empty_subset _, by simp [Good]⟩⟩

private lemma remove_cost (U B : Finset V) :
    ind G U ≤ (2 : ℚ) ^ B.card * ind G (U \ B) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert v B hv ih =>
    have hu : ind G (U \ B) ≤ 2 * ind G ((U \ B).erase v) := by
      by_cases h : v ∈ U \ B
      · rw [ind_rec G _ _ h, two_mul]
        exact add_le_add le_rfl (ind_mono G (show rest G (U \ B) v ⊆ (U \ B).erase v
          from sdiff_subset))
      · rw [erase_eq_of_notMem h]
        linarith [ind_nonneg G (U \ B)]
    rw [sdiff_insert, card_insert_of_notMem hv, pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left hu (by positivity))

/-- Restoring a vertex of degree below k pays strictly more than its deficit. -/
private lemma restore_one {S U : Finset V} {v : V} {r : V → ℕ} (hk : ∀ x ∈ S, r x ≤ 3)
    (hv : v ∉ U) (hs : insert v U ⊆ S) (hd : (nb G S v).card < r v) :
    t ^ (r v - (nb G S v).card) * ind G U < ind G (insert v U) := by
  have hm : (nb G (insert v U) v).card ≤ (nb G S v).card :=
    card_le_card fun _ hx =>
      (mem_nb G).mpr ⟨hs ((mem_nb G).mp hx).1, ((mem_nb G).mp hx).2⟩
  have he : rest G (insert v U) v = U \ nb G (insert v U) v := by
    unfold rest
    rw [erase_insert hv]
  have hremove : ind G U ≤ 2 ^ (nb G S v).card * ind G (rest G (insert v U) v) := by
    rw [he]
    exact (remove_cost G U _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm) (ind_nonneg G _))
  have hp := independent_pos G U
  rw [ind_rec G _ v (mem_insert_self ..), erase_insert hv]
  generalize (nb G S v).card = d at hd hremove ⊢
  have hk' := hk v (hs (mem_insert_self ..))
  generalize r v = k at hd hk' ⊢
  have hd' : d ≤ 2 := by omega
  interval_cases d <;> interval_cases k <;> norm_num [t] at * <;> linarith

private lemma restore_all {S H : Finset V} {r : V → ℕ} (hk : ∀ x ∈ S, r x ≤ 3)
    (hs : H ⊆ S) (hlow : ∀ v ∈ S \ H, (nb G S v).card < r v)
    (hne : (S \ H).Nonempty) :
    t ^ (∑ v ∈ S \ H, (r v - (nb G S v).card)) * ind G H < ind G S := by
  suffices h : ∀ L ⊆ S \ H, L.Nonempty →
      t ^ (∑ v ∈ L, (r v - (nb G S v).card)) * ind G H < ind G (L ∪ H) by
    simpa [union_comm, union_sdiff_of_subset hs] using h _ (Subset.refl _) hne
  intro L
  induction L using Finset.induction_on with
  | empty => simp
  | @insert v L hv ih =>
    intro hL _
    obtain ⟨hvs, hvh⟩ := mem_sdiff.mp (hL (mem_insert_self ..))
    have hl : L ⊆ S \ H := fun _ hx => hL (mem_insert_of_mem hx)
    have hle : t ^ (∑ x ∈ L, (r x - (nb G S x).card)) * ind G H ≤ ind G (L ∪ H) := by
      by_cases hn : L.Nonempty
      · exact (ih hl hn).le
      · simp [not_nonempty_iff_eq_empty.mp hn]
    rw [sum_insert hv, pow_add, mul_assoc, insert_union]
    refine (mul_le_mul_of_nonneg_left hle (by unfold t; positivity)).trans_lt ?_
    exact restore_one G hk (by simp [hv, hvh]) (insert_subset hvs
      (union_subset (Subset.trans hl sdiff_subset) hs)) (hlow v (hL (mem_insert_self ..)))

/-- An exponential bound without an average-degree assumption. -/
theorem demand_bound (S : Finset V) (r : V → ℕ) (hk : ∀ v ∈ S, r v ≤ 3) :
    t ^ (∑ v ∈ S, r v) * ((demandSets G S r).card : ℚ) ≤
    t ^ (∑ v ∈ S, (nb G S v).card) * (independentSets G S).card ∧
    ((∃ v ∈ S, (nb G S v).card < r v) →
    t ^ (∑ v ∈ S, r v) * ((demandSets G S r).card : ℚ) <
    t ^ (∑ v ∈ S, (nb G S v).card) * (independentSets G S).card) := by
  have tpos : 0 < t := by norm_num [t]
  let H := S.filter (fun v => r v ≤ (nb G S v).card)
  let c := fun v => (nb G S v).card - r v
  let L := S \ H
  let D := ∑ v ∈ L, (r v - (nb G S v).card)
  have hs : H ⊆ S := filter_subset ..
  have hlow : ∀ v ∈ L, (nb G S v).card < r v := by
    intro v hv
    obtain ⟨hv, hvh⟩ := mem_sdiff.mp hv
    exact lt_of_not_ge (fun h => hvh (mem_filter.mpr ⟨hv, h⟩))
  have hd : ∀ v ∈ H, (nb G H v).card ≤ c v + 3 := by
    intro v hv
    have hm : (nb G H v).card ≤ (nb G S v).card :=
      card_le_card (filter_subset_filter _ hs)
    have := hk v (hs hv)
    dsimp only [c]
    omega
  have he : (∑ v ∈ S, r v) + (∑ v ∈ H, c v) =
      (∑ v ∈ S, (nb G S v).card) + D := by
    have ha : (∑ v ∈ H, c v) + (∑ v ∈ H, r v) = ∑ v ∈ H, (nb G S v).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => Nat.sub_add_cancel (mem_filter.mp hv).2
    have hb : D + (∑ v ∈ L, (nb G S v).card) = ∑ v ∈ L, r v := by
      unfold D
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => Nat.sub_add_cancel (hlow v hv).le
    rw [← sum_sdiff (f := r) hs, ← sum_sdiff (f := fun v => (nb G S v).card) hs]
    unfold L at hb
    omega
  rw [demand_count, independent_card]
  have hbound : t ^ (∑ v ∈ S, r v) * cnt G c H ≤
      t ^ (∑ v ∈ S, (nb G S v).card) * (t ^ D * ind G H) := by
    refine (mul_le_mul_of_nonneg_left (high G c H hd) (pow_nonneg tpos.le _)).trans ?_
    unfold wt
    rw [← mul_assoc, ← pow_add, he, pow_add, mul_assoc]
  by_cases hn : L.Nonempty
  · have hlt := hbound.trans_lt (mul_lt_mul_of_pos_left
      (restore_all G hk hs hlow hn) (pow_pos tpos _))
    exact ⟨hlt.le,fun _ => hlt⟩
  · have heq : H = S := by
      apply Subset.antisymm hs
      exact fun x hx => by_contra fun h => hn ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩
    have hz : D = 0 := by simp [D,not_nonempty_iff_eq_empty.mp hn]
    rw [hz, pow_zero, one_mul, congrArg (ind G) heq] at hbound
    refine ⟨hbound, ?_⟩
    rintro ⟨v,hv,hlt⟩
    exact (not_lt.mpr (mem_filter.mp (show v ∈ H from heq.symm ▸ hv)).2 hlt).elim

/-- The total demand controls the count, even when demands vary by vertex. -/
theorem demand_comparison (S : Finset V) (r : V → ℕ) (hk : ∀ v ∈ S, r v ≤ 3)
    (havg : (∑ v ∈ S, (nb G S v).card) ≤ ∑ v ∈ S, r v) :
    (demandSets G S r).card ≤ (independentSets G S).card ∧
    ((demandSets G S r).card = (independentSets G S).card ↔
      ∀ v ∈ S, (nb G S v).card = r v) := by
  by_cases hr : ∀ v ∈ S, (nb G S v).card = r v
  · exact ⟨(exact_demands G S r hr).le, fun _ => hr, exact_demands G S r⟩
  have ex : ∃ v ∈ S, (nb G S v).card < r v := by
    by_contra! he
    push Not at hr
    obtain ⟨v,hv,hne⟩ := hr
    exact (not_lt.mpr havg) (sum_lt_sum he ⟨v,hv,lt_of_le_of_ne (he v hv) hne.symm⟩)
  have hlt : (demandSets G S r).card < (independentSets G S).card := by
    have ht : 1 ≤ t := by norm_num [t]
    have hh := ((demand_bound G S r hk).2 ex).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht havg)
        (Nat.cast_nonneg (α := ℚ) (independentSets G S).card))
    have := lt_of_mul_lt_mul_left hh (pow_nonneg (by norm_num [t] : 0 ≤ t) _)
    exact_mod_cast this
  exact ⟨hlt.le, fun he => (hlt.ne he).elim, exact_demands G S r⟩

lemma domination_count (S : Finset V) (k : ℕ) :
    ((dominatingSets G S k).card : ℚ) =
      cnt G (fun v => (nb G S v).card - k) (S.filter fun v => k ≤ (nb G S v).card) :=
  demand_count G S (fun _ => k)

/-- Taletskii's inequality for all k ≤ 3, including the equality criterion. -/
theorem taletskii_le_three (S : Finset V) (k : ℕ) (hk : k ≤ 3)
    (havg : (∑ v ∈ S, (nb G S v).card) ≤ S.card * k) :
    (dominatingSets G S k).card ≤ (independentSets G S).card ∧
    ((dominatingSets G S k).card = (independentSets G S).card ↔
      ∀ v ∈ S, (nb G S v).card = k) :=
  demand_comparison G S (fun _ => k) (fun _ _ => hk) (by simpa using havg)

end Astra63

/-! ## Jalil’s two disjoint cliques -/

namespace Astra63

/-- The graph induced on range (k+4) consists of disjoint cliques of sizes 2 and k+2. -/
def twoCliques : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ (u < 2 ↔ v < 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def bigPart (k : ℕ) := Ico 2 (k+4)

private lemma mem_bigPart {v k : ℕ} : v ∈ bigPart k ↔ 2 ≤ v ∧ v < k+4 :=
  mem_Ico

private lemma bigPart_card (k : ℕ) : (bigPart k).card = k+2 := by
  rw [bigPart, Nat.card_Ico]; omega

private lemma twoCliques_degrees (k v : ℕ) (hv : v ∈ range (k+4)) :
    (nb twoCliques (range (k+4)) v).card = if v < 2 then 1 else k+1 := by
  rw [mem_range] at hv
  split_ifs with ht
  · have he : nb twoCliques (range (k+4)) v = (range 2).erase v := by
      ext w
      simp only [mem_nb, mem_range, mem_erase, twoCliques]
      omega
    rw [he, card_erase_of_mem (mem_range.mpr ht), card_range]
  · have he : nb twoCliques (range (k+4)) v = (bigPart k).erase v := by
      ext w
      simp only [mem_nb, mem_range, mem_erase, mem_bigPart, twoCliques]
      omega
    rw [he, card_erase_of_mem (mem_bigPart.mpr ⟨by omega,hv⟩), bigPart_card]
    omega

lemma twoCliques_total (k : ℕ) :
    (∑ v ∈ range (k+4), (nb twoCliques (range (k+4)) v).card) =
      2 + (k+2)*(k+1) := by
  have hs : range (k+4) = range 2 ∪ bigPart k := by
    ext v; simp only [mem_range, mem_union, mem_bigPart]; omega
  have hd : Disjoint (range 2) (bigPart k) := by
    simp only [disjoint_left, mem_range, mem_bigPart]
    omega
  rw [sum_congr rfl (twoCliques_degrees k), hs, sum_union hd]
  have h1 (v : ℕ) (hv : v ∈ range 2) : (if v < 2 then 1 else k+1) = 1 :=
    if_pos (mem_range.mp hv)
  have h2 (v : ℕ) (hv : v ∈ bigPart k) : (if v < 2 then 1 else k+1) = k+1 :=
    if_neg (not_lt.mpr (mem_bigPart.mp hv).1)
  rw [sum_congr rfl h1, sum_congr rfl h2]
  simp [bigPart_card]

private def atMostOne (S : Finset ℕ) : Finset (Finset ℕ) :=
  S.powersetCard 0 ∪ S.powersetCard 1

private lemma atMostOne_iff {A S : Finset ℕ} :
    A ∈ atMostOne S ↔ A ⊆ S ∧ A.card ≤ 1 := by
  simp only [atMostOne, mem_union, mem_powersetCard]
  grind

private lemma atMostOne_card (S : Finset ℕ) : (atMostOne S).card = 1 + S.card := by
  have h : Disjoint (S.powersetCard 0) (S.powersetCard 1) := by
    simp only [disjoint_left, mem_powersetCard]; omega
  rw [atMostOne, card_union_of_disjoint h, card_powersetCard, card_powersetCard]
  simp

lemma twoCliques_independent (k : ℕ) :
    (independentSets twoCliques (range (k+4))).card = 3*(k+3) := by
  let f := fun (P : Finset ℕ × Finset ℕ) => P.1 ∪ P.2
  let F := (atMostOne (range 2)) ×ˢ (atMostOne (bigPart k))
  have hcard : F.card = 3*(k+3) := by
    rw [show F = _ from rfl, card_product, atMostOne_card, atMostOne_card,
      card_range, bigPart_card]
    omega
  rw [← hcard, eq_comm]
  apply card_bij (fun P _ => f P)
  · rintro ⟨A,B⟩ h
    simp only [F, mem_product, atMostOne_iff] at h
    obtain ⟨⟨ha,hac⟩,⟨hb,hbc⟩⟩ := h
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      apply mem_range.mpr
      rcases mem_union.mp hx with hx|hx
      · have := mem_range.mp (ha hx); omega
      · exact (mem_bigPart.mp (hb hx)).2
    · intro x hx y hy hxy
      change x ≠ y ∧ (x < 2 ↔ y < 2) at hxy
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · exact hxy.1 (card_le_one.mp hac x hx y hy)
      · have := mem_range.mp (ha hx)
        have := mem_bigPart.mp (hb hy)
        omega
      · have := mem_bigPart.mp (hb hx)
        have := mem_range.mp (ha hy)
        omega
      · exact hxy.1 (card_le_one.mp hbc x hx y hy)
  · rintro ⟨A,B⟩ h ⟨C,D⟩ h' he
    simp only [F, mem_product, atMostOne_iff] at h h'
    change A ∪ B = C ∪ D at he
    have ha (x : ℕ) (hx : x ∈ A) := mem_range.mp (h.1.1 hx)
    have hb (x : ℕ) (hx : x ∈ B) := mem_bigPart.mp (h.2.1 hx)
    have hc (x : ℕ) (hx : x ∈ C) := mem_range.mp (h'.1.1 hx)
    have hd (x : ℕ) (hx : x ∈ D) := mem_bigPart.mp (h'.2.1 hx)
    ext x <;> have hx := Finset.ext_iff.mp he x <;> rw [mem_union, mem_union] at hx <;> grind
  · intro A hA
    obtain ⟨hs,hg⟩ := mem_filter.mp hA
    rw [mem_powerset] at hs
    refine ⟨(A ∩ range 2, A ∩ bigPart k), ?_, ?_⟩
    · simp only [F,mem_product,atMostOne_iff]
      refine ⟨⟨inter_subset_right, card_le_one.mpr ?_⟩,⟨inter_subset_right, card_le_one.mpr ?_⟩⟩
      · intro x hx y hy
        rw [mem_inter, mem_range] at hx hy
        by_contra hn
        exact hg x hx.1 y hy.1 ⟨hn,by omega⟩
      · intro x hx y hy
        rw [mem_inter, mem_bigPart] at hx hy
        by_contra hn
        exact hg x hx.1 y hy.1 ⟨hn,by omega⟩
    · ext x
      simp only [f, mem_union, mem_inter, mem_range, mem_bigPart]
      have hx : x ∈ A → x < k+4 := fun h => mem_range.mp (hs h)
      grind

lemma twoCliques_domination (k : ℕ) (hk : 2 ≤ k) :
    (dominatingSets twoCliques (range (k+4)) k).card = k+3 + (k+2).choose 2 := by
  let c := fun v => (nb twoCliques (range (k+4)) v).card - k
  have hc (v : ℕ) (hv : v ∈ bigPart k) : c v = 1 := by
    obtain ⟨h1,h2⟩ := mem_bigPart.mp hv
    unfold c
    rw [twoCliques_degrees k v (mem_range.mpr h2), if_neg (not_lt.mpr h1)]
    omega
  have hf : (range (k+4)).filter (fun v => k ≤ (nb twoCliques (range (k+4)) v).card)
      = bigPart k := by
    ext v
    rw [mem_filter, mem_bigPart]
    by_cases hv : v ∈ range (k+4)
    · rw [twoCliques_degrees k v hv]
      rw [mem_range] at hv ⊢
      split <;> omega
    · rw [mem_range] at hv ⊢
      omega
  have he : fam twoCliques c (bigPart k) =
      atMostOne (bigPart k) ∪ (bigPart k).powersetCard 2 := by
    ext A
    rw [mem_fam, mem_union, atMostOne_iff, mem_powersetCard]
    by_cases hs : A ⊆ bigPart k
    · have hd (v : ℕ) (hv : v ∈ A) : (nb twoCliques A v).card = A.card-1 := by
        have hn : nb twoCliques A v = A.erase v := by
          ext w
          rw [mem_nb, mem_erase]
          change (w ∈ A ∧ v ≠ w ∧ (v < 2 ↔ w < 2)) ↔ _
          have h1 := mem_bigPart.mp (hs hv)
          have h2 : w ∈ A → 2 ≤ w := fun hw => (mem_bigPart.mp (hs hw)).1
          grind
        rw [hn,card_erase_of_mem hv]
      have hg : Good twoCliques c A ↔ A.card ≤ 2 := by
        constructor
        · intro h
          by_cases ha : A.Nonempty
          · obtain ⟨v,hv⟩ := ha
            have ht := h v hv
            rw [hd v hv, hc v (hs hv)] at ht
            omega
          · simp [not_nonempty_iff_eq_empty.mp ha]
        · intro ha v hv
          rw [hd v hv, hc v (hs hv)]
          omega
      rw [hg]
      grind
    · simp [hs]
  have hu : Disjoint (atMostOne (bigPart k)) ((bigPart k).powersetCard 2) := by
    simp only [disjoint_left, atMostOne_iff, mem_powersetCard]; grind
  have h := domination_count twoCliques (range (k+4)) k
  rw [hf] at h
  change _ = ((fam twoCliques c (bigPart k)).card : ℚ) at h
  rw [he, card_union_of_disjoint hu, atMostOne_card, card_powersetCard,
    bigPart_card, show 1+(k+2) = k+3 by omega] at h
  exact_mod_cast h

/-- Every k at least four fails, already on k+4 vertices. -/
theorem twoCliques_counterexample (k : ℕ) (hk : 4 ≤ k) :
    (∑ v ∈ range (k+4), (nb twoCliques (range (k+4)) v).card) ≤ (range (k+4)).card * k ∧
    (independentSets twoCliques (range (k+4))).card <
      (dominatingSets twoCliques (range (k+4)) k).card := by
  rw [twoCliques_total, card_range, twoCliques_independent, twoCliques_domination k (by omega),
    Nat.choose_two_right, show k+2-1 = k+1 by omega]
  constructor
  · nlinarith
  · have h : 2*(2*(k+3)+1) ≤ (k+2)*(k+1) := by nlinarith
    omega

end Astra63

end

open Finset

/-! ## Small witnesses for variable demands -/

namespace Astra63

/-- A clique on the first m labels, all remaining vertices isolated. -/
def prefixClique (m : ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ u < m ∧ v < m
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma concrete_degrees (m v : ℕ) (S : Finset ℕ) :
    nb (prefixClique m) S v = S.filter (fun u => v ≠ u ∧ v < m ∧ u < m) := by
  ext u
  rw [mem_nb, mem_filter]
  rfl

private lemma concrete_counts (m : ℕ) (S : Finset ℕ) (r : ℕ → ℕ) :
    demandSets (prefixClique m) S r =
      S.powerset.filter (fun D => ∀ v ∈ S \ D, r v ≤
        (D.filter (fun u => v ≠ u ∧ v < m ∧ u < m)).card) ∧
    independentSets (prefixClique m) S =
      S.powerset.filter (fun D => ∀ v ∈ D, ∀ u ∈ D, ¬(v ≠ u ∧ v < m ∧ u < m)) := by
  constructor
  · ext D
    simp only [demandSets, mem_filter, mem_sdiff, concrete_degrees]
  · ext D
    simp only [independentSets, mem_filter]
    rfl

/-- Total demand equals degree sum, yet the two counts agree without vertexwise equality. -/
theorem unequal_tie :
    let r := fun v : ℕ => if v = 2 then 4 else 1
    let G := prefixClique 3
    let S := range 3
    (∑ v ∈ S, (nb G S v).card) = (∑ v ∈ S, r v) ∧
    (nb G S 2).card ≠ r 2 ∧
    (demandSets G S r).card = 4 ∧ (independentSets G S).card = 4 := by
  dsimp only
  rw [(concrete_counts 3 (range 3) _).1, (concrete_counts 3 (range 3) (fun _ => 0)).2]
  simp only [concrete_degrees]
  decide +kernel

/-- A five-vertex strict reversal with demands two and four. -/
theorem varying_reversal :
    let r := fun v : ℕ => if v = 4 then 4 else 2
    let G := prefixClique 4
    let S := range 5
    (∑ v ∈ S, (nb G S v).card) = (∑ v ∈ S, r v) ∧
    (demandSets G S r).card = 11 ∧ (independentSets G S).card = 10 := by
  dsimp only
  rw [(concrete_counts 4 (range 5) _).1, (concrete_counts 4 (range 5) (fun _ => 0)).2]
  simp only [concrete_degrees]
  decide +kernel

end Astra63

/-! ## The other eight-vertex example -/

namespace Astra63

/-- The second order-eight failure, a seven-clique missing one edge and an isolate. -/
def almostSeven : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ u < 7 ∧ v < 7 ∧ (u < 5 ∨ v < 5)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def near (v : ℕ) (S : Finset ℕ) := S.filter
  (fun u => v ≠ u ∧ v < 7 ∧ u < 7 ∧ (v < 5 ∨ u < 5))

private lemma near_eq (v : ℕ) (S : Finset ℕ) : nb almostSeven S v = near v S := by
  ext u
  rw [mem_nb, near, mem_filter]
  rfl

theorem order_eight_five :
    let S := range 8
    (∑ v ∈ S, (nb almostSeven S v).card) = 40 ∧
    (dominatingSets almostSeven S 5).card = 19 ∧
    (independentSets almostSeven S).card = 18 := by
  dsimp only
  have hd : dominatingSets almostSeven (range 8) 5 = (range 8).powerset.filter
      (fun D => ∀ v ∈ (range 8) \ D, 5 ≤ (near v D).card) := by
    ext D
    simp only [dominatingSets, demandSets, mem_filter, mem_sdiff, near_eq]
  have hi : independentSets almostSeven (range 8) = (range 8).powerset.filter
      (fun D => ∀ v ∈ D, ∀ u ∈ D, ¬(v ≠ u ∧ v < 7 ∧ u < 7 ∧ (v < 5 ∨ u < 5))) := by
    ext D
    simp only [independentSets, mem_filter]
    rfl
  rw [hd, hi]
  simp only [near_eq]
  decide +kernel

end Astra63

/-! ## The sharp universal thresholds -/

namespace Astra63

/-- The exact range of the universal assertion, quantified over finite induced graphs. -/
theorem taletskii_threshold (k : ℕ) :
    (∀ {V : Type} (G : SimpleGraph V) (S : Finset V),
      (∑ v ∈ S, (nb G S v).card) ≤ S.card * k →
      (dominatingSets G S k).card ≤ (independentSets G S).card ∧
      ((dominatingSets G S k).card = (independentSets G S).card ↔
        ∀ v ∈ S, (nb G S v).card = k)) ↔ k ≤ 3 := by
  constructor
  · intro h
    by_contra! hk
    obtain ⟨ha, hf⟩ := twoCliques_counterexample k hk
    exact hf.not_ge (h twoCliques _ ha).1
  · intro hk V G S h
    exact taletskii_le_three G S k hk h

/-- Even allowing different requirements at each vertex gives the same sharp cutoff. -/
theorem varying_threshold (m : ℕ) :
    (∀ {V : Type} (G : SimpleGraph V) (S : Finset V) (r : V → ℕ),
      (∀ v ∈ S, r v ≤ m) → (∑ v ∈ S, (nb G S v).card) ≤ (∑ v ∈ S, r v) →
      (demandSets G S r).card ≤ (independentSets G S).card) ↔ m ≤ 3 := by
  constructor
  · intro h
    by_contra! hm
    obtain ⟨ha, hf⟩ := twoCliques_counterexample 4 le_rfl
    exact hf.not_ge (h twoCliques (range (4+4)) (fun _ => 4) (fun _ _ => hm) (by simpa using ha))
  · intro hm V G S r hr ha
    exact (demand_comparison G S r (fun v hv => le_trans (hr v hv) hm) ha).1

#print axioms Astra63.order_eight_five
#print axioms Astra63.unequal_tie
#print axioms Astra63.varying_reversal
#print axioms Astra63.high
#print axioms Astra63.demand_bound
#print axioms Astra63.demand_comparison
#print axioms Astra63.taletskii_le_three
#print axioms Astra63.twoCliques_counterexample
#print axioms Astra63.taletskii_threshold
#print axioms Astra63.varying_threshold

end Astra63
end
