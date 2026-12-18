import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lipschitz test sums for nearly packed intervals of distinct integers. -/
open Finset

namespace Transport
abbrev Test (f : ℕ → ℤ) := ∀ x y : ℕ, |f x - f y| ≤ 6 * |(x : ℤ) - (y : ℤ)|
abbrev mass (S : Finset ℕ) := ∑ x ∈ S, (x : ℤ)

variable {S T : Finset ℕ} {p : ℕ} {f : ℕ → ℤ}

/-- Compare two sets about a separating point. The exceptional points of the
first set on the wrong side have an extra cost of at most 12p per point. -/
lemma transfer (hf : Test f) (hc : S.card = T.card)
    (ht : ∀ y ∈ T \ S, y ≤ p) :
    |(∑ x ∈ S, f x) - ∑ y ∈ T, f y| ≤
    6 * (mass S - mass T) + 12 * (p : ℤ) * (((S \ T).filter (· < p)).card : ℤ) := by
  let A := S \ T
  let B := T \ S
  have eq (g : ℕ → ℤ) :
      (∑ x ∈ S, g x) - ∑ y ∈ T, g y =
      (∑ x ∈ A, (g x - g p)) - ∑ y ∈ B, (g y - g p) := by
    have hh : A.card = B.card := by
      dsimp [A,B]
      rw [card_sdiff, card_sdiff, inter_comm, hc]
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, hh]
    have h1 := sum_sdiff (f := g) (inter_subset_left (s₁ := S) (s₂ := T))
    have h2 := sum_sdiff (f := g) (inter_subset_left (s₁ := T) (s₂ := S))
    rw [sdiff_inter_self_left] at h1 h2
    rw [inter_comm] at h2
    dsimp [A,B]
    omega
  unfold mass
  rw [eq f, eq (fun x => (x:ℤ))]
  have sa : (∑ x ∈ A, |f x - f p|) ≤
      ∑ x ∈ A, (6 * ((x : ℤ) - p) + if x < p then 12 * (p : ℤ) else 0) := by
    apply sum_le_sum
    intro x _
    have h := hf x p
    split
    · rw [abs_of_nonpos (show (x:ℤ)-p ≤ 0 by omega)] at h
      omega
    · rw [abs_of_nonneg (show 0 ≤ (x:ℤ)-p by omega)] at h
      omega
  have sb : (∑ x ∈ B, |f x - f p|) ≤ ∑ x ∈ B, -(6 * ((x : ℤ) - p)) := by
    apply sum_le_sum
    intro x hx
    have h := hf x p
    have := ht x hx
    rw [abs_of_nonpos (show (x:ℤ)-p ≤ 0 by omega)] at h
    omega
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (12 * (p:ℤ))] at sa
  rw [sum_neg_distrib, ← mul_sum] at sb
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
  dsimp [A,B] at *
  omega


abbrev err (S T : Finset ℕ) (f : ℕ → ℤ) := (∑ x ∈ S, f x) - ∑ y ∈ T, f y

lemma upper {l r : ℕ} (hf : Test f) (hc : S.card = (Ico l r).card)
    (hs : ∀ y ∈ S, y < r) :
    |err S (Ico l r) f| ≤ 6 * (mass (Ico l r) - mass S) := by
  have ht : ∀ y ∈ S \ Ico l r, y ≤ l := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact le_of_not_gt (fun h => hn (mem_Ico.mpr ⟨h.le,hs y hy⟩))
  have he : ((Ico l r \ S).filter (· < l)) = ∅ := by
    ext y
    simp only [mem_filter, mem_sdiff, mem_Ico, notMem_empty, iff_false]
    omega
  have hh := transfer hf hc.symm ht
  rw [he, card_empty, Nat.cast_zero, mul_zero, add_zero, abs_sub_comm] at hh
  exact hh

lemma lower {l r : ℕ} (hf : Test f) (hc : S.card = (Ico l r).card) :
    |err S (Ico l r) f| ≤ 6 * (mass S - mass (Ico l r)) +
      12 * (r : ℤ) * ((S.filter (· < l)).card : ℤ) := by
  have ht : ∀ y ∈ Ico l r \ S, y ≤ r := by
    intro y hy
    exact (mem_Ico.mp (mem_sdiff.mp hy).1).2.le
  apply (transfer hf hc ht).trans
  gcongr
  intro x hx
  simp only [mem_filter, mem_sdiff, mem_Ico] at hx ⊢
  exact ⟨hx.1.1, by omega⟩

lemma ico_mass (l t : ℕ) :
    2 * mass (Ico l (l+t)) = (t:ℤ) * (2*l+t-1) := by
  unfold mass
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [Nat.cast_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have h : (∑ i ∈ range t, (i:ℤ)) * 2 = (t:ℤ) * (t-1) := by
    by_cases hz : t = 0
    · simp [hz]
    have h := congrArg (Nat.cast : ℕ → ℤ) (sum_range_id_mul_two t)
    push_cast [Nat.cast_sub (show 1 ≤ t by omega)] at h
    exact h
  linarith

/-- A union of k successive blocks of t gaps starting at benchmark l. -/
structure Row (t b l k : ℕ) (S : Finset ℕ) : Prop where
  card : S.card = k*t
  first : |mass S - mass (Ico l (l+k*t))| ≤ 10*(k:ℤ)*b*t

variable {t b l k : ℕ}

lemma Row.join {m : ℕ} (h : Row t b l k S) (g : Row t b (l+k*t) m T)
    (hd : Disjoint S T) : Row t b l (k+m) (S ∪ T) := by
  constructor
  · rw [card_union_of_disjoint hd, h.card, g.card, add_mul]
  · have he : Ico l (l+(k+m)*t) = Ico l (l+k*t) ∪ Ico (l+k*t) (l+k*t+m*t) := by
      rw [Ico_union_Ico_eq_Ico (by omega) (by omega), add_mul, ← add_assoc]
    rw [he, Nat.cast_add]
    unfold mass
    rw [sum_union hd, sum_union (Ico_disjoint_Ico_consecutive ..), add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add h.first g.first).trans (by ring_nf; exact le_rfl))

lemma Row.top (h : Row t b l k S) (hf : Test f) (hk : k ≤ 2)
    (hs : ∀ y ∈ S, y < l+k*t) :
    |err S (Ico l (l+k*t)) f| ≤ 120*(b:ℤ)*t := by
  have hu := upper hf (show S.card = (Ico l (l+k*t)).card by simp [h.card]) hs
  have ht : (k:ℤ) ≤ 2 := by omega
  have hn := (abs_le.mp h.first).1
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (b:ℤ)*t by positivity)]

lemma Row.bottom (h : Row t b l k S) (hf : Test f) (hk : k ≤ 4)
    (hr : l+k*t ≤ 7*t) (hs : (S.filter (· < l)).card ≤ 800*b) :
    |err S (Ico l (l+k*t)) f| ≤ 68000*(b:ℤ)*t := by
  have hu := lower (l := l) (r := l+k*t) hf (S := S) (by simp [h.card])
  have ht : (k:ℤ) ≤ 4 := by omega
  have hn := (abs_le.mp h.first).2
  have hz : 12 * ((l+k*t:ℕ):ℤ) * ((S.filter (· < l)).card : ℤ) ≤
       12 * (7*(t:ℤ)) * (800*(b:ℤ)) := by
    gcongr <;> omega
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (b:ℤ)*t by positivity),
    show 0 ≤ (b:ℤ)*t by positivity]

lemma err_join {m : ℕ} (hd : Disjoint S T) :
    err (S ∪ T) (Ico l (l+(k+m)*t)) f =
      err S (Ico l (l+k*t)) f + err T (Ico (l+k*t) (l+k*t+m*t)) f := by
  have he : Ico l (l+(k+m)*t) = Ico l (l+k*t) ∪ Ico (l+k*t) (l+k*t+m*t) := by
    rw [Ico_union_Ico_eq_Ico (by omega) (by omega), add_mul, ← add_assoc]
  unfold err
  rw [he, sum_union hd, sum_union (Ico_disjoint_Ico_consecutive ..)]
  ring


/-- A nearly saturated sequence of layers. Each is disjoint from its
predecessors. Only a small number of points can fall below l. -/
lemma series (A : ℕ → Finset ℕ)
    (hr : l ≤ 3*t)
    (ha : ∀ i < 4, Row t b (l+i*t) 1 (A i))
    (hd : ∀ i j : ℕ, i < j → j < 4 → Disjoint (A i) (A j))
    (hb : ∀ i < 4, ((A i).filter (· < l)).card ≤ 200*b)
    (hf : Test f) (n : ℕ) (hn : n ≤ 4) :
    ∃ S, Row t b l n S ∧ (S.filter (· < l)).card ≤ n*(200*b) ∧
      (∀ j, n ≤ j → j < 4 → Disjoint S (A j)) ∧
      (∀ i, i < n → |err (A i) (Ico (l+i*t) (l+i*t+t)) f| ≤ 136000*(b:ℤ)*t) := by
  induction n with
  | zero =>
    refine ⟨∅, ?_, by simp, by simp, by simp⟩
    constructor <;> simp [mass]
  | succ n ih =>
    obtain ⟨S,hs,hc,hd',he⟩ := ih (by omega)
    have hj := hd' n le_rfl hn
    have hu := hs.join (ha n hn) hj
    have hc' : ((S ∪ A n).filter (· < l)).card ≤ (n+1)*(200*b) := by
      rw [filter_union, add_mul, one_mul]
      exact (card_union_le ..).trans (add_le_add hc (hb n hn))
    refine ⟨_, hu, hc', ?_, ?_⟩
    · intro j h1 h2
      exact disjoint_union_left.mpr ⟨hd' j (by omega) h2, hd n j h1 h2⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact he i h
    have bound (k : ℕ) (T : Finset ℕ) (hk : k ≤ 4) (hT : Row t b l k T)
        (hx : (T.filter (· < l)).card ≤ k*(200*b)) :
        |err T (Ico l (l+k*t)) f| ≤ 68000*(b:ℤ)*t := by
      apply hT.bottom hf hk
      · have := Nat.mul_le_mul_right t hk
        omega
      · exact hx.trans ((Nat.mul_le_mul_right _ hk).trans (by omega))
    have h1 := bound _ _ hn hu hc'
    have h2 := bound _ _ (by omega) hs hc
    rw [err_join (k := i) (m := 1) hj, one_mul] at h1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1, h2]

end Transport

