import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Bounds.Defs

namespace PolygonalScreening

/-- Ordinary polygonal values. For m ≥ 5, P m z + (m-4)*z is P_m(-z). -/
def P (j x : ℕ) := x + (j-2) * (x*(x-1)/2)

def Represents (m j k t : ℕ) : Prop :=
  ∃ x y z : ℕ, t = P k y + (P j x + P m z) ∨
    t = P k y + (P j x + (P m z + (m-4)*z))

def Sufficient (m B : ℕ) (U : Finset ℕ) : Prop :=
  (∀ t ∈ U, t ≤ B) ∧ ∀ j k, 3 ≤ j → j ≤ k →
    (∀ t ∈ U, Represents m j k t) → ∀ t ≤ B, Represents m j k t

private def shifts (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if f i ≤ 1722 then s <<< f i else 0) ||| shifts f s i

private def gaps (m B j k : ℕ) :=
  let z := shifts (P m) 1 64 ||| shifts (fun i => P m i + (m-4)*i) 1 64
  let xy := shifts (P k) (shifts (P j) z 64) 64
  let mask := 2^(B+1)-1
  mask ^^^ (mask &&& xy)

private lemma shiftBit (f : ℕ → ℕ) (s n t : ℕ) (ht : t ≤ 1722) :
    (shifts f s n).testBit t = true ↔
    ∃ i < n, f i ≤ t ∧ s.testBit (t-f i) = true := by
  induction n with
  | zero => simp [shifts]
  | succ n ih =>
    rw [shifts, Nat.testBit_or, Bool.or_eq_true, ih]
    have e : (if f n ≤ 1722 then s <<< f n else 0).testBit t = true ↔
        f n ≤ t ∧ s.testBit (t-f n) = true := by
      split
      · simp [Nat.testBit_shiftLeft]
      · simp [show ¬ f n ≤ t by omega]
    rw [e]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i,hi,h⟩
      by_cases r : i = n
      · subst i; exact .inl h
      · exact .inr ⟨i, by omega,h⟩

private lemma small {j i : ℕ} (hj : 3 ≤ j) (hi : P j i ≤ 1722) : i < 64 := by
  by_contra! h
  have h1 := Nat.mul_le_mul h (show 63 ≤ i-1 by omega)
  have h2 := Nat.mul_le_mul (show 1 ≤ j-2 by omega) (Nat.div_le_div_right (c:=2) h1)
  unfold P at hi
  omega

private lemma ordinary (j s t : ℕ) (hj : 3 ≤ j) (ht : t ≤ 1722) :
    (shifts (P j) s 64).testBit t = true ↔
    ∃ i, P j i ≤ t ∧ s.testBit (t-P j i) = true := by
  rw [shiftBit _ _ _ _ ht]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,
    fun ⟨i,h⟩ => ⟨i,small hj (h.1.trans ht),h⟩⟩

private lemma single (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1722 → i < 64)
    (t : ℕ) (ht : t ≤ 1722) :
    (shifts f 1 64).testBit t = true ↔ ∃ i, t = f i := by
  rw [shiftBit _ _ _ _ ht]
  have e (a : ℕ) : Nat.testBit 1 a = true ↔ a = 0 := by
    change (2^0 : ℕ).testBit a = true ↔ a = 0
    rw [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
  simp_rw [e]
  constructor
  · rintro ⟨i,_,h,g⟩; exact ⟨i, by omega⟩
  · rintro ⟨i,rfl⟩; exact ⟨i,hf _ ht,le_rfl,Nat.sub_self _⟩

private lemma gapBit {m B j k : ℕ} (hm : 5 ≤ m) (hb : B ≤ 1722)
    (hj : 3 ≤ j) (hk : j ≤ k) (t : ℕ) :
    (gaps m B j k).testBit t = true ↔ t ≤ B ∧ ¬ Represents m j k t := by
  let z := shifts (P m) 1 64 ||| shifts (fun i => P m i + (m-4)*i) 1 64
  have hz (a : ℕ) (ha : a ≤ 1722) : z.testBit a = true ↔
      (∃ i, a = P m i) ∨ (∃ i, a = P m i + (m-4)*i) := by
    unfold z
    rw [Nat.testBit_or, Bool.or_eq_true, single _ (fun _ h => small (by omega) h) _ ha,
      single _ (fun i h => small (j:=m) (by omega) (by omega)) _ ha]
  unfold gaps
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases h : t ≤ B
  · have ht : t ≤ 1722 := by omega
    simp only [show t < B+1 by omega, decide_true, Bool.true_and, Bool.true_xor,
      Bool.not_eq_true', h, true_and]
    rw [← Bool.not_eq_true, not_iff_not, ordinary _ _ _ (hj.trans hk) ht]
    constructor
    · rintro ⟨y,hy,ey⟩
      obtain ⟨x,hx,ex⟩ := (ordinary _ _ _ hj (by omega)).mp ey
      rcases (hz _ (by omega)).mp ex with ⟨i,hi⟩|⟨i,hi⟩
      · exact ⟨x,y,i,.inl (by omega)⟩
      · exact ⟨x,y,i,.inr (by omega)⟩
    · rintro ⟨x,y,i,e⟩
      refine ⟨y,by omega,(ordinary _ _ _ hj (by omega)).mpr ⟨x, by omega,
        (hz _ (by omega)).mpr ?_⟩⟩
      rcases e with e|e
      · exact .inl ⟨i,by omega⟩
      · exact .inr ⟨i,by omega⟩
  · simp [h,show ¬ t < B+1 by omega]

private def code : List ℕ → ℕ
  | [] => 0
  | t::ts => 2^t ||| code ts

private lemma codeBit (U : List ℕ) (t : ℕ) : (code U).testBit t = true ↔ t ∈ U := by
  induction U with
  | nil => simp [code]
  | cons a U ih =>
    rw [code, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, eq_comm (a:=a)]

private lemma witness {s : ℕ} (h : s ≠ 0) : ∃ i, s.testBit i = true := by
  by_contra! g
  exact h (Nat.eq_of_testBit_eq fun i => by simp [g])

private lemma overlap {a b : ℕ} (h : a &&& b = 0) (i : ℕ)
    (ha : a.testBit i = true) (hb : b.testBit i = true) : False := by
  have e := Nat.testBit_and a b i
  simp [h,ha,hb] at e

private lemma large {r x t : ℕ} (hr : t < r) (h : P r x ≤ t) : x ≤ 1 := by
  by_contra! h'
  have hm : 1 ≤ x*(x-1)/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    rw [mul_comm]; exact Nat.mul_le_mul (by omega : 2 ≤ x) (by omega : 1 ≤ x-1)
  have h2 := Nat.mul_le_mul_left (r-2) hm
  unfold P at h
  omega

private lemma tail {m j k j' k' t : ℕ} (hj : j = j' ∨ t < j)
    (hk : t < k) (h : Represents m j k t) : Represents m j' k' t := by
  have e (r r' x : ℕ) (hr : r = r' ∨ t < r) (le : P r x ≤ t) : P r x = P r' x := by
    rcases hr with rfl|h'
    · rfl
    have := large h' le
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> simp [P]
  obtain ⟨x,y,z,h⟩ := h
  refine ⟨x,y,z,?_⟩
  rw [← e j j' x hj (by omega), ← e k k' y (.inr hk) (by omega)]
  exact h

private def miss (m B : ℕ) (U : List ℕ) (j k : ℕ) : Prop :=
  code U &&& gaps m B j k ≠ 0

private instance (m B : ℕ) (U : List ℕ) (j k : ℕ) : Decidable (miss m B U j k) := by
  unfold miss; infer_instance

private lemma missing {m B j k : ℕ} (hm : 5 ≤ m) (hb : B ≤ 1722)
    (hj : 3 ≤ j) (hk : j ≤ k) {U : List ℕ} (h : miss m B U j k) :
    ∃ t ∈ U, t ≤ B ∧ ¬ Represents m j k t := by
  obtain ⟨t,ht⟩ := witness h
  rw [Nat.testBit_and, Bool.and_eq_true, codeBit, gapBit hm hb hj hk] at ht
  exact ⟨t,ht⟩

private def upper (m B : ℕ) (U : List ℕ) : Prop :=
  (∀ t ∈ U, t ≤ B) ∧ miss m 10 U 11 11 ∧
    ∀ a : Fin 8, miss m 65 U (a.val+3) 66 ∧
      ∀ b : Fin 63, a.val ≤ b.val →
        gaps m B (a.val+3) (b.val+3) = 0 ∨ miss m B U (a.val+3) (b.val+3)

private instance (m B : ℕ) (U : List ℕ) : Decidable (upper m B U) := by
  unfold upper; infer_instance

private lemma covers {m B : ℕ} (hm : 5 ≤ m) (hb : B ≤ 1722)
    {U : List ℕ} (h : upper m B U) : Sufficient m B U.toFinset := by
  refine ⟨fun t ht => h.1 t (List.mem_toFinset.mp ht), ?_⟩
  intro j k hj hk H t ht
  have pass (i : ℕ) (hi : i ∈ U) := H i (List.mem_toFinset.mpr hi)
  by_cases h1 : 11 ≤ j
  · obtain ⟨i,hi,le,no⟩ := missing hm (by decide) (by decide) (by decide) h.2.1
    exact (no (tail (.inr (by omega)) (by omega) (pass i hi))).elim
  have c := h.2.2 ⟨j-3,by omega⟩
  simp only [Nat.sub_add_cancel hj] at c
  by_cases h2 : 66 ≤ k
  · obtain ⟨i,hi,le,no⟩ := missing hm (by decide) hj (by omega) c.1
    exact (no (tail (.inl rfl) (by omega) (pass i hi))).elim
  have r := c.2 ⟨k-3,by omega⟩ (by dsimp; omega)
  simp only [Nat.sub_add_cancel (hj.trans hk)] at r
  rcases r with r | r
  · by_contra no
    have g := (gapBit hm hb hj hk t).mpr ⟨ht,no⟩
    simp [r] at g
  · obtain ⟨i,hi,_,no⟩ := missing hm hb hj hk r
    exact (no (pass i hi)).elim

private def packing (m B : ℕ) (D : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ D, 3 ≤ p.1 ∧ p.1 ≤ p.2 ∧ gaps m B p.1 p.2 ≠ 0) ∧
  D.Pairwise fun p r => gaps m B p.1 p.2 &&& gaps m B r.1 r.2 = 0

private instance (m B : ℕ) (D : List (ℕ × ℕ)) : Decidable (packing m B D) := by
  unfold packing; infer_instance

private lemma lower {m B : ℕ} (hm : 5 ≤ m) (hb : B ≤ 1722)
    {D : List (ℕ × ℕ)} (h : packing m B D) (U : Finset ℕ) (hu : Sufficient m B U) :
    D.length ≤ U.card := by
  let g (i : Fin D.length) := gaps m B (D.get i).1 (D.get i).2
  have hits (i : Fin D.length) : ∃ t : U, (g i).testBit t.val = true := by
    obtain ⟨hj,hk,ne⟩ := h.1 (D.get i) (D.get_mem i)
    obtain ⟨t,ht⟩ := witness ne
    obtain ⟨le,no⟩ := (gapBit hm hb hj hk t).mp ht
    by_contra! H
    refine no (hu.2 _ _ hj hk ?_ t le)
    intro a ha
    by_contra hn
    have e := (gapBit hm hb hj hk a).mpr ⟨hu.1 a ha,hn⟩
    exact H ⟨a,ha⟩ e
  choose f hf using hits
  have dis (i j : Fin D.length) (hij : i < j) : f i ≠ f j := by
    intro he
    have g' : g i &&& g j = 0 := List.pairwise_iff_get.mp h.2 i j hij
    exact overlap g' _ (hf i) (by rw [he]; exact hf j)
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with r|r|r
    · exact (dis i j r e).elim
    · exact r
    · exact (dis j i r e.symm).elim
  simpa using Fintype.card_le_of_injective f inj

private lemma optimum {m B n : ℕ} (hm : 5 ≤ m) (hb : B ≤ 1722)
    (U : List ℕ) (D : List (ℕ × ℕ)) (up : upper m B U) (lo : packing m B D)
    (hu : U.length = n) (hd : D.length = n) :
    IsLeast {a : ℕ | ∃ V : Finset ℕ, Sufficient m B V ∧ V.card = a} n := by
  refine ⟨⟨U.toFinset, covers hm hb up, ?_⟩, ?_⟩
  · have := lower hm hb lo _ (covers hm hb up)
    have := U.toFinset_card_le
    omega
  · rintro a ⟨V,hV,rfl⟩
    exact hd ▸ lower hm hb lo V hV

set_option maxHeartbeats 0

private def tests5 : List ℕ := [10, 11, 19, 20, 21, 25, 32, 33, 34, 38, 43, 46, 60, 65, 68, 75, 81, 84, 96, 109, 134, 150, 154, 158, 227, 234, 243, 252, 273, 285, 286, 319, 361, 399, 414, 439, 490, 571, 839, 923]
private def dual5 : List (ℕ × ℕ) := [(3, 27), (3, 42), (3, 21), (3, 43), (3, 47), (3, 53), (4, 42), (4, 17), (4, 19), (3, 46), (4, 29), (4, 30), (4, 32), (5, 13), (3, 39), (3, 49), (8, 17), (9, 12), (9, 10), (3, 38), (3, 62), (5, 18), (7, 8), (6, 19), (5, 16), (5, 15), (10, 19), (7, 18), (3, 63), (10, 15), (5, 21), (8, 11), (10, 12), (9, 9), (3, 54), (3, 58), (5, 14), (3, 36), (3, 48), (10, 11)]

private theorem cover5 : upper 5 923 tests5 := by decide +kernel
private theorem disjoint5 : packing 5 923 dual5 := by decide +kernel

theorem optimum_5 :
    IsLeast {a : ℕ | ∃ V : Finset ℕ, Sufficient 5 923 V ∧ V.card = a} 40 :=
  optimum (by decide) (by decide) tests5 dual5 cover5 disjoint5 rfl rfl

private def tests7 : List ℕ := [10, 11, 12, 21, 30, 42, 45, 50, 51, 58, 61, 66, 73, 78, 108, 129, 152, 156, 195, 211, 220, 274, 367, 923, 1722]
private def dual7 : List (ℕ × ℕ) := [(3, 63), (3, 48), (3, 32), (3, 50), (5, 5), (5, 7), (3, 41), (3, 47), (5, 12), (5, 10), (4, 29), (4, 16), (3, 46), (6, 11), (3, 28), (4, 41), (4, 25), (4, 22), (4, 15), (6, 13), (10, 14), (9, 11), (7, 8), (7, 17), (4, 18)]

private theorem cover7 : upper 7 1722 tests7 := by decide +kernel
private theorem disjoint7 : packing 7 1722 dual7 := by decide +kernel

theorem optimum_7 :
    IsLeast {a : ℕ | ∃ V : Finset ℕ, Sufficient 7 1722 V ∧ V.card = a} 25 :=
  optimum (by decide) (by decide) tests7 dual7 cover7 disjoint7 rfl rfl

end PolygonalScreening
