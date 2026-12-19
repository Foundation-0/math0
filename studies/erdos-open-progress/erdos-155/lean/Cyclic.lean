import Erdos155Partial

/-!
## Packing rotated portions of modular Sidon sets

`turning_bound` uses all cyclic d-step gaps at once. Their total is d times the
circumference and all of them are distinct. Rotating past a large such gap
costs at most d-1 points.
-/

open Finset Erdos155Partial

namespace Cyclic155

/-- Canonical representatives in [0,M), with the Sidon condition tested modulo M. -/
def ModularSidon (M : ℕ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, x < M) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x + y ≡ u + v [MOD M] →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)

variable {t d M N : ℕ} {a : Fin t → ℕ}

/-- Sorted representatives with their index form of the Sidon condition. -/
structure Ordered (M : ℕ) (a : Fin t → ℕ) : Prop where
  mono : StrictMono a
  small : ∀ i, a i < M
  unique : ∀ i j k l, a i + a j ≡ a k + a l [MOD M] →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

theorem ordered_of_finset {S : Finset ℕ} (h : ModularSidon M S) :
    Ordered M (S.orderEmbOfFin rfl) := by
  have hm := S.orderEmbOfFin_mem rfl
  refine ⟨(S.orderEmbOfFin rfl).strictMono, fun i => h.1 _ (hm i), ?_⟩
  intro i j k l he
  simpa only [OrderEmbedding.eq_iff_eq] using h.2 _ (hm i) _ (hm j) _ (hm k) _ (hm l) he

/-- Index d places after i on the circle. Only d ≤ t is used. -/
def turn (i : Fin t) (d : ℕ) : Fin t :=
  ⟨if i.val + d < t then i.val + d else min (i.val + d - t) (t - 1), by
    split <;> omega⟩

lemma turn_val (i : Fin t) (hd : d ≤ t) :
    (turn i d).val = if i.val + d < t then i.val + d else i.val + d - t := by
  simp only [turn]
  split <;> omega

lemma turn_inj (hd : d ≤ t) : Function.Injective (fun i : Fin t => turn i d) := by
  intro i j h
  have hh := congrArg Fin.val h
  simp only [turn_val _ hd] at hh
  apply Fin.ext
  split_ifs at hh <;> omega

lemma turn_ne (i : Fin t) (hd : 0 < d) (ht : d < t) : turn i d ≠ i := by
  intro he
  have hh := congrArg Fin.val he
  rw [turn_val _ ht.le] at hh
  split at hh <;> omega

lemma turn_unique (i : Fin t) {x y : ℕ}
    (hx : 1 ≤ x ∧ x ≤ t) (hy : 1 ≤ y ∧ y ≤ t)
    (he : turn i x = turn i y) : x = y := by
  have hh := congrArg Fin.val he
  rw [turn_val _ hx.2, turn_val _ hy.2] at hh
  split_ifs at hh <;> omega

/-- Unwrapped coordinate d steps after the base point i. -/
def point (M : ℕ) (a : Fin t → ℕ) (i : Fin t) (d : ℕ) : ℕ :=
  a (turn i d) + if i.val + d < t then 0 else M

private lemma point_mod (i : Fin t) (j : ℕ) :
    point M a i j ≡ a (turn i j) [MOD M] := by
  unfold point
  split <;> simp [Nat.ModEq]

private lemma point_zero (i : Fin t) : point M a i 0 = a i := by
  have ht : turn i 0 = i := Fin.ext (by simp [turn, i.isLt])
  simp [point, ht, i.isLt]

private lemma point_last (i : Fin t) : point M a i t = a i + M := by
  have ht : turn i t = i := by
    apply Fin.ext
    rw [turn_val _ (le_refl t)]
    split <;> omega
  simp [point, ht]

lemma point_mono (h : Ordered M a) (i : Fin t) {x y : ℕ}
    (hxy : x < y) (hy : y ≤ t) : point M a i x < point M a i y := by
  have hx' := turn_val i (show x ≤ t by omega)
  have hy' := turn_val i hy
  unfold point
  split_ifs at * with gx gy
  all_goals first
    | exact Nat.add_lt_add_right (h.mono (show (turn i x).val < (turn i y).val by omega)) _
    | have := h.small (turn i x); omega

def gap (M : ℕ) (a : Fin t → ℕ) (d : ℕ) (i : Fin t) : ℕ :=
  point M a i d - a i

lemma gap_add (h : Ordered M a) (hd : 0 < d) (ht : d ≤ t) (i : Fin t) :
    gap M a d i + a i = point M a i d := by
  have he := point_mono h i hd ht
  rw [point_zero] at he
  exact Nat.sub_add_cancel he.le

lemma gaps_inj (h : Ordered M a) {d e : ℕ}
    (hd : 0 < d) (hd' : d < t) (he : 0 < e) (he' : e < t)
    {i j : Fin t} (hij : gap M a d i = gap M a e j) : d = e ∧ i = j := by
  have hs : point M a i d + a j = point M a j e + a i := by
    rw [← gap_add h hd hd'.le, ← gap_add h he he'.le, hij]
    omega
  have hr : a (turn i d) + a j ≡ a (turn j e) + a i [MOD M] := by
    apply ((point_mod i d).symm.add_right (a j)).trans
    rw [hs]
    exact (point_mod j e).add_right _
  rcases h.unique _ _ _ _ hr with ⟨h₁, rfl⟩ | u
  · exact ⟨turn_unique _ ⟨hd, hd'.le⟩ ⟨he, he'.le⟩ h₁, rfl⟩
  · exact (turn_ne i hd hd' u.1).elim

lemma gaps_mono (h : Ordered M a) {d e : ℕ} (hd : 0 < d) (he : e ≤ t) (hde : d ≤ e)
    (i : Fin t) : gap M a d i ≤ gap M a e i := by
  rcases hde.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have := point_mono h i hlt he
    have := gap_add h hd (hlt.le.trans he) i
    have := gap_add h (hd.trans hlt) he i
    omega

lemma gaps_distinct (h : Ordered M a) (hd : 0 < d) (ht : d < t) :
    Function.Injective (gap M a d) :=
  fun _ _ hij => (gaps_inj h hd ht hd ht hij).2

lemma gaps_total (h : Ordered M a) (hd : 0 < d) (ht : d ≤ t) :
    (∑ i, gap M a d i) = d * M := by
  have he : (∑ i : Fin t, a (turn i d)) = ∑ i, a i := by
    exact sum_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (turn_inj ht)))
      (fun _ => by simp) (fun _ _ => rfl)
  have hw : (∑ i : Fin t, if i.val + d < t then 0 else M) = d * M := by
    let k : Fin t := ⟨t-d, by omega⟩
    have hfilter : univ.filter (fun i : Fin t => ¬ i.val + d < t) = Ici k := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Ici, Fin.le_def, k]
      omega
    rw [sum_ite, hfilter, sum_const_zero, zero_add, sum_const, smul_eq_mul, Fin.card_Ici]
    exact congrArg (· * M) (show t - k.val = d by dsimp [k]; omega)
  have hsum := sum_congr (s₁ := univ) rfl (fun i _ => gap_add h hd ht i)
  simp only [point, sum_add_distrib, he, hw] at hsum
  omega

/-- The largest possible sum of distinct integers strictly below b. -/
lemma sum_cap (s : Finset ℕ) (b : ℕ) (hb : ∀ x ∈ s, x < b) :
    2 * (∑ x ∈ s, x) + s.card * (s.card + 1) ≤ 2 * s.card * b := by
  induction s using Finset.induction_on_max generalizing b with
  | empty => simp
  | insert m s hlt ih =>
    have hn : m ∉ s := fun hm => (lt_irrefl m) (hlt m hm)
    have hh := ih m hlt
    have hm : m + 1 ≤ b := hb m (mem_insert_self _ _)
    rw [sum_insert hn, card_insert_of_notMem hn]
    apply le_trans _ (Nat.mul_le_mul_left (2 * (s.card + 1)) hm)
    nlinarith

theorem exists_large_gap (h : Ordered M a) (hd : 0 < d) (ht : d < t)
    {b : ℕ} (hb : 2 * t * b < 2 * (d * M) + t * (t - 1)) :
    ∃ i, b < gap M a d i := by
  by_contra! hc
  have hi := (gaps_distinct h hd ht).injOn (s := ↑(univ : Finset (Fin t)))
  have hs := sum_cap (univ.image (gap M a d)) (b + 1) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact Nat.lt_succ_of_le (hc i))
  rw [sum_image hi, card_image_of_injOn hi, card_fin, gaps_total h hd ht.le] at hs
  have he : t - 1 + 1 = t := by omega
  nlinarith [congrArg (t * ·) he]

private lemma point_inj (h : Ordered M a) (i : Fin t) :
    Set.InjOn (point M a i) ↑(Icc d t) := by
  intro x hx y hy he
  have hx' := mem_Icc.mp (mem_coe.mp hx)
  have hy' := mem_Icc.mp (mem_coe.mp hy)
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact ((point_mono h i hxy hy'.2).ne he).elim
  · exact hxy
  · exact ((point_mono h i hxy hx'.2).ne he.symm).elim

/-- A contiguous portion of the lifted cycle with at most one copy of each residue
gives an ordinary Sidon set. -/
lemma rotation_sidon (h : Ordered M a) (hd : 0 < d) (i : Fin t) :
    IsSidon (↑((Icc d t).image (point M a i)) : Set ℕ) := by
  intro x hx u hu y hy v hv he
  obtain ⟨x,hxnew,rfl⟩ := mem_image.mp (mem_coe.mp hx)
  obtain ⟨u,hunew,rfl⟩ := mem_image.mp (mem_coe.mp hu)
  obtain ⟨y,hynew,rfl⟩ := mem_image.mp (mem_coe.mp hy)
  obtain ⟨v,hvnew,rfl⟩ := mem_image.mp (mem_coe.mp hv)
  have he' : a (turn i x) + a (turn i y) ≡ a (turn i u) + a (turn i v) [MOD M] := by
    apply ((point_mod i x).add (point_mod i y)).symm.trans
    rw [he]
    exact (point_mod i u).add (point_mod i v)
  have hh : ∀ j ∈ Icc d t, 1 ≤ j ∧ j ≤ t := fun j hj =>
    ⟨le_trans hd (mem_Icc.mp hj).1, (mem_Icc.mp hj).2⟩
  rcases h.unique _ _ _ _ he' with h' | h'
  · exact Or.inl ⟨congrArg _ (turn_unique i (hh x hxnew) (hh u hunew) h'.1),
      congrArg _ (turn_unique i (hh y hynew) (hh v hvnew) h'.2)⟩
  · exact Or.inr ⟨congrArg _ (turn_unique i (hh x hxnew) (hh v hvnew) h'.1),
      congrArg _ (turn_unique i (hh y hynew) (hh u hunew) h'.2)⟩

theorem of_gap (h : Ordered M a) (hd : 0 < d) (ht : d ≤ t) (i : Fin t)
    (hi : M - N < gap M a d i) : t + 1 ≤ F N + d := by
  let B := (Icc d t).image (point M a i)
  have he := gap_add h hd ht i
  have hf : B ⊆ Icc (a i + (M - N) + 1) (a i + (M - N) + N) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hr⟩ := mem_Icc.mp hj
    have h1 : point M a i d ≤ point M a i j :=
      hl.eq_or_lt.elim (fun e => by rw [e]) (fun hlt => (point_mono h i hlt hr).le)
    have h2 : point M a i j ≤ point M a i t :=
      hr.eq_or_lt.elim (fun e => by rw [e]) (fun hlt => (point_mono h i hlt le_rfl).le)
    rw [point_last] at h2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hc := card_le_F_of_subset_shift hf (rotation_sidon h hd i)
  dsimp [B] at hc
  rw [card_image_of_injOn (point_inj h i), Nat.card_Icc] at hc
  omega

/-- A global obstruction to constructing two (or more) jumps by cutting a
circle. The loss is at most d-1 marks, for any 1 ≤ d < |S|. -/
theorem turning_bound {S : Finset ℕ} (h : ModularSidon M S) (hd : 0 < d) (ht : d < S.card)
    (hb : 2 * S.card * (M - N) < 2 * (d * M) + S.card * (S.card - 1)) :
    S.card + 1 ≤ F N + d := by
  have h' := ordered_of_finset h
  obtain ⟨i,hi⟩ := exists_large_gap h' hd ht hb
  exact of_gap h' hd ht.le i hi

/-- If a size-t modular construction certifies a gain of two, then the
modulus has to exceed N by at least the displayed threshold. -/
theorem two_jump_obstruction {S : Finset ℕ} (h : ModularSidon M S) (ht : 2 < S.card)
    (hf : F N + 2 ≤ S.card) :
    4 * M + S.card * (S.card - 1) ≤ 2 * S.card * (M - N) := by
  by_contra! hc
  have hu := turning_bound (N := N) h (by decide : 0 < 2) ht (by omega)
  omega


/-- Every directed nonzero gap has its own residue. -/
theorem volume {S : Finset ℕ} (h : ModularSidon M S) : S.card * S.card ≤ M + S.card := by
  let a : Fin S.card → ℕ := S.orderEmbOfFin rfl
  have h' : Ordered M a := ordered_of_finset h
  let f : ℕ × Fin S.card → ℕ := fun p => gap M a p.1 p.2
  let A : Finset (ℕ × Fin S.card) := Ico 1 S.card ×ˢ univ
  have hc : A.card ≤ (range M).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hd,ht⟩ := mem_Ico.mp (mem_product.mp (mem_coe.mp hp)).1
      have hh := point_mono h' p.2 ht le_rfl
      rw [point_last] at hh
      have := gap_add h' hd ht.le p.2
      exact mem_range.mpr (show gap M a p.1 p.2 < M by omega)
    · intro p hp q hq he
      obtain ⟨hd,ht⟩ := mem_Ico.mp (mem_product.mp (mem_coe.mp hp)).1
      obtain ⟨he',hu⟩ := mem_Ico.mp (mem_product.mp (mem_coe.mp hq)).1
      obtain ⟨e₁,e₂⟩ := gaps_inj h' hd ht he' hu he
      exact Prod.ext e₁ e₂
  dsimp [A] at hc
  rw [card_product, Nat.card_Ico, card_fin, card_range, Nat.sub_mul, one_mul] at hc
  omega

end Cyclic155

#print axioms Cyclic155.turning_bound
#print axioms Cyclic155.two_jump_obstruction
#print axioms Cyclic155.volume
