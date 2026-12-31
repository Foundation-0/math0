/-
  WittGolay.Rank23 — the explicit ten-variable symmetric binary 3-tensor of CLOUD-U14 §4.1
  has symmetric F₂-rank exactly 23 and admits an 8+8+7 independent layering.

  Lower-bound route (no self-duality / rank–nullity needed):
    reduce any decomposition to a duplicate-free even-length list W;
    every contraction S_x is the Gram sum Σ_{w∈A_x} w wᵀ = Σ_{w∈B_x} w wᵀ with Σ w = 0;
    Lemma G puts its columns in a span of |A_x|-2 (resp. |B_x|-2) vectors;
    the explicit tensor has rank(S_x) ≥ 4 for all x ≠ 0 and ≥ 6 off a 15-element set R4;
    the character moments Σ_x (r-2k_x)² = 1024 r, Σ_x (r-2k_x)⁴ ≥ 1024(3r²-2r)
    then contradict r ≤ 22 via explicit quartic certificates.
-/
import Strike06Core.Bits

namespace S06.Rank23
open S06

/-! ## The tensor -/

/-- The 23 masks (CLOUD-U14 `certificates.md`). -/
def V : List Nat := [87, 175, 229, 351, 383, 450, 511, 559, 626, 703, 767, 787,
  825, 909, 920, 972, 998, 1015, 1017, 1019, 1020, 1022, 1023]

/-- Symmetric cubic tensor of a list of F₂¹⁰ vectors: `T L a b c = ⊕_{w∈L} w_a w_b w_c`. -/
def T (L : List Nat) (a b c : Nat) : Bool :=
  par L (fun w => w.testBit a && (w.testBit b && w.testBit c))

/-- `L` is a symmetric decomposition of the same tensor as `M`. -/
def SameTensor (L M : List Nat) : Prop :=
  ∀ a < 10, ∀ b < 10, ∀ c < 10, T L a b c = T M a b c

/-- xor of `g 0, …, g (m-1)`. -/
def xs : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | m+1, g => xs m g ^^ g m

theorem xs_congr {m : Nat} {g h : Nat → Bool} (e : ∀ a < m, g a = h a) : xs m g = xs m h := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [xs]; rw [ih (fun a ha => e a (by omega)), e m (by omega)]

theorem xs_false (m : Nat) : xs m (fun _ => false) = false := by
  induction m with
  | zero => rfl
  | succ m ih => simp [xs, ih]

/-- Contraction identity: `⊕_w (x·w) q(w) = ⊕_a x_a ⊕_w w_a q(w)`. -/
theorem par_dotb (m x : Nat) (W : List Nat) (q : Nat → Bool) :
    par W (fun w => dotb m x w && q w)
      = xs m (fun a => x.testBit a && par W (fun w => w.testBit a && q w)) := by
  induction m with
  | zero => simp only [dotb, Bool.false_and, xs]; exact par_false W
  | succ m ih =>
    have e : par W (fun w => dotb (m+1) x w && q w)
        = par W (fun w => (dotb m x w && q w) ^^ (x.testBit m && (w.testBit m && q w))) := by
      apply par_congr; intro w _
      simp only [dotb]
      cases dotb m x w <;> cases x.testBit m <;> cases w.testBit m <;> cases q w <;> rfl
    rw [e, par_xor, par_and_left, ih]
    rfl

/-! ## Finite facts about the explicit tensor -/

theorem V_lt : ∀ w ∈ V, w < 1024 := by decide +kernel

/-- Σ_{v∈V} v vᵀ = 0. -/
theorem V_gram_zero : ∀ b < 10, ∀ c < 10, par V (fun w => w.testBit b && w.testBit c) = false := by
  decide +kernel

theorem V_length : V.length = 23 := rfl

/-! ## Consequences of `SameTensor W V` -/

section consequences
variable {W : List Nat} (hT : SameTensor W V)
include hT

theorem W_gram_zero {b c : Nat} (hb : b < 10) (hc : c < 10) :
    par W (fun w => w.testBit b && w.testBit c) = false := by
  have e1 : par W (fun w => w.testBit b && w.testBit c) = T W b b c := by
    unfold T; apply par_congr; intro w _; cases w.testBit b <;> cases w.testBit c <;> rfl
  have e2 : par V (fun w => w.testBit b && w.testBit c) = T V b b c := by
    unfold T; apply par_congr; intro w _; cases w.testBit b <;> cases w.testBit c <;> rfl
  rw [e1, hT b hb b hb c hc, ← e2, V_gram_zero b hb c hc]

theorem W_lin_zero (x : Nat) {c : Nat} (hc : c < 10) :
    par W (fun w => dotb 10 x w && w.testBit c) = false := by
  rw [par_dotb]
  rw [xs_congr (h := fun _ => false)]; · exact xs_false 10
  intro a ha; rw [W_gram_zero hT ha hc]; simp

theorem W_count_even (x : Nat) : par W (fun w => dotb 10 x w && true) = false := by
  rw [par_dotb]
  rw [xs_congr (h := fun _ => false)]; · exact xs_false 10
  intro a ha
  have : par W (fun w => w.testBit a && true) = par W (fun w => w.testBit a && w.testBit a) := by
    apply par_congr; intro w _; cases w.testBit a <;> rfl
  rw [this, W_gram_zero hT ha ha]; simp

theorem W_contr (x : Nat) {b c : Nat} (hb : b < 10) (hc : c < 10) :
    par W (fun w => dotb 10 x w && (w.testBit b && w.testBit c))
      = par V (fun w => dotb 10 x w && (w.testBit b && w.testBit c)) := by
  rw [par_dotb, par_dotb]
  apply xs_congr; intro a ha
  have := hT a ha b hb c hc
  unfold T at this
  rw [this]

end consequences

/-! ## Columns of the contractions -/

/-- Column `b` of `S_x(L) = Σ_{w∈L, x·w=1} w wᵀ`. -/
def colOf (L : List Nat) (x b : Nat) : Nat := xorF (L.filter (fun w => dotb 10 x w)) (fun w => w.testBit b)

theorem testBit_ge_of_lt {w c : Nat} (hw : w < 1024) (hc : 10 ≤ c) : w.testBit c = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide : 2 > 0) hc))

theorem colOf_lt {L : List Nat} (hL : ∀ w ∈ L, w < 1024) (x b : Nat) : colOf L x b < 1024 := by
  unfold colOf xorF
  exact xorAll_lt (m := 10) (fun w hw => hL w (List.mem_filter.mp (List.mem_filter.mp hw).1).1)

theorem col_eq {W : List Nat} (hT : SameTensor W V) (hW : ∀ w ∈ W, w < 1024) (x : Nat) {b : Nat}
    (hb : b < 10) : colOf W x b = colOf V x b := by
  apply Nat.eq_of_testBit_eq; intro c
  unfold colOf
  rw [testBit_xorF, testBit_xorF, par_filter, par_filter]
  by_cases hc : c < 10
  · exact W_contr hT x hb hc
  · have hc' : 10 ≤ c := by omega
    rw [par_eq_false_of (fun w hw => by rw [testBit_ge_of_lt (hW w hw) hc']; simp),
      par_eq_false_of (fun w hw => by rw [testBit_ge_of_lt (V_lt w hw) hc']; simp)]

/-- Column `b` of the complementary Gram sum `Σ_{w∈L, x·w=0} w wᵀ`. -/
def colOfC (L : List Nat) (x b : Nat) : Nat := xorF (L.filter (fun w => !dotb 10 x w)) (fun w => w.testBit b)

theorem colC_eq {W : List Nat} (hT : SameTensor W V) (hW : ∀ w ∈ W, w < 1024) (x : Nat) {b : Nat}
    (hb : b < 10) : colOfC W x b = colOf V x b := by
  rw [← col_eq hT hW x hb]
  apply Nat.eq_of_testBit_eq; intro c
  unfold colOf colOfC
  rw [testBit_xorF, testBit_xorF, par_filter, par_filter]
  by_cases hc : c < 10
  · have e : par W (fun w => !dotb 10 x w && (w.testBit b && w.testBit c))
        = (par W (fun w => w.testBit b && w.testBit c) ^^ par W (fun w => dotb 10 x w && (w.testBit b && w.testBit c))) := by
      rw [← par_xor]; apply par_congr; intro w _
      cases dotb 10 x w <;> cases w.testBit b <;> cases w.testBit c <;> rfl
    rw [e, W_gram_zero hT hb hc, Bool.false_xor]
  · have hc' : 10 ≤ c := by omega
    rw [par_eq_false_of (fun w hw => by rw [testBit_ge_of_lt (hW w hw) hc']; simp),
      par_eq_false_of (fun w hw => by rw [testBit_ge_of_lt (hW w hw) hc']; simp)]

theorem sumA_zero {W : List Nat} (hT : SameTensor W V) (hW : ∀ w ∈ W, w < 1024) (x : Nat) :
    xorAll (W.filter (fun w => dotb 10 x w)) = 0 := by
  apply Nat.eq_of_testBit_eq; intro c
  rw [testBit_xorAll, par_filter, Nat.zero_testBit]
  by_cases hc : c < 10
  · exact W_lin_zero hT x hc
  · exact par_eq_false_of (fun w hw => by rw [testBit_ge_of_lt (hW w hw) (by omega)]; simp)

theorem sumB_zero {W : List Nat} (hT : SameTensor W V) (hW : ∀ w ∈ W, w < 1024) (x : Nat) :
    xorAll (W.filter (fun w => !dotb 10 x w)) = 0 := by
  apply Nat.eq_of_testBit_eq; intro c
  rw [testBit_xorAll, par_filter, Nat.zero_testBit]
  by_cases hc : c < 10
  · have e : par W (fun w => !dotb 10 x w && w.testBit c)
        = (par W (fun w => w.testBit c && w.testBit c) ^^ par W (fun w => dotb 10 x w && w.testBit c)) := by
      rw [← par_xor]; apply par_congr; intro w _
      cases dotb 10 x w <;> cases w.testBit c <;> rfl
    rw [e, W_gram_zero hT hc hc, W_lin_zero hT x hc]; rfl
  · exact par_eq_false_of (fun w hw => by rw [testBit_ge_of_lt (hW w hw) (by omega)]; simp)

/-! ## Rank certificates via span pigeonhole -/

theorem not_mem_of_nodup_cons {v : Nat} {B : List Nat} (hn : (spanList (v :: B)).Nodup) :
    v ∉ spanList B := by
  intro hv
  simp only [spanList] at hn
  have hd := (List.nodup_append.mp hn).2.2
  have h0 : (0 : Nat) ∈ (spanList B).map (fun s => s ^^^ v) :=
    List.mem_map.mpr ⟨v, hv, Nat.xor_self v⟩
  exact hd 0 (zero_mem_spanList B) 0 h0 rfl

/-- Abstract span bound: a nonempty independent family of even selections of `P`
(with Σ P = 0 and |P| even) has size ≤ |P| - 2. -/
theorem span_bound {P : List Nat} (hsum : xorAll P = 0) (hev : par P (fun _ => true) = false)
    {B : List Nat} (hB : ∀ v ∈ B, ∃ b, v = xorF P (fun w => w.testBit b))
    (hn : (spanList B).Nodup) (hne : B ≠ []) : B.length + 2 ≤ P.length := by
  match P, hsum, hev, hB with
  | [], _, _, hB =>
    exfalso
    match B, hn, hne, hB with
    | v :: B', hn, _, hB =>
      obtain ⟨b, hv⟩ := hB v (List.mem_cons_self ..)
      have hv0 : v = 0 := by rw [hv]; rfl
      exact not_mem_of_nodup_cons hn (hv0 ▸ zero_mem_spanList B')
  | [a], _, hev, _ => simp at hev
  | a :: c :: R, hsum, hev, hB =>
    have heven : par R (fun _ => true) = false := by
      simp only [par_cons] at hev; cases h : par R (fun _ => true) <;> simp_all
    have hsub : ∀ v ∈ B, v ∈ spanList (R.map (fun w => w ^^^ a)) := by
      intro v hv
      obtain ⟨b, rfl⟩ := hB v hv
      apply lemmaG hsum heven
      rw [← testBit_xorAll, hsum, Nat.zero_testBit]
    have := span_card_le hn hsub
    simp only [List.length_map] at this
    simp only [List.length_cons]; omega

/-- Greedy extraction of up to `cap` independent columns. -/
def grow (cap : Nat) : List Nat → List Nat → List Nat
  | acc, [] => acc
  | acc, c :: cs =>
    if cap ≤ acc.length then acc
    else if (spanList acc).contains c then grow cap acc cs else grow cap (acc ++ [c]) cs

theorem grow_subset (cap : Nat) : ∀ (acc cs : List Nat), ∀ v ∈ grow cap acc cs, v ∈ acc ∨ v ∈ cs
  | acc, [], v, hv => Or.inl hv
  | acc, c :: cs, v, hv => by
    simp only [grow] at hv
    split at hv
    · exact Or.inl hv
    · split at hv
      · rcases grow_subset cap acc cs v hv with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases grow_subset cap (acc ++ [c]) cs v hv with h | h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · simp at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)

def colsV (x : Nat) : List Nat := (List.range 10).map (colOf V x)

def basisV (x : Nat) : List Nat := grow 6 [] (colsV x)

/-- Certified `rank S_x ≥ s`. -/
def certRank (s x : Nat) : Bool :=
  decide (s ≤ (basisV x).length) && nodupB (spanList ((basisV x).take s)) 0

/-- The exceptional directions: nonzero `x` without a rank-6 certificate. -/
def R4 : List Nat := (List.range 1024).filter (fun x => x != 0 && !certRank 6 x)

theorem cert4_all : (List.range 1024).all (fun x => x == 0 || certRank 4 x) = true := by decide +kernel

theorem R4_length : R4.length = 15 := by decide +kernel

theorem one_not_R4 : certRank 6 1 = true := by decide +kernel

theorem basis_mem (s x : Nat) : ∀ v ∈ (basisV x).take s, ∃ b, b < 10 ∧ v = colOf V x b := by
  intro v hv
  have hv' := List.mem_of_mem_take hv
  rcases grow_subset 6 [] (colsV x) v hv' with h | h
  · cases h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact ⟨b, List.mem_range.mp hb, rfl⟩

/-- Rank certificate ⇒ size bound for any representation of `S_x`. -/
theorem size_of_cert {P : List Nat} {s x : Nat} (hs : 0 < s) (hc : certRank s x = true)
    (hsum : xorAll P = 0) (hev : par P (fun _ => true) = false)
    (hcol : ∀ b < 10, colOf V x b = xorF P (fun w => w.testBit b)) : s + 2 ≤ P.length := by
  unfold certRank at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hlen, hnd⟩ := hc
  have hn := (nodupB_sound _ _ hnd).1
  have hB : ∀ v ∈ (basisV x).take s, ∃ b, v = xorF P (fun w => w.testBit b) := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := basis_mem s x v hv
    exact ⟨b, hcol b hb⟩
  have htl : ((basisV x).take s).length = s := by simp [List.length_take]; omega
  have hne : (basisV x).take s ≠ [] := by
    intro h; rw [h] at htl; simp at htl; omega
  have := span_bound hsum hev hB hn hne
  omega

/-! ## Reduction of an arbitrary decomposition -/

def oddB (n : Nat) : Bool := n % 2 == 1

theorem oddB_succ (n : Nat) : oddB (n + 1) = !oddB n := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have : (n+1) % 2 = 1 := by omega
    simp [h, this]
  · have : (n+1) % 2 = 0 := by omega
    simp [h, this]

theorem par_count {U : List Nat} (hU : U.Nodup) (p : Nat → Bool) :
    ∀ L : List Nat, (∀ w ∈ L, w ∈ U) → par L p = par U (fun w => p w && oddB (L.count w))
  | [], _ => by
    simp only [par_nil, List.count_nil]
    exact (par_congr (fun w _ => by simp [oddB])).trans (par_false U) |>.symm
  | a :: L, h => by
    rw [par_cons, par_count hU p L (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    have ha : a ∈ U := h a (List.mem_cons_self ..)
    have e : par U (fun w => p w && oddB ((a :: L).count w))
        = par U (fun w => (p w && oddB (L.count w)) ^^ (p w && decide (w = a))) := by
      apply par_congr; intro w _
      rw [List.count_cons]
      by_cases hw : w = a
      · subst hw
        simp only [BEq.rfl, if_true, oddB_succ, decide_true]
        cases p w <;> cases oddB (L.count w) <;> rfl
      · have : (a == w) = false := by simp; exact fun h => hw h.symm
        simp only [this, Bool.false_eq_true, if_false, Nat.add_zero, hw, decide_false]
        cases p w <;> cases oddB (L.count w) <;> rfl
    rw [e, par_xor, par_single hU ha]
    cases p a <;> cases par U (fun w => p w && oddB (L.count w)) <;> rfl

theorem tot_count {U : List Nat} (hU : U.Nodup) :
    ∀ L : List Nat, (∀ w ∈ L, w ∈ U) → tot U (fun w => ((L.count w : Nat) : Int)) = (L.length : Int)
  | [], _ => by simp only [List.count_nil, List.length_nil]; exact tot_zero U
  | a :: L, h => by
    have ha : a ∈ U := h a (List.mem_cons_self ..)
    have ih := tot_count hU L (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have e : tot U (fun w => (((a :: L).count w : Nat) : Int))
        = tot U (fun w => ((L.count w : Nat) : Int) + (if w = a then 1 else 0)) := by
      apply tot_congr; intro w _
      rw [List.count_cons]
      by_cases hw : w = a
      · subst hw; simp
      · have : (a == w) = false := by simp; exact fun h => hw h.symm
        simp [this, hw]
    rw [e, tot_add, ih, tot_ite_eq_of_mem hU ha]
    simp

/-- Odd-multiplicity nonzero support of a list of vectors in F₂¹⁰. -/
def odds (L : List Nat) : List Nat :=
  (List.range 1024).filter (fun w => w != 0 && oddB (L.count w))

theorem odds_nodup (L : List Nat) : (odds L).Nodup := List.nodup_range.filter _

theorem odds_mem {L : List Nat} {w : Nat} (h : w ∈ odds L) : w < 1024 ∧ w ≠ 0 := by
  unfold odds at h
  rw [List.mem_filter] at h
  refine ⟨List.mem_range.mp h.1, ?_⟩
  have := h.2; simp only [Bool.and_eq_true, bne_iff_ne] at this; exact this.1

theorem odds_length {L : List Nat} (hL : ∀ w ∈ L, w < 1024) : (odds L).length ≤ L.length := by
  have hU : ∀ w ∈ L, w ∈ List.range 1024 := fun w hw => List.mem_range.mpr (hL w hw)
  have h1 := tot_count List.nodup_range L hU
  have h2 := tot_ite_count (List.range 1024) (fun w => w != 0 && oddB (L.count w))
  have h3 : tot (List.range 1024) (fun w => if (w != 0 && oddB (L.count w)) then 1 else 0)
      ≤ tot (List.range 1024) (fun w => ((L.count w : Nat) : Int)) := by
    apply tot_le; intro w _
    by_cases hc : (w != 0 && oddB (L.count w)) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, oddB, beq_iff_eq] at hc
      have : 1 ≤ L.count w := by omega
      omega
    · rw [if_neg hc]; omega
  unfold odds
  rw [h2, h1] at h3
  exact Int.ofNat_le.mp h3

theorem par_odds {L : List Nat} (hL : ∀ w ∈ L, w < 1024) (p : Nat → Bool) (hp : p 0 = false) :
    par L p = par (odds L) p := by
  have hU : ∀ w ∈ L, w ∈ List.range 1024 := fun w hw => List.mem_range.mpr (hL w hw)
  rw [par_count List.nodup_range p L hU]
  unfold odds; rw [par_filter]
  apply par_congr; intro w _
  by_cases hw : w = 0
  · subst hw; simp [hp]
  · have : (w != 0) = true := by simp [hw]
    rw [this, Bool.true_and, Bool.and_comm]

/-- Even-length padding with the zero vector. -/
def evenPad (L : List Nat) : List Nat :=
  if oddB (odds L).length then 0 :: odds L else odds L

theorem evenPad_props {L : List Nat} (hL : ∀ w ∈ L, w < 1024) :
    (evenPad L).Nodup ∧ (∀ w ∈ evenPad L, w < 1024) ∧ oddB (evenPad L).length = false ∧
    ((evenPad L).length ≤ L.length + 1) ∧ (oddB (evenPad L).length = false →
      (odds L).length ≤ L.length → (L.length ≤ 22 → (evenPad L).length ≤ 22)) ∧
    (∀ p : Nat → Bool, p 0 = false → par L p = par (evenPad L) p) := by
  have hol := odds_length hL
  unfold evenPad
  by_cases ho : oddB (odds L).length = true
  · rw [if_pos ho]
    refine ⟨List.nodup_cons.mpr ⟨fun h => (odds_mem h).2 rfl, odds_nodup L⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with h | h
      · subst h; decide
      · exact (odds_mem h).1
    · simp only [List.length_cons, oddB_succ, ho]; rfl
    · simp only [List.length_cons]; omega
    · intro _ _ h22
      simp only [List.length_cons]
      simp only [oddB, beq_iff_eq] at ho
      omega
    · intro p hp; rw [par_cons, hp, Bool.false_xor]; exact par_odds hL p hp
  · rw [if_neg ho]
    refine ⟨odds_nodup L, fun w hw => (odds_mem hw).1, ?_, ?_, ?_, fun p hp => par_odds hL p hp⟩
    · cases h : oddB (odds L).length <;> simp_all
    · omega
    · intro _ _ h; omega

/-! ## Character moments -/

/-- `sgn W x = Σ_{w∈W} (-1)^{x·w} = |W| - 2 k_x`. -/
def sgn (W : List Nat) (x : Nat) : Int := tot W (fun w => chi 10 x w)

theorem sgn_eq (W : List Nat) (x : Nat) :
    sgn W x = (W.length : Int) - 2 * ((W.filter (fun w => dotb 10 x w)).length : Int) := by
  unfold sgn chi; exact tot_sign W (fun w => dotb 10 x w)

theorem orth10 (u : Nat) (hu : u < 1024) :
    tot (List.range 1024) (fun x => chi 10 x u) = if u = 0 then 1024 else 0 := by
  have h := orth 10 u
  have e : (2:Nat)^10 = 1024 := rfl
  rw [e] at h
  rw [h]
  have := lowZero_iff (m := 10) (u := u) (by rw [e]; exact hu)
  by_cases hz : u = 0
  · rw [if_pos (this.mpr hz), if_pos hz]; rfl
  · have : lowZero 10 u = false := by cases h' : lowZero 10 u <;> simp_all
    rw [this, if_neg hz]; rfl

theorem sgn_sq (W : List Nat) (x : Nat) :
    sgn W x * sgn W x = tot W (fun w => tot W (fun w' => chi 10 x (w ^^^ w'))) := by
  unfold sgn; rw [tot_mul_tot]
  apply tot_congr; intro w _; apply tot_congr; intro w' _; exact chi_mul 10 x w w'

theorem moment2 {W : List Nat} (hn : W.Nodup) (hW : ∀ w ∈ W, w < 1024) :
    tot (List.range 1024) (fun x => sgn W x * sgn W x) = 1024 * (W.length : Int) := by
  rw [tot_congr (fun x _ => sgn_sq W x)]
  rw [tot_comm (List.range 1024) W (fun x w => tot W (fun w' => chi 10 x (w ^^^ w')))]
  have e : ∀ w ∈ W, tot (List.range 1024) (fun x => tot W (fun w' => chi 10 x (w ^^^ w'))) = 1024 := by
    intro w hw
    rw [tot_comm (List.range 1024) W (fun x w' => chi 10 x (w ^^^ w'))]
    rw [tot_congr (g := fun w' => if w' = w then 1024 else 0)]
    · exact tot_ite_eq_of_mem hn hw 1024
    · intro w' hw'
      rw [orth10 _ (xor_lt_two_pow' (m := 10) (hW w hw) (hW w' hw'))]
      by_cases h : w' = w
      · subst h; simp [Nat.xor_self]
      · have : w ^^^ w' ≠ 0 := fun h0 => h ((xor_eq_zero_iff w w').mp h0).symm
        simp [this, h]
  rw [tot_congr e, tot_const]; omega

theorem moment4 {W : List Nat} (hn : W.Nodup) (hW : ∀ w ∈ W, w < 1024) :
    1024 * (3 * (W.length : Int) * (W.length : Int) - 2 * (W.length : Int)) ≤
      tot (List.range 1024) (fun x => (sgn W x * sgn W x) * (sgn W x * sgn W x)) := by
  -- expand the fourth power
  have expand : ∀ x, (sgn W x * sgn W x) * (sgn W x * sgn W x)
      = tot W (fun w1 => tot W (fun w2 => tot W (fun w3 => tot W (fun w4 =>
          chi 10 x ((w1 ^^^ w2) ^^^ (w3 ^^^ w4)))))) := by
    intro x
    rw [sgn_sq, ← tot_mul_right]
    apply tot_congr; intro w1 _
    rw [← tot_mul_right]
    apply tot_congr; intro w2 _
    rw [← tot_mul_left]
    apply tot_congr; intro w3 _
    rw [← tot_mul_left]
    apply tot_congr; intro w4 _
    exact chi_mul 10 x _ _
  rw [tot_congr (fun x _ => expand x)]
  -- move the x-sum inside
  let N : Nat → Int := fun s => tot W (fun w3 => tot W (fun w4 => if w3 ^^^ w4 = s then 1 else 0))
  have inner : ∀ w1 ∈ W, ∀ w2 ∈ W,
      tot (List.range 1024) (fun x => tot W (fun w3 => tot W (fun w4 =>
        chi 10 x ((w1 ^^^ w2) ^^^ (w3 ^^^ w4))))) = 1024 * N (w1 ^^^ w2) := by
    intro w1 hw1 w2 hw2
    rw [tot_comm (List.range 1024) W]
    simp only [N]; rw [← tot_mul_left]
    apply tot_congr; intro w3 hw3
    rw [tot_comm (List.range 1024) W, ← tot_mul_left]
    apply tot_congr; intro w4 hw4
    have hlt : (w1 ^^^ w2) ^^^ (w3 ^^^ w4) < 1024 :=
      xor_lt_two_pow' (m := 10) (xor_lt_two_pow' (m := 10) (hW w1 hw1) (hW w2 hw2))
        (xor_lt_two_pow' (m := 10) (hW w3 hw3) (hW w4 hw4))
    rw [orth10 _ hlt]
    by_cases h : w3 ^^^ w4 = w1 ^^^ w2
    · rw [h, Nat.xor_self]; simp
    · have : (w1 ^^^ w2) ^^^ (w3 ^^^ w4) ≠ 0 := fun h0 => h ((xor_eq_zero_iff _ _).mp h0).symm
      simp [this, h]
  have swap : tot (List.range 1024) (fun x => tot W (fun w1 => tot W (fun w2 => tot W (fun w3 => tot W (fun w4 =>
          chi 10 x ((w1 ^^^ w2) ^^^ (w3 ^^^ w4)))))))
      = tot W (fun w1 => tot W (fun w2 => 1024 * N (w1 ^^^ w2))) := by
    rw [tot_comm (List.range 1024) W]
    apply tot_congr; intro w1 hw1
    rw [tot_comm (List.range 1024) W]
    apply tot_congr; intro w2 hw2
    exact inner w1 hw1 w2 hw2
  rw [swap]
  -- lower bound N
  have Nnonneg : ∀ s, ∀ w3 ∈ W, 0 ≤ tot W (fun w4 => if w3 ^^^ w4 = s then (1:Int) else 0) := by
    intro s w3 _; apply tot_nonneg; intro w4 _; split <;> omega
  have Nlow : ∀ w1 ∈ W, ∀ w2 ∈ W, (if w2 = w1 then (W.length : Int) else 2) ≤ N (w1 ^^^ w2) := by
    intro w1 hw1 w2 hw2
    by_cases h : w2 = w1
    · subst h
      rw [if_pos rfl, Nat.xor_self]
      simp only [N]
      have : ∀ w3 ∈ W, tot W (fun w4 => if w3 ^^^ w4 = 0 then (1:Int) else 0) = 1 := by
        intro w3 hw3
        rw [tot_congr (g := fun w4 => if w4 = w3 then 1 else 0)]
        · exact tot_ite_eq_of_mem hn hw3 1
        · intro w4 _
          by_cases h4 : w4 = w3
          · subst h4; simp [Nat.xor_self]
          · have : w3 ^^^ w4 ≠ 0 := fun h0 => h4 ((xor_eq_zero_iff _ _).mp h0).symm
            simp [this, h4]
      rw [tot_congr this, tot_const]; omega
    · rw [if_neg h]
      simp only [N]
      have hab : w1 ≠ w2 := fun e => h e.symm
      have t2 := tot_ge_two hn (Nnonneg (w1 ^^^ w2)) hw1 hw2 hab
      have nn : ∀ w3 ∈ W, ∀ w4 ∈ W, 0 ≤ (if w3 ^^^ w4 = w1 ^^^ w2 then (1:Int) else 0) := by
        intro _ _ _ _; split <;> omega
      have a1 := tot_ge_one hn (nn w1 hw1) hw2
      have a2 := tot_ge_one hn (nn w2 hw2) hw1
      simp only [Nat.xor_comm w2 w1, if_true] at a1 a2
      omega
  have low : tot W (fun w1 => tot W (fun w2 => (if w2 = w1 then (W.length : Int) else 2)))
      ≤ tot W (fun w1 => tot W (fun w2 => N (w1 ^^^ w2))) := by
    apply tot_le; intro w1 hw1; apply tot_le; intro w2 hw2; exact Nlow w1 hw1 w2 hw2
  have val : tot W (fun w1 => tot W (fun w2 => (if w2 = w1 then (W.length : Int) else 2)))
      = (W.length : Int) * (3 * (W.length : Int) - 2) := by
    have : ∀ w1 ∈ W, tot W (fun w2 => (if w2 = w1 then (W.length : Int) else 2))
        = 3 * (W.length : Int) - 2 := by
      intro w1 hw1
      rw [tot_congr (g := fun w2 => 2 + (if w2 = w1 then (W.length : Int) - 2 else 0))]
      · rw [tot_add, tot_const, tot_ite_eq_of_mem hn hw1]; omega
      · intro w2 _; split <;> omega
    rw [tot_congr this, tot_const]
  have scale : tot W (fun w1 => tot W (fun w2 => 1024 * N (w1 ^^^ w2)))
      = 1024 * tot W (fun w1 => tot W (fun w2 => N (w1 ^^^ w2))) := by
    rw [← tot_mul_left]; apply tot_congr; intro w1 _; rw [tot_mul_left]
  rw [scale]
  have := Int.mul_le_mul_of_nonneg_left (Int.le_trans (Int.le_of_eq val.symm) low) (by decide : (0:Int) ≤ 1024)
  have e2 : (W.length : Int) * (3 * (W.length : Int) - 2) = 3 * (W.length : Int) * (W.length : Int) - 2 * (W.length : Int) := by
    rw [Int.mul_sub, Int.mul_comm (W.length : Int) (3 * (W.length : Int)), Int.mul_comm (W.length : Int) 2]
  rw [e2] at this
  exact this

/-! ## The arithmetic contradiction -/

/-- Quartic certificate `P(y) = -y⁴ + c₂y² + c₀`. -/
def quart (c2 c0 y : Int) : Int := -((y * y) * (y * y)) + c2 * (y * y) + c0

def inR4 (x : Nat) : Bool := x != 0 && !certRank 6 x

theorem R4_eq : R4 = (List.range 1024).filter inR4 := rfl

def PtR4 (c2 c0 m4 : Int) (r : Nat) : Prop :=
  ∀ k, k < 23 → k % 2 = 0 → 6 ≤ k → k + 6 ≤ r → m4 ≤ quart c2 c0 ((r : Int) - 2 * (k : Int))

def PtGen (c2 c0 : Int) (r : Nat) : Prop :=
  ∀ k, k < 23 → k % 2 = 0 → 8 ≤ k → k + 8 ≤ r → 0 ≤ quart c2 c0 ((r : Int) - 2 * (k : Int))

def Gap (c2 c0 m4 : Int) (r : Nat) : Prop :=
  m4 ≤ 0 ∧ 1024 * (-(3 * (r:Int) * (r:Int) - 2 * (r:Int))) + c2 * (1024 * (r:Int)) + 1024 * c0
    < quart c2 c0 (r:Int) + 15 * m4

/-- Explicit quartic certificates (found by exact search; replayed in `python/`). -/
theorem cert16 : PtR4 0 0 (-256) 16 ∧ PtGen 0 0 16 ∧ Gap 0 0 (-256) 16 := by
  unfold PtR4 PtGen Gap; decide
theorem cert18 : PtR4 4 0 (-1152) 18 ∧ PtGen 4 0 18 ∧ Gap 4 0 (-1152) 18 := by
  unfold PtR4 PtGen Gap; decide
theorem cert20 : PtR4 16 0 (-3072) 20 ∧ PtGen 16 0 20 ∧ Gap 16 0 (-3072) 20 := by
  unfold PtR4 PtGen Gap; decide
theorem cert22 : PtR4 40 (-144) (-6144) 22 ∧ PtGen 40 (-144) 22 ∧ Gap 40 (-144) (-6144) 22 := by
  unfold PtR4 PtGen Gap; decide

theorem final_generic (W : List Nat) (k : Nat → Nat) (c2 c0 m4 : Int) (r : Nat)
    (hn : W.Nodup) (hW : ∀ w ∈ W, w < 1024) (hr : W.length = r) (hr22 : r ≤ 22)
    (hsgn : ∀ x, sgn W x = (r : Int) - 2 * (k x : Int))
    (h0 : k 0 = 0)
    (hk : ∀ x < 1024, x ≠ 0 → k x % 2 = 0 ∧ 6 ≤ k x ∧ k x + 6 ≤ r)
    (hk8 : ∀ x < 1024, x ≠ 0 → inR4 x = false → 8 ≤ k x ∧ k x + 8 ≤ r)
    (hc : PtR4 c2 c0 m4 r ∧ PtGen c2 c0 r ∧ Gap c2 c0 m4 r) : False := by
  obtain ⟨h1, h2, _, hgap⟩ := hc
  have M2 := moment2 hn hW
  have M4 := moment4 hn hW
  rw [hr] at M2 M4
  have hU : tot (List.range 1024) (fun x => quart c2 c0 (sgn W x))
      = -(tot (List.range 1024) (fun x => (sgn W x * sgn W x) * (sgn W x * sgn W x)))
        + c2 * tot (List.range 1024) (fun x => sgn W x * sgn W x) + 1024 * c0 := by
    unfold quart
    rw [tot_add, tot_add, tot_neg, tot_mul_left, tot_const, List.length_range]
    have : ((1024 : Nat) : Int) = 1024 := rfl
    rw [this]
  rw [M2] at hU
  -- lower bound
  let lb : Nat → Int := fun x =>
    (if x = 0 then quart c2 c0 (r : Int) else 0) + (if inR4 x then m4 else 0)
  have hlb : tot (List.range 1024) lb = quart c2 c0 (r : Int) + 15 * m4 := by
    simp only [lb]
    rw [tot_add, tot_ite_eq_of_mem List.nodup_range (List.mem_range.mpr (by decide : 0 < 1024))]
    have e : tot (List.range 1024) (fun x => if inR4 x = true then m4 else 0)
        = m4 * tot (List.range 1024) (fun x => if inR4 x = true then 1 else 0) := by
      rw [← tot_mul_left]; apply tot_congr; intro x _; split <;> simp
    rw [e, tot_ite_count, ← R4_eq, R4_length]
    have : ((15 : Nat) : Int) = 15 := rfl
    rw [this]; omega
  have pt : ∀ x ∈ List.range 1024, lb x ≤ quart c2 c0 (sgn W x) := by
    intro x hx
    have hx' := List.mem_range.mp hx
    simp only [lb]
    by_cases hx0 : x = 0
    · subst hx0
      have : inR4 0 = false := by simp [inR4]
      rw [this, hsgn, h0]; simp
    · rw [if_neg hx0, Int.zero_add, hsgn]
      obtain ⟨hev, h6, h6'⟩ := hk x hx' hx0
      by_cases hR : inR4 x = true
      · rw [if_pos hR]
        exact h1 (k x) (by omega) hev h6 h6'
      · have hR' : inR4 x = false := by cases h : inR4 x <;> simp_all
        rw [if_neg hR]
        obtain ⟨h8, h8'⟩ := hk8 x hx' hx0 hR'
        exact h2 (k x) (by omega) hev h8 h8'
  have hL := tot_le pt
  rw [hlb, hU] at hL
  omega

/-! ## Main theorems -/

theorem dotb_zero_filter (W : List Nat) : W.filter (fun w => dotb 10 0 w) = [] := by
  rw [List.filter_eq_nil_iff]; intro w _; simp [dotb_zero_left]

/-- **Lower bound.**  Every symmetric decomposition of the U14 tensor over F₂ has ≥ 23 terms. -/
theorem srank_lower (L : List Nat) (hL : ∀ w ∈ L, w < 1024) (hT : SameTensor L V) :
    23 ≤ L.length := by
  refine Nat.le_of_not_lt (fun hlt => ?_)
  have h22 : L.length ≤ 22 := by omega
  obtain ⟨hnd, hWlt, hev, _, hlen, hpar⟩ := evenPad_props hL
  have hTW : SameTensor (evenPad L) V := by
    intro a ha b hb c hc
    unfold T
    rw [← hpar _ (by simp [Nat.zero_testBit])]
    exact hT a ha b hb c hc
  have hW22 : (evenPad L).length ≤ 22 := hlen hev (odds_length hL) h22
  have hWeven : (evenPad L).length % 2 = 0 := by
    simp only [oddB, beq_eq_false_iff_ne] at hev; omega
  generalize hW : evenPad L = W at hnd hWlt hTW hW22 hWeven
  let k : Nat → Nat := fun x => (W.filter (fun w => dotb 10 x w)).length
  have hsgn : ∀ x, sgn W x = (W.length : Int) - 2 * (k x : Int) := fun x => sgn_eq W x
  have h0 : k 0 = 0 := by simp only [k]; rw [dotb_zero_filter]; rfl
  have hparW : par W (fun _ => true) = false := by
    rw [par_true_length, filter_true']; simp; omega
  have hsizes : ∀ x, ∀ s, 0 < s → certRank s x = true →
      s + 2 ≤ k x ∧ s + 2 ≤ (W.filter (fun w => !dotb 10 x w)).length := by
    intro x s hs hc
    constructor
    · apply size_of_cert hs hc (sumA_zero hTW hWlt x)
      · rw [par_filter]; exact W_count_even hTW x
      · intro b hb; exact (col_eq hTW hWlt x hb).symm
    · apply size_of_cert hs hc (sumB_zero hTW hWlt x)
      · rw [par_filter]
        have e : par W (fun w => !dotb 10 x w && true)
            = (par W (fun _ => true) ^^ par W (fun w => dotb 10 x w && true)) := by
          rw [← par_xor]; apply par_congr; intro w _; cases dotb 10 x w <;> rfl
        rw [e, hparW, W_count_even hTW x]; rfl
      · intro b hb; exact (colC_eq hTW hWlt x hb).symm
  have hsplit : ∀ x, k x + (W.filter (fun w => !dotb 10 x w)).length = W.length :=
    fun x => length_filter_add_not W (fun w => dotb 10 x w)
  have hk : ∀ x < 1024, x ≠ 0 → k x % 2 = 0 ∧ 6 ≤ k x ∧ k x + 6 ≤ W.length := by
    intro x hx hx0
    have hc4 : certRank 4 x = true := by
      have := List.all_eq_true.mp cert4_all x (List.mem_range.mpr hx)
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with h | h
      · exact absurd h hx0
      · exact h
    obtain ⟨a1, a2⟩ := hsizes x 4 (by decide) hc4
    refine ⟨?_, by omega, by have := hsplit x; omega⟩
    have hev0 : par (W.filter (fun w => dotb 10 x w)) (fun _ => true) = false := by
      rw [par_filter]; exact W_count_even hTW x
    rw [par_true_length, filter_true'] at hev0
    have h2 := beq_eq_false_iff_ne.mp hev0
    show (W.filter (fun w => dotb 10 x w)).length % 2 = 0
    omega
  have hk8 : ∀ x < 1024, x ≠ 0 → inR4 x = false → 8 ≤ k x ∧ k x + 8 ≤ W.length := by
    intro x _ hx0 hR
    have hc6 : certRank 6 x = true := by
      simp only [inR4, Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hR
      rcases hR with h | h
      · exact absurd h hx0
      · exact h
    obtain ⟨a1, a2⟩ := hsizes x 6 (by decide) hc6
    exact ⟨by omega, by have := hsplit x; omega⟩
  have hr : W.length = 16 ∨ W.length = 18 ∨ W.length = 20 ∨ W.length = 22 := by
    have h1 : inR4 1 = false := by simp [inR4, one_not_R4]
    have := hk8 1 (by decide) (by decide) h1
    omega
  rcases hr with h | h | h | h
  · exact final_generic W k _ _ _ 16 hnd hWlt h (by decide) (fun x => (hsgn x).trans (by rw [h])) h0
      (fun x a b => h ▸ hk x a b) (fun x a b c => h ▸ hk8 x a b c) cert16
  · exact final_generic W k _ _ _ 18 hnd hWlt h (by decide) (fun x => (hsgn x).trans (by rw [h])) h0
      (fun x a b => h ▸ hk x a b) (fun x a b c => h ▸ hk8 x a b c) cert18
  · exact final_generic W k _ _ _ 20 hnd hWlt h (by decide) (fun x => (hsgn x).trans (by rw [h])) h0
      (fun x a b => h ▸ hk x a b) (fun x a b c => h ▸ hk8 x a b c) cert20
  · exact final_generic W k _ _ _ 22 hnd hWlt h (by decide) (fun x => (hsgn x).trans (by rw [h])) h0
      (fun x a b => h ▸ hk x a b) (fun x a b c => h ▸ hk8 x a b c) cert22

/-- **Upper bound.**  The 23 listed masks are themselves a decomposition. -/
theorem srank_upper : SameTensor V V ∧ V.length = 23 ∧ (∀ w ∈ V, w < 1024) :=
  ⟨fun _ _ _ _ _ _ => rfl, rfl, V_lt⟩

/-- **Exact symmetric rank 23** (over F₂). -/
theorem srank_eq_23 :
    (∃ L : List Nat, (∀ w ∈ L, w < 1024) ∧ SameTensor L V ∧ L.length = 23) ∧
    (∀ L : List Nat, (∀ w ∈ L, w < 1024) → SameTensor L V → 23 ≤ L.length) :=
  ⟨⟨V, V_lt, fun _ _ _ _ _ _ => rfl, rfl⟩, srank_lower⟩

/-! ## The 8 + 8 + 7 independent layering and the depth bound -/

def layer1 : List Nat := [998, 703, 972, 1015, 450, 767, 1022, 909]
def layer2 : List Nat := [1023, 87, 1017, 920, 626, 1020, 351, 1019]
def layer3 : List Nat := [229, 175, 511, 383, 825, 787, 559]

/-- Each layer is F₂-linearly independent (all subset-xors distinct), the layers have sizes
8, 8, 7, and together they are exactly the 23 masks of `V`. -/
theorem layering :
    nodupB (spanList layer1) 0 = true ∧ nodupB (spanList layer2) 0 = true ∧
    nodupB (spanList layer3) 0 = true ∧
    layer1.length = 8 ∧ layer2.length = 8 ∧ layer3.length = 7 ∧
    nodupB (layer1 ++ layer2 ++ layer3) 0 = true ∧
    (∀ v ∈ V, v ∈ layer1 ++ layer2 ++ layer3) ∧ (∀ v ∈ layer1 ++ layer2 ++ layer3, v ∈ V) := by
  decide +kernel

theorem spanList_lt {B : List Nat} (h : ∀ w ∈ B, w < 1024) : ∀ y ∈ spanList B, y < 1024 := by
  induction B with
  | nil => intro y hy; simp [spanList] at hy; omega
  | cons b bs ih =>
    intro y hy
    simp only [spanList, List.mem_append, List.mem_map] at hy
    have ih' := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rcases hy with hy | ⟨s, hs, rfl⟩
    · exact ih' y hy
    · exact xor_lt_two_pow' (m := 10) (ih' s hs) (h b (List.mem_cons_self ..))

/-- An F₂-independent family in F₂¹⁰ has at most 10 members. -/
theorem indep_le_10 {B : List Nat} (hn : (spanList B).Nodup) (h : ∀ w ∈ B, w < 1024) :
    B.length ≤ 10 := by
  have hs := length_le_of_nodup_subset hn (fun y hy => List.mem_range.mpr (spanList_lt h y hy))
  rw [length_spanList, List.length_range] at hs
  have h2 : 2 ^ B.length ≤ 2 ^ 10 := hs
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2

/-- **Depth bound.**  Any partition of any decomposition into F₂-independent layers
uses at least ⌈23/10⌉ = 3 layers; the explicit layering attains 3. -/
theorem depth_lower (layers : List (List Nat))
    (hind : ∀ B ∈ layers, (spanList B).Nodup) (hlt : ∀ B ∈ layers, ∀ w ∈ B, w < 1024)
    (hT : SameTensor layers.flatten V) : 3 ≤ layers.length := by
  have h23 := srank_lower layers.flatten (by
    intro w hw
    obtain ⟨B, hB, hw⟩ := List.mem_flatten.mp hw
    exact hlt B hB w hw) hT
  have hsum : ∀ (ls : List (List Nat)), (∀ B ∈ ls, (spanList B).Nodup) →
      (∀ B ∈ ls, ∀ w ∈ B, w < 1024) → ls.flatten.length ≤ 10 * ls.length := by
    intro ls
    induction ls with
    | nil => intro _ _; simp
    | cons B ls ih =>
      intro h1 h2
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      have a := indep_le_10 (h1 B (List.mem_cons_self ..)) (h2 B (List.mem_cons_self ..))
      have b := ih (fun B hB => h1 B (List.mem_cons_of_mem _ hB)) (fun B hB => h2 B (List.mem_cons_of_mem _ hB))
      omega
  have := hsum layers hind hlt
  omega

end S06.Rank23
