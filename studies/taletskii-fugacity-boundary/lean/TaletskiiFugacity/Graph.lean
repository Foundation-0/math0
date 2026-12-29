import TaletskiiFugacity.LocalScalars

/-!
# Finite graphs, weighted subset sums and exact partitions
-/

namespace Taletskii

universe u

open CommRing OrderedField

/-- A finite simple graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

/-! ### Subset sums -/

/-- All sublists, i.e. all subsets of a duplicate-free list. -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => sublists l ++ (sublists l).map (a :: ·)

section Sums

variable {K : Type u} [OrderedField K] {α : Type}

def sumList : List K → K
  | [] => 0
  | x :: l => x + sumList l

/-- Sum of `lam ^ |A|` over the subsets `A` of `vs` that satisfy `p`. -/
def wsum (p : List α → Bool) (lam : K) (vs : List α) : K :=
  sumList ((sublists vs).map fun A => if p A then lam ^ A.length else 0)

/-- Recursive form of a sum over subsets. -/
def ssum : List α → (List α → K) → K
  | [], f => f []
  | a :: l, f => ssum l f + ssum l (fun A => f (a :: A))

/-- The weight of one subset. -/
def wt (p : List α → Bool) (lam : K) (A : List α) : K := if p A then lam ^ A.length else 0

theorem sumList_append (l m : List K) : sumList (l ++ m) = sumList l + sumList m := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons x l ih => simp only [List.cons_append, sumList, ih, add_assoc]

theorem sumList_sublists (f : List α → K) (l : List α) :
    sumList ((sublists l).map f) = ssum l f := by
  induction l generalizing f with
  | nil => exact add_zero _
  | cons a l ih =>
    rw [sublists, List.map_append, sumList_append, ih, List.map_map]
    exact congrArg _ (ih _)

theorem wsum_eq (p : List α → Bool) (lam : K) (l : List α) : wsum p lam l = ssum l (wt p lam) :=
  sumList_sublists _ l

theorem ssum_le {l : List α} {f g : List α → K} (h : ∀ A, A.Sublist l → f A ≤ g A) :
    ssum l f ≤ ssum l g := by
  induction l generalizing f g with
  | nil => exact h [] (List.Sublist.refl _)
  | cons a l ih =>
    exact add_le_add (ih fun A hA => h A (hA.cons a)) (ih fun A hA => h (a :: A) (hA.cons_cons a))

theorem ssum_congr {l : List α} {f g : List α → K} (h : ∀ A, A.Sublist l → f A = g A) :
    ssum l f = ssum l g :=
  le_antisymm _ _ (ssum_le fun A hA => le_of_eq (h A hA))
    (ssum_le fun A hA => le_of_eq (h A hA).symm)

theorem ssum_lin (c : K) (l : List α) (f g : List α → K) :
    ssum l (fun A => f A + c * g A) = ssum l f + c * ssum l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    simp only [ssum]
    rw [ih, ih (fun A => f (a :: A)) (fun A => g (a :: A))]
    ring_in [c, ssum l f, ssum l g, ssum l (fun A => f (a :: A)), ssum l (fun A => g (a :: A))]

theorem ssum_zero (l : List α) : ssum l (fun _ => (0 : K)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [ssum, ih, add_zero]

theorem ssum_mul (c : K) (l : List α) (f : List α → K) :
    ssum l (fun A => c * f A) = c * ssum l f := by
  have h := ssum_lin c l (fun _ => 0) f
  rw [ssum_zero, zero_add] at h
  rw [← h]
  exact ssum_congr fun A _ => (zero_add _).symm

theorem ssum_nonneg {l : List α} {f : List α → K} (h : ∀ A, 0 ≤ f A) : 0 ≤ ssum l f := by
  rw [← ssum_zero (K := K) l]; exact ssum_le fun A _ => h A

theorem ssum_nonpos {l : List α} {f : List α → K} (h : ∀ A, A.Sublist l → f A ≤ 0) :
    ssum l f ≤ 0 := le_tr (ssum_le h) (le_of_eq (ssum_zero l))

theorem ssum_append (M R : List α) (f : List α → K) :
    ssum (M ++ R) f = ssum M (fun S => ssum R (fun B => f (S ++ B))) := by
  induction M generalizing f with
  | nil => rfl
  | cons a M ih => simp only [List.cons_append, ssum]; rw [ih, ih]

theorem ssum_perm {l m : List α} (h : l.Perm m) {f : List α → K}
    (hf : ∀ A B, A.Perm B → f A = f B) : ssum l f = ssum m f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih =>
    simp only [ssum]; rw [ih hf, ih fun A B hAB => hf _ _ (hAB.cons a)]
  | swap a b l =>
    simp only [ssum]
    rw [ssum_congr (f := fun A => f (b :: a :: A)) (g := fun A => f (a :: b :: A))
      fun A _ => hf _ _ (List.Perm.swap a b A)]
    ring_in [ssum l f, ssum l (fun A => f (a :: A)), ssum l (fun A => f (b :: A)),
      ssum l (fun A => f (a :: b :: A))]
  | trans _ _ ih1 ih2 => rw [ih1 hf, ih2 hf]

theorem ssum_filter {l : List α} {f : List α → K} (p : α → Bool)
    (h : ∀ A, A.Sublist l → (∃ a, a ∈ A ∧ p a = false) → f A = 0) :
    ssum l f = ssum (l.filter p) f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have h1 := ih fun A hA => h A (hA.cons a)
    cases hp : p a with
    | true =>
      rw [List.filter_cons_of_pos hp]
      simp only [ssum]
      rw [h1, ih]
      rintro A hA ⟨b, hb, hb'⟩
      exact h _ (hA.cons_cons a) ⟨b, List.mem_cons_of_mem a hb, hb'⟩
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; exact Bool.false_ne_true)]
      simp only [ssum]
      rw [h1, ssum_congr (l := l) (f := fun A => f (a :: A)) (g := fun _ => 0), ssum_zero, add_zero]
      intro A hA
      exact h _ (hA.cons_cons a) ⟨a, List.mem_cons_self, hp⟩

theorem ssum_card (lam : K) (l : List α) (m : Nat → K) :
    ssum l (fun A => lam ^ A.length * m A.length) = esum lam l.length m := by
  induction l generalizing m with
  | nil => exact one_mul _
  | cons a l ih =>
    simp only [ssum, List.length_cons, esum]
    rw [ih, ← ih fun k => m (k + 1), ← ssum_mul]
    congr 1
    refine ssum_congr fun A _ => ?_
    rw [pow_succ]
    generalize lam ^ A.length = X
    ring_in [X, lam, m (A.length + 1)]

theorem ssum_sublist {l m : List α} (h : l.Sublist m) {f : List α → K} (hf : ∀ A, 0 ≤ f A) :
    ssum l f ≤ ssum m f := by
  induction h generalizing f with
  | slnil => exact le_rfl
  | @cons _ l' a _ ih =>
    refine le_tr (ih hf) (le_cert (ssum_nonneg (l := l') fun A => hf (a :: A)) ?_)
    simp only [ssum]
    ring_in [ssum l' f, ssum l' (fun A => f (a :: A))]
  | cons_cons a _ ih => exact add_le_add (ih hf) (ih fun A => hf (a :: A))

/-- If only the empty set can contribute positively, the sum is at most its value. -/
theorem ssum_le_nil {l : List α} {f : List α → K} (h : ∀ A, A.Sublist l → A ≠ [] → f A ≤ 0) :
    ssum l f ≤ f [] := by
  induction l generalizing f with
  | nil => exact le_rfl
  | cons a l ih =>
    have h1 := ih fun A hA => h A (hA.cons a)
    have h2 : ssum l (fun A => f (a :: A)) ≤ 0 :=
      ssum_nonpos fun A hA => h _ (hA.cons_cons a) (List.cons_ne_nil a A)
    exact le_cert (add_le_add h1 h2)
      (by simp only [ssum]; ring_in [f [], ssum l f, ssum l (fun A => f (a :: A))])

theorem wt_nonneg (p : List α → Bool) {lam : K} (hl : 0 ≤ lam) (A : List α) : 0 ≤ wt p lam A := by
  unfold wt; split
  · exact pow_nonneg hl _
  · exact le_rfl

theorem wt_true {p : List α → Bool} {lam : K} {A : List α} (h : p A = true) :
    wt p lam A = lam ^ A.length := ite_eq_left h
theorem wt_false {p : List α → Bool} {lam : K} {A : List α} (h : ¬ p A = true) :
    wt p lam A = 0 := ite_eq_right h

end Sums

theorem exists_perm_cons {α : Type} {a : α} {l : List α} (h : a ∈ l) : ∃ r, l.Perm (a :: r) := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    cases h with
    | head => exact ⟨l, List.Perm.refl _⟩
    | tail _ h =>
      obtain ⟨r, hr⟩ := ih h
      exact ⟨b :: r, (hr.cons b).trans (List.Perm.swap a b r)⟩

/-! ### Graph polynomials -/

variable {n : Nat}

/-- Number of neighbours of `v` inside `vs`. -/
def degIn (G : SimpleGraph n) (vs : List (Fin n)) (v : Fin n) : Nat :=
  vs.countP fun w => G.adj v w

/-- `A` is independent. -/
def indep (G : SimpleGraph n) (A : List (Fin n)) : Bool :=
  A.all fun u => A.all fun v => !G.adj u v

/-- Every vertex of `A` has at most `cap v` neighbours in `A`. -/
def admiss (G : SimpleGraph n) (cap : Fin n → Nat) (A : List (Fin n)) : Bool :=
  A.all fun v => decide (degIn G A v ≤ cap v)

def capSum (cap : Fin n → Nat) (vs : List (Fin n)) : Nat := (vs.map cap).sum

section Polys

variable {K : Type u} [OrderedField K]

/-- The independence polynomial `I_lam` of the subgraph induced on `vs`. -/
def indepPoly (G : SimpleGraph n) (vs : List (Fin n)) (lam : K) : K := wsum (indep G) lam vs

/-- The capped polynomial `F_lam` of the subgraph induced on `vs`. -/
def admissPoly (G : SimpleGraph n) (cap : Fin n → Nat) (vs : List (Fin n)) (lam : K) : K :=
  wsum (admiss G cap) lam vs

end Polys

/-- `b` has no neighbour in `S`. -/
def compat (G : SimpleGraph n) (S : List (Fin n)) (b : Fin n) : Bool := S.all fun s => !G.adj s b

/-- `R` with the neighbours of `S` removed. -/
def resid (G : SimpleGraph n) (S R : List (Fin n)) : List (Fin n) := R.filter (compat G S)

section Lists

variable {G : SimpleGraph n} {cap : Fin n → Nat}

theorem indep_iff {A : List (Fin n)} :
    indep G A = true ↔ ∀ u, u ∈ A → ∀ v, v ∈ A → G.adj u v = false := by
  simp only [indep, List.all_eq_true, Bool.not_eq_true']

theorem admiss_iff {A : List (Fin n)} :
    admiss G cap A = true ↔ ∀ v, v ∈ A → degIn G A v ≤ cap v := by
  simp only [admiss, List.all_eq_true, decide_eq_true_eq]

theorem compat_iff {S : List (Fin n)} {b : Fin n} :
    compat G S b = true ↔ ∀ s, s ∈ S → G.adj s b = false := by
  simp only [compat, List.all_eq_true, Bool.not_eq_true']

theorem compat_one (v b : Fin n) : compat G [v] b = !G.adj v b := by
  simp only [compat, List.all_cons, List.all_nil, Bool.and_true]

theorem mem_resid {S R : List (Fin n)} {b : Fin n} :
    b ∈ resid G S R ↔ b ∈ R ∧ ∀ s, s ∈ S → G.adj s b = false := by
  rw [resid, List.mem_filter, compat_iff]

theorem resid_sublist (S R : List (Fin n)) : (resid G S R).Sublist R := List.filter_sublist

theorem filter_eq_nil {p : Fin n → Bool} {l : List (Fin n)} (h : ∀ a, a ∈ l → p a = false) :
    l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons_of_neg (by rw [h a List.mem_cons_self]; exact Bool.false_ne_true)]
    exact ih fun b hb => h b (List.mem_cons_of_mem a hb)

theorem resid_nil (R : List (Fin n)) : resid G [] R = R :=
  List.filter_eq_self.2 fun _ _ => rfl

theorem resid_eq_self {S R : List (Fin n)} (h : ∀ s, s ∈ S → ∀ b, b ∈ R → G.adj s b = false) :
    resid G S R = R := List.filter_eq_self.2 fun b hb => compat_iff.2 fun s hs => h s hs b hb

theorem resid_append (S T R : List (Fin n)) : resid G (S ++ T) R = resid G T (resid G S R) := by
  simp only [resid, List.filter_filter]
  refine List.filter_congr fun b _ => ?_
  simp only [compat, List.all_append, Bool.and_comm]

theorem indep_perm {A B : List (Fin n)} (h : A.Perm B) : indep G A = indep G B := by
  apply Bool.eq_iff_iff.2
  simp only [indep_iff, h.mem_iff]

theorem degIn_perm {A B : List (Fin n)} (h : A.Perm B) (v : Fin n) : degIn G A v = degIn G B v :=
  h.countP_eq _

theorem admiss_perm {A B : List (Fin n)} (h : A.Perm B) : admiss G cap A = admiss G cap B := by
  apply Bool.eq_iff_iff.2
  simp only [admiss_iff, h.mem_iff, degIn_perm h]

theorem degIn_append (A B : List (Fin n)) (v : Fin n) :
    degIn G (A ++ B) v = degIn G A v + degIn G B v := List.countP_append

theorem degIn_cons (a : Fin n) (B : List (Fin n)) (v : Fin n) :
    degIn G (a :: B) v = degIn G B v + (if G.adj v a then 1 else 0) := List.countP_cons

theorem degIn_mono {A B : List (Fin n)} (h : A.Sublist B) (v : Fin n) :
    degIn G A v ≤ degIn G B v := h.countP_le

theorem degIn_full {A : List (Fin n)} {v : Fin n} (h : ∀ a, a ∈ A → G.adj v a = true) :
    degIn G A v = A.length := List.countP_eq_length.2 h

theorem degIn_none {A : List (Fin n)} {v : Fin n} (h : ∀ a, a ∈ A → G.adj v a = false) :
    degIn G A v = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro q
  obtain ⟨a, ha, h'⟩ := List.countP_pos_iff.1 q
  rw [h a ha] at h'
  cases h'

theorem degIn_pos {A : List (Fin n)} {v a : Fin n} (ha : a ∈ A) (h : G.adj v a = true) :
    1 ≤ degIn G A v := List.countP_pos_iff.2 ⟨a, ha, h⟩

theorem admiss_mono {A B : List (Fin n)} (h : A.Sublist B) (hB : admiss G cap B = true) :
    admiss G cap A = true :=
  admiss_iff.2 fun v hv => Nat.le_trans (degIn_mono h v) (admiss_iff.1 hB v (h.subset hv))

theorem indep_append {S B : List (Fin n)} :
    indep G (S ++ B) = true ↔
      indep G S = true ∧ indep G B = true ∧ ∀ s, s ∈ S → ∀ b, b ∈ B → G.adj s b = false := by
  simp only [indep_iff, List.mem_append]
  constructor
  · intro h
    exact ⟨fun u hu v hv => h u (Or.inl hu) v (Or.inl hv),
      fun u hu v hv => h u (Or.inr hu) v (Or.inr hv),
      fun u hu v hv => h u (Or.inl hu) v (Or.inr hv)⟩
  · rintro ⟨h1, h2, h3⟩ u (hu | hu) v (hv | hv)
    · exact h1 u hu v hv
    · exact h3 u hu v hv
    · rw [G.symm]; exact h3 v hv u hu
    · exact h2 u hu v hv

theorem indep_nil : indep G [] = true := rfl
theorem indep_single (v : Fin n) : indep G [v] = true := by
  rw [indep_iff]
  intro u hu w hw
  rw [List.mem_singleton.1 hu, List.mem_singleton.1 hw, G.loopless]

theorem capSum_perm {A B : List (Fin n)} (h : A.Perm B) : capSum cap A = capSum cap B :=
  (h.map cap).sum_nat

theorem capSum_append (A B : List (Fin n)) : capSum cap (A ++ B) = capSum cap A + capSum cap B := by
  simp only [capSum, List.map_append, List.sum_append]

theorem capSum_cons (a : Fin n) (B : List (Fin n)) :
    capSum cap (a :: B) = cap a + capSum cap B := by
  simp only [capSum, List.map_cons, List.sum_cons]

theorem capSum_mono {A B : List (Fin n)} (h : A.Sublist B) : capSum cap A ≤ capSum cap B := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => rw [capSum_cons]; omega
  | cons_cons a _ ih => rw [capSum_cons, capSum_cons]; omega

end Lists

section Partition

variable {K : Type u} [OrderedField K] {G : SimpleGraph n} {cap : Fin n → Nat} {lam : K}

theorem indepPoly_eq (vs : List (Fin n)) : indepPoly G vs lam = ssum vs (wt (indep G) lam) :=
  wsum_eq _ _ _
theorem admissPoly_eq (vs : List (Fin n)) :
    admissPoly G cap vs lam = ssum vs (wt (admiss G cap) lam) := wsum_eq _ _ _

theorem indepPoly_nonneg (hl : 0 ≤ lam) (vs : List (Fin n)) : 0 ≤ indepPoly G vs lam := by
  rw [indepPoly_eq]; exact ssum_nonneg (wt_nonneg _ hl)
theorem admissPoly_nonneg (hl : 0 ≤ lam) (vs : List (Fin n)) : 0 ≤ admissPoly G cap vs lam := by
  rw [admissPoly_eq]; exact ssum_nonneg (wt_nonneg _ hl)

theorem indepPoly_perm {A B : List (Fin n)} (h : A.Perm B) :
    indepPoly G A lam = indepPoly G B lam := by
  rw [indepPoly_eq, indepPoly_eq]
  refine ssum_perm h fun X Y hXY => ?_
  simp only [wt, indep_perm hXY, hXY.length_eq]

theorem admissPoly_perm {A B : List (Fin n)} (h : A.Perm B) :
    admissPoly G cap A lam = admissPoly G cap B lam := by
  rw [admissPoly_eq, admissPoly_eq]
  refine ssum_perm h fun X Y hXY => ?_
  simp only [wt, admiss_perm hXY, hXY.length_eq]

theorem indepPoly_mono (hl : 0 ≤ lam) {A B : List (Fin n)} (h : A.Sublist B) :
    indepPoly G A lam ≤ indepPoly G B lam := by
  rw [indepPoly_eq, indepPoly_eq]; exact ssum_sublist h (wt_nonneg _ hl)

/-- The part of `I(M ∪ R)` in which exactly `S ⊆ M` is chosen from `M`. -/
def psi (G : SimpleGraph n) (R : List (Fin n)) (lam : K) (S : List (Fin n)) : K :=
  if indep G S then lam ^ S.length * indepPoly G (resid G S R) lam else 0

theorem psi_nonneg (hl : 0 ≤ lam) (R S : List (Fin n)) : 0 ≤ psi G R lam S := by
  unfold psi; split
  · exact mul_nn (pow_nonneg hl _) (indepPoly_nonneg hl _)
  · exact le_rfl

/-- **Exact neighbourhood partition** of the independence polynomial. -/
theorem indepPoly_append (M R : List (Fin n)) :
    indepPoly G (M ++ R) lam = ssum M (psi G R lam) := by
  rw [indepPoly_eq, ssum_append]
  refine ssum_congr fun S _ => ?_
  unfold psi
  by_cases hS : indep G S = true
  · rw [ite_eq_left hS, indepPoly_eq, ssum_filter (compat G S), ← ssum_mul]
    · refine ssum_congr fun B hB => ?_
      have hB' : ∀ s, s ∈ S → ∀ b, b ∈ B → G.adj s b = false :=
        fun s hs b hb => (mem_resid.1 (hB.subset hb)).2 s hs
      by_cases hi : indep G B = true
      · rw [wt_true hi, wt_true (indep_append.2 ⟨hS, hi, hB'⟩), List.length_append, pow_add]
      · rw [wt_false hi, wt_false fun q => hi (indep_append.1 q).2.1, mul_zero]
    · rintro B _ ⟨b, hb, hbc⟩
      refine wt_false fun q => ?_
      have := compat_iff.2 fun s hs => (indep_append.1 q).2.2 s hs b hb
      rw [hbc] at this; cases this
  · rw [ite_eq_right hS, ssum_congr (g := fun _ => 0), ssum_zero]
    exact fun B _ => wt_false fun q => hS (indep_append.1 q).1

/-- **Deletion of a vertex**: `I(vs) = I(vs \ {v}) + lam * I(vs \ N[v])`. -/
theorem indepPoly_cons (v : Fin n) (R : List (Fin n)) :
    indepPoly G (v :: R) lam = indepPoly G R lam + lam * indepPoly G (resid G [v] R) lam := by
  have h := indepPoly_append (G := G) (lam := lam) [v] R
  rw [List.singleton_append] at h
  rw [h]
  simp only [ssum, psi, ite_eq_left indep_nil, ite_eq_left (indep_single v), resid_nil]
  show 1 * _ + 1 * lam * _ = _
  rw [one_mul, one_mul]

/-- The part of `F(v ∪ W)` in which `v` is chosen. -/
def presentPart (G : SimpleGraph n) (cap : Fin n → Nat) (lam : K) (v : Fin n)
    (W : List (Fin n)) : K := ssum W fun A => wt (admiss G cap) lam (v :: A)

/-- **Deletion of a vertex**: `F(vs) = F(vs \ {v}) + F_+(vs, v)`. -/
theorem admissPoly_cons (v : Fin n) (W : List (Fin n)) :
    admissPoly G cap (v :: W) lam = admissPoly G cap W lam + presentPart G cap lam v W := by
  rw [admissPoly_eq, admissPoly_eq]; rfl

/-- **Deletion bound**: `F_+(vs, v) ≤ lam * F(vs \ {v})`. -/
theorem presentPart_le (hl : 0 ≤ lam) (v : Fin n) (W : List (Fin n)) :
    presentPart G cap lam v W ≤ lam * admissPoly G cap W lam := by
  rw [admissPoly_eq, ← ssum_mul]
  refine ssum_le fun A _ => ?_
  by_cases h : admiss G cap (v :: A) = true
  · rw [wt_true h, wt_true (admiss_mono (List.sublist_cons_self v A) h)]
    show lam ^ A.length * lam ≤ _
    rw [mul_comm]; exact le_rfl
  · rw [wt_false h]; exact mul_nn hl (wt_nonneg _ hl A)

/-- The part of `F_+` in which exactly `S` is chosen from the neighbourhood. -/
def phi (G : SimpleGraph n) (cap : Fin n → Nat) (lam : K) (v : Fin n) (R S : List (Fin n)) : K :=
  ssum R fun B => wt (admiss G cap) lam (v :: (S ++ B))

/-- **Exact neighbourhood partition** of the present branch. -/
theorem presentPart_append (v : Fin n) (N R : List (Fin n)) :
    presentPart G cap lam v (N ++ R) = ssum N (phi G cap lam v R) := ssum_append N R _

theorem card_le_cap {v : Fin n} {S B : List (Fin n)} (hS : ∀ s, s ∈ S → G.adj v s = true)
    (h : admiss G cap (v :: (S ++ B)) = true) : S.length ≤ cap v := by
  have h1 := admiss_iff.1 h v List.mem_cons_self
  rw [degIn_cons, degIn_append, degIn_full hS] at h1
  omega

theorem light_isolated {v : Fin n} {S B : List (Fin n)} (hS : ∀ s, s ∈ S → G.adj v s = true)
    (h : admiss G cap (v :: (S ++ B)) = true) {s w : Fin n} (hs : s ∈ S) (hc : cap s = 1)
    (hw : w ∈ S ++ B) : G.adj s w = false := by
  cases e : G.adj s w with
  | false => rfl
  | true =>
    have h1 := admiss_iff.1 h s (List.mem_cons_of_mem v (List.mem_append_left B hs))
    have h2 := degIn_pos hw e
    rw [degIn_cons, G.symm, hS s hs, ite_eq_left rfl] at h1
    omega

/-- Forbidden choices of neighbours contribute nothing. -/
theorem phi_zero {v : Fin n} {R S : List (Fin n)} (hS : ∀ s, s ∈ S → G.adj v s = true)
    (h : cap v < S.length ∨ ∃ s s', s ∈ S ∧ s' ∈ S ∧ cap s = 1 ∧ G.adj s s' = true) :
    phi G cap lam v R S = 0 := by
  rw [phi, ssum_congr (g := fun _ => 0), ssum_zero]
  intro B _
  refine wt_false fun q => ?_
  rcases h with h | ⟨s, s', hs, hs', hc, ha⟩
  · exact absurd (card_le_cap hS q) (Nat.not_le_of_lt h)
  · rw [light_isolated hS q hs hc (List.mem_append_left B hs')] at ha; cases ha

/-- A chosen set `S` with light part containing `T` costs at most `F` of `R` without `N(T)`. -/
theorem phi_le (hl : 0 ≤ lam) {v : Fin n} {R S T : List (Fin n)}
    (hS : ∀ s, s ∈ S → G.adj v s = true) (hT : ∀ s, s ∈ T → s ∈ S ∧ cap s = 1) :
    phi G cap lam v R S ≤ lam ^ (S.length + 1) * admissPoly G cap (resid G T R) lam := by
  rw [phi, ssum_filter (compat G T), admissPoly_eq, ← ssum_mul]
  · refine ssum_le fun B _ => ?_
    by_cases h : admiss G cap (v :: (S ++ B)) = true
    · have hB : admiss G cap B = true :=
        admiss_mono ((List.sublist_append_right S B).cons v) h
      rw [wt_true h, wt_true hB, List.length_cons, List.length_append, ← pow_add,
        show S.length + B.length + 1 = S.length + 1 + B.length by omega]
      exact le_rfl
    · rw [wt_false h]; exact mul_nn (pow_nonneg hl _) (wt_nonneg _ hl B)
  · rintro B _ ⟨b, hb, hbc⟩
    refine wt_false fun q => ?_
    have : compat G T b = true := compat_iff.2 fun s hs =>
      light_isolated hS q (hT s hs).1 (hT s hs).2 (List.mem_append_right S hb)
    rw [hbc] at this; cases this

/-! ### Products over components -/

theorem admissPoly_component {M R : List (Fin n)}
    (h : ∀ m, m ∈ M → ∀ b, b ∈ R → G.adj m b = false) :
    admissPoly G cap (M ++ R) lam = admissPoly G cap M lam * admissPoly G cap R lam := by
  rw [admissPoly_eq, ssum_append, admissPoly_eq M, mul_comm, ← ssum_mul]
  refine ssum_congr fun S hS => ?_
  rw [mul_comm, admissPoly_eq, ← ssum_mul]
  refine ssum_congr fun B hB => ?_
  have key : admiss G cap (S ++ B) = true ↔ admiss G cap S = true ∧ admiss G cap B = true := by
    constructor
    · exact fun q => ⟨admiss_mono (List.sublist_append_left S B) q,
        admiss_mono (List.sublist_append_right S B) q⟩
    · rintro ⟨h1, h2⟩
      refine admiss_iff.2 fun w hw => ?_
      rw [degIn_append]
      rcases List.mem_append.1 hw with hw | hw
      · rw [degIn_none fun b hb => h w (hS.subset hw) b (hB.subset hb), Nat.add_zero]
        exact admiss_iff.1 h1 w hw
      · rw [degIn_none (A := S) fun s hs => by
          rw [G.symm]; exact h s (hS.subset hs) w (hB.subset hw), Nat.zero_add]
        exact admiss_iff.1 h2 w hw
  by_cases h1 : admiss G cap S = true
  · by_cases h2 : admiss G cap B = true
    · rw [wt_true h1, wt_true h2, wt_true (key.2 ⟨h1, h2⟩), List.length_append, pow_add]
    · rw [wt_false h2, wt_false fun q => h2 (key.1 q).2, mul_zero]
  · rw [wt_false h1, wt_false fun q => h1 (key.1 q).1, zero_mul]

theorem indepPoly_component {M R : List (Fin n)}
    (h : ∀ m, m ∈ M → ∀ b, b ∈ R → G.adj m b = false) :
    indepPoly G (M ++ R) lam = indepPoly G M lam * indepPoly G R lam := by
  rw [indepPoly_append, indepPoly_eq M, mul_comm, ← ssum_mul]
  refine ssum_congr fun S hS => ?_
  unfold psi wt
  rw [resid_eq_self fun s hs => h s (hS.subset hs)]
  split
  · exact mul_comm _ _
  · exact (mul_zero _).symm

/-! ### Restoration -/

theorem indepPoly_cons_le (hl : 0 ≤ lam) (v : Fin n) (R : List (Fin n)) :
    indepPoly G (v :: R) lam ≤ (1 + lam) * indepPoly G R lam := by
  rw [indepPoly_cons]
  exact le_cert (mul_le_left hl (indepPoly_mono (G := G) hl (resid_sublist (G := G) [v] R)))
    (by ring_in [lam, indepPoly G R lam, indepPoly G (resid G [v] R) lam])

theorem one_add_nonneg (hl : 0 ≤ lam) : 0 ≤ 1 + lam := add_nn zero_le_one hl
theorem one_le_one_add (hl : 0 ≤ lam) : 1 ≤ 1 + lam := le_cert hl (by ring_in [lam])

theorem indepPoly_append_le (hl : 0 ≤ lam) (M R : List (Fin n)) :
    indepPoly G (M ++ R) lam ≤ (1 + lam) ^ M.length * indepPoly G R lam := by
  induction M with
  | nil => exact le_of_eq (one_mul _).symm
  | cons a M ih =>
    refine le_tr (indepPoly_cons_le hl a (M ++ R))
      (le_cert (mul_le_left (one_add_nonneg hl) ih) ?_)
    rw [List.length_cons, pow_succ]
    generalize (1 + lam) ^ M.length = X
    ring_in [lam, X, indepPoly G R lam, indepPoly G (M ++ R) lam]

/-- Removing the neighbours of `w` costs at most `1 + lam` for each of them. -/
theorem indepPoly_le_resid (hl : 0 ≤ lam) (w : Fin n) (X : List (Fin n)) {d : Nat}
    (hd : degIn G X w ≤ d) :
    indepPoly G X lam ≤ (1 + lam) ^ d * indepPoly G (resid G [w] X) lam := by
  have e : resid G [w] X = X.filter (fun b => !G.adj w b) :=
    List.filter_congr fun b _ => compat_one w b
  rw [e, ← indepPoly_perm (List.filter_append_perm (fun b => G.adj w b) X)]
  refine le_tr (indepPoly_append_le hl _ _) (mul_le_right (indepPoly_nonneg hl _) ?_)
  rw [← List.countP_eq_length_filter]
  exact pow_mono (one_le_one_add hl) hd

/-- **Negative-cap restoration**, cleared of denominators. -/
theorem restoration (hl : 0 ≤ lam) (v : Fin n) (X : List (Fin n)) {d : Nat}
    (hd : degIn G X v ≤ d) :
    ((1 + lam) ^ d + lam) * indepPoly G X lam ≤ (1 + lam) ^ d * indepPoly G (v :: X) lam := by
  rw [indepPoly_cons]
  refine le_cert (mul_le_left hl (indepPoly_le_resid (G := G) hl v X hd)) ?_
  generalize (1 + lam) ^ d = D
  ring_in [lam, D, indepPoly G X lam, indepPoly G (resid G [v] X) lam]

/-- **Exterior-neighbour ratio**: `J_u / I_1 ≤ (1 + lam / (1 + lam) ^ d)⁻¹`, cleared. -/
theorem exterior_ratio (hl : 0 ≤ lam) {u w : Fin n} {X : List (Fin n)} (hw : w ∈ X)
    (ha : G.adj u w = true) {d : Nat} (hd : degIn G X w ≤ d) :
    ((1 + lam) ^ d + lam) * indepPoly G (resid G [u] X) lam ≤ (1 + lam) ^ d * indepPoly G X lam := by
  obtain ⟨X', hX⟩ := exists_perm_cons hw
  have h1 : indepPoly G (resid G [u] X) lam ≤ indepPoly G X' lam := by
    rw [resid, indepPoly_perm (hX.filter _), List.filter_cons_of_neg]
    · exact indepPoly_mono hl List.filter_sublist
    · rw [compat_one, ha]; exact Bool.false_ne_true
  have h2 : degIn G X' w ≤ d := by
    rw [degIn_perm hX, degIn_cons] at hd; omega
  rw [indepPoly_perm hX]
  exact le_tr (mul_le_left (add_nn (pow_nonneg (one_add_nonneg hl) d) hl) h1)
    (restoration hl w X' h2)

/-- **Cap-zero conditioning**, one vertex at a time: a chosen vertex of cap zero has no
chosen neighbour. -/
theorem cap_zero_conditioning (hl : 0 ≤ lam) {v : Fin n} (hv : cap v = 0) (W : List (Fin n)) :
    admissPoly G cap (v :: W) lam
      ≤ admissPoly G cap W lam + lam * admissPoly G cap (resid G [v] W) lam := by
  rw [admissPoly_cons]
  refine add_le_add le_rfl ?_
  rw [presentPart, ssum_filter (compat G [v]), admissPoly_eq, ← ssum_mul]
  · refine ssum_le fun A _ => ?_
    by_cases h : admiss G cap (v :: A) = true
    · rw [wt_true h, wt_true (admiss_mono (List.sublist_cons_self v A) h)]
      show lam ^ A.length * lam ≤ _
      rw [mul_comm]; exact le_rfl
    · rw [wt_false h]; exact mul_nn hl (wt_nonneg _ hl A)
  · rintro A _ ⟨b, hb, hbc⟩
    refine wt_false fun q => ?_
    have h1 := admiss_iff.1 q v List.mem_cons_self
    have h2 : G.adj v b = true := by
      rw [compat_one] at hbc
      cases e : G.adj v b with
      | true => rfl
      | false => rw [e] at hbc; cases hbc
    have h3 := degIn_pos hb h2
    rw [degIn_cons] at h1
    omega

end Partition

end Taletskii
