import QldpcHook.Base.TwoBlock

/-!
# The exact depth of universally liftable two-block schedules

A label schedule that is collision-free and commutes for every group exists in depth `D` exactly when
`m + n + (m n mod 2) ≤ D`.
-/

namespace QldpcHolonomy

open FinGrp

/-! ## A counting identity for degree-optimal schedules -/

/-- How many of the times `f 0, …, f (m-1)` equal `i`. -/
def occ {m : Nat} (f : Fin m → Nat) (i : Nat) : Nat := sum (fins m) fun s => ind (decide (f s = i))

theorem occ_total {m : Nat} (f : Fin m → Nat) (D : Nat) (h : ∀ s, f s < D) :
    sum (List.range D) (occ f) = m := by
  have e := sum_by_value (fins m) (fun _ => true) f D (fun s _ _ => h s)
  rw [show (fun _ : Fin m => ind true) = fun _ => 1 from rfl, sum_const, Nat.mul_one, length_fins] at e
  exact e.symm

/-- If two families of times are injective, disjoint, and together have `D` members below `D`, then
every time below `D` is used exactly once. -/
theorem occ_full {m n D : Nat} (f : Fin m → Nat) (g : Fin n → Nat) (hD : m + n = D)
    (hf : ∀ s, f s < D) (hg : ∀ t, g t < D) (if' : ∀ s s', f s = f s' → s = s')
    (ig : ∀ t t', g t = g t' → t = t') (hfg : ∀ s t, f s ≠ g t) {i : Nat} (hi : i < D) :
    occ f i + occ g i = 1 := by
  refine eq_one_of_sum_full (f := fun i => occ f i + occ g i) D (fun i _ => ?_) ?_ i hi
  · have h1 : occ f i ≤ 1 := sum_ind_le_one (nodup_fins m) _ fun a b _ _ h h' =>
      if' a b ((of_decide_eq_true h).trans (of_decide_eq_true h').symm)
    have h2 : occ g i ≤ 1 := sum_ind_le_one (nodup_fins n) _ fun a b _ _ h h' =>
      ig a b ((of_decide_eq_true h).trans (of_decide_eq_true h').symm)
    rcases Nat.eq_zero_or_pos (occ f i) with h | h
    · show occ f i + occ g i ≤ 1
      rw [h, Nat.zero_add]; exact h2
    · rcases Nat.eq_zero_or_pos (occ g i) with h' | h'
      · show occ f i + occ g i ≤ 1
        rw [h']; exact h1
      · obtain ⟨s, _, hs⟩ := exists_of_sum_pos h
        obtain ⟨t, _, ht⟩ := exists_of_sum_pos h'
        refine absurd ?_ (hfg s t)
        have pos : ∀ {p : Prop} [Decidable p], 0 < ind (decide p) → p := fun {p} _ h =>
          Decidable.byContradiction fun hp => by
            rw [decide_eq_false hp] at h; exact absurd h (Nat.lt_irrefl 0)
        exact (pos hs).trans (pos ht).symm
  · rw [sum_add, occ_total f D hf, occ_total g D hg, hD]

/-- Counting ordered pairs of times through their occupation numbers. -/
theorem count_lt {m n : Nat} (D : Nat) (f : Fin m → Nat) (g : Fin n → Nat) (hf : ∀ s, f s < D)
    (hg : ∀ t, g t < D) :
    (sum (fins m) fun s => sum (fins n) fun t => ind (decide (f s < g t))) =
      sum (List.range D) fun i => sum (List.range D) fun j => occ f i * occ g j * ind (decide (i < j)) := by
  have e1 : ∀ s t, ind (decide (f s < g t)) = sum (List.range D) fun i => sum (List.range D) fun j =>
      ind (decide (f s = i)) * ind (decide (g t = j)) * ind (decide (i < j)) := by
    intro s t
    rw [sum_single (nodup_range D) (List.mem_range.mpr (hf s))]
    · rw [sum_single (nodup_range D) (List.mem_range.mpr (hg t)), decide_eq_true (rfl : f s = f s),
        decide_eq_true (rfl : g t = g t)]
      · exact (Nat.one_mul _).symm
      · intro j _ hj
        rw [show decide (g t = j) = false from decide_eq_false fun h => hj h.symm]
        show _ * 0 * _ = 0
        rw [Nat.mul_zero, Nat.zero_mul]
    · intro i _ hi
      refine sum_eq_zero fun j _ => ?_
      rw [show decide (f s = i) = false from decide_eq_false fun h => hi h.symm]
      show 0 * _ * _ = 0
      rw [Nat.zero_mul, Nat.zero_mul]
  rw [sum_ext fun s => sum_ext fun t => e1 s t]
  rw [sum_ext fun s => sum_comm (fins n) (List.range D) _, sum_comm]
  refine sum_ext fun i => ?_
  rw [sum_ext fun s => sum_comm (fins n) (List.range D) _, sum_comm]
  refine sum_ext fun j => ?_
  unfold occ
  rw [← sum_mul, ← sum_mul]
  refine sum_ext fun s => ?_
  rw [sum_mul, mul_sum]

/-- **Counting identity.**  Suppose `p ∪ c`, `p ∪ p'` and `c' ∪ c` each fill the rounds
`0, …, m+n-1`.  Then the pairs with `p < c` and the pairs with `p' < c'` number `m n` in total. -/
theorem full_count {m n : Nat} (p c' : Fin m → Nat) (c p' : Fin n → Nat)
    (h1 : ∀ i, i < m + n → occ p i + occ c i = 1) (h2 : ∀ i, i < m + n → occ p i + occ p' i = 1)
    (h3 : ∀ i, i < m + n → occ c' i + occ c i = 1) (bp : ∀ s, p s < m + n) (bc : ∀ t, c t < m + n)
    (bp' : ∀ t, p' t < m + n) (bc' : ∀ s, c' s < m + n) :
    (sum (fins m) fun s => sum (fins n) fun t => ind (decide (p s < c t))) +
      (sum (fins n) fun t => sum (fins m) fun s => ind (decide (p' t < c' s))) = m * n := by
  rw [count_lt (m + n) p c bp bc, count_lt (m + n) p' c' bp' bc']
  rw [sum_comm (List.range (m + n)) (List.range (m + n)) (fun i j => occ p' i * occ c' j * _), ← sum_add]
  have e : ∀ i, i ∈ List.range (m + n) →
      (sum (List.range (m + n)) fun j => occ p i * occ c j * ind (decide (i < j))) +
      (sum (List.range (m + n)) fun j => occ p' j * occ c' i * ind (decide (j < i))) = occ p i * n := by
    intro i hi
    have hi := List.mem_range.mp hi
    rw [← sum_add]
    refine Eq.trans ?_ (congrArg (occ p i * ·) (occ_total c (m + n) bc))
    show _ = occ p i * sum (List.range (m + n)) (occ c)
    rw [← mul_sum]
    refine sum_congr fun j hj => ?_
    have hj := List.mem_range.mp hj
    have a1 : occ c' i = occ p i := Nat.add_right_cancel ((h3 i hi).trans (h1 i hi).symm)
    have a2 : occ p' j = occ c j := Nat.add_left_cancel ((h2 j hj).trans (h1 j hj).symm)
    rw [a1, a2, Nat.mul_comm (occ c j) (occ p i), ← Nat.mul_add]
    rcases Nat.lt_trichotomy i j with h | h | h
    · rw [decide_eq_true h, decide_eq_false (Nat.lt_asymm h)]; exact Nat.mul_one _
    · subst h
      have h0 : occ p i * occ c i = 0 := by
        have := h1 i hi
        match hx : occ p i, hy : occ c i with
        | 0, _ => exact Nat.zero_mul _
        | _ + 1, 0 => rfl
        | a + 1, b + 1 => rw [hx, hy] at this; exact absurd this (by
            intro h
            have : a + 1 + b = 0 := Nat.succ.inj h
            rw [Nat.add_right_comm] at this
            exact Nat.succ_ne_zero _ this)
      rw [h0, Nat.zero_mul]
    · rw [decide_eq_false (Nat.lt_asymm h), decide_eq_true h]; exact Nat.mul_one _
  rw [sum_congr e, sum_mul, occ_total p (m + n) bp]

/-! ## Collision-free label schedules -/

section
variable {m n : Nat}

/-- Collision-freedom, stated on labels: the gates at each check and at each data qubit have
different rounds. -/
structure LabProper (τ : Lab m n → Nat) : Prop where
  xl : ∀ s s', τ (.xl s) = τ (.xl s') → s = s'
  xr : ∀ t t', τ (.xr t) = τ (.xr t') → t = t'
  zl : ∀ t t', τ (.zl t) = τ (.zl t') → t = t'
  zr : ∀ s s', τ (.zr s) = τ (.zr s') → s = s'
  checkX : ∀ s t, τ (.xl s) ≠ τ (.xr t)
  checkZ : ∀ s t, τ (.zr s) ≠ τ (.zl t)
  qubitL : ∀ s t, τ (.xl s) ≠ τ (.zl t)
  qubitR : ∀ s t, τ (.zr s) ≠ τ (.xr t)

variable {G : Type} [FinGrp G] [DecidableEq G]

/-- The label condition is the collision condition on every two-block code. -/
theorem twoBlock_proper_iff (a : Fin m → G) (b : Fin n → G) (τ : Lab m n → Nat) :
    (twoBlock a b).Proper (pull G τ) ↔ LabProper τ := by
  constructor
  · intro h
    have chk : ∀ e f : Lab m n, e ≠ f → (twoBlock a b).kind (e, one) = (twoBlock a b).kind (f, one) →
        τ e ≠ τ f := fun e f hne hk =>
      h (e, one) (f, one) (fun he => hne (Prod.mk.inj he).1) (Or.inl ⟨hk, rfl⟩)
    have inj : ∀ e f : Lab m n, (twoBlock a b).kind (e, one) = (twoBlock a b).kind (f, one) →
        τ e = τ f → e = f := fun e f hk ht => Decidable.byContradiction fun hne => chk e f hne hk ht
    refine ⟨fun s s' ht => Lab.xl.inj (inj _ _ rfl ht), fun t t' ht => Lab.xr.inj (inj _ _ rfl ht),
      fun t t' ht => Lab.zl.inj (inj _ _ rfl ht), fun s s' ht => Lab.zr.inj (inj _ _ rfl ht),
      fun s t => chk _ _ (fun h => by cases h) rfl, fun s t => chk _ _ (fun h => by cases h) rfl,
      fun s t => ?_, fun s t => ?_⟩
    · refine h (.xl s, one) (.zl t, a s * b t) (fun he => by cases (Prod.mk.inj he).1)
        (Or.inr (Prod.ext rfl ?_))
      show a s * one = a s * b t * (b t)⁻¹ᵍ
      rw [mul_one', mul_inv_cancel_right]
    · refine h (.zr s, a s * b t) (.xr t, one) (fun he => by cases (Prod.mk.inj he).1)
        (Or.inr (Prod.ext rfl ?_))
      show (a s)⁻¹ᵍ * (a s * b t) = one * b t
      rw [one_mul', inv_mul_cancel]
  · rintro h ⟨e, g⟩ ⟨f, k⟩ hne ht
    have hq : ∀ {x : Bool} {y z : G}, ((x, y) : Bool × G) = (x, z) → y = z := fun h => (Prod.mk.inj h).2
    rcases ht with ⟨hk, hc⟩ | ht
    · have hc : g = k := hc
      subst hc
      have hne : e ≠ f := fun he => hne (Prod.ext he rfl)
      show τ e ≠ τ f
      cases e <;> cases f <;> first
        | exact absurd (show true = false from hk) (by decide)
        | exact absurd (show false = true from hk) (by decide)
        | exact fun ht => hne (congrArg _ (h.xl _ _ ht))
        | exact fun ht => hne (congrArg _ (h.xr _ _ ht))
        | exact fun ht => hne (congrArg _ (h.zl _ _ ht))
        | exact fun ht => hne (congrArg _ (h.zr _ _ ht))
        | exact h.checkX _ _
        | exact (h.checkX _ _).symm
        | exact h.checkZ _ _
        | exact (h.checkZ _ _).symm
    · show τ e ≠ τ f
      cases e <;> cases f <;> first
        | exact absurd (show true = false from congrArg Prod.fst ht) (by decide)
        | exact absurd (show false = true from congrArg Prod.fst ht) (by decide)
        | exact h.qubitL _ _
        | exact (h.qubitL _ _).symm
        | exact h.qubitR _ _
        | exact (h.qubitR _ _).symm
        | exact fun hτ => hne (by have := h.xl _ _ hτ; subst this; exact Prod.ext rfl (mul_left_cancel (hq ht)))
        | exact fun hτ => hne (by have := h.xr _ _ hτ; subst this; exact Prod.ext rfl (mul_right_cancel (hq ht)))
        | exact fun hτ => hne (by have := h.zl _ _ hτ; subst this; exact Prod.ext rfl (mul_right_cancel (hq ht)))
        | exact fun hτ => hne (by have := h.zr _ _ hτ; subst this; exact Prod.ext rfl (mul_left_cancel (hq ht)))

/-! ## Lower bound -/

theorem labProper_count {τ : Lab m n → Nat} (h : LabProper τ) (hD : Depth τ (m + n)) :
    (sum (fins m) fun s => sum (fins n) fun t => ind (decide (τ (.xl s) < τ (.zl t)))) +
      (sum (fins n) fun t => sum (fins m) fun s => ind (decide (τ (.xr t) < τ (.zr s)))) = m * n :=
  full_count (fun s => τ (.xl s)) (fun s => τ (.zr s)) (fun t => τ (.zl t)) (fun t => τ (.xr t))
    (fun _ hi => occ_full _ _ rfl (fun _ => hD _) (fun _ => hD _) h.xl h.zl h.qubitL hi)
    (fun _ hi => occ_full _ _ rfl (fun _ => hD _) (fun _ => hD _) h.xl h.xr h.checkX hi)
    (fun _ hi => occ_full _ _ rfl (fun _ => hD _) (fun _ => hD _) h.zr h.zl h.checkZ hi)
    (fun _ => hD _) (fun _ => hD _) (fun _ => hD _) (fun _ => hD _)

/-- When `m` and `n` are odd, no label schedule of depth `m + n` commutes on any two-block code over any
finite group.  (This is the translation-invariant case of arXiv:2509.26494, Section S3.) -/
theorem no_degree_optimal_odd {τ : Lab m n → Nat} (h : LabProper τ) (hD : Depth τ (m + n))
    (hodd : m * n % 2 = 1) (a : Fin m → G) (b : Fin n → G) :
    ¬ (twoBlock a b).Commutes (pull G τ) := by
  intro hc
  have e : sum FinGrp.elems (fun h => (twoBlock a b).xFirst (pull G τ) one h) = m * n := by
    rw [← labProper_count h hD, sum_comm (fins n) (fins m), ← sum_add,
      sum_ext fun h => twoBlock_xFirst a b τ one h, sum_comm]
    refine sum_ext fun s => ?_
    rw [sum_comm, ← sum_add]
    refine sum_ext fun t => ?_
    rw [sum_single FinGrp.nodup (FinGrp.complete (a s * one * b t)), decide_eq_true rfl, Bool.true_and,
      Bool.true_and]
    intro k _ hk
    rw [decide_eq_false fun h => hk h.symm]; rfl
  have := sum_even (l := FinGrp.elems (G := G)) fun k _ => hc one k
  rw [e, hodd] at this
  exact absurd this (by decide)

theorem labProper_depth {τ : Lab m n → Nat} (h : LabProper τ) {D : Nat} (hD : Depth τ D) : m + n ≤ D := by
  have e1 := occ_total (fun s => τ (.xl s)) D fun _ => hD _
  have e2 := occ_total (fun t => τ (.xr t)) D fun _ => hD _
  refine Nat.le_trans (Nat.le_of_eq ((congr (congrArg (· + ·) e1) e2).symm.trans (sum_add _ _ _).symm)) ?_
  refine Nat.le_trans (sum_le (g := fun _ => 1) fun i _ => ?_)
    (Nat.le_of_eq ((sum_const _ 1).trans (by rw [Nat.mul_one, List.length_range])))
  have h1 : occ (fun s => τ (.xl s)) i ≤ 1 := sum_ind_le_one (nodup_fins m) _ fun a b _ _ p q =>
    h.xl a b ((of_decide_eq_true p).trans (of_decide_eq_true q).symm)
  have h2 : occ (fun t => τ (.xr t)) i ≤ 1 := sum_ind_le_one (nodup_fins n) _ fun a b _ _ p q =>
    h.xr a b ((of_decide_eq_true p).trans (of_decide_eq_true q).symm)
  rcases Nat.eq_zero_or_pos (occ (fun s => τ (.xl s)) i) with p | p
  · rw [p, Nat.zero_add]; exact h2
  · rcases Nat.eq_zero_or_pos (occ (fun t => τ (.xr t)) i) with q | q
    · rw [q]; exact h1
    · obtain ⟨s, _, hs⟩ := exists_of_sum_pos p
      obtain ⟨t, _, ht⟩ := exists_of_sum_pos q
      by_cases h3 : τ (.xl s) = i
      · by_cases h4 : τ (.xr t) = i
        · exact absurd (h3.trans h4.symm) (h.checkX s t)
        · rw [decide_eq_false h4] at ht; exact absurd ht (Nat.lt_irrefl 0)
      · rw [decide_eq_false h3] at hs; exact absurd hs (Nat.lt_irrefl 0)

/-! ## Upper bound: the sandwich schedule -/

/-- The gates of `a` fill the middle rounds; the gates of `b` are split into an early and a late half,
with the halves exchanged between the X and Z checks.  (Construction of arXiv:2608.19917.) -/
def sandwich (m n k : Nat) : Lab m n → Nat
  | .xl s => k + s.val
  | .zr s => k + s.val
  | .zl t => if t.val < k then t.val else m + t.val
  | .xr t => if t.val < k then m + k + t.val else t.val - k

theorem sandwich_early {m n k : Nat} {t : Fin n} (h : t.val < k) :
    sandwich m n k (.zl t) = t.val ∧ sandwich m n k (.xr t) = m + k + t.val :=
  ⟨ite_eq_left h, ite_eq_left h⟩

theorem sandwich_late {m n k : Nat} {t : Fin n} (h : ¬ t.val < k) :
    ∃ r, t.val = k + r ∧ sandwich m n k (.zl t) = m + (k + r) ∧ sandwich m n k (.xr t) = r := by
  obtain ⟨r, hr⟩ := Nat.le.dest (Nat.le_of_not_lt h)
  refine ⟨r, hr.symm, (ite_eq_right h).trans (by rw [hr]), (ite_eq_right h).trans ?_⟩
  rw [← hr, Nat.add_sub_cancel_left]

theorem sandwich_paired {m n k : Nat} (hk : n ≤ 2 * k) : Paired (sandwich m n k) := by
  intro s t
  show k + s.val < sandwich m n k (.zl t) ↔ sandwich m n k (.xr t) < k + s.val
  by_cases h : t.val < k
  · rw [(sandwich_early h).1, (sandwich_early h).2]
    exact ⟨fun h' => absurd (Nat.lt_irrefl 0 (by lin [h, h'])) id,
      fun h' => absurd (Nat.lt_irrefl 0 (by lin [h', s.isLt])) id⟩
  · obtain ⟨r, hr, e1, e2⟩ := sandwich_late (m := m) h
    have ht := t.isLt
    rw [hr] at ht
    rw [e1, e2]
    exact ⟨fun _ => by lin [ht, hk], fun _ => by lin [s.isLt]⟩

theorem sandwich_depth {m n k : Nat} (hk : n ≤ 2 * k) : Depth (sandwich m n k) (m + 2 * k) := by
  have hb : ∀ t : Fin n, sandwich m n k (.zl t) < m + 2 * k ∧ sandwich m n k (.xr t) < m + 2 * k := by
    intro t
    by_cases h : t.val < k
    · rw [(sandwich_early h).1, (sandwich_early h).2]
      exact ⟨by lin [h], by lin [h]⟩
    · obtain ⟨r, hr, e1, e2⟩ := sandwich_late (m := m) h
      have ht := t.isLt
      rw [hr] at ht
      rw [e1, e2]
      exact ⟨by lin [ht, hk], by lin [ht, hk]⟩
  intro e
  cases e with
  | xl s => show k + s.val < _; lin [s.isLt]
  | zr s => show k + s.val < _; lin [s.isLt]
  | zl t => exact (hb t).1
  | xr t => exact (hb t).2

theorem sandwich_proper {m n k : Nat} (hk : n ≤ 2 * k) : LabProper (sandwich m n k) := by
  have mid : ∀ (s : Fin m) (t : Fin n), k + s.val ≠ sandwich m n k (.zl t) ∧
      k + s.val ≠ sandwich m n k (.xr t) := by
    intro s t
    by_cases h : t.val < k
    · rw [(sandwich_early h).1, (sandwich_early h).2]
      exact ⟨fun e => by have e := Nat.le_of_eq e; exact Nat.lt_irrefl 0 (by lin [e, h]),
        fun e => by have e := Nat.le_of_eq e.symm; exact Nat.lt_irrefl 0 (by lin [e, s.isLt])⟩
    · obtain ⟨r, hr, e1, e2⟩ := sandwich_late (m := m) h
      have ht := t.isLt
      rw [hr] at ht
      rw [e1, e2]
      exact ⟨fun e => by have e := Nat.le_of_eq e.symm; exact Nat.lt_irrefl 0 (by lin [e, s.isLt]),
        fun e => by have e := Nat.le_of_eq e; exact Nat.lt_irrefl 0 (by lin [e, ht, hk])⟩
  have inj : ∀ t t' : Fin n, (sandwich m n k (.zl t) = sandwich m n k (.zl t') → t = t') ∧
      (sandwich m n k (.xr t) = sandwich m n k (.xr t') → t = t') := by
    intro t t'
    have ht := t.isLt
    have ht' := t'.isLt
    by_cases h : t.val < k
    · by_cases h' : t'.val < k
      · rw [(sandwich_early h).1, (sandwich_early h).2, (sandwich_early h').1, (sandwich_early h').2]
        exact ⟨fun e => Fin.ext e, fun e => Fin.ext (Nat.add_left_cancel e)⟩
      · obtain ⟨r, hr, e1, e2⟩ := sandwich_late (m := m) h'
        rw [hr] at ht'
        rw [(sandwich_early h).1, (sandwich_early h).2, e1, e2]
        exact ⟨fun e => by have e := Nat.le_of_eq e.symm; exact absurd (Nat.lt_irrefl 0 (by lin [e, h])) id,
          fun e => by have e := Nat.le_of_eq e; exact absurd (Nat.lt_irrefl 0 (by lin [e, ht', hk])) id⟩
    · obtain ⟨r, hr, e1, e2⟩ := sandwich_late (m := m) h
      rw [hr] at ht
      by_cases h' : t'.val < k
      · rw [(sandwich_early h').1, (sandwich_early h').2, e1, e2]
        exact ⟨fun e => by have e := Nat.le_of_eq e; exact absurd (Nat.lt_irrefl 0 (by lin [e, h'])) id,
          fun e => by have e := Nat.le_of_eq e.symm; exact absurd (Nat.lt_irrefl 0 (by lin [e, ht, hk])) id⟩
      · obtain ⟨r', hr', e1', e2'⟩ := sandwich_late (m := m) h'
        rw [e1, e2, e1', e2']
        exact ⟨fun e => Fin.ext (by rw [hr, hr']; exact Nat.add_left_cancel e),
          fun e => Fin.ext (by rw [hr, hr', e])⟩
  exact ⟨fun s s' e => Fin.ext (Nat.add_left_cancel e), fun t t' => (inj t t').2, fun t t' => (inj t t').1,
    fun s s' e => Fin.ext (Nat.add_left_cancel e), fun s t => (mid s t).2, fun s t => (mid s t).1,
    fun s t => (mid s t).1, fun s t => (mid s t).2⟩

/-- Exchanging the roles of `a` and `b`. -/
def swapLab : Lab m n → Lab n m
  | .xl s => .xr s
  | .xr t => .xl t
  | .zl t => .zr t
  | .zr s => .zl s

theorem swap_paired {τ : Lab n m → Nat} (h : Paired τ) : Paired fun e : Lab m n => τ (swapLab e) :=
  fun s t => (h t s).symm

theorem swap_proper {τ : Lab n m → Nat} (h : LabProper τ) : LabProper fun e : Lab m n => τ (swapLab e) :=
  ⟨h.xr, h.xl, h.zr, h.zl, fun s t => (h.checkX t s).symm, fun s t => (h.checkZ t s).symm,
    fun s t => (h.qubitR t s).symm, fun s t => (h.qubitL t s).symm⟩

theorem odd_of_not_even {n : Nat} (h : n % 2 = 1) : ∃ k, n + 1 = 2 * k := by
  refine ⟨n / 2 + 1, ?_⟩
  have := Nat.div_add_mod n 2
  rw [h] at this
  rw [Nat.mul_add, ← this]
  have e : (2 * (n / 2) + 1) / 2 = n / 2 := by rw [this]
  rw [e]

/-- **Exact universal depth.**  A collision-free label schedule of depth `D` that commutes on every
two-block code with `m` and `n` terms over every finite group exists if and only if
`m + n + (m n mod 2) ≤ D`. -/
theorem universal_depth (m n D : Nat) :
    (∃ τ : Lab m n → Nat, LabProper τ ∧ Depth τ D ∧ Paired τ) ↔ m + n + m * n % 2 ≤ D := by
  constructor
  · rintro ⟨τ, hp, hD, hq⟩
    have h0 := labProper_depth hp hD
    rcases mod_two_cases (m * n) with h | h
    · rw [h]; exact h0
    · rw [h]
      refine Nat.lt_of_le_of_ne h0 fun e => ?_
      subst e
      exact no_degree_optimal_odd (G := Cyc 0) hp hD h (fun _ => one) (fun _ => one)
        (paired_commutes hq _ _)
  · intro h
    rcases mod_two_cases n with hn | hn
    · have e : 2 * (n / 2) = n := by have := Nat.div_add_mod n 2; rw [hn] at this; exact this
      have hk : n ≤ 2 * (n / 2) := Nat.le_of_eq e.symm
      refine ⟨sandwich m n (n / 2), sandwich_proper hk, fun l => ?_, sandwich_paired hk⟩
      refine Nat.lt_of_lt_of_le (sandwich_depth hk l) (Nat.le_trans ?_ h)
      rw [e]; exact Nat.le_add_right _ _
    · rcases mod_two_cases m with hm | hm
      · have e : 2 * (m / 2) = m := by have := Nat.div_add_mod m 2; rw [hm] at this; exact this
        have hk : m ≤ 2 * (m / 2) := Nat.le_of_eq e.symm
        refine ⟨fun l => sandwich n m (m / 2) (swapLab l), swap_proper (sandwich_proper hk),
          fun l => ?_, swap_paired (sandwich_paired hk)⟩
        refine Nat.lt_of_lt_of_le (sandwich_depth hk (swapLab l)) (Nat.le_trans ?_ h)
        rw [e, Nat.add_comm n m]; exact Nat.le_add_right _ _
      · obtain ⟨k, e⟩ := odd_of_not_even hn
        have hk : n ≤ 2 * k := by rw [← e]; exact Nat.le_succ n
        refine ⟨sandwich m n k, sandwich_proper hk, fun l => ?_, sandwich_paired hk⟩
        refine Nat.lt_of_lt_of_le (sandwich_depth hk l) (Nat.le_trans ?_ h)
        rw [← e, Nat.mul_mod, hm, hn]
        exact Nat.le_refl _

end

/-! ## The published depth-seven cycle -/

/-- The seven-layer cycle of Bravyi et al., in rounds `0, …, 6`, for codes with three-term `a` and
`b`: X-left `(5,1,6)`, X-right `(3,2,4)`, Z-left `(2,3,4)`, Z-right `(0,5,1)`. -/
def bravyi : Lab 3 3 → Nat
  | .xl s => [5, 1, 6][s]
  | .xr t => [3, 2, 4][t]
  | .zl t => [2, 3, 4][t]
  | .zr s => [0, 5, 1][s]

/-- The published cycle is collision-free, has depth seven and is paired, so it commutes on every
two-block code with three-term `a` and `b` over every finite group. -/
theorem bravyi_universal : LabProper bravyi ∧ Depth bravyi 7 ∧ Paired bravyi ∧
    ∀ (G : Type) [FinGrp G] [DecidableEq G] (a b : Fin 3 → G),
      (twoBlock a b).Commutes (pull G bravyi) := by
  have hp : Paired bravyi := by unfold Paired; decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hp, fun G _ _ a b => paired_commutes hp a b⟩
  all_goals first
    | decide
    | (intro e; cases e <;> rename_i i <;> revert i <;> decide)

/-- Seven rounds are optimal among label schedules of three-term codes, for every single group. -/
theorem bravyi_optimal {G : Type} [FinGrp G] [DecidableEq G] (a b : Fin 3 → G) {τ : Lab 3 3 → Nat}
    {D : Nat} (h : LabProper τ) (hD : Depth τ D) (hc : (twoBlock a b).Commutes (pull G τ)) : 7 ≤ D := by
  refine Nat.lt_of_le_of_ne (labProper_depth h hD) fun e => ?_
  subst e
  exact no_degree_optimal_odd h hD (by decide) a b hc

end QldpcHolonomy
