import LubellMulticolour.Middle
/-!
# The last case: `k = n - 2`

Here the two heavy classes cannot both reach the maximum without damaging the full layers that the
other colours need. For `n ≥ 5`, `n ≠ 6`, the maximum drops to `k + 1 / C(n, 2)`. For `n = 6` it is
`4 + 2 / C(6, 3)`.
-/

namespace LubellMulticolour

open LubellRigidity LubellRigidity.Frac

variable {n k : Nat}

theorem tot_le_of_subset {F G : List (Sub n)} (hF : F.Nodup) (hG : G.Nodup)
    (h : ∀ X, X ∈ F → X ∈ G) : tot wt F ≤ tot wt G := by
  let p : Sub n → Bool := fun X => F.any fun Y => decide (X = Y)
  have hp : ∀ X, p X = true ↔ X ∈ F := fun X =>
    List.any_eq_true.trans ⟨fun ⟨_, h, e⟩ => (of_decide_eq_true e) ▸ h, fun h => ⟨X, h, decide_eq_true rfl⟩⟩
  rw [tot_split wt p G, tot_same hF (List.Pairwise.filter p hG) fun X =>
    ⟨fun hX => List.mem_filter.2 ⟨h X hX, (hp X).2 hX⟩, fun hX => (hp X).1 (List.mem_filter.1 hX).2⟩]
  exact Nat.le_add_right _ _

/-- Two different heavy classes carry `F_M` and `F_N` with complementary `M` and `N`. -/
theorem heavy_pair {c : Sub n → Fin k} {F : List (Sub n)} (hF : F.Nodup) (hc : LegalColouring c F)
    {a b : Fin k} (hab : a ≠ b) (ha : fact n < tot wt (cls c F a)) (hb : fact n < tot wt (cls c F b)) :
    ∃ M : Sub n, 2 ≤ card M ∧ card M + 2 ≤ n ∧ Same (cls c F a) (famM M) ∧
      Same (cls c F b) (famM (compl M)) := by
  obtain ⟨M, h1, h2, sM⟩ := rigidity (hc.good hF a) ha
  obtain ⟨N, _, _, sN⟩ := rigidity (hc.good hF b) hb
  refine ⟨M, h1, h2, sM, ?_⟩
  have e : N = compl M := funext fun y => by
    show N y = !M y
    cases hy : M y with
    | true =>
      cases hy' : N y with
      | false => rfl
      | true =>
        have m1 := (mem_cls.1 ((sM _).2 (mem_famM.2 (Or.inr (Or.inl ⟨y, hy, rfl⟩))))).2
        have m2 := (mem_cls.1 ((sN _).2 (mem_famM.2 (Or.inr (Or.inl ⟨y, hy', rfl⟩))))).2
        exact absurd (m1.trans m2.symm) hab
    | false =>
      cases hy' : N y with
      | true => rfl
      | false =>
        have m1 := (mem_cls.1 ((sM _).2 (mem_famM.2 (Or.inr (Or.inr ⟨y, hy, rfl⟩))))).2
        have m2 := (mem_cls.1 ((sN _).2 (mem_famM.2 (Or.inr (Or.inr ⟨y, hy', rfl⟩))))).2
        exact absurd (m1.trans m2.symm) hab
  exact e ▸ sN

/-- The situation with two heavy colours `a`, `b` and all other classes in the middle layers. -/
structure Two (c : Sub n → Fin k) (F : List (Sub n)) (a b : Fin k) (M : Sub n) : Prop where
  ne : a ≠ b
  two : 2 ≤ card M
  cotwo : card M + 2 ≤ n
  wa : tot wt (cls c F a) = fact n + wt M
  wb : tot wt (cls c F b) = fact n + wt M
  le : ∀ i, i ≠ a → i ≠ b → tot wt (cls c F i) ≤ fact n
  low : ∀ i, i ≠ a → i ≠ b → ∀ X, X ∈ cls c F i → 2 ≤ card X ∧ 2 ≤ card (compl X)
  out : ∀ i, i ≠ a → i ≠ b → M ∉ cls c F i ∧ compl M ∉ cls c F i

theorem cotwo_of {M : Sub n} (h : card M + 2 ≤ n) : 2 ≤ card (compl M) :=
  Nat.le_of_add_le_add_left (a := card M) (Nat.le_trans h (Nat.le_of_eq (card_compl M).symm))

theorem of_cotwo {X : Sub n} {t : Nat} (h : t ≤ card (compl X)) : card X + t ≤ n :=
  Nat.le_trans (Nat.add_le_add_left h _) (Nat.le_of_eq (card_compl X))

/-- Either the total is at most `k n! + 2 (n-2)!`, or two colours are heavy. -/
theorem two_or (hn : 4 ≤ n) {c : Sub n → Fin k} {F : List (Sub n)} (hF : F.Nodup)
    (hc : LegalColouring c F) :
    tot wt F ≤ k * fact n + excess n ∨ ∃ a b M, Two c F a b M := by
  let x : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  have light : ∀ i, i ≠ c (single x) → i ≠ c (cosingle x) → tot wt (cls c F i) ≤ fact n :=
    fun i h1 h2 => Nat.le_of_not_lt fun h => (heavy_meets (hc.good hF i) h x).elim
      (fun m => h1 (mem_cls.1 m).2) fun m => h2 (mem_cls.1 m).2
  have one : ∀ r : Fin k, (∀ i, i ≠ r → tot wt (cls c F i) ≤ fact n) →
      tot wt F ≤ k * fact n + excess n := fun r h => by
    have hp : tot (fun i => fact n + (decide (i = r)).toNat * excess n) (List.finRange k) =
        k * fact n + excess n := by
      rw [tot_add, tot_const, List.length_finRange,
        tot_point (fun _ => excess n) r (List.nodup_finRange k) (List.mem_finRange r)]
    rw [← tot_cls c F, ← hp]
    refine tot_le fun i _ => ?_
    by_cases e : i = r
    · rw [decide_eq_true e]
      exact Nat.le_trans (tot_le_max (hc.good hF i)) (Nat.le_of_eq (by
        show _ = _ + 1 * _; rw [Nat.one_mul]))
    · exact Nat.le_trans (h i e) (Nat.le_add_right _ _)
  by_cases hab : c (single x) = c (cosingle x)
  · exact Or.inl (one (c (single x)) fun i hi => light i hi (hab ▸ hi))
  by_cases ha : fact n < tot wt (cls c F (c (single x)))
  · by_cases hb : fact n < tot wt (cls c F (c (cosingle x)))
    · refine Or.inr ⟨c (single x), c (cosingle x), ?_⟩
      obtain ⟨M, h1, h2, sM, sN⟩ := heavy_pair hF hc hab ha hb
      have h1' := cotwo_of h2
      have h2' : card (compl M) + 2 ≤ n := of_cotwo (by rw [compl_compl]; exact h1)
      have memA : ∀ {i X}, i ≠ c (single x) → X ∈ cls c F i → X ∉ famM M := fun hi hX h =>
        hi ((mem_cls.1 hX).2.trans (mem_cls.1 ((sM _).2 h)).2.symm)
      have memB : ∀ {i X}, i ≠ c (cosingle x) → X ∈ cls c F i → X ∉ famM (compl M) := fun hi hX h =>
        hi ((mem_cls.1 hX).2.trans (mem_cls.1 ((sN _).2 h)).2.symm)
      refine ⟨M, hab, h1, h2, ?_, ?_, light, ?_, ?_⟩
      · rw [tot_same (hc.good hF _).nodup (famM_good h1 h2).nodup sM, tot_famM (Nat.le_of_succ_le h1)]
      · rw [tot_same (hc.good hF _).nodup (famM_good h1' h2').nodup sN,
          tot_famM (Nat.le_of_succ_le h1'), wt_compl]
      · intro i hi hi' X hX
        have flip : ∀ y, compl M y = !M y := fun _ => rfl
        constructor
        · refine Nat.lt_of_le_of_ne ((hc.good hF i).pos X hX) fun e => ?_
          obtain ⟨y, _, rfl⟩ := eq_single_of_card e.symm
          cases hy : M y with
          | true => exact memA hi hX (mem_famM.2 (Or.inr (Or.inl ⟨y, hy, rfl⟩)))
          | false => exact memB hi' hX (mem_famM.2 (Or.inr (Or.inl ⟨y, by rw [flip, hy]; rfl, rfl⟩)))
        · refine Nat.lt_of_le_of_ne ((hc.good hF i).copos X hX) fun e => ?_
          obtain ⟨y, _, e⟩ := eq_single_of_card e.symm
          have e : X = cosingle y := by rw [← compl_compl X, e]; rfl
          subst e
          cases hy : M y with
          | false => exact memA hi hX (mem_famM.2 (Or.inr (Or.inr ⟨y, hy, rfl⟩)))
          | true => exact memB hi' hX (mem_famM.2 (Or.inr (Or.inr ⟨y, by rw [flip, hy]; rfl, rfl⟩)))
      · exact fun i hi hi' => ⟨fun h => memA hi h (mem_famM.2 (Or.inl rfl)),
          fun h => memB hi' h (mem_famM.2 (Or.inl rfl))⟩
    · refine Or.inl (one (c (single x)) fun i hi => ?_)
      by_cases e : i = c (cosingle x)
      · rw [e]; exact Nat.le_of_not_lt hb
      · exact light i hi e
  · refine Or.inl (one (c (cosingle x)) fun i hi => ?_)
    by_cases e : i = c (single x)
    · rw [e]; exact Nat.le_of_not_lt ha
    · exact light i e hi

/-- The total when two colours are heavy. -/
theorem Two.upper {c : Sub n → Fin k} {F : List (Sub n)} {a b : Fin k} {M : Sub n}
    (t : Two c F a b M) : tot wt F ≤ k * fact n + 2 * wt M := by
  have hp : ∀ r : Fin k, tot (fun i => (decide (i = r)).toNat * wt M) (List.finRange k) = wt M :=
    fun r => tot_point (fun _ => wt M) r (List.nodup_finRange k) (List.mem_finRange r)
  have : tot (fun i => fact n + ((decide (i = a)).toNat * wt M + (decide (i = b)).toNat * wt M))
      (List.finRange k) = k * fact n + 2 * wt M := by
    rw [tot_add, tot_add, tot_const, List.length_finRange, hp, hp, Nat.two_mul]
  rw [← tot_cls c F, ← this]
  refine tot_le fun i _ => ?_
  by_cases ea : i = a
  · rw [ea, t.wa, decide_eq_true rfl]
    show _ ≤ _ + (1 * _ + _)
    rw [Nat.one_mul]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  · by_cases eb : i = b
    · rw [eb, t.wb, decide_eq_true rfl]
      show _ ≤ _ + (_ + 1 * _)
      rw [Nat.one_mul]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
    · exact Nat.le_trans (t.le i ea eb) (Nat.le_add_right _ _)

/-- A light colour that misses `s` lowers the total by `s`. -/
theorem Two.upper_loss {c : Sub n → Fin k} {F : List (Sub n)} {a b : Fin k} {M : Sub n}
    (t : Two c F a b M) {i : Fin k} (ia : i ≠ a) (ib : i ≠ b) {s : Nat}
    (h : tot wt (cls c F i) + s ≤ fact n) : tot wt F + s ≤ k * fact n + 2 * wt M := by
  have hp : ∀ (r : Fin k) (w : Nat), tot (fun i => (decide (i = r)).toNat * w) (List.finRange k) = w :=
    fun r w => tot_point (fun _ => w) r (List.nodup_finRange k) (List.mem_finRange r)
  have h1 : tot (fun i => fact n + ((decide (i = a)).toNat * wt M + (decide (i = b)).toNat * wt M))
      (List.finRange k) = k * fact n + 2 * wt M := by
    rw [tot_add, tot_add, tot_const, List.length_finRange, hp, hp, Nat.two_mul]
  have h2 : tot (fun j => tot wt (cls c F j) + (decide (j = i)).toNat * s) (List.finRange k) =
      tot wt F + s := by rw [tot_add, tot_cls, hp]
  rw [← h1, ← h2]
  refine tot_le fun j _ => ?_
  by_cases ea : j = a
  · rw [ea, t.wa, decide_eq_true rfl, decide_eq_false (Ne.symm ia)]
    show _ + 0 * _ ≤ _ + (1 * _ + _)
    rw [Nat.one_mul, Nat.zero_mul]
    show fact n + wt M ≤ _
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  · by_cases eb : j = b
    · rw [eb, t.wb, decide_eq_true rfl, decide_eq_false (Ne.symm ib)]
      show _ + 0 * _ ≤ _ + (_ + 1 * _)
      rw [Nat.one_mul, Nat.zero_mul]
      show fact n + wt M ≤ _
      exact Nat.add_le_add_left (Nat.le_add_left _ _) _
    · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      by_cases ei : j = i
      · rw [ei, decide_eq_true rfl]
        show _ + 1 * _ ≤ _
        rw [Nat.one_mul]; exact h
      · rw [decide_eq_false ei]
        show _ + 0 * _ ≤ _
        rw [Nat.zero_mul]; exact t.le j ea eb

/-- In the case of a pair `M`, some light class loses a pair, or the light classes share the
`n - 5` layers of size `3, …, n - 3`. -/
theorem Two.pair_case {m : Nat} (hn : m + 5 = n) (hk : k + 2 = n) {c : Sub n → Fin k}
    {F : List (Sub n)} (hF : F.Nodup) (hc : LegalColouring c F) {a b : Fin k} {M : Sub n}
    (t : Two c F a b M) (hM : card M = 2 ∨ card M + 2 = n) :
    tot wt F ≤ k * fact n + excess n := by
  have hn4 : 4 ≤ n := by rw [← hn]; exact Nat.le_add_left 4 (m + 1)
  have hwM : wt M = excess n := wt_of_pair hM
  -- a missing pair and a missing co-pair
  obtain ⟨P, Q, hP, hQ, oP, oQ⟩ : ∃ P Q : Sub n, card P = 2 ∧ card Q + 2 = n ∧
      (∀ i, i ≠ a → i ≠ b → P ∉ cls c F i) ∧ ∀ i, i ≠ a → i ≠ b → Q ∉ cls c F i := by
    have e := card_compl M
    rcases hM with h | h
    · exact ⟨M, compl M, h, by rw [← h, Nat.add_comm]; exact e, fun i h1 h2 => (t.out i h1 h2).1,
        fun i h1 h2 => (t.out i h1 h2).2⟩
    · exact ⟨compl M, M, Nat.add_left_cancel (e.trans h.symm), h, fun i h1 h2 => (t.out i h1 h2).2,
        fun i h1 h2 => (t.out i h1 h2).1⟩
  by_cases hbad : ∃ i, i ≠ a ∧ i ≠ b ∧ tot wt (cls c F i) + excess n ≤ fact n
  · obtain ⟨i, ia, ib, h⟩ := hbad
    have := t.upper_loss ia ib h
    rw [hwM, Nat.two_mul, ← Nat.add_assoc] at this
    exact Nat.le_of_add_le_add_right this
  · have range : ∀ i, i ≠ a → i ≠ b → ∀ X, X ∈ cls c F i → X ∈ layers n m := by
      intro i ia ib X hX
      have hl := t.low i ia ib
      have key : ∀ Z, Z ∉ cls c F i →
          ¬ ((card X = 2 ∧ card Z = 2) ∨ (card X + 2 = n ∧ card Z + 2 = n)) := fun Z hZ h =>
        hbad ⟨i, ia, ib, pair_gap hn4 (hc.good hF i) (fun Y hY => (hl Y hY).1)
          (fun Y hY => (hl Y hY).2) hX hZ h⟩
      have h1 : card X ≠ 2 := fun e => key P (oP i ia ib) (Or.inl ⟨e, hP⟩)
      have h2 : card X + 2 ≠ n := fun e => key Q (oQ i ia ib) (Or.inr ⟨e, hQ⟩)
      have h3 := Nat.lt_of_le_of_ne (of_cotwo (hl X hX).2) h2
      refine mem_layers.2 ⟨Nat.lt_of_le_of_ne (hl X hX).1 (Ne.symm h1), ?_⟩
      exact Nat.le_of_add_le_add_right (b := 3) (Nat.le_trans h3 (Nat.le_of_eq hn.symm))
    have s1 := tot_split wt (fun X => decide (a = c X)) F
    have s2 := tot_split wt (fun X => decide (b = c X)) (F.filter fun X => !decide (a = c X))
    have hb' : tot wt ((F.filter fun X => !decide (a = c X)).filter fun X => decide (b = c X)) ≤
        tot wt (cls c F b) := by
      refine tot_le_of_subset (List.Pairwise.filter _ (List.Pairwise.filter _ hF))
        (hc.good hF b).nodup fun X hX => ?_
      have h1 := List.mem_filter.1 hX
      exact mem_cls.2 ⟨(List.mem_filter.1 h1.1).1, of_decide_eq_true h1.2⟩
    have hr : tot wt ((F.filter fun X => !decide (a = c X)).filter fun X => !decide (b = c X)) ≤
        m * fact n := by
      rw [← tot_layers m (by rw [← hn]; exact Nat.add_le_add_left (by decide) m)]
      refine tot_le_of_subset (List.Pairwise.filter _ (List.Pairwise.filter _ hF)) (nodup_layers m)
        fun X hX => ?_
      have h1 := List.mem_filter.1 hX
      have h2 := List.mem_filter.1 h1.1
      have ne : ∀ {r : Fin k}, (!decide (r = c X)) = true → c X ≠ r := fun h e => by
        rw [decide_eq_true e.symm] at h; exact absurd h (by decide)
      exact range (c X) (ne h2.2) (ne h1.2) X (mem_cls.2 ⟨h2.1, rfl⟩)
    have ha' : tot wt (F.filter fun X => decide (a = c X)) = fact n + excess n := by
      rw [← hwM]; exact t.wa
    rw [t.wb, hwM] at hb'
    have hkm : k = m + 3 := Nat.add_right_cancel (hk.trans hn.symm)
    obtain ⟨he, hu⟩ := excess_le_fact (Nat.le_of_succ_le hn4)
    have hkf : k * fact n = m * fact n + fact n + fact n + fact n := by
      rw [hkm, Nat.add_mul, show 3 * fact n = fact n + fact n + fact n by lin [],
        ← Nat.add_assoc, ← Nat.add_assoc]
    rw [s1, s2, ha', hkf]
    lin [hb', hr, he, hu]

end LubellMulticolour
