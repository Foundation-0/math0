import LubellMulticolour.Lower
/-!
# The gap below a full layer

Let `A` be an antichain whose members have size at least `j`. If `A` contains one `j`-set and misses
another one, its Lubell weight is at most `1 - 1 / C(n, j)`. The proof removes one point at a time,
as in the LYM inequality, and counts the points whose removal keeps a neighbouring pair of `j`-sets,
one inside `A` and one outside.
-/

namespace LubellMulticolour

open LubellRigidity LubellRigidity.Frac

variable {n k : Nat}

/-- `Q` with the point `p` added. -/
def ins (Q : Sub n) (p : Fin n) : Sub n := fun i => Q i || single p i

theorem ins_self (Q : Sub n) (p : Fin n) : ins Q p p = true := by
  show (Q p || single p p) = true
  rw [single_self, Bool.or_true]

theorem mem_ins {Q : Sub n} {p i : Fin n} : ins Q p i = true ↔ Q i = true ∨ i = p := by
  show (Q i || single p i) = true ↔ _
  rw [Bool.or_eq_true]
  exact ⟨fun h => h.imp id eq_of_single, fun h => h.imp id fun e => by rw [e]; exact single_self p⟩

/-- `U` without the point `x`. -/
def del (U : Sub n) (x : Fin n) : Sub n := diff U (single x)

theorem mem_del {U : Sub n} {x i : Fin n} : del U x i = true ↔ U i = true ∧ i ≠ x :=
  mem_diff.trans (and_congr_right fun _ => ⟨of_decide_eq_false, decide_eq_false⟩)

theorem le_del {U X : Sub n} {x : Fin n} (h : Le X U) (hx : X x = false) : Le X (del U x) :=
  fun i hi => mem_del.2 ⟨h i hi, fun e => by rw [e, hx] at hi; exact absurd hi (by decide)⟩

theorem ins_le {Q U : Sub n} {p : Fin n} (h : Le Q U) (hp : U p = true) : Le (ins Q p) U :=
  fun i hi => (mem_ins.1 hi).elim (h i) fun e => by rw [e]; exact hp

theorem le_ins (Q : Sub n) (p : Fin n) : Le Q (ins Q p) := fun _ h => mem_ins.2 (Or.inl h)

theorem eq_of_le_card {X Y : Sub n} (h : Le X Y) (hc : card Y ≤ card X) : X = Y := by
  by_cases e : X = Y
  · exact e
  · exact absurd (h.lt_of_ne e).card_lt (Nat.not_lt.2 hc)

/-- Total local weight in `[∅, U]` of the members of `A` inside `U`. -/
def low (A : List (Sub n)) (U : Sub n) : Nat :=
  tot (fun X => (decide (Le X U)).toNat * (fact (card X) * fact (card (diff U X)))) A

theorem low_le {A : List (Sub n)} (hA : A.Nodup) (hanti : Anti A) (U : Sub n) :
    low A U ≤ fact (card U) := by
  have h := lym (empty n) _ U (A.filter fun X => decide (Le X U)) (empty_le U) rfl
    (List.Pairwise.filter _ hA)
    (fun X hX Y hY => hanti X (List.mem_filter.1 hX).1 Y (List.mem_filter.1 hY).1)
    (fun X hX => ⟨empty_le X, of_decide_eq_true (List.mem_filter.1 hX).2⟩)
  have e : ∀ X : Sub n, diff X (empty n) = X := fun X => funext fun i => by
    show (X i && true) = X i; cases X i <;> rfl
  rw [tot_filter, e] at h
  refine Nat.le_trans (Nat.le_of_eq (tot_congr fun X _ => ?_)) h
  rw [e]

/-- Removing one point: a set `U` outside `A` distributes its local weight over its facets. -/
theorem low_step {A : List (Sub n)} {U : Sub n} (hU : U ∉ A) :
    low A U = tot (fun x => (U x).toNat * low A (del U x)) (List.finRange n) := by
  let g : Sub n → Nat := fun X => fact (card X) * fact (card (diff U X) - 1)
  have h1 : low A U = tot (fun X => tot (fun x => ((diff U X x).toNat * (decide (Le X U)).toNat) * g X)
      (List.finRange n)) A := by
    refine tot_congr fun X hX => ?_
    rw [tot_congr (g := fun x => ((decide (Le X U)).toNat * g X) * (diff U X x).toNat) fun x _ => by
      rw [Nat.mul_assoc, Nat.mul_comm], tot_mul, ← card_eq_tot]
    by_cases h : Le X U
    · rw [decide_eq_true h]
      show 1 * (fact (card X) * fact (card (diff U X))) =
        1 * (fact (card X) * fact (card (diff U X) - 1)) * card (diff U X)
      have hpos : 1 ≤ card (diff U X) := by
        have h2 := card_diff h
        have h3 := (h.lt_of_ne fun e => hU (e ▸ hX)).card_lt
        lin [Nat.le_of_eq h2.symm, h3]
      obtain ⟨m, hm⟩ : ∃ m, card (diff U X) = m + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
      rw [hm, Nat.add_sub_cancel, fact_succ, Nat.one_mul, Nat.one_mul, Nat.mul_assoc,
        Nat.mul_comm (m + 1)]
    · rw [decide_eq_false h]
      show 0 * _ = 0 * _ * _
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  rw [h1, tot_comm]
  refine tot_congr fun x _ => ?_
  unfold low
  rw [← tot_mul]
  refine tot_congr fun X hX => ?_
  cases hUx : U x with
  | false =>
    have : diff U X x = false := by show (U x && !X x) = false; rw [hUx]; rfl
    rw [this]; show 0 * _ * _ = 0 * _; rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | true =>
    cases hXx : X x with
    | true =>
      have h2 : diff U X x = false := by show (U x && !X x) = false; rw [hXx, hUx]; rfl
      have h3 : ¬ Le X (del U x) := fun h => (mem_del.1 (h x hXx)).2 rfl
      rw [h2, decide_eq_false h3]
      show 0 * _ * _ = 1 * (0 * _); rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    | false =>
      have h2 : diff U X x = true := mem_diff.2 ⟨hUx, hXx⟩
      rw [h2]
      by_cases h : Le X U
      · rw [decide_eq_true h, decide_eq_true (le_del h hXx)]
        have h6 := card_erase h2
        have : diff (diff U X) (single x) = diff (del U x) X := funext fun i => by
          show ((U i && !X i) && !single x i) = ((U i && !single x i) && !X i)
          cases U i <;> cases X i <;> cases single x i <;> rfl
        rw [this] at h6
        show 1 * 1 * (fact (card X) * fact (card (diff U X) - 1)) = 1 * (1 * _)
        rw [h6]; simp only [Nat.add_sub_cancel, Nat.one_mul]
      · rw [decide_eq_false h, decide_eq_false fun h' => h (h'.trans (diff_le U _))]
        show 1 * 0 * _ = 1 * (0 * _)
        rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_mul]

/-- Two `j`-sets inside `U` that differ by one exchange, one in `A` and one not. -/
def Pair (A : List (Sub n)) (j : Nat) (U : Sub n) : Prop :=
  ∃ (Q : Sub n) (p q : Fin n), card Q + 1 = j ∧ Q p = false ∧ Q q = false ∧ Le Q U ∧
    U p = true ∧ U q = true ∧ ins Q p ∈ A ∧ ins Q q ∉ A

theorem card_ins {Q : Sub n} {p : Fin n} (h : Q p = false) : card (ins Q p) = card Q + 1 :=
  card_insert h

theorem ins_false {Q : Sub n} {p x : Fin n} (h : Q x = false) (e : x ≠ p) : ins Q p x = false := by
  cases hi : ins Q p x with
  | false => rfl
  | true => exact absurd ((mem_ins.1 hi).resolve_left fun k => by
      rw [h] at k; exact absurd k (by decide)) e

/-- Adding up the losses of the facets. -/
theorem sum_loss {A : List (Sub n)} (hA : A.Nodup) (hanti : Anti A) {U V : Sub n} (hU : U ∉ A)
    {m L : Nat} (hc : card U = m + 1) (hV : Le V U)
    (h : ∀ x, V x = true → low A (del U x) + L ≤ fact m) :
    low A U + card V * L ≤ fact (m + 1) := by
  have hdel : ∀ x, U x = true → card (del U x) = m := fun x hx =>
    Nat.succ.inj ((card_erase hx).symm.trans hc)
  rw [low_step hU, card_eq_tot, Nat.mul_comm, ← tot_mul, ← tot_add]
  show _ ≤ (m + 1) * fact m
  rw [← hc, card_eq_tot, Nat.mul_comm, ← tot_mul]
  refine tot_le fun x _ => ?_
  cases hu : U x with
  | false =>
    have hv : V x = false := by
      cases hv : V x with
      | false => rfl
      | true => rw [hV x hv] at hu; exact hu
    rw [hv]
    show 0 * _ + _ * 0 ≤ _
    rw [Nat.zero_mul]; exact Nat.zero_le _
  | true =>
    cases hv : V x with
    | false =>
      show 1 * _ + _ * 0 ≤ _ * 1
      rw [Nat.one_mul, Nat.mul_one, Nat.mul_zero, Nat.add_zero, ← hdel x hu]
      exact low_le hA hanti _
    | true =>
      show 1 * _ + _ * 1 ≤ _ * 1
      rw [Nat.one_mul, Nat.mul_one, Nat.mul_one]
      exact h x hv

theorem loss {A : List (Sub n)} (hA : A.Nodup) (hanti : Anti A) {j : Nat}
    (hs : ∀ X, X ∈ A → j ≤ card X) : ∀ (t : Nat) (U : Sub n), card U = j + t + 1 → Pair A j U →
    low A U + fact j * fact (t + 1) ≤ fact (j + t + 1) := by
  intro t
  induction t with
  | zero =>
    rintro U hc ⟨Q, p, q, hQ, hp, hq, hQU, hpU, hqU, hin, hout⟩
    have hUA : U ∉ A := fun h => by
      have e := hanti _ hin U h (ins_le hQU hpU)
      have := card_ins hp
      rw [e, hc, hQ] at this
      exact Nat.succ_ne_self j this
    have hle := ins_le hQU hqU
    have hV := card_diff hle
    rw [card_ins hq, hQ, hc] at hV
    have hV1 : card (diff U (ins Q q)) = 1 := Nat.add_left_cancel hV
    have := sum_loss hA hanti hUA hc (diff_le U (ins Q q)) (L := fact j) fun x hx => ?_
    · rw [hV1, Nat.one_mul] at this
      show _ + fact j * 1 ≤ _
      rw [Nat.mul_one]; exact this
    · obtain ⟨hxU, hxQ⟩ := mem_diff.1 hx
      have hcd : card (del U x) = j := Nat.succ.inj ((card_erase hxU).symm.trans hc)
      have eq : ins Q q = del U x := eq_of_le_card (le_del hle hxQ) (by rw [hcd, card_ins hq, hQ]; exact Nat.le_refl _)
      have : low A (del U x) = 0 := tot_eq_zero fun X hX => by
        rw [decide_eq_false fun h => ?_]
        · exact Nat.zero_mul _
        · have e := eq_of_le_card h (by rw [hcd]; exact hs X hX)
          rw [e, ← eq] at hX
          exact hout hX
      rw [this, Nat.zero_add]; exact Nat.le_refl _
  | succ t ih =>
    rintro U hc ⟨Q, p, q, hQ, hp, hq, hQU, hpU, hqU, hin, hout⟩
    have hpq : q ≠ p := fun e => hout (e ▸ hin)
    have hUA : U ∉ A := fun h => by
      have e := hanti _ hin U h (ins_le hQU hpU)
      have h1 := card_ins hp
      rw [e, hc, hQ] at h1
      exact Nat.ne_of_gt (by lin [] : j < j + (t + 1) + 1) h1
    -- another point of `U`
    have hW : Le (ins (ins Q p) q) U := ins_le (ins_le hQU hpU) hqU
    have hWc : card (ins (ins Q p) q) = j + 1 := by
      rw [card_ins (ins_false hq hpq), card_ins hp, hQ]
    obtain ⟨z, hz⟩ : ∃ z, diff U (ins (ins Q p) q) z = true := by
      have h1 := card_diff hW
      rw [hWc, hc] at h1
      exact exists_mem_of_card (by lin [Nat.le_of_eq h1.symm])
    obtain ⟨hzU, hzW⟩ := mem_diff.1 hz
    have hzQ : Q z = false := by
      cases h : Q z with
      | false => rfl
      | true => rw [le_ins _ q z (le_ins Q p z h)] at hzW; exact absurd hzW (by decide)
    have hzp : z ≠ p := fun e => by
      rw [e, le_ins _ q p (ins_self Q p)] at hzW; exact absurd hzW (by decide)
    have hzq : z ≠ q := fun e => by
      rw [e, ins_self] at hzW; exact absurd hzW (by decide)
    have finish : ∀ y, U y = true → Q y = false →
        (∀ x, U x = true → Q x = false → x ≠ y → Pair A j (del U x)) →
        low A U + fact j * fact (t + 1 + 1) ≤ fact (j + (t + 1) + 1) := by
      intro y hyU hyQ hpair
      have hV := card_diff (ins_le hQU hyU)
      rw [card_ins hyQ, hQ, hc] at hV
      have hV1 : card (diff U (ins Q y)) = t + 1 + 1 := Nat.add_left_cancel hV
      have := sum_loss hA hanti hUA hc (diff_le U (ins Q y)) (L := fact j * fact (t + 1)) fun x hx => ?_
      · rw [hV1, Nat.mul_left_comm] at this
        exact this
      · obtain ⟨hxU, hx2⟩ := mem_diff.1 hx
        have hxQ : Q x = false := by
          cases h : Q x with
          | false => rfl
          | true => rw [le_ins Q y x h] at hx2; exact absurd hx2 (by decide)
        have hxy : x ≠ y := fun e => by rw [e, ins_self] at hx2; exact absurd hx2 (by decide)
        exact ih (del U x) (Nat.succ.inj ((card_erase hxU).symm.trans hc)) (hpair x hxU hxQ hxy)
    have inDel : ∀ {a x : Fin n}, U a = true → x ≠ a → del U x a = true := fun h e =>
      mem_del.2 ⟨h, Ne.symm e⟩
    by_cases hzA : ins Q z ∈ A
    · refine finish q hqU hq fun x hxU hxQ hxq => ?_
      by_cases e : x = p
      · exact ⟨Q, z, q, hQ, hzQ, hq, le_del hQU hxQ, inDel hzU (e ▸ hzp.symm), inDel hqU hxq, hzA, hout⟩
      · exact ⟨Q, p, q, hQ, hp, hq, le_del hQU hxQ, inDel hpU e, inDel hqU hxq, hin, hout⟩
    · refine finish p hpU hp fun x hxU hxQ hxp => ?_
      by_cases e : x = q
      · exact ⟨Q, p, z, hQ, hp, hzQ, le_del hQU hxQ, inDel hpU hxp, inDel hzU (e ▸ hzq.symm), hin, hzA⟩
      · exact ⟨Q, p, q, hQ, hp, hq, le_del hQU hxQ, inDel hpU hxp, inDel hqU e, hin, hout⟩

/-- Exchanging points one at a time leads from a member to a non-member. -/
theorem exists_pair {A : List (Sub n)} {j : Nat} {M : Sub n} (hM : card M = j) (hMA : M ∉ A) :
    ∀ (d : Nat) (P : Sub n), card (diff M P) = d → card P = j → P ∈ A → Pair A j (full n) := by
  intro d
  induction d with
  | zero =>
    intro P hd hP hPA
    have : Le M P := fun i hi => by
      cases h : P i with
      | true => rfl
      | false =>
        have := card_pos (X := diff M P) (mem_diff.2 ⟨hi, h⟩)
        rw [hd] at this; exact absurd this (by decide)
    exact absurd (eq_of_le_card this (by rw [hM, hP]; exact Nat.le_refl _) ▸ hPA) hMA
  | succ d ih =>
    intro P hd hP hPA
    obtain ⟨q, hq⟩ := exists_mem_of_card (X := diff M P) (by rw [hd]; exact Nat.succ_pos d)
    obtain ⟨hqM, hqP⟩ := mem_diff.1 hq
    have : ∃ p, P p = true ∧ M p = false := by
      by_cases h : Le P M
      · exact absurd (h q) (by
          rw [eq_of_le_card h (by rw [hM, hP]; exact Nat.le_refl _), hqM] at hqP
          exact absurd hqP (by decide))
      · cases hall : (List.finRange n).all fun i => !P i || M i with
        | true =>
          refine absurd (fun i hi => ?_) h
          have := List.all_eq_true.1 hall i (List.mem_finRange i)
          rw [hi] at this; exact this
        | false =>
          obtain ⟨p, _, hp⟩ := exists_of_all_false hall
          refine ⟨p, ?_, ?_⟩
          · cases h1 : P p with
            | true => rfl
            | false => rw [h1] at hp; exact hp.symm
          · cases h1 : M p with
            | false => rfl
            | true => rw [h1, Bool.or_true] at hp; exact absurd hp (by decide)
    obtain ⟨p, hpP, hpM⟩ := this
    have hQp : del P p p = false := by
      show (P p && !single p p) = false; rw [single_self, Bool.and_comm]; rfl
    have hQq : del P p q = false := by
      show (P q && _) = false; rw [hqP]; rfl
    have hQ : card (del P p) + 1 = j := (card_erase hpP).symm.trans hP
    have hPi : ins (del P p) p = P := funext fun i => by
      show ((P i && !single p i) || single p i) = P i
      cases hs : single p i with
      | false => cases P i <;> rfl
      | true => rw [eq_of_single hs, hpP]; rfl
    by_cases h : ins (del P p) q ∈ A
    · refine ih _ ?_ ((card_ins hQq).trans hQ) h
      have h1 := card_erase hq
      rw [hd] at h1
      refine Eq.trans (congrArg card (funext fun i => ?_)) (Nat.succ.inj h1).symm
      show (M i && !((P i && !single p i) || single q i)) = ((M i && !P i) && !single q i)
      cases hs : single p i with
      | false => cases M i <;> cases P i <;> cases single q i <;> rfl
      | true => rw [eq_of_single hs, hpM]; rfl
    · exact ⟨del P p, p, q, hQ, hQp, hQq, le_full _, rfl, rfl, hPi.symm ▸ hPA, h⟩

/-- **The gap below a full layer.** An antichain of sets of size at least `j` that contains one
`j`-set and misses another weighs at most `1 - 1 / C(n, j)`. -/
theorem anti_gap {A : List (Sub n)} (hA : A.Nodup) (hanti : Anti A) {P M : Sub n}
    (hs : ∀ X, X ∈ A → card P ≤ card X) (hP : P ∈ A) (hM : M ∉ A) (hc : card M = card P) :
    tot wt A + wt P ≤ fact n := by
  have hne : 1 ≤ card (compl P) := by
    refine Nat.pos_of_ne_zero fun e => ?_
    have h1 := card_compl P
    rw [e, Nat.add_zero] at h1
    have h2 : ∀ X : Sub n, card X = card P → X = full n := fun X h =>
      eq_of_le_card (le_full X) (by rw [card_full, h, h1]; exact Nat.le_refl _)
    exact hM ((h2 M hc).trans (h2 P rfl).symm ▸ hP)
  obtain ⟨t, ht⟩ : ∃ t, card (compl P) = t + 1 := ⟨_, (Nat.sub_add_cancel hne).symm⟩
  have hn : card (full n) = card P + t + 1 :=
    card_full.trans ((card_compl P).symm.trans (congrArg (card P + ·) ht))
  have h := loss hA hanti hs t (full n) hn (exists_pair hc hM _ P rfl rfl hP)
  rw [← hn, card_full, ← ht] at h
  refine Nat.le_trans (Nat.le_of_eq (congrArg (· + _) (tot_congr fun X _ => ?_))) h
  rw [decide_eq_true (le_full X)]
  exact (Nat.one_mul _).symm

end LubellMulticolour
