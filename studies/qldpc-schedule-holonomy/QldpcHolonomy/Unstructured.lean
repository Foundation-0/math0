import QldpcHolonomy.Depth
import QldpcHolonomy.Minimal

/-!
# Lifts without product structure

One X-check and one Z-check share `n` data qubits and nothing else.  A schedule that commutes on every
orthogonal ℤ₂-lift must put the X gate first on all shared qubits, or last on all of them.  This costs
one round for every even `n ≥ 4`.
-/

namespace QldpcHolonomy

open FinGrp

/-- One X-check and one Z-check, both joined to the data qubits `0, …, n-1`. -/
def star (n : Nat) : Tanner (Bool × Fin n) (Fin 1) (Fin n) where
  kind := fun e => e.1
  chk := fun _ => 0
  qub := fun e => e.2
  elems := pairs [true, false] (fins n)
  nodup := nodup_pairs (by decide) (nodup_fins n)
  complete := fun e => mem_pairs.mpr ⟨by cases e.1 <;> decide, mem_fins _⟩

theorem star_simple (n : Nat) : (star n).Simple := fun _ _ h1 h2 => Prod.ext h1.1 h2

theorem star_count {n : Nat} (R : Bool × Fin n → Bool × Fin n → Bool) (x z : Fin 1) :
    (star n).count (fun e f => (star n).path x z e f && R e f) =
      sum (fins n) fun q => ind (R (true, q) (false, q)) := by
  have hx : ∀ x : Fin 1, (0 : Fin 1) = x := by decide
  have key : ∀ e f : Bool × Fin n, (star n).path x z e f = true ↔ e.1 = true ∧ f.1 = false ∧ e.2 = f.2 := by
    intro e f
    rw [Tanner.path_iff]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2.1, hx x, hx z, h.2.2⟩⟩
  unfold Tanner.count
  show sum (pairs [true, false] (fins n)) _ = _
  rw [sum_pairs, sum_single (l := [true, false]) (by decide) (a := true) (by decide)]
  · refine sum_ext fun q => ?_
    refine (sum_single (star n).nodup (a := (false, q)) ((star n).complete _) ?_).trans ?_
    rotate_left
    · show ind ((star n).path x z (true, q) (false, q) && _) = _
      rw [(key (true, q) (false, q)).mpr ⟨rfl, rfl, rfl⟩, Bool.true_and]
    · rintro ⟨k, q'⟩ _ hne
      refine ind_false fun h => hne ?_
      have := (key _ _).mp (Bool.and_eq_true_iff.mp h).1
      exact Prod.ext this.2.1 this.2.2.symm
  · intro k _ hk
    refine sum_eq_zero fun q _ => sum_eq_zero fun f _ => ind_false fun h => hk ?_
    exact ((key _ _).mp (Bool.and_eq_true_iff.mp h).1).1

/-- The schedule commutes on every orthogonal ℤ₂-lift of `star n`. -/
def StarUniversal {n : Nat} (τ : Bool × Fin n → Nat) : Prop :=
  ∀ v : Bool × Fin n → Cyc 1, ((star n).lift v).Orth → ((star n).lift v).Commutes (pull (Cyc 1) τ)

/-- The X gate and the Z gate have the same order on every shared qubit. -/
def SameOrder {n : Nat} (τ : Bool × Fin n → Nat) : Prop :=
  ∀ q q', τ (true, q) < τ (false, q) ↔ τ (true, q') < τ (false, q')

theorem sum_ind_eq {n : Nat} (q : Fin n) : sum (fins n) (fun i => ind (decide (i = q))) = 1 := by
  rw [sum_single (nodup_fins n) (mem_fins q), decide_eq_true rfl]
  · rfl
  · intro i _ hi; rw [decide_eq_false hi]; rfl

/-- **Unstructured lifts.**  For even `n`, a schedule of `star n` commutes on every orthogonal ℤ₂-lift
if and only if the X and Z gates have the same order on all shared qubits. -/
theorem star_universal_iff {n : Nat} (hn : n % 2 = 0) (τ : Bool × Fin n → Nat) :
    StarUniversal τ ↔ SameOrder τ := by
  constructor
  · intro h q q'
    by_cases hq : q = q'
    · subst hq; exact Iff.rfl
    let P : Fin n → Bool := fun i => decide (i = q) || decide (i = q')
    let v : Bool × Fin n → Cyc 1 := fun e => if e.1 = true ∧ P e.2 = true then .of 1 1 else .of 1 0
    have hv : ∀ i : Fin n, hol v (true, i) (false, i) = .of 1 1 ↔ P i = true := by
      intro i
      have e0 : v (false, i) = .of 1 0 := ite_eq_right fun h => absurd (show false = true from h.1) (by decide)
      unfold hol
      rw [e0]
      by_cases hp : P i = true
      · rw [show v (true, i) = .of 1 1 from ite_eq_left ⟨rfl, hp⟩]
        exact ⟨fun _ => hp, fun _ => by decide⟩
      · rw [show v (true, i) = .of 1 0 from ite_eq_right fun h => hp h.2]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h hp⟩
    have hsplit : ∀ f : Fin n → Bool, sum (fins n) (fun i => ind (P i && f i)) = ind (f q) + ind (f q') := by
      intro f
      have e : ∀ i, ind (P i && f i) = ind (decide (i = q)) * ind (f q) + ind (decide (i = q')) * ind (f q') := by
        intro i
        show ind ((decide (i = q) || decide (i = q')) && f i) = _
        by_cases h1 : i = q
        · subst h1; rw [decide_eq_true rfl, decide_eq_false hq]; cases f i <;> cases f q' <;> rfl
        · by_cases h2 : i = q'
          · subst h2; rw [decide_eq_true rfl, decide_eq_false h1]; cases f i <;> cases f q <;> rfl
          · rw [decide_eq_false h1, decide_eq_false h2]; cases f i <;> cases f q <;> cases f q' <;> rfl
      rw [sum_ext e, sum_add, sum_mul, sum_mul, sum_ind_eq, sum_ind_eq, Nat.one_mul, Nat.one_mul]
    have f1 : ∀ x z, (star n).fibre v x z (.of 1 1) = 2 := by
      intro x z
      have e := star_count (fun e f => decide (hol v e f = .of 1 1)) x z
      refine e.trans ((sum_ext fun i => ind_congr (b := P i && true) ?_).trans (hsplit fun _ => true))
      rw [decide_eq_true_iff, Bool.and_true]; exact hv i
    have f0 : ∀ x z, (star n).overlap x z = n := by
      intro x z
      have e := star_count (n := n) (fun _ _ => true) x z
      simp only [Bool.and_true] at e
      refine e.trans ?_
      show sum (fins n) (fun _ => 1) = n
      rw [sum_const, Nat.mul_one, length_fins]
    have ho : ((star n).lift v).Orth := by
      rw [lift_orth_iff]
      intro x z k
      have hs : (star n).fibre v x z (.of 1 0) + ((star n).fibre v x z (.of 1 1) + 0) = n :=
        ((star n).overlap_split v x z).symm.trans (f0 x z)
      have hall : ∀ k : Cyc 1, k = .of 1 0 ∨ k = .of 1 1 :=
        show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide
      rcases hall k with rfl | rfl
      · refine even_of_add (b := (star n).fibre v x z (.of 1 1) + 0) ?_ ?_
        · rw [hs]; exact hn
        · rw [f1]
      · exact congrArg (· % 2) (f1 x z)
    have hc := (lift_commutes_iff _ _ _).mp (h v ho) 0 0 (.of 1 1)
    have e := star_count (fun e f => decide (hol v e f = .of 1 1) && decide (τ e < τ f)) 0 0
    have e2 : (star n).fibreX v τ 0 0 (.of 1 1) =
        ind (decide (τ (true, q) < τ (false, q))) + ind (decide (τ (true, q') < τ (false, q'))) := by
      refine Eq.trans ?_ (e.trans ((sum_ext fun i => ind_congr ?_).trans
        (hsplit fun i => decide (τ (true, i) < τ (false, i)))))
      · exact Tanner.count_congr _ fun e f => by
          simp only [Bool.and_eq_true_iff, and_assoc]
      · rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_iff, hv]
    rw [e2] at hc
    exact decide_eq_decide.mp ((show ∀ a b : Bool, (ind a + ind b) % 2 = 0 → a = b by decide) _ _ hc)
  · intro h v ho
    match n, τ, h, v, ho with
    | 0, τ, _, v, ho =>
      exact commutes_lift_of_constant _ v τ (fun _ _ => true)
        (fun _ _ e _ _ => absurd e.2.isLt (Nat.not_lt_zero _)) ho
    | n + 1, τ, h, v, ho =>
      refine commutes_lift_of_constant _ v τ (fun _ _ => decide (τ (true, 0) < τ (false, 0))) ?_ ho
      rintro x z ⟨k, q⟩ ⟨l, r⟩ hp
      obtain ⟨h1, h2, _, _, h3⟩ := (Tanner.path_iff _).mp hp
      have h1 : k = true := h1
      have h2 : l = false := h2
      have h3 : q = r := h3
      subst h1 h2 h3
      exact decide_eq_decide.mpr (h q 0)

theorem star_proper_iff {n : Nat} (τ : Bool × Fin n → Nat) : (star n).Proper τ ↔
    (∀ k q q', τ (k, q) = τ (k, q') → q = q') ∧ ∀ q, τ (true, q) ≠ τ (false, q) := by
  constructor
  · intro h
    refine ⟨fun k q q' ht => Decidable.byContradiction fun hne => ?_, fun q => ?_⟩
    · exact h (k, q) (k, q') (fun he => hne (Prod.mk.inj he).2) (Or.inl ⟨rfl, rfl⟩) ht
    · exact h (true, q) (false, q) (fun he => absurd (Prod.mk.inj he).1 (by decide)) (Or.inr rfl)
  · rintro ⟨h1, h2⟩ ⟨k, q⟩ ⟨l, r⟩ hne ht
    by_cases hk : k = l
    · subst hk
      exact fun e => hne (Prod.ext rfl (h1 k q r e))
    · rcases ht with ⟨h, _⟩ | h
      · exact absurd h hk
      · have h : q = r := h
        subst h
        cases k <;> cases l
        · exact absurd rfl hk
        · exact (h2 q).symm
        · exact h2 q
        · exact absurd rfl hk

/-- A universal schedule of `star n` needs `n + 1` rounds. -/
theorem star_universal_depth {n : Nat} (hn : n % 2 = 0) (hpos : 0 < n) {τ : Bool × Fin n → Nat} {D : Nat}
    (hp : (star n).Proper τ) (hD : Depth τ D) (hu : StarUniversal τ) : n + 1 ≤ D := by
  have hs := (star_universal_iff hn τ).mp hu
  have h := (star_proper_iff τ).mp hp
  have main : ∀ k l : Bool, (∀ q, τ (k, q) < τ (l, q)) → n + 1 ≤ D := by
    intro k l hlt
    have hD1 : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) (hD (k, ⟨0, hpos⟩))
    have e := count_le (nodup_fins n) (fun _ => true) (fun q => τ (k, q)) (D - 1)
      (fun q _ _ => by
        have h1 := hlt q
        have h2 := hD (l, q)
        have e := Nat.sub_add_cancel hD1
        show τ (k, q) < D - 1
        have h3 : τ (l, q) < D - 1 + 1 := by rw [e]; exact h2
        exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ h3))
      (fun q q' _ _ _ _ ht => h.1 k q q' ht)
    rw [show (fun _ : Fin n => ind true) = fun _ => 1 from rfl, sum_const, Nat.mul_one, length_fins] at e
    have := Nat.succ_le_succ e
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hD1] at this
  by_cases h0 : τ (true, ⟨0, hpos⟩) < τ (false, ⟨0, hpos⟩)
  · exact main true false fun q => (hs q ⟨0, hpos⟩).mpr h0
  · refine main false true fun q => Nat.lt_of_le_of_ne (Nat.le_of_not_lt fun h' => ?_) (h.2 q).symm
    exact h0 ((hs q ⟨0, hpos⟩).mp h')

/-- X gate at qubit `q` in round `q`, Z gate in round `q + 1`. -/
def stair {n : Nat} (e : Bool × Fin n) : Nat := if e.1 = true then e.2.val else e.2.val + 1

theorem stair_ok (n : Nat) (hn : n % 2 = 0) : (star n).Proper (stair (n := n)) ∧ Depth (stair (n := n)) (n + 1) ∧
    StarUniversal (stair (n := n)) := by
  refine ⟨(star_proper_iff _).mpr ⟨fun k q q' h => ?_, fun q => ?_⟩, ?_, (star_universal_iff hn _).mpr ?_⟩
  · cases k
    · exact Fin.ext (Nat.succ.inj h)
    · exact Fin.ext h
  · exact Nat.ne_of_lt (Nat.lt_succ_self q.val)
  · rintro ⟨k, q⟩
    cases k
    · exact Nat.succ_lt_succ q.isLt
    · exact Nat.lt_succ_of_lt q.isLt
  · exact fun q q' => ⟨fun _ => Nat.lt_succ_self _, fun _ => Nat.lt_succ_self _⟩

/-- X gate at qubit `q` in round `q`, Z gate in round `q + 2` modulo `m + 2`. -/
def shift {m : Nat} (e : Bool × Fin (m + 2)) : Nat :=
  if e.1 = true then e.2.val else if e.2.val < m then e.2.val + 2 else e.2.val - m

theorem shift_early {m : Nat} {q : Fin (m + 2)} (h : q.val < m) : shift (false, q) = q.val + 2 :=
  ite_eq_left h
theorem shift_late {m : Nat} {q : Fin (m + 2)} (h : ¬ q.val < m) :
    ∃ r, q.val = m + r ∧ r < 2 ∧ shift (false, q) = r := by
  obtain ⟨r, hr⟩ := Nat.le.dest (Nat.le_of_not_lt h)
  refine ⟨r, hr.symm, Nat.lt_of_add_lt_add_left (n := m) (by rw [hr]; exact q.isLt), (ite_eq_right h).trans ?_⟩
  show q.val - m = r
  rw [← hr, Nat.add_sub_cancel_left]

theorem sum_fins_val {n : Nat} (f : Nat → Nat) : sum (fins n) (fun q => f q.val) = sum (List.range n) f := by
  have e : ∀ q : Fin n, f q.val = sum (List.range n) fun i => ind (decide (q.val = i)) * f i := by
    intro q
    rw [sum_single (nodup_range n) (List.mem_range.mpr q.isLt), decide_eq_true rfl]
    · exact (Nat.one_mul _).symm
    · intro i _ hi
      rw [show decide (q.val = i) = false from decide_eq_false fun h => hi h.symm]; exact Nat.zero_mul _
  rw [sum_ext e, sum_comm]
  refine sum_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [sum_single (nodup_fins n) (mem_fins ⟨i, hi⟩), decide_eq_true rfl]
  · exact Nat.one_mul _
  · intro q _ hq
    rw [show decide (q.val = i) = false from decide_eq_false fun h => hq (Fin.ext h)]; exact Nat.zero_mul _

/-- The base itself has a commuting schedule of depth `n`, for every even `n ≥ 4`. -/
theorem shift_ok {m : Nat} (hm : m % 2 = 0) (h2 : 2 ≤ m) :
    (star (m + 2)).Proper (shift (m := m)) ∧ Depth (shift (m := m)) (m + 2) ∧
      (star (m + 2)).Commutes (shift (m := m)) := by
  refine ⟨(star_proper_iff _).mpr ⟨fun k q q' h => ?_, fun q => ?_⟩, ?_, ?_⟩
  · cases k
    · by_cases a : q.val < m
      · by_cases b : q'.val < m
        · rw [shift_early a, shift_early b] at h
          exact Fin.ext (Nat.add_right_cancel h)
        · obtain ⟨r, _, hr, e⟩ := shift_late b
          rw [shift_early a, e] at h
          rw [← h] at hr
          exact absurd hr (Nat.not_lt.mpr (Nat.le_add_left _ _))
      · obtain ⟨r, e1, hr, e⟩ := shift_late a
        by_cases b : q'.val < m
        · rw [shift_early b, e] at h
          rw [h] at hr
          exact absurd hr (Nat.not_lt.mpr (Nat.le_add_left _ _))
        · obtain ⟨r', e1', _, e'⟩ := shift_late b
          rw [e, e'] at h
          exact Fin.ext (by rw [e1, e1', h])
    · exact Fin.ext h
  · show q.val ≠ shift (false, q)
    by_cases a : q.val < m
    · rw [shift_early a]; exact Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
    · obtain ⟨r, e1, hr, e⟩ := shift_late a
      rw [e, e1]
      exact fun h => absurd hr (Nat.not_lt.mpr (by rw [← h]; exact Nat.le_trans h2 (Nat.le_add_right _ _)))
  · rintro ⟨k, q⟩
    cases k
    · by_cases a : q.val < m
      · rw [shift_early a]; exact Nat.add_lt_add_right a 2
      · obtain ⟨r, _, hr, e⟩ := shift_late a
        rw [e]; exact Nat.lt_of_lt_of_le hr (Nat.le_add_left _ _)
    · exact q.isLt
  · intro x z
    refine (congrArg (· % 2) (star_count (fun e f => decide (shift e < shift f)) x z)).trans ?_
    have e : ∀ q : Fin (m + 2), ind (decide (shift (true, q) < shift (false, q))) =
        (fun i => ind (decide (i < m))) q.val := by
      intro q
      refine ind_decide_congr ?_
      show q.val < shift (false, q) ↔ q.val < m
      by_cases a : q.val < m
      · rw [shift_early a]; exact ⟨fun _ => a, fun _ => Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩
      · obtain ⟨r, e1, hr, e⟩ := shift_late a
        rw [e]
        refine ⟨fun h => absurd h ?_, fun h => absurd h a⟩
        rw [e1]
        exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt hr) (Nat.le_trans h2 (Nat.le_add_right _ _)))
    show sum (fins (m + 2)) _ % 2 = 0
    rw [sum_ext e, sum_fins_val (fun i => ind (decide (i < m)))]
    have s : sum (List.range (m + 2)) (fun i => ind (decide (i < m))) = m := by
      rw [List.range_succ, List.range_succ, sum_append, sum_append]
      rw [sum_congr (g := fun _ => 1) fun i hi => by rw [decide_eq_true (List.mem_range.mp hi)]; rfl,
        sum_const, List.length_range, Nat.mul_one]
      show m + (ind (decide (m < m)) + 0) + (ind (decide (m + 1 < m)) + 0) = m
      rw [decide_eq_false (Nat.lt_irrefl m), decide_eq_false (Nat.not_lt.mpr (Nat.le_succ m))]
      rfl
    rw [s]; exact hm

/-- **One extra round for unstructured lifts.**  For every even `n ≥ 4` the base `star n` has a
commuting schedule of depth `n`.  A schedule that commutes on every orthogonal ℤ₂-lift needs depth
`n + 1`, and depth `n + 1` is enough. -/
theorem star_gap {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    (∃ τ, (star n).Proper τ ∧ Depth τ n ∧ (star n).Commutes τ) ∧
    (∀ τ D, (star n).Proper τ → Depth τ D → StarUniversal τ → n + 1 ≤ D) ∧
    ∃ τ, (star n).Proper τ ∧ Depth τ (n + 1) ∧ StarUniversal τ := by
  refine ⟨?_, fun τ D hp hD hu => star_universal_depth hn (Nat.lt_of_lt_of_le (by decide) h4) hp hD hu,
    ⟨stair, stair_ok n hn⟩⟩
  match n, hn, h4 with
  | m + 2, hn, h4 =>
    exact ⟨shift, shift_ok (even_of_add (b := 2) hn rfl) (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h4))⟩

end QldpcHolonomy
