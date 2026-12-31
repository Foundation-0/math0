import QldpcHook.Circuit

/-!
# Hook errors and the effective distance

One fault on a check ancilla after round `t` spreads to the data qubits that the check still has to
visit.  This file computes that error exactly, bounds it modulo the stabilizer, and defines the distance
of a schedule against data faults and ancilla faults.  Everything is stated for errors of type `k`:
X errors for `k = true`, Z errors for `k = false`.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

section
variable {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q]

/-- The gates of the `k`-check `c` in round `t` or later. -/
def lateGate (T : Tanner E C Q) (τ : E → Nat) (k : Bool) (c : C) (t : Nat) (e : E) : Bool :=
  (decide (T.kind e = k) && decide (T.chk e = c)) && decide (t ≤ τ e)

/-- The data error left by a type-`k` fault on the ancilla of the `k`-check `c` just before round `t`. -/
def suffix (T : Tanner E C Q) (τ : E → Nat) (k : Bool) (c : C) (t : Nat) (q : Q) : Bool :=
  par T.elems fun e => lateGate T τ k c t e && decide (T.qub e = q)

/-- **Hook propagation.**  Running the remaining rounds `t, …, D-1` on an ancilla error of the `k`-check
`c` leaves the error `suffix` on the data qubits. -/
theorem hook_propagation {T : Tanner E C Q} {τ : E → Nat} {D : Nat} (hD : Depth τ D) (k : Bool) (c : C)
    {t : Nat} (ht : t ≤ D) (q : Q) :
    flow T k (rounds T τ t (D - t)) (spot (.anc k c)) (.data q) = suffix T τ k c t q := by
  rw [flow_anc]
  show trail T k c _ q = _
  unfold trail suffix lateGate
  rw [par_rounds]
  refine par_ext fun e => ?_
  have h : (t ≤ τ e ∧ τ e < t + (D - t)) ↔ t ≤ τ e := by
    rw [Nat.add_sub_cancel' ht]; exact ⟨fun h => h.1, fun h => ⟨h, hD e⟩⟩
  rw [decide_eq_decide.mpr h]
  generalize decide (t ≤ τ e) = x, (decide (T.kind e = k) && decide (T.chk e = c)) = y, decide (T.qub e = q) = z
  revert x y z; decide

/-- A fault inserted before round `t` changes the output of the circuit by its own propagation through
the remaining rounds. -/
theorem fault_insertion (T : Tanner E C Q) (τ : E → Nat) {D t : Nat} (ht : t ≤ D) (k : Bool)
    (v f : Wire C Q → Bool) :
    flow T k (rounds T τ t (D - t)) (fun w => flow T k (rounds T τ 0 t) v w ^^ f w) =
      fun w => flow T k (circuit T τ D) v w ^^ flow T k (rounds T τ t (D - t)) f w := by
  rw [flow_xor]
  have h : circuit T τ D = rounds T τ 0 t ++ rounds T τ t (D - t) := by
    unfold circuit
    have := rounds_add T τ 0 t (D - t)
    rwa [Nat.add_sub_cancel' ht, Nat.zero_add] at this
  rw [h]
  unfold flow
  rw [List.foldl_append]

/-- **Exact hook support.**  Without parallel edges the error consists of the data qubits that the check
visits in round `t` or later. -/
theorem hook_support_eq {T : Tanner E C Q} (hs : T.Simple) (τ : E → Nat) (k : Bool) (c : C) (t : Nat) (q : Q) :
    suffix T τ k c t q = true ↔ ∃ e, T.kind e = k ∧ T.chk e = c ∧ T.qub e = q ∧ t ≤ τ e := by
  have key : ∀ e, (lateGate T τ k c t e && decide (T.qub e = q)) = true ↔
      T.kind e = k ∧ T.chk e = c ∧ T.qub e = q ∧ t ≤ τ e := by
    intro e
    unfold lateGate
    simp only [Bool.and_eq_true_iff, decide_eq_true_iff]
    exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.2, h.1.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.2⟩, h.2.2.1⟩⟩
  constructor
  · intro h
    obtain ⟨e, _, he⟩ := exists_of_par h
    exact ⟨e, (key e).mp he⟩
  · rintro ⟨e, he⟩
    unfold suffix
    rw [par_single T.nodup (T.complete e)]
    · exact (key e).mpr he
    · intro f _ hf
      refine Bool.eq_false_iff.mpr fun h => hf ?_
      have h := (key f).mp h
      exact hs f e ⟨h.1.trans he.1.symm, h.2.1.trans he.2.1.symm⟩ (h.2.2.1.trans he.2.2.1.symm)

/-! ## Errors modulo stabilizers -/

/-- The error with one factor for each entry of a list of data qubits. -/
def flips (F : List Q) (q : Q) : Bool := par F fun p => decide (p = q)

/-- A type-`k` error triggers no check of the other kind. -/
def Undetected (T : Tanner E C Q) (k : Bool) (e : Q → Bool) : Prop :=
  ∀ c, (par T.elems fun f => (decide (T.kind f ≠ k) && decide (T.chk f = c)) && e (T.qub f)) = false

/-- A product of `k`-checks. -/
def Stab (T : Tanner E C Q) (k : Bool) (e : Q → Bool) : Prop :=
  ∃ cs : List C, ∀ q, e q = par cs fun c => row T k c q

/-- A nontrivial logical operator of type `k`: it is in the kernel of the other checks and is not a
product of `k`-checks. -/
def Logical (T : Tanner E C Q) (k : Bool) (e : Q → Bool) : Prop := Undetected T k e ∧ ¬ Stab T k e

/-- Every nontrivial logical operator of type `k` has weight at least `d`. -/
def DistGe (T : Tanner E C Q) (k : Bool) (d : Nat) : Prop :=
  ∀ F : List Q, Logical T k (flips F) → d ≤ F.length

/-- The faults of one round of syndrome extraction: an error on a data qubit, or an error on the ancilla
of a check just before round `t`. -/
inductive Fault (C Q : Type) : Type
  | data (q : Q)
  | hook (c : C) (t : Nat)

/-- The data error caused by one fault. -/
def Fault.vec (T : Tanner E C Q) (τ : E → Nat) (k : Bool) : Fault C Q → Q → Bool
  | .data p => fun q => decide (p = q)
  | .hook c t => suffix T τ k c t

/-- The data error caused by a list of faults. -/
def err (T : Tanner E C Q) (τ : E → Nat) (k : Bool) (F : List (Fault C Q)) (q : Q) : Bool :=
  par F fun f => f.vec T τ k q

/-- At least `d` faults are needed to cause a nontrivial logical operator of type `k`: the effective
distance of the schedule is at least `d`. -/
def EffGe (T : Tanner E C Q) (τ : E → Nat) (k : Bool) (d : Nat) : Prop :=
  ∀ F : List (Fault C Q), Logical T k (err T τ k F) → d ≤ F.length

/-- The effective distance is at most the distance. -/
theorem EffGe.distGe {T : Tanner E C Q} {τ : E → Nat} {k : Bool} {d : Nat} (h : EffGe T τ k d) :
    DistGe T k d := by
  intro F hF
  have := h (F.map .data) (by
    have e : err T τ k (F.map .data) = flips F := funext fun q => par_map _ _ _
    rw [e]; exact hF)
  rwa [List.length_map] at this

theorem undetected_xor {T : Tanner E C Q} {k : Bool} {e e' : Q → Bool} (h : Undetected T k e)
    (h' : Undetected T k e') : Undetected T k fun q => e q ^^ e' q := by
  intro c
  refine (par_ext fun f => Bool.and_xor_distrib_left _ (e (T.qub f)) (e' (T.qub f))).trans ?_
  rw [par_xor, h c, h' c]; rfl

theorem stab_xor {T : Tanner E C Q} {k : Bool} {e e' : Q → Bool} (h : Stab T k e) (h' : Stab T k e') :
    Stab T k fun q => e q ^^ e' q := by
  obtain ⟨cs, h⟩ := h
  obtain ⟨cs', h'⟩ := h'
  exact ⟨cs ++ cs', fun q => by rw [par_append, ← h, ← h']⟩

theorem stab_row (T : Tanner E C Q) (k : Bool) (c : C) : Stab T k (row T k c) :=
  ⟨[c], fun q => by rw [par_cons, par_nil, Bool.xor_false]⟩

theorem stab_zero (T : Tanner E C Q) (k : Bool) : Stab T k fun _ => false := ⟨[], fun _ => rfl⟩

/-- In a CSS code the checks commute, so stabilizers are undetected. -/
theorem undetected_row {T : Tanner E C Q} (ho : T.Orth) (k : Bool) (a : C) : Undetected T k (row T k a) := by
  intro c
  have e : (par T.elems fun f => (decide (T.kind f ≠ k) && decide (T.chk f = c)) && row T k a (T.qub f)) =
      par T.elems fun e => par T.elems fun f => Meet T k a c e f := by
    rw [par_comm]
    refine par_ext fun f => ?_
    unfold row trail
    rw [← par_and]
    refine par_ext fun e => Bool.eq_iff_iff.mpr ?_
    unfold Meet
    simp only [Bool.and_eq_true_iff, decide_eq_true_iff]
    exact ⟨fun h => ⟨h.2.1, ⟨h.1.1, h.2.2.symm⟩, h.1.2⟩, fun h => ⟨⟨h.2.1.1, h.2.2⟩, h.1, h.2.1.2.symm⟩⟩
  rw [e]
  cases k with
  | true =>
    rw [par_par]
    refine odd_false.mpr (Eq.trans (congrArg (· % 2) ?_) (ho a c))
    exact sum_ext fun e => sum_ext fun f => by rw [meet_true]
  | false =>
    rw [par_comm, par_par]
    refine odd_false.mpr (Eq.trans (congrArg (· % 2) ?_) (ho c a))
    exact sum_ext fun e => sum_ext fun f => by rw [meet_false]

theorem undetected_stab {T : Tanner E C Q} (ho : T.Orth) {k : Bool} {e : Q → Bool} (h : Stab T k e) :
    Undetected T k e := by
  obtain ⟨cs, h⟩ := h
  have h : e = fun q => par cs fun c => row T k c q := funext h
  subst h
  induction cs with
  | nil => exact fun c => par_false fun _ _ => Bool.and_false _
  | cons a cs ih =>
    have := undetected_xor (undetected_row ho k a) (ih fun _ => rfl)
    rwa [show (fun q => row T k a q ^^ par cs fun c => row T k c q) =
      fun q => par (a :: cs) fun c => row T k c q from funext fun q => (par_cons _ _ _).symm] at this

/-- Being a nontrivial logical operator depends only on the class modulo stabilizers. -/
theorem logical_congr {T : Tanner E C Q} (ho : T.Orth) {k : Bool} {e e' s : Q → Bool} (hs : Stab T k s)
    (h : ∀ q, e q = (e' q ^^ s q)) (hl : Logical T k e) : Logical T k e' := by
  have h' : e' = fun q => e q ^^ s q := funext fun q => by
    rw [h q, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  refine ⟨h' ▸ undetected_xor hl.1 (undetected_stab ho hs), fun hn => hl.2 ?_⟩
  rw [show e = fun q => e' q ^^ s q from funext h]
  exact stab_xor hn hs

/-! ## Reduced weight and the general bound -/

theorem flips_filter (T : Tanner E C Q) (P : E → Bool) (q : Q) :
    flips ((T.elems.filter P).map T.qub) q = par T.elems fun e => P e && decide (T.qub e = q) := by
  unfold flips
  rw [par_map, par_filter]

theorem length_filter {α : Type} (l : List α) (P : α → Bool) :
    (l.filter P).length = sum l fun a => ind (P a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show _ = ind (P a) + sum l _
    cases h : P a with
    | true => rw [List.filter_cons_of_pos h, List.length_cons, ih, Nat.add_comm]; rfl
    | false => rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true), ih]; exact (Nat.zero_add _).symm

theorem half_of_add {a b w : Nat} (h : a + b ≤ w) : a ≤ w / 2 ∨ b ≤ w / 2 := by
  rcases Nat.lt_or_ge (w / 2) a with h1 | h1
  · rcases Nat.lt_or_ge (w / 2) b with h2 | h2
    · have h3 := Nat.div_add_mod w 2
      have h4 : w % 2 < 2 := Nat.mod_lt _ (by decide)
      have h3 := Nat.le_of_eq h3.symm
      generalize w / 2 = u, w % 2 = r at *
      exact absurd (show 0 < 0 by lin [h1, h2, h, h3, h4]) (Nat.lt_irrefl 0)
    · exact Or.inr h2
  · exact Or.inl h1

/-- **Reduced hook weight.**  If the check has at most `w` gates, a hook error equals an error on at most
`⌊w/2⌋` data qubits, up to multiplication by the check itself. -/
theorem hook_reduced (T : Tanner E C Q) (τ : E → Nat) (k : Bool) (c : C) {w : Nat} (hw : T.checkDeg k c ≤ w)
    (t : Nat) : ∃ (F : List Q) (b : Bool), F.length ≤ w / 2 ∧
      ∀ q, suffix T τ k c t q = (flips F q ^^ (b && row T k c q)) := by
  let early : E → Bool := fun e => (decide (T.kind e = k) && decide (T.chk e = c)) && !decide (t ≤ τ e)
  have hsum : ((T.elems.filter (lateGate T τ k c t)).map T.qub).length +
      ((T.elems.filter early).map T.qub).length ≤ w := by
    rw [List.length_map, List.length_map, length_filter, length_filter, ← sum_add]
    refine Nat.le_trans (Nat.le_of_eq (sum_ext fun e => ?_)) hw
    show ind (_ && decide (t ≤ τ e)) + ind (_ && !decide (t ≤ τ e)) = _
    generalize decide (t ≤ τ e) = b, (decide (T.kind e = k) && decide (T.chk e = c)) = a
    revert a b; decide
  rcases half_of_add hsum with h | h
  · refine ⟨_, false, h, fun q => ?_⟩
    rw [Bool.false_and, Bool.xor_false, flips_filter]; rfl
  · refine ⟨_, true, h, fun q => ?_⟩
    rw [Bool.true_and, flips_filter]
    unfold suffix row trail
    rw [← par_xor]
    refine par_ext fun e => ?_
    show ((_ && decide (t ≤ τ e)) && _) = (((_ && !decide (t ≤ τ e)) && _) ^^ _)
    generalize decide (t ≤ τ e) = b, (decide (T.kind e = k) && decide (T.chk e = c)) = a,
      decide (T.qub e = q) = d
    revert a b d; decide

/-- **The general bound.**  In a CSS code of distance at least `d` whose `k`-checks have at most `w ≥ 2`
gates, every schedule needs at least `d / ⌊w/2⌋` faults to cause a logical error: `d ≤ ⌊w/2⌋ · |F|`. -/
theorem hook_distance_bound {T : Tanner E C Q} (ho : T.Orth) {k : Bool} {d w : Nat} (hw2 : 2 ≤ w)
    (hw : ∀ c, T.checkDeg k c ≤ w) (hd : DistGe T k d) (τ : E → Nat) (F : List (Fault C Q))
    (hF : Logical T k (err T τ k F)) : d ≤ w / 2 * F.length := by
  have one : 1 ≤ w / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr hw2
  have red : ∀ F : List (Fault C Q), ∃ (G : List Q) (s : Q → Bool), G.length ≤ w / 2 * F.length ∧ Stab T k s ∧
      ∀ q, err T τ k F q = (flips G q ^^ s q) := by
    intro F
    induction F with
    | nil => exact ⟨[], _, Nat.zero_le _, stab_zero T k, fun _ => rfl⟩
    | cons f F ih =>
      obtain ⟨G, s, h1, h2, h3⟩ := ih
      obtain ⟨G', s', h1', h2', h3'⟩ : ∃ (G : List Q) (s : Q → Bool), G.length ≤ w / 2 ∧ Stab T k s ∧
          ∀ q, f.vec T τ k q = (flips G q ^^ s q) := by
        cases f with
        | data p =>
          refine ⟨[p], _, one, stab_zero T k, fun q => ?_⟩
          unfold flips
          rw [par_cons, par_nil, Bool.xor_false, Bool.xor_false]; rfl
        | hook c t =>
          obtain ⟨G, b, h1, h2⟩ := hook_reduced T τ k c (hw c) t
          refine ⟨G, fun q => b && row T k c q, h1, ?_, h2⟩
          cases b
          · exact stab_zero T k
          · exact stab_row T k c
      refine ⟨G' ++ G, _, ?_, stab_xor h2' h2, fun q => ?_⟩
      · rw [List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm]
        exact Nat.add_le_add h1 h1'
      · show par (f :: F) _ = _
        rw [par_cons, h3']
        show (_ ^^ err T τ k F q) = _
        rw [h3]
        unfold flips
        rw [par_append]; exact xor_swap _ _ _ _
  obtain ⟨G, s, h1, h2, h3⟩ := red F
  exact Nat.le_trans (hd G (logical_congr ho h2 h3 hF)) h1

/-- **The general bound as an effective distance.**  It is at least `⌈d / ⌊w/2⌋⌉`. -/
theorem hook_effective_distance {T : Tanner E C Q} (ho : T.Orth) {k : Bool} {d w : Nat} (hw2 : 2 ≤ w)
    (hw : ∀ c, T.checkDeg k c ≤ w) (hd : DistGe T k d) (τ : E → Nat) :
    EffGe T τ k ((d + (w / 2 - 1)) / (w / 2)) := by
  intro F hF
  have h := hook_distance_bound ho hw2 hw hd τ F hF
  have one : 1 ≤ w / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr hw2
  revert h one
  generalize w / 2 = u
  intro h one
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul one).mpr ?_)
  rw [Nat.succ_mul, Nat.mul_comm]
  exact Nat.add_lt_add_of_le_of_lt h (Nat.sub_lt one Nat.one_pos)

/-! ## A criterion for no loss of distance -/

/-- **Hook-safe schedules keep the distance.**  Suppose that for every nontrivial logical operator `e` of
type `k` there are `d` sets of data qubits, each meeting `e` in an odd number of qubits, such that every
single fault of the schedule meets at most one of them oddly.  Then the effective distance is at least
`d`. -/
theorem hook_safe_preserves_distance {T : Tanner E C Q} {τ : E → Nat} {k : Bool} {d : Nat}
    (h : ∀ e, Logical T k e → ∃ M : Fin d → List Q, (∀ i, par (M i) e = true) ∧
      ∀ (f : Fault C Q) (i j : Fin d), par (M i) (f.vec T τ k) = true → par (M j) (f.vec T τ k) = true → i = j) :
    EffGe T τ k d := by
  intro F hF
  obtain ⟨M, h1, h2⟩ := h _ hF
  have h3 : ∀ i, 1 ≤ sum F fun f => ind (par (M i) (f.vec T τ k)) := by
    intro i
    have h := h1 i
    unfold err at h
    rw [par_comm] at h
    obtain ⟨f, hf, hp⟩ := exists_of_par h
    refine Nat.le_trans (Nat.le_of_eq (ind_true ?_).symm) (le_sum_of_mem hf fun f => ind (par (M i) (f.vec T τ k)))
    exact hp
  have h4 := sum_le (l := fins d) fun i _ => h3 i
  rw [sum_const, length_fins, Nat.mul_one, sum_comm] at h4
  refine Nat.le_trans h4 (Nat.le_trans (sum_le (g := fun _ => 1) fun f _ => ?_) ?_)
  · exact sum_ind_le_one (nodup_fins d) _ fun i j _ _ hi hj => h2 f i j hi hj
  · rw [sum_const, Nat.mul_one]; exact Nat.le_refl _

end

end QldpcHook
