import QldpcHook.Pauli

/-!
# The check circuit of a schedule

The gates of a schedule are applied round by round.  The circuit is correct, meaning that it maps every
ancilla operator `X_a` to `X_a S_a` and every `Z_b` to `Z_b S_b`, exactly when the code is a CSS code and
the schedule satisfies the parity rule `Commutes`.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

section
variable {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q]

/-- The gates of round `i`. -/
def layer (T : Tanner E C Q) (τ : E → Nat) (i : Nat) : List E := T.elems.filter fun e => decide (τ e = i)

/-- The gates of the `n` rounds `t, …, t + n - 1`, in order. -/
def rounds (T : Tanner E C Q) (τ : E → Nat) : Nat → Nat → List E
  | _, 0 => []
  | t, n + 1 => layer T τ t ++ rounds T τ (t + 1) n

/-- The whole circuit of a schedule of depth `D`. -/
def circuit (T : Tanner E C Q) (τ : E → Nat) (D : Nat) : List E := rounds T τ 0 D

theorem rounds_add (T : Tanner E C Q) (τ : E → Nat) (t m n : Nat) :
    rounds T τ t (m + n) = rounds T τ t m ++ rounds T τ (t + m) n := by
  induction m generalizing t with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    show layer T τ t ++ rounds T τ (t + 1) (m + n) = (layer T τ t ++ rounds T τ (t + 1) m) ++ _
    rw [ih, List.append_assoc, Nat.add_assoc t 1 m, Nat.add_comm 1 m]

theorem mem_layer {T : Tanner E C Q} {τ : E → Nat} {i : Nat} {e : E} : e ∈ layer T τ i ↔ τ e = i := by
  unfold layer
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨T.complete e, h⟩⟩

theorem mem_rounds {T : Tanner E C Q} {τ : E → Nat} {t n : Nat} {e : E} (h : e ∈ rounds T τ t n) :
    t ≤ τ e := by
  induction n generalizing t with
  | zero => exact absurd h List.not_mem_nil
  | succ n ih =>
    rcases List.mem_append.mp h with h | h
    · exact Nat.le_of_eq (mem_layer.mp h).symm
    · exact Nat.le_of_succ_le (ih h)

theorem pairwise_rounds (T : Tanner E C Q) (τ : E → Nat) (t n : Nat) :
    (rounds T τ t n).Pairwise fun e f => τ e ≤ τ f := by
  have const : ∀ (l : List E) (i : Nat), (∀ e, e ∈ l → τ e = i) → l.Pairwise fun e f => τ e ≤ τ f := by
    intro l i h
    induction l with
    | nil => exact List.Pairwise.nil
    | cons e l ih =>
      refine List.Pairwise.cons (fun f hf => ?_) (ih fun f hf => h f (List.mem_cons_of_mem _ hf))
      rw [h e (List.mem_cons_self ..), h f (List.mem_cons_of_mem _ hf)]
      exact Nat.le_refl i
  have app : ∀ (l r : List E), (l.Pairwise fun e f => τ e ≤ τ f) → (r.Pairwise fun e f => τ e ≤ τ f) →
      (∀ e, e ∈ l → ∀ f, f ∈ r → τ e ≤ τ f) → (l ++ r).Pairwise fun e f => τ e ≤ τ f := by
    intro l r hl hr h
    induction hl with
    | nil => exact hr
    | cons ha _ ih =>
      refine List.Pairwise.cons (fun f hf => ?_) (ih fun e he => h e (List.mem_cons_of_mem _ he))
      rcases List.mem_append.mp hf with hf | hf
      · exact ha f hf
      · exact h _ (List.mem_cons_self ..) f hf
  induction n generalizing t with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    refine app _ _ (const _ t fun e he => mem_layer.mp he) (ih (t + 1)) fun e he f hf => ?_
    rw [mem_layer.mp he]; exact Nat.le_of_succ_le (mem_rounds hf)

theorem par_filter {α : Type} (l : List α) (R P : α → Bool) :
    par (l.filter R) P = par l fun a => R a && P a := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [par_cons]
    cases h : R a with
    | true => rw [List.filter_cons_of_pos h, par_cons, ih, Bool.true_and]
    | false =>
      rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true), ih, Bool.false_and, Bool.false_xor]

/-- A parity over some rounds is a parity over all edges with those rounds. -/
theorem par_rounds (T : Tanner E C Q) (τ : E → Nat) (t n : Nat) (P : E → Bool) :
    par (rounds T τ t n) P = par T.elems fun e => decide (t ≤ τ e ∧ τ e < t + n) && P e := by
  induction n generalizing t with
  | zero =>
    refine (par_false fun e _ => ?_).symm
    rw [decide_eq_false fun h => Nat.lt_irrefl t (Nat.lt_of_le_of_lt h.1 h.2), Bool.false_and]
  | succ n ih =>
    show par (layer T τ t ++ _) P = _
    unfold layer
    rw [par_append, par_filter, ih, ← par_xor]
    refine par_ext fun e => ?_
    by_cases h : τ e = t
    · have h1 : t ≤ τ e ∧ τ e < t + (n + 1) := by
        rw [h]; exact ⟨Nat.le_refl t, Nat.lt_add_of_pos_right (Nat.succ_pos n)⟩
      have h2 : ¬ (t + 1 ≤ τ e ∧ τ e < t + 1 + n) := fun h' => by
        rw [h] at h'; exact Nat.not_succ_le_self t h'.1
      rw [decide_eq_true h, decide_eq_true h1, decide_eq_false h2, Bool.false_and, Bool.xor_false]
    · have h1 : (t + 1 ≤ τ e ∧ τ e < t + 1 + n) ↔ (t ≤ τ e ∧ τ e < t + (n + 1)) := by
        rw [Nat.add_assoc t 1 n, Nat.add_comm 1 n]
        exact ⟨fun h' => ⟨Nat.le_of_succ_le h'.1, h'.2⟩,
          fun h' => ⟨Nat.lt_of_le_of_ne h'.1 fun e => h e.symm, h'.2⟩⟩
      rw [decide_eq_false h, decide_eq_decide.mpr h1, Bool.false_and, Bool.false_xor]

theorem par_circuit {T : Tanner E C Q} {τ : E → Nat} {D : Nat} (hD : Depth τ D) (P : E → Bool) :
    par (circuit T τ D) P = par T.elems P := by
  refine (par_rounds T τ 0 D P).trans (par_ext fun e => ?_)
  rw [decide_eq_true ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hD e⟩, Bool.true_and]

/-- Two gates of different kind on one data qubit. -/
def Meet (T : Tanner E C Q) (k : Bool) (a c : C) (e f : E) : Bool :=
  (decide (T.kind e = k) && decide (T.chk e = a)) &&
    ((decide (T.kind f ≠ k) && decide (T.qub f = T.qub e)) && decide (T.chk f = c))

/-- In a list sorted by round, `cross` counts pairs by their rounds. -/
theorem cross_sorted (T : Tanner E C Q) (τ : E → Nat) (k : Bool) (a c : C) {L : List E}
    (hs : L.Pairwise fun e f => τ e ≤ τ f) (hne : ∀ e f, Meet T k a c e f = true → τ e ≠ τ f) :
    cross T k a c L = par L fun e => par L fun f => Meet T k a c e f && decide (τ e < τ f) := by
  induction hs with
  | nil => rfl
  | @cons e L h _ ih =>
    rw [par_cons, par_cons]
    have h0 : (Meet T k a c e e && decide (τ e < τ e)) = false := by
      rw [decide_eq_false (Nat.lt_irrefl _), Bool.and_false]
    have h1 : par L (fun f => Meet T k a c e f && decide (τ e < τ f)) = par L (Meet T k a c e) := by
      refine par_congr fun f hf => ?_
      cases hm : Meet T k a c e f
      · rfl
      · rw [Bool.true_and]; exact decide_eq_true (Nat.lt_of_le_of_ne (h f hf) (hne e f hm))
    have h2 : par L (fun e' => par (e :: L) fun f => Meet T k a c e' f && decide (τ e' < τ f)) =
        par L (fun e' => par L fun f => Meet T k a c e' f && decide (τ e' < τ f)) := by
      refine par_congr fun e' he' => ?_
      rw [par_cons, decide_eq_false (Nat.not_lt.mpr (h e' he')), Bool.and_false, Bool.false_xor]
    rw [h0, h1, h2, Bool.false_xor, ← ih]
    show _ = (par L (fun f => (decide (T.kind e = k) && decide (T.chk e = a)) &&
      ((decide (T.kind f ≠ k) && decide (T.qub f = T.qub e)) && decide (T.chk f = c))) ^^ cross T k a c L)
    rw [par_and]
    rfl

/-- `Proper` gives different rounds to the gates at a data qubit. -/
theorem meet_ne {T : Tanner E C Q} {τ : E → Nat} (hp : T.Proper τ) {k : Bool} {a c : C} {e f : E}
    (h : Meet T k a c e f = true) : τ e ≠ τ f := by
  unfold Meet at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_iff] at h
  exact hp e f (fun he => h.2.1.1 (he ▸ h.1.1)) (Or.inr h.2.1.2.symm)

/-- The error that reaches the ancilla of `c` from the ancilla of `a`, for the full circuit. -/
theorem cross_circuit {T : Tanner E C Q} {τ : E → Nat} {D : Nat} (hp : T.Proper τ) (hD : Depth τ D)
    (k : Bool) (a c : C) : cross T k a c (circuit T τ D) =
      par T.elems fun e => par T.elems fun f => Meet T k a c e f && decide (τ e < τ f) := by
  refine (cross_sorted T τ k a c (L := circuit T τ D) (pairwise_rounds T τ 0 D) fun e f h => meet_ne hp h).trans ?_
  rw [par_circuit hD]
  exact par_ext fun e => par_circuit hD _

theorem meet_true (T : Tanner E C Q) (x z : C) (e f : E) : Meet T true x z e f = T.path x z e f := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [Tanner.path_iff]
  unfold Meet
  simp only [Bool.and_eq_true_iff, decide_eq_true_iff]
  exact ⟨fun h => ⟨h.1.1, Bool.eq_false_iff.mpr h.2.1.1, h.1.2, h.2.2, h.2.1.2.symm⟩,
    fun h => ⟨⟨h.1, h.2.2.1⟩, ⟨Bool.eq_false_iff.mp h.2.1, h.2.2.2.2.symm⟩, h.2.2.2.1⟩⟩

theorem meet_false (T : Tanner E C Q) (x z : C) (e f : E) : Meet T false z x f e = T.path x z e f := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [Tanner.path_iff]
  unfold Meet
  simp only [Bool.and_eq_true_iff, decide_eq_true_iff]
  exact ⟨fun h => ⟨Eq.mp (Bool.not_eq_false _) h.2.1.1, h.1.1, h.2.2, h.1.2, h.2.1.2⟩,
    fun h => ⟨⟨h.2.1, h.2.2.2.1⟩, ⟨fun h' => by rw [h.1] at h'; exact Bool.noConfusion h', h.2.2.2.2⟩, h.2.2.1⟩⟩

theorem cross_x {T : Tanner E C Q} {τ : E → Nat} {D : Nat} (hp : T.Proper τ) (hD : Depth τ D) (x z : C) :
    cross T true x z (circuit T τ D) = odd (T.xFirst τ x z) := by
  rw [cross_circuit hp hD, par_par]
  exact congrArg odd (sum_ext fun e => sum_ext fun f => by rw [meet_true])

/-- From a Z-ancilla to an X-ancilla: the shared qubits where the Z gate comes first. -/
theorem cross_z {T : Tanner E C Q} {τ : E → Nat} {D : Nat} (hp : T.Proper τ) (hD : Depth τ D) (x z : C) :
    (odd (T.xFirst τ x z) ^^ cross T false z x (circuit T τ D)) = odd (T.overlap x z) := by
  rw [cross_circuit hp hD, par_comm, par_par, ← odd_add]
  unfold Tanner.xFirst Tanner.overlap Tanner.count
  rw [← sum_add]
  refine congrArg odd (sum_ext fun e => ?_)
  rw [← sum_add]
  refine sum_ext fun f => ?_
  rw [meet_false]
  show ind (T.path x z e f && decide (τ e < τ f)) + ind (T.path x z e f && decide (τ f < τ e)) = _
  cases h : T.path x z e f
  · rfl
  · have hne : τ e ≠ τ f := meet_ne hp ((meet_true T x z e f).trans h)
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · rw [decide_eq_true h', decide_eq_false (Nat.lt_asymm h')]; rfl
    · rw [decide_eq_true h', decide_eq_false (Nat.lt_asymm h')]; rfl

/-! ## The circuit criterion -/

/-- The data support of a check, reduced modulo two: the row of `H_X` (`k = true`) or `H_Z`. -/
def row (T : Tanner E C Q) (k : Bool) (a : C) (q : Q) : Bool := trail T k a T.elems q

/-- The Pauli operator with X part `v` (`k = true`) or Z part `v` (`k = false`). -/
def pauliOf {W : Type} (k : Bool) (v : W → Bool) : Pauli W :=
  ⟨fun w => k && v w, fun w => !k && v w⟩

/-- `X` on the ancilla of an X-check or `Z` on the ancilla of a Z-check. -/
def ancOp (k : Bool) (a : C) : Pauli (Wire C Q) := pauliOf k (spot (.anc k a))

/-- The stabilizer of the `k`-check `a`, acting on the data qubits. -/
def stabOp (T : Tanner E C Q) (k : Bool) (a : C) : Pauli (Wire C Q) :=
  pauliOf k fun w => match w with
    | .data q => row T k a q
    | .anc _ _ => false

/-- The circuit measures all checks: every ancilla operator picks up its own stabilizer and nothing
else.  In particular no ancilla is entangled with another ancilla. -/
def Extracts (T : Tanner E C Q) (L : List E) : Prop :=
  ∀ k a, run T L (ancOp k a) = (ancOp k a).mul (stabOp T k a)

theorem run_pauliOf (T : Tanner E C Q) (L : List E) (k : Bool) (v : Wire C Q → Bool) :
    run T L (pauliOf k v) = pauliOf k (flow T k L v) := by
  rw [run_eq]
  unfold pauliOf
  cases k
  · simp only [Bool.false_and, Bool.not_false, Bool.true_and, flow_zero]
  · simp only [Bool.not_true, Bool.false_and, Bool.true_and, flow_zero]

theorem pauliOf_inj {W : Type} {k : Bool} {v v' : W → Bool} : pauliOf k v = pauliOf k v' ↔ v = v' := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  unfold pauliOf at h
  cases k
  · have := (Pauli.mk.inj h).2; simpa only [Bool.not_false, Bool.true_and] using this
  · have := (Pauli.mk.inj h).1; simpa only [Bool.true_and] using this

theorem pauliOf_mul {W : Type} (k : Bool) (v v' : W → Bool) :
    (pauliOf k v).mul (pauliOf k v') = pauliOf k fun w => v w ^^ v' w := by
  unfold pauliOf Pauli.mul
  simp only [Bool.and_xor_distrib_left]

/-- A circuit of the right depth is correct exactly when no error passes between ancillas. -/
theorem extracts_iff_cross {T : Tanner E C Q} {τ : E → Nat} {D : Nat} (hD : Depth τ D) :
    Extracts T (circuit T τ D) ↔ ∀ k a c, cross T k a c (circuit T τ D) = false := by
  have key : ∀ k a, run T (circuit T τ D) (ancOp k a) = (ancOp k a).mul (stabOp T k a) ↔
      ∀ c, cross T k a c (circuit T τ D) = false := by
    intro k a
    unfold ancOp stabOp
    rw [run_pauliOf, pauliOf_mul, pauliOf_inj, flow_anc]
    constructor
    · intro h c
      have h := congrFun h (.anc (!k) c)
      have h1 : ¬ (!k) = k := by cases k <;> decide
      have h2 : ¬ (Wire.anc (!k) c : Wire C Q) = .anc k a := fun h => h1 (Wire.anc.inj h).1
      simp only [h1, ↓reduceIte, spot, h2, decide_false, Bool.xor_false] at h
      exact h
    · intro h
      funext w
      cases w with
      | data q =>
        have h2 : ¬ (Wire.data q : Wire C Q) = .anc k a := fun h => by cases h
        show trail T k a (circuit T τ D) q = (decide ((Wire.data q : Wire C Q) = .anc k a) ^^ row T k a q)
        rw [decide_eq_false h2, Bool.false_xor]
        exact par_circuit hD _
      | anc l c =>
        show (if l = k then decide (c = a) else _) = (decide ((Wire.anc l c : Wire C Q) = .anc k a) ^^ false)
        rw [Bool.xor_false]
        by_cases hl : l = k
        · simp only [hl, ↓reduceIte, Wire.anc.injEq, true_and]
        · simp only [hl, ↓reduceIte, Wire.anc.injEq, false_and, decide_false]
          exact h c
  exact ⟨fun h k a => (key k a).mp (h k a), fun h k a => (key k a).mpr (h k a)⟩

/-- **The circuit criterion.**  The check circuit of a collision-free schedule measures all checks
correctly, at the level of its exact action on Pauli operators, if and only if `H_X H_Zᵀ = 0` modulo two
and the schedule satisfies the parity rule. -/
theorem circuit_correct_iff {T : Tanner E C Q} {τ : E → Nat} {D : Nat} (hp : T.Proper τ) (hD : Depth τ D) :
    Extracts T (circuit T τ D) ↔ T.Orth ∧ T.Commutes τ := by
  rw [extracts_iff_cross hD]
  constructor
  · intro h
    have hx : ∀ x z, odd (T.xFirst τ x z) = false := fun x z => (cross_x hp hD x z).symm.trans (h true x z)
    refine ⟨fun x z => odd_false.mp ?_, fun x z => odd_false.mp (hx x z)⟩
    rw [← cross_z hp hD x z, hx, h false z x]; rfl
  · rintro ⟨ho, hc⟩ k a c
    cases k with
    | true => rw [cross_x hp hD]; exact odd_false.mpr (hc a c)
    | false =>
      have h := cross_z hp hD c a
      rwa [odd_false.mpr (hc c a), odd_false.mpr (ho c a), Bool.false_xor] at h

/-- Only the X half: no X error passes from an X-ancilla to a Z-ancilla exactly when the parity rule
holds. -/
theorem x_clean_iff {T : Tanner E C Q} {τ : E → Nat} {D : Nat} (hp : T.Proper τ) (hD : Depth τ D) :
    (∀ x z, cross T true x z (circuit T τ D) = false) ↔ T.Commutes τ :=
  ⟨fun h x z => odd_false.mp ((cross_x hp hD x z).symm.trans (h x z)),
    fun h x z => (cross_x hp hD x z).trans (odd_false.mpr (h x z))⟩

/-- **Circuits and holonomy.**  For every finite Tanner graph, finite group and voltage assignment: the
circuit of a pulled-back schedule measures all checks of the lifted code correctly if and only if every
holonomy fibre of the base has an even number of paths and an even number of X-first paths. -/
theorem circuit_commutes_iff_holonomy {G : Type} [FinGrp G] [DecidableEq G] {T : Tanner E C Q} (v : E → G)
    {τ : E → Nat} {D : Nat} (hp : T.Proper τ) (hD : Depth τ D) :
    Extracts (T.lift v) (circuit (T.lift v) (pull G τ) D) ↔
      ∀ x z k, T.fibre v x z k % 2 = 0 ∧ T.fibreX v τ x z k % 2 = 0 := by
  rw [circuit_correct_iff ((proper_lift_iff T v τ).mpr hp) fun p => hD p.1]
  exact holonomy_criterion T v τ

/-- A data error of type `k` on `q` reaches the ancilla of the check `c` of the other kind exactly when
`c` acts on `q`.  So each ancilla reports its syndrome bit. -/
theorem syndrome_exact {T : Tanner E C Q} {τ : E → Nat} {D : Nat} (hD : Depth τ D) (k : Bool) (q : Q) (c : C) :
    flow T k (circuit T τ D) (spot (.data q)) (.anc (!k) c) = row T (!k) c q := by
  rw [flow_data]
  show (decide ((Wire.anc (!k) c : Wire C Q) = .data q) ^^ _) = _
  have h0 : ¬ (Wire.anc (!k) c : Wire C Q) = .data q := fun h => by cases h
  rw [decide_eq_false h0, Bool.false_xor, par_circuit hD]
  unfold row trail
  refine par_ext fun e => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true_iff, decide_eq_true_iff, Wire.anc.injEq, true_and]
  have h : T.kind e ≠ k ↔ T.kind e = !k := by cases T.kind e <;> cases k <;> decide
  rw [h]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.symm⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.symm⟩⟩

end

end QldpcHook
