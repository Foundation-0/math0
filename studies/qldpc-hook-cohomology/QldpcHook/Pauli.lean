import QldpcHook.IntSum
import QldpcHook.Base.Local
import QldpcHook.Base.Holonomy

/-!
# Pauli propagation through CNOT circuits

A Pauli operator, up to phase, is a pair of bit vectors `(x, z)` on the wires.  Conjugation by a CNOT
gate copies the X part from control to target and the Z part from target to control.  This file runs the
check circuit of a Tanner graph on Pauli operators and computes its action exactly.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

/-- A Pauli operator modulo phase: the wires with an X factor and the wires with a Z factor. -/
structure Pauli (W : Type) where
  x : W → Bool
  z : W → Bool

namespace Pauli
variable {W : Type}

/-- The product of two Pauli operators, modulo phase. -/
def mul (P R : Pauli W) : Pauli W := ⟨fun w => P.x w ^^ R.x w, fun w => P.z w ^^ R.z w⟩

/-- Conjugation by a CNOT with control `c` and target `t`. -/
def cnot [DecidableEq W] (c t : W) (P : Pauli W) : Pauli W :=
  ⟨fun w => P.x w ^^ (decide (w = t) && P.x c), fun w => P.z w ^^ (decide (w = c) && P.z t)⟩

/-- The symplectic form over a list of wires: `false` exactly when the operators commute. -/
def symp (ws : List W) (P R : Pauli W) : Bool := par ws fun w => (P.x w && R.z w) ^^ (P.z w && R.x w)

/-- A CNOT is a symplectic map. -/
theorem symp_cnot [DecidableEq W] {ws : List W} (hn : ws.Nodup) {c t : W} (hc : c ∈ ws) (ht : t ∈ ws)
    (hct : c ≠ t) (P R : Pauli W) : symp ws (cnot c t P) (cnot c t R) = symp ws P R := by
  have e : ∀ w, ((cnot c t P).x w && (cnot c t R).z w ^^ (cnot c t P).z w && (cnot c t R).x w) =
      ((P.x w && R.z w ^^ P.z w && R.x w) ^^
        ((decide (w = t) && (P.x c && R.z t ^^ P.z t && R.x c)) ^^
          (decide (w = c) && (P.x c && R.z t ^^ P.z t && R.x c)))) := by
    intro w
    show ((P.x w ^^ (decide (w = t) && P.x c)) && (R.z w ^^ (decide (w = c) && R.z t)) ^^
      (P.z w ^^ (decide (w = c) && P.z t)) && (R.x w ^^ (decide (w = t) && R.x c))) = _
    by_cases h1 : w = t
    · subst h1
      rw [decide_eq_true rfl, decide_eq_false hct.symm]
      generalize P.x w = a, P.z w = b, R.x w = d, R.z w = e, P.x c = f, R.x c = g
      revert a b d e f g; decide
    · by_cases h2 : w = c
      · subst h2
        rw [decide_eq_true rfl, decide_eq_false h1]
        generalize P.x w = a, P.z w = b, R.x w = d, R.z w = e, P.z t = f, R.z t = g
        revert a b d e f g; decide
      · rw [decide_eq_false h1, decide_eq_false h2]
        generalize P.x w = a, P.z w = b, R.x w = d, R.z w = e
        revert a b d e; simp only [Bool.false_and, Bool.xor_false, implies_true]
  have h1 : par ws (fun w => decide (w = t) && (P.x c && R.z t ^^ P.z t && R.x c)) =
      (P.x c && R.z t ^^ P.z t && R.x c) := by
    rw [par_single hn ht fun b _ hb => by rw [decide_eq_false hb, Bool.false_and], decide_eq_true rfl,
      Bool.true_and]
  have h2 : par ws (fun w => decide (w = c) && (P.x c && R.z t ^^ P.z t && R.x c)) =
      (P.x c && R.z t ^^ P.z t && R.x c) := by
    rw [par_single hn hc fun b _ hb => by rw [decide_eq_false hb, Bool.false_and], decide_eq_true rfl,
      Bool.true_and]
  refine (par_ext e).trans ((par_xor ws _ _).trans ?_)
  rw [par_xor ws (fun w => decide (w = t) && _) (fun w => decide (w = c) && _), h1, h2, Bool.xor_self,
    Bool.xor_false]
  rfl

end Pauli

/-- The wires of a check circuit: data qubits, and one ancilla for each X-check (`anc true x`) and each
Z-check (`anc false z`). -/
inductive Wire (C Q : Type) : Type
  | data (q : Q)
  | anc (k : Bool) (c : C)
  deriving DecidableEq

section
variable {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q]

/-- The gate of an edge: X-check ancillas control their data qubits, and data qubits control their
Z-check ancillas. -/
def gate (T : Tanner E C Q) (e : E) (P : Pauli (Wire C Q)) : Pauli (Wire C Q) :=
  if T.kind e = true then P.cnot (.anc true (T.chk e)) (.data (T.qub e))
  else P.cnot (.data (T.qub e)) (.anc false (T.chk e))

/-- The circuit that applies the gates of the list `L` in order. -/
def run (T : Tanner E C Q) (L : List E) (P : Pauli (Wire C Q)) : Pauli (Wire C Q) :=
  L.foldl (fun P e => gate T e P) P

/-- One component of a gate: with `k = true` the action on X parts, with `k = false` on Z parts.  Errors
of type `k` flow from `k`-ancillas to data and from data to ancillas of the other kind. -/
def step (T : Tanner E C Q) (k : Bool) (e : E) (v : Wire C Q → Bool) (w : Wire C Q) : Bool :=
  v w ^^ (if T.kind e = k then decide (w = .data (T.qub e)) && v (.anc k (T.chk e))
    else decide (w = .anc (!k) (T.chk e)) && v (.data (T.qub e)))

theorem gate_eq (T : Tanner E C Q) (e : E) (P : Pauli (Wire C Q)) :
    gate T e P = ⟨step T true e P.x, step T false e P.z⟩ := by
  unfold gate step
  cases h : T.kind e
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte, Bool.true_eq_false]; rfl

/-- One component of a circuit. -/
def flow (T : Tanner E C Q) (k : Bool) (L : List E) (v : Wire C Q → Bool) : Wire C Q → Bool :=
  L.foldl (fun v e => step T k e v) v

theorem run_eq (T : Tanner E C Q) (L : List E) (P : Pauli (Wire C Q)) :
    run T L P = ⟨flow T true L P.x, flow T false L P.z⟩ := by
  induction L generalizing P with
  | nil => rfl
  | cons e L ih =>
    show run T L (gate T e P) = _
    rw [ih, gate_eq]; rfl

/-- A single error of the given kind on one wire. -/
def spot {W : Type} [DecidableEq W] (w : W) (u : W) : Bool := decide (u = w)

theorem step_xor (T : Tanner E C Q) (k : Bool) (e : E) (v v' : Wire C Q → Bool) :
    step T k e (fun w => v w ^^ v' w) = fun w => step T k e v w ^^ step T k e v' w := by
  funext w
  unfold step
  by_cases h : T.kind e = k
  · simp only [h, ↓reduceIte, Bool.and_xor_distrib_left]; exact xor_swap _ _ _ _
  · simp only [h, ↓reduceIte, Bool.and_xor_distrib_left]; exact xor_swap _ _ _ _

/-- Circuits act linearly. -/
theorem flow_xor (T : Tanner E C Q) (k : Bool) (L : List E) (v v' : Wire C Q → Bool) :
    flow T k L (fun w => v w ^^ v' w) = fun w => flow T k L v w ^^ flow T k L v' w := by
  induction L generalizing v v' with
  | nil => rfl
  | cons e L ih => show flow T k L (step T k e _) = _; rw [step_xor, ih]; rfl

theorem flow_zero (T : Tanner E C Q) (k : Bool) (L : List E) : flow T k L (fun _ => false) = fun _ => false := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    show flow T k L (step T k e _) = _
    have : step T k e (fun _ => false) = fun _ => false := by
      funext w; unfold step; simp only [Bool.and_false, ite_self, Bool.xor_false]
    rw [this, ih]

theorem flow_and (T : Tanner E C Q) (k : Bool) (L : List E) (b : Bool) (v : Wire C Q → Bool) :
    flow T k L (fun w => b && v w) = fun w => b && flow T k L v w := by
  cases b
  · simp only [Bool.false_and]; exact flow_zero T k L
  · simp only [Bool.true_and]

/-- An error on the ancilla of a check of the other kind stays where it is. -/
theorem flow_sink (T : Tanner E C Q) (k : Bool) (L : List E) (c : C) :
    flow T k L (spot (.anc (!k) c)) = spot (.anc (!k) c) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    show flow T k L (step T k e _) = _
    have : step T k e (spot (.anc (!k) c)) = spot (.anc (!k) c) := by
      funext w
      unfold step spot
      have h1 : ¬ (Wire.anc k (T.chk e) : Wire C Q) = .anc (!k) c := fun h => by
        cases k <;> exact absurd (Wire.anc.inj h).1 (by decide)
      have h2 : ¬ (Wire.data (T.qub e) : Wire C Q) = .anc (!k) c := fun h => by cases h
      simp only [h1, h2, decide_false, Bool.and_false, ite_self, Bool.xor_false]
    rw [this, ih]

/-- An error on a data qubit spreads to the ancillas of the other kind that touch it later. -/
theorem flow_data (T : Tanner E C Q) (k : Bool) (L : List E) (q : Q) :
    flow T k L (spot (.data q)) = fun w => spot (.data q) w ^^
      par L fun f => (decide (T.kind f ≠ k) && decide (T.qub f = q)) && decide (w = .anc (!k) (T.chk f)) := by
  induction L with
  | nil => funext w; exact (Bool.xor_false _).symm
  | cons e L ih =>
    show flow T k L (step T k e _) = _
    have : step T k e (spot (.data q)) = fun w => spot (.data q) w ^^
        ((decide (T.kind e ≠ k) && decide (T.qub e = q)) && spot (.anc (!k) (T.chk e)) w) := by
      funext w
      unfold step
      by_cases h : T.kind e = k
      · have h1 : ¬ (Wire.anc k (T.chk e) : Wire C Q) = .data q := fun h => by cases h
        simp only [h, ↓reduceIte, spot, h1, decide_false, Bool.and_false, ne_eq, not_true_eq_false,
          Bool.false_and]
      · have h1 : (Wire.data (T.qub e) : Wire C Q) = .data q ↔ T.qub e = q :=
          ⟨fun h => Wire.data.inj h, fun h => by rw [h]⟩
        simp only [h, ↓reduceIte, spot, h1, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
        rw [Bool.and_comm]
    rw [this, flow_xor, flow_and, ih, flow_sink]
    funext w
    rw [par_cons, Bool.xor_assoc, Bool.xor_comm (par L _)]; rfl

/-- The parity of the pairs `e, f` in `L`, `e` before `f`, that lead from the `k`-check `a` through a
data qubit to the check `c` of the other kind. -/
def cross (T : Tanner E C Q) (k : Bool) (a c : C) : List E → Bool
  | [] => false
  | e :: L => ((decide (T.kind e = k) && decide (T.chk e = a)) &&
      par L (fun f => (decide (T.kind f ≠ k) && decide (T.qub f = T.qub e)) && decide (T.chk f = c))) ^^ cross T k a c L

/-- The data error left by an error on the ancilla of the `k`-check `a`: one factor for every later gate
of `a`. -/
def trail (T : Tanner E C Q) (k : Bool) (a : C) (L : List E) (q : Q) : Bool :=
  par L fun e => (decide (T.kind e = k) && decide (T.chk e = a)) && decide (T.qub e = q)

/-- **Exact propagation from an ancilla.**  An error of type `k` on the ancilla of the `k`-check `a`
stays there, reaches the data qubits as `trail`, and reaches the ancilla of a check `c` of the other kind
exactly when the number of pairs counted by `cross` is odd. -/
theorem flow_anc (T : Tanner E C Q) (k : Bool) (L : List E) (a : C) :
    flow T k L (spot (.anc k a)) = fun w => match w with
      | .data q => trail T k a L q
      | .anc l c => if l = k then decide (c = a) else cross T k a c L := by
  induction L with
  | nil =>
    funext w
    cases w with
    | data q => rfl
    | anc l c =>
      show decide ((Wire.anc l c : Wire C Q) = .anc k a) = _
      by_cases h : l = k
      · simp only [h, ↓reduceIte, Wire.anc.injEq, true_and]
      · simp only [h, ↓reduceIte, Wire.anc.injEq, false_and, decide_false]; rfl
  | cons e L ih =>
    show flow T k L (step T k e _) = _
    have : step T k e (spot (.anc k a)) = fun w => spot (.anc k a) w ^^
        ((decide (T.kind e = k) && decide (T.chk e = a)) && spot (.data (T.qub e)) w) := by
      funext w
      unfold step
      by_cases h : T.kind e = k
      · simp only [h, ↓reduceIte, spot, Wire.anc.injEq, true_and, decide_true, Bool.true_and]
        rw [Bool.and_comm]
      · have h1 : ¬ (Wire.data (T.qub e) : Wire C Q) = .anc k a := fun h => by cases h
        simp only [h, ↓reduceIte, spot, h1, decide_false, Bool.and_false, Bool.false_and]
    rw [this, flow_xor, flow_and, ih, flow_data]
    funext w
    cases w with
    | data q =>
      show (trail T k a L q ^^ (_ && (decide ((Wire.data q : Wire C Q) = .data (T.qub e)) ^^ _))) = trail T k a (e :: L) q
      rw [par_false fun f _ => by
        have : ¬ (Wire.data q : Wire C Q) = .anc (!k) (T.chk f) := fun h => by cases h
        rw [decide_eq_false this, Bool.and_false]]
      unfold trail
      rw [par_cons, Bool.xor_false, Bool.xor_comm]
      have : decide ((Wire.data q : Wire C Q) = .data (T.qub e)) = decide (T.qub e = q) :=
        decide_eq_decide.mpr ⟨fun h => (Wire.data.inj h).symm, fun h => by rw [h]⟩
      rw [this]
    | anc l c =>
      show ((if l = k then decide (c = a) else cross T k a c L) ^^
        (_ && (decide ((Wire.anc l c : Wire C Q) = .data (T.qub e)) ^^ _))) = _
      have h0 : ¬ (Wire.anc l c : Wire C Q) = .data (T.qub e) := fun h => by cases h
      rw [decide_eq_false h0, Bool.false_xor]
      by_cases h : l = k
      · subst h
        rw [par_false fun f _ => by
          have : ¬ (Wire.anc l c : Wire C Q) = .anc (!l) (T.chk f) := fun h => by
            cases l <;> exact absurd (Wire.anc.inj h).1 (by decide)
          rw [decide_eq_false this, Bool.and_false]]
        simp only [↓reduceIte, Bool.and_false, Bool.xor_false]
      · have hl : l = !k := by revert h; cases l <;> cases k <;> decide
        simp only [h, ↓reduceIte]
        rw [Bool.xor_comm]
        refine congrArg (fun x => ((decide (T.kind e = k) && decide (T.chk e = a)) && x) ^^ cross T k a c L)
          (par_ext fun f => congrArg ((decide (T.kind f ≠ k) && decide (T.qub f = T.qub e)) && ·) ?_)
        exact decide_eq_decide.mpr ⟨fun h => (Wire.anc.inj h).2.symm, fun h => by rw [hl, h]⟩

end

end QldpcHook
