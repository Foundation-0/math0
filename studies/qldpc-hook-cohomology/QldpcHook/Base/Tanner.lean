import QldpcHook.Base.Group

/-!
# Tanner graphs, CNOT schedules and voltage lifts

A Tanner graph has edges of two kinds.  An `X` edge joins an X-check to a data qubit and a `Z` edge
joins a Z-check to a data qubit.  Parallel edges are allowed, as in protographs.  A schedule gives
every edge a round.
-/

namespace QldpcHolonomy

open FinGrp

/-- A finite Tanner graph with edge type `E`, check labels `C` and data qubits `Q`.  X-checks and
Z-checks may use the same labels; `kind e = true` means that `e` is an X edge. -/
structure Tanner (E C Q : Type) where
  kind : E → Bool
  chk : E → C
  qub : E → Q
  elems : List E
  nodup : elems.Nodup
  complete : ∀ e, e ∈ elems

section
variable {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q]

/-- `e` is an X edge at `x`, `f` is a Z edge at `z`, and both end at the same qubit: the two-step
path `x → q → z`. -/
def Tanner.path (T : Tanner E C Q) (x z : C) (e f : E) : Bool :=
  (T.kind e && !T.kind f) && ((decide (T.chk e = x) && decide (T.chk f = z)) && decide (T.qub e = T.qub f))

theorem Tanner.path_iff (T : Tanner E C Q) {x z : C} {e f : E} : T.path x z e f = true ↔
    T.kind e = true ∧ T.kind f = false ∧ T.chk e = x ∧ T.chk f = z ∧ T.qub e = T.qub f := by
  unfold Tanner.path
  simp only [Bool.and_eq_true_iff, decide_eq_true_iff, Bool.not_eq_true', and_assoc]

/-- The number of pairs of edges with property `P`. -/
def Tanner.count (T : Tanner E C Q) (P : E → E → Bool) : Nat :=
  sum T.elems fun e => sum T.elems fun f => ind (P e f)

/-- The number of shared data qubits of `x` and `z`, counted with multiplicity: this is the entry of
the integer matrix `H_X H_Zᵀ`. -/
def Tanner.overlap (T : Tanner E C Q) (x z : C) : Nat := T.count (T.path x z)

/-- The number of shared data qubits on which the X gate comes before the Z gate. -/
def Tanner.xFirst (T : Tanner E C Q) (τ : E → Nat) (x z : C) : Nat :=
  T.count fun e f => T.path x z e f && decide (τ e < τ f)

/-- CSS orthogonality: `H_X H_Zᵀ = 0` modulo 2. -/
def Tanner.Orth (T : Tanner E C Q) : Prop := ∀ x z, T.overlap x z % 2 = 0

/-- The schedule commutes: every X-check and Z-check have an even number of X-first shared qubits. -/
def Tanner.Commutes (T : Tanner E C Q) (τ : E → Nat) : Prop := ∀ x z, T.xFirst τ x z % 2 = 0

/-- Two edges meet at a check. -/
def Tanner.SameCheck (T : Tanner E C Q) (e f : E) : Prop := T.kind e = T.kind f ∧ T.chk e = T.chk f

/-- Two edges meet at a check or at a data qubit. -/
def Tanner.Touch (T : Tanner E C Q) (e f : E) : Prop := T.SameCheck e f ∨ T.qub e = T.qub f

/-- No qubit is in two gates of one round: a proper edge colouring. -/
def Tanner.Proper (T : Tanner E C Q) (τ : E → Nat) : Prop := ∀ e f, e ≠ f → T.Touch e f → τ e ≠ τ f

/-- No crosstalk: two gates of one round are never joined by an edge (or by a shared vertex, which is
the case `d = e`).  This is a strong edge colouring. -/
def Tanner.Strong (T : Tanner E C Q) (τ : E → Nat) : Prop :=
  ∀ e f, e ≠ f → (∃ d, T.Touch e d ∧ T.Touch d f) → τ e ≠ τ f

/-- No two edges are parallel. -/
def Tanner.Simple (T : Tanner E C Q) : Prop := ∀ e f, T.SameCheck e f → T.qub e = T.qub f → e = f

/-- A schedule that uses only rounds `0, …, D-1`. -/
def Depth (τ : E → Nat) (D : Nat) : Prop := ∀ e, τ e < D

/-- The number of edges at a check. -/
def Tanner.checkDeg (T : Tanner E C Q) (k : Bool) (c : C) : Nat :=
  sum T.elems fun e => ind (decide (T.kind e = k) && decide (T.chk e = c))

/-- The number of edges at a data qubit. -/
def Tanner.qubitDeg (T : Tanner E C Q) (q : Q) : Nat := sum T.elems fun e => ind (decide (T.qub e = q))

variable {G : Type} [FinGrp G] [DecidableEq G]

/-- The voltage lift: the edge `e` becomes the edges `(e, g)` from check `(chk e, g)` to data qubit
`(qub e, g · v e)`. -/
def Tanner.lift (T : Tanner E C Q) (v : E → G) : Tanner (E × G) (C × G) (Q × G) where
  kind := fun p => T.kind p.1
  chk := fun p => (T.chk p.1, p.2)
  qub := fun p => (T.qub p.1, p.2 * v p.1)
  elems := pairs T.elems FinGrp.elems
  nodup := nodup_pairs T.nodup FinGrp.nodup
  complete := fun _ => mem_pairs.mpr ⟨T.complete _, FinGrp.complete _⟩

/-- The pulled-back schedule: every lift of `e` keeps the round of `e`. -/
def pull (G : Type) (τ : E → Nat) (p : E × G) : Nat := τ p.1

/-- The holonomy (voltage) of the two-step path `x → q → z` through the edges `e` and `f`. -/
def hol (v : E → G) (e f : E) : G := v e * (v f)⁻¹ᵍ

/-- The number of paths from `x` to `z` with holonomy `k`. -/
def Tanner.fibre (T : Tanner E C Q) (v : E → G) (x z : C) (k : G) : Nat :=
  T.count fun e f => T.path x z e f && decide (hol v e f = k)

/-- The number of X-first paths from `x` to `z` with holonomy `k`. -/
def Tanner.fibreX (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (x z : C) (k : G) : Nat :=
  T.count fun e f => (T.path x z e f && decide (hol v e f = k)) && decide (τ e < τ f)

/-! ## Basic facts -/

theorem Tanner.count_congr (T : Tanner E C Q) {P R : E → E → Bool} (h : ∀ e f, P e f = true ↔ R e f = true) :
    T.count P = T.count R :=
  sum_ext fun e => sum_ext fun f => ind_congr (h e f)

theorem Tanner.touch_symm (T : Tanner E C Q) {e f : E} (h : T.Touch e f) : T.Touch f e :=
  h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) Eq.symm

theorem Tanner.touch_refl (T : Tanner E C Q) (e : E) : T.Touch e e := Or.inr rfl

/-- A crosstalk-free schedule is collision-free. -/
theorem Tanner.Strong.proper {T : Tanner E C Q} {τ : E → Nat} (h : T.Strong τ) : T.Proper τ :=
  fun e f hne ht => h e f hne ⟨e, T.touch_refl e, ht⟩

/-- Counting pairs of lifted edges between fixed lifted checks is counting pairs of base edges. -/
theorem Tanner.count_lift (T : Tanner E C Q) (v : E → G) (R : E × G → E × G → Bool) (x z : C) (g h : G) :
    (T.lift v).count (fun p q => (T.lift v).path (x, g) (z, h) p q && R p q) =
      T.count fun e f => (T.path x z e f && decide (hol v e f = g⁻¹ᵍ * h)) && R (e, g) (f, h) := by
  have key : ∀ e f (g' h' : G), (T.lift v).path (x, g) (z, h) (e, g') (f, h') = true ↔
      g' = g ∧ h' = h ∧ T.path x z e f = true ∧ hol v e f = g⁻¹ᵍ * h := by
    intro e f g' h'
    rw [Tanner.path_iff, Tanner.path_iff]
    show T.kind e = true ∧ T.kind f = false ∧ (T.chk e, g') = (x, g) ∧ (T.chk f, h') = (z, h) ∧
      (T.qub e, g' * v e) = (T.qub f, h' * v f) ↔ _
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    unfold hol
    constructor
    · rintro ⟨h1, h2, ⟨h3, rfl⟩, ⟨h4, rfl⟩, h5, h6⟩
      exact ⟨rfl, rfl, ⟨h1, h2, h3, h4, h5⟩, by rw [eq_inv_mul_iff, ← assoc, mul_inv_eq_iff]; exact h6⟩
    · rintro ⟨rfl, rfl, ⟨h1, h2, h3, h4, h5⟩, h6⟩
      exact ⟨h1, h2, ⟨h3, rfl⟩, ⟨h4, rfl⟩, h5, by rw [eq_inv_mul_iff, ← assoc, mul_inv_eq_iff] at h6; exact h6⟩
  unfold Tanner.count
  show sum (pairs T.elems FinGrp.elems) _ = _
  rw [sum_pairs]
  refine sum_ext fun e => ?_
  rw [sum_single FinGrp.nodup (FinGrp.complete g)]
  · show sum (pairs T.elems FinGrp.elems) _ = _
    rw [sum_pairs]
    refine sum_ext fun f => ?_
    rw [sum_single FinGrp.nodup (FinGrp.complete h)]
    · refine ind_congr ?_
      rw [Bool.and_eq_true_iff, key, Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_iff]
      exact ⟨fun h => ⟨h.1.2.2, h.2⟩, fun h => ⟨⟨rfl, rfl, h.1⟩, h.2⟩⟩
    · intro h' _ hne
      exact ind_false fun hp => hne ((key _ _ _ _).mp (Bool.and_eq_true_iff.mp hp).1).2.1
  · intro g' _ hne
    exact sum_eq_zero fun p _ => ind_false fun hp => hne ((key _ _ _ _).mp (Bool.and_eq_true_iff.mp hp).1).1

/-- The overlap of two lifted checks is the number of base paths with the matching holonomy. -/
theorem Tanner.overlap_lift (T : Tanner E C Q) (v : E → G) (x z : C) (g h : G) :
    (T.lift v).overlap (x, g) (z, h) = T.fibre v x z (g⁻¹ᵍ * h) := by
  have e := T.count_lift v (fun _ _ => true) x z g h
  simp only [Bool.and_true] at e
  exact e

/-- The X-first count of two lifted checks is the X-first count of the holonomy fibre. -/
theorem Tanner.xFirst_lift (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (x z : C) (g h : G) :
    (T.lift v).xFirst (pull G τ) (x, g) (z, h) = T.fibreX v τ x z (g⁻¹ᵍ * h) :=
  T.count_lift v (fun p q => decide (τ p.1 < τ q.1)) x z g h

/-- Splitting a count by holonomy. -/
theorem Tanner.count_split (T : Tanner E C Q) (v : E → G) (P : E → E → Bool) :
    T.count P = sum (FinGrp.elems (G := G)) fun k => T.count fun e f => P e f && decide (hol v e f = k) := by
  unfold Tanner.count
  rw [← sum_comm T.elems (FinGrp.elems (G := G))
    (fun e k => sum T.elems fun f => ind (P e f && decide (hol v e f = k)))]
  refine sum_ext fun e => ?_
  rw [← sum_comm T.elems (FinGrp.elems (G := G)) (fun f k => ind (P e f && decide (hol v e f = k)))]
  refine sum_ext fun f => ?_
  rw [sum_single FinGrp.nodup (FinGrp.complete (hol v e f)), decide_eq_true rfl, Bool.and_true]
  intro k _ hk
  exact ind_false fun h => hk (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).symm

theorem Tanner.overlap_split (T : Tanner E C Q) (v : E → G) (x z : C) :
    T.overlap x z = sum (FinGrp.elems (G := G)) (T.fibre v x z) := T.count_split v _

theorem Tanner.xFirst_split (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (x z : C) :
    T.xFirst τ x z = sum (FinGrp.elems (G := G)) (T.fibreX v τ x z) := by
  unfold Tanner.xFirst
  rw [T.count_split v]
  refine sum_ext fun k => T.count_congr fun e f => ?_
  simp only [Bool.and_eq_true_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- A lift keeps every check degree. -/
theorem Tanner.checkDeg_lift (T : Tanner E C Q) (v : E → G) (k : Bool) (c : C) (g : G) :
    (T.lift v).checkDeg k (c, g) = T.checkDeg k c := by
  unfold Tanner.checkDeg
  show sum (pairs T.elems FinGrp.elems) _ = _
  rw [sum_pairs]
  refine sum_ext fun e => ?_
  rw [sum_single FinGrp.nodup (FinGrp.complete g)]
  · refine ind_congr ?_
    simp only [Bool.and_eq_true_iff, decide_eq_true_iff]
    exact ⟨fun h => ⟨h.1, (Prod.mk.inj h.2).1⟩, fun h => ⟨h.1, Prod.ext h.2 rfl⟩⟩
  · intro b _ hb
    refine ind_false fun h => hb ?_
    rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at h
    exact (Prod.mk.inj h.2).2

/-- A lift keeps every data-qubit degree. -/
theorem Tanner.qubitDeg_lift (T : Tanner E C Q) (v : E → G) (q : Q) (g : G) :
    (T.lift v).qubitDeg (q, g) = T.qubitDeg q := by
  unfold Tanner.qubitDeg
  show sum (pairs T.elems FinGrp.elems) _ = _
  rw [sum_pairs]
  refine sum_ext fun e => ?_
  rw [sum_single FinGrp.nodup (FinGrp.complete (g * (v e)⁻¹ᵍ))]
  · refine ind_decide_congr ?_
    exact ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h (inv_mul_cancel_right _ _)⟩
  · intro b _ hb
    refine ind_false fun h => hb ?_
    rw [eq_mul_inv_iff]
    exact (Prod.mk.inj (of_decide_eq_true h)).2

end

end QldpcHolonomy
