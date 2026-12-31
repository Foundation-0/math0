import Mathlib.Data.Fintype.Card
import Mathlib.Order.Setoid.Partition
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Suffix quotients and the equivalence chain

A deterministic transducer over an alphabet `S` has states `Q`, transitions `T a : Q → Q`, an
initial state and an output map. This file proves that a minimal transducer is a factor of every
transducer with the same behaviour, and it studies the chain

* `E 0` is equality,
* `E (j + 1)` relates `s` and `t` when `E j` relates `T a s` and `T a t` for every letter `a`.

The chain is increasing and is constant from index `|Q| - 1` on.
-/

namespace ContractingMemory

variable {S Q X O : Type*}

/-- Apply the letters of a word from left to right. -/
def run (T : S → Q → Q) : List S → Q → Q
  | [], s => s
  | a :: u, s => run T u (T a s)

@[simp] theorem run_nil (T : S → Q → Q) (s : Q) : run T [] s = s := rfl

@[simp] theorem run_cons (T : S → Q → Q) (a : S) (u : List S) (s : Q) :
    run T (a :: u) s = run T u (T a s) := rfl

theorem run_append (T : S → Q → Q) (u v : List S) (s : Q) :
    run T (u ++ v) s = run T v (run T u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [ih]

theorem run_concat (T : S → Q → Q) (u : List S) (a : S) (s : Q) :
    run T (u ++ [a]) s = T a (run T u s) := by
  simp [run_append]

/-- Every state is the endpoint of some word. -/
def Reachable (T : S → Q → Q) (q₀ : Q) : Prop := ∀ s, ∃ u, run T u q₀ = s

/-! ## Transducers -/

/-- A deterministic transducer. -/
structure Transducer (S Q O : Type*) where
  /-- transition maps -/
  step : S → Q → Q
  /-- initial state -/
  init : Q
  /-- output map -/
  out : Q → O

namespace Transducer

/-- The output after a word. -/
def behaviour (M : Transducer S Q O) (u : List S) : O := M.out (run M.step u M.init)

/-- States with the same output after every word are equal. -/
def Separated (M : Transducer S Q O) : Prop :=
  ∀ s t, (∀ u, M.out (run M.step u s) = M.out (run M.step u t)) → s = t

/-- A transducer is minimal when all states are reachable and separated. -/
def Minimal (M : Transducer S Q O) : Prop := Reachable M.step M.init ∧ M.Separated

/-- A minimal transducer is a factor of every transducer with the same behaviour. The factor map
commutes with the transitions and the outputs on reachable states. -/
theorem Minimal.exists_factor {M : Transducer S Q O} (hM : M.Minimal) (N : Transducer S X O)
    (h : N.behaviour = M.behaviour) :
    ∃ π : X → Q, (∀ u, π (run N.step u N.init) = run M.step u M.init) ∧
      (∀ u a, π (N.step a (run N.step u N.init)) = M.step a (π (run N.step u N.init))) ∧
      (∀ u, M.out (π (run N.step u N.init)) = N.out (run N.step u N.init)) ∧
      ∀ s, ∃ u, π (run N.step u N.init) = s := by
  classical
  have key : ∀ u v, run N.step u N.init = run N.step v N.init →
      run M.step u M.init = run M.step v M.init := by
    intro u v huv
    refine hM.2 _ _ fun w => ?_
    have h1 := congrFun h (u ++ w)
    have h2 := congrFun h (v ++ w)
    simp only [behaviour, run_append] at h1 h2
    rw [← h1, ← h2, huv]
  let π : X → Q := fun x =>
    if hx : ∃ u, run N.step u N.init = x then run M.step hx.choose M.init else M.init
  have hπ : ∀ u, π (run N.step u N.init) = run M.step u M.init := by
    intro u
    have hx : ∃ v, run N.step v N.init = run N.step u N.init := ⟨u, rfl⟩
    simp only [π, dite_eq_left hx]
    exact key _ _ hx.choose_spec
  refine ⟨π, hπ, fun u a => ?_, fun u => ?_, fun s => ?_⟩
  · rw [← run_concat N.step, hπ, hπ, run_concat]
  · rw [hπ]; exact (congrFun h u).symm
  · obtain ⟨u, hu⟩ := hM.1 s
    exact ⟨u, by rw [hπ, hu]⟩

/-- No transducer with the behaviour of a minimal one has fewer states. -/
theorem Minimal.card_le [Finite X] {M : Transducer S Q O} (hM : M.Minimal)
    (N : Transducer S X O) (h : N.behaviour = M.behaviour) : Nat.card Q ≤ Nat.card X := by
  obtain ⟨π, _, _, _, hs⟩ := hM.exists_factor N h
  exact Nat.card_le_card_of_surjective π fun s => (hs s).elim fun u hu => ⟨_, hu⟩

end Transducer

/-- Two words are suffix equivalent when every continuation gives equal values. -/
def suffixSetoid (β : List S → O) : Setoid (List S) where
  r u v := ∀ w, β (u ++ w) = β (v ++ w)
  iseqv := ⟨fun _ _ => rfl, fun h w => (h w).symm, fun h k w => (h w).trans (k w)⟩

/-- The transducer on suffix classes. -/
def suffixTransducer (β : List S → O) : Transducer S (Quotient (suffixSetoid β)) O where
  step a := Quotient.map (· ++ [a]) fun u v h w => by simpa using h (a :: w)
  init := Quotient.mk _ []
  out := Quotient.lift β fun u v h => by simpa using h []

theorem suffixTransducer_run (β : List S → O) (u v : List S) :
    run (suffixTransducer β).step u (Quotient.mk _ v) = Quotient.mk _ (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    have : (suffixTransducer β).step a (Quotient.mk _ v) = Quotient.mk _ (v ++ [a]) := rfl
    rw [run_cons, this, ih]
    simp

theorem suffixTransducer_behaviour (β : List S → O) : (suffixTransducer β).behaviour = β := by
  funext u
  have := suffixTransducer_run β u []
  simp only [List.nil_append] at this
  change (suffixTransducer β).out (run _ u (Quotient.mk _ [])) = _
  rw [this]; rfl

/-- The suffix quotient is a minimal transducer. -/
theorem suffixTransducer_minimal (β : List S → O) : (suffixTransducer β).Minimal := by
  constructor
  · intro s
    induction s using Quotient.inductionOn with
    | h v => exact ⟨v, by simpa [suffixTransducer] using suffixTransducer_run β v []⟩
  · intro s t
    induction s using Quotient.inductionOn with
    | h u =>
      induction t using Quotient.inductionOn with
      | h v =>
        intro h
        refine Quotient.sound fun w => ?_
        have := h w
        rw [suffixTransducer_run, suffixTransducer_run] at this
        exact this

/-! ## The equivalence chain -/

/-- The relation `E j`. -/
def E (T : S → Q → Q) : ℕ → Setoid Q
  | 0 => ⊥
  | j + 1 =>
    { r := fun s t => ∀ a, E T j (T a s) (T a t)
      iseqv := ⟨fun _ _ => (E T j).refl' _, fun h a => (E T j).symm' (h a),
        fun h k a => (E T j).trans' (h a) (k a)⟩ }

@[simp] theorem E_zero_iff (T : S → Q → Q) (s t : Q) : E T 0 s t ↔ s = t := Iff.rfl

theorem E_succ_iff (T : S → Q → Q) (j : ℕ) (s t : Q) :
    E T (j + 1) s t ↔ ∀ a, E T j (T a s) (T a t) := Iff.rfl

/-- `E j` relates the states that every word of length `j` brings together. -/
theorem E_iff_run (T : S → Q → Q) (j : ℕ) (s t : Q) :
    E T j s t ↔ ∀ u : List S, u.length = j → run T u s = run T u t := by
  induction j generalizing s t with
  | zero =>
    constructor
    · rintro h u hu
      rw [List.length_eq_zero_iff.mp hu]; exact h
    · intro h; exact h [] rfl
  | succ j ih =>
    rw [E_succ_iff]
    constructor
    · intro h u hu
      cases u with
      | nil => simp at hu
      | cons a u => exact (ih _ _).1 (h a) u (by simpa using hu)
    · intro h a
      exact (ih _ _).2 fun u hu => h (a :: u) (by simp [hu])

theorem E_le_succ (T : S → Q → Q) (j : ℕ) : E T j ≤ E T (j + 1) := by
  induction j with
  | zero => intro s t h a; rw [(E_zero_iff T s t).1 h]
  | succ j ih => intro s t h a; exact ih (h a)

theorem E_mono (T : S → Q → Q) : Monotone (E T) := monotone_nat_of_le_succ (E_le_succ T)

/-- Every letter preserves every `E j`. -/
theorem E_stable (T : S → Q → Q) (j : ℕ) {s t : Q} (h : E T j s t) (a : S) :
    E T j (T a s) (T a t) := E_le_succ T j h a

theorem E_succ_congr (T : S → Q → Q) {i j : ℕ} (h : E T i = E T j) :
    E T (i + 1) = E T (j + 1) := by
  ext s t
  rw [E_succ_iff, E_succ_iff, h]

/-- One repetition makes the chain constant. -/
theorem E_const_of_eq (T : S → Q → Q) {j : ℕ} (h : E T j = E T (j + 1)) (k : ℕ) :
    E T (j + k) = E T j := by
  induction k with
  | zero => rfl
  | succ k ih => exact (E_succ_congr T ih).trans h.symm

/-- The number of classes of `E j`. -/
noncomputable def classes (T : S → Q → Q) (j : ℕ) : ℕ := Nat.card (Quotient (E T j))

theorem classes_zero (T : S → Q → Q) : classes T 0 = Nat.card Q :=
  (Nat.card_congr (Equiv.ofBijective (Quotient.mk (E T 0))
    ⟨fun _ _ h => (E_zero_iff T _ _).1 (Quotient.exact h), Quotient.mk_surjective⟩)).symm

theorem classes_succ_lt [Finite Q] (T : S → Q → Q) {j : ℕ} (h : E T j ≠ E T (j + 1)) :
    classes T (j + 1) < classes T j := by
  classical
  have hle := E_le_succ T j
  let f : Quotient (E T j) → Quotient (E T (j + 1)) := Quotient.map id fun _ _ h => hle h
  have hf : Function.Surjective f := by
    intro x
    induction x using Quotient.inductionOn with
    | h s => exact ⟨Quotient.mk _ s, rfl⟩
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hf) fun hc => h ?_
  have hb : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hc.symm⟩
  refine le_antisymm hle fun s t hst => ?_
  have : f (Quotient.mk _ s) = f (Quotient.mk _ t) := Quotient.sound hst
  exact Quotient.exact (hb.1 this)

/-- The chain is constant from index `|Q| - 1`. -/
theorem E_stabilizes [Finite Q] [Nonempty Q] (T : S → Q → Q) {j : ℕ}
    (hj : Nat.card Q - 1 ≤ j) : E T j = E T (Nat.card Q - 1) := by
  classical
  have hex : ∃ i ≤ Nat.card Q - 1, E T i = E T (i + 1) := by
    by_contra hcon
    push Not at hcon
    have hdec : ∀ i ≤ Nat.card Q, classes T i + i ≤ Nat.card Q := by
      intro i
      induction i with
      | zero => intro _; rw [classes_zero]; omega
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := classes_succ_lt T (hcon i (by omega))
        omega
    have h0 := hdec (Nat.card Q) le_rfl
    have : 0 < classes T (Nat.card Q) := by
      have : Nonempty (Quotient (E T (Nat.card Q))) := ⟨Quotient.mk _ (Classical.arbitrary Q)⟩
      exact Nat.card_pos
    omega
  obtain ⟨i, hi, he⟩ := hex
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hi.trans hj)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hi
  rw [E_const_of_eq T he, hl, E_const_of_eq T he]

/-- The image of the state set under one word has at most as many points as `Q / E j`. -/
theorem card_range_run_le [Finite Q] (T : S → Q → Q) (u : List S) :
    Nat.card (Set.range (run T u)) ≤ classes T u.length := by
  let f : Quotient (E T u.length) → Set.range (run T u) :=
    Quotient.lift (fun s => ⟨run T u s, s, rfl⟩) fun s t h =>
      Subtype.ext ((E_iff_run T _ s t).1 h u rfl)
  refine Nat.card_le_card_of_surjective f ?_
  rintro ⟨_, s, rfl⟩
  exact ⟨Quotient.mk _ s, rfl⟩

/-- There is one class of `E j` exactly when every word of length `j` is constant. -/
theorem classes_eq_one_iff [Finite Q] [Nonempty Q] (T : S → Q → Q) (j : ℕ) :
    classes T j = 1 ↔ ∀ u : List S, u.length = j → ∀ s t, run T u s = run T u t := by
  rw [classes, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨h, _⟩ u hu s t
    exact (E_iff_run T j s t).1 (Quotient.exact (h.elim (Quotient.mk _ s) (Quotient.mk _ t))) u hu
  · intro h
    refine ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ (Classical.arbitrary Q)⟩⟩
    induction x using Quotient.inductionOn with
    | h s =>
      induction y using Quotient.inductionOn with
      | h t => exact Quotient.sound ((E_iff_run T j s t).2 fun u hu => h u hu s t)

/-- If every letter is injective then every `E j` is equality. -/
theorem classes_of_injective (T : S → Q → Q) [Nonempty S] (hT : ∀ a, Function.Injective (T a))
    (j : ℕ) : classes T j = Nat.card Q := by
  have h : ∀ j, E T j = E T 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      ext s t
      rw [E_succ_iff, ih]
      constructor
      · intro h; exact hT _ (h (Classical.arbitrary S))
      · intro h a; exact congrArg (T a) h
  rw [classes, h j]; exact classes_zero T

end ContractingMemory
