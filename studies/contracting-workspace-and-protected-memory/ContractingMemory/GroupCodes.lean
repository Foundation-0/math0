import ContractingMemory.IdleCycles
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Perm.Fin

/-!
# Regular group actions

A group `Γ` acts on itself by right multiplication. The letters are group elements, or the images of
a map `φ : S → Γ`.

* `feasible_iff_hall`: at horizon `1` feasibility is a matching condition in the form of Hall.
* At horizon `1` the symmetric group on three points with all six letters needs four core values.
  The cyclic group of order six, and the symmetric group with three letters, need three.
* `feasible_of_schedule`: a cyclic schedule of emissions gives a realization when windows determine
  the phase and separate the states.
* At horizon `8` two core values suffice for the symmetric group on three points, the dihedral group
  with `8` elements and the cyclic group of order `16`. The dihedral group with `64` elements needs
  exactly three, since `64 > 60`.
-/

namespace ContractingMemory

open Finset

/-! ## Actions by right multiplication -/

section Action

variable {S Γ : Type*} [Group Γ]

/-- Right multiplication by the images of letters. -/
def actBy (φ : S → Γ) (a : S) (s : Γ) : Γ := s * φ a

/-- The regular action with all group elements as letters. -/
abbrev regular (Γ : Type*) [Group Γ] : Γ → Γ → Γ := actBy id

theorem regular_reachable : Reachable (regular Γ) 1 := fun s => ⟨[s], by simp [actBy]⟩

theorem regular_one (s : Γ) : regular Γ 1 s = s := by simp [actBy]

theorem actBy_injective (φ : S → Γ) (a : S) : Function.Injective (actBy φ a) :=
  mul_left_injective (φ a)

/-- With the indicator of the identity as output the regular transducer is minimal. -/
theorem regular_minimal [DecidableEq Γ] :
    (Transducer.mk (regular Γ) 1 fun s => decide (s = 1)).Minimal := by
  refine ⟨regular_reachable, fun s t h => ?_⟩
  have h1 := h [t⁻¹]
  simp only [run_cons, run_nil, actBy, id, mul_inv_cancel, decide_true, decide_eq_true_eq] at h1
  exact mul_inv_eq_one.1 h1

/-- Without dependence on the box part the regular action needs `|Γ|` core values. -/
theorem regular_autonomous [Finite Γ] (G : Grid) :
    IsLeast {K | AutFeasible (regular Γ) 1 G K} (Nat.card Γ) := by
  have h := autonomous_minimum G (regular_reachable (Γ := Γ))
  have : Nonempty Γ := ⟨1⟩
  rwa [classes_of_injective _ (actBy_injective id)] at h

/-- The counting bound for actions by injective letters. -/
theorem actBy_card_le {φ : S → Γ} [Nonempty S] {G : Grid} {K : ℕ}
    (h : Feasible (actBy φ) 1 G K) (hT : Reachable (actBy φ) 1) :
    Nat.card Γ ≤ K ^ (G.H + 1) := by
  let u : List S := List.replicate G.H (Classical.arbitrary S)
  have hinj : Function.Injective (run (actBy φ) u) := by
    generalize u = v
    induction v with
    | nil => exact Function.injective_id
    | cons a v ih => exact ih.comp (actBy_injective φ a)
  have h1 := h.card_range_run_le hT u (by simp [u])
  rwa [Nat.card_range_of_injective hinj] at h1

end Action

/-! ## Horizon one and matchings -/

section Hall

variable {S Q C : Type*}

theorem biUnion_map' {A B D : Type*} [DecidableEq D] (X : Finset A) (f : A ↪ B)
    (g : B → Finset D) : (X.map f).biUnion g = X.biUnion fun a => g (f a) := by
  ext; simp

/-- The sets `A s` are nonempty, and for every letter `a` and core value `i` the images under `a` of
the states that can use `i` satisfy Hall's condition. -/
def HallAssignment [DecidableEq C] (T : S → Q → Q) (A : Q → Finset C) : Prop :=
  (∀ s, (A s).Nonempty) ∧ ∀ (a : S) (i : C) (X : Finset Q),
    (∀ t ∈ X, ∃ s, i ∈ A s ∧ T a s = t) → #X ≤ #(X.biUnion A)

/-- **Matching criterion at horizon `1`.** -/
theorem feasible_iff_hall [Fintype S] {T : S → Q → Q} {q₀ : Q} {G : Grid} (hG : G.H = 1)
    (hT : Reachable T q₀) {K : ℕ} :
    Feasible T q₀ G K ↔ ∃ A : Q → Finset (Fin K), HallAssignment T A := by
  classical
  rw [feasible_iff_windowLabeling, hG]
  constructor
  · rintro ⟨W⟩
    refine ⟨fun s => univ.filter fun c => ∃ v ∈ W.V, v.2 = c ∧ W.D v = s, fun s => ?_,
      fun a i X hX => ?_⟩
    · obtain ⟨v, hv, h⟩ := W.exists_label hT s
      exact ⟨v.2, by simp only [mem_filter, mem_univ, true_and]; exact ⟨v, hv, rfl, h⟩⟩
    · have : Nonempty (Fin K) := ⟨i⟩
      have hb : ∀ t ∈ X, ∃ b, (([(i, a)], b) : Window S (Fin K)) ∈ W.V ∧
          W.D ([(i, a)], b) = t := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := hX t ht
        simp only [mem_filter, mem_univ, true_and] at hs
        obtain ⟨v, hv, rfl, rfl⟩ := hs
        obtain ⟨b, h1, h2⟩ := W.closed v hv a
        exact ⟨b, h1, h2⟩
      choose! b h1 h2 using hb
      refine card_le_card_of_injOn b (fun t ht => ?_) fun t ht t' ht' h => ?_
      · simp only [coe_biUnion, Set.mem_iUnion, mem_coe, mem_filter, mem_univ, true_and]
        exact ⟨t, ht, _, h1 t ht, rfl, h2 t ht⟩
      · rw [← h2 t ht, ← h2 t' ht', h]
  · rintro ⟨A, hne, hA⟩
    have hφ : ∀ (a : S) (i : Fin K), ∃ f : {t // ∃ s, i ∈ A s ∧ T a s = t} → Fin K,
        Function.Injective f ∧ ∀ t, f t ∈ A t.1 := by
      intro a i
      refine (all_card_le_biUnion_card_iff_exists_injective
        fun t : {t // ∃ s, i ∈ A s ∧ T a s = t} => A t.1).1 fun X => ?_
      have h := hA a i (X.map ⟨Subtype.val, Subtype.val_injective⟩) (by
        intro t ht
        obtain ⟨t', _, rfl⟩ := mem_map.1 ht
        exact t'.2)
      rwa [card_map, biUnion_map'] at h
    choose φ hinj hmem using hφ
    obtain ⟨c₀, hc₀⟩ := hne q₀
    let D : Window S (Fin K) → Q := fun v =>
      match v.1 with
      | [] => q₀
      | z :: _ => if h : ∃ t, φ z.2 z.1 t = v.2 then h.choose.1 else q₀
    have hD : ∀ a i t, D ([(i, a)], φ a i t) = t.1 := by
      intro a i t
      have h : ∃ t', φ a i t' = φ a i t := ⟨t, rfl⟩
      change (if h : ∃ t', φ a i t' = φ a i t then h.choose.1 else q₀) = _
      rw [dite_eq_left h]
      exact congrArg Subtype.val (hinj a i h.choose_spec)
    let V : Set (Window S (Fin K)) :=
      {v | v = ([], c₀) ∨ ∃ a i t, v = ([(i, a)], φ a i t)}
    have hV : ∀ v ∈ V, v.2 ∈ A (D v) := by
      rintro v (rfl | ⟨a, i, t, rfl⟩)
      · exact hc₀
      · rw [hD]; exact hmem a i t
    refine ⟨⟨V, D, ?_, c₀, Or.inl rfl, rfl, ?_⟩⟩
    · rintro v (rfl | ⟨a, i, t, rfl⟩) <;> simp
    · intro v hv a
      refine ⟨φ a v.2 ⟨T a (D v), D v, hV v hv, rfl⟩, Or.inr ⟨a, v.2, _, rfl⟩, ?_⟩
      exact hD a v.2 _

/-- **Obstruction with three core values.** Suppose there are six states, some letter is the
identity, and every triple of states is mapped onto its complement by some letter. Then no assignment
with three core values satisfies the matching condition. -/
theorem not_hallAssignment_three [Fintype Q] [DecidableEq Q] {T : S → Q → Q}
    (hQ : Fintype.card Q = 6) (e : S) (he : ∀ s, T e s = s)
    (hT : ∀ X : Finset Q, #X = 3 → ∃ a, X.image (T a) = Xᶜ) (A : Q → Finset (Fin 3)) :
    ¬HallAssignment T A := by
  rintro ⟨hne, hA⟩
  let row : Fin 3 → Finset Q := fun i => univ.filter fun s => i ∈ A s
  have hrow : ∀ i, ∀ X ⊆ row i, #X ≤ #(X.biUnion A) := fun i X hX =>
    hA e i X fun t ht => ⟨t, by simpa [row] using hX ht, he t⟩
  have hle : ∀ i, #(row i) ≤ 3 := fun i =>
    (hrow i _ (Subset.refl _)).trans ((card_le_univ _).trans (by simp))
  have hno : ∀ i, #(row i) ≠ 3 := by
    intro i hi
    obtain ⟨a, ha⟩ := hT (row i) hi
    have h1 := hA a i (row i)ᶜ fun t ht => by
      rw [← ha] at ht
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
      exact ⟨s, by simpa [row] using hs, rfl⟩
    have h2 : #(row i)ᶜ = 3 := by rw [card_compl, hQ, hi]
    have h3 : (row i)ᶜ.biUnion A ⊆ univ.erase i := by
      intro c hc
      obtain ⟨s, hs, hcs⟩ := mem_biUnion.1 hc
      refine mem_erase.2 ⟨?_, mem_univ _⟩
      rintro rfl
      simp [row, hcs] at hs
    have h4 := card_le_card h3
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h4
    omega
  have hsum : ∑ i, #(row i) = ∑ s, #(A s) := by
    simp only [row, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← card_filter]; simp
  have hrow2 : ∀ i, #(row i) ≤ 2 := fun i => by have := hle i; have := hno i; omega
  have h6 : ∑ s : Q, 1 ≤ ∑ s, #(A s) := sum_le_sum fun s _ => (hne s).card_pos
  rw [sum_const, card_univ, hQ, smul_eq_mul, mul_one] at h6
  rw [Fin.sum_univ_three] at hsum
  have h0 := hrow2 0; have h1 := hrow2 1; have h2 := hrow2 2
  have hone : ∀ s, #(A s) = 1 := by
    have h7 : ∑ s : Q, 1 = ∑ s, #(A s) := by
      rw [sum_const, card_univ, hQ, smul_eq_mul, mul_one]; omega
    intro s
    exact ((sum_eq_sum_iff_of_le fun s _ => (hne s).card_pos).1 h7 s (mem_univ s)).symm
  have h8 := hrow 0 _ (Subset.refl _)
  have h9 : (row 0).biUnion A ⊆ {0} := by
    intro c hc
    obtain ⟨s, hs, hcs⟩ := mem_biUnion.1 hc
    obtain ⟨b, hb⟩ := card_eq_one.1 (hone s)
    have hs' : (0 : Fin 3) ∈ A s := by simpa [row] using hs
    rw [hb, mem_singleton] at hs' hcs
    rw [mem_singleton, hcs, hs']
  have h10 := card_le_card h9
  rw [card_singleton] at h10
  omega

/-- The six edges of a tetrahedron. -/
def tetraEdge : Fin 6 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]

/-- Four core values suffice at horizon `1` for every automaton with six states. -/
theorem feasible_four_of_card_six [Fintype S] [Fintype Q] {T : S → Q → Q} {q₀ : Q} {G : Grid}
    (hG : G.H = 1) (hT : Reachable T q₀) (hQ : Fintype.card Q = 6) : Feasible T q₀ G 4 := by
  classical
  let e : Q ≃ Fin 6 := Fintype.equivFinOfCardEq hQ
  have hE1 : ∀ i : Fin 4, #(univ.filter fun s => i ∈ tetraEdge s) = 3 := by decide +kernel
  have hE2 : ∀ X : Finset (Fin 6), #X ≤ 3 → #X ≤ #(X.biUnion tetraEdge) := by decide +kernel
  refine (feasible_iff_hall hG hT).2 ⟨fun s => tetraEdge (e s), fun s => ?_, fun a i X hX => ?_⟩
  · have : ∀ j, (tetraEdge j).Nonempty := by decide
    exact this _
  · have h1 : #X ≤ 3 := by
      rw [← hE1 i]
      choose! g hg1 hg2 using hX
      refine card_le_card_of_injOn (fun t => e (g t)) (fun t ht => ?_) fun t ht t' ht' h => ?_
      · simpa using hg1 t ht
      · rw [← hg2 t ht, ← hg2 t' ht', e.injective h]
    have h2 := hE2 (X.map e.toEmbedding) (by rwa [card_map])
    rwa [card_map, biUnion_map'] at h2

end Hall

/-! ### The groups with six elements -/

/-- The symmetric group on three points. -/
abbrev Sym3 := Equiv.Perm (Fin 3)

/-- Every triple in the symmetric group is mapped onto its complement by a right translation. -/
theorem sym3_triple_complement :
    ∀ X : Finset Sym3, #X = 3 → ∃ a, X.image (regular Sym3 a) = Xᶜ := by
  decide +kernel

/-- **Control.** Three core values do not suffice at horizon `1` for the symmetric group with all
six letters. -/
theorem sym3_not_feasible_three {G : Grid} (hG : G.H = 1) :
    ¬Feasible (regular Sym3) 1 G 3 := by
  rw [feasible_iff_hall hG regular_reachable]
  rintro ⟨A, hA⟩
  exact not_hallAssignment_three (by decide) 1 regular_one sym3_triple_complement A hA

/-- At horizon `1` the symmetric group with all six letters needs exactly four core values. -/
theorem sym3_horizon_one {G : Grid} (hG : G.H = 1) :
    IsLeast {K | Feasible (regular Sym3) 1 G K} 4 := by
  refine ⟨feasible_four_of_card_six hG regular_reachable (by decide),
    fun K hK => ?_⟩
  have h1 := actBy_card_le hK regular_reachable
  rw [hG, Nat.card_eq_fintype_card, show Fintype.card Sym3 = 6 by decide] at h1
  by_contra hlt
  have h2 : K ≠ 3 := by rintro rfl; exact sym3_not_feasible_three hG hK
  have h3 : K ^ (1 + 1) ≤ 2 ^ (1 + 1) := Nat.pow_le_pow_left (by omega) _
  exact absurd (h1.trans h3) (by decide)

/-- The cyclic group of order six. -/
abbrev Cyc6 := Multiplicative (ZMod 6)

/-- Vertices and edges of a triangle. -/
def cyc6Assign (s : Cyc6) : Finset (Fin 3) :=
  (![{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}] : Fin 6 → Finset (Fin 3)) (Multiplicative.toAdd s)

/-- The assignment on the cyclic group satisfies the matching condition. -/
theorem cyc6_hallAssignment : HallAssignment (regular Cyc6) cyc6Assign := by
  constructor
  · decide +kernel
  · intro a i X hX
    have h : ∀ (a : Cyc6) (i : Fin 3) (X : Finset Cyc6),
        X ⊆ (univ.filter fun s => i ∈ cyc6Assign s).image (regular Cyc6 a) →
          #X ≤ #(X.biUnion cyc6Assign) := by decide +kernel
    refine h a i X fun t ht => ?_
    obtain ⟨s, hs, hst⟩ := hX t ht
    exact mem_image.2 ⟨s, by simpa using hs, hst⟩

/-- At horizon `1` the cyclic group of order six with all letters needs exactly three core
values. -/
theorem cyc6_horizon_one {G : Grid} (hG : G.H = 1) :
    IsLeast {K | Feasible (regular Cyc6) 1 G K} 3 := by
  refine ⟨(feasible_iff_hall hG regular_reachable).2 ⟨_, cyc6_hallAssignment⟩, fun K hK => ?_⟩
  have h1 := actBy_card_le hK regular_reachable
  rw [hG, Nat.card_eq_fintype_card, show Fintype.card Cyc6 = 6 by decide] at h1
  by_contra hlt
  have h3 : K ^ (1 + 1) ≤ 2 ^ (1 + 1) := Nat.pow_le_pow_left (by omega) _
  exact absurd (h1.trans h3) (by decide)

/-- Three letters of the symmetric group: the identity and two transpositions. -/
def sym3Letters : Fin 3 → Sym3 := ![1, Equiv.swap 0 1, Equiv.swap 1 2]

/-- Vertices and edges of a triangle on the symmetric group. The first and second images identify a
permutation. -/
def sym3Assign (s : Sym3) : Finset (Fin 3) :=
  (![![∅, {0}, {0, 1}], ![{0, 2}, ∅, {2}], ![{1}, {1, 2}, ∅]] :
    Fin 3 → Fin 3 → Finset (Fin 3)) (s 0) (s 1)

theorem sym3Letters_reachable : Reachable (actBy sym3Letters) 1 := by
  have h : ∀ s : Sym3, ∃ a b c : Fin 3, run (actBy sym3Letters) [a, b, c] 1 = s := by
    decide +kernel
  intro s
  obtain ⟨a, b, c, h⟩ := h s
  exact ⟨[a, b, c], h⟩

theorem sym3Letters_hallAssignment : HallAssignment (actBy sym3Letters) sym3Assign := by
  constructor
  · decide +kernel
  · intro a i X hX
    have h : ∀ (a i : Fin 3) (X : Finset Sym3),
        X ⊆ (univ.filter fun s => i ∈ sym3Assign s).image (actBy sym3Letters a) →
          #X ≤ #(X.biUnion sym3Assign) := by decide +kernel
    refine h a i X fun t ht => ?_
    obtain ⟨s, hs, hst⟩ := hX t ht
    exact mem_image.2 ⟨s, by simpa using hs, hst⟩

/-- At horizon `1` the symmetric group with the identity and two transpositions as letters needs
exactly three core values. -/
theorem sym3Letters_horizon_one {G : Grid} (hG : G.H = 1) :
    IsLeast {K | Feasible (actBy sym3Letters) 1 G K} 3 := by
  refine ⟨(feasible_iff_hall hG sym3Letters_reachable).2 ⟨_, sym3Letters_hallAssignment⟩,
    fun K hK => ?_⟩
  have h1 := actBy_card_le hK sym3Letters_reachable
  rw [hG, Nat.card_eq_fintype_card, show Fintype.card Sym3 = 6 by decide] at h1
  by_contra hlt
  have h3 : K ^ (1 + 1) ≤ 2 ^ (1 + 1) := Nat.pow_le_pow_left (by omega) _
  exact absurd (h1.trans h3) (by decide)

/-! ## Cyclic schedules -/

section Schedule

variable {Γ C : Type*} [Group Γ] {P : ℕ}

/-- The system of a schedule stores a phase, the current state and the previous state. -/
def scheduleStep (P : ℕ) (a : Γ) (x : ZMod P × Γ × Γ) : ZMod P × Γ × Γ :=
  (x.1 + 1, x.2.1 * a, x.2.1)

/-- The observed symbol depends on the phase, the current state and the previous state. -/
def scheduleEmit (emit : ZMod P → Γ → Γ → C) (x : ZMod P × Γ × Γ) : C := emit x.1 x.2.1 x.2.2

/-- Conditions under which `H + 1` consecutive symbols determine the phase and the state. Runs with
common letters have states `d * y` and `y` with a fixed quotient `d`. -/
structure IsSchedule (H : ℕ) (emit : ZMod P → Γ → Γ → C) : Prop where
  period_le : P ≤ H + 1
  phase : ∀ j j' : ZMod P, j ≠ j' → ∃ i : ZMod P, ∀ s p s' p',
    emit (j + i) s p ≠ emit (j' + i) s' p'
  separate : ∀ d : Γ, d ≠ 1 →
    (∃ k : ZMod P, ∀ y p p', emit k (d * y) p ≠ emit k y p') ∨
      ∀ j : ZMod P, ∃ i : ZMod P, i.val < H ∧ ∀ y a p p',
        emit (j + i) (d * y) p = emit (j + i) y p' →
          emit (j + i + 1) (d * y * a) (d * y) ≠ emit (j + i + 1) (y * a) y

theorem scheduleStep_run (v : List Γ) : ∃ g : Γ, ∀ x : ZMod P × Γ × Γ,
    (run (scheduleStep P) v x).1 = x.1 + v.length ∧
      (run (scheduleStep P) v x).2.1 = x.2.1 * g := by
  induction v with
  | nil => exact ⟨1, fun x => by simp⟩
  | cons a v ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨a * g, fun x => ?_⟩
    rw [run_cons, (hg _).1, (hg _).2]
    simp only [scheduleStep, List.length_cons]
    exact ⟨by push_cast; ring, by rw [mul_assoc]⟩

/-- **Schedules give realizations.** -/
theorem feasible_of_schedule [Fintype Γ] [Fintype C] [NeZero P] {G : Grid}
    {emit : ZMod P → Γ → Γ → C} (h : IsSchedule G.H emit) :
    Feasible (regular Γ) 1 G (Fintype.card C) := by
  refine feasible_of_determined (scheduleStep P) (0, 1, 1) (fun x => x.2.1) (scheduleEmit emit) rfl
    (fun x a => rfl) fun u hu x y hxy => ?_
  rw [trace_eq_iff] at hxy
  have hP : ∀ i : ZMod P, i.val ≤ u.length := fun i => by
    have := ZMod.val_lt i; have := h.period_le; omega
  have hat : ∀ i ≤ u.length, ∃ g : Γ, ∀ z : ZMod P × Γ × Γ,
      (run (scheduleStep P) (u.take i) z).1 = z.1 + i ∧
        (run (scheduleStep P) (u.take i) z).2.1 = z.2.1 * g := by
    intro i hi
    obtain ⟨g, hg⟩ := scheduleStep_run (P := P) (u.take i)
    refine ⟨g, fun z => ?_⟩
    have := hg z
    rwa [List.length_take, min_eq_left hi] at this
  have hphase : x.1 = y.1 := by
    by_contra hne
    obtain ⟨i, hi⟩ := h.phase _ _ hne
    obtain ⟨g, hg⟩ := hat i.val (hP i)
    have h1 := hxy i.val (hP i)
    simp only [scheduleEmit, (hg x).1, (hg y).1, ZMod.natCast_zmod_val] at h1
    exact hi _ _ _ _ h1
  obtain ⟨d, hd⟩ : ∃ d, x.2.1 = d * y.2.1 := ⟨x.2.1 * y.2.1⁻¹, by simp⟩
  by_cases hd1 : d = 1
  · obtain ⟨g, hg⟩ := scheduleStep_run (P := P) u
    change (run _ u x).2.1 = (run _ u y).2.1
    rw [(hg x).2, (hg y).2, hd, hd1, one_mul]
  · exfalso
    rcases h.separate d hd1 with ⟨k, hk⟩ | h2
    · obtain ⟨g, hg⟩ := hat (k - y.1).val (hP _)
      have h1 := hxy (k - y.1).val (hP _)
      simp only [scheduleEmit, (hg x).1, (hg y).1, (hg x).2, (hg y).2, ZMod.natCast_zmod_val, hphase,
        hd, add_sub_cancel, mul_assoc] at h1
      exact hk _ _ _ h1
    · obtain ⟨i, hi, h3⟩ := h2 y.1
      have hi' : i.val < u.length := by omega
      obtain ⟨g, hg⟩ := hat i.val hi'.le
      have h1 := hxy i.val hi'.le
      have h4 := hxy (i.val + 1) hi'
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, run_concat,
        run_concat] at h4
      simp only [scheduleEmit, scheduleStep, (hg x).1, (hg y).1, (hg x).2, (hg y).2,
        ZMod.natCast_zmod_val, hphase, hd, mul_assoc] at h1 h4
      refine h3 (y.2.1 * g) u[i.val] _ _ h1 ?_
      simpa only [mul_assoc] using h4

/-- A digit as a core value. -/
def digit (K : ℕ) (b : Bool) : Fin (K + 2) := if b then 1 else 0

theorem digit_ne {K : ℕ} {b b' : Bool} (h : b ≠ b') : digit K b ≠ digit K b' := by
  intro he
  have := congrArg Fin.val he
  cases b <;> cases b' <;> simp_all [digit]

/-- Two symbols with constant value `0` in the phases `0, 1` and `1` in the phases `2, 4` identify
the phase. -/
theorem phase_of_markers {Δ : Type*} {emit : ZMod P → Δ → Δ → Fin 2}
    (h0 : ∀ k : ZMod P, k = 0 ∨ k = 1 → ∀ s p, emit k s p = 0)
    (h1 : ∀ k : ZMod P, k = 2 ∨ k = 4 → ∀ s p, emit k s p = 1)
    (hP : ∀ j j' : ZMod P, j ≠ j' → ∃ i : ZMod P,
      ((j + i = 0 ∨ j + i = 1) ∧ (j' + i = 2 ∨ j' + i = 4)) ∨
        ((j + i = 2 ∨ j + i = 4) ∧ (j' + i = 0 ∨ j' + i = 1)))
    (j j' : ZMod P) (hj : j ≠ j') : ∃ i : ZMod P, ∀ s p s' p',
      emit (j + i) s p ≠ emit (j' + i) s' p' := by
  obtain ⟨i, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hP j j' hj
  · exact ⟨i, fun s p s' p' => by rw [h0 _ h2, h1 _ h3]; decide⟩
  · exact ⟨i, fun s p s' p' => by rw [h1 _ h2, h0 _ h3]; decide⟩

end Schedule

/-- A group with at least two elements needs at least two core values. -/
theorem two_le_of_feasible {Γ : Type*} [Group Γ] (hΓ : 1 < Nat.card Γ) {G : Grid} {K : ℕ}
    (h : Feasible (regular Γ) 1 G K) : 2 ≤ K := by
  have h1 := actBy_card_le h regular_reachable
  by_contra hlt
  have h3 : K ^ (G.H + 1) ≤ 1 ^ (G.H + 1) := Nat.pow_le_pow_left (by omega) _
  rw [one_pow] at h3
  omega

/-! ### The symmetric group on three points at horizon `8` -/

/-- The binary schedule `(0, 0, 1, b, 1, a₀, a₁', a₀, a₁')` of period nine. Here `b` is the parity
of the permutation `s`, the pair `a₁ a₀` is the binary expansion of `s 0`, and the prime marks the
value at the previous state. -/
def sym3Emit (k : ZMod 9) (s p : Sym3) : Fin 2 :=
  (![0, 0, 1, digit 0 (decide (Equiv.Perm.sign s = -1)), 1, digit 0 ((s 0 : ℕ).testBit 0),
    digit 0 ((p 0 : ℕ).testBit 1), digit 0 ((s 0 : ℕ).testBit 0),
    digit 0 ((p 0 : ℕ).testBit 1)] : Fin 9 → Fin 2) k

theorem sym3Emit_isSchedule : IsSchedule 8 sym3Emit where
  period_le := le_rfl
  phase := phase_of_markers (by rintro _ (rfl | rfl) _ _ <;> rfl)
    (by rintro _ (rfl | rfl) _ _ <;> rfl) (by decide +kernel)
  separate := by
    intro d hd
    have h1 : ∀ d : Sym3, d ≠ 1 →
        (∀ y : Sym3, decide (Equiv.Perm.sign (d * y) = -1) ≠ decide (Equiv.Perm.sign y = -1)) ∨
        ∀ y : Sym3, digit 0 (((d * y) 0 : ℕ).testBit 0) = digit 0 ((y 0 : ℕ).testBit 0) →
          digit 0 (((d * y) 0 : ℕ).testBit 1) ≠ digit 0 ((y 0 : ℕ).testBit 1) := by
      decide +kernel
    rcases h1 d hd with h | h
    · left; exact ⟨3, fun y _ _ => digit_ne (h y)⟩
    · right
      intro j
      have h2 : ∀ j : ZMod 9, ∃ i : ZMod 9, i.val < 8 ∧ (j + i = 5 ∨ j + i = 7) := by
        decide +kernel
      obtain ⟨i, hi, h3 | h3⟩ := h2 j
      · refine ⟨i, hi, fun y a p p' => ?_⟩
        rw [h3]; exact h y
      · refine ⟨i, hi, fun y a p p' => ?_⟩
        rw [h3]; exact h y

/-- **Symmetric group.** At horizon `8` two core values are enough and one is not. -/
theorem sym3_horizon_eight {G : Grid} (hG : G.H = 8) :
    IsLeast {K | Feasible (regular Sym3) 1 G K} 2 := by
  constructor
  · have := feasible_of_schedule (G := G) (emit := sym3Emit) (by rw [hG]; exact sym3Emit_isSchedule)
    simpa using this
  · intro K hK
    exact two_le_of_feasible (by rw [Nat.card_eq_fintype_card]; decide) hK

/-! ### Dihedral and cyclic groups at horizon `8` -/

/-- The rotation index of an element of a dihedral group. -/
def dihedralRot {n : ℕ} : DihedralGroup n → ZMod n
  | .r i => i
  | .sr i => i

/-- The reflection bit of an element of a dihedral group. -/
def dihedralFlip {n : ℕ} : DihedralGroup n → Bool
  | .r _ => false
  | .sr _ => true

/-- A bit of a residue. -/
def residueBit {n : ℕ} (k : ℕ) (i : ZMod n) : Bool := i.val.testBit k

/-- Left multiplication by a nontrivial element changes the reflection bit everywhere or a fixed
binary digit of the rotation index everywhere. The hypothesis concerns residues only. -/
theorem dihedral_separate {n e : ℕ} (h : ∀ t : ZMod n, t ≠ 0 → ∃ k < e, ∀ i : ZMod n,
      residueBit k (t + i) ≠ residueBit k i ∧ residueBit k (i - t) ≠ residueBit k i)
    (d : DihedralGroup n) (hd : d ≠ 1) :
    (∀ y, dihedralFlip (d * y) ≠ dihedralFlip y) ∨
      ∃ k < e, ∀ y, residueBit k (dihedralRot (d * y)) ≠ residueBit k (dihedralRot y) := by
  cases d with
  | r t =>
    right
    obtain ⟨k, hk, h1⟩ := h t (by rintro rfl; exact hd DihedralGroup.r_zero)
    refine ⟨k, hk, fun y => ?_⟩
    cases y with
    | r i => rw [DihedralGroup.r_mul_r]; exact (h1 i).1
    | sr i => rw [DihedralGroup.r_mul_sr]; exact (h1 i).2
  | sr t =>
    left
    intro y
    cases y with
    | r i => rw [DihedralGroup.sr_mul_r]; simp [dihedralFlip]
    | sr i => rw [DihedralGroup.sr_mul_sr]; simp [dihedralFlip]

/-- The binary schedule `(0, 0, 1, b, 1, a₀, a₁, 0)` for the dihedral group with eight elements. -/
def dihedral4Emit (k : ZMod 8) (s _p : DihedralGroup 4) : Fin 2 :=
  (![0, 0, 1, digit 0 (dihedralFlip s), 1, digit 0 (residueBit 0 (dihedralRot s)),
    digit 0 (residueBit 1 (dihedralRot s)), 0] : Fin 8 → Fin 2) k

theorem dihedral4Emit_isSchedule : IsSchedule 8 dihedral4Emit where
  period_le := by norm_num
  phase := phase_of_markers (by rintro _ (rfl | rfl) _ _ <;> rfl)
    (by rintro _ (rfl | rfl) _ _ <;> rfl) (by decide +kernel)
  separate := by
    intro d hd
    left
    rcases dihedral_separate (e := 2) (by decide +kernel) d hd with h | ⟨k, hk, h⟩
    · exact ⟨3, fun y _ _ => digit_ne (h y)⟩
    · interval_cases k
      · exact ⟨5, fun y _ _ => digit_ne (h y)⟩
      · exact ⟨6, fun y _ _ => digit_ne (h y)⟩

/-- **Dihedral group with eight elements.** At horizon `8` two core values are enough and one is
not. -/
theorem dihedral4_horizon_eight {G : Grid} (hG : G.H = 8) :
    IsLeast {K | Feasible (regular (DihedralGroup 4)) 1 G K} 2 := by
  constructor
  · have := feasible_of_schedule (G := G) (emit := dihedral4Emit)
      (by rw [hG]; exact dihedral4Emit_isSchedule)
    simpa using this
  · intro K hK
    exact two_le_of_feasible (by rw [DihedralGroup.nat_card]; norm_num) hK

/-- The cyclic group of order `16`. -/
abbrev Cyc16 := Multiplicative (ZMod 16)

/-- The binary schedule `(0, 0, 1, a₀, 1, a₁, a₂, a₃)` for the cyclic group of order `16`. -/
def cyc16Emit (k : ZMod 8) (s _p : Cyc16) : Fin 2 :=
  (![0, 0, 1, digit 0 (residueBit 0 s.toAdd), 1, digit 0 (residueBit 1 s.toAdd),
    digit 0 (residueBit 2 s.toAdd), digit 0 (residueBit 3 s.toAdd)] : Fin 8 → Fin 2) k

theorem cyc16Emit_isSchedule : IsSchedule 8 cyc16Emit where
  period_le := by norm_num
  phase := phase_of_markers (by rintro _ (rfl | rfl) _ _ <;> rfl)
    (by rintro _ (rfl | rfl) _ _ <;> rfl) (by decide +kernel)
  separate := by
    intro d hd
    left
    have h1 : ∀ t : ZMod 16, t ≠ 0 → ∃ k < 4, ∀ i : ZMod 16,
        residueBit k (t + i) ≠ residueBit k i := by decide +kernel
    obtain ⟨k, hk, h⟩ := h1 d.toAdd fun h0 => hd (Multiplicative.toAdd.injective h0)
    interval_cases k
    · exact ⟨3, fun y _ _ => digit_ne (h y.toAdd)⟩
    · exact ⟨5, fun y _ _ => digit_ne (h y.toAdd)⟩
    · exact ⟨6, fun y _ _ => digit_ne (h y.toAdd)⟩
    · exact ⟨7, fun y _ _ => digit_ne (h y.toAdd)⟩

/-- **Cyclic group of order `16`.** At horizon `8` two core values are enough and one is not. -/
theorem cyc16_horizon_eight {G : Grid} (hG : G.H = 8) :
    IsLeast {K | Feasible (regular Cyc16) 1 G K} 2 := by
  constructor
  · have := feasible_of_schedule (G := G) (emit := cyc16Emit)
      (by rw [hG]; exact cyc16Emit_isSchedule)
    simpa using this
  · intro K hK
    exact two_le_of_feasible (by rw [Nat.card_eq_fintype_card]; decide) hK

/-- The ternary schedule `(2, b, a₀, a₁, a₂, a₃, a₄)` for the dihedral group with `64` elements. -/
def dihedral32Emit (k : ZMod 7) (s _p : DihedralGroup 32) : Fin 3 :=
  (![2, digit 1 (dihedralFlip s), digit 1 (residueBit 0 (dihedralRot s)),
    digit 1 (residueBit 1 (dihedralRot s)), digit 1 (residueBit 2 (dihedralRot s)),
    digit 1 (residueBit 3 (dihedralRot s)), digit 1 (residueBit 4 (dihedralRot s))] :
      Fin 7 → Fin 3) k

theorem dihedral32Emit_isSchedule : IsSchedule 8 dihedral32Emit where
  period_le := by norm_num
  phase := by
    have h2 : ∀ b, digit 1 b ≠ 2 := by decide
    have h3 : ∀ k : ZMod 7, k ≠ 0 → ∀ s p, dihedral32Emit k s p ≠ 2 := by
      intro k hk s p
      have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by revert k; decide
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h2 _
    intro j j' hj
    refine ⟨-j, fun s p s' p' h => ?_⟩
    rw [add_neg_cancel] at h
    exact h3 (j' + -j) (fun h0 => hj (by rw [← sub_eq_add_neg, sub_eq_zero] at h0; exact h0.symm))
      s' p' h.symm
  separate := by
    intro d hd
    left
    rcases dihedral_separate (e := 5) (by decide +kernel) d hd with h | ⟨k, hk, h⟩
    · exact ⟨1, fun y _ _ => digit_ne (h y)⟩
    · interval_cases k
      · exact ⟨2, fun y _ _ => digit_ne (h y)⟩
      · exact ⟨3, fun y _ _ => digit_ne (h y)⟩
      · exact ⟨4, fun y _ _ => digit_ne (h y)⟩
      · exact ⟨5, fun y _ _ => digit_ne (h y)⟩
      · exact ⟨6, fun y _ _ => digit_ne (h y)⟩

/-- **Control.** Two core values do not suffice at horizon `8` for the dihedral group with `64`
elements, since the identity letter allows at most `60` states. -/
theorem dihedral32_not_feasible_two {G : Grid} (hG : G.H = 8) :
    ¬Feasible (regular (DihedralGroup 32)) 1 G 2 := by
  intro h
  have := idle_binary_eight hG h regular_reachable 1 regular_one
  rw [DihedralGroup.nat_card] at this
  omega

/-- **Dihedral group with `64` elements.** At horizon `8` exactly three core values are needed. The
counting bound `64 ≤ 2 ^ 9` alone does not exclude two. -/
theorem dihedral32_horizon_eight {G : Grid} (hG : G.H = 8) :
    IsLeast {K | Feasible (regular (DihedralGroup 32)) 1 G K} 3 := by
  constructor
  · have := feasible_of_schedule (G := G) (emit := dihedral32Emit)
      (by rw [hG]; exact dihedral32Emit_isSchedule)
    simpa using this
  · intro K hK
    have h1 := two_le_of_feasible (by rw [DihedralGroup.nat_card]; norm_num) hK
    have h2 : K ≠ 2 := by rintro rfl; exact dihedral32_not_feasible_two hG hK
    omega

/-! ### Concrete grids -/

/-- On the grid with span `1` and factor `1 / 2` the horizon is `1`, and the three actions of groups
with six elements need `4`, `3` and `3` core values. -/
theorem halfGrid_one_separation :
    (halfGrid 1 one_pos).H = 1 ∧
      IsLeast {K | Feasible (regular Sym3) 1 (halfGrid 1 one_pos) K} 4 ∧
      IsLeast {K | Feasible (regular Cyc6) 1 (halfGrid 1 one_pos) K} 3 ∧
      IsLeast {K | Feasible (actBy sym3Letters) 1 (halfGrid 1 one_pos) K} 3 :=
  have h := halfGrid_H 1 one_pos
  ⟨h, sym3_horizon_one h, cyc6_horizon_one h, sym3Letters_horizon_one h⟩

/-- On the grid with span `254` and factor `1 / 2` the groups with `6`, `8` and `16` elements need
two core values and the dihedral group with `64` elements needs three. -/
theorem gridA8_groups :
    IsLeast {K | Feasible (regular Sym3) 1 gridA8 K} 2 ∧
      IsLeast {K | Feasible (regular (DihedralGroup 4)) 1 gridA8 K} 2 ∧
      IsLeast {K | Feasible (regular Cyc16) 1 gridA8 K} 2 ∧
      IsLeast {K | Feasible (regular (DihedralGroup 32)) 1 gridA8 K} 3 :=
  ⟨sym3_horizon_eight gridA8_H, dihedral4_horizon_eight gridA8_H, cyc16_horizon_eight gridA8_H,
    dihedral32_horizon_eight gridA8_H⟩

end ContractingMemory
