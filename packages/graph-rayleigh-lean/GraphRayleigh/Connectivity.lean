import GraphRayleigh.Dirichlet

/-! Strict positivity of the two-terminal response, with no connectedness
assumption on the rest of the network. -/
open ContinuumWaveAlgebra
namespace GraphRayleigh

/-- An undirected walk along edges of strictly positive conductance. -/
inductive Linked (g : Graph) : Nat → Nat → Prop where
  | refl (i : Nat) : Linked g i i
  | edge (e : Edge) (he : e ∈ g) (hw : 0 < e.w) : Linked g e.u e.v
  | symm {i j : Nat} : Linked g i j → Linked g j i
  | trans {i j k : Nat} : Linked g i j → Linked g j k → Linked g i k

/-- Every endpoint of a conducting edge is free or one of the two terminals. -/
def Covers (g : Graph) (s : List Nat) (a b : Nat) : Prop :=
  ∀ e, e ∈ g → 0 < e.w →
    (e.u ∈ s ∨ e.u = a ∨ e.u = b) ∧ (e.v ∈ s ∨ e.v = a ∨ e.v = b)

variable {g : Graph} {a b : Nat}

private theorem lift_walk (e : Edge) (h : Linked g a b) : Linked (e :: g) a b := by
  induction h with
  | refl i => exact .refl i
  | edge f hf hw => exact .edge f (.tail _ hf) hw
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

theorem Linked.equal_of_zero {p : Voltage} (h : Linked g a b) (hz : energy g p = 0) :
    p a = p b := by
  induction h with
  | refl _ => rfl
  | edge e he hw => exact (energy_zero_iff g p).mp hz e he hw
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

-- Label each component by one of its vertices. A positive edge merges
-- the label of its first endpoint into that of its second endpoint.
private theorem components (g : Graph) :
    ∃ f : Nat → Nat, (∀ e, e ∈ g → 0 < e.w → f e.u = f e.v) ∧
      ∀ i, Linked g i (f i) := by
  induction g with
  | nil =>
    exact ⟨id, fun _ hm => False.elim (List.not_mem_nil hm), Linked.refl⟩
  | cons e es ih =>
    obtain ⟨f, flat, path⟩ := ih
    cases Nat.eq_zero_or_pos e.w with
    | inl hz =>
      refine ⟨f, ?_, fun i => lift_walk e (path i)⟩
      intro x hx hw
      cases split_mem hx with
      | inl eq =>
        subst x
        exact False.elim (Nat.ne_of_gt hw hz)
      | inr ht => exact flat x ht hw
    | inr hp =>
      let merge := fun j => if j = f e.u then f e.v else j
      refine ⟨fun i => merge (f i), ?_, ?_⟩
      · intro x hx hw
        cases split_mem hx with
        | inl eq =>
          subst x
          change merge (f e.u) = merge (f e.v)
          unfold merge
          rw [ite_eq_left rfl]
          split <;> rfl
        | inr ht => exact congrArg merge (flat x ht hw)
      · intro i
        apply (lift_walk e (path i)).trans
        change Linked _ (f i) (merge (f i))
        unfold merge
        split
        · rename_i hi
          rw [hi]
          exact (lift_walk e (path e.u)).symm.trans
            ((Linked.edge e (.head _) hp).trans (lift_walk e (path e.v)))
        · exact .refl _

-- A constructive decision procedure keeps the voltage patch axiom-free.
private def member (i : Nat) : (s : List Nat) → Decidable (i ∈ s)
  | [] => .isFalse List.not_mem_nil
  | j :: s => by
    cases Nat.decEq i j with
    | isTrue h => subst j; exact .isTrue (.head _)
    | isFalse hn =>
      cases member i s with
      | isTrue h => exact .isTrue (.tail _ h)
      | isFalse ht => exact .isFalse (fun h => (split_mem h).elim hn ht)

variable {s : List Nat} {p : Voltage}

/-- Construct either a conducting walk or an explicit voltage with
zero dissipation respecting all fixed values, even on isolated vertices. -/
theorem linked_or_insulating (hcover : Covers g s a b) (p : Voltage) :
    Linked g a b ∨ ∃ q, Agrees s q p ∧ energy g q = 0 := by
  obtain ⟨f, flat, path⟩ := components g
  cases Decidable.em (f b = f a) with
  | inl eq =>
    have hb := path b
    rw [eq] at hb
    exact .inl ((path a).trans hb.symm)
  | inr ne =>
    let color := fun j => if j = f a then p a else p b
    letI : ∀ i : Nat, Decidable (i ∈ s) := fun i => member i s
    let q := fun i => if i ∈ s then color (f i) else p i
    have fixed : Agrees s q p := fun _ hi => ite_eq_right hi
    have onGraph : ∀ i, (i ∈ s ∨ i = a ∨ i = b) → q i = color (f i) := by
      intro i hi
      cases Decidable.em (i ∈ s) with
      | inl hm => exact ite_eq_left hm
      | inr hm =>
        rw [fixed i hm]
        cases hi with
        | inl mem => exact False.elim (hm mem)
        | inr h =>
          cases h with
          | inl ha => subst i; exact (ite_eq_left rfl).symm
          | inr hb => subst i; exact (ite_eq_right ne).symm
    refine .inr ⟨q, fixed, (energy_zero_iff g q).mpr ?_⟩
    intro e he hw
    obtain ⟨hu, hv⟩ := hcover e he hw
    rw [onGraph _ hu, onGraph _ hv, flat e he hw]

/-- A harmonic solution with distinct terminal voltages dissipates strictly
positive power exactly when a conducting walk joins the terminals. -/
theorem positive_iff_linked (hp : Harmonic g s p) (hcover : Covers g s a b)
    (hab : p a ≠ p b) : 0 < energy g p ↔ Linked g a b := by
  constructor
  · intro h
    cases linked_or_insulating hcover p with
    | inl hlink => exact hlink
    | inr hzero =>
      obtain ⟨q, hq, hz⟩ := hzero
      have bad := ilt_of_lt_of_le h (minimum hp hq)
      rw [hz] at bad
      exact False.elim (ilt_irrefl _ bad)
  · intro hlink
    cases ilt_or_ge 0 (energy g p) with
    | inl hpos => exact hpos
    | inr hle =>
      have hz := ile_antisymm hle (energy_nonneg g p)
      exact False.elim (hab (hlink.equal_of_zero hz))

end GraphRayleigh
