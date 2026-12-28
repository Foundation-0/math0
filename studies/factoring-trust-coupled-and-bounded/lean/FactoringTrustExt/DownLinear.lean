import FactoringTrustExt.Model

/-!
# DownLinear: when divergence between two views is permanent

Two states are consistent when one grows into the other. Divergence is the
failure of consistency. The question is when divergence, once seen, survives
every later step of both views.

* `divergence_iff_forkStable`: the exact condition, for an arbitrary
  reflexive relation. Transitivity is not used.
* `forkStable_iff_downLinear`: with transitivity the condition is that the
  past of every state is a chain.
* `short_path`: without transitivity the past can be a chain and divergence
  still heals.
* `ancestor_downLinear`: every parent function gives a down-linear growth.
  Lists under prefix are one case. Trees of any branching are another.
* `diamond_heals`: a state with two incomparable parents breaks it.
-/

namespace FactoringTrustExt

variable {R : Type}

/-- One of the two states grows into the other. -/
def Consistent (G : Growth R) (a b : R) : Prop := G.grow a b ∨ G.grow b a

/-- The past of every state is a chain. -/
def DownLinear (G : Growth R) : Prop :=
  ∀ a b c, G.grow a c → G.grow b c → Consistent G a b

/-- Divergent states have only divergent successors. -/
def ForkStable (G : Growth R) : Prop :=
  ∀ a a' b b', G.grow a a' → G.grow b b' → ¬ Consistent G a b → ¬ Consistent G a' b'

/-- **Exact condition, no transitivity.** Divergence of two views persists,
    for every system and every pair of growth-preserving views, exactly when
    the growth is fork stable. -/
theorem divergence_iff_forkStable (G : Growth R) :
    (∀ (Y : Type) (H : Growth Y) (f g : Y → R),
        (∀ y z, H.grow y z → G.grow (f y) (f z)) → (∀ y z, H.grow y z → G.grow (g y) (g z)) →
        Monotone H (fun y (_ : Unit) => ¬ Consistent G (f y) (g y))) ↔ ForkStable G := by
  constructor
  · intro h a a' b b' ha hb hd
    exact h (R × R) ⟨fun p q => G.grow p.1 q.1 ∧ G.grow p.2 q.2, fun p => ⟨G.refl _, G.refl _⟩⟩
      Prod.fst Prod.snd (fun _ _ h => h.1) (fun _ _ h => h.2) (a, b) (a', b') () hd ⟨ha, hb⟩
  · intro h Y H f g hf hg y z _ hd hs
    exact h _ _ _ _ (hf y z hs) (hg y z hs) hd

theorem ForkStable.downLinear {G : Growth R} (h : ForkStable G) : DownLinear G :=
  fun a b c ha hb => Classical.byContradiction fun hd =>
    h a c b c ha hb hd (Or.inl (G.refl c))

/-- With transitivity, fork stability is down-linearity. -/
theorem forkStable_iff_downLinear {G : Growth R}
    (ht : ∀ a b c, G.grow a b → G.grow b c → G.grow a c) : ForkStable G ↔ DownLinear G := by
  refine ⟨ForkStable.downLinear, fun h a a' b b' ha hb hd hc => hd ?_⟩
  rcases hc with hc | hc
  · exact h a b b' (ht _ _ _ ha hc) hb
  · exact h a b a' ha (ht _ _ _ hb hc)

/-- Three states, each growing into itself and the next. -/
def path3 : Growth (Fin 3) :=
  ⟨fun a b => a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2), fun _ => Or.inl rfl⟩

/-- **Transitivity cannot be dropped** from `forkStable_iff_downLinear`. -/
theorem short_path : DownLinear path3 ∧ ¬ ForkStable path3 := by
  constructor
  · unfold DownLinear Consistent path3
    decide
  · intro h
    exact h 0 1 2 2 (by simp [path3]) (by simp [path3]) (by simp [Consistent, path3])
      (by simp [Consistent, path3])

/-- `n` steps along a parent function. -/
def climb (parent : R → R) : Nat → R → R
  | 0, a => a
  | n + 1, a => climb parent n (parent a)

theorem climb_add (parent : R → R) (n m : Nat) (a : R) :
    climb parent (n + m) a = climb parent m (climb parent n a) := by
  induction n generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; exact ih (parent a)

/-- Growth from ancestor to descendant. -/
def ancestor (parent : R → R) : Growth R :=
  ⟨fun a b => ∃ n, climb parent n b = a, fun _ => ⟨0, rfl⟩⟩

theorem ancestor_trans (parent : R → R) :
    ∀ a b c, (ancestor parent).grow a b → (ancestor parent).grow b c →
      (ancestor parent).grow a c := by
  rintro _ _ c ⟨n, rfl⟩ ⟨m, rfl⟩
  exact ⟨m + n, climb_add parent m n c⟩

/-- **One parent per state is enough.** No list, tree or finiteness
    hypothesis. -/
theorem ancestor_downLinear (parent : R → R) : DownLinear (ancestor parent) := by
  rintro _ _ c ⟨n, rfl⟩ ⟨m, rfl⟩
  rcases Nat.le_total n m with h | h
  · refine Or.inr ⟨m - n, ?_⟩
    rw [← climb_add, Nat.add_sub_cancel' h]
  · refine Or.inl ⟨n - m, ?_⟩
    rw [← climb_add, Nat.add_sub_cancel' h]

theorem ancestor_forkStable (parent : R → R) : ForkStable (ancestor parent) :=
  (forkStable_iff_downLinear (ancestor_trans parent)).mpr (ancestor_downLinear parent)

/-- Four states: `0` below `1` and `2`, both below `3`. -/
def diamond : Growth (Fin 4) :=
  ⟨fun a b => a = b ∨ a = 0 ∨ b = 3, fun _ => Or.inl rfl⟩

/-- **Two parents break it.** The diamond is transitive, its middle states
    diverge, and one step merges them. -/
theorem diamond_heals :
    (∀ a b c, diamond.grow a b → diamond.grow b c → diamond.grow a c) ∧
      ¬ Consistent diamond 1 2 ∧ diamond.grow 1 3 ∧ diamond.grow 2 3 ∧ ¬ ForkStable diamond := by
  have h12 : ¬ Consistent diamond 1 2 := by simp [Consistent, diamond]
  refine ⟨?_, h12, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), fun h => ?_⟩
  · unfold diamond
    decide
  · exact h 1 3 2 3 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) h12 (Or.inl (Or.inl rfl))

end FactoringTrustExt
