import Eim1Cert.Basic
/-!
# What moves when one time is raised

A schedule obeys lower bounds along edges. An edge `u → v` with slack `s` forces the
displacements to satisfy `p u ≤ p v + s`. Raise the vertex `r` by `h`.
-/
namespace Eim1.Lift

/-- `Path E r v len`: a path from `r` to `v` whose slacks add up to `len`. -/
inductive Path (E : Nat → Nat → Nat → Prop) (r : Nat) : Nat → Nat → Prop
  | nil : Path E r r 0
  | snoc {u v a s} : Path E r u a → E u v s → Path E r v (a + s)

/-- `d v` is the distance from `r`, or `none` when `v` cannot be reached. -/
def IsDist (E : Nat → Nat → Nat → Prop) (r : Nat) (d : Nat → Option Nat) : Prop :=
  ∀ v, (∀ a, d v = some a → Path E r v a ∧ ∀ b, Path E r v b → a ≤ b) ∧
    (d v = none → ∀ b, ¬ Path E r v b)

/-- The displacement `(h - d_v)_+`, zero at unreachable vertices. -/
def move (h : Nat) : Option Nat → Nat
  | none => 0
  | some a => h - a

/-- The displacement `p` keeps every constraint and raises `r` by at least `h`. -/
def Feasible (E : Nat → Nat → Nat → Prop) (r h : Nat) (p : Nat → Nat) : Prop :=
  h ≤ p r ∧ ∀ u v s, E u v s → p u ≤ p v + s

theorem dist_edge {E r d} (hd : IsDist E r d) {u v s a} (e : E u v s) (hu : d u = some a) :
    ∃ b, d v = some b ∧ b ≤ a + s := by
  have p := Path.snoc ((hd u).1 a hu).1 e
  match hv : d v with
  | none => exact absurd p ((hd v).2 hv _)
  | some b => exact ⟨b, rfl, ((hd v).1 b hv).2 _ p⟩

theorem dist_root {E r d} (hd : IsDist E r d) : d r = some 0 := by
  match h : d r with
  | none => exact absurd .nil ((hd r).2 h 0)
  | some a => rw [Nat.le_zero.mp (((hd r).1 a h).2 0 .nil)]

/-- The displacement `(h - d_v)_+` keeps every constraint. -/
theorem move_feasible {E r d} (hd : IsDist E r d) (h : Nat) : Feasible E r h fun v => move h (d v) := by
  constructor
  · show h ≤ move h (d r); rw [dist_root hd]; exact Nat.le_refl h
  · intro u v s e
    show move h (d u) ≤ move h (d v) + s
    match hu : d u with
    | none => exact Nat.zero_le _
    | some a =>
      obtain ⟨b, hv, hb⟩ := dist_edge hd e hu
      rw [hv]
      show h - a ≤ h - b + s
      apply Nat.sub_le_iff_le_add.mpr
      have := Nat.sub_le_iff_le_add.mp (Nat.le_refl (h - b))
      refine Nat.le_trans this (Nat.le_trans (Nat.add_le_add_left hb _) (Nat.le_of_eq ?_))
      rw [Nat.add_assoc, Nat.add_comm a s]

/-- **It is the least one.** Any allowed displacement is at least `(h - d_v)_+` everywhere. -/
theorem move_least {E r d} (hd : IsDist E r d) {h p} (hp : Feasible E r h p) (v : Nat) :
    move h (d v) ≤ p v := by
  match hv : d v with
  | none => exact Nat.zero_le _
  | some a =>
    have key : ∀ {v b}, Path E r v b → h ≤ p v + b := by
      intro v b q
      induction q with
      | nil => exact hp.1
      | snoc _ e ih =>
        refine Nat.le_trans ih (Nat.le_trans (Nat.add_le_add_right (hp.2 _ _ _ e) _) (Nat.le_of_eq ?_))
        rw [Nat.add_assoc, Nat.add_left_cancel_iff, Nat.add_comm]
    exact Nat.sub_le_iff_le_add.mpr (key ((hd v).1 a hv).1)

/-- The vertices that move are those nearer than `h`. -/
theorem moves_iff (h : Nat) (o : Option Nat) : 0 < move h o ↔ ∃ a, o = some a ∧ a < h := by
  match o with
  | none => exact ⟨fun q => absurd q (Nat.lt_irrefl 0), fun ⟨_, e, _⟩ => by cases e⟩
  | some a =>
    exact ⟨fun q => ⟨a, rfl, Nat.lt_of_sub_pos q⟩, fun ⟨b, e, q⟩ => by cases e; exact Nat.sub_pos_of_lt q⟩

/-- **When an edge with slack becomes tight.** The new slack is `s + p v - p u`. It is zero
exactly when the shortest way to `v` runs through this edge and the lift has reached `v`. -/
theorem tight_iff {E r d} (hd : IsDist E r d) {u v s h} (e : E u v s) (hs : 0 < s) :
    move h (d u) = move h (d v) + s ↔ ∃ a, d u = some a ∧ d v = some (a + s) ∧ a + s ≤ h := by
  constructor
  · intro q
    match hu : d u with
    | none =>
      rw [hu] at q
      exact absurd (Nat.le_trans (Nat.le_add_left s _) (Nat.le_of_eq q.symm)) (Nat.not_le.mpr hs)
    | some a =>
      obtain ⟨b, hv, hb⟩ := dist_edge hd e hu
      rw [hu, hv] at q
      have q : h - a = h - b + s := q
      refine ⟨a, rfl, ?_⟩
      have ha : a + s ≤ h := by
        have : s ≤ h - a := q ▸ Nat.le_add_left _ _
        have ah : a ≤ h := Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le hs this))
        have := Nat.add_le_add_left this a
        rwa [Nat.add_sub_cancel' ah] at this
      have bh : b ≤ h := Nat.le_trans hb ha
      have : a + s = b := by
        obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le ha
        obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le bh
        have e1 : h - a = s + x := by rw [hx, Nat.add_assoc]; exact Nat.add_sub_cancel_left _ _
        have e2 : h - b = y := by rw [hy]; exact Nat.add_sub_cancel_left _ _
        rw [e1, e2, Nat.add_comm y] at q
        have : x = y := Nat.add_left_cancel q
        exact Nat.add_right_cancel (this ▸ hx.symm.trans hy)
      exact ⟨by rw [this]; exact hv, ha⟩
  · intro ⟨a, hu, hv, q⟩
    rw [hu, hv]
    show h - a = h - (a + s) + s
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le q
    rw [hx, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm]

/-- **When a tight edge lets go.** An edge without slack stays tight for every lift exactly
when both ends are equally far away. -/
theorem release_iff {a b : Nat} (hb : b ≤ a) : (∀ h, h - a = h - b) ↔ a = b := by
  constructor
  · intro q
    have := q a
    rw [Nat.sub_self] at this
    exact Nat.le_antisymm (Nat.le_of_sub_eq_zero this.symm) hb
  · intro q _; rw [q]

end Eim1.Lift
