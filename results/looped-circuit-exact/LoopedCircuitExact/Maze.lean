/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import LoopedCircuitExact.Transpose

namespace LoopedCircuitExact
open Cross
namespace Maze

variable {H W : Nat}

structure Board (H W : Nat) where
  goal : Grid H W
  pass : Grid H W → Prop
  valid : pass goal

variable (b : Board H W)

def edge (p q : Grid H W) : Prop :=
  b.pass p ∧ b.pass q ∧
    (p.1.val - q.1.val + (q.1.val - p.1.val) +
     (p.2.val - q.2.val) + (q.2.val - p.2.val) = 1)

def step (v : Grid H W → Prop) (p : Grid H W) : Prop :=
  p = b.goal ∨ v p ∨ ∃ q, edge b p q ∧ v q

def wave : Nat → Grid H W → Prop
  | 0 => fun p => p = b.goal
  | n+1 => step b (wave n)

theorem monotone {u v : Grid H W → Prop} (h : ∀ p, u p → v p) (p : Grid H W) :
    step b u p → step b v p := by
  rintro (e|hp|⟨q, e, hq⟩)
  · exact .inl e
  · exact .inr (.inl (h p hp))
  · exact .inr (.inr ⟨q, e, h q hq⟩)

theorem grows {t n : Nat} (h : t ≤ n) (p : Grid H W) : wave b t p → wave b n p := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun hp => .inr (.inl (ih hp))

theorem frozen {t n : Nat} (eq : wave b (t+1) = wave b t) (h : t ≤ n) :
    wave b n = wave b t := by
  induction h with
  | refl => rfl
  | step _ ih => rw [wave, ih]; exact eq

/-- The first fixed time is exactly the maximum distance of a reachable cell. -/
theorem radius (t : Nat) : wave b (t+1) = wave b t ↔
    ∀ n p, wave b n p → wave b t p := by
  constructor
  · intro e n p hp
    by_cases h : n ≤ t
    · exact grows b h p hp
    rw [frozen b e (by omega : t ≤ n)] at hp
    exact hp
  · intro h
    funext p
    exact propext ⟨h _ p, grows b (by omega) p⟩

open scoped Classical in
private noncomputable def seen (t : Nat) :=
  (cells H W).filter fun p => decide (wave b t p)

private theorem mem_seen (t : Nat) (p : Grid H W) : p ∈ seen b t ↔ wave b t p := by
  simp [seen, enumeration.2 p]

open scoped Classical in
private theorem sub (t : Nat) : (seen b t).Sublist (seen b (t+1)) := by
  have e : (seen b (t+1)).filter (fun p => decide (wave b t p)) = seen b t := by
    unfold seen
    rw [List.filter_filter]
    congr 1
    funext p
    by_cases hp : wave b t p
    · simp [hp, grows b (Nat.le_succ t) p hp]
    simp [hp]
  exact e ▸ List.filter_sublist

private theorem strictGrowth (t : Nat) (ne : wave b (t+1) ≠ wave b t) :
    (seen b t).length < (seen b (t+1)).length := by
  have h := sub b t
  apply Nat.lt_of_le_of_ne h.length_le
  intro eq
  apply ne
  funext p
  rw [← mem_seen, ← mem_seen, h.eq_of_length eq]

private theorem count (t : Nat) (ne : wave b (t+1) ≠ wave b t) :
    t+2 ≤ (seen b (t+1)).length := by
  induction t with
  | zero =>
    have := List.length_pos_of_mem ((mem_seen b 0 b.goal).2 rfl)
    exact Nat.lt_of_le_of_lt this (strictGrowth b 0 ne)
  | succ t ih =>
    have prev : wave b (t+1) ≠ wave b t := fun he =>
      ne (by rw [wave, he]; exact he)
    exact Nat.lt_of_le_of_lt (ih prev) (strictGrowth b _ ne)

theorem finite (t : Nat) (ht : H*W ≤ t+1) : wave b (t+1) = wave b t := by
  apply Classical.byContradiction
  intro ne
  have h := count b t ne
  have le : (seen b (t+1)).length ≤ (cells H W).length := List.length_filter_le _ _
  simp [cells, Nat.mul_comm W H] at le
  omega

def first (p : Grid H W) (d : Nat) :=
  wave b d p ∧ ∀ t, t < d → ¬wave b t p

theorem parent {p : Grid H W} {d : Nat} (h : first b p (d+1)) :
    ∃ q, edge b p q ∧ first b q d := by
  have prev := h.2 d (by omega)
  rcases h.1 with e|hp|⟨q, e, hq⟩
  · exact False.elim (h.2 0 (by omega) e)
  · contradiction
  refine ⟨q, e, hq, ?_⟩
  intro t ht w
  exact h.2 (t+1) (by omega) (.inr (.inr ⟨q, e, w⟩))

/-- Any shortest-path tie break is allowed. After the last hop the
pointer stays at the goal. -/
def trace (p : Grid H W) (d : Nat) (f : Nat → Grid H W) :=
  f 0 = p ∧ (∀ t, first b (f t) (d-t)) ∧ ∀ t, t < d → edge b (f t) (f (t+1))

theorem path {p : Grid H W} {d : Nat} (h : first b p d) :
    ∃ f, trace b p d f := by
  induction d generalizing p with
  | zero => exact ⟨fun _ => p, rfl, fun t => by simpa using h, fun _ ht => by omega⟩
  | succ d ih =>
    obtain ⟨q, e, hq⟩ := parent b h
    obtain ⟨f, hf, dist, adj⟩ := ih hq
    refine ⟨fun t => Nat.casesOn t p f, rfl, ?_, ?_⟩
    · intro t
      cases t with
      | zero => exact h
      | succ t => simpa using dist t
    · intro t ht
      cases t with
      | zero => change edge b p (f 0); rw [hf]; exact e
      | succ t => exact adj t (by omega)

/-- Stop expanding on the first visit to the start, then walk back. -/
def state (d : Nat) (f : Nat → Grid H W) (t : Nat) :=
  (wave b (min t d), f (t-d))

theorem sharp {p : Grid H W} {d : Nat} (h : first b p d)
    {f : Nat → Grid H W} (hf : trace b p d f) (t : Nat) :
    state b d f (t+1) = state b d f t ↔ 2*d ≤ t := by
  have goal (i : Nat) (hi : d ≤ i) : f i = b.goal := by
    have e := (hf.2.1 i).1
    rw [Nat.sub_eq_zero_of_le hi] at e
    exact e
  constructor
  · intro eq
    by_cases ht : t < d
    · have e := congrArg Prod.fst eq
      simp only [state, Nat.min_eq_left ht, Nat.min_eq_left (Nat.le_of_lt ht)] at e
      exact False.elim (h.2 t ht ((radius b t).mp e d p h.1))
    have e := congrArg Prod.snd eq
    simp only [state] at e
    by_cases late : 2*d ≤ t
    · exact late
    have a := (hf.2.1 (t+1-d)).1
    rw [e] at a
    exact False.elim ((hf.2.1 (t-d)).2 _ (by omega) a)
  · intro ht
    simp only [state, Nat.min_eq_right (by omega : d ≤ t+1),
      Nat.min_eq_right (by omega : d ≤ t), goal (t+1-d) (by omega), goal (t-d) (by omega)]

end Maze
open Maze

theorem maze_monotone_absorbing_2D {H W : Nat} (b : Board H W) :
    (∀ u v : Grid H W → Prop, (∀ p, u p → v p) → ∀ p, step b u p → step b v p) ∧
    (∀ v, step b v b.goal) ∧
    (∀ t, H*W ≤ t+1 → wave b (t+1) = wave b t) ∧
    (∀ p d, first b p d → ∃ f, trace b p d f ∧
      ∀ t, state b d f (t+1) = state b d f t ↔ 2*d ≤ t) := by
  refine ⟨fun _ _ => monotone b, fun _ => .inl rfl, finite b, ?_⟩
  intro p d h
  obtain ⟨f,hf⟩ := path b h
  exact ⟨f, hf, sharp b h hf⟩

private theorem two_steps {H W : Nat} {b : Board H W} {p q : Grid H W}
    (pq : edge b p q) (qg : edge b q b.goal) (ne : p ≠ b.goal)
    (far : ¬edge b p b.goal) : first b p 2 := by
  refine ⟨.inr (.inr ⟨q, pq, .inr (.inr ⟨b.goal, qg, rfl⟩)⟩), ?_⟩
  intro t ht w
  have h := grows b (show t ≤ 1 by omega) _ w
  rcases h with e|e|⟨v, adj, eq⟩
  · exact ne e
  · exact ne e
  change v = b.goal at eq
  exact far (eq ▸ adj)

def squareBoard : Board 2 2 := ⟨(0,0), fun _ => True, trivial⟩

theorem diagonal : first squareBoard (1,1) 2 :=
  two_steps (q := (1,0)) ⟨trivial,trivial,rfl⟩ ⟨trivial,trivial,rfl⟩ (by decide)
    (fun adj => (by decide : ¬ (2 : Nat) = 1) adj.2.2)

def corridor : Board 1 3 := ⟨(0,0), fun _ => True, trivial⟩

theorem tight_grid_bound : wave corridor 2 ≠ wave corridor 1 := by
  have h : first corridor (0,2) 2 :=
    two_steps (q := (0,1)) ⟨trivial,trivial,rfl⟩ ⟨trivial,trivial,rfl⟩ (by decide)
      (fun adj => (by decide : ¬ (2 : Nat) = 1) adj.2.2)
  intro e
  exact h.2 1 (by decide) ((radius corridor 1).mp e 2 _ h.1)

end LoopedCircuitExact
