import CycleWilf.Orbit

/-!
# Counting the avoiders

`cav n σ` is computed from an explicit list of all permutations of `Fin n`. `isCard_cav` shows that
it is the number of permutations that avoid `σ`.
-/

namespace CycleWilf

/-! ## The size of a set -/

/-- The set given by `P` has exactly `m` elements. -/
def IsCard {α : Type} (P : α → Prop) (m : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ a, a ∈ l ↔ P a) ∧ l.length = m

theorem nodup_map {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun x y hne e => hne (hf x y e)) h

/-- An injective map from `P` to `Q` shows that `P` is no larger than `Q`. -/
theorem IsCard.le {α β : Type} {P : α → Prop} {Q : β → Prop} {a b : Nat} (hP : IsCard P a)
    (hQ : IsCard Q b) (f : α → β) (hf : ∀ x y, f x = f y → x = y) (hPQ : ∀ x, P x → Q (f x)) :
    a ≤ b := by
  obtain ⟨l, h1, h2, rfl⟩ := hP
  obtain ⟨m, _, h4, rfl⟩ := hQ
  have := length_le_of_subset (m := m) (nodup_map hf h1) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (h4 _).mpr (hPQ x ((h2 x).mp hx))
  rwa [List.length_map] at this

/-- A set has only one size. -/
theorem IsCard.unique {α : Type} {P : α → Prop} {a b : Nat} (h : IsCard P a) (h' : IsCard P b) :
    a = b :=
  Nat.le_antisymm (h.le h' id (fun _ _ e => e) fun _ p => p)
    (h'.le h id (fun _ _ e => e) fun _ p => p)

/-! ## All maps and all permutations -/

/-- Put `a` in front of the map `f`. -/
def cons {k n : Nat} (a : Fin n) (f : Fin k → Fin n) : Fin (k + 1) → Fin n :=
  fun i => Fin.cases a f i

/-- All maps from `Fin k` to `Fin n`. -/
def allMaps (n : Nat) : (k : Nat) → List (Fin k → Fin n)
  | 0 => [fun i => i.elim0]
  | k + 1 => (finList n).flatMap fun a => (allMaps n k).map (cons a)

theorem mem_allMaps {n : Nat} : ∀ {k : Nat} (f : Fin k → Fin n), f ∈ allMaps n k
  | 0, f => List.mem_singleton.mpr (funext fun i => i.elim0)
  | k + 1, f => by
    refine List.mem_flatMap.mpr ⟨f 0, mem_finList _, List.mem_map.mpr
      ⟨fun i => f i.succ, mem_allMaps _, funext fun i => ?_⟩⟩
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

instance decExistsMap {n k : Nat} (P : (Fin k → Fin n) → Prop) [DecidablePred P] :
    Decidable (∃ f, P f) :=
  match decExistsMem P (allMaps n k) with
  | isTrue h => isTrue (h.elim fun x hx => ⟨x, hx.2⟩)
  | isFalse h => isFalse fun ⟨x, hx⟩ => h ⟨x, mem_allMaps x, hx⟩

/-- The permutation with map `f` and inverse `g`, if these are inverse to each other. -/
def mk? {n : Nat} (f g : Fin n → Fin n) : List (Perm n) :=
  if h : (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) then [⟨f, g, h.1, h.2⟩] else []

instance {n : Nat} : DecidableEq (Perm n) := fun π ρ =>
  decidable_of_iff (∀ x, π x = ρ x) ⟨Perm.ext, fun h _ => by rw [h]⟩

/-- Remove repeated entries. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: l => if x ∈ dedup l then dedup l else x :: dedup l

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ dedup l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: l => by
    unfold dedup
    split
    · rename_i h
      rw [mem_dedup, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ mem_dedup.mp h) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_dedup]

theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ l : List α, (dedup l).Nodup
  | [] => List.Pairwise.nil
  | y :: l => by
    unfold dedup
    split
    · exact nodup_dedup l
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, nodup_dedup l⟩

/-- All permutations of `Fin n`, each listed once. -/
def allPerms (n : Nat) : List (Perm n) :=
  dedup ((allMaps n n).flatMap fun f => (allMaps n n).flatMap fun g => mk? f g)

theorem mem_allPerms {n : Nat} (π : Perm n) : π ∈ allPerms n := by
  refine mem_dedup.mpr (List.mem_flatMap.mpr ⟨π.toFun, mem_allMaps _,
    List.mem_flatMap.mpr ⟨π.invFun, mem_allMaps _, ?_⟩⟩)
  unfold mk?
  split
  · exact List.mem_singleton.mpr rfl
  · rename_i h; exact absurd ⟨π.left_inv, π.right_inv⟩ h

/-! ## Containment is decidable -/

theorem contains_iff {n k : Nat} (π : Perm n) (σ : Perm k) : CycleContains π σ ↔
    ∃ f : Fin k → Fin n, (∀ i j, i < j → f i < f j) ∧ ∀ i, ∃ t : Nat, t < n + 1 ∧ (0 < t ∧
      iter π t (f i) = f (σ i) ∧ ¬ ∃ j : Nat, j < t ∧ 0 < j ∧ ∃ l, f l = iter π j (f i)) := by
  refine exists_congr fun f => and_congr Iff.rfl (forall_congr' fun i => ⟨?_, ?_⟩)
  · rintro ⟨t, h1, h2, h3⟩
    obtain ⟨p, hp, hn, hx, _⟩ := period π (f i)
    refine ⟨t, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_not_lt fun h => ?_) hn), h1, h2, ?_⟩
    · exact h3 p hp h ⟨i, hx.symm⟩
    · rintro ⟨j, h4, h5, h6⟩; exact h3 j h5 h4 h6
  · rintro ⟨t, _, h1, h2, h3⟩
    exact ⟨t, h1, h2, fun j h4 h5 h6 => h3 ⟨j, h5, h4, h6⟩⟩

instance {n k : Nat} (π : Perm n) (σ : Perm k) : Decidable (CycleContains π σ) :=
  decidable_of_iff _ (contains_iff π σ).symm

/-- `cav n σ` is the number of permutations of `Fin n` that cycle-avoid `σ`. -/
def cav {k : Nat} (n : Nat) (σ : Perm k) : Nat :=
  ((allPerms n).filter fun π => decide (¬ CycleContains π σ)).length

theorem isCard_cav {k : Nat} (n : Nat) (σ : Perm k) :
    IsCard (fun π : Perm n => ¬ CycleContains π σ) (cav n σ) := by
  refine ⟨_, List.Pairwise.filter _ (nodup_dedup _), fun π => ?_, rfl⟩
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨And.right, fun h => ⟨mem_allPerms π, h⟩⟩

end CycleWilf
