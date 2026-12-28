/-!
# Rank: covers of a failure relation by rectangles

A claim owes some of `n` limitations. A setting puts some limitations in
force. The claim fails at the setting when a limitation it owes is in force.
The rank of this relation is the least number of rectangles that cover it.

* `cover_lower_bound`: a fooling family of size `n` forces `n` rectangles.
* `rank_eq_of_single_failures`: with one claim per single failure the rank is
  exactly `n`.
* `rank_three_iff`: for three limitations, the exact condition for rank
  three. It is weaker than asking for the three single failures.
-/

namespace FactoringTrustExt

/-- A cover of `F` by rectangles `A i × B i`. -/
def Cover {Φ Stg ι : Type} (F : Φ → Stg → Prop) (A : ι → Φ → Prop) (B : ι → Stg → Prop) : Prop :=
  ∀ φ s, F φ s ↔ ∃ i, A i φ ∧ B i s

/-- An injection between finite index sets bounds their sizes. -/
theorem le_of_injective {n m : Nat} (f : Fin n → Fin m) (hf : ∀ i j, f i = f j → i = j) :
    n ≤ m := by
  have hnd : ((List.finRange n).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_finRange n).imp fun hne e => hne (hf _ _ e)
  have := List.Nodup.length_le_of_subset hnd (l₂ := List.finRange m)
    fun x _ => List.mem_finRange x
  rwa [List.length_map, List.length_finRange, List.length_finRange] at this

/-- **Fooling bound.** Rows `f i` and columns `g i` with `F (f i) (g i)`, and
    never both `F (f i) (g j)` and `F (f j) (g i)` for `i ≠ j`, force at
    least `n` rectangles. -/
theorem cover_lower_bound {Φ Stg : Type} {F : Φ → Stg → Prop} {n m : Nat}
    (f : Fin n → Φ) (g : Fin n → Stg) (hdiag : ∀ i, F (f i) (g i))
    (hoff : ∀ i j, i ≠ j → ¬ (F (f i) (g j) ∧ F (f j) (g i)))
    {A : Fin m → Φ → Prop} {B : Fin m → Stg → Prop} (hc : Cover F A B) : n ≤ m := by
  have pick : ∀ i, ∃ r, A r (f i) ∧ B r (g i) := fun i => (hc _ _).mp (hdiag i)
  refine le_of_injective (fun i => Classical.choose (pick i)) fun i j e => ?_
  have hi := Classical.choose_spec (pick i)
  have hj := Classical.choose_spec (pick j)
  refine Classical.byContradiction fun hne => hoff i j hne ?_
  replace e : Classical.choose (pick i) = Classical.choose (pick j) := e
  exact ⟨(hc _ _).mpr ⟨_, hi.1, e ▸ hj.2⟩, (hc _ _).mpr ⟨_, hj.1, e ▸ hi.2⟩⟩

/-- `φ` fails at `s`: a limitation it owes is in force. -/
def Fails {Φ : Type} {n : Nat} (τ : Φ → Fin n → Prop) (φ : Φ) (s : Fin n → Prop) : Prop :=
  ∃ k, τ φ k ∧ s k

theorem fails_cover {Φ : Type} {n : Nat} (τ : Φ → Fin n → Prop) :
    Cover (Fails τ) (fun k φ => τ φ k) (fun k s => s k) := fun _ _ => Iff.rfl

/-- **A weaker non-degeneracy condition.** Claims `f k` with `f k` owing `k`,
    and no two of them owing each other's limitation, already force `n`
    rectangles. -/
theorem rank_of_transversal {Φ : Type} {n : Nat} {τ : Φ → Fin n → Prop} (f : Fin n → Φ)
    (hdiag : ∀ k, τ (f k) k) (hoff : ∀ i j, i ≠ j → ¬ (τ (f i) j ∧ τ (f j) i))
    {m : Nat} {A : Fin m → Φ → Prop} {B : Fin m → (Fin n → Prop) → Prop}
    (hc : Cover (Fails τ) A B) : n ≤ m := by
  refine cover_lower_bound f (fun k j => j = k) (fun k => ⟨k, hdiag k, rfl⟩) ?_ hc
  rintro i j hne ⟨⟨a, h1, rfl⟩, ⟨b, h2, rfl⟩⟩
  exact hoff _ _ hne ⟨h1, h2⟩

/-- **Exact rank.** When each limitation is owed alone by some claim, `n`
    rectangles cover the failure relation and no smaller number does. -/
theorem rank_eq_of_single_failures {Φ : Type} {n : Nat} (τ : Φ → Fin n → Prop)
    (h : ∀ k, ∃ φ, ∀ j, τ φ j ↔ j = k) :
    (∃ (A : Fin n → Φ → Prop) (B : Fin n → (Fin n → Prop) → Prop), Cover (Fails τ) A B) ∧
    ∀ m (A : Fin m → Φ → Prop) (B : Fin m → (Fin n → Prop) → Prop),
      Cover (Fails τ) A B → n ≤ m := by
  refine ⟨⟨_, _, fails_cover τ⟩, fun m A B hc => ?_⟩
  refine rank_of_transversal (fun k => Classical.choose (h k))
    (fun k => (Classical.choose_spec (h k) k).mpr rfl) ?_ hc
  rintro i j hne ⟨h1, -⟩
  exact hne ((Classical.choose_spec (h i) j).mp h1).symm

/-! ## The exact condition at three limitations -/

/-- A set of owed limitations, as three bits. -/
abbrev Owed3 := Bool × Bool × Bool

/-- The eight owed sets. -/
def all8 : List Owed3 :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

theorem mem_all8 (a : Owed3) : a ∈ all8 := by
  obtain ⟨a, b, c⟩ := a
  cases a <;> cases b <;> cases c <;> decide

/-- Whether `u` lies inside `a`. -/
def inside (u a : Owed3) : Bool := (!u.1 || a.1) && (!u.2.1 || a.2.1) && (!u.2.2 || a.2.2)

/-- The part of `a` that `u` supplies: all of `u` when `u` is inside `a`. -/
def part (u a : Owed3) : Owed3 := if inside u a then u else (false, false, false)

/-- `a` is the union of the parts that `u` and `v` supply. -/
def spans (u v a : Owed3) : Bool :=
  (a.1 == ((part u a).1 || (part v a).1)) &&
  (a.2.1 == ((part u a).2.1 || (part v a).2.1)) &&
  (a.2.2 == ((part u a).2.2 || (part v a).2.2))

/-- Three owed sets `a ∋ 0`, `b ∋ 1`, `c ∋ 2`, no two owing each other's
    limitation. -/
def clash (a b c : Owed3) : Bool :=
  a.1 && b.2.1 && c.2.2 && !(a.2.1 && b.1) && !(a.2.2 && c.1) && !(b.2.2 && c.2.1)

/-- A family of owed sets, read off its eight membership bits. -/
def famOf (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Owed3 → Bool
  | (false, false, false) => b0
  | (false, false, true) => b1
  | (false, true, false) => b2
  | (false, true, true) => b3
  | (true, false, false) => b4
  | (true, false, true) => b5
  | (true, true, false) => b6
  | (true, true, true) => b7

def hasClash (fam : Owed3 → Bool) : Bool :=
  all8.any fun a => fam a && all8.any fun b => fam b && all8.any fun c => fam c && clash a b c

def hasSpan (fam : Owed3 → Bool) : Bool :=
  all8.any fun u => all8.any fun v => all8.all fun a => !fam a || spans u v a

/-- Every one of the 256 families has a clash or is spanned by two sets. -/
theorem clash_or_span : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    (hasClash (famOf b0 b1 b2 b3 b4 b5 b6 b7) || hasSpan (famOf b0 b1 b2 b3 b4 b5 b6 b7))
      = true := by
  decide +kernel

theorem famOf_eq (fam : Owed3 → Bool) :
    fam = famOf (fam (false, false, false)) (fam (false, false, true)) (fam (false, true, false))
      (fam (false, true, true)) (fam (true, false, false)) (fam (true, false, true))
      (fam (true, true, false)) (fam (true, true, true)) := by
  funext ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- `φ` fails at the setting `s`, three limitations, as bits. -/
def Fails3 {Φ : Type} (τ : Φ → Owed3) (φ : Φ) (s : Owed3) : Prop :=
  ((τ φ).1 = true ∧ s.1 = true) ∨ ((τ φ).2.1 = true ∧ s.2.1 = true) ∨
    ((τ φ).2.2 = true ∧ s.2.2 = true)

theorem spans_iff : ∀ u v a s : Owed3, spans u v a = true →
    ((a.1 = true ∧ s.1 = true ∨ a.2.1 = true ∧ s.2.1 = true ∨ a.2.2 = true ∧ s.2.2 = true) ↔
      (inside u a = true ∧
        (u.1 = true ∧ s.1 = true ∨ u.2.1 = true ∧ s.2.1 = true ∨ u.2.2 = true ∧ s.2.2 = true)) ∨
      (inside v a = true ∧
        (v.1 = true ∧ s.1 = true ∨ v.2.1 = true ∧ s.2.1 = true ∨ v.2.2 = true ∧ s.2.2 = true))) := by
  rintro ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩ ⟨a0, a1, a2⟩ ⟨s0, s1, s2⟩
  revert u0 u1 u2 v0 v1 v2 a0 a1 a2 s0 s1 s2
  decide +kernel

/-- **The exact non-degeneracy condition for rank three.** Two rectangles
    fail to cover the failure relation exactly when some three claims owe
    `0`, `1` and `2` in turn and no two of them owe each other's limitation.
    The three single failures are one such triple, not the only kind. -/
theorem rank_three_iff {Φ : Type} (τ : Φ → Owed3) :
    (¬ ∃ (A : Fin 2 → Φ → Prop) (B : Fin 2 → Owed3 → Prop), Cover (Fails3 τ) A B) ↔
      ∃ x y z : Φ, clash (τ x) (τ y) (τ z) = true := by
  constructor
  · intro hno
    refine Classical.byContradiction fun hnc => hno ?_
    let fam : Owed3 → Bool := fun a => @decide (∃ φ, τ φ = a) (Classical.propDecidable _)
    have hfam : ∀ a, fam a = true ↔ ∃ φ, τ φ = a := fun a => by simp [fam]
    have h := clash_or_span (fam (false, false, false)) (fam (false, false, true))
      (fam (false, true, false)) (fam (false, true, true)) (fam (true, false, false))
      (fam (true, false, true)) (fam (true, true, false)) (fam (true, true, true))
    rw [← famOf_eq fam, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [hasClash, List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨a, -, ha, b, -, hb, c, -, hc, h⟩ := h
      obtain ⟨x, rfl⟩ := (hfam a).mp ha
      obtain ⟨y, rfl⟩ := (hfam b).mp hb
      obtain ⟨z, rfl⟩ := (hfam c).mp hc
      exact absurd ⟨x, y, z, h⟩ hnc
    · simp only [hasSpan, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨u, -, v, -, h⟩ := h
      let pick : Fin 2 → Owed3 := fun i => if i = 0 then u else v
      refine ⟨fun i φ => inside (pick i) (τ φ) = true, fun i s =>
        ((pick i).1 = true ∧ s.1 = true) ∨ ((pick i).2.1 = true ∧ s.2.1 = true) ∨
          ((pick i).2.2 = true ∧ s.2.2 = true), fun φ s => ?_⟩
      have hs : spans u v (τ φ) = true := by
        rcases h (τ φ) (mem_all8 _) with h | h
        · rw [(hfam _).mpr ⟨φ, rfl⟩] at h
          exact Bool.noConfusion h
        · exact h
      refine (spans_iff u v (τ φ) s hs).trans ⟨?_, ?_⟩
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      · rintro ⟨i, h⟩
        match i with
        | 0 => exact Or.inl h
        | 1 => exact Or.inr h
  · rintro ⟨x, y, z, h⟩ ⟨A, B, hc⟩
    simp only [clash, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    obtain ⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hxy⟩, hxz⟩, hyz⟩ := h
    let f : Fin 3 → Φ := fun i => match i with
      | 0 => x
      | 1 => y
      | 2 => z
    let g : Fin 3 → Owed3 := fun i => match i with
      | 0 => (true, false, false)
      | 1 => (false, true, false)
      | 2 => (false, false, true)
    have := cover_lower_bound f g (F := Fails3 τ) ?_ ?_ hc
    · omega
    · intro i
      match i with
      | 0 => exact Or.inl ⟨hx, rfl⟩
      | 1 => exact Or.inr (Or.inl ⟨hy, rfl⟩)
      | 2 => exact Or.inr (Or.inr ⟨hz, rfl⟩)
    · intro i j hne
      match i, j with
      | 0, 0 => exact absurd rfl hne
      | 1, 1 => exact absurd rfl hne
      | 2, 2 => exact absurd rfl hne
      | 0, 1 => simp [f, g, Fails3]; grind
      | 1, 0 => simp [f, g, Fails3]; grind
      | 0, 2 => simp [f, g, Fails3]; grind
      | 2, 0 => simp [f, g, Fails3]; grind
      | 1, 2 => simp [f, g, Fails3]; grind
      | 2, 1 => simp [f, g, Fails3]; grind

/-- Rank three with no claim that owes the first limitation alone, and none
    that owes the second alone. -/
theorem rank_three_without_singles :
    ∃ τ : Fin 3 → Owed3, (∀ i, τ i ≠ (true, false, false)) ∧ (∀ i, τ i ≠ (false, true, false)) ∧
      ¬ ∃ (A : Fin 2 → Fin 3 → Prop) (B : Fin 2 → Owed3 → Prop), Cover (Fails3 τ) A B := by
  let τ : Fin 3 → Owed3 := fun i => match i with
    | 0 => (true, true, false)
    | 1 => (false, true, true)
    | 2 => (true, false, true)
  refine ⟨τ, by decide, by decide, (rank_three_iff τ).mpr ⟨0, 1, 2, ?_⟩⟩
  decide

end FactoringTrustExt
