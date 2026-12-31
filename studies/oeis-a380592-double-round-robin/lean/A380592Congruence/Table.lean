import A380592Congruence.Orbit

/-!
# Double round-robin tables

A fixture is an ordered pair of distinct teams, the home team first. A table assigns a win, a draw
or a loss (seen from the home team) to every fixture. The count `a n` is the exact number of tables
on `n` labelled teams in which all teams finish on the same number of points.
-/

namespace A380592

/-- The result of a match, seen from the home team. -/
inductive Outcome where
  | win | draw | loss
  deriving DecidableEq

namespace Outcome

/-- Points for the home team. -/
def home : Outcome → Nat
  | win => 3
  | draw => 1
  | loss => 0

/-- Points for the visitors. -/
def away : Outcome → Nat
  | win => 0
  | draw => 1
  | loss => 3

/-- One for a match with a winner, zero for a draw. -/
def decisive : Outcome → Nat
  | win => 1
  | draw => 0
  | loss => 1

theorem home_add_away : ∀ o : Outcome, o.home + o.away = 2 + o.decisive
  | win => rfl
  | draw => rfl
  | loss => rfl

theorem decisive_le : ∀ o : Outcome, o.decisive ≤ 1
  | win => Nat.le_refl 1
  | draw => Nat.zero_le 1
  | loss => Nat.le_refl 1

end Outcome

instance instOutcome : Finite Outcome :=
  ⟨[.win, .draw, .loss], by decide, fun o => by cases o <;> decide⟩

/-- Ordered pairs of distinct teams, home team first. -/
abbrev Fixture (V : Type) := {e : V × V // e.1 ≠ e.2}

/-- One result for every fixture. -/
abbrev Table (V : Type) := Fixture V → Outcome

variable {V : Type} [DecidableEq V]

/-- The points that `v` takes from its two matches against `w`. A team does not play itself. -/
def points (T : Table V) (v w : V) : Nat :=
  if h : v = w then 0 else (T ⟨(v, w), h⟩).home + (T ⟨(w, v), fun e => h e.symm⟩).away

/-- The final score of `v`. -/
def score [Finite V] (T : Table V) (v : V) : Nat := sum fun w => points T v w

/-- All teams finish on the same score. -/
def Level [Finite V] (T : Table V) : Prop := ∀ v w, score T v = score T w

instance [Finite V] : DecidablePred (Level (V := V)) := fun T =>
  inferInstanceAs (Decidable (∀ v w, score T v = score T w))

/-- The tables in which all teams finish on the same score. -/
abbrev LevelTable (V : Type) [DecidableEq V] [Finite V] := {T : Table V // Level T}

/-- The number of tables on `n` labelled teams with equal final scores (OEIS A380592). -/
def a (n : Nat) : Nat := card (LevelTable (Fin n))

/-- Equal scores mean that there is one common score. -/
theorem level_iff_exists [Finite V] (T : Table V) : Level T ↔ ∃ s, ∀ v, score T v = s := by
  constructor
  · intro h
    cases e : (Finite.elems : List V) with
    | nil => exact ⟨0, fun v => absurd (Finite.complete v) (by rw [e]; exact List.not_mem_nil)⟩
    | cons v _ => exact ⟨score T v, fun w => h w v⟩
  · rintro ⟨s, h⟩ v w
    rw [h v, h w]

/-! ## Total lookup -/

/-- The result of `v` at home to `w`, extended by a draw on the diagonal. -/
def look (T : Table V) (v w : V) : Outcome := if h : v = w then .draw else T ⟨(v, w), h⟩

/-- The table read off from a total function. -/
def ofFun (F : V → V → Outcome) : Table V := fun e => F e.1.1 e.1.2

theorem look_self (T : Table V) (v : V) : look T v v = .draw := by
  simp only [look, ↓reduceDIte]

theorem look_fixture (T : Table V) (e : Fixture V) : look T e.1.1 e.1.2 = T e := by
  simp only [look, e.2, ↓reduceDIte]

theorem look_ofFun (F : V → V → Outcome) {v w : V} (h : v ≠ w) : look (ofFun F) v w = F v w := by
  simp only [look, h, ↓reduceDIte, ofFun]

theorem table_ext {S T : Table V} (h : ∀ v w, v ≠ w → look S v w = look T v w) : S = T := by
  funext e
  rw [← look_fixture S, ← look_fixture T, h _ _ e.2]

theorem points_eq (T : Table V) (v w : V) :
    points T v w = if v = w then 0 else (look T v w).home + (look T w v).away := by
  by_cases h : v = w
  · simp only [points, h, ↓reduceDIte, ↓reduceIte]
  · have h' : ¬ w = v := fun e => h e.symm
    simp only [points, look, h, h', ↓reduceDIte, ↓reduceIte]

/-! ## Relabelling the teams -/

section
variable {W : Type} [DecidableEq W]

/-- Relabel a table along an injective map of teams. -/
def pull (e : V → W) (T : Table W) : Table V := ofFun fun v w => look T (e v) (e w)

theorem look_pull (e : V → W) (T : Table W) (v w : V) :
    look (pull e T) v w = look T (e v) (e w) := by
  by_cases h : v = w
  · rw [h, look_self, look_self]
  · exact look_ofFun _ h

theorem points_pull {e : V → W} (he : ∀ v w, e v = e w → v = w) (T : Table W) (v w : V) :
    points (pull e T) v w = points T (e v) (e w) := by
  rw [points_eq, points_eq, look_pull, look_pull]
  by_cases h : v = w
  · simp only [h, ↓reduceIte]
  · have : ¬ e v = e w := fun x => h (he v w x)
    simp only [h, this, ↓reduceIte]

variable [Finite V] [Finite W]

theorem score_pull (e : V → W) (g : W → V) (hge : ∀ v, g (e v) = v) (heg : ∀ w, e (g w) = w)
    (T : Table W) (v : V) : score (pull e T) v = score T (e v) := by
  have he : ∀ v w, e v = e w → v = w := fun v w h => by rw [← hge v, ← hge w, h]
  rw [score, sum_congr fun w => points_pull he T v w]
  exact sum_reindex e g hge heg fun w => points T (e v) w

theorem level_pull (e : V → W) (g : W → V) (hge : ∀ v, g (e v) = v) (heg : ∀ w, e (g w) = w)
    {T : Table W} (h : Level T) : Level (pull e T) := fun v w => by
  rw [score_pull e g hge heg, score_pull e g hge heg]; exact h _ _

/-- The number of level tables depends only on the number of teams. -/
theorem card_level_congr (e : V → W) (g : W → V) (hge : ∀ v, g (e v) = v)
    (heg : ∀ w, e (g w) = w) : card (LevelTable V) = card (LevelTable W) := by
  refine card_congr (fun T => ⟨pull g T.1, level_pull g e heg hge T.2⟩)
    (fun T => ⟨pull e T.1, level_pull e g hge heg T.2⟩) (fun T => ?_) (fun T => ?_)
  · refine Subtype.ext (table_ext fun v w _ => ?_)
    show look (pull e (pull g T.1)) v w = _
    rw [look_pull, look_pull, hge, hge]
  · refine Subtype.ext (table_ext fun v w _ => ?_)
    show look (pull g (pull e T.1)) v w = _
    rw [look_pull, look_pull, heg, heg]

end

/-! ## Total points -/

/-- The number of matches with a winner. -/
def decisiveCount [Finite V] (T : Table V) : Nat := sum fun e : V × V => (look T e.1 e.2).decisive

/-- The number of ordered pairs of distinct teams, as a sum. -/
theorem sum_off_diagonal [Finite V] (c : Nat) :
    (sum fun v : V => sum fun w : V => if v = w then 0 else c) + card V * c =
      card V * (card V * c) := by
  have h : ∀ v : V, (sum fun w : V => if v = w then 0 else c) + c = card V * c := fun v => by
    rw [← sum_const (α := V) c]
    conv => lhs; arg 2; rw [← sum_single v c]
    rw [← sum_add]
    refine sum_congr fun w => ?_
    by_cases e : v = w <;> simp only [e, ↓reduceIte, Nat.zero_add, Nat.add_zero]
  have e := (sum_add (fun v : V => sum fun w : V => if v = w then 0 else c) fun _ => c).symm.trans
    (sum_congr h)
  rwa [sum_const, sum_const] at e

/-- Every match awards two points plus one more when it has a winner. The total over all teams is
therefore `2 n (n - 1)` plus the number of matches with a winner. -/
theorem total_points [Finite V] (T : Table V) :
    sum (score T) = card V * (card V - 1) * 2 + decisiveCount T := by
  have e1 : sum (score T) = sum fun v => sum fun w =>
      (if v = w then 0 else 2) + (look T v w).decisive := by
    have h1 : ∀ v, score T v = (sum fun w => if v = w then 0 else (look T v w).home) +
        sum fun w => if v = w then 0 else (look T w v).away := fun v => by
      rw [← sum_add]
      refine sum_congr fun w => ?_
      rw [points_eq]
      by_cases h : v = w <;> simp only [h, ↓reduceIte, Nat.add_zero]
    rw [sum_congr h1, sum_add, sum_comm fun v w => if v = w then 0 else (look T w v).away, ← sum_add]
    refine sum_congr fun v => ?_
    rw [← sum_add]
    refine sum_congr fun w => ?_
    by_cases h : v = w
    · subst h; simp only [↓reduceIte, look_self, Outcome.decisive]
    · have h' : ¬ w = v := fun e => h e.symm
      simp only [h, h', ↓reduceIte, Outcome.home_add_away]
  have e2 := sum_off_diagonal (V := V) 2
  rw [e1, sum_congr fun v => sum_add _ _, sum_add, decisiveCount, sum_prod]
  refine congrArg (· + _) (Nat.add_right_cancel (e2.trans ?_))
  cases card V with
  | zero => rfl
  | succ n => rw [Nat.add_sub_cancel, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.mul_succ]

/-- The number of matches with a winner is at most the number of matches. -/
theorem decisiveCount_le [Finite V] (T : Table V) : decisiveCount T ≤ card V * (card V - 1) := by
  have h : decisiveCount T ≤ sum fun v : V => sum fun w : V => if v = w then 0 else 1 := by
    rw [decisiveCount, sum_prod]
    refine sum_le fun v => sum_le fun w => ?_
    by_cases h : v = w
    · subst h; simp only [look_self, Outcome.decisive, ↓reduceIte]; exact Nat.le_refl 0
    · simp only [h, ↓reduceIte]; exact Outcome.decisive_le _
  refine Nat.le_trans h (Nat.le_of_add_le_add_right (b := card V * 1) ?_)
  rw [sum_off_diagonal]
  cases card V with
  | zero => exact Nat.le_refl _
  | succ n => rw [Nat.add_sub_cancel, Nat.mul_one, ← Nat.mul_succ]; exact Nat.le_refl _

/-- The points of all teams together lie between `2 n (n - 1)` and `3 n (n - 1)`. -/
theorem total_points_bounds [Finite V] (T : Table V) :
    2 * (card V * (card V - 1)) ≤ sum (score T) ∧ sum (score T) ≤ 3 * (card V * (card V - 1)) := by
  rw [total_points, Nat.mul_comm _ 2]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.succ_mul 2]
  exact Nat.add_le_add_left (decisiveCount_le T) _

/-- A common score lies between `2 (n - 1)` and `3 (n - 1)`. -/
theorem common_score_bounds {n s : Nat} (hn : 0 < n) (T : Table (Fin n))
    (h : ∀ v, score T v = s) : 2 * (n - 1) ≤ s ∧ s ≤ 3 * (n - 1) := by
  have := total_points_bounds T
  rw [sum_congr h, sum_const, card_fin, Nat.mul_left_comm 2, Nat.mul_left_comm 3] at this
  exact ⟨Nat.le_of_mul_le_mul_left this.1 hn, Nat.le_of_mul_le_mul_left this.2 hn⟩

end A380592
