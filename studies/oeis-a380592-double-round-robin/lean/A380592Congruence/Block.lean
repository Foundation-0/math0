import A380592Congruence.Table

/-!
# Rotating blocks of teams

The teams are arranged in `k` blocks of `p = q + 1` teams. Rotating one block sends level tables to
level tables. A table fixed by all `k` rotations is determined by a table on the `k` blocks
together with one pattern of `q` results for every block, and it is level exactly when the block
table is level and all patterns contain the same number of matches with a winner.
-/

namespace A380592

/-! ## Rotation of one block -/

section
variable {q : Nat}

/-- One step around the cycle. -/
def step (x : Fin (q + 1)) : Fin (q + 1) := x + 1

theorem val_iter_step (x : Fin (q + 1)) : ∀ m, (iter step m x).val = (x.val + m) % (q + 1)
  | 0 => (Nat.mod_eq_of_lt x.isLt).symm
  | m + 1 => by
    show (iter step m x + 1 : Fin (q + 1)).val = _
    rw [Fin.val_add, val_iter_step x m]
    show ((x.val + m) % (q + 1) + 1 % (q + 1)) % (q + 1) = _
    rw [← Nat.add_mod, Nat.add_assoc]

theorem iter_step_period (x : Fin (q + 1)) : iter step (q + 1) x = x := Fin.ext (by
  rw [val_iter_step, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])

theorem iter_step_inj {m : Nat} {x y : Fin (q + 1)} (hm : m ≤ q + 1)
    (h : iter step m x = iter step m y) : x = y := by
  have := congrArg (iter step (q + 1 - m)) h
  rwa [← iter_add, ← iter_add, Nat.sub_add_cancel hm, iter_step_period, iter_step_period] at this

theorem iter_step_zero (i : Fin (q + 1)) : iter step i.val 0 = i := Fin.ext (by
  rw [val_iter_step]
  show (0 + i.val) % (q + 1) = _
  rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt])

theorem iter_step_sub (i j : Fin (q + 1)) : iter step i.val (j - i) = j := Fin.ext (by
  rw [val_iter_step, Fin.sub_def]
  show ((q + 1 - i.val + j.val) % (q + 1) + i.val) % (q + 1) = _
  rw [Nat.mod_add_mod, Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_of_lt i.isLt),
    Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt])

theorem sub_step (i j : Fin (q + 1)) : step j - step i = j - i := by
  refine iter_step_inj (m := i.val + 1) i.isLt ?_
  have h1 : iter step (i.val + 1) (j - i) = step j := congrArg step (iter_step_sub i j)
  have h2 := iter_step_sub (step i) (step j)
  have h3 : (step i).val = (i.val + 1) % (q + 1) := val_iter_step i 1
  rw [h1, iter_mod step (iter_step_period _), ← h3, h2]

theorem sub_self' (i : Fin (q + 1)) : i - i = 0 :=
  iter_step_inj (Nat.le_of_lt i.isLt) ((iter_step_sub i i).trans (iter_step_zero i).symm)

theorem eq_of_sub_eq_zero {i j : Fin (q + 1)} (h : j - i = 0) : i = j := by
  have := iter_step_sub i j
  rwa [h, iter_step_zero] at this

theorem iter_step_sub_cancel (i x : Fin (q + 1)) : iter step i.val x - i = x :=
  iter_step_inj (Nat.le_of_lt i.isLt) (iter_step_sub i _)

theorem sub_sub_self' (i j : Fin (q + 1)) : i - (i - j) = j := by
  refine iter_step_inj (Nat.le_of_lt (i - j).isLt) ((iter_step_sub _ _).trans ?_)
  have h := iter_step_sub j i
  refine h.symm.trans (Fin.ext ?_)
  rw [val_iter_step, val_iter_step, Nat.add_comm]

end

variable {k q : Nat}

/-- Rotate the teams of block `c` by one place and keep every other team. -/
def rot (c : Fin k) (u : Fin k × Fin (q + 1)) : Fin k × Fin (q + 1) :=
  if u.1 = c then (u.1, step u.2) else u

theorem rot_same (a : Fin k) (i : Fin (q + 1)) : rot a (a, i) = (a, step i) := by
  simp only [rot, ↓reduceIte]

theorem rot_other {a c : Fin k} (h : a ≠ c) (i : Fin (q + 1)) : rot c (a, i) = (a, i) := by
  simp only [rot, h, ↓reduceIte]

theorem iter_rot_same (a : Fin k) (i : Fin (q + 1)) : ∀ m, iter (rot a) m (a, i) = (a, iter step m i)
  | 0 => rfl
  | m + 1 => by
    show rot a (iter (rot a) m (a, i)) = _
    rw [iter_rot_same a i m, rot_same]; rfl

theorem iter_rot_period (c : Fin k) (u : Fin k × Fin (q + 1)) : iter (rot c) (q + 1) u = u := by
  obtain ⟨a, i⟩ := u
  by_cases h : a = c
  · subst h; rw [iter_rot_same, iter_step_period]
  · exact iter_fixed _ (rot_other h i) _

theorem rot_comm (c d : Fin k) (u : Fin k × Fin (q + 1)) : rot c (rot d u) = rot d (rot c u) := by
  obtain ⟨a, i⟩ := u
  by_cases hc : a = c
  · by_cases hd : a = d
    · rw [← hc, ← hd]
    · subst hc; rw [rot_other hd, rot_same, rot_other hd]
  · by_cases hd : a = d
    · subst hd; rw [rot_same, rot_other hc, rot_other hc, rot_same]
    · rw [rot_other hd, rot_other hc, rot_other hd]

theorem rot_left (c : Fin k) (u : Fin k × Fin (q + 1)) : iter (rot c) q (rot c u) = u :=
  (iter_add (rot c) 1 u q).symm.trans (iter_rot_period c u)

theorem rot_right (c : Fin k) (u : Fin k × Fin (q + 1)) : rot c (iter (rot c) q u) = u :=
  iter_rot_period c u

/-- The action of the rotation of block `c` on level tables. -/
def act (c : Fin k) (T : LevelTable (Fin k × Fin (q + 1))) : LevelTable (Fin k × Fin (q + 1)) :=
  ⟨pull (rot c) T.1, level_pull (rot c) (iter (rot c) q) (rot_left c) (rot_right c) T.2⟩

theorem look_act (c : Fin k) (T : LevelTable (Fin k × Fin (q + 1))) (u v : Fin k × Fin (q + 1)) :
    look (act c T).1 u v = look T.1 (rot c u) (rot c v) := look_pull _ _ _ _

theorem look_iter_act (c : Fin k) (T : LevelTable (Fin k × Fin (q + 1))) :
    ∀ (m : Nat) (u v : Fin k × Fin (q + 1)),
      look (iter (act c) m T).1 u v = look T.1 (iter (rot c) m u) (iter (rot c) m v)
  | 0, _, _ => rfl
  | m + 1, u, v => by
    show look (act c (iter (act c) m T)).1 u v = _
    rw [look_act, look_iter_act c T m, iter_add (rot c) 1 u m, iter_add (rot c) 1 v m]; rfl

theorem act_period (c : Fin k) (T : LevelTable (Fin k × Fin (q + 1))) :
    iter (act c) (q + 1) T = T :=
  Subtype.ext (table_ext fun u v _ => by rw [look_iter_act, iter_rot_period, iter_rot_period])

theorem act_comm (c d : Fin k) (T : LevelTable (Fin k × Fin (q + 1))) :
    act c (act d T) = act d (act c T) :=
  Subtype.ext (table_ext fun u v _ => by
    rw [look_act, look_act, look_act, look_act, rot_comm c d u, rot_comm c d v])

/-! ## Patterns inside a block -/

/-- One result for each nonzero distance around a cycle of `q + 1` teams. -/
abbrev Pattern (q : Nat) := Fin q → Outcome

/-- The number of distances whose matches have a winner. -/
def weight (D : Pattern q) : Nat := sum fun d => (D d).decisive

theorem weight_le (D : Pattern q) : weight D ≤ q := by
  have := sum_le (α := Fin q) (f := fun d => (D d).decisive) (g := fun _ => 1)
    fun d => Outcome.decisive_le _
  rwa [sum_const, card_fin, Nat.mul_one] at this

/-- A pattern read at any distance, with a draw at distance zero. -/
def at' (D : Pattern q) (x : Fin (q + 1)) : Outcome := Fin.cases .draw D x

/-- Points taken inside a block by one team: at every nonzero distance it plays once at home and
once away, and both matches have the same result seen from the home team. -/
theorem inner_sum (D : Pattern q) (i : Fin (q + 1)) :
    (sum fun j => if i = j then 0 else (at' D (j - i)).home + (at' D (i - j)).away) =
      2 * q + weight D := by
  let g : Fin (q + 1) → Nat := fun x => Fin.cases 0 (fun d => (D d).home) x
  let g' : Fin (q + 1) → Nat := fun x => Fin.cases 0 (fun d => (D d).away) x
  have hg : ∀ x, x ≠ 0 → (at' D x).home = g x ∧ (at' D x).away = g' x := fun x => by
    refine Fin.cases ?_ (fun d => ?_) x
    · exact fun h => absurd rfl h
    · exact fun _ => ⟨rfl, rfl⟩
  have h1 : ∀ j, (if i = j then 0 else (at' D (j - i)).home + (at' D (i - j)).away) =
      g (j - i) + g' (i - j) := fun j => by
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, sub_self']
      rfl
    · have h2 : j - i ≠ 0 := fun e => h (eq_of_sub_eq_zero e)
      have h3 : i - j ≠ 0 := fun e => h (eq_of_sub_eq_zero e).symm
      simp only [h, ↓reduceIte, (hg _ h2).1, (hg _ h3).2]
  rw [sum_congr h1, sum_add,
    sum_reindex (fun j => j - i) (fun x => iter step i.val x) (iter_step_sub i)
      (iter_step_sub_cancel i) g,
    sum_reindex (fun j => i - j) (fun j => i - j) (sub_sub_self' i) (sub_sub_self' i) g',
    sum_fin_succ, sum_fin_succ]
  show 0 + (sum fun d => (D d).home) + (0 + sum fun d => (D d).away) = _
  rw [Nat.zero_add, Nat.zero_add, ← sum_add, sum_congr fun d => Outcome.home_add_away (D d),
    sum_add, sum_const, card_fin, Nat.mul_comm]
  rfl

/-! ## Tables built from blocks -/

/-- The table given by a table on the blocks and a pattern for each block. -/
def build (M : Table (Fin k)) (D : Fin k → Pattern q) : Table (Fin k × Fin (q + 1)) :=
  ofFun fun u v => if u.1 = v.1 then at' (D u.1) (v.2 - u.2) else look M u.1 v.1

theorem look_build_same (M : Table (Fin k)) (D : Fin k → Pattern q) (a : Fin k)
    (i j : Fin (q + 1)) : look (build M D) (a, i) (a, j) = at' (D a) (j - i) := by
  by_cases h : i = j
  · subst h; rw [look_self, sub_self']; rfl
  · rw [build, look_ofFun _ fun e => h (congrArg Prod.snd e)]
    simp only [↓reduceIte]

theorem look_build_other (M : Table (Fin k)) (D : Fin k → Pattern q) {a b : Fin k} (h : a ≠ b)
    (i j : Fin (q + 1)) : look (build M D) (a, i) (b, j) = look M a b := by
  rw [build, look_ofFun _ fun e => h (congrArg Prod.fst e)]
  simp only [h, ↓reduceIte]

/-- A team in block `a` scores `p` times the score of `a` in the block table, plus the points
taken inside the block. -/
theorem score_build (M : Table (Fin k)) (D : Fin k → Pattern q) (a : Fin k) (i : Fin (q + 1)) :
    score (build M D) (a, i) = (q + 1) * score M a + (2 * q + weight (D a)) := by
  have h : ∀ b, (sum fun j => points (build M D) (a, i) (b, j)) =
      (q + 1) * points M a b + if a = b then 2 * q + weight (D a) else 0 := fun b => by
    by_cases h : a = b
    · subst h
      have e : ∀ j, points (build M D) (a, i) (a, j) =
          if i = j then 0 else (at' (D a) (j - i)).home + (at' (D a) (i - j)).away := fun j => by
        rw [points_eq, look_build_same, look_build_same]
        by_cases hj : i = j
        · simp only [hj, ↓reduceIte]
        · have : ¬ (a, i) = (a, j) := fun e => hj (congrArg Prod.snd e)
          simp only [hj, this, ↓reduceIte]
      rw [sum_congr e, inner_sum, points_eq]
      simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add]
    · have e : ∀ j, points (build M D) (a, i) (b, j) = points M a b := fun j => by
        have h1 : ¬ (a, i) = (b, j) := fun e => h (congrArg Prod.fst e)
        rw [points_eq, points_eq, look_build_other M D h, look_build_other M D fun e => h e.symm]
        simp only [h, h1, ↓reduceIte]
      rw [sum_congr e, sum_const, card_fin]
      simp only [h, ↓reduceIte, Nat.add_zero]
  rw [score, sum_prod, sum_congr h, sum_add, sum_mul, sum_single]
  rfl

/-- Two blocks finish level exactly when their external scores and their pattern weights agree. -/
theorem equal_scores_iff {s t x y : Nat} (hx : x ≤ q) (hy : y ≤ q) :
    (q + 1) * s + (2 * q + x) = (q + 1) * t + (2 * q + y) ↔ s = t ∧ x = y := by
  constructor
  · intro h
    rw [Nat.add_left_comm, Nat.add_left_comm _ (2 * q)] at h
    have h := Nat.add_left_cancel h
    have r := congrArg (· % (q + 1)) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hx),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hy)] at r
    subst r
    exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) (Nat.add_right_cancel h), rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem level_build (M : Table (Fin k)) (D : Fin k → Pattern q) :
    Level (build M D) ↔ Level M ∧ ∀ a b, weight (D a) = weight (D b) := by
  constructor
  · intro h
    have h' : ∀ a b, score M a = score M b ∧ weight (D a) = weight (D b) := fun a b => by
      have := h (a, 0) (b, 0)
      rw [score_build, score_build] at this
      exact (equal_scores_iff (weight_le _) (weight_le _)).mp this
    exact ⟨fun a b => (h' a b).1, fun a b => (h' a b).2⟩
  · rintro ⟨h1, h2⟩ ⟨a, i⟩ ⟨b, j⟩
    rw [score_build, score_build, h1 a b, h2 a b]

theorem act_build (c : Fin k) (M : Table (Fin k)) (D : Fin k → Pattern q)
    (h : Level (build M D)) : act c ⟨build M D, h⟩ = ⟨build M D, h⟩ := by
  refine Subtype.ext (table_ext fun ⟨a, i⟩ ⟨b, j⟩ _ => ?_)
  rw [look_act]
  show look (build M D) (rot c (a, i)) (rot c (b, j)) = look (build M D) (a, i) (b, j)
  have hr : ∀ a i, ∃ i', rot (q := q) c (a, i) = (a, i') := fun a i => by
    by_cases h : a = c
    · subst h; exact ⟨_, rot_same _ _⟩
    · exact ⟨_, rot_other h _⟩
  by_cases hab : a = b
  · subst hab
    by_cases hc : a = c
    · subst hc
      rw [rot_same, rot_same, look_build_same, look_build_same, sub_step]
    · rw [rot_other hc, rot_other hc]
  · obtain ⟨i', hi⟩ := hr a i
    obtain ⟨j', hj⟩ := hr b j
    rw [hi, hj, look_build_other M D hab, look_build_other M D hab]

/-! ## Collapse of the fixed tables -/

/-- The table on blocks, read off from the first team of each block. -/
def quotient (T : Table (Fin k × Fin (q + 1))) : Table (Fin k) :=
  ofFun fun a b => look T (a, 0) (b, 0)

/-- The pattern of each block, read off from its first team. -/
def inner (T : Table (Fin k × Fin (q + 1))) (a : Fin k) : Pattern q :=
  fun d => look T (a, 0) (a, d.succ)

theorem at_inner (T : Table (Fin k × Fin (q + 1))) (a : Fin k) (x : Fin (q + 1)) :
    at' (inner T a) x = look T (a, 0) (a, x) := by
  refine Fin.cases ?_ (fun d => ?_) x
  · exact (look_self T _).symm
  · rfl

/-- A table fixed by all rotations is built from its quotient and its patterns. -/
theorem fixed_eq_build (T : LevelTable (Fin k × Fin (q + 1))) (h : ∀ c, act c T = T) :
    build (quotient T.1) (inner T.1) = T.1 := by
  have hi : ∀ c m u v, look T.1 (iter (rot c) m u) (iter (rot c) m v) = look T.1 u v :=
    fun c m u v => by rw [← look_iter_act, iter_fixed _ (h c)]
  refine table_ext fun ⟨a, i⟩ ⟨b, j⟩ _ => ?_
  by_cases hab : a = b
  · subst hab
    rw [look_build_same, at_inner, ← hi a i.val, iter_rot_same, iter_rot_same, iter_step_zero,
      iter_step_sub]
  · have hba : b ≠ a := fun e => hab e.symm
    rw [look_build_other _ _ hab, quotient, look_ofFun _ hab, ← hi a i.val, iter_rot_same,
      iter_fixed _ (rot_other hba 0), ← hi b j.val, iter_rot_same, iter_fixed _ (rot_other hab _),
      iter_step_zero, iter_step_zero]

theorem quotient_build (M : Table (Fin k)) (D : Fin k → Pattern q) : quotient (build M D) = M :=
  table_ext fun a b h => by rw [quotient, look_ofFun _ h, look_build_other M D h]

theorem inner_build (M : Table (Fin k)) (D : Fin k → Pattern q) : inner (build M D) = D := by
  funext a d
  have h0 : d.succ - 0 = d.succ := iter_step_sub 0 d.succ
  show look (build M D) (a, 0) (a, d.succ) = D a d
  rw [look_build_same, h0]; rfl

/-- The level tables fixed by all block rotations correspond exactly to pairs of a level table on
the blocks and a family of patterns of equal weight. -/
theorem card_fixed_eq (k q : Nat) :
    card {T : LevelTable (Fin k × Fin (q + 1)) // ∀ c, act c T = T} =
      a k * card {D : Fin k → Pattern q // ∀ a b, weight (D a) = weight (D b)} := by
  rw [a, ← card_prod]
  refine card_congr
    (fun T => have h := (level_build _ _).mp ((fixed_eq_build T.1 T.2).symm ▸ T.1.2)
      (⟨quotient T.1.1, h.1⟩, ⟨inner T.1.1, h.2⟩))
    (fun x => ⟨⟨build x.1.1 x.2.1, (level_build _ _).mpr ⟨x.1.2, x.2.2⟩⟩, fun c => act_build c _ _ _⟩)
    (fun T => ?_) (fun x => ?_)
  · exact Subtype.ext (Subtype.ext (fixed_eq_build T.1 T.2))
  · exact Prod.ext (Subtype.ext (quotient_build _ _)) (Subtype.ext (inner_build _ _))

end A380592
