import CycleWilf.Mirror

/-!
# The bijection

Fix `π`. An entry `x` is *active* if some smaller entry lies in another cycle. The map `flip π`
reverses the order of the active entries inside each cycle and fixes all other entries. The
bijection `phi` sends `π` to its conjugate by `flip π`.
-/

namespace CycleWilf

variable {n : Nat}

/-- Some entry smaller than `x` lies in another cycle of `π`. -/
def Active (π : Perm n) (x : Fin n) : Prop := ∃ z, z < x ∧ ¬ Same π z x

instance (π : Perm n) (x : Fin n) : Decidable (Active π x) :=
  inferInstanceAs (Decidable (∃ z, z < x ∧ ¬ Same π z x))

/-- The active entries in the cycle of `x`, in increasing order. -/
def block (π : Perm n) (x : Fin n) : List (Fin n) :=
  (finList n).filter fun y => decide (Active π y ∧ Same π x y)

theorem mem_block {π : Perm n} {x y : Fin n} : y ∈ block π x ↔ Active π y ∧ Same π x y := by
  unfold block
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨And.right, fun h => ⟨mem_finList y, h⟩⟩

theorem sorted_block (π : Perm n) (x : Fin n) : (block π x).Pairwise (· < ·) :=
  List.Pairwise.filter _ (sorted_finList n)

/-- Two permutations with the same cycle sets have the same blocks. -/
theorem block_congr {π ρ : Perm n} (h : ∀ x y, Same π x y ↔ Same ρ x y) {x x' : Fin n}
    (hx : Same π x x') : block π x = block ρ x' := by
  unfold block
  refine congrArg (fun p => List.filter p (finList n)) (funext fun y => ?_)
  refine decide_eq_decide.mpr (and_congr ?_ ⟨fun e => (h _ _).mp (hx.symm.trans e),
    fun e => hx.trans ((h _ _).mpr e)⟩)
  exact exists_congr fun z => and_congr Iff.rfl (not_congr (h z y))

/-- Reverse the order of the active entries inside each cycle. -/
def flip (π : Perm n) (x : Fin n) : Fin n := if Active π x then mirror (block π x) x else x

theorem flip_of_not {π : Perm n} {x : Fin n} (h : ¬ Active π x) : flip π x = x := ite_eq_right h

theorem flip_opp {π : Perm n} {x : Fin n} (h : Active π x) : Opp (block π x) x (flip π x) := by
  unfold flip
  rw [ite_eq_left h]
  exact opp_mirror (mem_block.mpr ⟨h, Same.refl π x⟩)

theorem flip_active {π : Perm n} {x : Fin n} (h : Active π x) : Active π (flip π x) :=
  (mem_block.mp (flip_opp h).mem).1

theorem flip_same (π : Perm n) (x : Fin n) : Same π x (flip π x) := by
  by_cases h : Active π x
  · exact (mem_block.mp (flip_opp h).mem).2
  · rw [flip_of_not h]; exact Same.refl π x

theorem flip_flip (π : Perm n) (x : Fin n) : flip π (flip π x) = x := by
  by_cases h : Active π x
  · have h1 := flip_opp (flip_active h)
    rw [← block_congr (fun _ _ => Iff.rfl) (flip_same π x)] at h1
    exact h1.unique (sorted_block π x) (flip_opp h).symm
  · rw [flip_of_not h, flip_of_not h]

/-- On active entries of one cycle, `flip` reverses the order. -/
theorem flip_lt {π : Perm n} {x y : Fin n} (hx : Active π x) (hy : Active π y) (h : Same π x y)
    (hlt : x < y) : flip π y < flip π x := by
  have h1 := flip_opp hy
  rw [← block_congr (fun _ _ => Iff.rfl) h] at h1
  exact (flip_opp hx).lt (sorted_block π x) h1 hlt

theorem flip_congr {π ρ : Perm n} (h : ∀ x y, Same π x y ↔ Same ρ x y) (x : Fin n) :
    flip π x = flip ρ x := by
  have ha : Active π x ↔ Active ρ x :=
    exists_congr fun z => and_congr Iff.rfl (not_congr (h z x))
  by_cases hx : Active π x
  · unfold flip
    rw [ite_eq_left hx, ite_eq_left (ha.mp hx), block_congr h (Same.refl π x)]
  · rw [flip_of_not hx, flip_of_not fun h' => hx (ha.mpr h')]

/-- The bijection: conjugate `π` by `flip π`. -/
def phi (π : Perm n) : Perm n where
  toFun x := flip π (π (flip π x))
  invFun x := flip π (π.invFun (flip π x))
  left_inv x := by rw [flip_flip, π.left_inv, flip_flip]
  right_inv x := by rw [flip_flip, π.right_inv, flip_flip]

theorem iter_phi (π : Perm n) : ∀ (t : Nat) (x : Fin n),
    iter (phi π) t (flip π x) = flip π (iter π t x)
  | 0, _ => rfl
  | t + 1, x => by
    show iter (phi π) t (flip π (π (flip π (flip π x)))) = _
    rw [flip_flip]
    exact iter_phi π t (π x)

/-- `phi π` has the same cycle sets as `π`. -/
theorem same_phi (π : Perm n) (x y : Fin n) : Same π x y ↔ Same (phi π) x y := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (flip_same π x).symm.trans (h.trans (flip_same π y))
    refine ⟨t, ?_⟩
    have := iter_phi π t (flip π x)
    rwa [flip_flip, ht, flip_flip] at this
  · rintro ⟨t, ht⟩
    have := iter_phi π t (flip π x)
    rw [flip_flip, ht] at this
    refine (flip_same π x).trans (Same.trans ⟨t, rfl⟩ ?_)
    rw [this]
    exact flip_same π _

/-- `phi` is its own inverse. -/
theorem phi_phi (π : Perm n) : phi (phi π) = π := by
  refine Perm.ext fun x => ?_
  show flip (phi π) (flip π (π (flip π (flip (phi π) x)))) = π x
  rw [← flip_congr (same_phi π), ← flip_congr (same_phi π), flip_flip, flip_flip]

theorem phi_inj {π ρ : Perm n} (h : phi π = phi ρ) : π = ρ := by
  rw [← phi_phi π, h, phi_phi]

/-! ## Patterns with a smallest fixed point -/

/-- The pattern with fixed point `0` followed by `c` on the larger entries. -/
def plus {k : Nat} (c : Perm k) : Perm (k + 1) where
  toFun i := Fin.cases 0 (fun j => (c j).succ) i
  invFun i := Fin.cases 0 (fun j => (c.invFun j).succ) i
  left_inv i := by
    refine Fin.cases rfl (fun j => ?_) i
    show (c.invFun (c j)).succ = _
    rw [c.left_inv]
  right_inv i := by
    refine Fin.cases rfl (fun j => ?_) i
    show (c (c.invFun j)).succ = _
    rw [c.right_inv]

theorem plus_zero {k : Nat} (c : Perm k) : plus c 0 = 0 := rfl

theorem plus_succ {k : Nat} (c : Perm k) (j : Fin k) : plus c j.succ = (c j).succ := rfl

/-- Reverse-complement: conjugation by the order reversal. -/
def rc {k : Nat} (c : Perm k) : Perm k := revPerm * c * revPerm

theorem rc_apply {k : Nat} (c : Perm k) (i : Fin k) : rc c i = rev (c (rev i)) := rfl

theorem rc_rc {k : Nat} (c : Perm k) : rc (rc c) = c := by
  refine Perm.ext fun i => ?_
  rw [rc_apply, rc_apply, rev_rev, rev_rev]

/-- `c` has only one cycle. -/
def OneCycle {k : Nat} (c : Perm k) : Prop := ∀ i j, Same c i j

theorem iter_rc {k : Nat} (c : Perm k) : ∀ (t : Nat) (i : Fin k),
    iter (rc c) t (rev i) = rev (iter c t i)
  | 0, _ => rfl
  | t + 1, i => by
    show iter (rc c) t (rev (c (rev (rev i)))) = _
    rw [rev_rev]
    exact iter_rc c t (c i)

theorem OneCycle.rc {k : Nat} {c : Perm k} (h : OneCycle c) : OneCycle (rc c) := fun i j => by
  obtain ⟨t, ht⟩ := h (rev i) (rev j)
  refine ⟨t, ?_⟩
  have := iter_rc c t (rev i)
  rwa [rev_rev, ht, rev_rev] at this

/-- `phi` turns a copy of `plus c` into a copy of `plus (rc c)`. -/
theorem contains_phi {k : Nat} {c : Perm k} (hc : OneCycle c) {π : Perm n}
    (h : CycleContains π (plus c)) : CycleContains (phi π) (plus (rc c)) := by
  obtain ⟨f, hf, hr⟩ := h
  have finj : ∀ {i j}, f i = f j → i = j := fun {i j} e => by
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact absurd (hf i j h) (by rw [e]; exact Nat.lt_irrefl _)
    · exact Fin.ext h
    · exact absurd (hf j i h) (by rw [e]; exact Nat.lt_irrefl _)
  -- The entry playing the fixed point is in a cycle of its own.
  have hsep : ∀ i : Fin k, ¬ Same π (f 0) (f i.succ) := by
    rintro i ⟨s, hs⟩
    obtain ⟨t, h1, h2, h3⟩ := hr 0
    rw [plus_zero] at h2
    obtain ⟨r, h4, h5⟩ := reach_lt π h1 h2 s
    rw [hs] at h5
    rcases Nat.eq_zero_or_pos r with e | e
    · subst e
      exact Fin.succ_ne_zero i (finj h5).symm
    · exact h3 r e h4 ⟨i.succ, h5.symm⟩
  -- The other kept entries share one cycle.
  have hstep : ∀ (t : Nat) (i : Fin k), Same π (f i.succ) (f (iter c t i).succ) := by
    intro t
    induction t with
    | zero => exact fun i => Same.refl π _
    | succ t ih =>
      intro i
      obtain ⟨s, _, h2, _⟩ := hr i.succ
      exact Same.trans ⟨s, h2⟩ (ih (c i))
  have hsame : ∀ i j : Fin k, Same π (f i.succ) (f j.succ) := fun i j => by
    obtain ⟨t, ht⟩ := hc i j
    rw [← ht]; exact hstep t i
  have hact : ∀ i : Fin k, Active π (f i.succ) := fun i =>
    ⟨f 0, hf 0 i.succ (Nat.succ_pos _), hsep i⟩
  -- An entry below all the reflected ones, in another cycle.
  have hz : ∃ z, ∀ i : Fin k, z < flip π (f i.succ) ∧ ¬ Same π z (f i.succ) := by
    cases k with
    | zero => exact ⟨f 0, fun i => i.elim0⟩
    | succ k =>
      obtain ⟨z, h1, h2⟩ := flip_active (hact (rev 0))
      refine ⟨z, fun i => ⟨?_, fun h => h2 (h.trans ((hsame i (rev 0)).trans (flip_same π _)))⟩⟩
      rcases Nat.eq_zero_or_pos (rev i).val with e | e
      · have : i = rev 0 := by
          rw [← rev_rev i]; exact congrArg rev (Fin.ext e)
        rw [this]; exact h1
      · have hlt : i < rev 0 := by
          have := rev_lt (i := 0) (j := rev i) e
          rwa [rev_rev] at this
        exact Nat.lt_trans h1
          (flip_lt (hact _) (hact _) (hsame _ _) (hf _ _ (Nat.succ_lt_succ hlt)))
  obtain ⟨z, hz⟩ := hz
  have hzs : ∀ i : Fin k, ¬ Same (phi π) z (flip π (f i.succ)) := fun i h =>
    (hz i).2 (((same_phi π _ _).mpr h).trans (flip_same π _).symm)
  refine ⟨cons z fun i => flip π (f (rev i).succ), ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => absurd h (Nat.lt_irrefl _)
    · exact fun _ => (hz _).1
    · exact fun h => absurd h (Nat.not_lt_zero _)
    · exact fun h => flip_lt (hact _) (hact _) (hsame _ _)
        (hf _ _ (Nat.succ_lt_succ (rev_lt (Nat.lt_of_succ_lt_succ h))))
  · refine fun i => Fin.cases ?_ (fun i => ?_) i
    · obtain ⟨p, h1, _, h2, h3⟩ := period (phi π) z
      refine ⟨p, h1, h2, fun j h4 h5 => ?_⟩
      rintro ⟨l, hl⟩
      revert hl
      refine Fin.cases ?_ (fun l => ?_) l
      · exact fun hl => h3 j h4 h5 hl.symm
      · exact fun hl => hzs _ ⟨j, hl.symm⟩
    · obtain ⟨t, h1, h2, h3⟩ := hr (rev i).succ
      refine ⟨t, h1, ?_, fun j h4 h5 => ?_⟩
      · show iter (phi π) t (flip π (f (rev i).succ)) = flip π (f (rev (rev (c (rev i)))).succ)
        rw [iter_phi, h2, rev_rev, plus_succ]
      · rintro ⟨l, hl⟩
        have hl : cons z (fun i => flip π (f (rev i).succ)) l =
            iter (phi π) j (flip π (f (rev i).succ)) := hl
        revert hl
        refine Fin.cases ?_ (fun l => ?_) l
        · intro hl
          exact hzs _ (Same.symm ⟨j, hl.symm⟩)
        · intro hl
          rw [iter_phi] at hl
          have hl : flip π (f (rev l).succ) = flip π (iter π j (f (rev i).succ)) := hl
          have := congrArg (flip π) hl
          rw [flip_flip, flip_flip] at this
          exact h3 j h4 h5 ⟨_, this⟩

/-- `phi` exchanges containment of `plus c` and of `plus (rc c)`. -/
theorem contains_phi_iff {k : Nat} {c : Perm k} (hc : OneCycle c) (π : Perm n) :
    CycleContains (phi π) (plus (rc c)) ↔ CycleContains π (plus c) := by
  refine ⟨fun h => ?_, contains_phi hc⟩
  have := contains_phi hc.rc h
  rwa [phi_phi, rc_rc] at this

/-- **Equivalence theorem.** For every single cycle `c`, the patterns `plus c` and `plus (rc c)` are
avoided equally often at every size. -/
theorem cav_plus_rc {k : Nat} {c : Perm k} (hc : OneCycle c) (n : Nat) :
    cav n (plus c) = cav n (plus (rc c)) :=
  Nat.le_antisymm
    ((isCard_cav n _).le (isCard_cav n _) phi (fun _ _ => phi_inj)
      fun π h h' => h ((contains_phi_iff hc π).mp h'))
    ((isCard_cav n _).le (isCard_cav n _) phi (fun _ _ => phi_inj)
      fun π h h' => h (by
        have := (contains_phi_iff hc.rc π).mp (by rw [rc_rc]; exact h')
        exact this))

end CycleWilf
