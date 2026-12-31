import QldpcHook.Collision
import QldpcHook.Hook

/-!
# A code of distance three that cannot be both fast and safe

The code is the two-block code over `ℤ₅` with `A = 1 + x` and `B = 1 + x²`: ten data qubits, five X-checks
and five Z-checks of weight four, distance three.  Commuting schedules exist from depth four.  Every
commuting schedule of depth at most five allows two faults to cause a logical error, at every check.  From depth
six there is a schedule for which three faults are needed.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

/-- `x^i` in the group of order five. -/
def z5 (i : Nat) : Cyc 4 := .of 4 i

def fiveA (s : Fin 2) : Cyc 4 := z5 s.val
def fiveB (t : Fin 2) : Cyc 4 := z5 (2 * t.val)

/-- The code. -/
abbrev five : Tanner (Gate 1 1 2 1 1 2 × Cyc 4) (Chk 1 1 1 1 × Cyc 4) (Dat 1 1 1 1 × Cyc 4) := bicycle fiveA fiveB

theorem five_free : SquareFree (poly fiveA) (poly fiveB) :=
  squareFree_of_distinct cyc_comm (by unfold DistinctProducts; decide +kernel)

/-- Data qubit number `i`: `0, …, 4` in the left block and `5, …, 9` in the right block. -/
def qb (i : Nat) : Dat 1 1 1 1 × Cyc 4 := if i < 5 then (.inl (0, 0), z5 i) else (.inr (0, 0), z5 i)

/-- The check of kind `k` with number `g`. -/
def ck (k : Bool) (g : Cyc 4) : Chk 1 1 1 1 × Cyc 4 := if k = true then (.inl (0, 0), g) else (.inr (0, 0), g)

/-- The bit that the check `ck (!k) h` reads from the error `e`. -/
def syn (k : Bool) (e : Dat 1 1 1 1 × Cyc 4 → Bool) (c : Chk 1 1 1 1 × Cyc 4) : Bool :=
  par five.elems fun f => (decide (five.kind f ≠ k) && decide (five.chk f = c)) && e (five.qub f)

theorem all_cyc {P : Cyc 4 → Prop} (h : ∀ i : Fin 5, P (z5 i.val)) (g : Cyc 4) : P g := by
  have e := h ⟨g.val, g.val_lt⟩
  have e' : z5 g.val = g := Cyc.of_val g
  rwa [show (⟨g.val, g.val_lt⟩ : Fin 5).val = g.val from rfl, e'] at e

theorem all_dat {P : Dat 1 1 1 1 × Cyc 4 → Prop} (h : ∀ i : Fin 10, P (qb i.val)) (q : Dat 1 1 1 1 × Cyc 4) : P q := by
  have f1 : ∀ x y : Fin 1, x = y := by decide
  obtain ⟨d, g⟩ := q
  revert g
  rcases d with ⟨x, y⟩ | ⟨x, y⟩
  · rw [f1 x 0, f1 y 0]
    exact all_cyc fun i => (show ∀ (i : Fin 5), (∀ j : Fin 10, P (qb j.val)) → P (.inl (0, 0), z5 i.val) from fun i h => by
      have e := h ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by decide)⟩
      rwa [show qb i.val = (.inl (0, 0), z5 i.val) from by unfold qb; simp only [i.isLt, ↓reduceIte]] at e) i h
  · rw [f1 x 0, f1 y 0]
    exact all_cyc fun i => by
      have e := h ⟨5 + i.val, Nat.add_lt_add_left i.isLt 5⟩
      have e1 : qb (5 + i.val) = (.inr (0, 0), z5 i.val) := by
        unfold qb
        simp only [Nat.not_lt.mpr (Nat.le_add_right 5 i.val), ↓reduceIte]
        exact Prod.ext rfl (Cyc.ext (by unfold z5; rw [Cyc.val_of, Cyc.val_of, Nat.add_mod_left]))
      rwa [show (⟨5 + i.val, Nat.add_lt_add_left i.isLt 5⟩ : Fin 10).val = 5 + i.val from rfl, e1] at e

theorem all_chk {P : Chk 1 1 1 1 × Cyc 4 → Prop} (h : ∀ (k : Bool) (i : Fin 5), P (ck k (z5 i.val)))
    (c : Chk 1 1 1 1 × Cyc 4) : P c := by
  have f1 : ∀ x y : Fin 1, x = y := by decide
  obtain ⟨d, g⟩ := c
  revert g
  rcases d with ⟨x, y⟩ | ⟨x, y⟩
  · rw [f1 x 0, f1 y 0]; exact all_cyc (h true)
  · rw [f1 x 0, f1 y 0]; exact all_cyc (h false)

/-- An operator that every `k`-check meets evenly and `e` meets oddly shows that `e` is not a stabilizer. -/
theorem not_stab_of_witness {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q] {T : Tanner E C Q}
    {k : Bool} {e : Q → Bool} (M : List Q) (h1 : ∀ c, par M (row T k c) = false) (h2 : par M e = true) :
    ¬ Stab T k e := by
  rintro ⟨cs, hc⟩
  rw [par_ext hc, par_comm] at h2
  exact Bool.noConfusion (h2.symm.trans (par_false fun c _ => h1 c))

/-! ## Two faults suffice up to depth five -/

/-- The data qubits of the terms `i` and `j` of the check `g`. -/
def mixed (k : Bool) (g : Cyc 4) (i j : Fin 2) : List (Dat 1 1 1 1 × Cyc 4) :=
  if k = true then [five.qub (.xl i 0, g), five.qub (.xr j 0, g)] else [five.qub (.zl i 0, g), five.qub (.zr j 0, g)]

/-- Shift the data qubit number `i` by `g`. -/
def shift (g : Cyc 4) (i : Nat) : Dat 1 1 1 1 × Cyc 4 := ((qb i).1, (qb i).2 * g)

/-- The third data qubit. -/
def third (k : Bool) (i j : Fin 2) : Nat := if k = true then (if i = j then 6 else 3) else (if i = j then 4 else 7)

/-- An operator of the other type that detects the resulting logical operator. -/
def detector (k : Bool) (i j : Fin 2) : List Nat :=
  if k = true then (if i = j then [0, 7, 9] else [0, 1, 6]) else (if i = j then [0, 2, 9] else [0, 5, 6])

theorem mixed_check : ∀ (k : Bool) (g : Fin 5) (i j : Fin 2),
    (∀ (l : Bool) (h : Fin 5), syn k (flips (shift (z5 g.val) (third k i j) :: mixed k (z5 g.val) i j)) (ck l (z5 h.val)) = false) ∧
    (∀ (l : Bool) (h : Fin 5), par ((detector k i j).map (shift (z5 g.val))) (row five k (ck l (z5 h.val))) = false) ∧
    par ((detector k i j).map (shift (z5 g.val))) (flips (shift (z5 g.val) (third k i j) :: mixed k (z5 g.val) i j)) = true := by
  decide +kernel

/-- One gate from each block and one more data qubit form a nontrivial logical operator. -/
theorem mixed_logical (k : Bool) (g : Cyc 4) (i j : Fin 2) :
    Logical five k (flips (shift g (third k i j) :: mixed k g i j)) := by
  refine all_cyc (P := fun g => Logical five k (flips (shift g (third k i j) :: mixed k g i j))) (fun g => ?_) g
  have h := mixed_check k g i j
  generalize flips (shift (z5 g.val) (third k i j) :: mixed k (z5 g.val) i j) = e at h
  exact ⟨all_chk (P := fun c => syn k e c = false) h.1, not_stab_of_witness _
    (all_chk (P := fun c => par ((detector k i j).map (shift (z5 g.val))) (row five k c) = false) h.2.1) h.2.2⟩

/-- Whether the gate is the term `i` of the left block or the term `j` of the right block. -/
def isMixed (i j : Fin 2) : Gate 1 1 2 1 1 2 → Bool
  | .xl s _ => decide (s = i)
  | .xr s _ => decide (s = j)
  | .zl s _ => decide (s = i)
  | .zr s _ => decide (s = j)

/-- The error left by a hook after which only the gates `i` and `j` of the two blocks remain. -/
def mixedVec (k : Bool) (g : Cyc 4) (i j : Fin 2) (q : Dat 1 1 1 1 × Cyc 4) : Bool :=
  par five.elems fun e => ((decide (five.kind e = k) && decide (five.chk e = ck k g)) && isMixed i j e.1) &&
    decide (five.qub e = q)

theorem mixed_support : ∀ (k : Bool) (g : Fin 5) (i j : Fin 2) (q : Fin 10),
    mixedVec k (z5 g.val) i j (qb q.val) = flips (mixed k (z5 g.val) i j) (qb q.val) := by
  decide +kernel

theorem mixedVec_eq (k : Bool) (g : Cyc 4) (i j : Fin 2) (q : Dat 1 1 1 1 × Cyc 4) :
    mixedVec k g i j q = flips (mixed k g i j) q :=
  all_dat (P := fun q => mixedVec k g i j q = flips (mixed k g i j) q)
    (fun q => all_cyc (P := fun g => mixedVec k g i j (qb q.val) = flips (mixed k g i j) (qb q.val))
      (fun g => mixed_support k g i j q) g) q

/-- If the gates of the check in round `t` or later are the terms `i` and `j`, the hook is `mixedVec`. -/
theorem suffix_mixed {σ : Gate 1 1 2 1 1 2 × Cyc 4 → Nat} {k : Bool} {g : Cyc 4} {t : Nat} {i j : Fin 2}
    (h : ∀ e, five.kind (e, g) = k → (t ≤ σ (e, g) ↔ isMixed i j e = true)) :
    suffix five σ k (ck k g) t = flips (mixed k g i j) := by
  funext q
  rw [← mixedVec_eq]
  unfold suffix lateGate mixedVec
  refine par_ext fun ⟨e, g'⟩ => congrArg (· && _) ?_
  cases hk : decide (five.kind (e, g') = k) && decide (five.chk (e, g') = ck k g)
  · rfl
  · rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at hk
    have e1 : (five.chk (e, g')).2 = g' := by cases e <;> rfl
    have e2 : (ck k g).2 = g := by cases k <;> rfl
    have e3 : g' = g := e1.symm.trans ((congrArg Prod.snd hk.2).trans e2)
    subst e3
    refine congrArg (_ && ·) (Bool.eq_iff_iff.mpr ?_)
    rw [decide_eq_true_iff]
    exact h e hk.1

/-- **Fast schedules lose distance.**  In every collision-free commuting schedule of depth at most five, for
each error type and at each check, one hook fault and one data fault together cause a nontrivial logical
operator. -/
theorem five_shallow {σ : Gate 1 1 2 1 1 2 × Cyc 4 → Nat} {D : Nat} (hp : five.Proper σ) (hD : Depth σ D) (h5 : D ≤ 5)
    (hc : five.Commutes σ) (k : Bool) (g : Cyc 4) :
    ∃ t q, Logical five k (err five σ k [.data q, .hook (ck k g) t]) := by
  have hm := mixed_hook five_free hp hD h5 hc g
  have fin1 : ∀ x : Fin 1, x = 0 := by decide
  have supp : ∃ t i j, suffix five σ k (ck k g) t = flips (mixed k g i j) := by
    cases k
    · obtain ⟨t, i, j, h1, h2⟩ := hm.2
      refine ⟨t, i, j, suffix_mixed fun e he => ?_⟩
      cases e with
      | xl s x => exact Bool.noConfusion (show true = false from he)
      | xr s x => exact Bool.noConfusion (show true = false from he)
      | zl s x => rw [fin1 x]; exact (h1 s).trans decide_eq_true_iff.symm
      | zr s x => rw [fin1 x]; exact (h2 s).trans decide_eq_true_iff.symm
    · obtain ⟨t, i, j, h1, h2⟩ := hm.1
      refine ⟨t, i, j, suffix_mixed fun e he => ?_⟩
      cases e with
      | zl s x => exact Bool.noConfusion (show false = true from he)
      | zr s x => exact Bool.noConfusion (show false = true from he)
      | xl s x => rw [fin1 x]; exact (h1 s).trans decide_eq_true_iff.symm
      | xr s x => rw [fin1 x]; exact (h2 s).trans decide_eq_true_iff.symm
  obtain ⟨t, i, j, h⟩ := supp
  refine ⟨t, shift g (third k i j), ?_⟩
  have e : err five σ k [.data (shift g (third k i j)), .hook (ck k g) t] =
      flips (shift g (third k i j) :: mixed k g i j) := funext fun q => by
    unfold err flips
    rw [par_cons, par_cons, par_nil, Bool.xor_false, par_cons]
    exact congrArg (_ ^^ ·) (congrFun h q)
  rw [e]
  exact mixed_logical k g i j

/-! ## Depth six keeps the distance -/

/-- X-checks visit the left block in rounds `0, 1` and the right block in rounds `2, 3`; Z-checks visit the left
block in rounds `2, 3` and the right block in rounds `4, 5`. -/
def slowFive : Gate 1 1 2 1 1 2 × Cyc 4 → Nat :=
  pull (Cyc 4) (colourLabel (fun s : Fin 2 => s) (fun t : Fin 2 => t) (seqSched 2 2))

theorem slowFive_ok : five.Proper slowFive ∧ Depth slowFive 6 ∧ five.Commutes slowFive :=
  colour_schedule (poly_colours fiveA) (poly_colours fiveB) (seqSched_ok 2 2).1 (seqSched_ok 2 2).2.1 (seqSched_ok 2 2).2.2

/-- Representatives of all single faults modulo stabilizers: nothing, one data qubit, or the two right data
qubits of a check. -/
def rep (k : Bool) (i : Nat) : List (Dat 1 1 1 1 × Cyc 4) :=
  if i = 0 then [] else if i < 11 then [qb (i - 1)] else
    if k = true then [five.qub (.xr 0 0, z5 (i - 11)), five.qub (.xr 1 0, z5 (i - 11))]
    else [five.qub (.zr 0 0, z5 (i - 11)), five.qub (.zr 1 0, z5 (i - 11))]

/-- The syndrome of an error as a number. -/
def code (k : Bool) (e : Dat 1 1 1 1 × Cyc 4 → Bool) : Nat :=
  ind (syn k e (ck (!k) (z5 0))) + (2 * ind (syn k e (ck (!k) (z5 1))) + (4 * ind (syn k e (ck (!k) (z5 2))) +
    (8 * ind (syn k e (ck (!k) (z5 3))) + 16 * ind (syn k e (ck (!k) (z5 4))))))

/-- The decoder: from the syndrome to the representative. -/
def decode (k : Bool) (n : Nat) : Nat :=
  entry (if k = true then [0, 0, 0, 6, 0, 1, 7, 0, 0, 4, 2, 0, 8, 0, 0, 11, 0, 10, 5, 0, 3, 0, 0, 15, 9, 0, 0, 14, 0, 13, 12, 0]
    else [0, 0, 0, 2, 0, 8, 3, 0, 0, 6, 9, 0, 4, 0, 0, 14, 0, 1, 7, 0, 10, 0, 0, 13, 5, 0, 0, 12, 0, 11, 15, 0]) n

/-- The sixteen representatives have different syndromes. -/
theorem decode_check : ∀ (k : Bool) (i : Fin 16), decode k (code k (flips (rep k i.val))) = i.val := by decide +kernel

/-- The representative of the hook at check `g` before round `t`. -/
def hookRep (k : Bool) (g t : Nat) : Nat :=
  if k = true then (if t = 0 then 0 else if t = 1 then 1 + g else if t = 2 then 11 + g else if t = 3 then
    6 + (g + 2) % 5 else 0)
  else (if t ≤ 2 then 0 else if t = 3 then 1 + g else if t = 4 then 11 + g else if t = 5 then 6 + (g + 4) % 5 else 0)

/-- Whether the hook contains more than its representative by the whole check. -/
def hookFull (k : Bool) (t : Nat) : Bool := if k = true then decide (t < 2) else decide (t < 4)

theorem hook_check : ∀ (k : Bool) (g : Fin 5) (t : Fin 7) (q : Fin 10),
    suffix five slowFive k (ck k (z5 g.val)) t.val (qb q.val) =
      (flips (rep k (hookRep k g.val t.val)) (qb q.val) ^^ (hookFull k t.val && row five k (ck k (z5 g.val)) (qb q.val))) := by
  decide +kernel

theorem hookRep_lt : ∀ (k : Bool) (g : Fin 5) (t : Fin 7), hookRep k g.val t.val < 16 := by decide

/-- A `k`-hook at a check of the other kind is empty. -/
theorem wrong_kind (k : Bool) (g : Cyc 4) (t : Nat) (q : Dat 1 1 1 1 × Cyc 4) :
    suffix five slowFive k (ck (!k) g) t q = false := by
  unfold suffix lateGate
  refine par_false fun ⟨e, g'⟩ _ => ?_
  have h : (decide (five.kind (e, g') = k) && decide (five.chk (e, g') = ck (!k) g)) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at h
    obtain ⟨h1, h2⟩ := h
    cases k <;> cases e <;> first
      | exact Bool.noConfusion (show true = false from h1)
      | exact Bool.noConfusion (show false = true from h1)
      | exact absurd (Prod.mk.inj h2).1 (fun h => by cases h)
  rw [h]; rfl

/-- Every single fault equals a representative modulo stabilizers. -/
theorem fault_rep (k : Bool) (f : Fault (Chk 1 1 1 1 × Cyc 4) (Dat 1 1 1 1 × Cyc 4)) :
    ∃ (i : Fin 16) (s : Dat 1 1 1 1 × Cyc 4 → Bool), Stab five k s ∧
      ∀ q, f.vec five slowFive k q = (flips (rep k i.val) q ^^ s q) := by
  cases f with
  | data p =>
    revert p
    refine all_dat fun i => ⟨⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (by decide))⟩, _,
      stab_zero five k, fun q => ?_⟩
    have e : rep k (i.val + 1) = [qb i.val] := by
      unfold rep
      simp only [Nat.succ_ne_zero, Nat.succ_lt_succ i.isLt, ↓reduceIte, Nat.add_sub_cancel]
    show decide (qb i.val = q) = (flips (rep k (i.val + 1)) q ^^ false)
    rw [e, Bool.xor_false]
    unfold flips
    rw [par_cons, par_nil, Bool.xor_false]
  | hook c t =>
    revert c
    refine all_chk fun l g => ?_
    by_cases hl : l = k
    · subst hl
      rcases Nat.lt_or_ge t 7 with ht | ht
      · refine ⟨⟨hookRep l g.val t, hookRep_lt l g ⟨t, ht⟩⟩, fun q => hookFull l t && row five l (ck l (z5 g.val)) q, ?_,
          all_dat fun q => hook_check l g ⟨t, ht⟩ q⟩
        cases hookFull l t
        · exact stab_zero five l
        · exact stab_row five l _
      · refine ⟨0, _, stab_zero five l, fun q => ?_⟩
        show suffix _ _ _ _ _ _ = false
        unfold suffix lateGate
        refine par_false fun e _ => ?_
        have h : ¬ t ≤ slowFive e := fun h => absurd (Nat.lt_of_lt_of_le (slowFive_ok.2.1 e) (Nat.le_trans (by decide) ht))
          (Nat.not_lt.mpr h)
        rw [decide_eq_false h, Bool.and_false]; rfl
    · have e : l = !k := by revert hl; revert l k; decide
      subst e
      exact ⟨0, _, stab_zero five k, fun q => wrong_kind k _ t q⟩

theorem syn_xor (k : Bool) (e e' : Dat 1 1 1 1 × Cyc 4 → Bool) (c : Chk 1 1 1 1 × Cyc 4) :
    syn k (fun q => e q ^^ e' q) c = (syn k e c ^^ syn k e' c) :=
  (par_ext fun _ => Bool.and_xor_distrib_left _ _ _).trans (par_xor _ _ _)

/-- Two representatives never combine to a nontrivial logical operator. -/
theorem pair_safe (k : Bool) (i j : Fin 16) :
    ¬ Logical five k fun q => flips (rep k i.val) q ^^ flips (rep k j.val) q := by
  rintro ⟨hu, hs⟩
  have h : ∀ c, syn k (flips (rep k i.val)) c = syn k (flips (rep k j.val)) c := fun c =>
    xor_eq_false.mp ((syn_xor k _ _ c).symm.trans (hu c))
  have hc : code k (flips (rep k i.val)) = code k (flips (rep k j.val)) := by
    unfold code; rw [h, h, h, h, h]
  have e : i = j := Fin.ext ((decode_check k i).symm.trans ((congrArg (decode k) hc).trans (decode_check k j)))
  subst e
  exact hs ⟨[], fun q => Bool.xor_self _⟩

theorem slowFive_eff (k : Bool) : EffGe five slowFive k 3 := by
  intro F hF
  have rep0 : flips (rep k (0 : Fin 16).val) = fun _ => false := rfl
  match F with
  | [] =>
    refine absurd hF (fun h => h.2 (stab_zero five k))
  | [f] =>
    obtain ⟨i, s, h1, h2⟩ := fault_rep k f
    refine absurd (logical_congr (lp_orth _ _) h1 (e' := fun q => flips (rep k i.val) q ^^ flips (rep k (0 : Fin 16).val) q)
      (fun q => ?_) hF) (pair_safe k i 0)
    unfold err
    rw [par_cons, par_nil, Bool.xor_false, h2, rep0, Bool.xor_false]
  | [f, f'] =>
    obtain ⟨i, s, h1, h2⟩ := fault_rep k f
    obtain ⟨j, s', h1', h2'⟩ := fault_rep k f'
    refine absurd (logical_congr (lp_orth _ _) (stab_xor h1 h1')
      (e' := fun q => flips (rep k i.val) q ^^ flips (rep k j.val) q) (fun q => ?_) hF) (pair_safe k i j)
    unfold err
    rw [par_cons, par_cons, par_nil, Bool.xor_false, h2, h2']
    exact xor_swap _ _ _ _
  | _ :: _ :: _ :: F => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))

/-- **Distance three costs two extra rounds.**  For the `ℤ₅` code above and for each error type:
the distance is exactly three; commuting schedules exist exactly from depth four; commuting schedules
with effective distance three exist exactly from depth six. -/
theorem five_tradeoff (k : Bool) (D : Nat) :
    (DistGe five k 3 ∧ ∃ F : List (Dat 1 1 1 1 × Cyc 4), F.length = 3 ∧ Logical five k (flips F)) ∧
      (Schedulable five D ↔ 4 ≤ D) ∧
      ((∃ σ, five.Proper σ ∧ Depth σ D ∧ five.Commutes σ ∧ EffGe five σ k 3) ↔ 6 ≤ D) := by
  refine ⟨⟨(slowFive_eff k).distGe, _, ?_, mixed_logical k (z5 0) 0 0⟩, two_block_exact_depth five_free D, ?_, ?_⟩
  · cases k <;> rfl
  · rintro ⟨σ, h1, h2, h3, h4⟩
    refine Nat.lt_of_not_le fun h5 => ?_
    obtain ⟨t, q, h⟩ := five_shallow h1 h2 h5 h3 k (z5 0)
    exact (show ¬ 3 ≤ 2 by decide) (h4 _ h)
  · exact fun h => ⟨slowFive, slowFive_ok.1, Depth.mono slowFive_ok.2.1 h, slowFive_ok.2.2, slowFive_eff k⟩

end QldpcHook
