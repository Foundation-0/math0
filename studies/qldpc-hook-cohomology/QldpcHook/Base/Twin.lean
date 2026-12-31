import QldpcHook.Base.FirstRound
import QldpcHook.Base.Depth

/-!
# Theorem D: a base schedule depth that no cover reaches

The base has one X-check, one Z-check and two data qubits.  Each check is joined to each data qubit by
`w` parallel edges.  Voltages `a₀, …` on the X edges and `b₀, …` on the Z edges give
`H_X = [a | a]` and `H_Z = [b | b]`.  Every check and every data qubit has `2w` gates.
-/

namespace QldpcHolonomy

open FinGrp

/-- The base: the edge `(k, r, s)` is an X edge if `k` is true, and joins its check to qubit `r`. -/
def twin (w : Nat) : Tanner (Bool × Bool × Fin w) (Fin 1) Bool where
  kind := fun e => e.1
  chk := fun _ => 0
  qub := fun e => e.2.1
  elems := pairs [true, false] (pairs [true, false] (fins w))
  nodup := nodup_pairs (by decide) (nodup_pairs (by decide) (nodup_fins w))
  complete := fun e => mem_pairs.mpr ⟨by cases e.1 <;> decide,
    mem_pairs.mpr ⟨by cases e.2.1 <;> decide, mem_fins _⟩⟩

section
variable {w : Nat} {G : Type} [FinGrp G] [DecidableEq G]

/-- The voltages: both qubits see the same group elements. -/
def twinVolt (a b : Fin w → G) (e : Bool × Bool × Fin w) : G := if e.1 = true then a e.2.2 else b e.2.2

/-- The `w²` quotients `a_s b_t⁻¹` are pairwise different. -/
def Separated (a b : Fin w → G) : Prop :=
  ∀ s t s' t', a s * (b t)⁻¹ᵍ = a s' * (b t')⁻¹ᵍ → s = s' ∧ t = t'

theorem fin1 (x : Fin 1) : (0 : Fin 1) = x := (show ∀ x : Fin 1, (0 : Fin 1) = x by decide) x

theorem twin_path {x z : Fin 1} {e f : Bool × Bool × Fin w} :
    (twin w).path x z e f = true ↔ e.1 = true ∧ f.1 = false ∧ e.2.1 = f.2.1 := by
  rw [Tanner.path_iff]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2.1, fin1 x, fin1 z, h.2.2⟩⟩

/-- Counting over the paths of the base: a qubit, an X edge and a Z edge. -/
theorem twin_count (R : Bool × Bool × Fin w → Bool × Bool × Fin w → Bool) (x z : Fin 1) :
    (twin w).count (fun e f => (twin w).path x z e f && R e f) =
      sum (fins w) fun s => sum (fins w) fun t =>
        ind (R (true, true, s) (false, true, t)) + ind (R (true, false, s) (false, false, t)) := by
  have inner : ∀ (r : Bool) (s : Fin w), (sum (twin w).elems fun f =>
      ind ((twin w).path x z (true, r, s) f && R (true, r, s) f)) =
      sum (fins w) fun t => ind (R (true, r, s) (false, r, t)) := by
    intro r s
    show sum (pairs [true, false] (pairs [true, false] (fins w))) _ = _
    rw [sum_pairs, sum_single (l := [true, false]) (by decide) (a := false) (by decide)]
    · rw [sum_pairs, sum_single (l := [true, false]) (by decide) (a := r) (by cases r <;> decide)]
      · refine sum_ext fun t => ?_
        rw [twin_path (e := (true, r, s)) (f := (false, r, t)) |>.mpr ⟨rfl, rfl, rfl⟩, Bool.true_and]
      · intro r' _ hr
        exact sum_eq_zero fun t _ => ind_false fun h =>
          hr (twin_path.mp (Bool.and_eq_true_iff.mp h).1).2.2.symm
    · intro k _ hk
      exact sum_eq_zero fun p _ => ind_false fun h => hk (twin_path.mp (Bool.and_eq_true_iff.mp h).1).2.1
  unfold Tanner.count
  show sum (pairs [true, false] (pairs [true, false] (fins w))) _ = _
  rw [sum_pairs, sum_single (l := [true, false]) (by decide) (a := true) (by decide)]
  · rw [sum_pairs]
    show sum (fins w) _ + (sum (fins w) _ + 0) = _
    rw [Nat.add_zero, ← sum_add]
    refine sum_ext fun s => ?_
    rw [inner true s, inner false s, ← sum_add]
  · intro k _ hk
    exact sum_eq_zero fun p _ => sum_eq_zero fun f _ => ind_false fun h =>
      hk (twin_path.mp (Bool.and_eq_true_iff.mp h).1).1

theorem ind_add_self_even (c : Bool) : (ind c + ind c) % 2 = 0 := by cases c <;> decide

/-- Every lift is a CSS code: `H_X H_Zᵀ = a bᵀ + a bᵀ = 0`. -/
theorem twin_orth (a b : Fin w → G) : ((twin w).lift (twinVolt a b)).Orth := by
  rw [lift_orth_iff]
  intro x z k
  refine (congrArg (· % 2) (twin_count (fun e f => decide (hol (twinVolt a b) e f = k)) x z)).trans ?_
  exact sum_even fun s _ => sum_even fun t _ => ind_add_self_even (decide (a s * (b t)⁻¹ᵍ = k))

theorem twin_checkDeg (k : Bool) (c : Fin 1) : (twin w).checkDeg k c = 2 * w := by
  unfold Tanner.checkDeg
  show sum (pairs [true, false] (pairs [true, false] (fins w))) _ = _
  rw [sum_pairs, sum_single (l := [true, false]) (by decide) (a := k) (by cases k <;> decide)]
  · rw [sum_congr (g := fun _ => 1) fun e _ => ?_, sum_const]
    · show (pairs [true, false] (fins w)).length * 1 = _
      unfold pairs
      show ((fins w).map _ ++ ((fins w).map _ ++ [])).length * 1 = _
      rw [List.append_nil, List.length_append, List.length_map, List.length_map, length_fins, Nat.mul_one,
        Nat.two_mul]
    · refine ind_true ?_
      rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
      exact ⟨rfl, fin1 c⟩
  · intro l _ hl
    refine sum_eq_zero fun e _ => ind_false fun h => hl ?_
    rw [Bool.and_eq_true_iff, decide_eq_true_iff] at h
    exact h.1

theorem twin_qubitDeg (r : Bool) : (twin w).qubitDeg r = 2 * w := by
  unfold Tanner.qubitDeg
  show sum (pairs [true, false] (pairs [true, false] (fins w))) _ = _
  have e : ∀ k : Bool, (sum (pairs [true, false] (fins w)) fun p =>
      ind (decide ((twin w).qub (k, p) = r))) = w := by
    intro k
    rw [sum_pairs, sum_single (l := [true, false]) (by decide) (a := r) (by cases r <;> decide)]
    · refine (sum_ext (g := fun _ => 1) fun s => ind_true (decide_eq_true rfl)).trans ?_
      rw [sum_const, length_fins, Nat.mul_one]
    · exact fun r' _ hr => sum_eq_zero fun s _ => ind_false fun h => hr (of_decide_eq_true h)
  rw [sum_pairs, sum_ext e, sum_const]
  rfl

theorem twin_crossLinked {a b : Fin w → G} (hs : Separated a b) (x z : Fin 1) :
    CrossLinked (twin w) (twinVolt a b) x z := by
  rintro ⟨k, r, s⟩ ⟨l, r', t⟩ h1 _ h2 _ hq
  have h1 : k = true := h1
  have h2 : l = false := h2
  have hq : r ≠ r' := hq
  subst h1 h2
  refine ⟨a s * (b t)⁻¹ᵍ, (false, r, t), (true, r', s), ?_⟩
  rintro ⟨k, u, i⟩ ⟨l, u', j⟩
  rw [twin_path]
  constructor
  · rintro ⟨⟨hk, hl, hu⟩, hh⟩
    have hk : k = true := hk
    have hl : l = false := hl
    have hu : u = u' := hu
    subst hk hl hu
    obtain ⟨rfl, rfl⟩ := hs i j s t hh
    by_cases h : u = r
    · subst h; exact Or.inl ⟨rfl, rfl⟩
    · have : u = r' := by cases u <;> cases r <;> cases r' <;> first | rfl | exact absurd rfl h | exact absurd rfl hq
      subst this; exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · cases h1; cases h2; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    · cases h1; cases h2; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

/-- **No pulled-back schedule of depth `2w`.**  For every finite group and all separated voltages, no
collision-free base schedule of depth `2w` commutes on the lift. -/
theorem twin_no_pullback (hw : 0 < w) {a b : Fin w → G} (hs : Separated a b)
    {τ : Bool × Bool × Fin w → Nat} (hp : (twin w).Proper τ) (hD : Depth τ (2 * w)) :
    ¬ ((twin w).lift (twinVolt a b)).Commutes (pull G τ) :=
  cross_linked_obstruction (twin w) _ (Nat.mul_pos (by decide) hw) (twin_checkDeg true 0)
    (twin_checkDeg false 0) (twin_crossLinked hs 0 0) hp hD

theorem twin_proper_iff (τ : Bool × Bool × Fin w → Nat) : (twin w).Proper τ ↔
    (∀ k r r' s s', (r, s) ≠ (r', s') → τ (k, r, s) ≠ τ (k, r', s')) ∧
      ∀ r s t, τ (true, r, s) ≠ τ (false, r, t) := by
  constructor
  · intro h
    exact ⟨fun k r r' s s' hne => h (k, r, s) (k, r', s') (fun he => hne (Prod.mk.inj he).2) (Or.inl ⟨rfl, rfl⟩),
      fun r s t => h (true, r, s) (false, r, t) (fun he => by cases he) (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ ⟨k, r, s⟩ ⟨l, r', t⟩ hne ht
    by_cases hk : k = l
    · subst hk
      exact h1 k r r' s t fun he => hne (by rw [he])
    · rcases ht with ⟨h, _⟩ | h
      · exact absurd h hk
      · have h : r = r' := h
        subst h
        cases k <;> cases l
        · exact absurd rfl hk
        · exact (h2 r t s).symm
        · exact h2 r s t
        · exact absurd rfl hk

/-! ### The base has a commuting schedule of depth `2w` exactly when `w` is even -/

/-- Qubit `true`: X gates in rounds `0, …, w-1`, Z gates in rounds `w, …, 2w-1`.  Qubit `false`: the
other way round. -/
def blockSched (w : Nat) (e : Bool × Bool × Fin w) : Nat :=
  if e.1 = e.2.1 then e.2.2.val else w + e.2.2.val

theorem blockSched_ok (w : Nat) (hw : w % 2 = 0) : (twin w).Proper (blockSched w) ∧
    Depth (blockSched w) (2 * w) ∧ (twin w).Commutes (blockSched w) := by
  have sep : ∀ s t : Fin w, s.val ≠ w + t.val := fun s t =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right _ _))
  refine ⟨(twin_proper_iff _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k r r' s s' hne
    cases k <;> cases r <;> cases r' <;> first
      | exact fun h => hne (congrArg (Prod.mk _) (Fin.ext (show s.val = s'.val from h)))
      | exact fun h => hne (congrArg (Prod.mk _) (Fin.ext (Nat.add_left_cancel
          (show w + s.val = w + s'.val from h))))
      | exact sep _ _
      | exact (sep _ _).symm
  · intro r s t
    cases r
    · exact (sep _ _).symm
    · exact sep _ _
  · have e : 2 * w = w + w := Nat.two_mul w
    rw [e]
    rintro ⟨k, r, s⟩
    cases k <;> cases r <;> first
      | exact Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right _ _)
      | exact Nat.add_lt_add_left s.isLt w
  · intro x z
    refine (congrArg (· % 2) (twin_count (fun e f => decide (blockSched w e < blockSched w f)) x z)).trans ?_
    have e : ∀ s t : Fin w, ind (decide (blockSched w (true, true, s) < blockSched w (false, true, t))) +
        ind (decide (blockSched w (true, false, s) < blockSched w (false, false, t))) = 1 := by
      intro s t
      show ind (decide (s.val < w + t.val)) + ind (decide (w + s.val < t.val)) = 1
      rw [decide_eq_true (Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right _ _)),
        decide_eq_false (Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt t.isLt) (Nat.le_add_right _ _)))]
      rfl
    show sum (fins w) _ % 2 = 0
    rw [sum_ext fun s => sum_ext fun t => e s t, sum_const, length_fins, Nat.mul_mod, hw, Nat.zero_mul]

/-- For odd `w` the base itself has no commuting schedule of depth `2w`. -/
theorem twin_base_odd (hw : w % 2 = 1) {τ : Bool × Bool × Fin w → Nat} (hp : (twin w).Proper τ)
    (hD : Depth τ (2 * w)) : ¬ (twin w).Commutes τ := by
  intro hc
  obtain ⟨h1, h2⟩ := (twin_proper_iff τ).mp hp
  rw [Nat.two_mul] at hD
  have inj : ∀ k r s s', τ (k, r, s) = τ (k, r, s') → s = s' := fun k r s s' h =>
    Decidable.byContradiction fun hne => h1 k r r s s' (fun he => hne (Prod.mk.inj he).2) h
  have cross : ∀ k s s', τ (k, true, s) ≠ τ (k, false, s') := fun k s s' =>
    h1 k true false s s' (fun he => by cases he)
  have e := full_count (fun s => τ (true, true, s)) (fun s => τ (false, false, s))
    (fun t => τ (false, true, t)) (fun t => τ (true, false, t))
    (fun _ hi => occ_full _ _ rfl (fun _ => hD _) (fun _ => hD _) (inj _ _) (inj _ _) (h2 true) hi)
    (fun _ hi => occ_full _ _ rfl (fun _ => hD _) (fun _ => hD _) (inj _ _) (inj _ _) (cross true) hi)
    (fun _ hi => occ_full _ _ rfl (fun _ => hD _) (fun _ => hD _) (inj _ _) (inj _ _)
      (fun s t => (cross false t s).symm) hi)
    (fun _ => hD _) (fun _ => hD _) (fun _ => hD _) (fun _ => hD _)
  have c := twin_count (w := w) (fun e f => decide (τ e < τ f)) 0 0
  have h := hc 0 0
  unfold Tanner.xFirst at h
  rw [c, sum_ext fun s => sum_add _ _ _, sum_add, e, Nat.mul_mod, hw] at h
  exact absurd h (by decide)

/-! ### One more round is enough -/

/-- X gates and Z gates alternate on both qubits; qubit `false` runs one round later. -/
def zipSched (w : Nat) (e : Bool × Bool × Fin w) : Nat :=
  2 * e.2.2.val + (if e.1 = true then 0 else 1) + (if e.2.1 = true then 0 else 1)

theorem two_mul_ne {a b : Nat} : 2 * a ≠ 2 * b + 1 := fun h => by
  have := congrArg (· % 2) h
  simp only [Nat.mul_add_mod, Nat.mul_mod_right] at this
  exact absurd this (by decide)

theorem zipSched_ok (w : Nat) : (twin w).Proper (zipSched w) ∧ Depth (zipSched w) (2 * w + 1) ∧
    ∀ (G : Type) [FinGrp G] [DecidableEq G] (a b : Fin w → G),
      ((twin w).lift (twinVolt a b)).Commutes (pull G (zipSched w)) := by
  have cancel : ∀ {s t : Fin w}, 2 * s.val = 2 * t.val → s = t := fun h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide) h)
  refine ⟨(twin_proper_iff _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k r r' s s' hne
    cases k <;> cases r <;> cases r' <;> first
      | exact fun h => hne (congrArg (Prod.mk _) (cancel h))
      | exact fun h => hne (congrArg (Prod.mk _) (cancel (Nat.succ.inj h)))
      | exact fun h => hne (congrArg (Prod.mk _) (cancel (Nat.succ.inj (Nat.succ.inj h))))
      | exact fun h => two_mul_ne (a := s.val) (b := s'.val) h
      | exact fun h => two_mul_ne (a := s'.val) (b := s.val) h.symm
      | exact fun h => two_mul_ne (a := s.val) (b := s'.val) (Nat.succ.inj h)
      | exact fun h => two_mul_ne (a := s'.val) (b := s.val) (Nat.succ.inj h).symm
  · intro r s t
    cases r
    · exact fun h => two_mul_ne (Nat.succ.inj h)
    · exact two_mul_ne
  · rintro ⟨k, r, s⟩
    have h : 2 * s.val + 2 ≤ 2 * w := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 s.isLt
    refine Nat.lt_of_le_of_lt ?_ (Nat.lt_succ_of_le h)
    cases k <;> cases r <;> first
      | exact Nat.le_refl _
      | exact Nat.le_succ _
      | exact Nat.le_add_right _ 2
  · intro G _ _ a b
    rw [lift_commutes_iff]
    intro x z k
    refine (congrArg (· % 2) ((Tanner.count_congr _ fun e f => by
      rw [Bool.and_assoc]).trans (twin_count (fun e f => decide (hol (twinVolt a b) e f = k) &&
        decide (zipSched w e < zipSched w f)) x z))).trans ?_
    refine sum_even fun s _ => sum_even fun t _ => ?_
    have e : decide (zipSched w (true, true, s) < zipSched w (false, true, t)) =
        decide (zipSched w (true, false, s) < zipSched w (false, false, t)) :=
      decide_eq_decide.mpr ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩
    show (ind (decide (a s * (b t)⁻¹ᵍ = k) && _) + ind (decide (a s * (b t)⁻¹ᵍ = k) && _)) % 2 = 0
    rw [e]
    exact ind_add_self_even _

end

/-! ### Separated voltages exist in every cyclic group of order at least `w²` -/

/-- `a_s = s` and `b_t = -(w t)`. -/
def cycA (N w : Nat) (s : Fin w) : Cyc N := .of N s.val
def cycB (N w : Nat) (t : Fin w) : Cyc N := (Cyc.of N (w * t.val))⁻¹ᵍ

theorem cyc_separated {N w : Nat} (hN : w * w ≤ N + 1) : Separated (cycA N w) (cycB N w) := by
  have dbl : ∀ g : Cyc N, g⁻¹ᵍ⁻¹ᵍ = g := fun g =>
    mul_left_cancel (a := g⁻¹ᵍ) ((mul_inv' _).trans (inv_mul' _).symm)
  intro s t s' t' h
  unfold cycA cycB at h
  rw [dbl, dbl, Cyc.mul_of, Cyc.mul_of] at h
  have h := mixed_radix s.isLt s'.isLt (Cyc.of_inj
    (Nat.lt_of_lt_of_le (mixed_lt s.isLt t.isLt) hN) (Nat.lt_of_lt_of_le (mixed_lt s'.isLt t'.isLt) hN) h)
  exact ⟨Fin.ext h.1, Fin.ext h.2⟩

end QldpcHolonomy
