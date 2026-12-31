import QldpcHook.Base.Twin

/-!
# Theorem D on the cover: schedules that break the symmetry

A schedule of the lifted code need not come from the base.  For groups of odd order this freedom does
not help.  For `w = 2` it helps exactly when the group has a suitable two-colouring.
-/

namespace QldpcHolonomy

open FinGrp

section
variable {w : Nat} {G : Type} [FinGrp G] [DecidableEq G]

/-- The X gate with label `s` at the lifted data qubit `(r, q)`. -/
def atX (a : Fin w → G) (σ : (Bool × Bool × Fin w) × G → Nat) (r : Bool) (s : Fin w) (q : G) : Nat :=
  σ ((true, r, s), q * (a s)⁻¹ᵍ)

/-- The Z gate with label `t` at the lifted data qubit `(r, q)`. -/
def atZ (b : Fin w → G) (σ : (Bool × Bool × Fin w) × G → Nat) (r : Bool) (t : Fin w) (q : G) : Nat :=
  σ ((false, r, t), q * (b t)⁻¹ᵍ)

/-- What a commuting schedule of the lift must satisfy at the pair of data qubits over `q`: the gates
`a_s` and `b_t` have the same order on both. -/
theorem twin_local {a b : Fin w → G} (hs : Separated a b) {σ : (Bool × Bool × Fin w) × G → Nat}
    (hc : ((twin w).lift (twinVolt a b)).Commutes σ) (q : G) (s t : Fin w) :
    atX a σ true s q < atZ b σ true t q ↔ atX a σ false s q < atZ b σ false t q := by
  have h := hc (0, q * (a s)⁻¹ᵍ) (0, q * (b t)⁻¹ᵍ)
  have hk : (q * (a s)⁻¹ᵍ)⁻¹ᵍ * (q * (b t)⁻¹ᵍ) = a s * (b t)⁻¹ᵍ := by
    apply mul_left_cancel (a := q * (a s)⁻¹ᵍ)
    rw [mul_inv_cancel, assoc q, inv_mul_cancel]
  have e : ((twin w).lift (twinVolt a b)).xFirst σ (0, q * (a s)⁻¹ᵍ) (0, q * (b t)⁻¹ᵍ) =
      ind (decide (atX a σ true s q < atZ b σ true t q)) +
        ind (decide (atX a σ false s q < atZ b σ false t q)) := by
    refine (Tanner.count_lift _ _ (fun p q => decide (σ p < σ q)) _ _ _ _).trans ?_
    refine (Tanner.count_congr _ fun e f => by rw [Bool.and_assoc]).trans
      ((twin_count (fun e f => decide (hol (twinVolt a b) e f = (q * (a s)⁻¹ᵍ)⁻¹ᵍ * (q * (b t)⁻¹ᵍ)) &&
        decide (σ (e, q * (a s)⁻¹ᵍ) < σ (f, q * (b t)⁻¹ᵍ))) 0 0).trans ?_)
    rw [hk]
    have one : ∀ (i j : Fin w) (r : Bool), ¬ (i = s ∧ j = t) →
        decide (hol (twinVolt a b) (true, r, i) (false, r, j) = a s * (b t)⁻¹ᵍ) = false :=
      fun i j r hij => decide_eq_false fun h => hij (hs i j s t h)
    have d : ∀ r, decide (hol (twinVolt a b) (true, r, s) (false, r, t) = a s * (b t)⁻¹ᵍ) = true :=
      fun _ => decide_eq_true rfl
    rw [sum_single (nodup_fins w) (mem_fins s), sum_single (nodup_fins w) (mem_fins t), d, d]
    · rfl
    · intro j _ hj
      rw [one s j true fun h => hj h.2, one s j false fun h => hj h.2]; rfl
    · intro i _ hi
      refine sum_eq_zero fun j _ => ?_
      rw [one i j true fun h => hi h.1, one i j false fun h => hi h.1]; rfl
  rw [e] at h
  exact decide_eq_decide.mp ((show ∀ p q : Bool, (ind p + ind q) % 2 = 0 → p = q by decide) _ _ h)

/-- The gates at one lifted data qubit have different rounds. -/
theorem twin_qubit {a b : Fin w → G} {σ : (Bool × Bool × Fin w) × G → Nat}
    (hp : ((twin w).lift (twinVolt a b)).Proper σ) (r : Bool) (q : G) :
    (∀ s s', atX a σ r s q = atX a σ r s' q → s = s') ∧ (∀ t t', atZ b σ r t q = atZ b σ r t' q → t = t') ∧
      ∀ s t, atX a σ r s q ≠ atZ b σ r t q := by
  have hq : ∀ (e f : Bool × Bool × Fin w), e.2.1 = r → f.2.1 = r → e ≠ f →
      σ (e, q * (twinVolt a b e)⁻¹ᵍ) ≠ σ (f, q * (twinVolt a b f)⁻¹ᵍ) := fun e f he hf hne =>
    hp _ _ (fun h => hne (Prod.mk.inj h).1) (Or.inr (Prod.ext (he.trans hf.symm)
      ((inv_mul_cancel_right _ _).trans (inv_mul_cancel_right _ _).symm)))
  refine ⟨fun s s' h => Decidable.byContradiction fun hne => ?_,
    fun t t' h => Decidable.byContradiction fun hne => ?_, fun s t => ?_⟩
  · exact hq (true, r, s) (true, r, s') rfl rfl (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2) h
  · exact hq (false, r, t) (false, r, t') rfl rfl (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2) h
  · exact hq (true, r, s) (false, r, t) rfl rfl (fun h => by cases h)

/-- The gates at one lifted check have different rounds. -/
theorem twin_check {a b : Fin w → G} {σ : (Bool × Bool × Fin w) × G → Nat}
    (hp : ((twin w).lift (twinVolt a b)).Proper σ) (k : Bool) (g : G) (r r' : Bool) (s s' : Fin w)
    (h : σ ((k, r, s), g) = σ ((k, r', s'), g)) : r = r' ∧ s = s' := by
  refine Decidable.byContradiction fun hne => ?_
  refine hp ((k, r, s), g) ((k, r', s'), g) (fun he => hne ?_) (Or.inl ⟨rfl, rfl⟩) h
  have h := (Prod.mk.inj (Prod.mk.inj he).1).2
  exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

theorem occ_pos {m : Nat} {f : Fin m → Nat} {i : Nat} (h : 0 < occ f i) : ∃ s, f s = i := by
  obtain ⟨s, _, hs⟩ := exists_of_sum_pos h
  refine ⟨s, Decidable.byContradiction fun hne => ?_⟩
  rw [show decide (f s = i) = false from decide_eq_false hne] at hs
  exact absurd hs (Nat.lt_irrefl 0)

/-- **No schedule of depth `2w` at all, for groups of odd order.**  For separated voltages in a group of
odd order, the lifted code has no collision-free commuting schedule of depth `2w`, whether or not it
comes from the base. -/
theorem twin_no_schedule_odd (hw : 0 < w) {a b : Fin w → G} (hs : Separated a b)
    (hG : (FinGrp.elems (G := G)).length % 2 = 1) {σ : (Bool × Bool × Fin w) × G → Nat}
    (hp : ((twin w).lift (twinVolt a b)).Proper σ) (hD : Depth σ (2 * w)) :
    ¬ ((twin w).lift (twinVolt a b)).Commutes σ := by
  intro hc
  have h0 : 0 < w + w := Nat.add_pos_left hw _
  rw [Nat.two_mul] at hD
  have full : ∀ r q, occ (fun s => atX a σ r s q) 0 + occ (fun t => atZ b σ r t q) 0 = 1 := by
    intro r q
    obtain ⟨h1, h2, h3⟩ := twin_qubit hp r q
    exact occ_full _ _ rfl (fun _ => hD _) (fun _ => hD _) h1 h2 h3 h0
  -- if an X gate opens at one of the two qubits over `q`, no Z gate opens at the other
  have excl : ∀ q r r', (∀ s t, atX a σ r s q < atZ b σ r t q ↔ atX a σ r' s q < atZ b σ r' t q) →
      ¬ (0 < occ (fun s => atX a σ r s q) 0 ∧ 0 < occ (fun t => atZ b σ r' t q) 0) := by
    intro q r r' hl ⟨h1, h2⟩
    obtain ⟨s, hs⟩ := occ_pos h1
    obtain ⟨t, ht⟩ := occ_pos h2
    have hs : atX a σ r s q = 0 := hs
    have ht : atZ b σ r' t q = 0 := ht
    have h3 : 0 < atZ b σ r t q := Nat.pos_of_ne_zero fun h =>
      (twin_qubit hp r q).2.2 s t (hs.trans h.symm)
    have h4 := (hl s t).mp (by rw [hs]; exact h3)
    rw [ht] at h4
    exact absurd h4 (Nat.not_lt_zero _)
  have same : ∀ q, occ (fun s => atX a σ true s q) 0 = occ (fun s => atX a σ false s q) 0 := by
    intro q
    have e1 := excl q true false (fun s t => twin_local hs hc q s t)
    have e2 := excl q false true (fun s t => (twin_local hs hc q s t).symm)
    have f1 := full true q
    have f2 := full false q
    generalize occ (fun s => atX a σ true s q) 0 = x1 at *
    generalize occ (fun s => atX a σ false s q) 0 = x2 at *
    generalize occ (fun t => atZ b σ true t q) 0 = z1 at *
    generalize occ (fun t => atZ b σ false t q) 0 = z2 at *
    match x1, x2, z1, z2 with
    | 0, 0, _, _ => rfl
    | 0, x + 1, z, _ =>
      rw [Nat.zero_add] at f1; subst f1
      exact absurd ⟨Nat.succ_pos _, Nat.one_pos⟩ e2
    | x + 1, 0, _, z =>
      rw [Nat.zero_add] at f2; subst f2
      exact absurd ⟨Nat.succ_pos _, Nat.one_pos⟩ e1
    | x + 1, y + 1, z, z' =>
      rw [Nat.add_right_comm] at f1 f2
      have g1 := (Nat.add_eq_zero_iff.mp (Nat.succ.inj f1)).1
      have g2 := (Nat.add_eq_zero_iff.mp (Nat.succ.inj f2)).1
      rw [g1, g2]
  -- count the X gates of the first round, by data qubit and by check
  have byCheck : sum (FinGrp.elems (G := G)) (fun g =>
      occ (fun s => σ ((true, true, s), g)) 0 + occ (fun s => σ ((true, false, s), g)) 0) =
      (FinGrp.elems (G := G)).length := by
    rw [sum_ext (g := fun _ => 1) fun g => ?_, sum_const, Nat.mul_one]
    exact occ_full _ _ rfl (fun _ => hD _) (fun _ => hD _) (fun s s' h => (twin_check hp _ _ _ _ _ _ h).2)
      (fun s s' h => (twin_check hp _ _ _ _ _ _ h).2)
      (fun s s' h => absurd (twin_check hp _ _ _ _ _ _ h).1 (by decide)) h0
  have move : ∀ r, sum (FinGrp.elems (G := G)) (fun g => occ (fun s => σ ((true, r, s), g)) 0) =
      sum (FinGrp.elems (G := G)) (fun q => occ (fun s => atX a σ r s q) 0) := by
    intro r
    unfold occ
    rw [sum_comm, sum_comm (FinGrp.elems (G := G)) (fins w)]
    exact sum_ext fun s =>
      (sum_mul_right ((a s)⁻¹ᵍ) fun g => ind (decide (σ ((true, r, s), g) = 0))).symm
  rw [sum_add, move true, move false, sum_ext same, ← Nat.two_mul] at byCheck
  rw [← byCheck, Nat.mul_mod_right] at hG
  exact absurd hG (by decide)

end

/-! ## Two terms: the exact criterion -/

section
variable {G : Type} [FinGrp G] [DecidableEq G]

/-- A colouring of the group with two colours in which `g a₀, g a₁` always differ and `g b₀, g b₁` always
differ. -/
def TwoColouring (a b : Fin 2 → G) (c : G → Bool) : Prop :=
  ∀ g, c (g * a 0) ≠ c (g * a 1) ∧ c (g * b 0) ≠ c (g * b 1)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Finite check: two data qubits, four rounds.  Matching orders on both qubits and different rounds
for each gate on the two qubits force the X gates into one half of the rounds. -/
theorem four_rounds : ∀ x0 x1 : Fin 4, x0 ≠ x1 → ∀ z0 : Fin 4, z0 ≠ x0 → z0 ≠ x1 →
    ∀ z1 : Fin 4, z1 ≠ x0 → z1 ≠ x1 → z1 ≠ z0 →
    ∀ y0 : Fin 4, y0 ≠ x0 → ∀ y1 : Fin 4, y1 ≠ x1 → y1 ≠ y0 →
    ∀ u0 : Fin 4, u0 ≠ z0 → u0 ≠ y0 → u0 ≠ y1 → ∀ u1 : Fin 4, u1 ≠ z1 → u1 ≠ y0 → u1 ≠ y1 → u1 ≠ u0 →
    (x0 < z0 ↔ y0 < u0) → (x0 < z1 ↔ y0 < u1) → (x1 < z0 ↔ y1 < u0) → (x1 < z1 ↔ y1 < u1) →
    ((x1.val < 2 ↔ x0.val < 2) ∧ (y0.val < 2 ↔ x0.val < 2) ∧ (y1.val < 2 ↔ x0.val < 2)) ∧
      ((z0.val < 2 ↔ ¬ x0.val < 2) ∧ (z1.val < 2 ↔ ¬ x0.val < 2) ∧ (u0.val < 2 ↔ ¬ x0.val < 2) ∧
        (u1.val < 2 ↔ ¬ x0.val < 2)) := by decide +kernel

theorem fin2 : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Finite check: four different rounds below four do not all lie in one half. -/
theorem halves : ∀ p q r s : Fin 4, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
    ¬ ((q.val < 2 ↔ p.val < 2) ∧ (r.val < 2 ↔ p.val < 2) ∧ (s.val < 2 ↔ p.val < 2)) := by decide +kernel

theorem twin_two_forward {a b : Fin 2 → G} (hs : Separated a b) {σ : (Bool × Bool × Fin 2) × G → Nat}
    (hp : ((twin 2).lift (twinVolt a b)).Proper σ) (hD : Depth σ 4)
    (hc : ((twin 2).lift (twinVolt a b)).Commutes σ) :
    TwoColouring a b fun q => decide (atX a σ true 0 q < 2) := by
  have side : ∀ q, (∀ r s, atX a σ r s q < 2 ↔ atX a σ true 0 q < 2) ∧
      ∀ r t, atZ b σ r t q < 2 ↔ ¬ atX a σ true 0 q < 2 := by
    intro q
    obtain ⟨x1, z1, m1⟩ := twin_qubit hp true q
    obtain ⟨x2, z2, m2⟩ := twin_qubit hp false q
    have ne : ∀ {p r : Fin 4}, p.val ≠ r.val → p ≠ r := fun h he => h (congrArg Fin.val he)
    have cx : ∀ s, atX a σ false s q ≠ atX a σ true s q := fun s h =>
      absurd (twin_check hp _ _ _ _ _ _ h).1 (by decide)
    have cz : ∀ t, atZ b σ false t q ≠ atZ b σ true t q := fun t h =>
      absurd (twin_check hp _ _ _ _ _ _ h).1 (by decide)
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have loc := twin_local hs hc q
    have h := four_rounds ⟨atX a σ true 0 q, hD _⟩ ⟨atX a σ true 1 q, hD _⟩ (ne fun h => h01 (x1 _ _ h))
      ⟨atZ b σ true 0 q, hD _⟩ (ne (m1 _ _).symm) (ne (m1 _ _).symm)
      ⟨atZ b σ true 1 q, hD _⟩ (ne (m1 _ _).symm) (ne (m1 _ _).symm) (ne fun h => h01.symm (z1 _ _ h))
      ⟨atX a σ false 0 q, hD _⟩ (ne (cx 0)) ⟨atX a σ false 1 q, hD _⟩ (ne (cx 1))
      (ne fun h => h01.symm (x2 _ _ h))
      ⟨atZ b σ false 0 q, hD _⟩ (ne (cz 0)) (ne (m2 _ _).symm) (ne (m2 _ _).symm)
      ⟨atZ b σ false 1 q, hD _⟩ (ne (cz 1)) (ne (m2 _ _).symm) (ne (m2 _ _).symm)
      (ne fun h => h01.symm (z2 _ _ h)) (loc 0 0) (loc 0 1) (loc 1 0) (loc 1 1)
    refine ⟨fun r s => ?_, fun r t => ?_⟩
    · rcases fin2 s with rfl | rfl <;> cases r
      · exact h.1.2.1
      · exact Iff.rfl
      · exact h.1.2.2
      · exact h.1.1
    · rcases fin2 t with rfl | rfl <;> cases r
      · exact h.2.2.2.1
      · exact h.2.1
      · exact h.2.2.2.2
      · exact h.2.2.1
  have back : ∀ (c g : G), g * c * c⁻¹ᵍ = g := fun c g => mul_inv_cancel_right g c
  have four : ∀ (k : Bool) (g : G) (P : Prop), (∀ r s, σ ((k, r, s), g) < 2 ↔ P) → False := by
    intro k g P h
    have ne : ∀ r r' (s s' : Fin 2), (r, s) ≠ (r', s') →
        (⟨σ ((k, r, s), g), hD _⟩ : Fin 4) ≠ ⟨σ ((k, r', s'), g), hD _⟩ := fun r r' s s' hne he =>
      hne (by
        have := twin_check hp _ _ _ _ _ _ (congrArg Fin.val he)
        rw [this.1, this.2])
    exact halves _ _ _ _ (ne true true 0 1 (by decide)) (ne true false 0 0 (by decide))
      (ne true false 0 1 (by decide)) (ne true false 1 0 (by decide)) (ne true false 1 1 (by decide))
      (ne false false 0 1 (by decide))
      ⟨(h _ _).trans (h _ _).symm, (h _ _).trans (h _ _).symm, (h _ _).trans (h _ _).symm⟩
  intro g
  constructor
  · intro he
    have he := decide_eq_decide.mp he
    refine four true g (atX a σ true 0 (g * a 0) < 2) fun r s => ?_
    have h1 := (side (g * a s)).1 r s
    unfold atX at h1
    rw [back] at h1
    refine h1.trans ?_
    rcases fin2 s with rfl | rfl
    · exact Iff.rfl
    · exact he.symm
  · intro he
    have he := decide_eq_decide.mp he
    refine four false g (¬ atX a σ true 0 (g * b 0) < 2) fun r s => ?_
    have h1 := (side (g * b s)).2 r s
    unfold atZ at h1
    rw [back] at h1
    refine h1.trans ?_
    rcases fin2 s with rfl | rfl
    · exact Iff.rfl
    · exact not_congr he.symm

/-- The schedule built from a two-colouring: the colour of a data qubit decides whether its X gates use
the first or the second half of the rounds. -/
def colourSched (a b : Fin 2 → G) (c : G → Bool) (p : (Bool × Bool × Fin 2) × G) : Nat :=
  (if c (p.2 * twinVolt a b p.1) = p.1.1 then 0 else 2) + (if p.1.2.1 = decide (p.1.2.2 = 0) then 0 else 1)

theorem half_eq {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    (h : (if P then 0 else 2) + (if Q then 0 else 1) = (if R then 0 else 2) + (if S then 0 else 1)) :
    (P ↔ R) ∧ (Q ↔ S) := by
  have e : ∀ (P : Prop) [Decidable P] (x y : Nat), (if P then x else y) = if decide P = true then x else y := by
    intro P _ x y
    by_cases p : P
    · rw [ite_eq_left p, ite_eq_left (decide_eq_true p)]
    · rw [ite_eq_right p, ite_eq_right fun h => p (of_decide_eq_true h)]
  have key : ∀ p q r s : Bool, (if p = true then 0 else 2) + (if q = true then 0 else 1) =
      (if r = true then 0 else 2) + (if s = true then 0 else 1) → p = r ∧ q = s := by decide
  have h := key (decide P) (decide Q) (decide R) (decide S)
    ((congr (congrArg (· + ·) (e P 0 2)) (e Q 0 1)).symm.trans
      (h.trans (congr (congrArg (· + ·) (e R 0 2)) (e S 0 1))))
  exact ⟨decide_eq_decide.mp h.1, decide_eq_decide.mp h.2⟩

theorem colourSched_eq (a b : Fin 2 → G) (c : G → Bool) {p p' : (Bool × Bool × Fin 2) × G}
    (h : colourSched a b c p = colourSched a b c p') :
    (c (p.2 * twinVolt a b p.1) = p.1.1 ↔ c (p'.2 * twinVolt a b p'.1) = p'.1.1) ∧
      (p.1.2.1 = decide (p.1.2.2 = 0) ↔ p'.1.2.1 = decide (p'.1.2.2 = 0)) := by
  exact half_eq h

theorem twin_two_backward {a b : Fin 2 → G} {c : G → Bool} (hc : TwoColouring a b c) :
    ((twin 2).lift (twinVolt a b)).Proper (colourSched a b c) ∧ Depth (colourSched a b c) 4 ∧
      ((twin 2).lift (twinVolt a b)).Commutes (colourSched a b c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨k, r, s⟩, g⟩ ⟨⟨l, r', s'⟩, h⟩ hne ht he
    obtain ⟨h1, h2⟩ := colourSched_eq a b c he
    rcases ht with ⟨hk, hg⟩ | hq
    · have hkl : k = l := hk
      have hgh : g = h := (Prod.mk.inj hg).2
      subst hkl hgh
      by_cases hss : s = s'
      · subst hss
        have h2 : r = decide (s = 0) ↔ r' = decide (s = 0) := h2
        have : r = r' := (show ∀ x y z : Bool, (x = z ↔ y = z) → x = y by decide) _ _ _ h2
        subst this
        exact hne rfl
      · have h1 : c (g * twinVolt a b (k, r, s)) = k ↔ c (g * twinVolt a b (k, r', s')) = k := h1
        have h1 := (show ∀ x y z : Bool, (x = z ↔ y = z) → x = y by decide) _ _ _ h1
        have key : c (g * twinVolt a b (k, true, 0)) = c (g * twinVolt a b (k, true, 1)) := by
          rcases (show ∀ s s' : Fin 2, s ≠ s' → (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) by decide) s s' hss with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1
          · exact h1.symm
        cases k
        · exact (hc g).2 key
        · exact (hc g).1 key
    · have hr : r = r' := (Prod.mk.inj hq).1
      have hv : g * twinVolt a b (k, r, s) = h * twinVolt a b (l, r', s') := (Prod.mk.inj hq).2
      subst hr
      have h1 : c (g * twinVolt a b (k, r, s)) = k ↔ c (h * twinVolt a b (l, r, s')) = l := h1
      rw [hv] at h1
      have hkl : k = l := (show ∀ x y z : Bool, (z = x ↔ z = y) → x = y by decide) _ _ _ h1
      subst hkl
      have h2 : r = decide (s = 0) ↔ r = decide (s' = 0) := h2
      have hss : s = s' := (show ∀ (r : Bool) (s s' : Fin 2),
        (r = decide (s = 0) ↔ r = decide (s' = 0)) → s = s' by decide) r s s' h2
      subst hss
      exact hne (by rw [mul_right_cancel hv])
  · intro p
    refine Nat.lt_of_le_of_lt (Nat.add_le_add (b := 2) (d := 1) ?_ ?_) (by decide)
    · by_cases h : c (p.2 * twinVolt a b p.1) = p.1.1
      · rw [ite_eq_left h]; exact Nat.zero_le _
      · rw [ite_eq_right h]; exact Nat.le_refl _
    · by_cases h : p.1.2.1 = decide (p.1.2.2 = 0)
      · rw [ite_eq_left h]; exact Nat.zero_le _
      · rw [ite_eq_right h]; exact Nat.le_refl _
  · rintro ⟨x, g⟩ ⟨z, h⟩
    refine (congrArg (· % 2) ((Tanner.count_lift _ _
      (fun p q => decide (colourSched a b c p < colourSched a b c q)) _ _ _ _).trans
      ((Tanner.count_congr _ fun e f => by rw [Bool.and_assoc]).trans
        (twin_count (fun e f => decide (hol (twinVolt a b) e f = g⁻¹ᵍ * h) &&
          decide (colourSched a b c (e, g) < colourSched a b c (f, h))) x z)))).trans ?_
    refine sum_even fun s _ => sum_even fun t _ => ?_
    show (ind (decide (a s * (b t)⁻¹ᵍ = g⁻¹ᵍ * h) && _) + ind (decide (a s * (b t)⁻¹ᵍ = g⁻¹ᵍ * h) && _)) % 2 = 0
    by_cases hh : a s * (b t)⁻¹ᵍ = g⁻¹ᵍ * h
    · have hq : g * a s = h * b t := by
        rw [eq_inv_mul_iff, ← assoc, mul_inv_eq_iff] at hh; exact hh
      have hx : ∀ r, (colourSched a b c ((true, r, s), g) < colourSched a b c ((false, r, t), h)) ↔
          c (g * a s) = true := by
        intro r
        show (if c (g * a s) = true then 0 else 2) + (if r = decide (s = 0) then 0 else 1) <
          (if c (h * b t) = false then 0 else 2) + (if r = decide (t = 0) then 0 else 1) ↔ _
        rw [← hq]
        exact (show ∀ (x r : Bool) (s t : Fin 2), (if x = true then 0 else 2) +
          (if r = decide (s = 0) then 0 else 1) < (if x = false then 0 else 2) +
            (if r = decide (t = 0) then 0 else 1) ↔ x = true by decide) _ _ _ _
      rw [decide_eq_decide.mpr ((hx true).trans (hx false).symm)]
      exact ind_add_self_even _
    · rw [decide_eq_false hh]; rfl

/-- **Exact criterion for `w = 2`.**  For separated voltages, the lifted code has a collision-free
commuting schedule of depth four, from the base or not, if and only if the group has a colouring with two
colours in which `g a₀, g a₁` differ and `g b₀, g b₁` differ for every `g`. -/
theorem twin_two_iff {a b : Fin 2 → G} (hs : Separated a b) :
    (∃ σ, ((twin 2).lift (twinVolt a b)).Proper σ ∧ Depth σ 4 ∧
      ((twin 2).lift (twinVolt a b)).Commutes σ) ↔ ∃ c, TwoColouring a b c :=
  ⟨fun ⟨_, h1, h2, h3⟩ => ⟨_, twin_two_forward hs h1 h2 h3⟩, fun ⟨_, h⟩ => ⟨_, twin_two_backward h⟩⟩

end

end QldpcHolonomy
