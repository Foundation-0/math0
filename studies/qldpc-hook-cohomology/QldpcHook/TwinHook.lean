import QldpcHook.TwinChar
import QldpcHook.Hook

/-!
# Depth against distance for the twin check

For separated voltages in any finite group the twin code has distance two.  Every commuting schedule of
depth at most five turns one fault into a logical error, and this happens at every single check.  A schedule
of depth six keeps the distance.  So the least depth is four or five, and the least depth without loss of
distance is six.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

section
variable {G : Type} [FinGrp G] [DecidableEq G]

/-- The two terms seen by the checks of kind `k`. -/
def term (a b : Fin 2 → G) (k : Bool) (s : Fin 2) : G := if k = true then a s else b s

theorem term_volt (a b : Fin 2 → G) (k r : Bool) (s : Fin 2) : twinVolt a b (k, r, s) = term a b k s := rfl

omit [DecidableEq G] in
theorem separated_symm {a b : Fin 2 → G} (hs : Separated a b) : Separated b a := by
  have flip : ∀ x y : G, (x * y⁻¹ᵍ)⁻¹ᵍ = y * x⁻¹ᵍ := fun x y => (inv_unique (by
    rw [assoc, inv_mul_cancel, mul_inv'])).symm
  intro s t s' t' h
  have h := congrArg FinGrp.inv h
  rw [flip, flip] at h
  exact (hs t s t' s' h).symm

/-- The square rule in the form used below: from the check `g` of kind `k` through its term `s` to the check
of the other kind that uses its term `0` there. -/
theorem term_square {a b : Fin 2 → G} (hs : Separated a b) (k : Bool) (g : G) (s i j : Fin 2) :
    g * term a b k i = g * term a b k s * (term a b (!k) 0)⁻¹ᵍ * term a b (!k) j ↔ i = s ∧ j = 0 := by
  have hs' : Separated (term a b k) (term a b (!k)) := by
    cases k
    · exact separated_symm hs
    · exact hs
  constructor
  · intro h
    have h := mul_inv_eq_iff.mpr h
    rw [assoc g, assoc g] at h
    exact hs' i j s 0 (mul_left_cancel h)
  · rintro ⟨rfl, rfl⟩
    rw [inv_mul_cancel_right]

/-- A parity over the gates of one check of the twin code. -/
theorem check_par (a b : Fin 2 → G) (l : Bool) (h : G) (P : (Bool × Bool × Fin 2) × G → Bool) :
    (par ((twin 2).lift (twinVolt a b)).elems fun f =>
      (decide (((twin 2).lift (twinVolt a b)).kind f = l) &&
        decide (((twin 2).lift (twinVolt a b)).chk f = (0, h))) && P f) =
      ((P ((l, true, 0), h) ^^ P ((l, true, 1), h)) ^^ (P ((l, false, 0), h) ^^ P ((l, false, 1), h))) := by
  have inner : ∀ e : Bool × Bool × Fin 2, (sum (FinGrp.elems (G := G)) fun g =>
      ind ((decide (e.1 = l) && decide (((0 : Fin 1), g) = (0, h))) && P (e, g))) =
      ind (decide (e.1 = l) && P (e, h)) := by
    intro e
    rw [sum_single FinGrp.nodup (FinGrp.complete h)]
    · rw [decide_eq_true rfl, Bool.and_true]
    · intro g _ hg
      have h0 : ¬ ((0 : Fin 1), g) = (0, h) := fun e => hg (Prod.mk.inj e).2
      rw [decide_eq_false h0, Bool.and_false, Bool.false_and]; rfl
  unfold par
  show odd (sum (pairs (twin 2).elems FinGrp.elems) _) = _
  rw [sum_pairs]
  refine (congrArg odd (sum_ext inner)).trans ?_
  show odd (ind (decide (true = l) && P ((true, true, 0), h)) + (ind (decide (true = l) && P ((true, true, 1), h)) +
    (ind (decide (true = l) && P ((true, false, 0), h)) + (ind (decide (true = l) && P ((true, false, 1), h)) +
    (ind (decide (false = l) && P ((false, true, 0), h)) + (ind (decide (false = l) && P ((false, true, 1), h)) +
    (ind (decide (false = l) && P ((false, false, 0), h)) + (ind (decide (false = l) && P ((false, false, 1), h)) +
      0)))))))) = _
  cases l <;>
  · generalize P ((_, true, 0), h) = x1, P ((_, true, 1), h) = x2, P ((_, false, 0), h) = x3,
      P ((_, false, 1), h) = x4, P ((_, true, 0), h) = y1, P ((_, true, 1), h) = y2,
      P ((_, false, 0), h) = y3, P ((_, false, 1), h) = y4
    revert x1 x2 x3 x4 y1 y2 y3 y4; decide

/-- Whether the check `g` of kind `k` performs its gate `(r, s)` in round `t` or later. -/
def late (σ : (Bool × Bool × Fin 2) × G → Nat) (k : Bool) (g : G) (t : Nat) (r : Bool) (s : Fin 2) : Bool :=
  decide (t ≤ σ ((k, r, s), g))

/-- The hook error of the twin code. -/
theorem twin_suffix (a b : Fin 2 → G) (σ : (Bool × Bool × Fin 2) × G → Nat) (k : Bool) (g : G) (t : Nat)
    (r : Bool) (p : G) : suffix ((twin 2).lift (twinVolt a b)) σ k (0, g) t (r, p) =
      ((late σ k g t r 0 && decide (g * term a b k 0 = p)) ^^ (late σ k g t r 1 && decide (g * term a b k 1 = p))) := by
  have h := check_par a b k g fun f => decide (t ≤ σ f) &&
    decide (((twin 2).lift (twinVolt a b)).qub f = (r, p))
  unfold suffix lateGate
  refine (par_ext fun f => Bool.and_assoc _ _ _).trans (h.trans ?_)
  have q1 : ∀ s, decide (((twin 2).lift (twinVolt a b)).qub ((k, r, s), g) = (r, p)) =
      decide (g * term a b k s = p) := fun s =>
    decide_eq_decide.mpr ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext rfl h⟩
  have q2 : ∀ r' s, r' ≠ r → decide (((twin 2).lift (twinVolt a b)).qub ((k, r', s), g) = (r, p)) = false :=
    fun r' s hr => decide_eq_false fun h => hr (Prod.mk.inj h).1
  cases r
  · rw [q1, q1, q2 true 0 (by decide), q2 true 1 (by decide), Bool.and_false, Bool.and_false, Bool.xor_false,
      Bool.false_xor]; rfl
  · rw [q1, q1, q2 false 0 (by decide), q2 false 1 (by decide), Bool.and_false, Bool.and_false, Bool.xor_false,
      Bool.xor_false]; rfl

/-- What the check `h` of the other kind measures. -/
theorem twin_syndrome (a b : Fin 2 → G) (k : Bool) (e : Bool × G → Bool) (h : G) :
    (par ((twin 2).lift (twinVolt a b)).elems fun f =>
      (decide (((twin 2).lift (twinVolt a b)).kind f ≠ k) &&
        decide (((twin 2).lift (twinVolt a b)).chk f = (0, h))) && e (((twin 2).lift (twinVolt a b)).qub f)) =
      ((e (true, h * term a b (!k) 0) ^^ e (true, h * term a b (!k) 1)) ^^
        (e (false, h * term a b (!k) 0) ^^ e (false, h * term a b (!k) 1))) := by
  refine (par_ext fun f => ?_).trans (check_par a b (!k) h fun f => e (((twin 2).lift (twinVolt a b)).qub f))
  refine congrArg (· && _) (congrArg (· && _) (decide_eq_decide.mpr ?_))
  generalize ((twin 2).lift (twinVolt a b)).kind f = x
  revert x k; decide

/-- A hook that treats the two copies of some term differently is detected. -/
theorem twin_hook_detected {a b : Fin 2 → G} (hs : Separated a b) (σ : (Bool × Bool × Fin 2) × G → Nat)
    (k : Bool) (g : G) (t : Nat) (s : Fin 2) (h : late σ k g t true s ≠ late σ k g t false s) :
    ¬ Undetected ((twin 2).lift (twinVolt a b)) k (suffix ((twin 2).lift (twinVolt a b)) σ k (0, g) t) := by
  intro hu
  have h1 := (twin_syndrome a b k _ (g * term a b k s * (term a b (!k) 0)⁻¹ᵍ)).symm.trans (hu (0, _))
  simp only [twin_suffix, term_square hs] at h1
  revert h1 h
  generalize late σ k g t = S
  rcases fin2 s with rfl | rfl
  · generalize S true 0 = x1, S true 1 = x2, S false 0 = x3, S false 1 = x4
    revert x1 x2 x3 x4; decide
  · generalize S true 0 = x1, S true 1 = x2, S false 0 = x3, S false 1 = x4
    revert x1 x2 x3 x4; decide

/-- The error on both data qubits over `p`. -/
def pairErr (p : G) (q : Bool × G) : Bool := decide (q.2 = p)

/-- **The logical operators of weight two.**  The two data qubits over one group element carry a nontrivial
logical operator of either type. -/
theorem pair_logical (a b : Fin 2 → G) (k : Bool) (p : G) :
    Logical ((twin 2).lift (twinVolt a b)) k (pairErr p) := by
  constructor
  · rintro ⟨z, h⟩
    obtain rfl := fin1 z
    rw [twin_syndrome]
    exact Bool.xor_self _
  · rintro ⟨cs, hc⟩
    have h1 : (par (FinGrp.elems (G := G)) fun p' => pairErr p (true, p')) = true := by
      rw [par_single FinGrp.nodup (FinGrp.complete p)]
      · exact decide_eq_true rfl
      · exact fun p' _ h => decide_eq_false h
    rw [par_ext fun p' => hc (true, p'), par_comm] at h1
    refine Bool.noConfusion (h1.symm.trans (par_false fun c _ => ?_))
    obtain ⟨z, g⟩ := c
    obtain rfl := fin1 z
    have e : ∀ p', row ((twin 2).lift (twinVolt a b)) k (0, g) (true, p') =
        (decide (g * term a b k 0 = p') ^^ decide (g * term a b k 1 = p')) := by
      intro p'
      have h := twin_suffix a b (fun _ => 0) k g 0 true p'
      have l : ∀ s, late (fun _ : (Bool × Bool × Fin 2) × G => 0) k g 0 true s = true := fun s => rfl
      rw [l, l, Bool.true_and, Bool.true_and] at h
      refine Eq.trans ?_ h
      unfold row trail suffix lateGate
      exact par_ext fun f => by rw [show decide (0 ≤ 0) = true from rfl, Bool.and_true]
    rw [par_ext e, par_xor]
    have one : ∀ x : G, (par (FinGrp.elems (G := G)) fun p' => decide (x = p')) = true := fun x => by
      rw [par_single FinGrp.nodup (FinGrp.complete x)]
      · exact decide_eq_true rfl
      · exact fun p' _ h => decide_eq_false h.symm
    rw [one, one]; rfl

theorem zero_not_logical {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q] (T : Tanner E C Q)
    (k : Bool) : ¬ Logical T k fun _ => false := fun h => h.2 (stab_zero T k)

/-- One data error is always detected. -/
theorem single_detected {a b : Fin 2 → G} (hs : Separated a b) (k : Bool) (p : Bool × G) :
    ¬ Undetected ((twin 2).lift (twinVolt a b)) k fun q => decide (p = q) := by
  obtain ⟨r, p⟩ := p
  intro hu
  have h1 := (twin_syndrome a b k (fun q => decide ((r, p) = q)) (p * (term a b (!k) 0)⁻¹ᵍ)).symm.trans (hu (0, _))
  have e0 : p * (term a b (!k) 0)⁻¹ᵍ * term a b (!k) 0 = p := inv_mul_cancel_right _ _
  have e1 : ∀ r', decide ((r, p) = (r', p * (term a b (!k) 0)⁻¹ᵍ * term a b (!k) 1)) = false := fun r' =>
    decide_eq_false fun h => by
      have h2 := (term_square hs k (p * (term a b k 0)⁻¹ᵍ) 0 0 1).mp (by
        rw [inv_mul_cancel_right]; exact (Prod.mk.inj h).2)
      exact absurd h2.2 (by decide)
  rw [e0, e1, e1] at h1
  cases r
  · rw [decide_eq_true rfl, decide_eq_false (fun h => by cases (Prod.mk.inj h).1)] at h1
    exact Bool.noConfusion h1
  · rw [decide_eq_true rfl, decide_eq_false (fun h => by cases (Prod.mk.inj h).1)] at h1
    exact Bool.noConfusion h1

/-- **The distance is two**, for both error types, every finite group and all separated voltages. -/
theorem twin_distance {a b : Fin 2 → G} (hs : Separated a b) (k : Bool) :
    DistGe ((twin 2).lift (twinVolt a b)) k 2 ∧
      ∃ F : List (Bool × G), F.length = 2 ∧ Logical ((twin 2).lift (twinVolt a b)) k (flips F) := by
  constructor
  · intro F hF
    match F with
    | [] => exact absurd hF (zero_not_logical _ k)
    | [p] =>
      have e : flips [p] = fun q => decide (p = q) := funext fun q => by
        unfold flips; rw [par_cons, par_nil, Bool.xor_false]
      rw [e] at hF
      exact absurd hF.1 (single_detected hs k p)
    | _ :: _ :: F => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  · refine ⟨[(true, one), (false, one)], rfl, ?_⟩
    have e : flips [(true, (one : G)), (false, one)] = pairErr one := funext fun ⟨r, p⟩ => by
      unfold flips pairErr
      rw [par_cons, par_cons, par_nil, Bool.xor_false]
      have h : ∀ r r', decide (((r, one) : Bool × G) = (r', p)) = (decide (r = r') && decide (p = one)) := by
        intro r r'
        refine Bool.eq_iff_iff.mpr ?_
        rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
        exact ⟨fun h => ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2.symm⟩, fun h => Prod.ext h.1 h.2.symm⟩
      rw [h, h]
      show _ = decide (p = one)
      generalize decide (p = one) = x
      revert r x; decide
    rw [e]
    exact pair_logical a b k one

/-! ## Five rounds are not enough -/

/-- Two rounds that lie on the same side of round two (which counts for both sides). -/
abbrev OneSide (p q : Fin 5) : Prop := (p.val ≤ 2 ∧ q.val ≤ 2) ∨ (2 ≤ p.val ∧ 2 ≤ q.val)

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- Finite check: two data qubits, five rounds.  `x, y` are the rounds of the X gates on the two qubits and
`z, u` those of the Z gates. -/
theorem five_rounds : ∀ x0 x1 : Fin 5, x0 ≠ x1 → ∀ z0 : Fin 5, z0 ≠ x0 → z0 ≠ x1 →
    ∀ z1 : Fin 5, z1 ≠ x0 → z1 ≠ x1 → z1 ≠ z0 →
    ∀ y0 : Fin 5, y0 ≠ x0 → ∀ y1 : Fin 5, y1 ≠ x1 → y1 ≠ y0 →
    ∀ u0 : Fin 5, u0 ≠ z0 → u0 ≠ y0 → u0 ≠ y1 → (x0 < z0 ↔ y0 < u0) → (x1 < z0 ↔ y1 < u0) →
    ∀ u1 : Fin 5, u1 ≠ z1 → u1 ≠ y0 → u1 ≠ y1 → u1 ≠ u0 → (x0 < z1 ↔ y0 < u1) → (x1 < z1 ↔ y1 < u1) →
    (OneSide x0 y0 ∧ OneSide x1 y1) ∧ OneSide z0 u0 ∧ OneSide z1 u1 := by decide +kernel

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- Finite check: at a check with two such pairs, some round separates the pairs. -/
theorem cut_round : ∀ p0 q0 p1 q1 : Fin 5, p0 ≠ q0 → p0 ≠ p1 → p0 ≠ q1 → q0 ≠ p1 → q0 ≠ q1 → p1 ≠ q1 →
    OneSide p0 q0 → OneSide p1 q1 → ∃ (t : Fin 5) (i : Bool),
      decide (t.val ≤ p0.val) = i ∧ decide (t.val ≤ q0.val) = i ∧ decide (t.val ≤ p1.val) = !i ∧
        decide (t.val ≤ q1.val) = !i := by decide +kernel

/-- **Every check has a fatal hook.**  In a collision-free commuting schedule of depth at most five, every
check of either kind has a round `t` such that one fault before round `t` leaves exactly the error on the two
data qubits over one group element. -/
theorem twin_shallow_hook {a b : Fin 2 → G} (hs : Separated a b) {σ : (Bool × Bool × Fin 2) × G → Nat} {D : Nat}
    (hp : ((twin 2).lift (twinVolt a b)).Proper σ) (hD : Depth σ D) (h5 : D ≤ 5)
    (hc : ((twin 2).lift (twinVolt a b)).Commutes σ) (k : Bool) (g : G) :
    ∃ t p, suffix ((twin 2).lift (twinVolt a b)) σ k (0, g) t = pairErr p := by
  have hD := Depth.mono hD h5
  have ne : ∀ {p r : Fin 5}, p.val ≠ r.val → p ≠ r := fun h he => h (congrArg Fin.val he)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have side : ∀ q, (OneSide ⟨atX a σ true 0 q, hD _⟩ ⟨atX a σ false 0 q, hD _⟩ ∧
      OneSide ⟨atX a σ true 1 q, hD _⟩ ⟨atX a σ false 1 q, hD _⟩) ∧
      OneSide ⟨atZ b σ true 0 q, hD _⟩ ⟨atZ b σ false 0 q, hD _⟩ ∧
      OneSide ⟨atZ b σ true 1 q, hD _⟩ ⟨atZ b σ false 1 q, hD _⟩ := by
    intro q
    obtain ⟨x1, z1, m1⟩ := twin_qubit hp true q
    obtain ⟨x2, z2, m2⟩ := twin_qubit hp false q
    have cx : ∀ s, atX a σ false s q ≠ atX a σ true s q := fun s h =>
      absurd (twin_check hp _ _ _ _ _ _ h).1 (by decide)
    have cz : ∀ t, atZ b σ false t q ≠ atZ b σ true t q := fun t h =>
      absurd (twin_check hp _ _ _ _ _ _ h).1 (by decide)
    have loc := twin_local hs hc q
    exact five_rounds _ _ (ne fun h => h01 (x1 _ _ h)) _ (ne (m1 _ _).symm) (ne (m1 _ _).symm)
      _ (ne (m1 _ _).symm) (ne (m1 _ _).symm) (ne fun h => h01.symm (z1 _ _ h))
      _ (ne (cx 0)) _ (ne (cx 1)) (ne fun h => h01.symm (x2 _ _ h))
      _ (ne (cz 0)) (ne (m2 _ _).symm) (ne (m2 _ _).symm) (loc 0 0) (loc 1 0)
      _ (ne (cz 1)) (ne (m2 _ _).symm) (ne (m2 _ _).symm) (ne fun h => h01.symm (z2 _ _ h)) (loc 0 1) (loc 1 1)
  have pair : ∀ s : Fin 2, OneSide ⟨σ ((k, true, s), g), hD _⟩ ⟨σ ((k, false, s), g), hD _⟩ := by
    intro s
    have ex : ∀ r, atX a σ r s (g * a s) = σ ((true, r, s), g) := fun r => by
      unfold atX; rw [mul_inv_cancel_right]
    have ez : ∀ r, atZ b σ r s (g * b s) = σ ((false, r, s), g) := fun r => by
      unfold atZ; rw [mul_inv_cancel_right]
    show (σ ((k, true, s), g) ≤ 2 ∧ σ ((k, false, s), g) ≤ 2) ∨ (2 ≤ σ ((k, true, s), g) ∧ 2 ≤ σ ((k, false, s), g))
    cases k
    · rw [← ez true, ← ez false]
      rcases fin2 s with rfl | rfl
      · exact (side _).2.1
      · exact (side _).2.2
    · rw [← ex true, ← ex false]
      rcases fin2 s with rfl | rfl
      · exact (side _).1.1
      · exact (side _).1.2
  have dist : ∀ r r' (s s' : Fin 2), (r, s) ≠ (r', s') →
      (⟨σ ((k, r, s), g), hD _⟩ : Fin 5) ≠ ⟨σ ((k, r', s'), g), hD _⟩ := fun r r' s s' hne =>
    ne fun h => hne (Prod.ext (twin_check hp _ _ _ _ _ _ h).1 (twin_check hp _ _ _ _ _ _ h).2)
  obtain ⟨t, i, h1, h2, h3, h4⟩ := cut_round _ _ _ _ (dist true false 0 0 (by decide)) (dist true true 0 1 (by decide))
    (dist true false 0 1 (by decide)) (dist false true 0 1 (by decide)) (dist false false 0 1 (by decide))
    (dist true false 1 1 (by decide)) (pair 0) (pair 1)
  have l0 : ∀ r, late σ k g t.val r 0 = i := fun r => by cases r; exact h2; exact h1
  have l1 : ∀ r, late σ k g t.val r 1 = !i := fun r => by cases r; exact h4; exact h3
  refine ⟨t.val, if i = true then g * term a b k 0 else g * term a b k 1, funext fun ⟨r, p⟩ => ?_⟩
  rw [twin_suffix, l0, l1]
  unfold pairErr
  cases i
  · show (false ^^ decide (g * term a b k 1 = p)) = decide (p = g * term a b k 1)
    rw [Bool.false_xor]; exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩
  · show (decide (g * term a b k 0 = p) ^^ false) = decide (p = g * term a b k 0)
    rw [Bool.xor_false]; exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩

/-! ## Six rounds are enough -/

/-- All gates of a check on the first copy, then all on the second copy, with the Z-checks two rounds later. -/
def slowSched : Bool × Bool × Fin 2 → Nat
  | (k, r, s) => s.val + ((if r = true then 0 else 2) + if k = true then 0 else 2)

theorem slowSched_ok : (twin 2).Proper slowSched ∧ Depth slowSched 6 := by
  constructor
  · refine (twin_proper_iff _).mpr ⟨?_, ?_⟩ <;> decide +kernel
  · rintro ⟨k, r, s⟩; revert k r s; decide

theorem slow_commutes (a b : Fin 2 → G) : ((twin 2).lift (twinVolt a b)).Commutes (pull G slowSched) := by
  rintro ⟨x, g⟩ ⟨z, h⟩
  rw [Tanner.xFirst_lift]
  unfold Tanner.fibreX
  refine (congrArg (· % 2) ((Tanner.count_congr _ fun e f => by rw [Bool.and_assoc]).trans
    (twin_count (fun e f => decide (hol (twinVolt a b) e f = g⁻¹ᵍ * h) && decide (slowSched e < slowSched f)) x z))).trans ?_
  refine sum_even fun s _ => sum_even fun t _ => ?_
  have h1 : ∀ s t : Fin 2, decide (slowSched (true, true, s) < slowSched (false, true, t)) =
      decide (slowSched (true, false, s) < slowSched (false, false, t)) := by decide
  rw [h1 s t]
  exact ind_add_self_even _

/-- A hook of this schedule either differs on the two copies of some term, or contains all gates or none. -/
theorem slow_hooks : ∀ (k : Bool) (t : Fin 6),
    (∃ s : Fin 2, decide (t.val ≤ slowSched (k, true, s)) ≠ decide (t.val ≤ slowSched (k, false, s))) ∨
      (∀ (r : Bool) (s : Fin 2), decide (t.val ≤ slowSched (k, r, s)) = true) ∨
      ∀ (r : Bool) (s : Fin 2), decide (t.val ≤ slowSched (k, r, s)) = false := by decide +kernel

theorem slow_eff {a b : Fin 2 → G} (hs : Separated a b) (k : Bool) :
    EffGe ((twin 2).lift (twinVolt a b)) (pull G slowSched) k 2 := by
  intro F hF
  match F with
  | [] => exact absurd hF (zero_not_logical _ k)
  | _ :: _ :: F => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  | [f] =>
    exfalso
    have e : err ((twin 2).lift (twinVolt a b)) (pull G slowSched) k [f] =
        f.vec ((twin 2).lift (twinVolt a b)) (pull G slowSched) k := funext fun q => by
      unfold err; rw [par_cons, par_nil, Bool.xor_false]
    rw [e] at hF
    cases f with
    | data p => exact single_detected hs k p hF.1
    | hook c t =>
      obtain ⟨z, g⟩ := c
      obtain rfl := fin1 z
      have none : (∀ e : Bool × Bool × Fin 2, e.1 = k → ¬ t ≤ slowSched e) → False := fun h => by
        refine zero_not_logical ((twin 2).lift (twinVolt a b)) k ?_
        have e : (Fault.hook ((0 : Fin 1), g) t).vec ((twin 2).lift (twinVolt a b)) (pull G slowSched) k = fun _ => false :=
          funext fun ⟨r, p⟩ => by
            refine (twin_suffix a b _ k g t r p).trans ?_
            have l : ∀ s, late (pull G slowSched) k g t r s = false := fun s => decide_eq_false (h (k, r, s) rfl)
            rw [l, l]; rfl
        rw [← e]; exact hF
      rcases Nat.lt_or_ge t 6 with ht | ht
      · rcases slow_hooks k ⟨t, ht⟩ with ⟨s, h⟩ | h | h
        · exact twin_hook_detected hs (pull G slowSched) k g t s h hF.1
        · refine hF.2 ?_
          have e : (Fault.hook ((0 : Fin 1), g) t).vec ((twin 2).lift (twinVolt a b)) (pull G slowSched) k =
              row ((twin 2).lift (twinVolt a b)) k (0, g) := by
            funext q
            show suffix _ _ _ _ _ _ = _
            unfold suffix lateGate row trail
            refine par_ext fun ⟨⟨l, r, s⟩, g'⟩ => ?_
            by_cases hl : l = k
            · subst hl
              have h' : decide (t ≤ pull G slowSched ((l, r, s), g')) = true := h r s
              rw [h', Bool.and_true]
            · have h' : decide (((twin 2).lift (twinVolt a b)).kind ((l, r, s), g') = k) = false := decide_eq_false hl
              rw [h']; rfl
          rw [e]; exact stab_row _ k _
        · refine none fun e he => ?_
          obtain ⟨l, r, s⟩ := e
          have he : l = k := he
          subst he
          exact of_decide_eq_false (h r s)
      · exact none fun e _ => Nat.not_le.mpr (Nat.lt_of_lt_of_le (slowSched_ok.2 e) ht)

/-- **Depth against distance.**  Let `G` be a finite group and `a, b` separated voltages.  A collision-free
commuting schedule of depth `D` whose effective distance is the code distance two exists if and only if
`D ≥ 6`.  This holds for both error types together and for each type alone. -/
theorem twin_hook_depth {a b : Fin 2 → G} (hs : Separated a b) (D : Nat) :
    ((∃ σ, ((twin 2).lift (twinVolt a b)).Proper σ ∧ Depth σ D ∧ ((twin 2).lift (twinVolt a b)).Commutes σ ∧
      ∀ k, EffGe ((twin 2).lift (twinVolt a b)) σ k 2) ↔ 6 ≤ D) ∧
    ∀ k, (∃ σ, ((twin 2).lift (twinVolt a b)).Proper σ ∧ Depth σ D ∧ ((twin 2).lift (twinVolt a b)).Commutes σ ∧
      EffGe ((twin 2).lift (twinVolt a b)) σ k 2) ↔ 6 ≤ D := by
  have nec : ∀ k σ, ((twin 2).lift (twinVolt a b)).Proper σ → Depth σ D →
      ((twin 2).lift (twinVolt a b)).Commutes σ → EffGe ((twin 2).lift (twinVolt a b)) σ k 2 → 6 ≤ D := by
    intro k σ hp hD hc he
    refine Nat.lt_of_not_le fun h5 => ?_
    obtain ⟨t, p, h⟩ := twin_shallow_hook hs hp hD h5 hc k one
    have h1 := he [.hook (0, one) t] (by
      have e : err ((twin 2).lift (twinVolt a b)) σ k [.hook (0, one) t] = pairErr p := funext fun q => by
        unfold err
        rw [par_cons, par_nil, Bool.xor_false]
        exact congrFun h q
      rw [e]; exact pair_logical a b k p)
    exact (show ¬ 2 ≤ 1 by decide) h1
  have suf : 6 ≤ D → ∃ σ, ((twin 2).lift (twinVolt a b)).Proper σ ∧ Depth σ D ∧
      ((twin 2).lift (twinVolt a b)).Commutes σ ∧ ∀ k, EffGe ((twin 2).lift (twinVolt a b)) σ k 2 := fun h =>
    ⟨pull G slowSched, (proper_lift_iff _ _ _).mpr slowSched_ok.1,
      fun p => Nat.lt_of_lt_of_le (slowSched_ok.2 p.1) h, slow_commutes a b, slow_eff hs⟩
  constructor
  · exact ⟨fun ⟨σ, h1, h2, h3, h4⟩ => nec true σ h1 h2 h3 (h4 true), suf⟩
  · intro k
    exact ⟨fun ⟨σ, h1, h2, h3, h4⟩ => nec k σ h1 h2 h3 h4, fun h => by
      obtain ⟨σ, h1, h2, h3, h4⟩ := suf h
      exact ⟨σ, h1, h2, h3, h4 k⟩⟩

end

end QldpcHook
