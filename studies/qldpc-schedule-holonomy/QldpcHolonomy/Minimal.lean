import QldpcHolonomy.Holonomy

/-!
# How small can a holonomy obstruction be?

Suppose the lift is a CSS code, the base schedule commutes, and the pulled-back schedule fails.  Then
some pair of base checks has two different nonempty holonomy fibres, so it has at least four paths.
-/

namespace QldpcHolonomy

open FinGrp

section
variable {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q]
variable {G : Type} [FinGrp G] [DecidableEq G]

theorem fibreX_le (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (x z : C) (k : G) :
    T.fibreX v τ x z k ≤ T.fibre v x z k :=
  sum_le fun _ _ => sum_le fun _ _ => (show ∀ a b : Bool, ind (a && b) ≤ ind a by decide) _ _

theorem two_le_of_even_pos {n : Nat} (h : n % 2 = 0) (hp : 0 < n) : 2 ≤ n := by
  match n, h, hp with
  | 0, _, hp => exact absurd hp (Nat.lt_irrefl 0)
  | 1, h, _ => exact absurd h (by decide)
  | n + 2, _, _ => exact Nat.le_add_left 2 n

theorem pos_of_odd {n : Nat} (h : n % 2 = 1) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; exact absurd h (by decide)

/-- **The obstruction lives on two fibres.**  If the lift is orthogonal, the base schedule commutes and
the fibre of holonomy `k` is odd, then a second fibre is odd too, and both have at least two paths. -/
theorem obstruction_two_fibres (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (ho : (T.lift v).Orth)
    (hc : T.Commutes τ) {x z : C} {k : G} (hbad : T.fibreX v τ x z k % 2 = 1) :
    ∃ k', k' ≠ k ∧ T.fibreX v τ x z k' % 2 = 1 ∧ 2 ≤ T.fibre v x z k ∧ 2 ≤ T.fibre v x z k' := by
  have hs := hc x z
  rw [T.xFirst_split v] at hs
  obtain ⟨k', _, hne, hk'⟩ := exists_other_odd FinGrp.nodup (FinGrp.complete k) hbad hs
  have ho := (lift_orth_iff T v).mp ho x z
  exact ⟨k', hne, hk',
    two_le_of_even_pos (ho k) (Nat.lt_of_lt_of_le (pos_of_odd hbad) (fibreX_le ..)),
    two_le_of_even_pos (ho k') (Nat.lt_of_lt_of_le (pos_of_odd hk') (fibreX_le ..))⟩

/-- An obstruction needs a pair of checks joined by at least four paths. -/
theorem obstruction_four_paths (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (ho : (T.lift v).Orth)
    (hc : T.Commutes τ) {x z : C} {k : G} (hbad : T.fibreX v τ x z k % 2 = 1) : 4 ≤ T.overlap x z := by
  obtain ⟨k', hne, _, h1, h2⟩ := obstruction_two_fibres T v τ ho hc hbad
  rw [T.overlap_split v]
  exact Nat.le_trans (Nat.add_le_add h1 h2)
    (two_le_sum (FinGrp.complete k) (FinGrp.complete k') (fun h => hne h.symm) _)

/-- If every two base checks share at most three qubits (so at most two, by orthogonality), every
commuting base schedule lifts to every orthogonal lift, over every finite group. -/
theorem commutes_lift_of_small_overlap (T : Tanner E C Q) (v : E → G) (τ : E → Nat)
    (ho : (T.lift v).Orth) (hc : T.Commutes τ) (hs : ∀ x z, T.overlap x z ≤ 3) :
    (T.lift v).Commutes (pull G τ) := by
  rw [lift_commutes_iff]
  intro x z k
  rcases mod_two_cases (T.fibreX v τ x z k) with h | h
  · exact h
  · exact absurd (Nat.le_trans (obstruction_four_paths T v τ ho hc h) (hs x z)) (by decide)

/-! ## Counting edges and rounds -/

theorem overlap_le_mul (T : Tanner E C Q) (x z : C) :
    T.overlap x z ≤ T.checkDeg true x * T.checkDeg false z := by
  unfold Tanner.overlap Tanner.count Tanner.checkDeg
  rw [← sum_mul]
  refine sum_le fun e _ => ?_
  rw [← mul_sum]
  refine sum_le fun f _ => ?_
  rw [← ind_and]
  cases hp : T.path x z e f with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨h1, h2, h3, h4, _⟩ := T.path_iff.mp hp
    rw [h1, h2, h3, h4, decide_eq_true rfl, decide_eq_true rfl, decide_eq_true rfl, decide_eq_true rfl]
    exact Nat.le_refl _

/-- Over a base without parallel edges, each path from `x` to `z` uses its own X edge. -/
theorem overlap_le_deg_x (T : Tanner E C Q) (hs : T.Simple) (x z : C) :
    T.overlap x z ≤ T.checkDeg true x := by
  refine sum_le fun e _ => ?_
  by_cases he : T.kind e = true ∧ T.chk e = x
  · rw [he.1, he.2, decide_eq_true rfl, decide_eq_true rfl]
    refine sum_ind_le_one T.nodup _ fun f f' _ _ h1 h2 => ?_
    obtain ⟨_, a2, _, a4, a5⟩ := T.path_iff.mp h1
    obtain ⟨_, b2, _, b4, b5⟩ := T.path_iff.mp h2
    exact hs f f' ⟨a2.trans b2.symm, a4.trans b4.symm⟩ (a5.symm.trans b5)
  · refine Nat.le_trans (Nat.le_of_eq (sum_eq_zero fun f _ => ind_false fun h => he ?_)) (Nat.zero_le _)
    exact ⟨(T.path_iff.mp h).1, (T.path_iff.mp h).2.2.1⟩

theorem overlap_le_deg_z (T : Tanner E C Q) (hs : T.Simple) (x z : C) :
    T.overlap x z ≤ T.checkDeg false z := by
  unfold Tanner.overlap Tanner.count
  rw [sum_comm]
  refine sum_le fun f _ => ?_
  by_cases he : T.kind f = false ∧ T.chk f = z
  · rw [he.1, he.2, decide_eq_true rfl, decide_eq_true rfl]
    refine sum_ind_le_one T.nodup _ fun e e' _ _ h1 h2 => ?_
    obtain ⟨a1, _, a3, _, a5⟩ := T.path_iff.mp h1
    obtain ⟨b1, _, b3, _, b5⟩ := T.path_iff.mp h2
    exact hs e e' ⟨a1.trans b1.symm, a3.trans b3.symm⟩ (a5.trans b5.symm)
  · refine Nat.le_trans (Nat.le_of_eq (sum_eq_zero fun f _ => ind_false fun h => he ?_)) (Nat.zero_le _)
    exact ⟨(T.path_iff.mp h).2.1, (T.path_iff.mp h).2.2.2.1⟩

theorem deg_add_le (T : Tanner E C Q) (x z : C) :
    T.checkDeg true x + T.checkDeg false z ≤ T.elems.length := by
  unfold Tanner.checkDeg
  rw [← sum_add]
  refine Nat.le_trans (sum_le (g := fun _ => 1) fun e _ => ?_)
    (Nat.le_of_eq ((sum_const _ 1).trans (Nat.mul_one _)))
  cases T.kind e with
  | true => show ind (true && _) + ind (false && _) ≤ 1; rw [Bool.true_and]; exact ind_le_one _
  | false => show ind (false && _) + ind (true && _) ≤ 1; rw [Bool.true_and, Nat.add_comm]; exact ind_le_one _

/-- A collision-free schedule needs at least as many rounds as a check has gates. -/
theorem checkDeg_le_depth (T : Tanner E C Q) {τ : E → Nat} (hp : T.Proper τ) {D : Nat} (hD : Depth τ D)
    (k : Bool) (c : C) : T.checkDeg k c ≤ D := by
  refine count_le T.nodup _ τ D (fun e _ _ => hD e) fun e f _ _ h1 h2 ht => ?_
  rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at h1 h2
  by_cases hne : e = f
  · exact hne
  · exact absurd ht (hp e f hne (Or.inl ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩))

theorem four_le_add {a b : Nat} (h : 4 ≤ a * b) : 4 ≤ a + b := by
  match a, b with
  | 0, b => rw [Nat.zero_mul] at h; exact absurd h (by decide)
  | 1, b => rw [Nat.one_mul] at h; exact Nat.le_trans h (Nat.le_add_left _ _)
  | 2, 0 => exact absurd h (by decide)
  | 2, 1 => exact absurd h (by decide)
  | 2, b + 2 => lin []
  | 3, 0 => exact absurd h (by decide)
  | 3, b + 1 => lin []
  | a + 4, b => lin []

/-- **Lower bounds for every obstruction, parallel edges allowed.**  The base has at least four edges
and the group is not trivial. -/
theorem obstruction_min_general (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (ho : (T.lift v).Orth)
    (hc : T.Commutes τ) {x z : C} {k : G} (hbad : T.fibreX v τ x z k % 2 = 1) :
    4 ≤ T.elems.length ∧ 2 ≤ (FinGrp.elems (G := G)).length := by
  refine ⟨Nat.le_trans (four_le_add (Nat.le_trans (obstruction_four_paths T v τ ho hc hbad)
    (overlap_le_mul T x z))) (deg_add_le T x z), ?_⟩
  obtain ⟨k', hne, _⟩ := obstruction_two_fibres T v τ ho hc hbad
  have h := two_le_sum (FinGrp.complete k) (FinGrp.complete k') (fun h => hne h.symm) (fun _ => 1)
  rwa [sum_const, Nat.mul_one] at h

/-- **Lower bounds for every obstruction over a base without parallel edges.**  Some X-check and some
Z-check share at least four data qubits, the base has at least eight edges, every collision-free
schedule has depth at least four, and the group is not trivial. -/
theorem obstruction_min_simple (T : Tanner E C Q) (hs : T.Simple) (v : E → G) (τ : E → Nat)
    (ho : (T.lift v).Orth) (hc : T.Commutes τ) {x z : C} {k : G} (hbad : T.fibreX v τ x z k % 2 = 1) :
    4 ≤ T.overlap x z ∧ 8 ≤ T.elems.length ∧ (∀ σ D, T.Proper σ → Depth σ D → 4 ≤ D) ∧
      2 ≤ (FinGrp.elems (G := G)).length := by
  have h4 := obstruction_four_paths T v τ ho hc hbad
  have hx := Nat.le_trans h4 (overlap_le_deg_x T hs x z)
  have hz := Nat.le_trans h4 (overlap_le_deg_z T hs x z)
  exact ⟨h4, Nat.le_trans (Nat.add_le_add hx hz) (deg_add_le T x z),
    fun σ D hp hD => Nat.le_trans hx (checkDeg_le_depth T hp hD true x),
    (obstruction_min_general T v τ ho hc hbad).2⟩

end

end QldpcHolonomy
