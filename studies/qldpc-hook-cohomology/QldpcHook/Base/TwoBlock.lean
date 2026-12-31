import QldpcHook.Base.Local

/-!
# Theorem C: two-block group-algebra codes

For `a₁, …, aₘ` and `b₁, …, bₙ` in a finite group `G`, the two-block code has data qubits `L_g, R_g`
and checks `X_g, Z_g`.  `X_g` acts on `L_{a_s g}` and `R_{g b_t}`; `Z_h` acts on `L_{h b_t⁻¹}` and
`R_{a_s⁻¹ h}`.  Bivariate bicycle codes are the case where `G` is a product of two cyclic groups.  A
label schedule gives a round to each of the `2(m+n)` edge labels and is used on every group element.
-/

namespace QldpcHolonomy

open FinGrp

/-- Edge labels: X or Z gates on the left or right block. -/
inductive Lab (m n : Nat) : Type
  | xl (s : Fin m)
  | xr (t : Fin n)
  | zl (t : Fin n)
  | zr (s : Fin m)
  deriving DecidableEq

section
variable {m n : Nat}

/-- All edge labels. -/
def labs (m n : Nat) : List (Lab m n) :=
  (fins m).map .xl ++ ((fins n).map .xr ++ ((fins n).map .zl ++ (fins m).map .zr))

theorem mem_labs (e : Lab m n) : e ∈ labs m n := by
  unfold labs
  rw [List.mem_append, List.mem_append, List.mem_append]
  cases e with
  | xl s => exact Or.inl (List.mem_map.mpr ⟨s, mem_fins s, rfl⟩)
  | xr t => exact Or.inr (Or.inl (List.mem_map.mpr ⟨t, mem_fins t, rfl⟩))
  | zl t => exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨t, mem_fins t, rfl⟩)))
  | zr s => exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨s, mem_fins s, rfl⟩)))

theorem nodup_labs (m n : Nat) : (labs m n).Nodup := by
  unfold labs
  refine nodup_append (nodup_map (nodup_fins m) fun _ _ e => Lab.xl.inj e)
    (nodup_append (nodup_map (nodup_fins n) fun _ _ e => Lab.xr.inj e)
      (nodup_append (nodup_map (nodup_fins n) fun _ _ e => Lab.zl.inj e)
        (nodup_map (nodup_fins m) fun _ _ e => Lab.zr.inj e) ?_) ?_) ?_
  all_goals
    intro e h1 h2
    simp only [List.mem_append, List.mem_map] at h1 h2
    obtain ⟨i, _, rfl⟩ := h1
  · obtain ⟨j, _, h⟩ := h2; cases h
  · rcases h2 with ⟨j, _, h⟩ | ⟨j, _, h⟩ <;> cases h
  · rcases h2 with ⟨j, _, h⟩ | ⟨j, _, h⟩ | ⟨j, _, h⟩ <;> cases h

theorem sum_labs (f : Lab m n → Nat) : sum (labs m n) f =
    sum (fins m) (fun s => f (.xl s)) + (sum (fins n) (fun t => f (.xr t)) +
      (sum (fins n) (fun t => f (.zl t)) + sum (fins m) (fun s => f (.zr s)))) := by
  unfold labs
  rw [sum_append, sum_append, sum_append, sum_map, sum_map, sum_map, sum_map]

variable {G : Type} [FinGrp G] [DecidableEq G]

/-- The Tanner graph of the two-block code of `a` and `b`.  The edge `(e, g)` is the gate with label
`e` at the check numbered `g`. -/
def twoBlock (a : Fin m → G) (b : Fin n → G) : Tanner (Lab m n × G) G (Bool × G) where
  kind := fun p => match p.1 with
    | .xl _ => true
    | .xr _ => true
    | .zl _ => false
    | .zr _ => false
  chk := fun p => p.2
  qub := fun p => match p.1 with
    | .xl s => (true, a s * p.2)
    | .xr t => (false, p.2 * b t)
    | .zl t => (true, p.2 * (b t)⁻¹ᵍ)
    | .zr s => (false, (a s)⁻¹ᵍ * p.2)
  elems := pairs (labs m n) FinGrp.elems
  nodup := nodup_pairs (nodup_labs m n) FinGrp.nodup
  complete := fun _ => mem_pairs.mpr ⟨mem_labs _, FinGrp.complete _⟩

/-- The pairs of gates that two checks `X_g, Z_h` share: one on the left block and one on the right
block for every factorisation `h = a_s g b_t`. -/
theorem twoBlock_count (a : Fin m → G) (b : Fin n → G) (R : Lab m n → Lab m n → Bool) (g h : G) :
    ((twoBlock a b).count fun p q => (twoBlock a b).path g h p q && R p.1 q.1) =
      sum (fins m) (fun s => sum (fins n) fun t =>
        ind (decide (a s * g * b t = h) && R (.xl s) (.zl t)) +
        ind (decide (a s * g * b t = h) && R (.xr t) (.zr s))) := by
  have inner : ∀ p : Lab m n × G, (sum (pairs (labs m n) FinGrp.elems) fun q =>
      ind ((twoBlock a b).path g h p q && R p.1 q.1)) =
      sum (labs m n) fun e => ind ((twoBlock a b).path g h p (e, h) && R p.1 e) := by
    intro p
    rw [sum_pairs]
    refine sum_ext fun e => ?_
    rw [sum_single FinGrp.nodup (FinGrp.complete h)]
    intro k _ hk
    exact ind_false fun hp => hk (Tanner.path_iff _ |>.mp (Bool.and_eq_true_iff.mp hp).1).2.2.2.1
  unfold Tanner.count
  show sum (pairs (labs m n) FinGrp.elems) (fun p => sum (pairs (labs m n) FinGrp.elems) _) = _
  rw [sum_ext inner, sum_pairs]
  have outer : ∀ e : Lab m n, (sum FinGrp.elems fun k =>
      sum (labs m n) fun f => ind ((twoBlock a b).path g h (e, k) (f, h) && R e f)) =
      sum (labs m n) fun f => ind ((twoBlock a b).path g h (e, g) (f, h) && R e f) := by
    intro e
    rw [sum_single FinGrp.nodup (FinGrp.complete g)]
    intro k _ hk
    exact sum_eq_zero fun f _ => ind_false fun hp =>
      hk (Tanner.path_iff _ |>.mp (Bool.and_eq_true_iff.mp hp).1).2.2.1
  rw [sum_ext outer, sum_labs]
  have z1 : ∀ (e : Lab m n) (f : Lab m n), (twoBlock a b).kind (e, g) = false →
      ind ((twoBlock a b).path g h (e, g) (f, h) && R e f) = 0 := fun e f hk =>
    ind_false fun hp => by
      have := (Tanner.path_iff _ |>.mp (Bool.and_eq_true_iff.mp hp).1).1
      rw [hk] at this; exact absurd this (by decide)
  have z2 : ∀ (e : Lab m n) (f : Lab m n), (twoBlock a b).kind (f, h) = true →
      ind ((twoBlock a b).path g h (e, g) (f, h) && R e f) = 0 := fun e f hk =>
    ind_false fun hp => by
      have := (Tanner.path_iff _ |>.mp (Bool.and_eq_true_iff.mp hp).1).2.1
      rw [hk] at this; exact absurd this (by decide)
  have z3 : ∀ (e : Lab m n) (f : Lab m n),
      ((twoBlock a b).qub (e, g)).1 ≠ ((twoBlock a b).qub (f, h)).1 →
      ind ((twoBlock a b).path g h (e, g) (f, h) && R e f) = 0 := fun e f hk =>
    ind_false fun hp => hk (congrArg Prod.fst
      (Tanner.path_iff _ |>.mp (Bool.and_eq_true_iff.mp hp).1).2.2.2.2)
  have r3 : (sum (fins n) fun t => sum (labs m n) fun f =>
      ind ((twoBlock a b).path g h (.zl t, g) (f, h) && R (.zl t) f)) = 0 :=
    sum_eq_zero fun t _ => sum_eq_zero fun f _ => z1 (.zl t) f rfl
  have r4 : (sum (fins m) fun s => sum (labs m n) fun f =>
      ind ((twoBlock a b).path g h (.zr s, g) (f, h) && R (.zr s) f)) = 0 :=
    sum_eq_zero fun s _ => sum_eq_zero fun f _ => z1 (.zr s) f rfl
  rw [r3, r4, Nat.add_zero]
  have l1 : ∀ s : Fin m, (sum (labs m n) fun f =>
      ind ((twoBlock a b).path g h (.xl s, g) (f, h) && R (.xl s) f)) =
      sum (fins n) fun t => ind (decide (a s * g * b t = h) && R (.xl s) (.zl t)) := by
    intro s
    rw [sum_labs, sum_eq_zero fun i _ => z2 (.xl s) (.xl i) rfl,
      sum_eq_zero fun i _ => z2 (.xl s) (.xr i) rfl,
      sum_eq_zero fun i _ => z3 (.xl s) (.zr i) (show true ≠ false by decide),
      Nat.zero_add, Nat.zero_add, Nat.add_zero]
    refine sum_ext fun t => ind_congr ?_
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Tanner.path_iff, decide_eq_true_iff]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ⟨rfl, rfl, rfl, rfl, ?_⟩⟩
    · exact eq_mul_inv_iff.mp (Prod.mk.inj h.2.2.2.2).2
    · exact Prod.ext rfl (eq_mul_inv_iff.mpr h)
  have l2 : ∀ t : Fin n, (sum (labs m n) fun f =>
      ind ((twoBlock a b).path g h (.xr t, g) (f, h) && R (.xr t) f)) =
      sum (fins m) fun s => ind (decide (a s * g * b t = h) && R (.xr t) (.zr s)) := by
    intro t
    rw [sum_labs, sum_eq_zero fun i _ => z2 (.xr t) (.xl i) rfl,
      sum_eq_zero fun i _ => z2 (.xr t) (.xr i) rfl,
      sum_eq_zero fun i _ => z3 (.xr t) (.zl i) (show false ≠ true by decide),
      Nat.zero_add, Nat.zero_add, Nat.zero_add]
    refine sum_ext fun s => ind_congr ?_
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Tanner.path_iff, decide_eq_true_iff]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ⟨rfl, rfl, rfl, rfl, ?_⟩⟩
    · rw [assoc]; exact eq_inv_mul_iff.mp (Prod.mk.inj h.2.2.2.2).2
    · exact Prod.ext rfl (eq_inv_mul_iff.mpr ((assoc _ _ _).symm.trans h))
  rw [sum_ext l1, sum_ext l2, sum_comm (fins n) (fins m), ← sum_add]
  exact sum_ext fun s => (sum_add _ _ _).symm

/-- Every two-block code over every finite group is a CSS code. -/
theorem twoBlock_orth (a : Fin m → G) (b : Fin n → G) : (twoBlock a b).Orth := by
  intro g h
  have e := twoBlock_count a b (fun _ _ => true) g h
  simp only [Bool.and_true] at e
  unfold Tanner.overlap
  rw [e]
  refine sum_even fun s _ => sum_even fun t _ => ?_
  exact (show ∀ c : Bool, (ind c + ind c) % 2 = 0 by decide) _

/-- **The pairing condition.**  For all `s, t`, the X gate `a_s` precedes the Z gate `b_t` on the left
block exactly when the X gate `b_t` precedes the Z gate `a_s` on the right block.  The condition does
not mention the group. -/
def Paired (τ : Lab m n → Nat) : Prop := ∀ s t, τ (.xl s) < τ (.zl t) ↔ τ (.xr t) < τ (.zr s)

theorem twoBlock_xFirst (a : Fin m → G) (b : Fin n → G) (τ : Lab m n → Nat) (g h : G) :
    (twoBlock a b).xFirst (pull G τ) g h = sum (fins m) (fun s => sum (fins n) fun t =>
      ind (decide (a s * g * b t = h) && decide (τ (.xl s) < τ (.zl t))) +
      ind (decide (a s * g * b t = h) && decide (τ (.xr t) < τ (.zr s)))) :=
  twoBlock_count a b (fun e f => decide (τ e < τ f)) g h

/-- A paired label schedule commutes for every finite group and every choice of `a` and `b`. -/
theorem paired_commutes {τ : Lab m n → Nat} (hp : Paired τ) (a : Fin m → G) (b : Fin n → G) :
    (twoBlock a b).Commutes (pull G τ) := by
  intro g h
  rw [twoBlock_xFirst]
  refine sum_even fun s _ => sum_even fun t _ => ?_
  rw [show decide (τ (.xl s) < τ (.zl t)) = decide (τ (.xr t) < τ (.zr s)) from decide_eq_decide.mpr (hp s t)]
  exact (show ∀ c : Bool, (ind c + ind c) % 2 = 0 by decide) _

end

/-! ## One cyclic group tests them all -/

/-- Test exponents in the cyclic group of order `m·n`: `a_s = s` and `b_t = m·t`. -/
def testA (N m : Nat) (s : Fin m) : Cyc N := .of N s.val
def testB (N m n : Nat) (t : Fin n) : Cyc N := .of N (m * t.val)

theorem mixed_radix {m s s' t t' : Nat} (hs : s < m) (hs' : s' < m) (h : s + m * t = s' + m * t') :
    s = s' ∧ t = t' := by
  have h1 := congrArg (· % m) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hs) (Nat.add_left_cancel h)⟩

theorem mixed_lt {m n s t : Nat} (hs : s < m) (ht : t < n) : s + m * t < m * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right hs _) (by
    rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left m ht)

/-- **Necessity.**  If a label schedule commutes on the single test code over the cyclic group of
order `m·n`, then it is paired. -/
theorem paired_of_test {m n N : Nat} (hN : m * n ≤ N + 1) {τ : Lab m n → Nat}
    (hc : (twoBlock (testA N m) (testB N m n)).Commutes (pull (Cyc N) τ)) : Paired τ := by
  intro s t
  have h := hc (.of N 0) (.of N (s.val + m * t.val))
  rw [twoBlock_xFirst] at h
  have key : ∀ (i : Fin m) (j : Fin n),
      testA N m i * .of N 0 * testB N m n j = .of N (s.val + m * t.val) ↔ i = s ∧ j = t := by
    intro i j
    unfold testA testB
    rw [Cyc.mul_of, Cyc.mul_of, Nat.add_zero]
    constructor
    · intro h
      have h := mixed_radix i.isLt s.isLt (Cyc.of_inj
        (Nat.lt_of_lt_of_le (mixed_lt i.isLt j.isLt) hN) (Nat.lt_of_lt_of_le (mixed_lt s.isLt t.isLt) hN) h)
      exact ⟨Fin.ext h.1, Fin.ext h.2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [sum_single (nodup_fins m) (mem_fins s), sum_single (nodup_fins n) (mem_fins t),
    decide_eq_true ((key s t).mpr ⟨rfl, rfl⟩), Bool.true_and, Bool.true_and] at h
  · have h2 : ∀ p q : Bool, (ind p + ind q) % 2 = 0 → p = q := by decide
    exact decide_eq_decide.mp (h2 _ _ h)
  · intro j _ hj
    rw [decide_eq_false fun h => hj ((key _ _).mp h).2]; rfl
  · intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    rw [decide_eq_false fun h => hi ((key _ _).mp h).1]; rfl

/-- **Theorem C.**  For a label schedule of two-block codes with `m` and `n` terms, these are
equivalent: it is paired; it commutes for every finite group and all choices of the group elements; it
commutes on the one test code over the cyclic group of order `m·n`. -/
theorem universal_iff_paired {m n N : Nat} (hN : N + 1 = m * n) (τ : Lab m n → Nat) :
    (Paired τ ↔ ∀ (G : Type) [FinGrp G] [DecidableEq G] (a : Fin m → G) (b : Fin n → G),
      (twoBlock a b).Commutes (pull G τ)) ∧
    (Paired τ ↔ (twoBlock (testA N m) (testB N m n)).Commutes (pull (Cyc N) τ)) :=
  ⟨⟨fun h _ _ _ a b => paired_commutes h a b, fun h => paired_of_test (Nat.le_of_eq hN.symm) (h _ _ _)⟩,
    ⟨fun h => paired_commutes h _ _, paired_of_test (Nat.le_of_eq hN.symm)⟩⟩

/-- A schedule that is not paired fails on every group of order at least `m·n` that is cyclic. -/
theorem not_paired_fails {m n N : Nat} (hN : m * n ≤ N + 1) {τ : Lab m n → Nat} (h : ¬ Paired τ) :
    ¬ (twoBlock (testA N m) (testB N m n)).Commutes (pull (Cyc N) τ) := fun hc => h (paired_of_test hN hc)

end QldpcHolonomy
