import AbelianWalsh.Index

/-
Safety of the union of two complementary subspaces and of its complement.
-/

namespace AbelianWalsh

/-! ## Fibre sums of a transposed map -/

/-- The sum of `d` over the fibre of `r` above `u`. -/
def fib {k : Nat} (r : V k → V k) (d : V k → Int) (u : V k) : Int :=
  isum (fun x => if r x = u then d x else 0)

theorem walsh_fib {k : Nat} {R : V k → V k} (hR : ∀ x y, R (x + y) = R x + R y) (d : V k → Int)
    (t : V k) : walsh t (fib (adj R) d) = walsh (R t) d := by
  unfold walsh fib
  rw [isum_congr (fun u => (isum_mul_left (chi t u) _).symm), isum_swap]
  refine isum_congr (fun x => ?_)
  have h : ∀ u, chi t u * (if adj R x = u then d x else 0) =
      if u = adj R x then chi t u * d x else 0 := by
    intro u
    by_cases e : u = adj R x
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e), Int.mul_zero]
  rw [isum_congr h, isum_single (adj R x) (fun u => chi t u * d x), chi_comm, chi_adj hR, chi_comm]

theorem fib_eq_zero {k : Nat} {R : V k → V k} (hR : ∀ x y, R (x + y) = R x + R y) {d : V k → Int}
    (h : ∀ t, walsh (R t) d = 0) (u : V k) : fib (adj R) d u = 0 :=
  eq_zero_of_walsh (fun t => by rw [walsh_fib hR]; exact h t) u

theorem walsh_of_fib {k : Nat} {R : V k → V k} (hR : ∀ x y, R (x + y) = R x + R y) {d : V k → Int}
    (h : ∀ u, fib (adj R) d u = 0) {t : V k} (ht : R t = t) : walsh t d = 0 := by
  rw [← ht, ← walsh_fib hR]
  exact isum_eq_zero (fun u => by rw [h u, Int.mul_zero])

theorem walsh_periodic {k : Nat} {t w : V k} (hw : dot t w = true) {f : V k → Int}
    (hf : ∀ x, f (x + w) = f x) : walsh t f = 0 := by
  have h1 : isum (fun x => chi t (x + w) * f (x + w)) = walsh t f :=
    isum_translate (fun x => chi t x * f x) w
  have h2 : ∀ x, chi t (x + w) * f (x + w) = (-1) * (chi t x * f x) := by
    intro x
    rw [chi_add_right, hf, show chi t w = -1 by unfold chi; rw [hw]; rfl, Int.mul_comm (chi t x),
      Int.mul_assoc]
  rw [isum_congr h2, isum_mul_left] at h1
  unfold walsh at h1 ⊢
  omega

/-! ## The two projections -/

/-- The component in `A` of the decomposition along `B`. -/
def part {k : Nat} (A B : Subset k) (x : V k) : V k := find (fun a => A a && B (x + a))

theorem part_spec {k : Nat} {A B : Subset k} (h : Complementary A B) (x : V k) :
    A (part A B x) = true ∧ B (x + part A B x) = true := by
  have he : ∃ a, (A a && B (x + a)) = true := by
    obtain ⟨a, b, ha, hb, e⟩ := h.span x
    refine ⟨a, ?_⟩
    rw [ha, e, AbelianWalsh.add_comm a b, add_right_cancel', hb]; rfl
  have := find_spec (p := fun a => A a && B (x + a)) he
  rw [Bool.and_eq_true] at this
  exact this

theorem part_unique {k : Nat} {A B : Subset k} (h : Complementary A B) {x a : V k}
    (ha : A a = true) (hb : B (x + a) = true) : part A B x = a := by
  have hs := part_spec h x
  have h1 := h.left.add _ _ hs.1 ha
  have h2 := h.right.add _ _ hs.2 hb
  have e : x + part A B x + (x + a) = part A B x + a := by
    rw [AbelianWalsh.add_assoc, add_left_comm (part A B x), add_cancel]
  rw [e] at h2
  exact add_eq_zero.1 (h.disj _ h1 h2)

theorem part_add {k : Nat} {A B : Subset k} (h : Complementary A B) (x y : V k) :
    part A B (x + y) = part A B x + part A B y := by
  have hx := part_spec h x
  have hy := part_spec h y
  refine part_unique h (h.left.add _ _ hx.1 hy.1) ?_
  have e : x + y + (part A B x + part A B y) = x + part A B x + (y + part A B y) := by
    simp only [AbelianWalsh.add_assoc]
    rw [add_left_comm y (part A B x)]
  rw [e]
  exact h.right.add _ _ hx.2 hy.2

theorem part_fix {k : Nat} {A B : Subset k} (h : Complementary A B) {x : V k} :
    part A B x = x ↔ A x = true := by
  constructor
  · intro e; rw [← e]; exact (part_spec h x).1
  · intro ha
    exact part_unique h ha (by rw [AbelianWalsh.add_self]; exact h.right.zero)

/-- The data of a complementary pair: the projections `P` onto `A` and `Q` onto `B`. -/
structure Split {k : Nat} (A B : Subset k) (P Q : V k → V k) : Prop where
  addP : ∀ x y, P (x + y) = P x + P y
  addQ : ∀ x y, Q (x + y) = Q x + Q y
  sum : ∀ x, Q x = x + P x
  idem : ∀ x, P (P x) = P x
  memA : ∀ x, A (P x) = true
  memB : ∀ x, B (Q x) = true
  fixA : ∀ x, A x = true → P x = x
  fixB : ∀ x, B x = true → Q x = x

theorem exists_split {k : Nat} {A B : Subset k} (h : Complementary A B) :
    Split A B (part A B) (fun x => x + part A B x) := by
  refine ⟨part_add h, fun x y => ?_, fun _ => rfl, fun x => ?_, fun x => (part_spec h x).1,
    fun x => (part_spec h x).2, fun x hx => (part_fix h).2 hx, fun x hx => ?_⟩
  · show x + y + part A B (x + y) = x + part A B x + (y + part A B y)
    rw [part_add h]
    simp only [AbelianWalsh.add_assoc]
    rw [add_left_comm y (part A B x)]
  · exact (part_fix h).2 (part_spec h x).1
  · have e : part A B x = 0 :=
      part_unique h h.left.zero (by rw [AbelianWalsh.add_zero]; exact hx)
    show x + part A B x = x
    rw [e, AbelianWalsh.add_zero]

section
variable {k : Nat} {A B : Subset k} {P Q : V k → V k}

theorem Split.q_eq (h : Split A B P Q) (x : V k) : adj Q x = x + adj P x :=
  dot_ext (fun t => by
    rw [adj_spec h.addQ, h.sum, dot_add_right, dot_add_left, adj_spec h.addP])

theorem Split.decomp (h : Split A B P Q) (x : V k) : adj P x + adj Q x = x := by
  rw [h.q_eq, AbelianWalsh.add_comm x, add_cancel]

theorem Split.p_p (h : Split A B P Q) (x : V k) : adj P (adj P x) = adj P x :=
  dot_ext (fun t => by rw [adj_spec h.addP, adj_spec h.addP, adj_spec h.addP, h.idem])

theorem Split.p_q (h : Split A B P Q) (x : V k) : adj P (adj Q x) = 0 := by
  rw [h.q_eq, adj_add h.addP, h.p_p, AbelianWalsh.add_self]

theorem Split.q_p (h : Split A B P Q) (x : V k) : adj Q (adj P x) = 0 := by
  rw [h.q_eq, h.p_p, AbelianWalsh.add_self]

theorem Split.qQ (h : Split A B P Q) (t : V k) : Q (Q t) = Q t := h.fixB _ (h.memB t)

theorem Split.QA (h : Split A B P Q) {t : V k} (ht : P t = t) : Q t = 0 := by
  rw [h.sum, ht, AbelianWalsh.add_self]

theorem Split.PB (h : Split A B P Q) {t : V k} (ht : Q t = t) : P t = 0 := by
  rw [h.sum] at ht
  exact add_left_eq_self.1 ht

/-! ## The union -/

theorem sum_cells (q : V k → V k) (p : V k → Nat) (i : Nat) (f : V k → Int) :
    sumN (2 ^ k) (fun j => isum (fun x => if p x = i ∧ toNat (q x) = j then f x else 0)) =
      isum (fun x => if p x = i then f x else 0) := by
  rw [sumN_isum]
  refine isum_congr (fun x => ?_)
  rw [sumN_single (toNat_lt (q x)) (fun j _ hj => ite_eq_right (fun e => hj e.2.symm))]
  by_cases e : p x = i
  · rw [ite_eq_left e, ite_eq_left ⟨e, rfl⟩]
  · rw [ite_eq_right e, ite_eq_right (fun h => e h.1)]

theorem sum_fib (p q : V k → V k) {i : Nat} (hi : i < 2 ^ k) (f : V k → Int) :
    sumN (2 ^ k) (fun j => isum (fun x => if toNat (p x) = i ∧ toNat (q x) = j then f x else 0)) =
      fib p f (vec k i) := by
  rw [sum_cells q (fun x => toNat (p x))]
  refine isum_congr (fun x => ?_)
  by_cases e : p x = vec k i
  · rw [ite_eq_left e, ite_eq_left (by rw [e, toNat_vec hi])]
  · rw [ite_eq_right e, ite_eq_right (fun h => e (by rw [← h, vec_toNat]))]

theorem Split.safe_union (h : Split A B P Q) : Safe k (union A B) := by
  rw [safe_iff_zero]
  intro q hq d hd
  -- the cell of a point in the grid
  let cell : (V k → Int) → Nat → Nat → Int := fun f i j =>
    isum (fun x => if toNat (adj P x) = i ∧ toNat (adj Q x) = j then f x else 0)
  have uniq : ∀ x y : V k, (toNat (adj P y) = toNat (adj P x) ∧ toNat (adj Q y) = toNat (adj Q x))
      ↔ y = x := by
    intro x y
    constructor
    · intro e
      rw [← h.decomp y, toNat_inj e.1, toNat_inj e.2, h.decomp]
    · intro e; rw [e]; exact ⟨rfl, rfl⟩
  have at_point : ∀ (f : V k → Int) x, cell f (toNat (adj P x)) (toNat (adj Q x)) = f x := by
    intro f x
    refine Eq.trans (isum_congr (fun y => ?_)) (isum_single x f)
    by_cases e : y = x
    · rw [ite_eq_left e, ite_eq_left ((uniq x y).2 e)]
    · rw [ite_eq_right e, ite_eq_right (fun c => e ((uniq x y).1 c))]
  have hA : ∀ t, walsh (P t) d = 0 := fun t =>
    hd _ (show (A (P t) || B (P t)) = true by rw [h.memA]; rfl)
  have hB : ∀ t, walsh (Q t) d = 0 := fun t =>
    hd _ (show (A (Q t) || B (Q t)) = true by rw [h.memB, Bool.or_true])
  have zs : ZeroSums (2 ^ k) (2 ^ k) (cell d) := by
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [sum_fib (adj P) (adj Q) hi]
      exact fib_eq_zero h.addP hA _
    · have e : ∀ i, cell d i j =
          isum (fun x => if toNat (adj Q x) = j ∧ toNat (adj P x) = i then d x else 0) := by
        intro i
        refine isum_congr (fun x => ?_)
        by_cases c : toNat (adj P x) = i ∧ toNat (adj Q x) = j
        · rw [ite_eq_left c, ite_eq_left (And.symm c)]
        · rw [ite_eq_right c, ite_eq_right (fun c' => c (And.symm c'))]
      rw [sumN_congr (fun i _ => e i), sum_fib (adj Q) (adj P) hj]
      exact fib_eq_zero h.addQ hB _
  obtain ⟨Z, hZ, hb⟩ := transport_round hq _ _ (Nat.le_refl _) zs
  let z : V k → Int := fun x => Z (toNat (adj P x)) (toNat (adj Q x))
  have box : InBox q d z := by
    intro x
    have := hb _ _ (toNat_lt (adj P x)) (toNat_lt (adj Q x))
    rw [at_point] at this
    exact this
  have hcell : ∀ i j, i < 2 ^ k → j < 2 ^ k → Z i j = cell z i j := by
    intro i j hi hj
    by_cases c : ∃ x : V k, toNat (adj P x) = i ∧ toNat (adj Q x) = j
    · obtain ⟨x, e1, e2⟩ := c
      rw [← e1, ← e2, at_point]
    · have c0 : ∀ f : V k → Int, cell f i j = 0 := fun f =>
        isum_eq_zero (fun x => ite_eq_right (fun e => c ⟨x, e⟩))
      have := hb i j hi hj
      rw [c0] at this
      rw [c0]
      exact box_zero hq (by have := this.1; omega) (by have := this.2; omega)
  have fP : ∀ u, fib (adj P) z u = 0 := by
    intro u
    have hu := toNat_lt u
    have e := sum_fib (adj P) (adj Q) hu z
    rw [vec_toNat] at e
    rw [← e]
    refine Eq.trans ?_ (hZ.1 _ hu)
    exact sumN_congr (fun j hj => (hcell _ j hu hj).symm)
  have fQ : ∀ u, fib (adj Q) z u = 0 := by
    intro u
    have hu := toNat_lt u
    have e := sum_fib (adj Q) (adj P) hu z
    rw [vec_toNat] at e
    rw [← e]
    refine Eq.trans ?_ (hZ.2 _ hu)
    refine sumN_congr (fun i hi => ?_)
    rw [hcell i _ hi hu]
    refine isum_congr (fun x => ?_)
    by_cases c : toNat (adj P x) = i ∧ toNat (adj Q x) = toNat u
    · rw [ite_eq_left c, ite_eq_left (And.symm c)]
    · rw [ite_eq_right c, ite_eq_right (fun c' => c (And.symm c'))]
  refine ⟨z, box, fun s hs => ?_⟩
  change (A s || B s) = true at hs
  rw [Bool.or_eq_true] at hs
  rcases hs with hs | hs
  · exact walsh_of_fib h.addP fP (h.fixA _ hs)
  · exact walsh_of_fib h.addQ fQ (h.fixB _ hs)

/-! ## The complement of the union -/

/-- Round to nearest, ties up. -/
def roundTiesUp (q v : Int) : Int := if q ≤ 2 * (v % q) then v / q + 1 else v / q

/-- Round to nearest, ties down. -/
def roundTiesDown (q v : Int) : Int := if q < 2 * (v % q) then v / q + 1 else v / q

theorem roundTiesUp_spec {q : Int} (hq : 0 < q) (v : Int) :
    -q < 2 * (q * roundTiesUp q v - v) ∧ 2 * (q * roundTiesUp q v - v) ≤ q := by
  have hf1 := Int.mul_ediv_add_emod v q
  have hf2 := Int.emod_nonneg v (Int.ne_of_gt hq)
  have hf3 := Int.emod_lt_of_pos v hq
  unfold roundTiesUp
  split
  · rw [Int.mul_add]; exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

theorem roundTiesDown_spec {q : Int} (hq : 0 < q) (v : Int) :
    -q ≤ 2 * (q * roundTiesDown q v - v) ∧ 2 * (q * roundTiesDown q v - v) < q := by
  have hf1 := Int.mul_ediv_add_emod v q
  have hf2 := Int.emod_nonneg v (Int.ne_of_gt hq)
  have hf3 := Int.emod_lt_of_pos v hq
  unfold roundTiesDown
  split
  · rw [Int.mul_add]; exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

theorem Split.additive (h : Split A B P Q) {d : V k → Int} (hd : IsNull (comp (union A B)) d)
    (x : V k) : d x = d (adj P x) + d (adj Q x) - d 0 := by
  have h1 := walsh_inversion d x
  have h2 := walsh_inversion d (adj P x)
  have h3 := walsh_inversion d (adj Q x)
  have h4 := walsh_inversion d 0
  have h5 : isum (fun s => chi s x * walsh s d - chi s (adj P x) * walsh s d -
      (chi s (adj Q x) * walsh s d - chi s 0 * walsh s d)) = 0 := by
    refine isum_eq_zero (fun s => ?_)
    have eP : chi s (adj P x) = chi (P s) x := by
      rw [chi_comm, chi_adj h.addP, chi_comm]
    have eQ : chi s (adj Q x) = chi (Q s) x := by
      rw [chi_comm, chi_adj h.addQ, chi_comm]
    rw [eP, eQ, chi_zero_right]
    cases hu : union A B s
    · rw [hd s (show (!(union A B s)) = true by rw [hu]; rfl)]
      simp only [Int.mul_zero, Int.sub_zero]
    · change (A s || B s) = true at hu
      rw [Bool.or_eq_true] at hu
      rcases hu with hu | hu
      · rw [h.fixA _ hu, h.QA (h.fixA _ hu), chi_zero_left]; omega
      · rw [h.fixB _ hu, h.PB (h.fixB _ hu), chi_zero_left]; omega
  rw [isum_sub, isum_sub, isum_sub, h1, h2, h3, h4, ← Int.mul_sub, ← Int.mul_sub,
    ← Int.mul_sub] at h5
  have h7 := (Int.mul_eq_zero.1 h5).resolve_left (two_pow_int_ne k)
  omega

theorem Split.safe_compl (h : Split A B P Q) : Safe k (comp (union A B)) := by
  rw [safe_iff_zero]
  intro q hq d hd
  refine ⟨fun x => roundTiesUp q (d (adj P x)) + roundTiesDown q (d (adj Q x) - d 0),
    fun x => ?_, fun s hs => ?_⟩
  · have e := h.additive hd x
    have h1 := roundTiesUp_spec hq (d (adj P x))
    have h2 := roundTiesDown_spec hq (d (adj Q x) - d 0)
    simp only [Int.mul_add]
    exact ⟨by omega, by omega⟩
  · change (!(A s || B s)) = true at hs
    rw [Bool.not_eq_true', Bool.or_eq_false_iff] at hs
    have nP : P s ≠ 0 := fun e => by
      have : Q s = s := by rw [h.sum, e, AbelianWalsh.add_zero]
      have m := h.memB s
      rw [this, hs.2] at m
      exact Bool.noConfusion m
    have nQ : Q s ≠ 0 := fun e => by
      rw [h.sum] at e
      have m := h.memA s
      rw [← add_eq_zero.1 e, hs.1] at m
      exact Bool.noConfusion m
    rw [walsh_add]
    have z1 : walsh s (fun x => roundTiesUp q (d (adj P x))) = 0 := by
      obtain ⟨y, hy⟩ := exists_dot_true nQ
      refine walsh_periodic (w := adj Q y) ?_ (fun x => ?_)
      · rw [dot_comm, adj_spec h.addQ]; rw [dot_comm]; exact hy
      · show roundTiesUp q (d (adj P (x + adj Q y))) = _
        rw [adj_add h.addP, h.p_q, AbelianWalsh.add_zero]
    have z2 : walsh s (fun x => roundTiesDown q (d (adj Q x) - d 0)) = 0 := by
      obtain ⟨y, hy⟩ := exists_dot_true nP
      refine walsh_periodic (w := adj P y) ?_ (fun x => ?_)
      · rw [dot_comm, adj_spec h.addP]; rw [dot_comm]; exact hy
      · show roundTiesDown q (d (adj Q (x + adj P y)) - d 0) = _
        rw [adj_add h.addQ, h.q_p, AbelianWalsh.add_zero]
    rw [z1, z2]; rfl

end

end AbelianWalsh
