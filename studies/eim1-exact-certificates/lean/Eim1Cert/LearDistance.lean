import Eim1Cert.Lear
/-!
# Distances in the parity cube

The code has minimum distance 8, met only by the 216 boxes `I x J x K`. Its dual has minimum
distance 4. One deliberate flip gives 64 tags and leaves every further single flip visible.
-/
namespace Eim1.Lear

def s4 (f : Fin 4 → Nat) : Nat := (f 0 + f 1) + (f 2 + f 3)
def w1 (f : Fin 4 → Bool) : Nat := s4 fun i => (f i).toNat
def w2 (f : Fin 4 → Fin 4 → Bool) : Nat := s4 fun i => w1 (f i)
def wt (x : Cube) : Nat := s4 fun i => w2 (x i)

theorem s4_congr {f g : Fin 4 → Nat} (h : ∀ i, f i = g i) : s4 f = s4 g := by
  unfold s4; rw [h 0, h 1, h 2, h 3]

theorem le_s4 (f : Fin 4 → Nat) : ∀ i, f i ≤ s4 f := by
  unfold s4
  refine fin4 ?_ ?_ ?_ ?_ <;> lin_int [] [f 0, f 1, f 2, f 3] []

theorem two_le_s4 (f : Fin 4 → Nat) : ∀ i j, i ≠ j → f i + f j ≤ s4 f := by
  unfold s4
  refine fin4 (fin4 ?_ ?_ ?_ ?_) (fin4 ?_ ?_ ?_ ?_) (fin4 ?_ ?_ ?_ ?_) (fin4 ?_ ?_ ?_ ?_) <;> intro h
  all_goals first
    | exact absurd rfl h
    | lin_int [] [f 0, f 1, f 2, f 3] []

/-- In an even line every one has a partner. -/
theorem partner (f : Fin 4 → Bool) (h : par f = false) : ∀ i, f i = true → ∃ j, j ≠ i ∧ f j = true := by
  have key : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = false →
      (a = true → b = true ∨ c = true ∨ d = true) ∧ (b = true → a = true ∨ c = true ∨ d = true) ∧
      (c = true → a = true ∨ b = true ∨ d = true) ∧ (d = true → a = true ∨ b = true ∨ c = true) := by
    decide +kernel
  have k := key (f 0) (f 1) (f 2) (f 3) h
  refine fin4 (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_)
  · exact (k.1 q).elim (fun e => ⟨1, by decide, e⟩) fun t =>
      t.elim (fun e => ⟨2, by decide, e⟩) fun e => ⟨3, by decide, e⟩
  · exact (k.2.1 q).elim (fun e => ⟨0, by decide, e⟩) fun t =>
      t.elim (fun e => ⟨2, by decide, e⟩) fun e => ⟨3, by decide, e⟩
  · exact (k.2.2.1 q).elim (fun e => ⟨0, by decide, e⟩) fun t =>
      t.elim (fun e => ⟨1, by decide, e⟩) fun e => ⟨3, by decide, e⟩
  · exact (k.2.2.2 q).elim (fun e => ⟨0, by decide, e⟩) fun t =>
      t.elim (fun e => ⟨1, by decide, e⟩) fun e => ⟨2, by decide, e⟩

theorem w1_ge {f : Fin 4 → Bool} (h : par f = false) {i} (hi : f i = true) : 2 ≤ w1 f := by
  obtain ⟨j, hj, hf⟩ := partner f h i hi
  have := two_le_s4 (fun i => (f i).toNat) i j (Ne.symm hj)
  rw [hi, hf] at this; exact this

def Plane (p : Fin 4 → Fin 4 → Bool) : Prop :=
  (∀ k, par (fun j => p j k) = false) ∧ ∀ j, par (p j) = false

theorem w2_ge {p : Fin 4 → Fin 4 → Bool} (h : Plane p) {j k} (hp : p j k = true) : 4 ≤ w2 p := by
  obtain ⟨j', hj, hf⟩ := partner (fun j => p j k) (h.1 k) j hp
  have a := two_le_s4 (fun j => w1 (p j)) j j' (Ne.symm hj)
  exact Nat.le_trans (Nat.add_le_add (w1_ge (h.2 j) hp) (w1_ge (h.2 j') hf)) a

theorem slice {x : Cube} (h : Code x) (i : Fin 4) : Plane (x i) := ⟨fun k => h.2.1 i k, fun j => h.2.2 i j⟩

/-- **Minimum distance.** Every nonzero word of the code has weight at least 8. -/
theorem code_distance {x : Cube} (h : Code x) (hx : ∃ i j k, x i j k = true) : 8 ≤ wt x := by
  obtain ⟨i, j, k, hx⟩ := hx
  obtain ⟨i', hi, hf⟩ := partner (fun i => x i j k) (h.1 j k) i hx
  have a := two_le_s4 (fun i => w2 (x i)) i i' (Ne.symm hi)
  exact Nat.le_trans (Nat.add_le_add (w2_ge (slice h i) hx) (w2_ge (slice h i') hf)) a

/-! ### The words of weight 8 -/

/-- A pair of places on a line. -/
def Pair (f : Fin 4 → Bool) : Prop := par f = false ∧ w1 f = 2

theorem s4_two {f : Fin 4 → Nat} {c : Nat} {i i' : Fin 4} (ne : i ≠ i') (hi : c ≤ f i) (hi' : c ≤ f i')
    (h : s4 f = 2 * c) : f i = c ∧ f i' = c ∧ ∀ j, j ≠ i → j ≠ i' → f j = 0 := by
  unfold s4 at h
  have key : ∀ i i' : Fin 4, i ≠ i' → c ≤ f i → c ≤ f i' →
      f i = c ∧ f i' = c ∧ ∀ j, j ≠ i → j ≠ i' → f j = 0 := by
    refine fin4 (fin4 ?_ ?_ ?_ ?_) (fin4 ?_ ?_ ?_ ?_) (fin4 ?_ ?_ ?_ ?_) (fin4 ?_ ?_ ?_ ?_) <;>
      intro n a b
    all_goals first
      | exact absurd rfl n
      | refine ⟨?_, ?_, ?_⟩
        · lin_int [] [f 0, f 1, f 2, f 3, c] [a, b, h]
        · lin_int [] [f 0, f 1, f 2, f 3, c] [a, b, h]
        · refine fin4 ?_ ?_ ?_ ?_ <;> intro p q
          all_goals first
            | exact absurd rfl p
            | exact absurd rfl q
            | lin_int [] [f 0, f 1, f 2, f 3, c] [a, b, h]
  exact key i i' ne hi hi'

theorem w1_zero {f : Fin 4 → Bool} (h : w1 f = 0) (i : Fin 4) : f i = false := by
  have := le_s4 (fun i => (f i).toNat) i
  have e : s4 (fun i => (f i).toNat) = 0 := h
  rw [e] at this
  cases g : f i with
  | false => rfl
  | true => rw [g] at this; exact absurd this (by decide)

theorem w2_zero {p : Fin 4 → Fin 4 → Bool} (h : w2 p = 0) (j k : Fin 4) : p j k = false := by
  have := le_s4 (fun j => w1 (p j)) j
  have e : s4 (fun j => w1 (p j)) = 0 := h
  rw [e] at this
  exact w1_zero (Nat.le_zero.mp this) k

/-- A family of four lines that sum to zero, two of them given and the rest empty. -/
theorem two_equal {g : Fin 4 → Bool} (h : par g = false) {i i' : Fin 4} (_ne : i ≠ i')
    (z : ∀ j, j ≠ i → j ≠ i' → g j = false) (j : Fin 4) :
    g j = ((decide (j = i) || decide (j = i')) && g i) := by
  have e : g i' = g i := by
    cases a : g i with
    | true =>
      obtain ⟨j, hj, hf⟩ := partner g h i a
      by_cases q : j = i'
      · rw [← q]; exact hf
      · rw [z j hj q] at hf; cases hf
    | false =>
      cases b : g i' with
      | false => rfl
      | true =>
        obtain ⟨j, hj, hf⟩ := partner g h i' b
        by_cases q : j = i
        · rw [q, a] at hf; cases hf
        · rw [z j q hj] at hf; cases hf
  by_cases p : j = i
  · rw [p]; simp only [decide_true, Bool.true_or, Bool.true_and]
  · by_cases q : j = i'
    · rw [q, e]; simp only [decide_true, Bool.or_true, Bool.true_and]
    · rw [z j p q]; simp only [p, q, decide_false, Bool.or_false, Bool.false_and]

theorem pair_of {i i' : Fin 4} (ne : i ≠ i') : Pair fun j => decide (j = i) || decide (j = i') := by
  revert ne; revert i i'
  unfold Pair
  decide +kernel

theorem plane_four {p : Fin 4 → Fin 4 → Bool} (h : Plane p) (w : w2 p = 4) :
    ∃ J K, Pair J ∧ Pair K ∧ ∀ j k, p j k = (J j && K k) := by
  have ex : ∃ j k, p j k = true := by
    apply Decidable.byContradiction
    intro n
    have : ∀ j k, p j k = false := fun j k => by
      cases e : p j k with
      | false => rfl
      | true => exact absurd ⟨j, k, e⟩ n
    have z : w2 p = 0 := by
      have : p = fun _ _ => false := funext fun j => funext fun k => this j k
      rw [this]; rfl
    rw [z] at w; cases w
  obtain ⟨j, k, hp⟩ := ex
  obtain ⟨j', hj, hf⟩ := partner (fun j => p j k) (h.1 k) j hp
  obtain ⟨e1, _, e3⟩ := s4_two (c := 2) (Ne.symm hj) (w1_ge (h.2 j) hp) (w1_ge (h.2 j') hf) w
  refine ⟨_, p j, pair_of (Ne.symm hj), ⟨h.2 j, e1⟩, fun a b => ?_⟩
  exact two_equal (h.1 b) (Ne.symm hj) (fun c hc hc' => w1_zero (e3 c hc hc') b) a

/-- **Minimum words.** A word of weight 8 is a box: a pair of places in each direction. -/
theorem minimum_words {x : Cube} (h : Code x) (w : wt x = 8) :
    ∃ I J K, Pair I ∧ Pair J ∧ Pair K ∧ ∀ i j k, x i j k = ((I i && J j) && K k) := by
  have ex : ∃ i j k, x i j k = true := by
    apply Decidable.byContradiction
    intro n
    have : x = fun _ _ _ => false := funext fun i => funext fun j => funext fun k => by
      cases e : x i j k with
      | false => rfl
      | true => exact absurd ⟨i, j, k, e⟩ n
    rw [this] at w; exact absurd w (by decide)
  obtain ⟨i, j, k, hx⟩ := ex
  obtain ⟨i', hi, hf⟩ := partner (fun i => x i j k) (h.1 j k) i hx
  obtain ⟨e1, _, e3⟩ := s4_two (c := 4) (Ne.symm hi) (w2_ge (slice h i) hx) (w2_ge (slice h i') hf) w
  obtain ⟨J, K, hJ, hK, e⟩ := plane_four (slice h i) e1
  refine ⟨_, J, K, pair_of (Ne.symm hi), hJ, hK, fun a b c => ?_⟩
  rw [Bool.and_assoc, ← e]
  exact two_equal (h.1 b c) (Ne.symm hi) (fun d hd hd' => w2_zero (e3 d hd hd') b c) a

theorem s4_mul (f : Fin 4 → Bool) (c : Nat) : s4 (fun i => bif f i then c else 0) = w1 f * c := by
  unfold w1 s4
  dsimp only
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;>
    simp only [Bool.cond_true, Bool.cond_false, Bool.toNat, Nat.zero_add, Nat.add_zero, Nat.zero_mul,
      Nat.add_mul, Nat.one_mul]

/-- Every box is a word of weight 8. -/
theorem box_code {I J K : Fin 4 → Bool} (hI : Pair I) (hJ : Pair J) (hK : Pair K) :
    Code (fun i j k => (I i && J j) && K k) ∧ wt (fun i j k => (I i && J j) && K k) = 8 := by
  refine ⟨⟨fun j k => ?_, fun i k => ?_, fun i j => ?_⟩, ?_⟩
  · rw [par_congr (g := fun i => I i && (J j && K k)) fun _ => Bool.and_assoc _ _ _, par_and, hI.1]; rfl
  · rw [par_congr (g := fun j => J j && (I i && K k)), par_and, hJ.1]; · rfl
    intro j; dsimp only; cases I i <;> cases J j <;> cases K k <;> rfl
  · rw [par_congr (g := fun k => K k && (I i && J j)) fun _ => Bool.and_comm _ _, par_and, hK.1]; rfl
  · have e1 : ∀ i j, w1 (fun k => (I i && J j) && K k) = bif J j then (bif I i then 2 else 0) else 0 := by
      intro i j
      cases I i <;> cases J j
      · rfl
      · rfl
      · rfl
      · exact hK.2
    have e2 : ∀ i, w2 (fun j k => (I i && J j) && K k) = bif I i then 4 else 0 := by
      intro i
      unfold w2
      rw [s4_congr (e1 i), s4_mul, hJ.2]
      cases I i <;> rfl
    unfold wt
    rw [s4_congr e2, s4_mul, hI.2]

def pairs4 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- There are 6 pairs in each direction, so `6^3 = 216` boxes. -/
theorem pair_count : (∀ a b c d : Bool, (((a ^^ b) ^^ (c ^^ d)) = false ∧
    (a.toNat + b.toNat) + (c.toNat + d.toNat) = 2) ↔
    [a, b, c, d] ∈ [[true, true, false, false], [true, false, true, false], [true, false, false, true],
      [false, true, true, false], [false, true, false, true], [false, false, true, true]]) ∧
    pairs4.length ^ 3 = 216 := by
  decide +kernel

/-! ### The dual has distance 4 -/

theorem w1_all {f : Fin 4 → Bool} (h : ∀ i, f i = true) : w1 f = 4 := by
  unfold w1 s4; dsimp only; rw [h 0, h 1, h 2, h 3]; rfl

theorem four_le {f : Fin 4 → Nat} (h : ∀ i, 1 ≤ f i) : 4 ≤ s4 f := by
  unfold s4
  lin_int [] [f 0, f 1, f 2, f 3] [h 0, h 1, h 2, h 3]

theorem w1_pos {f : Fin 4 → Bool} {i} (h : f i = true) : 1 ≤ w1 f := by
  have := le_s4 (fun i => (f i).toNat) i
  rw [h] at this; exact this

theorem w1_none {f : Fin 4 → Bool} : (∀ i, f i = false) ∨ ∃ i, f i = true := by
  cases a : f 0 with
  | true => exact .inr ⟨0, a⟩
  | false => cases b : f 1 with
    | true => exact .inr ⟨1, b⟩
    | false => cases c : f 2 with
      | true => exact .inr ⟨2, c⟩
      | false => cases d : f 3 with
        | true => exact .inr ⟨3, d⟩
        | false => exact .inl (fin4 a b c d)

theorem nat_all {f : Fin 4 → Nat} : (∀ i, 1 ≤ f i) ∨ ∃ i, f i = 0 := by
  cases a : f 0 with
  | zero => exact .inr ⟨0, a⟩
  | succ _ => cases b : f 1 with
    | zero => exact .inr ⟨1, b⟩
    | succ _ => cases c : f 2 with
      | zero => exact .inr ⟨2, c⟩
      | succ _ => cases d : f 3 with
        | zero => exact .inr ⟨3, d⟩
        | succ _ =>
          exact .inl (fin4 (by rw [a]; exact Nat.succ_pos _) (by rw [b]; exact Nat.succ_pos _)
            (by rw [c]; exact Nat.succ_pos _) (by rw [d]; exact Nat.succ_pos _))

theorem plane_dual {p : Fin 4 → Fin 4 → Bool} (a b : Fin 4 → Bool) (h : ∀ j k, p j k = (a j ^^ b k))
    {j k} (hp : p j k = true) : 4 ≤ w2 p := by
  cases nat_all (f := fun j => w1 (p j)) with
  | inl q => exact four_le q
  | inr q =>
    obtain ⟨j0, q⟩ := q
    refine Nat.le_trans (Nat.le_of_eq ?_) (le_s4 (fun j => w1 (p j)) j)
    refine (w1_all fun k' => ?_).symm
    have e1 := w1_zero q k
    have e2 := w1_zero q k'
    rw [h] at e1 e2 hp ⊢
    revert e1 e2 hp
    generalize a j0 = x, b k = y, b k' = z, a j = w
    revert x y z w; decide +kernel

/-- **Dual distance.** Every nonzero word of the dual has weight at least 4. -/
theorem dual_distance {y : Cube} (h : Dual y) (hy : ∃ i j k, y i j k = true) : 4 ≤ wt y := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨i, j, k, hy⟩ := hy
  cases nat_all (f := fun i => w2 (y i)) with
  | inl q => exact four_le q
  | inr q =>
    obtain ⟨i0, q⟩ := q
    refine Nat.le_trans ?_ (le_s4 (fun i => w2 (y i)) i)
    refine plane_dual (fun j => c i j ^^ c i0 j) (fun k => b i k ^^ b i0 k) (fun j' k' => ?_) hy
    have e := w2_zero q j' k'
    rw [h] at e ⊢
    revert e
    generalize a j' k' = x1, b i0 k' = x2, c i0 j' = x3, b i k' = x4, c i j' = x5
    revert x1 x2 x3 x4 x5; decide +kernel

/-- A single line is a dual word of weight 4. -/
theorem dual_distance_met : Dual (fun _ j k => decide (j = 0) && decide (k = 0)) ∧
    wt (fun _ j k => decide (j = 0) && decide (k = 0)) = 4 :=
  ⟨⟨fun j k => decide (j = 0) && decide (k = 0), fun _ _ => false, fun _ _ => false,
    fun _ j k => by dsimp only; cases decide (j = 0) <;> cases decide (k = 0) <;> rfl⟩, by decide +kernel⟩

/-! ### One flip as a tag -/

def flip (x : Cube) (p : Fin 4 × Fin 4 × Fin 4) : Cube :=
  fun i j k => x i j k ^^ (decide (i = p.1) && (decide (j = p.2.1) && decide (k = p.2.2)))

def parity (x : Cube) : Bool := par fun i => par fun j => par fun k => x i j k

theorem parity_code {x : Cube} (h : Code x) : parity x = false := by
  unfold parity
  rw [par_congr (g := fun _ => false), par_false]; intro i
  rw [par_congr (g := fun _ => false), par_false]; intro j
  exact h.2.2 i j

theorem par_unit : ∀ p : Fin 4, par (fun i => decide (i = p)) = true := by decide +kernel

theorem parity_flip (x : Cube) (p) : parity (flip x p) = !parity x := by
  unfold parity flip
  have e : ∀ i j, par (fun k => x i j k ^^ (decide (i = p.1) && (decide (j = p.2.1) && decide (k = p.2.2))))
      = (par (fun k => x i j k) ^^ (decide (j = p.2.1) && decide (i = p.1))) := by
    intro i j
    rw [par_xor]
    congr 1
    rw [par_congr (g := fun k => decide (k = p.2.2) && (decide (j = p.2.1) && decide (i = p.1))), par_and,
      par_unit, Bool.true_and]
    intro k
    cases decide (i = p.1) <;> cases decide (j = p.2.1) <;> cases decide (k = p.2.2) <;> rfl
  have e2 : ∀ i, par (fun j => par (fun k => x i j k ^^
      (decide (i = p.1) && (decide (j = p.2.1) && decide (k = p.2.2)))))
      = (par (fun j => par fun k => x i j k) ^^ decide (i = p.1)) := by
    intro i
    rw [par_congr (e i), par_xor, par_and (fun j => decide (j = p.2.1)), par_unit, Bool.true_and]
  rw [par_congr e2, par_xor, par_unit, Bool.xor_true]

/-- **Every further misreading shows.** A word sent with one deliberate flip and then misread
in one more place is never a word that could have been sent. -/
theorem second_flip_visible {x x' : Cube} (h : Code x) (h' : Code x') (p q r) :
    flip (flip x p) q ≠ flip x' r := by
  intro e
  have := congrArg parity e
  rw [parity_flip, parity_flip, parity_flip, parity_code h, parity_code h'] at this
  cases this

/-- **64 tags.** The deliberate flip and the word can both be read back. -/
theorem tag_unique {x x' : Cube} (h : Code x) (h' : Code x') {p r} (e : flip x p = flip x' r) :
    x = x' ∧ p = r := by
  have d : Code (fun i j k => x i j k ^^ x' i j k) := code_xor h h'
  have ev : ∀ i j k, (x i j k ^^ x' i j k) =
      ((decide (i = p.1) && (decide (j = p.2.1) && decide (k = p.2.2))) ^^
        (decide (i = r.1) && (decide (j = r.2.1) && decide (k = r.2.2)))) := by
    intro i j k
    have := congrFun (congrFun (congrFun e i) j) k
    unfold flip at this
    revert this
    generalize (decide (i = p.1) && (decide (j = p.2.1) && decide (k = p.2.2))) = u,
      (decide (i = r.1) && (decide (j = r.2.1) && decide (k = r.2.2))) = v, x i j k = s, x' i j k = t
    revert u v s t; decide +kernel
  have pr : p = r := by
    apply Decidable.byContradiction
    intro ne
    have w := code_distance d ⟨p.1, p.2.1, p.2.2, by
      rw [ev]; simp only [decide_true, Bool.true_and]
      cases c : (decide (p.1 = r.1) && (decide (p.2.1 = r.2.1) && decide (p.2.2 = r.2.2))) with
      | false => rfl
      | true =>
        have ⟨c1, c2⟩ := (Bool.and_eq_true _ _).mp c
        have ⟨c2, c3⟩ := (Bool.and_eq_true _ _).mp c2
        exact absurd (Prod.ext (of_decide_eq_true c1) (Prod.ext (of_decide_eq_true c2) (of_decide_eq_true c3))) ne⟩
    have small : ∀ p r : Fin 4 × Fin 4 × Fin 4, ¬ 8 ≤ wt (fun i j k =>
      ((decide (i = p.1) && (decide (j = p.2.1) && decide (k = p.2.2))) ^^
        (decide (i = r.1) && (decide (j = r.2.1) && decide (k = r.2.2))))) := by
      intro p r
      have sm : ∀ f g h : Fin 4 → Nat, (∀ i, f i ≤ g i + h i) → s4 f ≤ s4 g + s4 h := by
        intro f g h q
        refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (q 0) (q 1)) (Nat.add_le_add (q 2) (q 3)))
          (Nat.le_of_eq ?_)
        unfold s4
        rw [Nat.add_add_add_comm (g 0), Nat.add_add_add_comm (g 2), Nat.add_add_add_comm (g 0 + g 1)]
      have b1 : ∀ (a b : Fin 4 → Bool), w1 (fun k => a k ^^ b k) ≤ w1 a + w1 b := by
        have t : ∀ u v : Bool, (u ^^ v).toNat ≤ u.toNat + v.toNat := by decide +kernel
        exact fun a b => sm _ _ _ fun k => t (a k) (b k)
      have one : ∀ p : Fin 4 × Fin 4 × Fin 4,
          wt (fun i j k => decide (i = p.1) && (decide (j = p.2.1) && decide (k = p.2.2))) = 1 := by
        intro ⟨a, b, c⟩
        revert a b c
        exact fin4 (fin4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
          (fin4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
          (fin4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
          (fin4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      have := sm _ _ _ fun i => sm _ _ _ fun j => b1
        (fun k => decide (i = p.1) && (decide (j = p.2.1) && decide (k = p.2.2)))
        (fun k => decide (i = r.1) && (decide (j = r.2.1) && decide (k = r.2.2)))
      have t : wt (fun i j k => ((decide (i = p.1) && (decide (j = p.2.1) && decide (k = p.2.2))) ^^
        (decide (i = r.1) && (decide (j = r.2.1) && decide (k = r.2.2))))) ≤ 1 + 1 := by
        have e := one p
        have e' := one r
        exact Nat.le_trans this (Nat.le_of_eq (by
          rw [show (1 : Nat) + 1 = _ from congr (congrArg _ e.symm) e'.symm]; rfl))
      exact fun q => absurd (Nat.le_trans q t) (by decide)
    apply small p r
    have : (fun i j k => x i j k ^^ x' i j k) = _ := funext fun i => funext fun j => funext fun k => ev i j k
    rw [← this]; exact w
  refine ⟨?_, pr⟩
  funext i j k
  have := ev i j k
  rw [pr] at this
  revert this
  generalize (decide (i = r.1) && (decide (j = r.2.1) && decide (k = r.2.2))) = u, x i j k = s, x' i j k = t
  revert u s t; decide +kernel

theorem tag_count : 4 * 4 * 4 = 64 ∧ 2 ^ 6 = 64 := by decide

end Eim1.Lear
