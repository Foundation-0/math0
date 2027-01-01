/-! # Signed split-shift flow on a finite cycle

The namespace Flow treats independent sets, integer and rational orbits,
and the exact transfer time on seven sites. Quadratic constructs the
ordered ring of pairs and proves nonperiodicity for the contracting family.
-/

namespace Flow

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => f (iter f n x)

@[simp] theorem iter_zero {α : Type} (f : α → α) (x : α) : iter f 0 x = x := rfl

@[simp] theorem iter_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n+1) x = f (iter f n x) := rfl

theorem iter_add {α : Type} (f : α → α) (n m : Nat) (x : α) :
    iter f (n+m) x = iter f n (iter f m x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, iter_succ, ih, iter_succ]

def Periodic {α : Type} (f : α → α) (x : α) : Prop :=
  ∃ p : Nat, 0 < p ∧ iter f p x = x

variable {d : Nat}

def next (i : Fin d) : Fin d :=
  if h : i.val + 1 < d then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

def prev (i : Fin d) : Fin d :=
  if h : i.val = 0 then ⟨d - 1, by omega⟩ else ⟨i.val - 1, by omega⟩

@[simp] theorem next_prev (i : Fin d) : next (prev i) = i := by
  apply Fin.ext
  unfold prev
  split <;> unfold next <;> dsimp only <;> split <;> dsimp only <;> omega

@[simp] theorem prev_next (i : Fin d) : prev (next i) = i := by
  apply Fin.ext
  unfold next
  split <;> unfold prev <;> dsimp only <;> split <;> dsimp only <;> omega

/-! ## Local rule and cyclic sums

R shifts values one place to the right and L is its inverse. At each
site the smaller part u moves left and the excess v moves right.
-/

def R {α : Type} (x : Fin d → α) (i : Fin d) := x (prev i)
def L {α : Type} (x : Fin d → α) (i : Fin d) := x (next i)

def u (x : Fin d → Int) (i : Fin d) := min (x i) (x (next i))
def v (x : Fin d → Int) (i : Fin d) := max (x i - x (next i)) 0
def T (x : Fin d → Int) (i : Fin d) := u x (next i) + v x (prev i)
def F (x : Fin d → Int) := R (T x)
def A (x : Fin d → Int) := L (T x)

theorem local_formula (x : Fin d → Int) (i : Fin d) :
    T x i = x (prev i) - x i + x (next (next i)) + max (x i - x (prev i)) 0 -
      max (x (next (next i)) - x (next i)) 0 := by
  simp only [T, u, v, next_prev]
  omega

theorem v_nonneg (x : Fin d → Int) (i : Fin d) : 0 ≤ v x i := by
  unfold v
  omega

theorem split_site (x : Fin d → Int) (i : Fin d) : u x i + v x i = x i := by
  unfold u v
  omega

theorem F_apply (x : Fin d → Int) (i : Fin d) :
    F x i = x i - v x i + v x (prev (prev i)) := by
  simp only [F, R, T, next_prev]
  have := split_site x i
  omega

theorem A_apply (x : Fin d → Int) (i : Fin d) :
    A x i = v x i + u x (next (next i)) := by
  simp [A, L, T, Int.add_comm]

def total (x : Fin d → Int) : Int := ((List.finRange d).map x).sum

theorem total_next (x : Fin d → Int) : total (fun i => x (next i)) = total x := by
  cases d with
  | zero => simp [total]
  | succ n =>
    have hc (i : Fin n) : next i.castSucc = i.succ := by
      simp [next, Nat.succ_lt_succ i.isLt, Fin.ext_iff]
    have hl : next (Fin.last n) = 0 := by simp [next]
    unfold total
    conv => lhs; rw [List.finRange_succ_last]
    conv => rhs; rw [List.finRange_succ]
    simp [List.map_map, Function.comp_def, hc, hl, Int.add_comm]

theorem total_prev (x : Fin d → Int) : total (fun i => x (prev i)) = total x := by
  simpa using (total_next (fun i => x (prev i))).symm

theorem total_add (x y : Fin d → Int) :
    total (fun i => x i + y i) = total x + total y := by
  unfold total
  induction List.finRange d with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons]; omega

theorem total_le {x y : Fin d → Int} (h : ∀ i, x i ≤ y i) : total x ≤ total y := by
  unfold total
  induction List.finRange d with
  | nil => simp
  | cons i l ih => simpa only [List.map_cons, List.sum_cons] using Int.add_le_add (h i) ih

end Flow

namespace Flow

variable {d : Nat}

theorem mass (x : Fin d → Int) : total (T x) = total x := by
  unfold T
  rw [total_add, total_next, total_prev, ← total_add]
  simp only [split_site]

theorem rotation (x : Fin d → Int) : T (R x) = R (T x) := by
  funext i
  simp [R, T, u, v]

theorem rotation_left (x : Fin d → Int) : T (L x) = L (T x) := by
  funext i
  simp [L, T, u, v]

theorem rotation_iter (x : Fin d → Int) (k : Nat) :
    T (iter R k x) = iter R k (T x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, rotation, ih, iter_succ]

theorem translation (x : Fin d → Int) (c : Int) :
    T (fun i => x i + c) = fun i => T x i + c := by
  funext i
  unfold T u v
  dsimp only
  omega

theorem scaling (x : Fin d → Int) (c : Int) (hc : 0 ≤ c) :
    T (fun i => c * x i) = fun i => c * T x i := by
  have low (a b : Int) : min (c*a) (c*b) = c * min a b := by
    rcases Int.le_total a b with h | h
    · rw [Int.min_eq_left h, Int.min_eq_left (Int.mul_le_mul_of_nonneg_left h hc)]
    · rw [Int.min_eq_right h, Int.min_eq_right (Int.mul_le_mul_of_nonneg_left h hc)]
  have high (a : Int) : max (c*a) 0 = c * max a 0 := by
    rcases Int.le_total 0 a with h | h
    · rw [Int.max_eq_left h, Int.max_eq_left (Int.mul_nonneg hc h)]
    · have h' := Int.mul_le_mul_of_nonneg_left h hc
      rw [Int.mul_zero] at h'
      rw [Int.max_eq_right h, Int.max_eq_right h', Int.mul_zero]
  funext i
  unfold T u v
  rw [low, ← Int.mul_sub, high, Int.mul_add]

end Flow

namespace Flow

/-! ## Periodicity in a moving frame

After seven steps on seven sites the extra shift disappears. This gives
the same first periodic time in both frames, even for a noninvertible map.
-/

theorem return_mul {α : Type} (f : α → α) {x : α} {p : Nat}
    (h : iter f p x = x) (k : Nat) : iter f (k * p) x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, iter_add, h, ih]

theorem periodic_multiple {α : Type} (f : α → α) (x : α) (n k : Nat) (hk : 0 < k) :
    Periodic f (iter f n x) ↔ ∃ p : Nat, 0 < p ∧ iter f (k*p+n) x = iter f n x := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p, hp, (iter_add f (k*p) n x).trans (return_mul f h k)⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨k*p, Nat.mul_pos hk hp, (iter_add f (k*p) n x).symm.trans h⟩

variable {α : Type}

theorem seven_shift (x : Fin 7 → α) : iter L 7 x = x := by
  have h : ∀ i : Fin 7, next (next (next (next (next (next (next i)))))) = i := by decide
  funext i
  exact congrArg x (h i)

theorem shift_injective (n : Nat) {x y : Fin 7 → α}
    (h : iter L n x = iter L n y) : x = y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    funext i
    simpa only [iter_succ, L, next_prev] using congrFun h (prev i)

theorem frame_iter (f : (Fin 7 → α) → Fin 7 → α)
    (hf : ∀ y, f (L y) = L (f y)) (x : Fin 7 → α) (n : Nat) :
    iter (fun y => L (f y)) n x = iter L n (iter f n x) := by
  have comm (y : Fin 7 → α) (m : Nat) : f (iter L m y) = iter L m (f y) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iter_succ, hf, ih, iter_succ]
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ, ih, comm, iter_succ, iter_succ]

theorem periodic_shift (f : (Fin 7 → α) → Fin 7 → α)
    (hf : ∀ y, f (L y) = L (f y)) (x : Fin 7 → α) (n : Nat) :
    Periodic f (iter f n x) ↔
      Periodic (fun y => L (f y)) (iter (fun y => L (f y)) n x) := by
  rw [periodic_multiple _ _ n 7 (by decide), periodic_multiple _ _ n 7 (by decide)]
  have h (p : Nat) : iter (fun y => L (f y)) (7*p+n) x =
      iter L n (iter f (7*p+n) x) := by
    rw [frame_iter f hf, iter_add L, Nat.mul_comm 7 p, return_mul L (seven_shift _) p]
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p, hp, by rw [h, he, frame_iter f hf]⟩
  · rintro ⟨p,hp,he⟩
    rw [h, frame_iter f hf] at he
    exact ⟨p, hp, shift_injective n he⟩

theorem periodic_frame (x : Fin 7 → Int) (n : Nat) :
    Periodic T (iter T n x) ↔ Periodic A (iter A n x) :=
  periodic_shift T rotation_left x n

end Flow

namespace Flow

/-! ## Independent sets on the ring

A Boolean mask records membership. Each selected site either stays put or
moves one step clockwise, provided there is room and the cost falls.
-/

variable {d : Nat}

def Independent (S : Fin d → Bool) : Prop :=
  ∀ i, S i = true → S (next i) = false

instance (S : Fin d → Bool) : Decidable (Independent S) := by
  unfold Independent
  infer_instance

def cost (S : Fin d → Bool) (x : Fin d → Int) : Int :=
  total (fun i => if S i then x i else 0)

def card (S : Fin d → Bool) : Int := cost S (fun _ => 1)

def slide (x : Fin d → Int) (S : Fin d → Bool) (i : Fin d) : Bool :=
  S i && !S (next (next i)) && decide (x (next i) < x i)

def pull (x : Fin d → Int) (S : Fin d → Bool) (i : Fin d) : Bool :=
  (S i && !slide x S i) || slide x S (prev i)

theorem pull_independent (x : Fin d → Int) {S : Fin d → Bool} (h : Independent S) :
    Independent (pull x S) := by
  intro i
  have p := h (prev i)
  rw [next_prev] at p
  have q := h i
  simp only [pull, prev_next, slide, next_prev]
  grind

/-- Count arrivals at their source. Independence excludes a collision between a
stationary site and an arrival from its predecessor. -/
theorem pull_cost (x : Fin d → Int) {S : Fin d → Bool} (h : Independent S)
    (y : Fin d → Int) :
    cost (pull x S) y =
      total (fun i => if S i then (if slide x S i then y (next i) else y i) else 0) := by
  let stay := fun i => if S i && !slide x S i then y i else 0
  let move := fun i => if slide x S i then y (next i) else 0
  calc
    cost (pull x S) y = total (fun i => stay i + move (prev i)) := by
      unfold cost
      congr 1
      funext i
      have p := h (prev i)
      rw [next_prev] at p
      simp only [pull, stay, move, next_prev]
      have hh : slide x S (prev i) = true → S i = false := by
        intro hs
        exact p (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1).1
      by_cases hi : slide x S (prev i) = true
      · simp [hi, hh hi]
      · simp [hi]
    _ = total (fun i => stay i + move i) := by rw [total_add, total_prev, total_add]
    _ = _ := by
      congr 1
      funext i
      by_cases hi : S i = true
      · cases hs : slide x S i <;> simp [stay, move, hi, hs]
      · simp [stay, move, slide, hi]

theorem pull_card (x : Fin d → Int) {S : Fin d → Bool} (h : Independent S) :
    card (pull x S) = card S := by
  unfold card
  rw [pull_cost x h]
  simp [cost]

/-- An outgoing excess at a selected site cancels if the site two steps
ahead is selected. The other incoming terms are nonnegative. -/
theorem pull_le (x : Fin d → Int) {S : Fin d → Bool} (h : Independent S) :
    cost (pull x S) x ≤ cost S (F x) := by
  let out := fun i => if S i then x i - v x i else 0
  let inflow := fun i => if S (next (next i)) then v x i else 0
  have splitF : cost S (F x) = total (fun i => out i + inflow i) := by
    calc
      cost S (F x) = total (fun i => out i + inflow (prev (prev i))) := by
        unfold cost
        congr 1
        funext i
        cases hi : S i <;> simp [out, inflow, hi, F_apply]
      _ = _ := by
        rw [total_add, total_add, total_prev (fun i => inflow (prev i)), total_prev]
  rw [pull_cost x h, splitF]
  apply total_le
  intro i
  cases hi : S i <;> cases hj : S (next (next i)) <;>
    simp [slide, out, inflow, hi, hj, v] <;> (try split) <;> omega

/-- Pull every independent set back through the shifted flow. The argument
also covers the empty set and does not need a separate short-ring case. -/
theorem independent_pullback (x : Fin d → Int) {j : Nat} (S : Fin d → Bool)
    (h : Independent S) (hj : card S = j) :
    ∃ S', Independent S' ∧ card S' = j ∧ cost S' x ≤ cost S (F x) :=
  ⟨pull x S, pull_independent x h, (pull_card x h).trans hj, pull_le x h⟩

theorem T_pullback (x : Fin d → Int) {j : Nat} (S : Fin d → Bool)
    (h : Independent S) (hj : card S = j) :
    ∃ S', Independent S' ∧ card S' = j ∧ cost S' x ≤ cost S (T x) := by
  let W := fun i => S (prev i)
  have hw : Independent W := by
    intro i hi
    simpa [W] using h (prev i) hi
  have hc : card W = j :=
    (total_prev (fun i => if S i then 1 else 0)).trans hj
  have hf : cost W (F x) = cost S (T x) := total_prev (fun i => if S i then T x i else 0)
  rw [← hf]
  exact independent_pullback x W hw hc

/-- This enumeration serves both for masks and for the finite box of states. -/
def vectors {α : Type} (values : List α) : (d : Nat) → List (Fin d → α)
  | 0 => [Fin.elim0]
  | d + 1 => values.flatMap fun b =>
      (vectors values d).map fun s => Fin.cases (motive := fun _ => α) b s

theorem mem_vectors {α : Type} {values : List α} (x : Fin d → α)
    (h : ∀ i, x i ∈ values) : x ∈ vectors values d := by
  induction d with
  | zero =>
    rw [vectors, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨x 0, h 0, List.mem_map.mpr ⟨_, ih (fun i => x i.succ) (fun i => h i.succ), ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

def family (d j : Nat) : List (Fin d → Bool) :=
  (vectors [false, true] d).filter fun S => decide (Independent S ∧ card S = j)

theorem mem_family {S : Fin d → Bool} {j : Nat} :
    S ∈ family d j ↔ Independent S ∧ card S = j := by
  have h : S ∈ vectors [false, true] d := mem_vectors S (by intro i; cases S i <;> simp)
  simp [family, h]

/-- Both extrema have value zero by convention when the family is empty. -/
def Lj (j : Nat) (x : Fin d → Int) : Int :=
  ((family d j).map (fun S => cost S x)).min?.getD 0

def Uj (j : Nat) (x : Fin d → Int) : Int :=
  ((family d j).map (fun S => cost S x)).max?.getD 0

theorem Lj_attained {j : Nat} (x : Fin d → Int) (h : family d j ≠ []) :
    ∃ S ∈ family d j, cost S x = Lj j x := by
  have ne : (family d j).map (fun S => cost S x) ≠ [] :=
    fun e => h (List.map_eq_nil_iff.mp e)
  rw [Lj, List.min?_eq_some_min ne]
  exact List.mem_map.mp (List.min_mem ne)

theorem Lj_le_cost {j : Nat} (x : Fin d → Int) {S : Fin d → Bool} (h : S ∈ family d j) :
    Lj j x ≤ cost S x := by
  have ha : cost S x ∈ (family d j).map (fun W => cost W x) :=
    List.mem_map.mpr ⟨S, h, rfl⟩
  rw [Lj, List.min?_eq_some_min (List.ne_nil_of_mem ha)]
  exact List.min_le_of_mem ha

theorem Lj_mono (j : Nat) (x : Fin d → Int) : Lj j x ≤ Lj j (T x) := by
  by_cases h : family d j = []
  · simp [Lj, h]
  obtain ⟨S, hs, he⟩ := Lj_attained (T x) h
  obtain ⟨hi, hj⟩ := mem_family.mp hs
  obtain ⟨W, hw, hwj, hle⟩ := T_pullback x S hi hj
  rw [← he]
  exact Int.le_trans (Lj_le_cost x (mem_family.mpr ⟨hw, hwj⟩)) hle

theorem Lj_iter (j : Nat) (x : Fin d → Int) (n : Nat) :
    Lj j x ≤ Lj j (iter T n x) := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.le_trans ih (Lj_mono j _)

theorem Lj_periodic (j : Nat) {x : Fin d → Int} (hx : Periodic T x) :
    Lj j (T x) = Lj j x := by
  obtain ⟨p,hp,he⟩ := hx
  have h := Lj_iter j (T x) (p-1)
  have hr : iter T (p-1) (T x) = x := by
    change iter T (p-1) (iter T 1 x) = x
    rw [← iter_add, Nat.sub_add_cancel hp, he]
  rw [hr] at h
  exact Int.le_antisymm h (Lj_mono j x)

/-! ### Strict witnesses on a five-cycle -/

theorem strict_L :
    ∃ x : Fin 5 → Int, Lj 2 x < Lj 2 (T x) := by
  exact ⟨fun i => [0, 0, 3, 2, 1][i.val]'i.isLt, by decide⟩

theorem U_increases :
    ∃ x : Fin 5 → Int, Uj 2 x < Uj 2 (T x) := by
  exact ⟨fun i => [1, 1, 0, 0, 0][i.val]'i.isLt, by decide⟩

theorem U_decreases :
    ∃ x : Fin 5 → Int, Uj 2 (T x) < Uj 2 x := by
  exact ⟨fun i => [2, 1, 1, 0, 0][i.val]'i.isLt, by decide⟩

end Flow

namespace Flow

/-! ## A finite box for every integer orbit -/

variable {d : Nat}

def floor (x : Fin d → Int) : Int := ((List.finRange d).map x).min?.getD 0

theorem floor_le (x : Fin d → Int) (i : Fin d) : floor x ≤ x i := by
  have h : x i ∈ (List.finRange d).map x := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  rw [floor, List.min?_eq_some_min (List.ne_nil_of_mem h)]
  exact List.min_le_of_mem h

theorem floor_attained (hd : 0 < d) (x : Fin d → Int) : ∃ i, x i = floor x := by
  have ne : (List.finRange d).map x ≠ [] :=
    fun e => List.ne_nil_of_mem (List.mem_finRange (⟨0, hd⟩ : Fin d)) (List.map_eq_nil_iff.mp e)
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (List.min_mem ne)
  rw [floor, List.min?_eq_some_min ne]
  exact ⟨i, hi⟩

theorem total_single (i : Fin d) (z : Int) :
    total (fun k => if k = i then z else 0) = z := by
  have aux (l : List (Fin d)) (hl : l.Nodup) :
      (l.map (fun k => if k = i then z else 0)).sum = if i ∈ l then z else 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
      by_cases e : a = i
      · subst a
        simp [ih ht, ha]
      · simp [ih ht, e, Ne.symm e]
  simpa [total] using aux (List.finRange d) (List.nodup_finRange d)

theorem cost_floor (x : Fin d → Int) (S : Fin d → Bool) :
    card S * floor x ≤ cost S x := by
  unfold card cost total
  induction List.finRange d with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, Int.add_mul]
    apply Int.add_le_add _ ih
    cases hi : S i <;> simp [floor_le]

theorem Lj_one (hd : 2 ≤ d) (x : Fin d → Int) : Lj 1 x = floor x := by
  obtain ⟨i, hi⟩ := floor_attained (by omega) x
  let S := fun k => decide (k = i)
  have hs : S ∈ family d 1 := by
    apply mem_family.mpr
    constructor
    · intro k hk
      have e : k = i := of_decide_eq_true hk
      subst k
      have hne : next i ≠ i := by
        rw [Ne, Fin.ext_iff]
        unfold next
        split <;> dsimp only <;> omega
      simp [S, hne]
    · simpa [S, card, cost] using total_single i 1
  apply Int.le_antisymm
  · have hc := Lj_le_cost x hs
    have he : cost S x = x i := by
      refine Eq.trans ?_ (total_single i (x i))
      unfold cost
      congr 1
      funext k
      by_cases e : k = i <;> simp [S, e]
    rw [he, hi] at hc
    exact hc
  · obtain ⟨W, hw, he⟩ := Lj_attained x (List.ne_nil_of_mem hs)
    have hh := cost_floor x W
    rw [(mem_family.mp hw).2, he] at hh
    simpa using hh

theorem floor_mono (x : Fin d → Int) : floor x ≤ floor (T x) := by
  by_cases hd : 2 ≤ d
  · simpa only [Lj_one hd] using Lj_mono 1 x
  · have he : T x = x := by
      funext i
      have h₁ : next i = i := by omega
      have h₂ : prev i = i := by omega
      rw [T, h₁, h₂, split_site]
    rw [he]
    exact Int.le_refl _

theorem total_constant (d : Nat) (m : Int) :
    total (fun _ : Fin d => m) = d * m := by
  have aux (l : List (Fin d)) : (l.map (fun _ => m)).sum = l.length * m := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Int.add_mul, Int.add_comm]
  simpa [total] using aux (List.finRange d)

theorem orbit_mass (x : Fin d → Int) (n : Nat) : total (iter T n x) = total x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ, mass, ih]

theorem orbit_floor (x : Fin d → Int) (n : Nat) : floor x ≤ floor (iter T n x) := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.le_trans ih (floor_mono (iter T n x))

theorem orbit_bounds (x : Fin d → Int) (n : Nat) (i : Fin d) :
    floor x ≤ iter T n x i ∧ iter T n x i ≤ total x - ((d : Int) - 1) * floor x := by
  have h (k : Fin d) : floor x ≤ iter T n x k :=
    Int.le_trans (orbit_floor x n) (floor_le _ k)
  refine ⟨h i, ?_⟩
  have hsum : total (fun k => floor x + (if k = i then iter T n x i - floor x else 0))
      ≤ total (iter T n x) := by
    apply total_le
    intro k
    by_cases e : k = i
    · subst k
      simp
      omega
    · simpa [e] using h k
  rw [total_add, total_constant, total_single, orbit_mass] at hsum
  rw [Int.sub_mul, Int.one_mul]
  omega

def box (d : Nat) (lo hi : Int) : List (Fin d → Int) :=
  vectors ((List.range (hi - lo + 1).toNat).map (fun k : Nat => lo + (k : Int))) d

theorem orbit_in_box (x : Fin d → Int) (n : Nat) :
    iter T n x ∈ box d (floor x) (total x - ((d : Int) - 1) * floor x) := by
  apply mem_vectors
  intro i
  have h := orbit_bounds x n i
  apply List.mem_map.mpr
  refine ⟨(iter T n x i - floor x).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

/-- If no state returns, times 0 through the length of the list give
more distinct states than the list contains. -/
theorem finite_orbit {α : Type} (f : α → α) (x : α) (states : List α)
    (h : ∀ n, iter f n x ∈ states) : ∃ n, Periodic f (iter f n x) := by
  apply Classical.byContradiction
  intro hn
  let y := fun n => iter f n x
  have earlier (m n : Nat) (hlt : m < n) : y m ≠ y n := by
    intro e
    apply hn
    refine ⟨m, n - m, by omega, ?_⟩
    rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    exact e.symm
  have inj (m n : Nat) (hne : m ≠ n) : y m ≠ y n := by
    by_cases hlt : m < n
    · exact earlier m n hlt
    · exact Ne.symm (earlier n m (by omega))
  let times := List.range (states.length + 1)
  have distinct : (times.map y).Nodup := List.Pairwise.map y inj List.nodup_range
  have sub : times.map y ⊆ states := by
    intro a ha
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha
    exact h n
  have bad := distinct.length_le_of_subset sub
  simp [times] at bad
  omega

theorem integer_periodic (x : Fin d → Int) : ∃ n, Periodic T (iter T n x) :=
  finite_orbit T x _ (orbit_in_box x)

/-! ## Positive denominators, chosen independently at each site

Fractions need not be reduced. Equality of values always means equality
of the cross products. Each binary operation first aligns denominators.
-/

structure Fraction where
  num : Int
  den : Int
  pos : 0 < den

def sameValue (a b : Fraction) : Prop := a.num * b.den = b.num * a.den

def combine (g : Int → Int → Int) (a b : Fraction) : Fraction :=
  ⟨g (a.num * b.den) (b.num * a.den), a.den * b.den, Int.mul_pos a.pos b.pos⟩

def excess (a b : Int) := max (a - b) 0

def rationalT (x : Fin d → Fraction) (i : Fin d) : Fraction :=
  combine (· + ·)
    (combine min (x (next i)) (x (next (next i))))
    (combine excess (x (prev i)) (x i))

def Scaled (m : Int) (a : Fraction) (u : Int) : Prop := m * a.num = a.den * u

theorem combine_scaled {m u w : Int} (hm : 0 < m) {a b : Fraction}
    (hu : Scaled m a u) (hw : Scaled m b w)
    (g : Int → Int → Int) (hg : ∀ c, 0 < c → ∀ p q, c * g p q = g (c*p) (c*q)) :
    Scaled m (combine g a b) (g u w) := by
  unfold Scaled at hu hw ⊢
  simp only [combine, hg m hm, hg _ (Int.mul_pos a.pos b.pos)]
  rw [← Int.mul_assoc m a.num, hu, ← Int.mul_assoc m b.num, hw]
  congr 1 <;> grind

theorem rationalT_scaled {m : Int} (hm : 0 < m) {x : Fin d → Fraction} {z : Fin d → Int}
    (h : ∀ i, Scaled m (x i) (z i)) (i : Fin d) :
    Scaled m (rationalT x i) (T z i) := by
  have hmin (c : Int) (hc : 0 < c) (p q : Int) :
      c * min p q = min (c*p) (c*q) := by
    rcases Int.le_total p q with h | h
    · rw [Int.min_eq_left h, Int.min_eq_left ((Int.mul_le_mul_left hc).mpr h)]
    · rw [Int.min_eq_right h, Int.min_eq_right ((Int.mul_le_mul_left hc).mpr h)]
  have hex (c : Int) (hc : 0 < c) (p q : Int) :
      c * excess p q = excess (c*p) (c*q) := by
    unfold excess
    rcases Int.le_total p q with h | h
    · have := (Int.mul_le_mul_left hc).mpr h
      rw [Int.max_eq_right (by omega), Int.max_eq_right (by omega), Int.mul_zero]
    · have := (Int.mul_le_mul_left hc).mpr h
      rw [Int.max_eq_left (by omega), Int.max_eq_left (by omega), Int.mul_sub]
  have low := combine_scaled hm (h (next i)) (h (next (next i))) min hmin
  have high := combine_scaled hm (h (prev i)) (h i) excess hex
  simpa only [next_prev, rationalT, T, u, v, excess] using
    combine_scaled hm low high (· + ·) (fun c _ p q => Int.mul_add c p q)

/-- The product of the starting denominators works at every time. -/
theorem common_scale (x : Fin d → Fraction) :
    ∃ m : Int, 0 < m ∧ ∃ z : Fin d → Int, ∀ i, Scaled m (x i) (z i) := by
  let den := fun i => (x i).den
  let m := ((List.finRange d).map den).prod
  have pos (l : List (Fin d)) : 0 < (l.map den).prod := by
    induction l with
    | nil => simp
    | cons i l ih => exact Int.mul_pos (x i).pos ih
  refine ⟨m, pos _, fun i => (m / (x i).den) * (x i).num, ?_⟩
  intro i
  obtain ⟨s, t, e⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  have he : m = (x i).den * ((s.map den).prod * (t.map den).prod) := by
    unfold m
    rw [e, List.map_append, List.prod_append, List.map_cons, List.prod_cons, Int.mul_left_comm]
  unfold Scaled
  have hn := (x i).pos
  dsimp only
  rw [Int.ediv_eq_of_eq_mul_right (by omega) he, ← Int.mul_assoc (x i).den, ← he]

theorem rational_orbit_scaled {m : Int} (hm : 0 < m) {x : Fin d → Fraction} {z : Fin d → Int}
    (h : ∀ i, Scaled m (x i) (z i)) (n : Nat) (i : Fin d) :
    Scaled m (iter rationalT n x i) (iter T n z i) := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih => exact rationalT_scaled hm ih i

theorem scaled_same_iff {m u w : Int} (hm : 0 < m) {a b : Fraction}
    (ha : Scaled m a u) (hb : Scaled m b w) : sameValue a b ↔ u = w := by
  unfold sameValue
  unfold Scaled at ha hb
  rw [← Int.mul_eq_mul_left_iff (show m ≠ 0 by omega),
      ← Int.mul_assoc, ha, ← Int.mul_assoc m b.num, hb,
      Int.mul_right_comm, Int.mul_right_comm b.den, Int.mul_comm b.den]
  have hn := Int.mul_pos a.pos b.pos
  exact Int.mul_eq_mul_left_iff (by omega)

theorem rational_return_iff {m : Int} (hm : 0 < m) {x : Fin d → Fraction} {z : Fin d → Int}
    (h : ∀ i, Scaled m (x i) (z i)) (n t : Nat) :
    (∀ i, sameValue (iter rationalT n x i) (iter rationalT t x i)) ↔
      iter T n z = iter T t z := by
  rw [funext_iff]
  exact forall_congr' fun i =>
    scaled_same_iff hm (rational_orbit_scaled hm h n i) (rational_orbit_scaled hm h t i)

theorem rational_periodic_iff {m : Int} (hm : 0 < m) {x : Fin d → Fraction} {z : Fin d → Int}
    (h : ∀ i, Scaled m (x i) (z i)) (n : Nat) :
    (∃ p : Nat, 0 < p ∧ ∀ k i,
      sameValue (iter rationalT (n+k+p) x i) (iter rationalT (n+k) x i)) ↔
      Periodic T (iter T n z) := by
  constructor
  · rintro ⟨p, hp, he⟩
    refine ⟨p, hp, ?_⟩
    rw [← iter_add, Nat.add_comm]
    exact (rational_return_iff hm h (n+p) n).mp (he 0)
  · rintro ⟨p, hp, he⟩
    refine ⟨p, hp, ?_⟩
    intro k
    rw [rational_return_iff hm h, show n+k+p = k+(p+n) by omega, iter_add,
        iter_add T p n, he, ← iter_add, Nat.add_comm]

theorem rational_periodic (x : Fin d → Fraction) :
    ∃ n p : Nat, 0 < p ∧ ∀ k i,
      sameValue (iter rationalT (n+k+p) x i) (iter rationalT (n+k) x i) := by
  obtain ⟨m, hm, z, hz⟩ := common_scale x
  obtain ⟨n, hn⟩ := integer_periodic z
  exact ⟨n, (rational_periodic_iff hm hz n).mpr hn⟩

end Flow

namespace Flow

/-! ## Transfer between two sites on the seven-cycle -/

def word7 (a b c d e f g : Int) (i : Fin 7) : Int :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

theorem A_word7 (a b c d e f g : Int) :
    A (word7 a b c d e f g) =
      word7 (max (a-b) 0 + min c d) (max (b-c) 0 + min d e)
        (max (c-d) 0 + min e f) (max (d-e) 0 + min f g)
        (max (e-f) 0 + min g a) (max (f-g) 0 + min a b)
        (max (g-a) 0 + min b c) := by
  funext i
  rw [A_apply]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def siphon (a P b Q e H : Int) := word7 a P b Q e 0 H

def siphonOne (a P b Q e H : Int) :=
  word7 b (P-b+e) 0 (Q-e) (a+e) a (H-a+b)

def siphonTwo (a P b Q e H : Int) :=
  word7 0 (P-b+a+2*e) a (Q-2*e) (b+e) b (H-a)

def SiphonDomain (a P b Q e H : Int) : Prop :=
  0 < e ∧ e ≤ a ∧ a + 2*e ≤ b ∧ 2*b ≤ P ∧ b ≤ Q ∧ a+b ≤ H

section
variable {a P b Q e H : Int}

theorem siphon_first (h : SiphonDomain a P b Q e H) :
    A (siphon a P b Q e H) = siphonOne a P b Q e H := by
  unfold SiphonDomain at h
  rw [siphon, A_word7, siphonOne]
  congr 1 <;> omega

theorem siphon_second (h : SiphonDomain a P b Q e H) :
    A (siphonOne a P b Q e H) = siphonTwo a P b Q e H := by
  unfold SiphonDomain at h
  rw [siphonOne, A_word7, siphonTwo]
  congr 1 <;> omega

theorem siphon_third (h : SiphonDomain a P b Q e H) :
    A (siphonTwo a P b Q e H) =
      siphon a (P + min (3*e) (Q-b)) b (Q - min (3*e) (Q-b)) e H := by
  unfold SiphonDomain at h
  rw [siphonTwo, A_word7, siphon]
  congr 1 <;> omega

theorem siphon_three (h : SiphonDomain a P b Q e H) :
    iter A 3 (siphon a P b Q e H) =
      siphon a (P + min (3*e) (Q-b)) b (Q - min (3*e) (Q-b)) e H := by
  change A (A (A (siphon a P b Q e H))) = _
  rw [siphon_first h, siphon_second h, siphon_third h]

/-- The total amount transferred in the first k groups of three steps. -/
def transferred (b Q e : Int) (k : Nat) : Int := min (↑k * (3*e)) (Q-b)

theorem siphon_preserved (h : SiphonDomain a P b Q e H) (k : Nat) :
    SiphonDomain a (P + transferred b Q e k) b (Q - transferred b Q e k) e H := by
  unfold SiphonDomain at *
  unfold transferred
  have hx : 0 ≤ (k : Int) * (3*e) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem siphon_iter (h : SiphonDomain a P b Q e H) (k : Nat) :
    iter A (3*k) (siphon a P b Q e H) =
      siphon a (P + transferred b Q e k) b (Q - transferred b Q e k) e H := by
  induction k with
  | zero =>
    have hz : transferred b Q e 0 = 0 := by
      unfold SiphonDomain at h
      simp only [transferred, Int.natCast_zero, Int.zero_mul]
      omega
    simp [hz]
  | succ k ih =>
    rw [show 3 * (k+1) = 3 + 3*k by omega, iter_add, ih, siphon_three (siphon_preserved h k)]
    unfold SiphonDomain at h
    simp only [transferred, Int.natCast_succ, Int.add_mul, Int.one_mul]
    congr 1 <;> omega

/-- The ceiling of (Q-b)/(3e), using only integer division. -/
def siphonCount (b Q e : Int) : Nat := ((Q-b + 3*e - 1) / (3*e)).toNat

theorem siphonCount_le (he : 0 < e) (k : Nat) :
    siphonCount b Q e ≤ k ↔ Q-b ≤ (k : Int) * (3*e) := by
  unfold siphonCount
  have := Int.ediv_le_iff_le_mul (x := Q-b + 3*e - 1) (y := ↑k) (k := 3*e) (by omega)
  omega

theorem siphon_phase_two (h : SiphonDomain a P b Q e H) (k : Nat) :
    iter A (3*k + 2) (siphon a P b Q e H) =
      siphonTwo a (P + transferred b Q e k) b (Q - transferred b Q e k) e H := by
  rw [iter_succ, iter_succ, siphon_iter h,
      siphon_first (siphon_preserved h k), siphon_second (siphon_preserved h k)]

theorem Periodic.later {α : Type} {f : α → α} {x : α} (h : Periodic f x) (m : Nat) :
    Periodic f (iter f m x) := by
  obtain ⟨p, hp, heq⟩ := h
  refine ⟨p, hp, ?_⟩
  rw [← iter_add, Nat.add_comm, iter_add, heq]

theorem siphon_at_end (h : SiphonDomain a P b Q e H) :
    iter A 3 (iter A (3 * siphonCount b Q e) (siphon a P b Q e H)) =
      iter A (3 * siphonCount b Q e) (siphon a P b Q e H) := by
  let k := siphonCount b Q e
  have hx : Q-b ≤ (k : Int) * (3*e) := (siphonCount_le h.1 k).mp (Nat.le_refl k)
  rw [siphon_iter h, siphon_three (siphon_preserved h k)]
  have hzero : min (3*e) (Q - transferred b Q e k - b) = 0 := by
    have := h.1
    unfold transferred
    omega
  rw [hzero, Int.add_zero, Int.sub_zero]

/-- Before the transfer finishes, the value at site 1 in phase two is
strictly smaller than every later value in that phase. -/
theorem siphon_increase (h : SiphonDomain a P b Q e H) {k l : Nat}
    (hk : k < siphonCount b Q e) (hkl : k < l) :
    iter A (3*k + 2) (siphon a P b Q e H) 1 <
      iter A (3*l + 2) (siphon a P b Q e H) 1 := by
  rw [siphon_phase_two h, siphon_phase_two h]
  change P + transferred b Q e k - b + a + 2*e <
    P + transferred b Q e l - b + a + 2*e
  have hgap := siphonCount_le (b := b) (Q := Q) h.1 k
  have he := h.1
  have hmul : (k : Int) * (3*e) < (l : Int) * (3*e) :=
    Int.mul_lt_mul_of_pos_right (by omega) (by omega)
  unfold transferred
  omega

/-- The exact first time that the trajectory enters a cycle. -/
theorem siphon_transient (h : SiphonDomain a P b Q e H) (n : Nat) :
    Periodic A (iter A n (siphon a P b Q e H)) ↔ 3 * siphonCount b Q e ≤ n := by
  constructor
  · intro hper
    apply Decidable.byContradiction
    intro hn
    let k := n/3
    have hk : k < siphonCount b Q e := by omega
    have hlate := hper.later (3*k + 2 - n)
    rw [← iter_add, Nat.sub_add_cancel (show n ≤ 3*k + 2 by omega)] at hlate
    obtain ⟨p, hp, heq⟩ := hlate
    have hrecur : iter A (3*(k+p) + 2) (siphon a P b Q e H) =
        iter A (3*k + 2) (siphon a P b Q e H) := by
      rw [show 3*(k+p) + 2 = p + (p + (p + (3*k + 2))) by omega,
          iter_add, iter_add, iter_add, heq, heq, heq]
    have hincr := siphon_increase h hk (l := k+p) (by omega)
    rw [hrecur] at hincr
    exact Int.lt_irrefl _ hincr
  · intro hn
    have hp : Periodic A (iter A (3 * siphonCount b Q e) (siphon a P b Q e H)) :=
      ⟨3, by decide, siphon_at_end h⟩
    have hlate := hp.later (n - 3 * siphonCount b Q e)
    rwa [← iter_add, Nat.sub_add_cancel hn] at hlate

end

end Flow

namespace Flow

theorem siphon_transient_T {a P b Q e H : Int} (h : SiphonDomain a P b Q e H) (n : Nat) :
    Periodic T (iter T n (siphon a P b Q e H)) ↔ 3 * siphonCount b Q e ≤ n :=
  (periodic_frame _ n).trans (siphon_transient h n)

end Flow

namespace Flow

/-- Units may be chosen so that the six siphon parameters are integers.
The time at which the rational orbit first becomes periodic is unchanged. -/
theorem rational_siphon_transient {a P b Q e H m : Int} (h : SiphonDomain a P b Q e H)
    (hm : 0 < m) {x : Fin 7 → Fraction} (hx : ∀ i, Scaled m (x i) (siphon a P b Q e H i))
    (n : Nat) :
    (∃ p : Nat, 0 < p ∧ ∀ k i,
      sameValue (iter rationalT (n+k+p) x i) (iter rationalT (n+k) x i)) ↔
      3 * siphonCount b Q e ≤ n :=
  (rational_periodic_iff hm hx n).trans (siphon_transient_T h n)

end Flow

namespace Quadratic

/-! ## The order on a + b sqrt(17)

The larger term in absolute value decides the sign. The descent in
norm_zero rules out a nonzero tie. The order is specified by its
positive elements, with lt17 x y defined by positivity of y - x.
-/

abbrev ZSqrt17 := Int × Int
def add (x y : ZSqrt17) : ZSqrt17 := (x.1 + y.1, x.2 + y.2)
def sub (x y : ZSqrt17) : ZSqrt17 := (x.1 - y.1, x.2 - y.2)
def mul (x y : ZSqrt17) : ZSqrt17 :=
  (x.1*y.1 + 17*x.2*y.2, x.1*y.2 + x.2*y.1)

def pos17 (x : ZSqrt17) : Prop :=
  (0 < x.1 ∧ 17*x.2*x.2 < x.1*x.1) ∨ (0 < x.2 ∧ x.1*x.1 < 17*x.2*x.2)

instance (x : ZSqrt17) : Decidable (pos17 x) := by unfold pos17; infer_instance

theorem add_comm (x y : ZSqrt17) : add x y = add y x := by
  apply Prod.ext <;> simp only [add] <;> omega

theorem add_assoc (x y z : ZSqrt17) : add (add x y) z = add x (add y z) := by
  apply Prod.ext <;> simp only [add] <;> omega

theorem add_zero (x : ZSqrt17) : add x (0, 0) = x := by
  apply Prod.ext <;> simp [add]

theorem add_sub (x y : ZSqrt17) : add x (sub y x) = y := by
  apply Prod.ext <;> simp only [add, sub] <;> omega

theorem mul_comm (x y : ZSqrt17) : mul x y = mul y x := by
  apply Prod.ext <;> simp only [mul] <;> grind

theorem mul_assoc (x y z : ZSqrt17) : mul (mul x y) z = mul x (mul y z) := by
  apply Prod.ext <;> simp only [mul] <;> grind

theorem mul_one (x : ZSqrt17) : mul x (1, 0) = x := by
  apply Prod.ext <;> simp [mul]

theorem mul_add (x y z : ZSqrt17) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply Prod.ext <;> simp only [add, mul] <;> grind

theorem not_pos_zero : ¬ pos17 (0, 0) := by decide

theorem not_pos_neg {x : ZSqrt17} (hx : pos17 x) : ¬ pos17 (sub (0, 0) x) := by
  simp only [pos17, sub, Int.zero_sub, Int.mul_neg, Int.neg_mul, Int.neg_neg] at *
  omega

/-- The factor 4 + sqrt(17) reverses the sign of the norm. -/
def turn (x : ZSqrt17) : ZSqrt17 := (4*x.1 + 17*x.2, x.1 + 4*x.2)

theorem norm_turn (x : ZSqrt17) :
    (turn x).1 * (turn x).1 - 17 * (turn x).2 * (turn x).2 =
      17 * x.2 * x.2 - x.1 * x.1 := by
  simp only [turn]
  grind

theorem sq_nonneg (a : Int) : 0 ≤ a*a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- A putative nonzero solution would give another with smaller second coordinate. -/
theorem norm_zero (a b : Int) (h : a*a = 17*b*b) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simp at h
    by_cases ha : 0 < a
    · have := Int.mul_pos ha ha; omega
    by_cases hn : a < 0
    · have := Int.mul_pos_of_neg_of_neg hn hn; omega
    omega
  let u : Int := a.natAbs
  let v : Int := b.natAbs
  have hu : u * u = a * a := by
    unfold u
    rw [← Int.natCast_mul, Int.natAbs_mul_self]
  have hv : v * v = b * b := by
    unfold v
    rw [← Int.natCast_mul, Int.natAbs_mul_self]
  have u0 : 0 ≤ u := Int.natCast_nonneg _
  have v0 : 0 < v := by unfold v; omega
  have vv := Int.mul_pos v0 v0
  have lo : 0 < (u-3*v)*(u+3*v) := by grind
  have hi : 0 < (5*v-u)*(5*v+u) := by grind
  have hlo := Int.pos_of_mul_pos_left lo (by omega)
  have hhi := Int.pos_of_mul_pos_left hi (by omega)
  have hp : (4*u - 17*v)*(4*u - 17*v) = 17*(u-4*v)*(u-4*v) := by grind
  have smaller : (u-4*v).natAbs < b.natAbs := by unfold v at *; omega
  have bad := norm_zero _ _ hp
  omega
termination_by b.natAbs

theorem sign_cases (x : ZSqrt17) :
    pos17 x ∨ x = (0, 0) ∨ pos17 (sub (0, 0) x) := by
  rcases x with ⟨a,b⟩
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  by_cases h : a*a = 17*b*b
  · obtain ⟨rfl,rfl⟩ := norm_zero a b h
    exact .inr (.inl rfl)
  simp only [pos17, sub, Int.zero_sub, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  have h17 : 0 ≤ 17*b*b := by grind
  have ha0 : a = 0 → a*a = 0 := by intro hz; simp [hz]
  have hb0 : b = 0 → 17*b*b = 0 := by intro hz; simp [hz]
  omega

theorem pos_turn {x : ZSqrt17} (hx : pos17 x) : pos17 (turn x) := by
  rcases x with ⟨a,b⟩
  have norm := norm_turn (a,b)
  simp only [pos17, turn] at *
  rcases hx with ⟨ha,h⟩ | ⟨hb,h⟩
  · right
    have bb := sq_nonneg b
    have hprod : 0 < (a+4*b)*(a-4*b) := by grind
    have hs : 0 < a+4*b := by
      by_cases haux : 0 < a-4*b
      · exact Int.pos_of_mul_pos_left hprod haux
      omega
    exact ⟨hs, by omega⟩
  · left
    have bb := sq_nonneg b
    have hprod : 0 < (4*a+17*b)*(17*b-4*a) := by grind
    have hs : 0 < 4*a+17*b := by
      by_cases haux : 0 < 17*b-4*a
      · exact Int.pos_of_mul_pos_left hprod haux
      omega
    exact ⟨hs, by omega⟩

theorem turn_pos_iff (x : ZSqrt17) : pos17 (turn x) ↔ pos17 x := by
  refine ⟨fun hx => ?_, pos_turn⟩
  rcases sign_cases x with h | h | h
  · exact h
  · subst x; exact (not_pos_zero hx).elim
  have hneg := pos_turn h
  rw [show turn (sub (0, 0) x) = sub (0, 0) (turn x) by
    apply Prod.ext <;> simp only [turn, sub] <;> omega] at hneg
  exact (not_pos_neg hx hneg).elim

/-- Outside the open first quadrant, the second coefficient shrinks in
absolute value whenever the next pair is still outside. -/
def distance (x : ZSqrt17) : Nat :=
  if 0 < x.1 ∧ 0 < x.2 then 0 else x.2.natAbs + 1

theorem distance_turn {x : ZSqrt17} (hx : pos17 x) :
    distance (turn x) ≤ distance x ∧
    (distance (turn x) < distance x ∨ (0 < x.1 ∧ 0 < x.2)) := by
  have hy := pos_turn hx
  unfold distance
  by_cases h : 0 < (turn x).1 ∧ 0 < (turn x).2 <;>
    by_cases k : 0 < x.1 ∧ 0 < x.2 <;>
    simp [h,k] <;> simp only [pos17, turn] at * <;> omega

theorem quadrant {x : ZSqrt17} (ha : 0 < x.1) (hb : 0 < x.2) : pos17 x := by
  rcases sign_cases x with h | h | h
  · exact h
  · subst x; omega
  simp only [pos17, sub] at h
  omega

theorem positive_closure {x y : ZSqrt17} (hx : pos17 x) (hy : pos17 y) :
    pos17 (add x y) ∧ pos17 (mul x y) := by
  by_cases both : (0 < x.1 ∧ 0 < x.2) ∧ (0 < y.1 ∧ 0 < y.2)
  · obtain ⟨⟨ha,hb⟩,hc,hd⟩ := both
    constructor
    · apply quadrant <;> simp only [add] <;> omega
    · have ac := Int.mul_pos ha hc
      have ad := Int.mul_pos ha hd
      have bc := Int.mul_pos hb hc
      have bd := Int.mul_pos (show 0 < 17 * x.2 by omega) hd
      apply quadrant <;> simp only [mul] <;> omega
  have smaller : distance (turn x) + distance (turn y) < distance x + distance y := by
    have dx := distance_turn hx
    have dy := distance_turn hy
    omega
  obtain ⟨ha,hm⟩ := positive_closure (pos_turn hx) (pos_turn hy)
  rw [show add (turn x) (turn y) = turn (add x y) by
    apply Prod.ext <;> simp only [add, turn] <;> omega, turn_pos_iff] at ha
  rw [show mul (turn x) (turn y) = turn (turn (mul x y)) by
    apply Prod.ext <;> simp only [mul, turn] <;> grind,
    turn_pos_iff, turn_pos_iff] at hm
  exact ⟨ha,hm⟩
termination_by distance x + distance y

theorem pos_add {x y : ZSqrt17} (hx : pos17 x) (hy : pos17 y) :
    pos17 (add x y) := (positive_closure hx hy).1

theorem pos_mul {x y : ZSqrt17} (hx : pos17 x) (hy : pos17 y) :
    pos17 (mul x y) := (positive_closure hx hy).2

/-- The strict order on pairs is determined by the positive cone. -/
def lt17 (x y : ZSqrt17) : Prop := pos17 (sub y x)

theorem lt17_irrefl (x : ZSqrt17) : ¬ lt17 x x := by
  simpa [lt17, sub] using not_pos_zero

theorem lt17_trans {x y z : ZSqrt17} (h : lt17 x y) (k : lt17 y z) : lt17 x z := by
  unfold lt17 at *
  rw [show sub z x = add (sub y x) (sub z y) by
    apply Prod.ext <;> simp only [add, sub] <;> omega]
  exact pos_add h k

theorem lt17_trichotomy (x y : ZSqrt17) : lt17 x y ∨ x = y ∨ lt17 y x := by
  rcases sign_cases (sub y x) with h | h | h
  · exact .inl h
  · right; left
    simpa [h, add_zero] using add_sub x y
  rw [show sub (0, 0) (sub y x) = sub x y by
    apply Prod.ext <;> simp only [sub] <;> omega] at h
  exact .inr (.inr h)

theorem lt17_add (x y z : ZSqrt17) : lt17 (add z x) (add z y) ↔ lt17 x y := by
  unfold lt17
  rw [show sub (add z y) (add z x) = sub y x by
    apply Prod.ext <;> simp only [add, sub] <;> omega]

theorem lt17_mul {x y z : ZSqrt17} (hz : pos17 z) (h : lt17 x y) :
    lt17 (mul z x) (mul z y) := by
  unfold lt17
  rw [show sub (mul z y) (mul z x) = mul z (sub y x) by
    apply Prod.ext <;> simp only [mul, sub] <;> grind]
  exact pos_mul hz h

theorem lt17_int (a b : Int) : lt17 (a, 0) (b, 0) ↔ a < b := by
  simp only [lt17, pos17, sub, Int.sub_self, Int.mul_zero]
  constructor
  · omega
  intro h
  have hp : 0 < b-a := by omega
  exact .inl ⟨hp, Int.mul_pos hp hp⟩

theorem positive_root : pos17 (0, 1) ∧ mul (0, 1) (0, 1) = (17, 0) := by decide

/-- The square test also works in its single-comparison form. -/
theorem sign_rule (a b : Int) :
    pos17 (a, b) ↔ 0 < (if 17*b*b < a*a then a else b) := by
  by_cases h : a*a = 17*b*b
  · obtain ⟨rfl,rfl⟩ := norm_zero a b h
    decide
  unfold pos17
  dsimp only
  split <;> omega

/-- Any total ring order in which the root is positive gives the same test. -/
theorem unique_sign (P : ZSqrt17 → Prop)
    (zero : ¬ P (0, 0)) (one : P (1, 0)) (root : P (0, 1))
    (total : ∀ x, P x ∨ x = (0, 0) ∨ P (sub (0, 0) x))
    (plus : ∀ x y, P x → P y → P (add x y))
    (times : ∀ x y, P x → P y → P (mul x y))
    (x : ZSqrt17) : pos17 x ↔ P x := by
  have integer (n : Nat) : P (↑n + 1, 0) := by
    induction n with
    | zero => exact one
    | succ n ih =>
      rw [show ((↑(n+1) : Int) + 1, (0 : Int)) = add (↑n + 1, 0) (1, 0) by
        apply Prod.ext <;> simp only [add] <;> omega]
      exact plus _ _ ih one
  have quadrantP (z : ZSqrt17) (ha : 0 < z.1) (hb : 0 < z.2) : P z := by
    have positive (a : Int) (h : 0 < a) : P (a, 0) := by
      have := integer (a-1).toNat
      rwa [show (↑(a-1).toNat : Int) + 1 = a by omega] at this
    have hp := plus _ _ (positive _ ha) (times _ _ (positive _ hb) root)
    simpa [add, mul] using hp
  have disjoint (z : ZSqrt17) (hp : P z) (hn : P (sub (0, 0) z)) : False :=
    zero ((add_sub z (0, 0)) ▸ plus _ _ hp hn)
  have forward (z : ZSqrt17) (hp : pos17 z) : P z := by
    induction z using (measure distance).wf.induction with
    | h z ih =>
      rcases (distance_turn hp).2 with hs | ⟨ha,hb⟩
      · have ht := ih _ hs (pos_turn hp)
        rcases total z with h | h | h
        · exact h
        · subst z; exact (not_pos_zero hp).elim
        have hn := times _ _ (quadrantP (4, 1) (by decide) (by decide)) h
        rw [show mul (4, 1) (sub (0, 0) z) = sub (0, 0) (turn z) by
          apply Prod.ext <;> simp only [sub, turn, mul] <;> omega] at hn
        exact (disjoint _ ht hn).elim
      · exact quadrantP z ha hb
  refine ⟨forward x, fun h => ?_⟩
  rcases sign_cases x with hp | hp | hp
  · exact hp
  · subst x; exact (zero h).elim
  exact (disjoint _ h (forward _ hp)).elim

end Quadratic

namespace Quadratic

open Flow

/-! ## A contracting orbit

A scale D denotes one unit. The two consecutive displacements s and t
satisfy 2t = (sqrt(17) - 3)s. The quadratic equation keeps all subsequent
displacements integral in this basis, without further rescaling.
-/

def twice (z : ZSqrt17) := add z z
def thrice (z : ZSqrt17) := add z (twice z)
def neg (z : ZSqrt17) := sub (0, 0) z
def factor : ZSqrt17 := (-3, 1)
def linked (s t : ZSqrt17) : Prop := twice t = mul factor s
def small (D s : ZSqrt17) : Prop :=
  pos17 s ∧ (D = twice (twice s) ∨ lt17 (twice (twice s)) D)

def advance (p : ZSqrt17 × ZSqrt17) : ZSqrt17 × ZSqrt17 :=
  (p.2, sub (twice p.1) (thrice p.2))

def disp (s t : ZSqrt17) (n : Nat) := (iter advance n (s, t)).1

local macro "pair_arith" : tactic =>
  `(tactic| (apply Prod.ext <;>
    simp only [twice, thrice, neg, add, sub, factor, mul] <;> omega))

theorem half_pos {x : ZSqrt17} (h : pos17 (twice x)) : pos17 x := by
  rcases sign_cases x with hp | hp | hp
  · exact hp
  · subst x; exact (not_pos_zero h).elim
  have hn := pos_add hp hp
  rw [show add (sub (0, 0) x) (sub (0, 0) x) = sub (0, 0) (twice x) by pair_arith] at hn
  exact (not_pos_neg h hn).elim

theorem contracts {s t : ZSqrt17} (hs : pos17 s) (h : linked s t) :
    pos17 t ∧ lt17 t s := by
  constructor
  · apply half_pos
    rw [h]
    exact pos_mul (by decide) hs
  · apply half_pos
    rw [show twice (sub s t) = sub (twice s) (twice t) by pair_arith, h,
        show sub (twice s) (mul factor s) = mul (5, -1) s by pair_arith]
    exact pos_mul (by decide) hs

theorem linked_next {s t : ZSqrt17} (h : linked s t) :
    linked t (sub (twice s) (thrice t)) := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [twice, add, mul, factor] at h₁ h₂
  unfold linked
  pair_arith

theorem small_next {D s t : ZSqrt17} (hs : small D s) (h : linked s t) : small D t := by
  obtain ⟨ht,hd⟩ := contracts hs.1 h
  have hp := pos_add hd hd
  have hq : lt17 (twice (twice t)) (twice (twice s)) := by
    unfold lt17 at hd ⊢
    rw [show sub (twice (twice s)) (twice (twice t)) =
        add (add (sub s t) (sub s t)) (add (sub s t) (sub s t)) by pair_arith]
    exact pos_add hp hp
  refine ⟨ht, .inr ?_⟩
  rcases hs.2 with he | he
  · rwa [he]
  exact lt17_trans hq he

theorem disp_recurrence (s t : ZSqrt17) (n : Nat) :
    disp s t (n+2) = sub (twice (disp s t n)) (thrice (disp s t (n+1))) := rfl

theorem disp_invariant {D s t : ZSqrt17} (hs : small D s) (h : linked s t) (n : Nat) :
    small D (disp s t n) ∧ linked (disp s t n) (disp s t (n+1)) := by
  induction n with
  | zero => exact ⟨hs, h⟩
  | succ n ih => exact ⟨small_next ih.1 ih.2, linked_next ih.2⟩

theorem contraction {D s t : ZSqrt17} (hs : small D s) (h : linked s t) (n : Nat) :
    pos17 (disp s t n) ∧ lt17 (disp s t (n+1)) (disp s t n) ∧
    twice (disp s t (n+1)) = mul (-3, 1) (disp s t n) := by
  obtain ⟨ha,hb⟩ := disp_invariant hs h n
  exact ⟨ha.1, (contracts ha.1 hb).2, hb⟩

theorem room {D s : ZSqrt17} (hs : small D s) : pos17 (sub D (thrice s)) := by
  rcases hs.2 with he | he
  · rw [he, show sub (twice (twice s)) (thrice s) = s by pair_arith]
    exact hs.1
  rw [show sub D (thrice s) = add (sub D (twice (twice s))) s by pair_arith]
  exact pos_add he hs.1

theorem scale_pos {D s : ZSqrt17} (hs : small D s) : pos17 D := by
  have hh := pos_add (room hs) (pos_add hs.1 (pos_add hs.1 hs.1))
  rwa [show add (sub D (thrice s)) (add s (add s s)) = D by pair_arith] at hh

def low (a b : ZSqrt17) := if pos17 (sub a b) then b else a

theorem low_right {a b z : ZSqrt17} (h : pos17 z) (he : sub a b = z) : low a b = b :=
  ite_eq_left (he.symm ▸ h)

theorem low_left {a b z : ZSqrt17} (h : pos17 z) (he : sub b a = z) : low a b = a := by
  apply ite_eq_right
  rw [show sub a b = neg (sub b a) by pair_arith, he]
  exact not_pos_neg h

theorem low_tie (a : ZSqrt17) : low a a = a := by simp [low]

abbrev State := Fin 7 → ZSqrt17

def u17 (x : State) (i : Fin 7) := low (x i) (x (next i))
def v17 (x : State) (i : Fin 7) := sub (x i) (u17 x i)
def T17 (x : State) (i : Fin 7) := add (u17 x (next i)) (v17 x (prev i))
def A17 (x : State) := L (T17 x)

theorem rotate17 (x : State) : T17 (L x) = L (T17 x) := by
  funext i
  simp [L, T17, u17, v17]

def seven (a b c d e f g : ZSqrt17) (i : Fin 7) : ZSqrt17 :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

def entry (a b c d : ZSqrt17) := add (low c d) (sub a (low a b))

theorem step_seven (a b c d e f g : ZSqrt17) :
    A17 (seven a b c d e f g) =
      seven (entry a b c d) (entry b c d e) (entry c d e f) (entry d e f g)
        (entry e f g a) (entry f g a b) (entry g a b c) := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def X0 (D s t : ZSqrt17) : State :=
  seven (add D s) (add D t) (neg (twice s)) (sub (twice D) (add s t))
    (twice D) (twice D) (add (twice D) (twice s))

def X1 (D s t : ZSqrt17) : State :=
  seven (neg (add s t)) (add (thrice D) s) (twice D) (twice D)
    (add D s) (add D t) (sub D s)

def X2 (D s t : ZSqrt17) : State :=
  seven (twice D) (add (twice D) (twice s)) (add D t) (sub (twice D) (twice s))
    (neg (twice t)) (0, 0) (add (thrice D) t)

/-- Adjacent differences have signs `++--0-+`. -/
theorem phase_zero {D s t : ZSqrt17} (hs : small D s) (h : linked s t) :
    A17 (X0 D s t) = X1 D s t := by
  have hp := hs.1
  have hD := scale_pos hs
  obtain ⟨ht,hd⟩ := contracts hp h
  have h0 : low (add D s) (add D t) = (add D t) :=
    low_right hd (by pair_arith)
  have h1 : low (add D t) (neg (twice s)) = (neg (twice s)) :=
    low_right (pos_add hD (pos_add ht (pos_add hp hp))) (by pair_arith)
  have h2 : low (neg (twice s)) (sub (twice D) (add s t)) = (neg (twice s)) :=
    low_left (pos_add (pos_add hD hD) hd) (by pair_arith)
  have h3 : low (sub (twice D) (add s t)) (twice D) = (sub (twice D) (add s t)) :=
    low_left (pos_add hp ht) (by pair_arith)
  have h4 : low (twice D) (twice D) = (twice D) :=
    low_tie _
  have h5 : low (twice D) (add (twice D) (twice s)) = (twice D) :=
    low_left (pos_add hp hp) (by pair_arith)
  have h6 : low (add (twice D) (twice s)) (add D s) = (add D s) :=
    low_right (pos_add hD hp) (by pair_arith)
  rw [X0, step_seven, X1]
  simp only [entry, h0, h1, h2, h3, h4, h5, h6]
  congr 1 <;> pair_arith

/-- Adjacent differences have signs `-+0++++`. -/
theorem phase_one {D s t : ZSqrt17} (hs : small D s) (h : linked s t) :
    A17 (X1 D s t) = X2 D s t := by
  have hp := hs.1
  have hD := scale_pos hs
  have hDD := pos_add hD (pos_add hD hD)
  obtain ⟨ht,hd⟩ := contracts hp h
  have h0 : low (neg (add s t)) (add (thrice D) s) = (neg (add s t)) :=
    low_left (pos_add hDD (pos_add (pos_add hp hp) ht)) (by pair_arith)
  have h1 : low (add (thrice D) s) (twice D) = (twice D) :=
    low_right (pos_add hD hp) (by pair_arith)
  have h2 : low (twice D) (twice D) = (twice D) :=
    low_tie _
  have h3 : low (twice D) (add D s) = (add D s) :=
    low_right (pos_add (room hs) (pos_add hp hp)) (by pair_arith)
  have h4 : low (add D s) (add D t) = (add D t) :=
    low_right hd (by pair_arith)
  have h5 : low (add D t) (sub D s) = (sub D s) :=
    low_right (pos_add hp ht) (by pair_arith)
  have h6 : low (sub D s) (neg (add s t)) = (neg (add s t)) :=
    low_right (pos_add hD ht) (by pair_arith)
  rw [X1, step_seven, X2]
  simp only [entry, h0, h1, h2, h3, h4, h5, h6]
  congr 1 <;> pair_arith

/-- Adjacent differences have signs `-+-+--+`. -/
theorem phase_two {D s t : ZSqrt17} (hs : small D s) (h : linked s t) :
    A17 (X2 D s t) = X0 D t (sub (twice s) (thrice t)) := by
  have hp := hs.1
  have hD := scale_pos hs
  have hDD := pos_add hD (pos_add hD hD)
  obtain ⟨ht,hd⟩ := contracts hp h
  have h0 : low (twice D) (add (twice D) (twice s)) = (twice D) :=
    low_left (pos_add hp hp) (by pair_arith)
  have h1 : low (add (twice D) (twice s)) (add D t) = (add D t) :=
    low_right (pos_add hD (pos_add hp hd)) (by pair_arith)
  have h2 : low (add D t) (sub (twice D) (twice s)) = (add D t) :=
    low_left (pos_add (room hs) hd) (by pair_arith)
  have h3 : low (sub (twice D) (twice s)) (neg (twice t)) = (neg (twice t)) :=
    low_right (pos_add hD (pos_add (room hs) (pos_add hp (pos_add ht ht)))) (by pair_arith)
  have h4 : low (neg (twice t)) (0, 0) = (neg (twice t)) :=
    low_left (pos_add ht ht) (by pair_arith)
  have h5 : low (0, 0) (add (thrice D) t) = (0, 0) :=
    low_left (pos_add hDD ht) (by pair_arith)
  have h6 : low (add (thrice D) t) (twice D) = (twice D) :=
    low_right (pos_add hD ht) (by pair_arith)
  rw [X2, step_seven, X0]
  simp only [entry, h0, h1, h2, h3, h4, h5, h6]
  congr 1 <;> pair_arith

theorem three_steps {D s t : ZSqrt17} (hs : small D s) (h : linked s t) :
    iter A17 3 (X0 D s t) = X0 D t (sub (twice s) (thrice t)) := by
  change A17 (A17 (A17 (X0 D s t))) = _
  rw [phase_zero hs h, phase_one hs h, phase_two hs h]

theorem orbit_zero {D s t : ZSqrt17} (hs : small D s) (h : linked s t) (n : Nat) :
    iter A17 (3*n) (X0 D s t) = X0 D (disp s t n) (disp s t (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨ha,hb⟩ := disp_invariant hs h n
    rw [show 3*(n+1) = 3 + 3*n by omega, iter_add, ih, three_steps ha hb]
    rfl

def phase (r : Nat) := if r = 0 then X0 else if r = 1 then X1 else X2

theorem orbit_phases {D s t : ZSqrt17} (hs : small D s) (h : linked s t)
    (n r : Nat) (hr : r < 3) :
    iter A17 (3*n+r) (X0 D s t) = phase r D (disp s t n) (disp s t (n+1)) := by
  obtain ⟨ha,hb⟩ := disp_invariant hs h n
  have cases3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases3 with rfl | rfl | rfl
  · exact orbit_zero hs h n
  · rw [iter_succ, orbit_zero hs h n, phase_zero ha hb]; rfl
  · rw [iter_succ, iter_succ, orbit_zero hs h n, phase_zero ha hb, phase_one ha hb]; rfl

theorem orbit_T17 {D s t : ZSqrt17} (hs : small D s) (h : linked s t)
    (n r : Nat) (hr : r < 3) :
    iter L (3*n+r) (iter T17 (3*n+r) (X0 D s t)) =
      phase r D (disp s t n) (disp s t (n+1)) := by
  rw [← frame_iter T17 rotate17]
  exact orbit_phases hs h n r hr

theorem disp_decreases {D s t : ZSqrt17} (hs : small D s) (h : linked s t)
    (n k : Nat) : lt17 (disp s t (n+k+1)) (disp s t n) := by
  induction k with
  | zero => exact (contraction hs h n).2.1
  | succ k ih => exact lt17_trans (contraction hs h (n+k+1)).2.1 ih

/-- A return at time n forces a return between two distinct multiples of three. -/
theorem never_periodic_A {D s t : ZSqrt17} (hs : small D s) (h : linked s t)
    (n : Nat) : ¬ Periodic A17 (iter A17 n (X0 D s t)) := by
  intro hper
  obtain ⟨p,hp,he⟩ := hper
  have eq : iter A17 (3*(n+p)) (X0 D s t) = iter A17 (3*n) (X0 D s t) := by
    rw [show 3*(n+p) = 2*n+(3*p+n) by omega, iter_add, iter_add A17 (3*p) n,
        return_mul A17 he, ← iter_add, show 2*n+n = 3*n by omega]
  rw [orbit_zero hs h, orbit_zero hs h] at eq
  have hh : add D (disp s t (n+p)) = add D (disp s t n) := congrFun eq 0
  have dec := disp_decreases hs h n (p-1)
  rw [show n+(p-1)+1 = n+p by omega] at dec
  have hlt := (lt17_add _ _ D).mpr dec
  rw [hh] at hlt
  exact lt17_irrefl _ hlt

theorem never_periodic_T {D s t : ZSqrt17} (hs : small D s) (h : linked s t)
    (n : Nat) : ¬ Periodic T17 (iter T17 n (X0 D s t)) :=
  fun hp => never_periodic_A hs h n ((periodic_shift T17 rotate17 _ n).mp hp)

/-- Doubling the input scale once suffices for every initial s with 0 < 4s <= D. -/
theorem initialise {D s : ZSqrt17} (hs : small D s) :
    small (twice D) (twice s) ∧ linked (twice s) (mul factor s) := by
  refine ⟨⟨pos_add hs.1 hs.1, ?_⟩, ?_⟩
  · rcases hs.2 with he | he
    · exact .inl (congrArg twice he)
    right
    unfold lt17
    rw [show sub (twice D) (twice (twice (twice s))) =
        add (sub D (twice (twice s))) (sub D (twice (twice s))) by pair_arith]
    exact pos_add he he
  · unfold linked
    pair_arith

def start (D s : ZSqrt17) := X0 (twice D) (twice s) (mul factor s)

theorem scaled_orbit {D s : ZSqrt17} (hs : small D s) (n : Nat) :
    let z := disp (twice s) (mul factor s)
    iter L (3*n) (iter T17 (3*n) (start D s)) = X0 (twice D) (z n) (z (n+1)) ∧
    pos17 (z n) ∧ lt17 (z (n+1)) (z n) ∧ twice (z (n+1)) = mul (-3, 1) (z n) := by
  obtain ⟨ha,hb⟩ := initialise hs
  exact ⟨orbit_T17 ha hb n 0 (by decide), contraction ha hb n⟩

theorem nonlocking {D s : ZSqrt17} (hs : small D s) (n : Nat) :
    ¬ Periodic T17 (iter T17 n (start D s)) :=
  never_periodic_T (initialise hs).1 (initialise hs).2 n

/-- Numerators at the endpoint, in units of 1/8. -/
def endpoint := seven (10,0) (5,1) (-4,0) (17,-1) (16,0) (16,0) (20,0)

theorem endpoint_nonlocking (n : Nat) : ¬ Periodic T17 (iter T17 n endpoint) :=
  nonlocking (D := (4,0)) (s := (1,0)) ⟨by decide, .inl rfl⟩ n

/-- Displacement of every coordinate from the corresponding phase at s = 0. -/
def residual (D : ZSqrt17) (x : State) (k : Nat) (i : Fin 7) :=
  sub (iter A17 k x i) (phase (k%3) D (0,0) (0,0) i)

theorem phase_linear {s t u : ZSqrt17} (h : linked s t) (g : linked t u)
    (D : ZSqrt17) (r : Nat) (hr : r < 3) (i : Fin 7) :
    linked (sub (phase r D s t i) (phase r D (0,0) (0,0) i))
           (sub (phase r D t u i) (phase r D (0,0) (0,0) i)) := by
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  have hc := congrArg Prod.fst g
  have hd := congrArg Prod.snd g
  simp only [twice, add, mul, factor] at ha hb hc hd
  have cases3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases cases3 with rfl | rfl | rfl <;>
    rcases hi with e | e | e | e | e | e | e <;>
    simp [linked, phase, X0, X1, X2, seven, e] <;> pair_arith

theorem residual_contracts {D s t : ZSqrt17} (hs : small D s) (h : linked s t)
    (k : Nat) (i : Fin 7) :
    twice (residual D (X0 D s t) (k+3) i) =
      mul (-3,1) (residual D (X0 D s t) k i) := by
  let n := k/3
  let r := k%3
  have hr : r < 3 := by omega
  have hi := (disp_invariant hs h n).2
  have hj := (disp_invariant hs h (n+1)).2
  have h0 : iter A17 k (X0 D s t) = phase r D (disp s t n) (disp s t (n+1)) := by
    exact (congrArg (fun l => iter A17 l (X0 D s t)) (show k = 3*n+r by omega)).trans
      (orbit_phases hs h n r hr)
  unfold residual
  rw [h0, show (k+3)%3 = r by omega, show k+3 = 3*(n+1)+r by omega,
      orbit_phases hs h (n+1) r hr]
  exact phase_linear hi hj D r hr i

theorem residual_positive {D s t : ZSqrt17} (hs : small D s) (h : linked s t)
    (k : Nat) : ∃ i, pos17 (residual D (X0 D s t) k i) ∧
      lt17 (residual D (X0 D s t) (k+3) i) (residual D (X0 D s t) k i) := by
  suffices hp : ∃ i, pos17 (residual D (X0 D s t) k i) by
    obtain ⟨i,hi⟩ := hp
    exact ⟨i, hi, (contracts hi (residual_contracts hs h k i)).2⟩
  let n := k/3
  let r := k%3
  have hr : r < 3 := by omega
  have h0 : iter A17 k (X0 D s t) = phase r D (disp s t n) (disp s t (n+1)) := by
    exact (congrArg (fun l => iter A17 l (X0 D s t)) (show k = 3*n+r by omega)).trans
      (orbit_phases hs h n r hr)
  unfold residual
  rw [h0]
  change ∃ i, pos17 (sub (phase r D (disp s t n) (disp s t (n+1)) i)
    (phase r D (0,0) (0,0) i))
  have plus (a b : ZSqrt17) (hb : pos17 b) : pos17 (sub (add a b) (add a (0,0))) := by
    rwa [show sub (add a b) (add a (0,0)) = b by pair_arith]
  have cases3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases3 with e | e | e <;> rw [e]
  · exact ⟨0, plus D _ (contraction hs h n).1⟩
  · exact ⟨1, plus (thrice D) _ (contraction hs h n).1⟩
  · exact ⟨2, plus D _ (contraction hs h (n+1)).1⟩

/-- A return up to any cyclic shift would give an ordinary return after
seven repetitions of the same time interval. -/
theorem no_shifted_return {D s : ZSqrt17} (hs : small D s) (n p q : Nat) (hp : 0 < p) :
    iter T17 p (iter T17 n (start D s)) ≠ iter L q (iter T17 n (start D s)) := by
  intro he
  let x := iter T17 n (start D s)
  have comm (m : Nat) (y : State) : T17 (iter L m y) = iter L m (T17 y) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iter_succ, rotate17, ih, iter_succ]
  have commIter (k m : Nat) (y : State) : iter T17 k (iter L m y) = iter L m (iter T17 k y) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iter_succ, ih, comm, iter_succ]
  have rep (k : Nat) : iter T17 (k*p) x = iter L (k*q) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul, iter_add, show iter T17 p x = iter L q x from he,
          commIter, ih, ← iter_add, Nat.add_comm q]
  apply nonlocking hs n
  refine ⟨7*p, by omega, ?_⟩
  change iter T17 (7*p) x = x
  rw [rep, Nat.mul_comm 7 q, return_mul L (seven_shift x) q]

end Quadratic
