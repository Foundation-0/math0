import Init

/- General coding kernel over finite fields GF(2..5). -/

namespace CodingDualKernel
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
section

variable {X Y : Type}

def total (s : List X) (f : X → Int) : Int := (s.map f).sum

@[simp] theorem total_nil (f : X → Int) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : X) (s : List X) (f : X → Int) :
    total (x :: s) f = f x + total s f := rfl

theorem total_congr {s : List X} {f g : X → Int}
    (h : ∀ x ∈ s, f x = g x) : total s f = total s g := by
  exact congrArg List.sum (List.map_congr_left h)

theorem total_le {s : List X} {f g : X → Int}
    (h : ∀ x ∈ s, f x ≤ g x) : total s f ≤ total s g := by
  induction s with
  | nil => exact Int.le_refl _
  | cons x s ih =>
    exact Int.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem total_add (s : List X) (f g : X → Int) :
    total s (fun x => f x + g x) = total s f + total s g := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [total_cons, ih]; omega

theorem total_mul (s : List X) (a : Int) (f : X → Int) :
    total s (fun x => a * f x) = a * total s f := by
  induction s with
  | nil => simp
  | cons x s ih => simp only [total_cons, ih, Int.mul_add]

theorem total_const (s : List X) (a : Int) :
    total s (fun _ => a) = (s.length : Int) * a := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [total_cons, ih, List.length_cons, Int.natCast_add_one, Int.add_mul, Int.one_mul]
    omega

theorem total_nonneg {s : List X} {f : X → Int} (h : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ total s f := by
  have e := total_le (s := s) (f := fun _ => 0) h
  simpa only [total_const, Int.mul_zero] using e

theorem total_comm (s : List X) (t : List Y) (f : X → Y → Int) :
    total s (fun x => total t (f x)) = total t (fun y => total s (fun x => f x y)) := by
  induction s with
  | nil => simp only [total_nil, total_const, Int.mul_zero]
  | cons x s ih => simp only [total_cons, total_add, ih]

theorem total_map (s : List X) (f : X → Y) (g : Y → Int) :
    total (s.map f) g = total s (fun x => g (f x)) := by
  simp only [total, List.map_map, Function.comp_def]

theorem total_append (s t : List X) (f : X → Int) :
    total (s ++ t) f = total s f + total t f := by
  induction s with
  | nil => simp
  | cons x s ih => simp only [List.cons_append, total_cons, ih, Int.add_assoc]

theorem total_flat (s : List X) (f : X → List Y) (g : Y → Int) :
    total (s.flatMap f) g = total s (fun x => total (f x) g) := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [List.flatMap_cons, total_append, ih, total_cons]

def mark (u : Nat) : Int := if u = 0 then 1 else 0
def nz {q : Nat} [NeZero q] (u : Fin q) : Nat := if u = 0 then 0 else 1
def psi {q : Nat} [NeZero q] (u : Fin q) : Int :=
  if u = 0 then 1 else if u = 1 then -1 else if q = 4 then (if u.val = 2 then 1 else -1) else 0

structure Alphabet (q : Nat) [NeZero q] where
  plus : Fin q → Fin q → Fin q
  mul : Fin q → Fin q → Fin q
  units : List (Fin q)
  size : units.length + 1 = q
  all : ∀ a, a ∈ (0 :: units)
  distinct : (0 :: units).Nodup
  addZero : ∀ x, plus x 0 = x
  zeroAdd : ∀ x, plus 0 x = x
  mulZero : ∀ a, mul a 0 = 0
  mulOne : ∀ x, mul 1 x = x
  comm : ∀ x y, plus x y = plus y x
  zeroMul : ∀ x, mul 0 x = 0
  assoc : ∀ a b c, plus a (plus b c) = plus (plus a b) c
  mixAdd : ∀ x y u v, plus (plus x y) (plus u v) = plus (plus x u) (plus y v)
  scale : ∀ a x y, mul a (plus x y) = plus (mul a x) (mul a y)
  scalars : ∀ a b x, mul a (mul b x) = mul b (mul a x)
  balance : ∀ x y, total units (fun a => psi (plus x (mul a y))) =
    (if y = 0 then (q : Int) - 1 else -1) * psi x
  uniform : ∀ x y, y ≠ 0 →
    total (0 :: units) (fun a => (nz (plus x (mul a y)) : Int)) = (q : Int) - 1
  cancel : ∀ x y a b, y ≠ 0 → plus x (mul a y) = 0 → plus x (mul b y) = 0 → a = b

def add4 (a b : Fin 4) : Fin 4 := Fin.ofNat 4 (a.val ^^^ b.val)
def mul4 (a b : Fin 4) : Fin 4 :=
  if a = 0 ∨ b = 0 then 0 else Fin.ofNat 4 (1 + (a.val + b.val - 2) % 3)

def gf2 : Alphabet 2 where
  plus := fun x y => x + y
  mul := fun x y => x * y
  units := [1]
  size := by decide
  all := by decide
  distinct := by decide
  addZero := by decide
  zeroAdd := by decide
  mulZero := by decide
  mulOne := by decide
  comm := by decide
  zeroMul := by decide
  assoc := by decide
  mixAdd := by decide +kernel
  scale := by decide +kernel
  scalars := by decide +kernel
  balance := by decide +kernel
  uniform := by decide +kernel
  cancel := by decide +kernel

def gf3 : Alphabet 3 where
  plus := fun x y => x + y
  mul := fun x y => x * y
  units := [1, 2]
  size := by decide
  all := by decide
  distinct := by decide
  addZero := by decide
  zeroAdd := by decide
  mulZero := by decide
  mulOne := by decide
  comm := by decide
  zeroMul := by decide
  assoc := by decide
  mixAdd := by decide +kernel
  scale := by decide +kernel
  scalars := by decide +kernel
  balance := by decide +kernel
  uniform := by decide +kernel
  cancel := by decide +kernel

def gf4 : Alphabet 4 where
  plus := add4
  mul := mul4
  units := [1, 2, 3]
  size := by decide
  all := by decide
  distinct := by decide
  addZero := by decide
  zeroAdd := by decide
  mulZero := by decide
  mulOne := by decide
  comm := by decide
  zeroMul := by decide
  assoc := by decide
  mixAdd := by decide +kernel
  scale := by decide +kernel
  scalars := by decide +kernel
  balance := by decide +kernel
  uniform := by decide +kernel
  cancel := by decide +kernel

def gf5 : Alphabet 5 where
  plus := fun x y => x + y
  mul := fun x y => x * y
  units := [1, 2, 3, 4]
  size := by decide
  all := by decide
  distinct := by decide
  addZero := by decide
  zeroAdd := by decide
  mulZero := by decide
  mulOne := by decide
  comm := by decide
  zeroMul := by decide
  assoc := by decide
  mixAdd := by decide +kernel
  scale := by decide +kernel
  scalars := by decide +kernel
  balance := by decide +kernel
  uniform := by decide +kernel
  cancel := by decide +kernel

variable {q : Nat} [NeZero q] {F : Alphabet q}

/- A message enumeration with translation by scalar multiples.
   The invariant is the finite change of variables formula. -/
structure Messages (F : Alphabet q) (X : Type) where
  points : List X
  unique : points.Nodup
  full : ∀ x, x ∈ points
  move : X → X → Fin q → X
  invariant : ∀ (f : X → Int) v a,
    total points (fun x => f (move x v a)) = total points f

variable {M : Messages F X}

structure Form (M : Messages F X) where
  val : X → Fin q
  linear : ∀ x v a, val (M.move x v a) = F.plus (val x) (F.mul a (val v))

def origin (M : Messages F X) : Form M where
  val := fun _ => 0
  linear := by intro x v a; rw [F.mulZero, F.addZero]

def combine (g f : Form M) (a : Fin q) : Form M where
  val := fun x => F.plus (g.val x) (F.mul a (f.val x))
  linear := by
    intro x v b
    rw [g.linear, f.linear, F.scale, F.scalars a b, F.mixAdd,
        F.scale b (g.val v) (F.mul a (f.val v))]

abbrev Matrix (M : Messages F X) := List (Form M)

def weight (G : Matrix M) (x : X) : Nat := (G.map (fun f => nz (f.val x))).sum

@[simp] theorem weight_nil (x : X) : weight ([] : Matrix M) x = 0 := rfl
@[simp] theorem weight_cons (f : Form M) (G : Matrix M) (x : X) :
    weight (f :: G) x = nz (f.val x) + weight G x := rfl

theorem weight_le (G : Matrix M) (x : X) : weight G x ≤ G.length := by
  induction G with
  | nil => exact Nat.le_refl _
  | cons f G ih =>
    rw [weight_cons, List.length_cons]
    unfold nz
    split <;> omega

def A (G : Matrix M) (i : Nat) : Int :=
  total M.points (fun x => if weight G x = i then 1 else 0)

def Separated (G : Matrix M) (d : Nat) : Prop :=
  ∀ x, weight G x = 0 ∨ d ≤ weight G x

structure Code (G : Matrix M) (n k d : Nat) : Prop where
  length : G.length = n
  size : M.points.length = q ^ k
  injective : A G 0 = 1
  distance : Separated G d

/- Coefficient of degree j after adjoining the factor 1+c*z. -/
def push (c : Int) (p : Nat → Int) : Nat → Int
  | 0 => p 0
  | j+1 => p (j+1) + c * p j

def factors (c : Int) (p : Nat → Int) : Nat → Nat → Int
  | 0 => p
  | m+1 => push c (factors c p m)

def K (q z w : Nat) : Nat → Int :=
  factors (-1) (factors ((q : Int) - 1) mark z) w

def kraw (q n i j : Nat) : Int := K q (n-i) i j

theorem push_comm (a b : Int) (p : Nat → Int) :
    push a (push b p) = push b (push a p) := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => simp only [push]; omega
    | succ j =>
      simp only [push, Int.mul_add]
      rw [Int.mul_left_comm a b]
      omega

theorem K_zeroStep (q z w : Nat) : K q (z+1) w = push ((q : Int)-1) (K q z w) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    change push (-1) (K q (z+1) w) = push ((q : Int)-1) (push (-1) (K q z w))
    rw [ih, push_comm]

theorem K_nonzeroStep (q z w : Nat) : K q z (w+1) = push (-1) (K q z w) := rfl

theorem K_unit (q z w : Nat) : K q z w 0 = 1 := by
  induction w with
  | zero =>
    induction z with
    | zero => rfl
    | succ z ih => exact ih
  | succ w ih => exact ih

def entry (G : Matrix M) (x : X) (j : Nat) :=
  kraw q G.length (weight G x) j

theorem entry_step (f : Form M) (G : Matrix M) (x : X) (j : Nat) :
    entry (f :: G) x (j+1) = entry G x (j+1) +
      (if f.val x = 0 then (q : Int) - 1 else -1) * entry G x j := by
  have h := weight_le G x
  unfold entry kraw
  rw [weight_cons, List.length_cons]
  by_cases e : f.val x = 0
  · simp only [nz, ite_eq_left e, Nat.zero_add]
    rw [show G.length + 1 - weight G x = G.length - weight G x + 1 by omega,
        K_zeroStep, push]
  · simp only [nz, ite_eq_right e]
    rw [show G.length + 1 - (1 + weight G x) = G.length - weight G x by omega,
        Nat.add_comm 1 (weight G x), K_nonzeroStep, push]

/- Enumerate coefficient vectors of weight j by their syndrome.
   No deduplication takes place. -/
def sphere : Matrix M → Nat → List (Form M)
  | [], j => if j = 0 then [origin M] else []
  | _ :: _, 0 => [origin M]
  | f :: T, i+1 => sphere T (i+1) ++
        (sphere T i).flatMap (fun g => F.units.map (combine g f))

theorem sphere_zero (G : Matrix M) : sphere G 0 = [origin M] := by
  cases G <;> rfl

theorem local_transform (G : Matrix M) (x : X) (j : Nat) (u : Fin q) :
    total (sphere G j) (fun g => psi (F.plus u (g.val x))) =
      entry G x j * psi u := by
  induction G generalizing j u with
  | nil =>
    cases j with
    | zero =>
      change psi (F.plus u 0) + 0 = 1 * psi u
      rw [F.addZero, Int.add_zero, Int.one_mul]
    | succ j =>
      change 0 = 0 * psi u
      rw [Int.zero_mul]
  | cons f G ih =>
    cases j with
    | zero =>
      rw [sphere_zero]
      change psi (F.plus u 0) + 0 = K q ((f :: G).length - weight (f :: G) x) (weight (f :: G) x) 0 * psi u
      rw [F.addZero, Int.add_zero, K_unit, Int.one_mul]
    | succ j =>
      rw [sphere, total_append, total_flat, ih, entry_step]
      have step (g : Form M) :
          total (F.units.map (combine g f)) (fun z => psi (F.plus u (z.val x))) =
          (if f.val x = 0 then (q : Int) - 1 else -1) * psi (F.plus u (g.val x)) := by
        rw [total_map]
        change total F.units (fun a => psi (F.plus u (F.plus (g.val x) (F.mul a (f.val x))))) = _
        simp only [F.assoc u (g.val x)]
        exact F.balance _ _
      simp only [step, total_mul, ih, Int.add_mul, Int.mul_assoc]

def vanishes (g : Form M) : Int :=
  if M.points.all (fun x => decide (g.val x = 0)) then 1 else 0

def B (G : Matrix M) (j : Nat) : Int := total (sphere G j) vanishes

theorem B_nonneg (G : Matrix M) (j : Nat) : 0 ≤ B G j := by
  unfold B
  apply total_nonneg
  intro g _
  unfold vanishes
  split <;> decide

theorem translate_sum (v : X) (f : X → Int) :
    total M.points (fun x => total (0 :: F.units) (fun a => f (M.move x v a))) =
      (q : Int) * total M.points f := by
  rw [total_comm M.points (0 :: F.units) (fun x a => f (M.move x v a))]
  simp only [M.invariant, total_const, List.length_cons, F.size]

theorem orthogonal (g : Form M) :
    total M.points (fun x => psi (g.val x)) = (M.points.length : Int) * vanishes g := by
  by_cases h : ∀ x, g.val x = 0
  · have e : vanishes g = 1 := by
      unfold vanishes
      have hall : M.points.all (fun x => decide (g.val x = 0)) = true :=
        List.all_eq_true.mpr (fun x _ => decide_eq_true (h x))
      rw [ite_eq_left hall]
    simp only [h, e, show psi (0 : Fin q) = 1 by simp [psi], total_const]
  · have e : vanishes g = 0 := by
      unfold vanishes
      rw [ite_eq_right]
      intro hh
      exact h (fun x => of_decide_eq_true (List.all_eq_true.mp hh x (M.full x)))
    obtain ⟨v, hv⟩ := Classical.not_forall.mp h
    have hz (x : X) :
        total (0 :: F.units) (fun a => psi (g.val (M.move x v a))) = 0 := by
      simp only [total_cons, g.linear, F.zeroMul, F.addZero, F.balance, ite_eq_right hv,
        Int.neg_one_mul, Int.add_right_neg]
    have t := translate_sum (M := M) v (fun x => psi (g.val x))
    simp only [hz, total_const, Int.mul_zero] at t
    rw [e, Int.mul_zero]
    have hn : q ≠ 0 := NeZero.ne _
    exact (Int.mul_eq_zero.mp t.symm).resolve_left (by omega)

theorem unshifted (G : Matrix M) (x : X) (j : Nat) :
    total (sphere G j) (fun g => psi (g.val x)) = entry G x j := by
  have t := local_transform G x j 0
  simpa only [F.zeroAdd, show psi (0 : Fin q) = 1 by simp [psi], Int.mul_one] using t

theorem macWilliams (G : Matrix M) (j : Nat) :
    total M.points (fun x => entry G x j) = (M.points.length : Int) * B G j := by
  have t := total_comm M.points (sphere G j) (fun x g => psi (g.val x))
  simpa only [unshifted, orthogonal, total_mul, B] using t

theorem moment (G : Matrix M) (j : Nat) :
    0 ≤ total M.points (fun x => entry G x j) := by
  rw [macWilliams]
  exact Int.mul_nonneg (Int.natCast_nonneg _) (B_nonneg _ _)

theorem sum_by_weight (G : Matrix M) (f : Nat → Int) :
    total (List.range (G.length+1)) (fun i => f i * A G i) =
    total M.points (fun x => f (weight G x)) := by
  have one (w n : Nat) (hw : w < n) :
      total (List.range n) (fun i => f i * (if w = i then 1 else 0)) = f w := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ, total_append]
      by_cases e : w = n
      · have t : total (List.range n) (fun i => f i * (if w = i then 1 else 0)) = 0 := by
          calc
            _ = total (List.range n) (fun _ => 0) := by
              apply total_congr
              intro i hi
              have := List.mem_range.mp hi
              rw [ite_eq_right (show w ≠ i by omega), Int.mul_zero]
            _ = 0 := by rw [total_const, Int.mul_zero]
        rw [t]
        simp [e]
      · rw [ih (by omega)]
        simp [e]
  unfold A
  simp only [← total_mul]
  rw [total_comm _ _ (fun i x => f i * (if weight G x = i then 1 else 0))]
  exact total_congr (fun x _ => one _ _ (Nat.lt_succ_of_le (weight_le G x)))

theorem macWilliams_matrix (G : Matrix M) (j : Nat) :
    total (List.range (G.length+1)) (fun i => kraw q G.length i j * A G i) =
      (M.points.length : Int) * B G j := by
  rw [sum_by_weight G (fun i => kraw q G.length i j)]
  exact macWilliams G j

def joint (g f : Form M) : Form M where
  val := fun x => F.plus (g.val x) (f.val x)
  linear := by
    intro x v a
    rw [g.linear, f.linear, F.mixAdd, F.scale]

def splitB (G H : Matrix M) (i j : Nat) : Int :=
  total (sphere G i) (fun g => total (sphere H j) (fun f => vanishes (joint g f)))

theorem split_macWilliams (G H : Matrix M) (i j : Nat) :
    total M.points (fun x => entry G x i * entry H x j) =
      (M.points.length : Int) * splitB G H i j := by
  have t (x : X) :
      total (sphere G i) (fun g => total (sphere H j)
        (fun f => psi ((joint g f).val x))) = entry G x i * entry H x j := by
    change total (sphere G i) (fun g => total (sphere H j)
        (fun f => psi (F.plus (g.val x) (f.val x)))) = _
    simp only [local_transform, total_mul, unshifted]
    exact Int.mul_comm _ _
  have e (g : Form M) := total_comm M.points (sphere H j)
    (fun x f => psi ((joint g f).val x))
  have b := total_comm M.points (sphere G i) (fun x g =>
    total (sphere H j) (fun f => psi ((joint g f).val x)))
  simpa only [t, e, orthogonal, total_mul, splitB] using b

theorem split_nonneg (G H : Matrix M) (i j : Nat) :
    0 ≤ total M.points (fun x => entry G x i * entry H x j) := by
  rw [split_macWilliams]
  unfold splitB
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  apply total_nonneg
  intro g _
  apply total_nonneg
  intro f _
  unfold vanishes
  split <;> decide

/- Sparse coefficients, with any common denominator cleared. -/
def row (q n : Nat) (terms : List (Nat × Int)) (i : Nat) : Int :=
  total terms (fun t => t.2 * kraw q n i t.1)

theorem price_bound (G : Matrix M) {n : Nat} (len : G.length = n)
    (terms : List (Nat × Int)) (sign : ∀ t ∈ terms, 0 ≤ t.2)
    (p : Nat → Int) (h : ∀ x, weight G x ≠ 0 → row q n terms (weight G x) ≤ p (weight G x)) :
    (p 0 - row q n terms 0) * A G 0 ≤ total M.points (fun x => p (weight G x)) := by
  have pos : 0 ≤ total M.points (fun x => row q n terms (weight G x)) := by
    subst n
    unfold row
    rw [total_comm M.points terms (fun x t => t.2 * kraw q G.length (weight G x) t.1)]
    apply total_nonneg
    intro t ht
    rw [total_mul]
    exact Int.mul_nonneg (sign t ht) (moment G t.1)
  have eq := total_le (s := M.points)
    (f := fun x => row q n terms (weight G x) +
      (p 0 - row q n terms 0) * (if weight G x = 0 then 1 else 0))
    (g := fun x => p (weight G x)) (by
      intro x _
      by_cases he : weight G x = 0
      · rw [he, ite_eq_left rfl, Int.mul_one]; omega
      · rw [ite_eq_right he, Int.mul_zero, Int.add_zero]; exact h x he)
  rw [total_add, total_mul] at eq
  unfold A
  omega

theorem multiset_bound (G : Matrix M) {n d : Nat} (len : G.length = n) (hd : Separated G d)
    (y : Int) (ts : List (Nat × Int)) (sign : ∀ t ∈ ts, 0 ≤ t.2)
    (columns : ∀ i, d ≤ i → i ≤ n → y + row q n ts i ≤ 0) :
    (M.points.length : Int) * y ≤ (y + row q n ts 0) * A G 0 := by
  have h := price_bound G len ts sign (fun _ => -y) (by
    intro x hx
    have w := weight_le G x
    rw [len] at w
    have := columns _ ((hd x).resolve_left hx) w
    omega)
  rw [total_const, Int.mul_neg, show -y - row q n ts 0 = -(y + row q n ts 0) by omega, Int.neg_mul] at h
  omega

theorem delsarte (G : Matrix M) {n k d : Nat} (c : Code G n k d)
    (y : Int) (ts : List (Nat × Int)) (sign : ∀ t ∈ ts, 0 ≤ t.2)
    (columns : ∀ i, d ≤ i → i ≤ n → y + row q n ts i ≤ 0) :
    ((q ^ k : Nat) : Int) * y ≤ y + row q n ts 0 := by
  have h := multiset_bound G c.length c.distance y ts sign columns
  rwa [c.injective, Int.mul_one, c.size] at h

/- Newton identities for the four low-degree rows. -/
structure Newton (p : Nat → Int) (a b c d : Int) : Prop where
  unit : p 0 = 1
  first : p 1 = a
  second : 2 * p 2 = a * p 1 - b
  third : 3 * p 3 = a * p 2 - b * p 1 + c
  fourth : 4 * p 4 = a * p 3 - b * p 2 + c * p 1 - d

theorem Newton.next {p : Nat → Int} {a b c d : Int} (h : Newton p a b c d) (t : Int) :
    Newton (push t p) (a+t) (b+t*t) (c+t*t*t) (d+t*t*t*t) := by
  obtain ⟨u, f, s, r, v⟩ := h
  constructor
  · exact u
  · change p 1 + t * p 0 = _
    rw [u, f, Int.mul_one]
  · change 2 * (p 2 + t * p 1) = (a+t) * (p 1 + t * p 0) - _
    rw [u, Int.mul_one, Int.mul_add, s, f]
    grind
  · change 3 * (p 3 + t * p 2) =
      (a+t) * (p 2 + t * p 1) - (b+t*t) * (p 1 + t * p 0) + _
    rw [u, Int.mul_one, Int.mul_add, r]
    have e : 3 * (t * p 2) = t * (a * p 1 - b) + t * p 2 := by
      rw [← s]
      grind
    rw [e]
    grind
  · change 4 * (p 4 + t * p 3) =
      (a+t) * (p 3 + t * p 2) - (b+t*t) * (p 2 + t * p 1) +
      (c+t*t*t) * (p 1 + t * p 0) - _
    rw [u, Int.mul_one, Int.mul_add, v]
    have e : 4 * (t * p 3) = t * (a * p 2 - b * p 1 + c) + t * p 3 := by
      rw [← r]
      grind
    rw [e]
    grind

theorem Newton.repeatStep {p : Nat → Int} {a b c d : Int}
    (h : Newton p a b c d) (t : Int) (m : Nat) :
    Newton (factors t p m) (a + (m : Int)*t) (b + (m : Int)*(t*t))
      (c + (m : Int)*(t*t*t)) (d + (m : Int)*(t*t*t*t)) := by
  induction m with
  | zero => simpa [factors] using h
  | succ m ih =>
    simpa only [factors, Int.natCast_succ, Int.natCast_add_one, Int.add_mul, Int.one_mul, Int.add_assoc]
      using ih.next t

def fast (q n i j : Nat) : Int :=
  let a := (q : Int) - 1
  let z : Int := (n-i : Nat)
  let w : Int := i
  let u := z*a - w
  let v := z*(a*a) + w
  let t := z*(a*a*a) - w
  let b := z*(a*a*a*a) + w
  let p := (u*u-v) / 2
  let r := (u*p-v*u+t) / 3
  match j with
  | 0 => 1
  | 1 => u
  | 2 => p
  | 3 => r
  | 4 => (u*r-v*p+t*u-b) / 4
  | j => kraw q n i j

theorem fast_eq (q n i j : Nat) : fast q n i j = kraw q n i j := by
  let a := (q : Int) - 1
  let z : Int := (n-i : Nat)
  let w : Int := i
  let p := K q (n-i) i
  let u := z*a-w
  let v := z*(a*a)+w
  let t := z*(a*a*a)-w
  let b := z*(a*a*a*a)+w
  have base : Newton mark 0 0 0 0 := by constructor <;> decide
  have h : Newton p u v t b := by
    simpa [p, K, u, v, t, b, z, w, a, Int.sub_eq_add_neg] using
      ((base.repeatStep a (n-i)).repeatStep (-1) i)
  have e : (u*u-v)/2 = p 2 := by
    have h2 := h.second
    rw [h.first] at h2
    rw [← h2, Int.mul_ediv_cancel_left (a := 2) (p 2) (by decide)]
  have r : (u*((u*u-v)/2)-v*u+t)/3 = p 3 := by
    have h3 := h.third
    rw [h.first] at h3
    rw [e, ← h3, Int.mul_ediv_cancel_left (a := 3) (p 3) (by decide)]
  match j with
  | 0 => exact h.unit.symm
  | 1 => exact h.first.symm
  | 2 => exact e
  | 3 => exact r
  | 4 =>
    change (u*((u*((u*u-v)/2)-v*u+t)/3)-v*((u*u-v)/2)+t*u-b)/4 = p 4
    have h4 := h.fourth
    rw [h.first] at h4
    rw [r, e, ← h4, Int.mul_ediv_cancel_left (a := 4) (p 4) (by decide)]
  | Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ _)))) => rfl

def fastRow (q n : Nat) (ts : List (Nat × Int)) (i : Nat) :=
  total ts (fun t => t.2 * fast q n i t.1)

theorem row_eq (q n : Nat) (ts : List (Nat × Int)) (i : Nat) :
    row q n ts i = fastRow q n ts i := by
  simp only [row, fastRow, fast_eq]

/- Keep the original messages after deleting a support. Size divided by
   zero multiplicity records image size, so iteration needs no basis choice. -/
def residual (G : Matrix M) (v : X) : Matrix M :=
  G.filter (fun f => decide (f.val v = 0))

def inside (G : Matrix M) (v : X) : Matrix M :=
  G.filter (fun f => decide (f.val v ≠ 0))

theorem split_length (G : Matrix M) (v : X) :
    (residual G v).length + weight G v = G.length ∧
    (inside G v).length = weight G v := by
  induction G with
  | nil => exact ⟨rfl, rfl⟩
  | cons f G ih =>
    unfold residual inside at *
    by_cases e : f.val v = 0 <;> simp [e, nz] at ih ⊢ <;> omega

theorem split_weight (G : Matrix M) (v x : X) :
    weight G x = weight (inside G v) x + weight (residual G v) x := by
  induction G with
  | nil => rfl
  | cons f G ih =>
    unfold residual inside at *
    by_cases e : f.val v = 0 <;> simp [e] at ih ⊢ <;> omega

theorem residual_fixed (G : Matrix M) (v x : X) (a : Fin q) :
    weight (residual G v) (M.move x v a) = weight (residual G v) x := by
  induction G with
  | nil => rfl
  | cons f G ih =>
    unfold residual at *
    by_cases e : f.val v = 0 <;> simp [e, f.linear, F.mulZero, F.addZero, ih]

theorem line_weight (G : Matrix M) (v x : X) :
    total (0 :: F.units) (fun a => (weight G (M.move x v a) : Int)) =
      ((q : Int)-1) * (weight G v : Int) + (q : Int) * (weight (residual G v) x : Int) := by
  induction G with
  | nil => simp only [residual, List.filter_nil, weight_nil, total_const, Int.natCast_zero,
                      Int.mul_zero, Int.add_zero]
  | cons f G ih =>
    simp only [weight_cons, Int.natCast_add, total_add, ih, f.linear]
    unfold residual
    by_cases e : f.val v = 0
    · simp only [e, F.mulZero, F.addZero, total_const, List.length_cons, F.size,
        List.filter_cons, decide_eq_true_eq, eq_self, ite_true, weight_cons, Int.natCast_add, Int.mul_add,
        show nz (0 : Fin q) = 0 by simp [nz], Int.natCast_zero, Int.zero_add]
      omega
    · rw [F.uniform _ _ e]
      simp only [List.filter_cons, decide_eq_true_eq, ite_eq_right e, show nz (f.val v) = 1 by simp [nz,e],
        Int.natCast_one, Int.mul_add, Int.mul_one]
      omega

theorem line_unique (G : Matrix M) (v x : X) (a b : Fin q)
    (hv : 0 < weight G v) (ha : weight G (M.move x v a) = 0)
    (hb : weight G (M.move x v b) = 0) : a = b := by
  induction G with
  | nil => simp at hv
  | cons f G ih =>
    rw [weight_cons] at hv ha hb
    by_cases e : f.val v = 0
    · simp [e, nz] at hv
      exact ih hv (by omega) (by omega)
    · apply F.cancel (f.val x) (f.val v) a b e
      · rw [← f.linear]
        have h : nz (f.val (M.move x v a)) = 0 := by omega
        by_cases z : f.val (M.move x v a) = 0
        · exact z
        · simp [nz, z] at h
      · rw [← f.linear]
        have h : nz (f.val (M.move x v b)) = 0 := by omega
        by_cases z : f.val (M.move x v b) = 0
        · exact z
        · simp [nz, z] at h

theorem total_single {s : List X} (hn : s.Nodup) (x : X) (hx : x ∈ s)
    (f : X → Int) (h : ∀ y ∈ s, y ≠ x → f y = 0) : total s f = f x := by
  induction s with
  | nil => simp at hx
  | cons a s ih =>
    obtain ⟨na, ns⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with e | mem
    · subst a
      have t : total s f = total s (fun _ => 0) := by
        apply total_congr
        intro y hy
        apply h y (List.mem_cons_of_mem _ hy)
        intro eq
        subst y
        exact na hy
      rw [total_cons, t, total_const, Int.mul_zero, Int.add_zero]
    · have e : a ≠ x := by intro eq; subst a; exact na mem
      rw [total_cons, h a List.mem_cons_self e, Int.zero_add]
      exact ih ns mem (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem line_bound {G : Matrix M} {d : Nat} (c : Separated G d) (v x : X)
    (h : ∀ a, weight G (M.move x v a) ≠ 0) :
    q*d ≤ (q-1)*weight G v + q*weight (residual G v) x := by
  have e := total_le (s := 0 :: F.units) (f := fun _ => (d : Int))
    (g := fun a => (weight G (M.move x v a) : Int))
    (fun a _ => Int.ofNat_le.mpr ((c _).resolve_left (h a)))
  rw [line_weight, total_const, List.length_cons, F.size] at e
  have hn : q ≠ 0 := NeZero.ne _
  apply Int.ofNat_le.mp
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.ofNat_sub (show 1 ≤ q by omega), Int.natCast_one]
  exact e

theorem line_zero {G : Matrix M} {d : Nat} (c : Separated G d) (v x : X)
    (h : (q-1)*weight G v < q*d) :
    weight (residual G v) x = 0 ↔ ∃ a, weight G (M.move x v a) = 0 := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro no
    have l := line_bound c v x (fun a ha => no ⟨a,ha⟩)
    rw [e, Nat.mul_zero, Nat.add_zero] at l
    omega
  · rintro ⟨a, ha⟩
    rw [split_weight G v, residual_fixed] at ha
    omega

theorem residual_mass {G : Matrix M} {d : Nat} (c : Separated G d) (v : X)
    (hv : 0 < weight G v) (h : (q-1)*weight G v < q*d) :
    A (residual G v) 0 = (q : Int) * A G 0 := by
  unfold A
  rw [← translate_sum (M := M) v (fun x => if weight G x = 0 then 1 else 0)]
  apply total_congr
  intro x _
  by_cases e : weight (residual G v) x = 0
  · obtain ⟨a, ha⟩ := (line_zero c v x h).mp e
    rw [ite_eq_left e, total_single F.distinct a (F.all a)]
    · rw [ite_eq_left ha]
    · intro b _ ne
      rw [ite_eq_right (fun hb => ne (line_unique G v x b a hv hb ha))]
  · have no (b : Fin q) : weight G (M.move x v b) ≠ 0 :=
      fun hb => e ((line_zero c v x h).mpr ⟨b,hb⟩)
    have z (b : Fin q) : (if weight G (M.move x v b) = 0 then (1 : Int) else 0) = 0 :=
      ite_eq_right (no b)
    simp only [ite_eq_right e, z, total_const, Int.mul_zero]

theorem residual_distance {G : Matrix M} {d : Nat} (c : Separated G d) (v : X)
    (h : (q-1)*weight G v < q*d) :
    Separated (residual G v) (d - (q-1)*weight G v / q) := by
  intro x
  by_cases e : weight (residual G v) x = 0
  · exact Or.inl e
  right
  have l := line_bound c v x (fun a ha => e ((line_zero c v x h).mpr ⟨a,ha⟩))
  have hn : q ≠ 0 := NeZero.ne _
  have m : d - weight (residual G v) x ≤ (q-1)*weight G v / q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
    rw [Nat.mul_comm, Nat.mul_sub]
    omega
  omega

theorem residual_code {G : Matrix M} {n k d : Nat} (c : Code G n (k+1) d) (v : X)
    (hv : 0 < weight G v) (h : (q-1)*weight G v < q*d) :
    (residual G v).length = n - weight G v ∧
    M.points.length = q^k * (A (residual G v) 0).toNat ∧
    Separated (residual G v) (d - (q-1)*weight G v / q) := by
  refine ⟨?_, ?_, residual_distance c.distance v h⟩
  · have e := (split_length G v).1
    rw [c.length] at e
    omega
  · rw [c.size, residual_mass c.distance v hv h, c.injective, Int.mul_one, Nat.pow_succ] <;> rfl

/- Ternary quadratics. Complete one square at a time. The projected
   quadratic is still defined on the original uniform message space. -/
namespace Ternary
abbrev T := Fin 3
variable {V : Messages gf3 X}

def sq (x : T) := x*x
def trit (i : Nat) := Fin.ofNat 3 i

def Quad (V : Messages gf3 X) (Q : X → T) : Prop :=
  ∀ v, ∃ l : Form V, ∀ x a,
    Q (V.move x v a) = Q x + a * l.val x + sq a * Q v

def scaleForm (f : Form V) (t : T) : Form V where
  val := fun x => t * f.val x
  linear := by
    intro x v a
    change gf3.mul t (f.val (V.move x v a)) = _
    rw [f.linear, gf3.scale, gf3.scalars t a] <;> rfl

theorem square_quad (f : Form V) (t : T) : Quad V (fun x => t * sq (f.val x)) := by
  intro v
  refine ⟨scaleForm f (2*t*f.val v), ?_⟩
  intro x a
  simp only [f.linear]
  exact (show ∀ t x a b : T,
    t * sq (x + a*b) = t * sq x + a * (2*t*b*x) + sq a * (t * sq b)
    by decide) t (f.val x) a (f.val v)

theorem quad_add {Q R : X → T} (h : Quad V Q) (k : Quad V R) :
    Quad V (fun x => Q x + R x) := by
  intro v
  obtain ⟨l,hl⟩ := h v
  obtain ⟨m,hm⟩ := k v
  refine ⟨joint l m, ?_⟩
  intro x a
  simp only [hl, hm]
  exact (show ∀ u t p r b c a : T, u + a*p + sq a*b + (t + a*r + sq a*c) =
    u+t + a*(p+r) + sq a*(b+c) by decide +kernel)
    (Q x) (R x) (l.val x) (m.val x) (Q v) (R v) a

theorem norm_quad (G : Matrix V) : Quad V (fun x => trit (weight G x)) := by
  induction G with
  | nil =>
    intro v
    refine ⟨origin V, ?_⟩
    intro x a
    exact (show ∀ a : T, trit 0 = trit 0 + a*0 + sq a*trit 0 by decide) a
  | cons f G ih =>
    have t : (fun x => trit (weight (f::G) x)) =
        (fun x => (1 : T) * sq (f.val x) + trit (weight G x)) := by
      funext x
      rw [weight_cons, ← (show ∀ a : T, trit (nz a) = 1 * sq a by decide) (f.val x)]
      apply Fin.ext
      change (nz (f.val x) + weight G x) % 3 =
        (nz (f.val x) % 3 + weight G x % 3) % 3
      exact Nat.add_mod _ _ _
    rw [t]
    exact quad_add (square_quad f 1) ih

def tilt (p : T → Int) (s y : T) := p y + 2 * p (y + s)

theorem rotate (p : T → Int) (s u l : T) (hs : s ≠ 0) :
    p (u + 0*l + sq 0*s) + (p (u + 1*l + sq 1*s) + (p (u + 2*l + sq 2*s) + 0)) =
      tilt p s (u + (-s) * sq l) := by
  have cases3 : ∀ s u l : T, s ≠ 0 →
      let y := u + (-s)*sq l
      let a := u + 0*l + sq 0*s
      let b := u + 1*l + sq 1*s
      let c := u + 2*l + sq 2*s
      (a = y ∧ b = y+s ∧ c = y+s) ∨
      (a = y+s ∧ b = y ∧ c = y+s) ∨
      (a = y+s ∧ b = y+s ∧ c = y) := by decide
  unfold tilt
  rcases cases3 s u l hs with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
    rw [a,b,c] <;> omega

theorem diagonal {Q : X → T} (h : Quad V Q) (v : X) (hv : Q v ≠ 0) :
    ∃ (R : X → T) (l : Form V), Quad V R ∧
      (∀ x, R x = Q x + (-Q v)*sq (l.val x)) ∧
      ∀ p : T → Int, total V.points (fun x => tilt p (Q v) (R x)) =
          3 * total V.points (fun x => p (Q x)) := by
  obtain ⟨l,hl⟩ := h v
  refine ⟨fun x => Q x + (-Q v)*sq (l.val x), l,
    quad_add h (square_quad l (-Q v)), fun x => rfl, ?_⟩
  intro p
  have t : total V.points (fun x =>
      total (0 :: gf3.units) (fun a => p (Q (V.move x v a)))) =
      3 * total V.points (fun x => p (Q x)) :=
    translate_sum (M := V) v (fun x => p (Q x))
  rw [← t]
  apply total_congr
  intro x _
  change _ = p (Q (V.move x v 0)) +
    (p (Q (V.move x v 1)) + (p (Q (V.move x v 2)) + 0))
  rw [hl, hl, hl]
  exact (rotate p (Q v) (Q x) (l.val x) hv).symm

/- Two prices are carried together. After three nonzero pivots it
   suffices to bound the price at every possible remaining trit. -/
def terminal (m : Int) (p : T → Int) (z : Int) :=
  decide (m*p 0 < z)

def everywhere (m : Int) (p : T → Int) (z : Int) :=
  decide (∀ x, m*p x < z)

def safe (m : Int) : Nat → (T → Int) → Int → (T → Int) → Int → Bool
  | 0, p, z, r, b => everywhere m p z || everywhere m r b
  | k+1, p, z, r, b =>
    (terminal m p z || terminal m r b) &&
    safe m k (tilt p 1) (3*z) (tilt r 1) (3*b) &&
    safe m k (tilt p 2) (3*z) (tilt r 2) (3*b)

theorem uniform_cut {m : Int} (size : (V.points.length : Int) = m)
    (Q : X → T) (p : T → Int) (z : Int) (h : everywhere m p z = true)
    (bound : z ≤ total V.points (fun x => p (Q x))) : False := by
  unfold everywhere at h
  have hh := of_decide_eq_true h
  have high : ∃ a : T, ∀ x, p x ≤ p a := by
    have tri : ∀ x : T, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    by_cases e : p 0 ≤ p 1
    · by_cases f : p 1 ≤ p 2
      · exact ⟨2, fun x => by rcases tri x with rfl | rfl | rfl <;> omega⟩
      · exact ⟨1, fun x => by rcases tri x with rfl | rfl | rfl <;> omega⟩
    · by_cases f : p 0 ≤ p 2
      · exact ⟨2, fun x => by rcases tri x with rfl | rfl | rfl <;> omega⟩
      · exact ⟨0, fun x => by rcases tri x with rfl | rfl | rfl <;> omega⟩
  obtain ⟨a,ha⟩ := high
  have ht := total_le (s := V.points) (f := fun x => p (Q x)) (g := fun _ => p a)
    (fun x _ => ha (Q x))
  rw [total_const, size] at ht
  exact Int.not_lt_of_ge (Int.le_trans bound ht) (hh a)

theorem safe_sound {m : Int} (size : (V.points.length : Int) = m)
    {Q : X → T} (h : Quad V Q) (k : Nat) (p : T → Int) (z : Int) (r : T → Int) (b : Int)
    (ok : safe m k p z r b = true)
    (P : z ≤ total V.points (fun x => p (Q x)))
    (R : b ≤ total V.points (fun x => r (Q x))) : False := by
  induction k generalizing Q p z r b with
  | zero =>
    rw [safe, Bool.or_eq_true] at ok
    rcases ok with e | e
    · exact uniform_cut size Q p z e P
    · exact uniform_cut size Q r b e R
  | succ k ih =>
    rw [safe, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at ok
    by_cases he : ∀ x, Q x = 0
    · simp only [he, total_const, size] at P R
      rcases ok.1.1 with t | t
      · exact Int.not_lt_of_ge P (of_decide_eq_true t)
      · exact Int.not_lt_of_ge R (of_decide_eq_true t)
    · obtain ⟨v,hv⟩ := Classical.not_forall.mp he
      obtain ⟨S,_,hs,_,e⟩ := diagonal h v hv
      apply @ih S hs (tilt p (Q v)) (3*z) (tilt r (Q v)) (3*b)
      · rcases (show ∀ s : T, s ≠ 0 → s = 1 ∨ s = 2 by decide) _ hv with a | a
        · rw [a]; exact ok.1.2
        · rw [a]; exact ok.2
      · rw [e]; omega
      · rw [e]; omega

def cover (m : Int) (p : T → Int) (z : Int) :=
  terminal m p z &&
  safe m 2 (tilt p 1) (3*z) (tilt p 1) (3*z) &&
  safe m 1 (tilt (tilt p 2) 1) (9*z) (tilt (tilt p 2) 1) (9*z) &&
  safe m 1 (tilt (tilt p 2) 2) (9*z) (tilt (tilt p 2) 2) (9*z)

theorem force_extension {m : Int} (size : (V.points.length : Int) = m)
    {Q : X → T} (h : Quad V Q) (p : T → Int) (z : Int)
    (ok : cover m p z = true) (P : z ≤ total V.points (fun x => p (Q x))) :
    ∃ l : Form V, ∀ x, Q x = 2 * sq (l.val x) := by
  simp only [cover, Bool.and_eq_true] at ok
  have two : ∀ s : T, s ≠ 0 → s = 1 ∨ s = 2 := by decide
  by_cases he : ∀ x, Q x = 0
  · simp only [he, total_const, size] at P
    exact False.elim (Int.not_lt_of_ge P (of_decide_eq_true ok.1.1.1))
  obtain ⟨v,hv⟩ := Classical.not_forall.mp he
  obtain ⟨S,l,hs,hl,e⟩ := diagonal h v hv
  have P' : 3*z ≤ total V.points (fun x => tilt p (Q v) (S x)) := by rw [e]; omega
  rcases two _ hv with a | a
  · rw [a] at P'
    exact False.elim (safe_sound size hs 2 _ _ _ _ ok.1.1.2 P' P')
  rw [a] at P' hl
  by_cases se : ∀ x, S x = 0
  · refine ⟨l, fun x => ?_⟩
    exact (show ∀ u t : T, 0 = u + (-2)*sq t → u = 2*sq t by decide)
      _ _ ((se x).symm.trans (hl x))
  obtain ⟨w,hw⟩ := Classical.not_forall.mp se
  obtain ⟨U,_,hu,_,b⟩ := diagonal hs w hw
  have L : 9*z ≤ total V.points (fun x => tilt (tilt p 2) (S w) (U x)) := by
    rw [b]; omega
  rcases two _ hw with j | j
  · rw [j] at L
    exact False.elim (safe_sound size hu 1 _ _ _ _ ok.1.2 L L)
  · rw [j] at L
    exact False.elim (safe_sound size hu 1 _ _ _ _ ok.2 L L)

end Ternary

theorem erase_one (G : Matrix M) (v : X) (h : 0 < weight G v) :
    ∃ H : Matrix M, H.length = G.length ∧ weight H v + 1 = weight G v ∧
      ∀ x, weight H x ≤ weight G x ∧ weight G x ≤ weight H x + 1 := by
  induction G with
  | nil => simp at h
  | cons f G ih =>
    rw [weight_cons] at h
    by_cases e : f.val v = 0
    · have z : nz (f.val v) = 0 := by simp [nz,e]
      obtain ⟨H,l,w,b⟩ := ih (by omega)
      refine ⟨f::H, by simp [l], ?_, ?_⟩
      · rw [weight_cons, weight_cons]; omega
      · intro x
        have := b x
        rw [weight_cons, weight_cons]; omega
    · refine ⟨origin M :: G, rfl, ?_, ?_⟩
      · simp [origin, nz, e, Nat.add_comm]
      · intro x
        have u : nz (f.val x) ≤ 1 := by unfold nz; split <;> decide
        rw [weight_cons, weight_cons, show nz ((origin M).val x) = 0 by simp [nz, origin]]
        omega

theorem normalize (G : Matrix M) (d : Nat) (hd : 0 < d) (c : Separated G d)
    (small : A G 0 < (M.points.length : Int)) :
    ∃ (H : Matrix M) (v : X), H.length = G.length ∧ A H 0 = A G 0 ∧
      Separated H d ∧ weight H v = d := by
  have claim (fuel : Nat) : ∀ d, 0 < d → Separated G d → G.length ≤ d + fuel →
      ∃ (H : Matrix M) (v : X), H.length = G.length ∧ A H 0 = A G 0 ∧
        Separated H d ∧ weight H v = d := by
    induction fuel with
    | zero =>
      intro d hd c u
      have e : ∃ v, weight G v ≠ 0 := by
        apply Classical.byContradiction
        intro no
        have h (x : X) : weight G x = 0 := by
          by_cases z : weight G x = 0
          · exact z
          · exact False.elim (no ⟨x,z⟩)
        simp only [A,h,eq_self,ite_true,total_const,Int.mul_one] at small
        omega
      obtain ⟨v,hv⟩ := e
      refine ⟨G,v,rfl,rfl,c,?_⟩
      have := weight_le G v
      have := (c v).resolve_left hv
      omega
    | succ fuel ih =>
      intro d hd c u
      by_cases e : ∃ v, weight G v = d
      · obtain ⟨v,hv⟩ := e
        exact ⟨G,v,rfl,rfl,c,hv⟩
      have higher : Separated G (d+1) := by
        intro x
        have no : weight G x ≠ d := fun h => e ⟨x,h⟩
        have := c x
        omega
      obtain ⟨H,v,l,z,b,w⟩ := ih (d+1) (by omega) higher (by omega)
      obtain ⟨T,t,r,a⟩ := erase_one H v (by omega)
      refine ⟨T,v,t.trans l,?_,?_,by omega⟩
      · rw [← z]
        unfold A
        apply total_congr
        intro x _
        have := b x
        have := a x
        have eq : weight T x = 0 ↔ weight H x = 0 := by omega
        simp only [eq]
      · intro x
        have := b x
        have := a x
        omega
  exact claim G.length d hd c (by omega)

/- Closed certificate tests are separated from their soundness proofs. -/
abbrev Coeff := List (Nat × Int)

def lpTest (q n d m : Nat) (a y : Int) (ts : Coeff) : Bool :=
  decide ((∀ t ∈ ts, 0 ≤ t.2) ∧
    (∀ i : Fin (n+1), d ≤ i.val → y + fastRow q n ts i.val ≤ 0) ∧
    (y + fastRow q n ts 0) * a < (m : Int)*y)

theorem lp_false {G : Matrix M} {n d m : Nat} {a : Int}
    (len : G.length = n) (hd : Separated G d)
    (size : M.points.length = m) (zero : A G 0 = a)
    (y : Int) (ts : Coeff) (test : lpTest q n d m a y ts = true) : False := by
  unfold lpTest at test
  obtain ⟨sign,cols,gap⟩ := of_decide_eq_true test
  have e := multiset_bound G len hd y ts sign (by
    intro i hi hin
    rw [row_eq]
    exact cols ⟨i, Nat.lt_succ_of_le hin⟩ hi)
  rw [row_eq, size, zero] at e
  exact Int.not_lt_of_ge e gap

structure ImageCode (G : Matrix M) (n d m : Nat) (a : Int) : Prop where
  len : G.length = n
  dist : Separated G d
  size : M.points.length = m
  zero : A G 0 = a

theorem ImageCode.child {G : Matrix M} {n d m : Nat} {a : Int}
    (c : ImageCode G n d m a) (v : X) {w : Nat} (hv : weight G v = w)
    (pos : 0 < w) (bound : (q-1)*w < q*d) :
    ImageCode (residual G v) (n-w) (d-(q-1)*w/q) m ((q : Int)*a) := by
  subst w
  have := (split_length G v).1
  rw [c.len] at this
  refine ⟨by omega, residual_distance c.dist v bound, c.size, ?_⟩
  rw [residual_mass c.dist v pos bound, c.zero]

theorem ImageCode.center {G : Matrix M} {n d m : Nat} {a : Int}
    (c : ImageCode G n d m a) (pos : 0 < d) (sm : a < (m : Int)) :
    ∃ (H : Matrix M) (v : X), ImageCode H n d m a ∧ weight H v = d := by
  obtain ⟨H,v,len,z,b,h⟩ := normalize G d pos c.dist (by rw [c.zero,c.size]; exact sm)
  exact ⟨H,v,⟨len.trans c.len,b,c.size,z.trans c.zero⟩,h⟩

theorem Code.toImage {G : Matrix M} {n k d : Nat} (c : Code G n k d) :
    ImageCode G n d (q^k) 1 := ⟨c.length,c.distance,c.size,c.injective⟩

theorem ImageCode.refute {G : Matrix M} {n d m : Nat} {a : Int}
    (c : ImageCode G n d m a) (y : Int) (ts : Coeff)
    (test : lpTest q n d m a y ts = true) : False :=
  lp_false c.len c.dist c.size c.zero y ts test

namespace Ternary
variable {V : Messages gf3 X}

def prices (p : List Int) (x : T) := p.getD x.val 0

def priceTest (n d skipWeight : Nat) (ts : Coeff) (p : List Int) (z : Int) : Bool :=
  decide ((∀ t ∈ ts, 0 ≤ t.2) ∧
    (∀ i : Fin (n+1), d ≤ i.val → i.val ≠ skipWeight →
      fastRow 3 n ts i.val ≤ prices p (trit i.val)) ∧
    prices p 0 - fastRow 3 n ts 0 = z)

theorem cut {G : Matrix V} {n k d skipWeight : Nat} (c : Code G n k d)
    (deleted : ∀ x, weight G x ≠ 0 → weight G x ≠ skipWeight) (ts : Coeff)
    (p : List Int) (z : Int) (ok : priceTest n d skipWeight ts p z = true) :
    z ≤ total V.points (fun x => prices p (trit (weight G x))) := by
  unfold priceTest at ok
  obtain ⟨sgn,col,eq⟩ := of_decide_eq_true ok
  have h := price_bound G c.length ts sgn (fun i => prices p (trit i)) (by
    intro x hx
    have len := weight_le G x
    rw [c.length] at len
    rw [row_eq]
    exact col ⟨_,Nat.lt_succ_of_le len⟩ ((c.distance x).resolve_left hx) (deleted x hx))
  rw [row_eq, c.injective, Int.mul_one] at h
  rw [← eq]
  exact h

theorem extend {G : Matrix V} {n k d : Nat} (c : Code G n k d)
    (h : trit d = 2) (l : Form V)
    (e : ∀ x, trit (weight G x) = 2 * sq (l.val x)) :
    Code (l::G) (n+1) k (d+1) := by
  have eq0 (x : X) (hx : weight G x = 0) : nz (l.val x) = 0 := by
    have r := e x
    rw [hx] at r
    exact (show ∀ a : T, trit 0 = 2*sq a → nz a = 0 by decide) _ r
  refine ⟨by rw [List.length_cons,c.length], c.size, ?_, ?_⟩
  · rw [← c.injective]
    unfold A
    apply total_congr
    intro x _
    rw [weight_cons]
    have iff0 : nz (l.val x) + weight G x = 0 ↔ weight G x = 0 := by
      have := eq0 x
      omega
    simp only [iff0]
  · intro x
    rw [weight_cons]
    rcases c.distance x with r | r
    · exact Or.inl (by rw [eq0 x r, r])
    · right
      by_cases eq : weight G x = d
      · have t := e x
        rw [eq,h] at t
        have u := (show ∀ a : T, 2 = 2*sq a → nz a = 1 by decide) _ t
        omega
      · omega

theorem via_extension {G : Matrix V} {n k d skipWeight : Nat} (c : Code G n k d)
    (deleted : ∀ x, weight G x ≠ 0 → weight G x ≠ skipWeight) (ts : Coeff)
    (p : List Int) (z : Int) (y : Int) (vs : Coeff)
    (ok : priceTest n d skipWeight ts p z = true)
    (cov : cover ((3^k : Nat) : Int) (prices p) z = true)
    (modulus : trit d = 2)
    (lp : lpTest 3 (n+1) (d+1) (3^k) 1 y vs = true) : False := by
  have size := congrArg Int.ofNat c.size
  obtain ⟨l,e⟩ := force_extension size (norm_quad G) (prices p) z cov (cut c deleted ts p z ok)
  exact (extend c modulus l e).toImage.refute y vs lp

end Ternary

/- The three-term recurrence in degree follows by adjoining a linear
   factor whose coefficient is either q-1 or -1. All orders are exact. -/
namespace Degree

def gap (a n u j x y z : Int) : Int :=
  (j+2)*z - (u-(a-1)*(j+1))*y + a*(n-j)*x

def Law (a n u : Int) (p : Nat → Int) : Prop :=
  p 1 = u*p 0 ∧ ∀ j : Nat, gap a n u j (p j) (p (j+1)) (p (j+2)) = 0

theorem step {a n u : Int} {p : Nat → Int} (l : Law a n u p) (c : Int)
    (root : c*c = (a-1)*c+a) : Law a (n+1) (u+c) (push c p) := by
  constructor
  · change p 1 + c*p 0 = (u+c)*p 0
    rw [l.1, Int.add_mul]
  intro j
  obtain ⟨w,hw,hprev⟩ : ∃ w : Int, push c p j = p j + c*w ∧
      gap a n u ((j : Int)-1) w (p j) (p (j+1)) = 0 := by
    cases j with
    | zero =>
      refine ⟨0, by simp [push], ?_⟩
      simp [gap, l.1]
    | succ j =>
      refine ⟨p j, rfl, ?_⟩
      rw [Int.natCast_succ, Int.add_sub_cancel]
      exact l.2 j
  have algebra (i x y z : Int) :
      gap a (n+1) (u+c) i (x+c*w) (y+c*x) (z+c*y) =
      gap a n u i x y z + c * gap a n u (i-1) w x y +
      ((a-1)*c + a - c*c)*x := by
    unfold gap
    grind
  change gap a (n+1) (u+c) (j : Int) (push c p j)
    (p (j+1)+c*p j) (p (j+2)+c*p (j+1)) = 0
  rw [hw,algebra,l.2 j,hprev,root]
  simp

theorem factors_law (a : Int) (z w : Nat) :
    Law a ((z : Int) + w) ((z : Int)*a - w) (factors (-1) (factors a mark z) w) := by
  induction w with
  | zero =>
    simp only [factors, Int.natCast_zero, Int.add_zero, Int.sub_zero]
    induction z with
    | zero =>
      constructor
      · simp [factors,mark]
      · intro j
        cases j with
        | zero => simp [factors, gap, mark]
        | succ j => simp [factors, gap, mark]
    | succ z ih =>
      rw [factors,Int.natCast_succ,Int.add_mul,Int.one_mul]
      exact step ih a (by grind)
  | succ w ih =>
    rw [factors,Int.natCast_succ,← Int.add_assoc,
      show (z : Int)*a - ((w : Int)+1) = (z : Int)*a - w + (-1) by omega]
    exact step ih (-1) (by grind)

end Degree

theorem kraw_recurrence (q n i : Nat) (hi : i ≤ n) :
    kraw q n i 1 = ((q : Int)-1)*n - (q : Int)*i ∧
    ∀ j : Nat, ((j : Int)+2)*kraw q n i (j+2) =
      (((q : Int)-1)*n - (q : Int)*i - ((q : Int)-2)*((j : Int)+1))*kraw q n i (j+1)
      - ((q : Int)-1)*((n : Int)-j)*kraw q n i j := by
  have t := Degree.factors_law ((q : Int)-1) (n-i) i
  have u : ((n-i : Nat) : Int)*((q : Int)-1) - i = ((q : Int)-1)*n - (q : Int)*i := by
    rw [Int.ofNat_sub hi]
    grind
  rw [u, Int.ofNat_sub hi, Int.sub_add_cancel] at t
  change Degree.Law ((q : Int)-1) n (((q : Int)-1)*n - (q : Int)*i) (kraw q n i) at t
  constructor
  · rw [t.1, show kraw q n i 0 = 1 from K_unit q (n-i) i, Int.mul_one]
  · intro j
    have h := t.2 j
    unfold Degree.gap at h
    rw [show (q : Int)-1-1 = (q : Int)-2 by omega] at h
    omega

theorem residual_absent {G : Matrix M} {n d m : Nat} {a : Int}
    (c : ImageCode G n d m a) (w : Nat) (pos : 0 < w) (bound : (q-1)*w < q*d)
    (ban : ∀ H : Matrix M, ¬ ImageCode H (n-w) (d-(q-1)*w/q) m ((q : Int)*a)) :
    A G w = 0 := by
  have h (x : X) : weight G x ≠ w := fun e => ban _ (c.child x e pos bound)
  simp only [A, h, ite_false, total_const, Int.mul_zero]

end

/- Real characters in characteristic two. The polar rows of a quadratic
   sign give a short proof of the required divisibility without ranks. -/
namespace Walsh

variable {X : Type} {q : Nat} [NeZero q] {F : Alphabet q} {M : Messages F X}
abbrev Signal (X : Type) := X → Int

structure RealSigns (F : Alphabet q) : Prop where
  unit : ∀ x : Fin q, psi x = 1 ∨ psi x = -1
  product : ∀ x y, psi (F.plus x y) = psi x * psi y

theorem real2 : RealSigns gf2 := by constructor <;> decide
theorem real4 : RealSigns gf4 := by constructor <;> decide

def chi (g : Form M) : Signal X := fun x => psi (g.val x)

def inner (s : List X) (f g : Signal X) := total s (fun x => f x * g x)

theorem right_mul (s : List X) (f : Signal X) (a : Int) :
    total s (fun x => f x * a) = total s f * a := by
  rw [Int.mul_comm (total s f) a, ← total_mul]
  apply total_congr
  intro x _
  exact Int.mul_comm (f x) a

theorem inner_comm (s : List X) (f g : Signal X) : inner s f g = inner s g f := by
  unfold inner
  apply total_congr
  intro x _
  exact Int.mul_comm _ _

theorem char_product (h : RealSigns F) (a b : Form M) :
    inner M.points (chi a) (chi b) = (M.points.length : Int) * vanishes (joint a b) := by
  rw [← orthogonal]
  unfold inner
  apply total_congr
  intro x _
  exact (h.product (a.val x) (b.val x)).symm

theorem char_square (h : RealSigns F) (a : Form M) :
    inner M.points (chi a) (chi a) = (M.points.length : Int) := by
  have e (x : X) : chi a x * chi a x = 1 := by
    unfold chi
    rcases h.unit (a.val x) with t | t <;> rw [t] <;> decide
  simp only [inner, e, total_const, Int.mul_one]

theorem char_orth (h : RealSigns F) (a b : Form M) (e : chi a ≠ chi b) :
    inner M.points (chi a) (chi b) = 0 := by
  rw [char_product h]
  have z : vanishes (joint a b) = 0 := by
    unfold vanishes
    apply ite_eq_right
    intro hall
    apply e
    funext x
    have t := of_decide_eq_true (List.all_eq_true.mp hall x (M.full x))
    change F.plus (a.val x) (b.val x) = 0 at t
    have k := h.product (a.val x) (b.val x)
    rw [t, show psi (0 : Fin q) = 1 by simp [psi]] at k
    unfold chi
    rcases h.unit (a.val x) with u | u <;>
      rcases h.unit (b.val x) with v | v <;> rw [u,v] at k ⊢ <;> omega
  rw [z, Int.mul_zero]

theorem single_le {s : List X} {f : Signal X} (h : ∀ x ∈ s, 0 ≤ f x)
    {a : X} (ha : a ∈ s) : f a ≤ total s f := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    have t (x) (hx : x ∈ s) := h x (List.mem_cons_of_mem b hx)
    rw [total_cons]
    rcases List.mem_cons.mp ha with eq | mem
    · rw [eq]; have := total_nonneg t; omega
    · have := ih t mem
      have := h b List.mem_cons_self
      omega

theorem exists_nonzero {s : List X} {f : Signal X} (h : total s f ≠ 0) :
    ∃ a ∈ s, f a ≠ 0 := by
  apply Classical.byContradiction
  intro no
  apply h
  have e : total s f = total s (fun _ => 0) := by
    apply total_congr
    intro a ha
    by_cases t : f a = 0
    · exact t
    · exact False.elim (no ⟨a,ha,t⟩)
  rw [e,total_const,Int.mul_zero]

theorem representatives (s : List X) : ∃ t : List X, t.Nodup ∧ ∀ x, x ∈ t ↔ x ∈ s := by
  induction s with
  | nil => exact ⟨[], by simp, fun _ => Iff.rfl⟩
  | cons x s ih =>
    obtain ⟨t,nd,mem⟩ := ih
    by_cases e : x ∈ t
    · refine ⟨t,nd, fun y => ?_⟩
      rw [List.mem_cons, ← mem]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ e) id⟩
    · exact ⟨x::t,List.nodup_cons.mpr ⟨e,nd⟩,fun y => by simp only [List.mem_cons, mem]⟩

structure Polar (M : Messages F X) (f : Signal X) (p : X → Form M) : Prop where
  unit : ∀ x, f x = 1 ∨ f x = -1
  shift : ∀ x y, f (M.move x y 1) = f x * f y * chi (p y) x
  symm : ∀ x y, f (M.move x y 1) = f (M.move y x 1)

variable {f : Signal X} {p : X → Form M}

theorem Polar.expand (b : Polar M f p) (x : X) :
    total M.points f * f x = total M.points (fun y => f y * chi (p y) x) := by
  rw [← M.invariant f x 1, ← right_mul]
  apply total_congr
  intro y _
  rw [b.symm, b.shift]
  have sq : f x * f x = 1 := by
    rcases b.unit x with t | t <;> rw [t] <;> decide
  calc
    _ = (f x * f x) * (f y * chi (p y) x) := by ac_rfl
    _ = _ := by rw [sq, Int.one_mul]

theorem Polar.coeff (b : Polar M f p) (y : X) :
    inner M.points f (chi (p y)) = f y * total M.points f := by
  unfold inner
  rw [← M.invariant f y 1, ← total_mul]
  apply total_congr
  intro x _
  rw [b.shift]
  have sq : f y * f y = 1 := by
    rcases b.unit y with t | t <;> rw [t] <;> decide
  calc
    _ = 1 * (f x * chi (p y) x) := by rw [Int.one_mul]
    _ = (f y * f y) * (f x * chi (p y) x) := by rw [sq]
    _ = _ := by ac_rfl

theorem Polar.transform (b : Polar M f p) (g : Signal X) :
    total M.points f * inner M.points f g =
      total M.points (fun y => f y * inner M.points (chi (p y)) g) := by
  unfold inner
  simp only [← total_mul, ← Int.mul_assoc, b.expand]
  have t := total_comm M.points M.points (fun x y => f y * chi (p y) x * g x)
  simpa only [right_mul] using t

theorem Polar.divisor (b : Polar M f p) (h : RealSigns F) (nz : total M.points f ≠ 0) :
    ∃ r : Int, total M.points f * r = (M.points.length : Int) := by
  obtain ⟨s,nd,mem⟩ := representatives (M.points.map (fun y => chi (p y)))
  have support (g : Signal X) (hg : g ∈ s) :
      ∃ y, chi (p y) = g := by
    obtain ⟨y,_,eq⟩ := List.mem_map.mp ((mem g).mp hg)
    exact ⟨y,eq⟩
  have diagValue (y : X) : total s (fun g => inner M.points (chi (p y)) g) =
      (M.points.length : Int) := by
    have hy : chi (p y) ∈ s := (mem _).mpr (List.mem_map.mpr ⟨y,M.full y,rfl⟩)
    rw [total_single nd _ hy]
    · exact char_square h _
    · intro g hg ne
      obtain ⟨z,rfl⟩ := support g hg
      exact char_orth h _ _ (Ne.symm ne)
  have sum : total s (fun g => inner M.points f g) = (M.points.length : Int) := by
    apply Int.eq_of_mul_eq_mul_left nz
    rw [← total_mul]
    simp only [b.transform]
    rw [total_comm s M.points (fun g y => f y * inner M.points (chi (p y)) g)]
    simp only [total_mul, diagValue, right_mul]
  have factor (t : List (Signal X)) (sub : ∀ g ∈ t, g ∈ s) :
      ∃ r : Int, total M.points f * r = total t (fun g => inner M.points f g) := by
    induction t with
    | nil => exact ⟨0,Int.mul_zero _⟩
    | cons g t ih =>
      obtain ⟨y,e⟩ := support g (sub _ List.mem_cons_self)
      obtain ⟨r,hr⟩ := ih (fun z hz => sub z (List.mem_cons_of_mem _ hz))
      refine ⟨f y + r, ?_⟩
      rw [Int.mul_add,hr,total_cons,← e,b.coeff,Int.mul_comm (total M.points f) (f y)]
  obtain ⟨r,hr⟩ := factor s (fun _ hx => hx)
  exact ⟨r,hr.trans sum⟩

theorem Polar.capacity (b : Polar M f p) (g : Signal X) (J : Int)
    (bounds : ∀ a : Form M, 0 ≤ inner M.points (chi a) g ∧
      inner M.points (chi a) g ≤ (M.points.length : Int)*J)
    (r : Int) (hr : total M.points f * r = (M.points.length : Int))
    (hm : 0 < (M.points.length : Int)) :
    2 * inner M.points f g ≤ (M.points.length : Int)*J * (1 + (if 0 ≤ r then r else -r)) := by
  let m := (M.points.length : Int)
  have s : m * inner M.points f g =
      total M.points (fun y => r * f y * inner M.points (chi (p y)) g) := by
    calc
      _ = r * (total M.points f * inner M.points f g) := by
        rw [← Int.mul_assoc, Int.mul_comm r, hr]
      _ = _ := by rw [b.transform, ← total_mul]; simp only [Int.mul_assoc]
  let u := if 0 ≤ r then r else -r
  have bound : total M.points (fun y => 2 * (r * f y * inner M.points (chi (p y)) g)) ≤
      total M.points (fun y => (m*J) * (r * f y + u)) := by
    apply total_le
    intro y _
    obtain ⟨lo, hi⟩ := bounds (p y)
    have v : r * f y = u ∨ r * f y = -u := by
      unfold u
      rcases b.unit y with he | he <;> rw [he] <;>
        simp only [Int.mul_one,Int.mul_neg_one] <;> split <;> omega
    have hu : 0 ≤ u := by unfold u; split <;> omega
    rcases v with e | e
    · rw [e, Int.two_mul, Int.mul_add, Int.mul_comm (m*J) u]
      have hbound := Int.mul_le_mul_of_nonneg_left hi hu
      exact Int.add_le_add hbound hbound
    · rw [e, Int.add_left_neg, Int.mul_zero, Int.neg_mul]
      have := Int.mul_nonneg hu lo
      omega
  rw [total_mul, ← s, total_mul, total_add, total_mul, total_const,
      Int.mul_comm r (total M.points f), hr] at bound
  have aux : m * (2 * inner M.points f g) ≤ m * (m*J*(1+u)) := by
    rw [Int.mul_left_comm m 2, Int.mul_left_comm m (m*J), Int.mul_add, Int.mul_one]
    exact bound
  apply Int.le_of_not_gt
  intro bad
  exact Int.not_lt_of_ge aux (Int.mul_lt_mul_of_pos_left bad hm)

/- Multiplicity of a syndrome on a weight sphere. -/
def fiber (G : Matrix M) (j : Nat) (a : Form M) :=
  total (sphere G j) (fun g => vanishes (joint a g))

theorem fiber_nonneg (G : Matrix M) (j : Nat) (a : Form M) : 0 ≤ fiber G j a := by
  unfold fiber
  apply total_nonneg
  intro g _
  unfold vanishes
  split <;> decide

theorem sphere_transform (h : RealSigns F) (G : Matrix M) (j : Nat) (a : Form M) :
    inner M.points (chi a) (fun x => entry G x j) =
      (M.points.length : Int) * fiber G j a := by
  have e := total_comm M.points (sphere G j) (fun x g => chi a x * chi g x)
  have t (x : X) : total (sphere G j) (fun g => chi g x) = entry G x j :=
    unshifted G x j
  have u (g : Form M) : total M.points (fun x => chi a x * chi g x) =
      (M.points.length : Int) * vanishes (joint a g) := char_product h _ _
  simpa only [total_mul,t,u,inner,fiber] using e

def pairTest (q n : Nat) : Bool :=
  decide (∀ i : Fin (n+1),
    let k := fast q n i.val
    let a := (q : Int)-2
    let b := (q : Int)-1
    k 2 * k 2 = fast q n 0 2 + a*b*((n : Int)-1)*k 1 +
      (a*a+2*b*((n : Int)-2))*k 2 + (6*a)*k 3 + 6*k 4)

def ShortFree (G : Matrix M) : Prop := ∀ i, 1 ≤ i → i ≤ 4 → B G i = 0

theorem pair_energy (G : Matrix M) (hf : ShortFree G)
    (test : pairTest q G.length = true) :
    total M.points (fun x => entry G x 2 * entry G x 2) =
      (M.points.length : Int) * kraw q G.length 0 2 := by
  have z (i) (l : 1 ≤ i) (r : i ≤ 4) :
      total M.points (fun x => entry G x i) = 0 := by
    rw [macWilliams,hf i l r,Int.mul_zero]
  let a := (q : Int)-2
  let b := (q : Int)-1
  let n := (G.length : Int)
  calc
    _ = total M.points (fun x => kraw q G.length 0 2 +
        a*b*(n-1)*entry G x 1 + (a*a+2*b*(n-2))*entry G x 2 +
        (6*a)*entry G x 3 + 6*entry G x 4) := by
      apply total_congr
      intro x _
      unfold pairTest at test
      have e := of_decide_eq_true test ⟨weight G x,Nat.lt_succ_of_le (weight_le G x)⟩
      simpa only [entry,fast_eq,a,b,n] using e
    _ = _ := by
      simp only [total_add,total_mul,total_const,z 1 (by decide) (by decide),
        z 2 (by decide) (by decide),z 3 (by decide) (by decide),
        z 4 (by decide) (by decide),Int.mul_zero,Int.add_zero]

theorem sphere_len (G : Matrix M) (j : Nat) (hz : ∃ x, weight G x = 0) :
    ((sphere G j).length : Int) = kraw q G.length 0 j := by
  obtain ⟨x,z⟩ := hz
  have zeros (T : Matrix M) (i : Nat) :
      weight T x = 0 → ∀ g ∈ sphere T i, g.val x = 0 := by
    induction T generalizing i with
    | nil =>
      intro _ g hg
      by_cases hi : i = 0
      · rw [hi, sphere_zero] at hg
        exact congrArg (fun v : Form M => v.val x) (List.mem_singleton.mp hg)
      · simp [sphere,hi] at hg
    | cons f T ih =>
      intro h
      rw [weight_cons] at h
      have hf : f.val x = 0 := by
        have hh : nz (f.val x) = 0 := by omega
        simpa [nz] using hh
      intro g hg
      cases i with
      | zero =>
        rw [sphere_zero] at hg
        exact congrArg (fun v : Form M => v.val x) (List.mem_singleton.mp hg)
      | succ i =>
        rw [sphere] at hg
        rcases List.mem_append.mp hg with m | m
        · exact ih (i+1) (by omega) g m
        · obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp m
          obtain ⟨c,_,rfl⟩ := List.mem_map.mp hm
          change F.plus (u.val x) (F.mul c (f.val x)) = 0
          rw [ih i (by omega) u hu, hf, F.mulZero,F.addZero]
  have t := unshifted G x j
  have u : total (sphere G j) (fun g => psi (g.val x)) = total (sphere G j) (fun _ => 1) := by
    apply total_congr
    intro g hg
    rw [zeros G j z g hg]
    simp [psi]
  rw [u,total_const,Int.mul_one] at t
  unfold entry at t
  rwa [z] at t

theorem second_capacity (h : RealSigns F) (G : Matrix M) (hf : ShortFree G)
    (hz : ∃ x, weight G x = 0) (test : pairTest q G.length = true) (a : Form M) :
    0 ≤ inner M.points (chi a) (fun x => entry G x 2) ∧
    inner M.points (chi a) (fun x => entry G x 2) ≤ (M.points.length : Int)*1 := by
  let t (g : Form M) := inner M.points (chi g) (fun x => entry G x 2)
  have m := Int.natCast_nonneg M.points.length
  have lo (g : Form M) : 0 ≤ t g := by
    unfold t
    rw [sphere_transform h]
    exact Int.mul_nonneg m (fiber_nonneg _ _ _)
  refine ⟨lo a, ?_⟩
  rw [Int.mul_one]
  change t a ≤ _
  have lower (g : Form M) (hg : g ∈ sphere G 2) :
      (M.points.length : Int) ≤ t g := by
    have diag := char_square h g
    unfold t
    rw [sphere_transform h]
    have s := single_le (s := sphere G 2)
      (f := fun z => vanishes (joint g z))
      (by intro z _; unfold vanishes; split <;> decide) hg
    rw [char_product h] at diag
    exact Int.le_trans (Int.le_of_eq diag.symm) (Int.mul_le_mul_of_nonneg_left s m)
  have energy : total (sphere G 2) t = (M.points.length : Int) * kraw q G.length 0 2 := by
    have u := total_comm (sphere G 2) M.points (fun g x => chi g x * entry G x 2)
    have v (x : X) : total (sphere G 2) (fun g => chi g x) = entry G x 2 := unshifted G x 2
    simp only [right_mul,v,pair_energy G hf test] at u
    exact u
  by_cases e : t a = 0
  · rw [e]; exact m
  have hit : ∃ g ∈ sphere G 2, chi a = chi g := by
    apply Classical.byContradiction
    intro no
    apply e
    have u := total_comm (sphere G 2) M.points (fun g x => chi a x * chi g x)
    have v (x : X) : total (sphere G 2) (fun g => chi g x) = entry G x 2 := unshifted G x 2
    have w : total (sphere G 2) (fun g => inner M.points (chi a) (chi g)) =
        total (sphere G 2) (fun _ => 0) := by
      apply total_congr
      intro g hg
      exact char_orth h a g (fun eq => no ⟨g,hg,eq⟩)
    rw [total_const,Int.mul_zero] at w
    have j : total (sphere G 2) (fun g => inner M.points (chi a) (chi g)) = t a := by
      simpa only [total_mul,v,t,inner] using u
    exact j.symm.trans w
  obtain ⟨g,hg,eq⟩ := hit
  have s := single_le (s := sphere G 2) (f := fun z => t z + -(M.points.length : Int))
    (by intro z hz'; have := lower z hz'; omega) hg
  rw [total_add,energy,total_const,sphere_len G 2 hz,Int.mul_neg,
      Int.mul_comm (kraw q G.length 0 2)] at s
  have ta : t a = t g := by unfold t; rw [eq]
  omega

section
variable {N : Messages gf2 X}

def twist (G : Matrix N) (a : Form N) (j : Nat) :=
  inner N.points (chi a) (fun x => entry G x j)

theorem triple_capacity (G : Matrix N) (len : G.length = 125)
    (hf : ShortFree G) (hz : ∃ x, weight G x = 0) (sz : N.points.length = 16384) (a : Form N) :
    0 ≤ twist G a 3 ∧ twist G a 3 ≤ (N.points.length : Int)*41 := by
  have m := Int.natCast_nonneg N.points.length
  have pos (i) : 0 ≤ twist G a i := by
    unfold twist
    rw [sphere_transform real2]
    exact Int.mul_nonneg m (fiber_nonneg _ _ _)
  have qa : pairTest 2 G.length = true := by rw [len]; decide +kernel
  have e (x : X) : entry G x 1 * entry G x 2 =
      3 * entry G x 3 + 124 * entry G x 1 := by
    have w := weight_le G x
    rw [len] at w
    have t := (show ∀ i : Fin 126, fast 2 125 i.val 1 * fast 2 125 i.val 2 =
      3 * fast 2 125 i.val 3 + 124 * fast 2 125 i.val 1 by decide +kernel)
      ⟨weight G x,Nat.lt_succ_of_le w⟩
    simpa only [entry,fast_eq,len] using t
  have b := total_le (s := sphere G 1) (f := fun g => twist G (joint a g) 2)
    (g := fun _ => (N.points.length : Int)*1)
    (fun g _ => (second_capacity real2 G hf hz qa (joint a g)).2)
  have t : total (sphere G 1) (fun g => twist G (joint a g) 2) =
      3 * twist G a 3 + 124 * twist G a 1 := by
    have u := total_comm (sphere G 1) N.points
      (fun g x => chi (joint a g) x * entry G x 2)
    have r (x : X) : total (sphere G 1) (fun g => chi (joint a g) x * entry G x 2) =
        3 * (chi a x * entry G x 3) + 124 * (chi a x * entry G x 1) := by
      have v (g : Form N) : chi (joint a g) x = chi a x * chi g x :=
        real2.product (a.val x) (g.val x)
      have z : total (sphere G 1) (fun g => chi g x) = entry G x 1 := unshifted G x 1
      rw [right_mul]
      simp only [v,total_mul,z]
      rw [Int.mul_assoc,e,Int.mul_add,Int.mul_left_comm (chi a x) 3,
          Int.mul_left_comm (chi a x) 124]
    simpa only [r,total_add,total_mul,twist,inner] using u
  rw [t,total_const,sphere_len G 1 hz,len,sz] at b
  have k1 : kraw 2 125 0 1 = 125 :=
    (fast_eq 2 125 0 1).symm.trans (by decide)
  rw [k1] at b
  refine ⟨pos 3,?_⟩
  have lo := pos 1
  have rep : twist G a 3 = (16384 : Int) * fiber G 3 a := by
    unfold twist
    rw [sphere_transform real2]
    simp [sz]
  rw [rep, sz]
  have hlim : fiber G 3 a ≤ 41 := by
    rw [rep] at b
    omega
  have hpos : 0 ≤ (16384 : Int) := by decide
  exact Int.mul_le_mul_of_nonneg_left hlim hpos
end

def sign (q w : Nat) : Int :=
  if q = 2 then (if w%4 < 2 then 1 else -1) else if w%2 = 0 then 1 else -1

def signal (G : Matrix M) (x : X) := sign q (weight G x)

theorem signal_symm (G : Matrix M) (x y : X) :
    signal G (M.move x y 1) = signal G (M.move y x 1) := by
  unfold signal
  apply congrArg (sign q)
  induction G with
  | nil => rfl
  | cons f G ih =>
    rw [weight_cons,weight_cons,f.linear,f.linear,F.mulOne,F.mulOne,F.comm,ih]

theorem signal_unit (G : Matrix M) (x : X) : signal G x = 1 ∨ signal G x = -1 := by
  unfold signal sign
  split <;> split <;> simp

theorem real_product (h : RealSigns F) (g a : Form M) (x : X) :
    chi (joint g a) x = chi g x * chi a x := h.product (g.val x) (a.val x)

theorem sign4_step (a w : Nat) :
    sign 4 (a+w) = sign 4 a * sign 4 w := by
  unfold sign
  simp only [show (4 : Nat) ≠ 2 by decide, ite_false]
  split <;> split <;> split <;> omega

def scale4 {N : Messages gf4 X} (g : Form N) (t : Fin 4) : Form N where
  val := fun x => gf4.mul t (g.val x)
  linear := by
    intro x v a
    rw [g.linear,gf4.scale,gf4.scalars t a]

def conjugate4 (x : Fin 4) : Fin 4 := gf4.mul 2 (gf4.mul x x)

theorem polar4 {N : Messages gf4 X} (G : Matrix N) : ∃ p, Polar N (signal G) p := by
  induction G with
  | nil =>
    exact ⟨fun _ => origin N, signal_unit (M := N) [], fun _ _ => rfl, signal_symm (M := N) []⟩
  | cons g G ih =>
    obtain ⟨p,b⟩ := ih
    refine ⟨fun y => joint (scale4 g (conjugate4 (g.val y))) (p y),
      signal_unit (g::G),?_,signal_symm (g::G)⟩
    intro x y
    have e (z : X) : signal (g::G) z = sign 4 (nz (g.val z)) * signal G z := by
      unfold signal
      rw [weight_cons,sign4_step]
    have z : sign 4 (nz (gf4.plus (g.val x) (g.val y))) =
        sign 4 (nz (g.val x)) * sign 4 (nz (g.val y)) *
        chi (scale4 g (conjugate4 (g.val y))) x :=
      (show ∀ a b : Fin 4, sign 4 (nz (gf4.plus a b)) =
        sign 4 (nz a) * sign 4 (nz b) * psi (gf4.mul (conjugate4 b) a) by decide)
        (g.val x) (g.val y)
    rw [e,e,e,g.linear,gf4.mulOne,z,b.shift,real_product real4]
    ac_rfl

section
variable {N : Messages gf2 X}

def parity : Matrix N → Form N
  | [] => origin N
  | g::G => joint g (parity G)

theorem parity_val (G : Matrix N) (x : X) :
    (parity G).val x = Fin.ofNat 2 (weight G x) := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    change gf2.plus (g.val x) ((parity G).val x) = _
    rw [ih,weight_cons]
    have b : g.val x = Fin.ofNat 2 (nz (g.val x)) :=
      (show ∀ a : Fin 2, a = Fin.ofNat 2 (nz a) by decide) _
    have left := congrArg (fun a => gf2.plus a (Fin.ofNat 2 (weight G x))) b
    refine left.trans ?_
    apply Fin.ext
    exact (Nat.add_mod (nz (g.val x)) (weight G x) 2).symm

def cross (g : Form N) (G : Matrix N) (y : X) : Form N :=
  joint (if g.val y = 0 then origin N else parity G)
    (if (parity G).val y = 0 then origin N else g)

theorem cross_val (g : Form N) (G : Matrix N) (x y : X) :
    chi (cross g G y) x =
      psi (gf2.plus (gf2.mul (g.val y) (Fin.ofNat 2 (weight G x)))
        (gf2.mul (Fin.ofNat 2 (weight G y)) (g.val x))) := by
  rw [← parity_val,← parity_val]
  have h (a : Fin 2) (f : Form N) :
      (if a = 0 then origin N else f).val x = gf2.mul a (f.val x) := by
    by_cases e : a = 0
    · rw [ite_eq_left e,e,gf2.zeroMul] <;> rfl
    · rw [ite_eq_right e, (show ∀ a : Fin 2, a ≠ 0 → a = 1 by decide) _ e, gf2.mulOne]
  unfold chi cross joint
  simp only [h]

def bit (a b : Fin 2) := if a = 0 then (1 : Int) else psi b

theorem sign2_step (a : Fin 2) (w : Nat) :
    sign 2 (nz a + w) = sign 2 w * bit a (Fin.ofNat 2 w) := by
  have t : Fin.ofNat 2 w = 0 ↔ w%2 = 0 := by
    constructor
    · intro e; exact congrArg Fin.val e
    · intro e; exact Fin.ext e
  have u : Fin.ofNat 2 w = 1 ↔ w%2 = 1 := by
    constructor
    · intro e; exact congrArg Fin.val e
    · intro e; exact Fin.ext e
  rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) a with he | he
  · rw [he]; simp [nz,bit]
  · rw [he,show nz (1 : Fin 2) = 1 by decide]
    have c : bit 1 (Fin.ofNat 2 w) = if w%2 = 0 then 1 else -1 := by
      split
      · rename_i e; rw [t.mpr e] <;> rfl
      · rw [u.mpr (by omega)] <;> rfl
    rw [c]
    simp only [sign, eq_self, ite_true]
    split <;> split <;> split <;> omega

theorem polar2 (G : Matrix N) : ∃ p, Polar N (signal G) p := by
  induction G with
  | nil => exact ⟨fun _ => origin N, signal_unit (M := N) [], fun _ _ => rfl, signal_symm (M := N) []⟩
  | cons g G ih =>
    obtain ⟨p,b⟩ := ih
    refine ⟨fun y => joint (p y) (cross g G y),signal_unit (g::G),?_,signal_symm (g::G)⟩
    intro x y
    have e (z : X) : signal (g::G) z = signal G z * bit (g.val z) ((parity G).val z) := by
      unfold signal
      rw [parity_val,weight_cons,sign2_step]
    have t : ∀ a b c d : Fin 2,
        bit (gf2.plus a b) (gf2.plus c d) =
        bit a c * bit b d * psi (gf2.plus (gf2.mul b c) (gf2.mul d a)) := by decide
    rw [e,e,e,g.linear,(parity G).linear,gf2.mulOne,gf2.mulOne,b.shift,
      real_product real2,cross_val,← parity_val,← parity_val,t]
    ac_rfl

theorem third_sign (w : Nat) :
    sign 2 w * psi (Fin.ofNat 2 w) =
      if w%4 = 0 ∨ w%4 = 3 then 1 else -1 := by
  have t : psi (Fin.ofNat 2 w) = if w%2 = 0 then 1 else -1 := by
    split
    · rw [show Fin.ofNat 2 w = 0 by apply Fin.ext; exact (by omega : w%2 = 0)] <;> rfl
    · rw [show Fin.ofNat 2 w = 1 by apply Fin.ext; exact (by omega : w%2 = 1)] <;> rfl
  rw [t]
  simp only [sign, eq_self, ite_true]
  split <;> split <;> split <;> omega
end
end Walsh


/-! ## Sorted supports, Sidon sets and parity checks in characteristic two

A syndrome is a packed vector. The relation H i x says that a nonzero
symbol in position i can contribute x. The support is an increasing
sequence of positions, with one nonzero symbol at each position.
-/
namespace Parity

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def Supported (n : Nat) (H : Nat → Nat → Prop) : Nat → List Nat → Prop
  | _, [] => True
  | lo, x :: xs => ∃ i, lo ≤ i ∧ i < n ∧ H i x ∧ Supported n H (i+1) xs

def syndrome : List Nat → Nat
  | [] => 0
  | x :: xs => x ^^^ syndrome xs

def Distance (n : Nat) (H : Nat → Nat → Prop) (d : Nat) : Prop :=
  ∀ xs, Supported n H 0 xs → syndrome xs = 0 → xs.length ≠ 0 → d ≤ xs.length

def Separated (n : Nat) (H : Nat → Nat → Prop) : Prop :=
  (∀ i x, i < n → H i x → x ≠ 0) ∧
  (∀ i j x y, i < j → j < n → H i x → H j y → x ≠ y) ∧
  (∀ i j k x y z, i < j → j < k → k < n → H i x → H j y → H k z →
    x ^^^ y ≠ z) ∧
  (∀ i j k l x y z w, i < j → j < k → k < l → l < n →
    H i x → H j y → H k z → H l w → x ^^^ y ≠ z ^^^ w)

theorem xorZero (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (fun z : Nat => z ^^^ b) h
    change (a ^^^ b) ^^^ b = 0 ^^^ b at e
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at e
    exact e
  · intro h
    rw [h, Nat.xor_self]

theorem sortedPairDistance {n : Nat} {H : Nat → Nat → Prop}
    (sep : Separated n H) : Distance n H 5 := by
  obtain ⟨one, two, three, four⟩ := sep
  intro xs hs hz hp
  cases xs with
  | nil => exact False.elim (hp rfl)
  | cons x xs =>
    rw [Supported] at hs
    obtain ⟨i, _, hi, hx, hs₁⟩ := hs
    cases xs with
    | nil =>
      rw [syndrome, syndrome, Nat.xor_zero] at hz
      exact False.elim (one i x hi hx hz)
    | cons y xs =>
      rw [Supported] at hs₁
      obtain ⟨j, hij, hj, hy, hs₂⟩ := hs₁
      cases xs with
      | nil =>
        simp only [syndrome, Nat.xor_zero] at hz
        exact False.elim (two i j x y hij hj hx hy ((xorZero x y).mp hz))
      | cons z xs =>
        rw [Supported] at hs₂
        obtain ⟨k, hjk, hk, hZ, hs₃⟩ := hs₂
        cases xs with
        | nil =>
          simp only [syndrome, Nat.xor_zero] at hz
          rw [← Nat.xor_assoc, xorZero] at hz
          exact False.elim (three i j k x y z hij hjk hk hx hy hZ hz)
        | cons w xs =>
          rw [Supported] at hs₃
          obtain ⟨l, hkl, hl, hw, _⟩ := hs₃
          cases xs with
          | nil =>
            simp only [syndrome, Nat.xor_zero] at hz
            rw [← Nat.xor_assoc, xorZero] at hz
            exact False.elim (four i j k l x y z w hij hjk hkl hl hx hy hZ hw hz)
          | cons v vs =>
            simp only [List.length_cons]
            omega

def binary (h : Nat → Nat) (i x : Nat) : Prop := x = h i

/-- The last symbol is the parity bit. Both its value and its weight are b. -/
def ExtendedDistance (n : Nat) (h : Nat → Nat) (d : Nat) : Prop :=
  ∀ xs, Supported n (binary h) 0 xs → syndrome xs = 0 →
    ∀ b : Nat, b ≤ 1 → (xs.length + b) % 2 = 0 →
      xs.length + b ≠ 0 → d ≤ xs.length + b

theorem parityExtension {n : Nat} {h : Nat → Nat} :
    Distance n (binary h) 5 ↔ ExtendedDistance n h 6 := by
  constructor
  · intro h5 xs hs hz b hb even nz
    have hp : xs.length ≠ 0 := by omega
    have t := h5 xs hs hz hp
    omega
  · intro h6 xs hs hz hp
    have t := h6 xs hs hz (xs.length % 2) (by omega) (by omega) (by omega)
    omega

/-- A family of distinct binary points with no four distinct points summing to zero. -/
def Sidon (n : Nat) (h : Nat → Nat) : Prop :=
  (∀ i j, i < j → j < n → h i ≠ h j) ∧
  (∀ i j k l, i < j → j < k → k < l → l < n → h i ^^^ h j ≠ h k ^^^ h l)

def pointed (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => h i

theorem xorMove (a b c : Nat) : a ^^^ b = c ↔ a = b ^^^ c := by
  constructor
  · intro e
    rw [← e, Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · intro e
    rw [e, Nat.xor_comm b c, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem sidonPointed (n : Nat) (h : Nat → Nat) :
    Sidon (n+1) (pointed h) ↔ Distance n (binary h) 5 := by
  constructor
  · rintro ⟨inj, quad⟩
    apply sortedPairDistance
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i x hi hx
      change x = h i at hx
      rw [hx]
      exact Ne.symm (inj 0 (i+1) (by omega) (by omega))
    · intro i j x y hij hj hx hy
      change x = h i at hx
      change y = h j at hy
      rw [hx, hy]
      exact inj (i+1) (j+1) (by omega) (by omega)
    · intro i j k x y z hij hjk hk hx hy hz
      change x = h i at hx
      change y = h j at hy
      change z = h k at hz
      rw [hx, hy, hz]
      intro e
      have no := quad 0 (i+1) (j+1) (k+1) (by omega) (by omega) (by omega) (by omega)
      change 0 ^^^ h i ≠ h j ^^^ h k at no
      rw [Nat.zero_xor] at no
      exact no ((xorMove _ _ _).mp e)
    · intro i j k l x y z w hij hjk hkl hl hx hy hz hw
      change x = h i at hx
      change y = h j at hy
      change z = h k at hz
      change w = h l at hw
      rw [hx, hy, hz, hw]
      exact quad (i+1) (j+1) (k+1) (l+1) (by omega) (by omega) (by omega) (by omega)
  · intro h5
    constructor
    · intro i j hij hj he
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          change 0 = h j at he
          have t := h5 [h j] ⟨j, by omega, by omega, rfl, True.intro⟩
            (by simp only [syndrome, Nat.xor_zero]; exact he.symm) (by change 1 ≠ 0; decide)
          exact (by decide : ¬ 5 ≤ 1) t
        | succ i =>
          change h i = h j at he
          have t := h5 [h i, h j] ⟨i, by omega, by omega, rfl, j, by omega, by omega,
            rfl, True.intro⟩ (by simp only [syndrome, Nat.xor_zero]; exact (xorZero _ _).mpr he)
            (by change 2 ≠ 0; decide)
          exact (by decide : ¬ 5 ≤ 2) t
    · intro i j k l hij hjk hkl hl he
      cases l with
      | zero => omega
      | succ l =>
        cases k with
        | zero => omega
        | succ k =>
          cases j with
          | zero => omega
          | succ j =>
            cases i with
            | zero =>
              change 0 ^^^ h j = h k ^^^ h l at he
              rw [Nat.zero_xor] at he
              have t := h5 [h j, h k, h l]
                ⟨j, by omega, by omega, rfl, k, by omega, by omega, rfl,
                 l, by omega, by omega, rfl, True.intro⟩
                (by simp only [syndrome, Nat.xor_zero]; exact (xorZero _ _).mpr he)
                (by change 3 ≠ 0; decide)
              exact (by decide : ¬ 5 ≤ 3) t
            | succ i =>
              change h i ^^^ h j = h k ^^^ h l at he
              have t := h5 [h i, h j, h k, h l]
                ⟨i, by omega, by omega, rfl, j, by omega, by omega, rfl,
                 k, by omega, by omega, rfl, l, by omega, by omega, rfl, True.intro⟩
                (by
                  simp only [syndrome, Nat.xor_zero]
                  rw [← Nat.xor_assoc]
                  exact (xorZero _ _).mpr he)
                (by change 4 ≠ 0; decide)
              exact (by decide : ¬ 5 ≤ 4) t

theorem xorTranslate (a b t : Nat) :
    (a ^^^ t) ^^^ (b ^^^ t) = a ^^^ b := by
  rw [Nat.xor_comm b t, Nat.xor_assoc, ← Nat.xor_assoc t t b, Nat.xor_self, Nat.zero_xor]

theorem sidonTranslate {n : Nat} {h : Nat → Nat} (s : Sidon n h) (t : Nat) :
    Sidon n (fun i => h i ^^^ t) := by
  constructor
  · intro i j hij hj he
    exact s.1 i j hij hj ((xorZero _ _).mp (by
      rw [← xorTranslate (h i) (h j) t]
      exact (xorZero _ _).mpr he))
  · intro i j k l hij hjk hkl hl
    change (h i ^^^ t) ^^^ (h j ^^^ t) ≠ (h k ^^^ t) ^^^ (h l ^^^ t)
    rw [xorTranslate, xorTranslate]
    exact s.2 i j k l hij hjk hkl hl

theorem sidonDistance (n : Nat) (h : Nat → Nat) :
    Sidon (n+1) h ↔ Distance n (binary (fun i => h (i+1) ^^^ h 0)) 5 := by
  rw [← sidonPointed]
  have e : pointed (fun i => h (i+1) ^^^ h 0) = (fun i => h i ^^^ h 0) := by
    funext i
    cases i with
    | zero => exact (Nat.xor_self (h 0)).symm
    | succ i => rfl
  rw [e]
  constructor
  · exact fun s => sidonTranslate s (h 0)
  · intro s
    have u := sidonTranslate s (h 0)
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at u
    exact u

/-- Passing from a parity-check exclusion to a cardinality bound requires
only a restriction to the first n+1 distinct points and a translation. -/
theorem sidon_cap {n m bits : Nat} {g : Nat → Nat}
    (ban : ∀ h : Nat → Nat, (∀ i, i < n → h i < 2^bits) → ¬ Distance n (binary h) 5)
    (width : ∀ i, i < m → g i < 2^bits) (s : Sidon m g) : m ≤ n := by
  by_cases h : m ≤ n
  · exact h
  · have small : Sidon (n+1) g :=
      ⟨fun i j ij jn => s.1 i j ij (by omega),
       fun i j k l ij jk kl ln => s.2 i j k l ij jk kl (by omega)⟩
    have w : ∀ i, i < n → g (i+1) ^^^ g 0 < 2^bits := by
      intro i hi
      exact Nat.xor_lt_two_pow (width (i+1) (by omega)) (width 0 (by omega))
    exact False.elim (ban (fun i => g (i+1) ^^^ g 0) w ((sidonDistance n g).mp small))

theorem sidonExtended (n : Nat) (h : Nat → Nat) :
    Sidon (n+1) h ↔ ExtendedDistance n (fun i => h (i+1) ^^^ h 0) 6 :=
  (sidonDistance n h).trans parityExtension

/-! A bit set gives a sorted table indexed by syndrome. Pair sums are
grouped by their larger position. Disjointness across different rows
suffices because the two pairs in a sorted quadruple have distinct
larger positions. A row includes its singleton, and the initial
table contains zero. Over GF(4) quotient by the three scalar multiples.
-/
def mask (i : Nat) : Nat := (1 <<< (i / 2)) <<< (i - i / 2)

theorem mask_hit (i : Nat) : (mask i).testBit i = true := by
  rw [mask, ← Nat.shiftLeft_add, show i / 2 + (i - i / 2) = i from by omega,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self]

def collect (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i s => s ||| f i) n

theorem collect_hit {f : Nat → Nat} {n i x : Nat} (hi : i < n)
    (h : (f i).testBit x = true) : (collect f n).testBit x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (collect f n ||| f n).testBit x = true
    rw [Nat.testBit_or]
    by_cases e : i = n
    · subst i
      rw [h, Bool.or_true]
    · rw [ih (by omega), Bool.true_or]

def every (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && f i) n

theorem every_hit {f : Nat → Bool} {n i : Nat} (h : every f n = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (every f n && f n) = true at h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = n
    · exact e.symm ▸ b
    · exact ih a (by omega)

def Cycle (r : Nat → Nat) (x : Nat) : Prop := r (r (r x)) = x
def Additive (r : Nat → Nat) : Prop := ∀ x y, r (x ^^^ y) = r x ^^^ r y
def Orbit (r : Nat → Nat) (a x : Nat) : Prop := x = a ∨ x = r a ∨ x = r (r a)
def representative (r : Nat → Nat) (x : Nat) : Nat := min x (min (r x) (r (r x)))

theorem cycle_step {r : Nat → Nat} {x : Nat} (h : Cycle r x) : Cycle r (r x) :=
  congrArg r h

theorem cycle_orbit {r : Nat → Nat} {a x : Nat} (h : Cycle r a) (o : Orbit r a x) :
    Cycle r x := by
  rcases o with rfl | rfl | rfl
  · exact h
  · exact cycle_step h
  · exact cycle_step (cycle_step h)

theorem orbit_step {r : Nat → Nat} {a x : Nat} (h : Cycle r a) (o : Orbit r a x) :
    Orbit r a (r x) := by
  rcases o with rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl h

theorem cycle_pair {r : Nat → Nat} (hr : Additive r) {x y : Nat}
    (hx : Cycle r x) (hy : Cycle r y) : Cycle r (x ^^^ y) := by
  unfold Additive at hr
  unfold Cycle at hx hy ⊢
  rw [hr, hr, hr, hx, hy]

theorem rep_step {r : Nat → Nat} {x : Nat} (h : Cycle r x) :
    representative r (r x) = representative r x := by
  unfold Cycle at h
  unfold representative
  rw [h, ← Nat.min_assoc, Nat.min_comm _ x]

theorem rep_orbit {r : Nat → Nat} {a x : Nat} (ha : Cycle r a) (hx : Orbit r a x) :
    representative r x = representative r a := by
  rcases hx with rfl | rfl | rfl
  · rfl
  · exact rep_step ha
  · exact (rep_step (cycle_step ha)).trans (rep_step ha)

theorem normalize_pair {r : Nat → Nat} (hr : Additive r) {a b x y : Nat}
    (ha : Cycle r a) (hb : Cycle r b) (hx : Orbit r a x) (hy : Orbit r b y) :
    ∃ t, Orbit r a t ∧ representative r (x ^^^ y) = representative r (t ^^^ b) := by
  have c := cycle_pair hr (cycle_orbit ha hx) (cycle_orbit hb hy)
  unfold Additive at hr
  unfold Cycle at hb
  rcases hy with rfl | rfl | rfl
  · exact ⟨x, hx, rfl⟩
  · refine ⟨r (r x), orbit_step ha (orbit_step ha hx), ?_⟩
    have e := (rep_step (cycle_step c)).trans (rep_step c)
    rw [hr, hr, hb] at e
    exact e.symm
  · refine ⟨r x, orbit_step ha hx, ?_⟩
    have e := rep_step c
    rw [hr, hb] at e
    exact e.symm

def entries (r : Nat → Nat) (a b : Nat) : Nat :=
  mask (representative r (a ^^^ b)) |||
  (mask (representative r (r a ^^^ b)) ||| mask (representative r (r (r a) ^^^ b)))

def rowMask (r h : Nat → Nat) (j : Nat) : Nat :=
  mask (representative r (h j)) ||| collect (fun i => entries r (h i) (h j)) j

def earlier (r h : Nat → Nat) (j : Nat) : Nat := mask 0 ||| collect (rowMask r h) j

def testRow (r h : Nat → Nat) (j : Nat) : Bool :=
  (r (r (r (h j))) == h j) && ((rowMask r h j &&& earlier r h j) == 0)

theorem single_hit {r h : Nat → Nat} {i x : Nat}
    (ci : Cycle r (h i)) (hx : Orbit r (h i) x) :
    (rowMask r h i).testBit (representative r x) = true := by
  rw [rowMask, Nat.testBit_or, rep_orbit ci hx, mask_hit, Bool.true_or]

theorem pair_hit {r h : Nat → Nat} (hr : Additive r) {i j x y : Nat} (hij : i < j)
    (ci : Cycle r (h i)) (cj : Cycle r (h j)) (hx : Orbit r (h i) x)
    (hy : Orbit r (h j) y) :
    (rowMask r h j).testBit (representative r (x ^^^ y)) = true := by
  obtain ⟨t, ht, e⟩ := normalize_pair hr ci cj hx hy
  rw [rowMask, Nat.testBit_or, e]
  suffices s : (collect (fun u => entries r (h u) (h j)) j).testBit
      (representative r (t ^^^ h j)) = true by rw [s, Bool.or_true]
  apply collect_hit hij
  change (entries r (h i) (h j)).testBit (representative r (t ^^^ h j)) = true
  rcases ht with rfl | rfl | rfl <;> simp only [entries, Nat.testBit_or, mask_hit,
    Bool.or_true, Bool.true_or]

theorem disjoint_hit {a b x : Nat} (zero : a &&& b = 0)
    (hx : a.testBit x = true) (hy : b.testBit x = true) : False := by
  have e := congrArg (fun t : Nat => t.testBit x) zero
  change (a &&& b).testBit x = (0 : Nat).testBit x at e
  rw [Nat.testBit_and, hx, hy, Nat.zero_testBit] at e
  cases e

theorem row_separation {n : Nat} {r h : Nat → Nat}
    (ok : every (testRow r h) n = true) {i j x : Nat} (hij : i < j) (hj : j < n)
    (hx : (rowMask r h i).testBit x = true) (hy : (rowMask r h j).testBit x = true) :
    False := by
  have he := every_hit ok hj
  simp only [testRow, Bool.and_eq_true_iff, Nat.beq_eq_true_eq] at he
  apply disjoint_hit he.2 hy
  rw [earlier, Nat.testBit_or, collect_hit hij hx, Bool.or_true]

theorem sortedCheck_sound {n : Nat} {r h : Nat → Nat} (hr : Additive r)
    (ok : every (testRow r h) n = true) : Distance n (fun i => Orbit r (h i)) 5 := by
  have chk : ∀ i, i < n → Cycle r (h i) ∧ rowMask r h i &&& earlier r h i = 0 := by
    intro i hi
    have he := every_hit ok hi
    simp only [testRow, Bool.and_eq_true_iff, Nat.beq_eq_true_eq] at he
    exact he
  apply sortedPairDistance
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hi hx he
    have hit := single_hit (h := h) (chk i hi).1 hx
    rw [he] at hit
    apply disjoint_hit (chk i hi).2 hit
    have ez : representative r 0 = 0 := by simp [representative]
    rw [ez, earlier, Nat.testBit_or, mask_hit, Bool.true_or]
  · intro i j x y hij hj hx hy he
    have hit := single_hit (h := h) (chk i (by omega)).1 hx
    rw [he] at hit
    exact row_separation ok hij hj hit (single_hit (h := h) (chk j hj).1 hy)
  · intro i j k x y z hij hjk hk hx hy hz he
    have hit := pair_hit (h := h) hr hij (chk i (by omega)).1 (chk j (by omega)).1 hx hy
    rw [he] at hit
    exact row_separation ok hjk hk hit (single_hit (h := h) (chk k hk).1 hz)
  · intro i j k l x y z w hij hjk hkl hl hx hy hz hw he
    have hit := pair_hit (h := h) hr hij (chk i (by omega)).1 (chk j (by omega)).1 hx hy
    rw [he] at hit
    exact row_separation ok (by omega : j < l) hl hit
      (pair_hit (h := h) hr hkl (chk k (by omega)).1 (chk l hl).1 hz hw)

/-- The image of the first m columns under arbitrary symbol choices. -/
inductive Image (H : Nat → Nat → Prop) : Nat → Nat → Prop where
  | zero : Image H 0 0
  | step {i x y : Nat} : Image H i x → (y = 0 ∨ H i y) → Image H (i+1) (x ^^^ y)

theorem xor_split (x m : Nat) :
    x % 2^m ^^^ (2^m * (x / 2^m)) = x := by
  have pos := Nat.two_pow_pos m
  have small := Nat.mod_lt x pos
  have e := Nat.mod_add_div (x % 2^m ^^^ (2^m * (x / 2^m))) (2^m)
  rw [Nat.xor_mod_two_pow, Nat.mod_mod, Nat.mul_mod_right, Nat.xor_zero,
      Nat.xor_div_two_pow, Nat.div_eq_of_lt small, Nat.mul_div_cancel_left _ pos,
      Nat.zero_xor, Nat.mod_add_div] at e
  exact e.symm

theorem identity_spans {q b m : Nat} {H : Nat → Nat → Prop}
    (hq : q = 2^b) (piv : ∀ i : Fin m, ∀ a : Fin q, a.val ≠ 0 → H i.val (q^i.val * a.val)) :
    ∀ x, x < q^m → Image H m x := by
  induction m with
  | zero =>
    intro x hx
    rw [Nat.pow_zero] at hx
    have he : x = 0 := by omega
    rw [he]
    exact Image.zero
  | succ m ih =>
    intro x hx
    have pos : 0 < q^m := by rw [hq, ← Nat.pow_mul]; exact Nat.two_pow_pos _
    have hi : x / q^m < q := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [Nat.mul_comm q, ← Nat.pow_succ]
      exact hx
    have lo : Image H m (x % q^m) :=
      ih (fun i => piv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) _ (Nat.mod_lt x pos)
    have sym : q^m * (x / q^m) = 0 ∨ H m (q^m * (x / q^m)) := by
      by_cases hz : x / q^m = 0
      · exact Or.inl (by rw [hz, Nat.mul_zero])
      · exact Or.inr (piv ⟨m, by omega⟩ ⟨_, hi⟩ hz)
    have e : x % q^m ^^^ (q^m * (x / q^m)) = x := by
      rw [hq, ← Nat.pow_mul]
      exact xor_split _ _
    have got := Image.step lo sym
    rw [e] at got
    exact got

def Matrix (q n k d : Nat) (H : Nat → Nat → Prop) : Prop :=
  k ≤ n ∧
  (∀ i x, i < n → H i x → x < q^(n-k)) ∧
  (∀ x, x < q^(n-k) → Image H (n-k) x) ∧
  Distance n H d

theorem matrix_sound {q b n k : Nat} {r h : Nat → Nat}
    (hq : q = 2^b) (hk : k ≤ n) (hr : Additive r)
    (bounds : ∀ i : Fin n, h i.val < q^(n-k) ∧ r (h i.val) < q^(n-k) ∧
      r (r (h i.val)) < q^(n-k))
    (piv : ∀ i : Fin (n-k), ∀ a : Fin q, a.val ≠ 0 → Orbit r (h i.val) (q^i.val * a.val))
    (ok : every (testRow r h) n = true) : Matrix q n k 5 (fun i => Orbit r (h i)) := by
  refine ⟨hk, ?_, identity_spans (H := fun i => Orbit r (h i)) hq piv, sortedCheck_sound hr ok⟩
  intro i x hi hx
  obtain ⟨a, b₁, c⟩ := bounds ⟨i, hi⟩
  rcases hx with rfl | rfl | rfl
  · exact a
  · exact b₁
  · exact c

/-- Packed columns in little-endian order, width bits per column. -/
def column (width data i : Nat) : Nat := (data >>> (width*i)) % (2^width)

/-- Multiplication by X, for up to nine GF(4) digits with X² = X+1. -/
def mulW (x : Nat) : Nat :=
  ((x >>> 1) &&& 0x15555) ^^^
    (((x &&& 0x15555) ^^^ ((x >>> 1) &&& 0x15555)) <<< 1)

theorem mulW_additive : Additive mulW := by
  intro x y
  simp only [mulW, Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right,
    Nat.shiftLeft_xor_distrib]
  ac_rfl

theorem binary_orbit (h : Nat → Nat) : binary h = (fun i => Orbit id (h i)) := by
  funext i x
  apply propext
  simp [binary, Orbit]

end Parity


end CodingDualKernel
