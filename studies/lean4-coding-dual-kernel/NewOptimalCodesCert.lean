import Init

/- Optimal-dimension certificates for ten linear codes. -/

namespace OptimalCodeCerts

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

end OptimalCodeCerts

/-! ## Sorted supports, Sidon sets and parity checks in characteristic two

A syndrome is a packed vector. The relation H i x says that a nonzero
symbol in position i can contribute x. The support is an increasing
sequence of positions, with one nonzero symbol at each position.
-/
namespace OptimalCodeCerts.Parity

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

end OptimalCodeCerts.Parity

namespace OptimalCodeCerts.D44

/- Dual rows list p, phase coefficient, orders one through four,
   signed shifts of orders two and three, and fixed mass. -/
def binBase : List Int := [3633, -220, 0, 113, 0, 3, 0, 0, 59907456]
def binShift : List Int := [4645, -223, 0, 168, 0, 4, -15, 1, 81012736]
def quat59Base : List Int := [4777, -372, 116, 121, 4, 2, 0, 0, 79129600]
def quat59Shift : List Int := [2378, -27, 56, 50, 2, 1, 9, 0, 39541496]
def quat119Base : List Int := [10135, 526, 118, 108, 2, 1, 0, 0, 664864256]
def quat119Shift : List Int := [9882, 275, 118, 120, 2, 1, 12, 0, 666380288]

/- At length eight, orders zero through seven followed by H(0). -/
def lp8 : List Int := [120, 70, 36, 15, 4, 0, 0, 1, 275000]

/- The split terms have orders (0,1), (0,2), (0,3), (2,0), (2,1), (3,0).
   The last two values give the central contribution and a coset bound. -/
def split4 : List Int := [767, 102, 12, 48, 5, 2, 12712560, -12432]
def split5 : List Int := [75, 10, 1, 10, 1, 1, 2371140, -860]

/- For each off-support weight t, the offset c and a superadditive
   majorant of P(d - t + z, t) - c indexed by the excess z. -/
def env4 : List (Nat × Int × List Int) := [
  (15, -4042, [0, 1044, 3448]),
  (16, -6606, [0, -204, 760, 2764, 5680, 9380, 13736]),
  (18, -5222, [0, -1164, -1544, -1268, -464, 740, 2216, 1052, 672, 6996, 8280, 9196, 9616, 9412, 8456]),
  (19, -4474, [0, -876, -1160, -980, -464, 260, 1064, 188, -96, 2676, 2520, 1804, 2128, 2212, 2936, 3740, 3584, 2868, 5352]),
  (20, -5822, [0, -76, 248, 844, 1584, 2340, 2984, 2908, 3232, 3924, 4680, 5324, 5968, 5892, 6264, 7020, 7664, 8308, 8952, 8876, 9360, 10004, 10648]),
  (21, -5762, [0, -3868, -2424, -900, 576, 1876, 2872, -324, 1152, 2756, 3752, 4748, 5744, 3332, 4632, 5628, 6624, 7620, 8616, 6508, 7504, 8500, 9496, 10492, 11488, 9380, 10376]),
  (22, -7814, [0, -10332, -7256, -4292, -1568, 788, 2648, -5860, -3136, 3972, 2568, 3436, 5296, 2404, 4760, 6620, 5216, 6084, 7944, 6540, 7408, 9268, 7864, 8732, 10592, 9188, 10056, 11916, 10512, 11380, 13240]),
  (23, -19866, [0, -13180, -7960, -3044, 1440, 5364, 8600, -1604, 2880, 12900, 12104, 13964, 17200, 14340, 18264, 21500, 20704, 22564, 25800, 25004, 26864, 30100, 29304, 31164, 34400, 33604, 35464, 38700, 37904, 39764, 43000, 42204, 44064, 47300, 46504])]

def env5 : List (Nat × Int × List Int) := [
  (9, -509, [0, 760]),
  (10, -1304, [0, 235, 920, 1930, 3140, 4425, 5660]),
  (11, -1324, [0, -165, 120, 730, 1540, 2425, 3260, 3095, 3380, 4215, 4850, 5685]),
  (12, -944, [0, -440, -430, -95, 440, 1050, 1610, 1170, 1180, 1740, 2100, 2660, 3220, 2780, 2790, 3350, 3710]),
  (13, -539, [0, -590, -730, -545, -160, 300, 710, 120, -20, 390, 600, 1010, 1420, 830, 690, 1100, 1310, 1720, 2130, 1540, 1400, 1810]),
  (14, -484, [0, -615, -780, -620, -260, 175, 560, -55, -220, 165, 350, 735, 1120, 505, 340, 725, 910, 1295, 1680, 1065, 900, 1285, 1470, 1855, 2240, 1625, 1460]),
  (15, -604, [0, -1065, -1130, -870, -410, 125, 610, -455, -520, 515, 250, 735, 1220, 155, 640, 1125, 860, 1345, 1830, 765, 1250, 1735, 1470, 1955, 2440, 1375, 1860, 2345, 2080, 2565, 3050, 1985])]

end OptimalCodeCerts.D44

namespace OptimalCodeCerts.D44

set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

/-! ### The six dual rows

Here a is half the binary rank rounded down or the full Hermitian rank.
The sign of the binary second moment has been absorbed into its feature.
The coefficients multiplying the two bounded features must be nonnegative.
-/

def atI (v : List Int) (i : Nat) : Int := v.getD i 0

def phase (q j : Nat) : Int :=
  if q = 2 then (if j % 4 < 2 then -1 else 1)
  else if j % 2 = 0 then 1 else -1

def feat2 (q n j : Nat) : Int :=
  (if q = 2 then -phase q j else phase q j) * fast q n j 2

def feat3 (q n j : Nat) : Int :=
  if q = 2 then (if j % 4 = 0 ∨ j % 4 = 3 then 1 else -1) * fast q n j 3
  else 0

def coeff2 (q : Nat) (v : List Int) : Int :=
  if q = 2 then -atI v 6 else atI v 6

def ray (q n : Nat) (v : List Int) (j : Nat) : Int :=
  atI v 0 + atI v 1 * phase q j +
  atI v 2 * fast q n j 1 + atI v 3 * fast q n j 2 +
  atI v 4 * fast q n j 3 + atI v 5 * fast q n j 4 +
  coeff2 q v * feat2 q n j + atI v 7 * feat3 q n j

def anchors (q n : Nat) : List Nat := if q = 2 then [0,n] else [0]
def maxIndex (q h : Nat) : Nat := if q = 2 then (h - 1) / 2 else h
def signs (q a : Nat) : List Int :=
  if q = 2 then [-1,0,1] else if a % 2 = 0 then [1] else [-1]

def amp (q h a : Nat) : Int := Int.ofNat (q^h / 2^a)
def room (q a : Nat) : Int :=
  Int.ofNat (if q = 2 then (2^(2*a) + 2^a) / 2
             else if a = 0 then 0 else (4^a + 2^a) / 2)
def cap2 (q h a : Nat) : Int := amp q h a * room q a
def cap3 (q h a : Nat) : Int := if q = 2 then 41 * cap2 q h a else 0

/-- The numerical hypotheses on a multiset of dual weights after fixing
a rank and sign. The two capacity hypotheses are separate from the four
ordinary MacWilliams equations. -/
structure Branch (q n h a : Nat) (s : Int) (rest : List Nat) : Prop where
  indexBound : a ≤ maxIndex q h
  signAllowed : s ∈ signs q a
  support : ∀ j ∈ rest, j ≤ n
  size : (anchors q n ++ rest).length = q^h
  bias : total (anchors q n ++ rest) (phase q) = s * amp q h a
  ordinary : ∀ i, 1 ≤ i → i ≤ 4 →
    total (anchors q n ++ rest) (fun j => fast q n j i) = 0
  second : total (anchors q n ++ rest) (feat2 q n) ≤ cap2 q h a
  third : total (anchors q n ++ rest) (feat3 q n) ≤ cap3 q h a

def DualProfile (q n h : Nat) : Prop :=
  ∃ a s rest, Branch q n h a s rest

def cost (q h a : Nat) (s : Int) (v : List Int) : Int :=
  Int.ofNat (q^h) * atI v 0 + atI v 1 * (s * amp q h a) +
  coeff2 q v * cap2 q h a + atI v 7 * cap3 q h a

def rayTest (q n : Nat) (v : List Int) : Bool :=
  decide (0 ≤ coeff2 q v ∧ 0 ≤ atI v 7 ∧
    total (anchors q n) (ray q n v) = atI v 8 ∧
    (List.range (n+1)).all (fun j => decide (0 ≤ ray q n v j)) = true)

theorem ray_sound {q n h a : Nat} {s : Int} {rest : List Nat}
    (b : Branch q n h a s rest) (v : List Int) (test : rayTest q n v = true) :
    atI v 8 ≤ cost q h a s v := by
  unfold rayTest at test
  obtain ⟨c2, c3, fixed, pos⟩ := of_decide_eq_true test
  have lower : 0 ≤ total rest (ray q n v) := by
    apply total_nonneg
    intro j hj
    have hjn := b.support j hj
    exact of_decide_eq_true
      (List.all_eq_true.mp pos j (List.mem_range.mpr (by omega)))
  calc
    atI v 8 ≤ total (anchors q n ++ rest) (ray q n v) := by
      rw [total_append, fixed]
      omega
    _ ≤ cost q h a s v := by
      unfold ray cost
      simp only [total_add, total_mul, total_const, b.size, b.bias,
        b.ordinary 1 (by decide) (by decide), b.ordinary 2 (by decide) (by decide),
        b.ordinary 3 (by decide) (by decide), b.ordinary 4 (by decide) (by decide),
        Int.mul_zero, Int.add_zero]
      exact Int.add_le_add
        (Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_left b.second c2))
        (Int.mul_le_mul_of_nonneg_left b.third c3)

def coverTest (q h : Nat) (v w : List Int) : Bool :=
  (List.range (maxIndex q h + 1)).all fun a =>
    (signs q a).all fun s =>
      decide (cost q h a s v < atI v 8 ∨ cost q h a s w < atI w 8)

theorem rank_exclusion {q n h : Nat} (v w : List Int)
    (hv : rayTest q n v = true) (hw : rayTest q n w = true)
    (hc : coverTest q h v w = true) : ¬ DualProfile q n h := by
  rintro ⟨a, s, rest, b⟩
  have ra := ray_sound b v hv
  have rb := ray_sound b w hw
  unfold coverTest at hc
  have ha := List.all_eq_true.mp hc a
    (List.mem_range.mpr (Nat.lt_succ_of_le b.indexBound))
  have hs := of_decide_eq_true (List.all_eq_true.mp ha s b.signAllowed)
  rcases hs with h1 | h2
  · exact Int.not_lt_of_ge ra h1
  · exact Int.not_lt_of_ge rb h2

theorem binary_125 : ¬ DualProfile 2 125 14 := by
  apply rank_exclusion binBase binShift <;> decide +kernel

theorem quaternary_59 : ¬ DualProfile 4 59 7 := by
  apply rank_exclusion quat59Base quat59Shift <;> decide +kernel

theorem quaternary_119 : ¬ DualProfile 4 119 8 := by
  apply rank_exclusion quat119Base quat119Shift <;> decide +kernel

/-! ### Superadditive certificates for the split cubics

A coset is encoded by its common off-support weight t and its q excesses
z = x + t - d. Their sum is q*t-d. Forbidden totals d+7 and d+8 delete
two indices independently of t. At q=4 the second residual deletes t=17.
-/

abbrev Pencil := Nat × List Nat
abbrev Envelope := Nat × Int × List Int

def LineOK (q n d t : Nat) (zs : List Nat) : Prop :=
  t ≤ n-d ∧ d ≤ q*t ∧ (q ≠ 4 ∨ t ≠ 17) ∧
  zs.length = q ∧ zs.sum = q*t-d ∧
  ∀ z ∈ zs, z ≤ t ∧ z ≠ 7 ∧ z ≠ 8

def splitTerm (q n d i j x t : Nat) : Int :=
  fast q d x i * fast q (n-d) t j

def cubic (q n d : Nat) (v : List Int) (x t : Nat) : Int :=
  atI v 0 * splitTerm q n d 0 1 x t + atI v 1 * splitTerm q n d 0 2 x t +
  atI v 2 * splitTerm q n d 0 3 x t + atI v 3 * splitTerm q n d 2 0 x t +
  atI v 4 * splitTerm q n d 2 1 x t + atI v 5 * splitTerm q n d 3 0 x t

def lineScore (d : Nat) (f : Nat → Nat → Int) (line : Pencil) : Int :=
  total line.2 (fun z => f (d-line.1+z) line.1)

def aggregate (q d : Nat) (ls : List Pencil) (f : Nat → Nat → Int) : Int :=
  f 0 0 + ((q : Int)-1) * f d 0 + total ls (lineScore d f)

private theorem agg_add (q d : Nat) (ls : List Pencil) (f g : Nat → Nat → Int) :
    aggregate q d ls (fun x t => f x t + g x t) =
    aggregate q d ls f + aggregate q d ls g := by
  unfold aggregate
  unfold lineScore
  simp only [total_add, Int.mul_add]
  omega

private theorem agg_mul (q d : Nat) (ls : List Pencil) (c : Int)
    (f : Nat → Nat → Int) :
    aggregate q d ls (fun x t => c * f x t) = c * aggregate q d ls f := by
  unfold aggregate
  unfold lineScore
  simp only [total_mul, Int.mul_add]
  rw [Int.mul_left_comm ((q : Int)-1) c]

def superTest (D : Nat) (u : List Int) : Bool :=
  (List.range (D+1)).all fun a =>
    (List.range (D-a+1)).all fun b => decide (atI u a + atI u b ≤ atI u (a+b))

theorem envelope_sum (D : Nat) (u : List Int) (c : Int) (f : Nat → Int)
    (h0 : atI u 0 = 0) (h : superTest D u = true)
    (zs : List Nat) (bound : zs.sum ≤ D)
    (major : ∀ z ∈ zs, z ≤ D → f z ≤ c + atI u z) :
    total zs f ≤ (zs.length : Int) * c + atI u zs.sum := by
  induction zs with
  | nil =>
    change (0 : Int) ≤ 0 * c + atI u 0
    simp only [Int.zero_mul, h0, Int.zero_add, Int.le_refl]
  | cons z zs ih =>
    rw [List.sum_cons] at bound
    have hz := major z List.mem_cons_self (by omega)
    have ht := ih (by omega) (fun y hy => major y (List.mem_cons_of_mem z hy))
    unfold superTest at h
    have hrow := List.all_eq_true.mp h z (List.mem_range.mpr (by omega))
    have hs := of_decide_eq_true
      (List.all_eq_true.mp hrow zs.sum (List.mem_range.mpr (by omega)))
    rw [total_cons, List.length_cons, List.sum_cons, Int.natCast_add_one,
        Int.add_mul, Int.one_mul]
    omega

def envTest (q n d t : Nat) (v : List Int) (c : Int) (u : List Int) : Bool :=
  decide (atI u 0 = 0 ∧ superTest (q*t-d) u = true ∧
    (q : Int) * c + atI u (q*t-d) ≤ atI v 7 ∧
    (List.range (q*t-d+1)).all (fun z =>
      decide (z ≤ t ∧ z ≠ 7 ∧ z ≠ 8 → cubic q n d v (d-t+z) t ≤ c + atI u z)) = true)

def lineTest (q n d : Nat) (v : List Int) (es : List Envelope) : Bool :=
  (List.range (n-d+1)).all fun t =>
    decide (d ≤ q*t ∧ (q ≠ 4 ∨ t ≠ 17) →
      es.any (fun e => decide (e.1 = t ∧ envTest q n d t v e.2.1 e.2.2 = true)) = true)

theorem line_sound {q n d : Nat} {v : List Int} {es : List Envelope}
    (test : lineTest q n d v es = true) {t : Nat} {zs : List Nat}
    (line : LineOK q n d t zs) : lineScore d (cubic q n d v) (t,zs) ≤ atI v 7 := by
  obtain ⟨ht, hd, hoff, hlen, hsum, hdom⟩ := line
  unfold lineTest at test
  have hcov := of_decide_eq_true
    (List.all_eq_true.mp test t (List.mem_range.mpr (Nat.lt_succ_of_le ht)))
  obtain ⟨e, _, he⟩ := List.any_eq_true.mp (hcov ⟨hd, hoff⟩)
  have hu := (of_decide_eq_true he).2
  unfold envTest at hu
  obtain ⟨hzero, hs, hend, hp⟩ := of_decide_eq_true hu
  have hb := envelope_sum (q*t-d) e.2.2 e.2.1
    (fun z => cubic q n d v (d-t+z) t) hzero hs zs (by omega) (by
      intro z hz hzD
      have hc := of_decide_eq_true
        (List.all_eq_true.mp hp z (List.mem_range.mpr (Nat.lt_succ_of_le hzD)))
      exact hc (hdom z hz))
  rw [hlen, hsum] at hb
  exact Int.le_trans hb hend

/-- The split relaxation at dimension six. It records nonnegative split
moments, without imposing a common incidence geometry across the lines. -/
def SplitProfile (q n d : Nat) : Prop :=
  ∃ ls : List Pencil, ls.length = q^5-1 ∧
  (∀ l ∈ ls, LineOK q n d l.1 l.2) ∧
  ∀ i j : Nat, i+j ≤ 3 → 0 ≤ aggregate q d ls (splitTerm q n d i j)

def centerTest (q n d : Nat) (v : List Int) : Bool :=
  decide (0 ≤ atI v 0 ∧ 0 ≤ atI v 1 ∧ 0 ≤ atI v 2 ∧
          0 ≤ atI v 3 ∧ 0 ≤ atI v 4 ∧ 0 ≤ atI v 5 ∧
    cubic q n d v 0 0 + ((q : Int)-1) * cubic q n d v d 0 = atI v 6 ∧
    atI v 6 + Int.ofNat (q^5-1) * atI v 7 < 0)

theorem split_exclusion {q n d : Nat} (v : List Int) (es : List Envelope)
    (hc : centerTest q n d v = true) (he : lineTest q n d v es = true) :
    ¬ SplitProfile q n d := by
  rintro ⟨ls, hlen, lines, moments⟩
  unfold centerTest at hc
  obtain ⟨a,b,c,e,f,g,fixed,strict⟩ := of_decide_eq_true hc
  have pos : 0 ≤ aggregate q d ls (cubic q n d v) := by
    unfold cubic
    simp only [agg_add, agg_mul]
    have h0 := Int.mul_nonneg a (moments 0 1 (by decide))
    have h1 := Int.mul_nonneg b (moments 0 2 (by decide))
    have h2 := Int.mul_nonneg c (moments 0 3 (by decide))
    have h3 := Int.mul_nonneg e (moments 2 0 (by decide))
    have h4 := Int.mul_nonneg f (moments 2 1 (by decide))
    have h5 := Int.mul_nonneg g (moments 3 0 (by decide))
    omega
  have hb : total ls (lineScore d (cubic q n d v)) ≤ total ls (fun _ => atI v 7) := by
    apply total_le
    intro l hl
    exact line_sound he (lines l hl)
  rw [total_const, hlen] at hb
  unfold aggregate at pos
  rw [fixed] at pos
  have hsum : 0 ≤ atI v 6 + total ls (lineScore d (cubic q n d v)) := by omega
  have htotal : total ls (lineScore d (cubic q n d v)) ≤ (Int.ofNat (q^5-1)) * atI v 7 := by omega
  have hcontra : 0 ≤ atI v 6 + (Int.ofNat (q^5-1)) * atI v 7 := by omega
  omega

theorem envelope4_checked : lineTest 4 81 58 split4 env4 = true := by decide +kernel

theorem quaternary_81 : ¬ SplitProfile 4 81 58 :=
  split_exclusion split4 env4 (by decide +kernel) envelope4_checked

theorem envelope5_checked : lineTest 5 59 44 split5 env5 = true := by decide +kernel

theorem quinary_59 : ¬ SplitProfile 5 59 44 :=
  split_exclusion split5 env5 (by decide +kernel) envelope5_checked

/-! ### Relating the relaxations to actual matrices -/

theorem excess_identity (t d : Nat) (xs : List Nat)
    (hd : ∀ x ∈ xs, d ≤ x+t) :
    (xs.map (fun x => x+t-d)).sum + xs.length*d = xs.sum + xs.length*t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hd x List.mem_cons_self
    have htail := ih (fun y hy => hd y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem line_of_weights {q n d t : Nat} (xs : List Nat)
    (ht : t ≤ n-d) (hoff : q ≠ 4 ∨ t ≠ 17)
    (card : xs.length = q) (balance : xs.sum + d = q*d)
    (allowed : ∀ x ∈ xs, x ≤ d ∧ d ≤ x+t ∧ x+t ≠ d+7 ∧ x+t ≠ d+8) :
    LineOK q n d t (xs.map fun x => x+t-d) := by
  have h := excess_identity t d xs (fun x hx => (allowed x hx).2.1)
  rw [card] at h
  refine ⟨ht, by omega, hoff, by rw [List.length_map, card], by omega, ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  have ha := allowed x hx
  omega

section
variable {q : Nat} [NeZero q] {F : Alphabet q} {X : Type} {M : Messages F X}

/-- A decomposition by cosets gives the needed split moments via the
ordinary split transform. Only the cubic orders enter. -/
theorem profile_of_cosets {n d : Nat} (G H : Matrix M)
    (lenG : G.length = d) (lenH : H.length = n-d)
    (ls : List Pencil) (size : ls.length = q^5-1)
    (lines : ∀ l ∈ ls, LineOK q n d l.1 l.2)
    (partition : ∀ f : Nat → Nat → Int,
      total M.points (fun x => f (weight G x) (weight H x)) = aggregate q d ls f) :
    SplitProfile q n d := by
  refine ⟨ls, size, lines, ?_⟩
  intro i j hij
  rw [← partition]
  simpa only [splitTerm, entry, fast_eq, lenG, lenH] using split_nonneg G H i j

/-- Obtain the ordinary zero moments from the four excluded dual
weights. The signed Fourier data remain explicit hypotheses. -/
theorem profile_of_dual {n h : Nat} (G : Matrix M)
    (len : G.length = n) (size : M.points.length = q^h)
    (zeros : ∀ i, 1 ≤ i → i ≤ 4 → B G i = 0)
    (rest : List Nat) (words : M.points.map (weight G) = anchors q n ++ rest)
    (a : Nat) (s : Int) (ha : a ≤ maxIndex q h) (hs : s ∈ signs q a)
    (bias : total M.points (fun x => phase q (weight G x)) = s * amp q h a)
    (second : total M.points (fun x => feat2 q n (weight G x)) ≤ cap2 q h a)
    (third : total M.points (fun x => feat3 q n (weight G x)) ≤ cap3 q h a) :
    DualProfile q n h := by
  refine ⟨a, s, rest, ha, hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj' := List.mem_append_right (anchors q n) hj
    rw [← words] at hj'
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj'
    exact Nat.le_trans (weight_le G x) (Nat.le_of_eq len)
  · rw [← words, List.length_map, size]
  · rw [← words, total_map]
    exact bias
  · intro i hi hi'
    rw [← words, total_map]
    have hz := macWilliams G i
    rw [zeros i hi hi', Int.mul_zero] at hz
    simpa only [fast_eq, entry, len] using hz
  · rw [← words, total_map]
    exact second
  · rw [← words, total_map]
    exact third

end
end OptimalCodeCerts.D44

namespace OptimalCodeCerts.D44

/-! ### Averaging the pencil over all messages

Each translate of the chosen word supplies one coset. Summing over all
messages counts each coset q times. This avoids choosing representatives.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

private theorem nat_total {T : Type} (ds : List T) (u : T → Nat) :
    total ds (fun a => (u a : Int)) = ((ds.map u).sum : Int) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [total_cons, List.map_cons, List.sum_cons, Int.natCast_add, ih]

private theorem translated_line {T : Type} {q n d t : Nat} {w : List Int}
    {es : List Envelope} (he : lineTest q n d w es = true)
    (ds : List T) (u : T → Nat) (card : ds.length = q)
    (ht : t ≤ n-d) (small : t ≤ d) (hoff : q ≠ 4 ∨ t ≠ 17)
    (balance : total ds (fun a => (u a : Int)) = ((q : Int)-1) * (d : Int))
    (allowed : ∀ a, u a ≤ d ∧ d ≤ u a+t ∧ u a+t ≠ d+7 ∧ u a+t ≠ d+8) :
    total ds (fun a => cubic q n d w (u a) t) ≤ atI w 7 := by
  have hsum : (ds.map u).sum + d = q*d := by
    rw [nat_total, Int.sub_mul, Int.one_mul, ← Int.natCast_mul] at balance
    omega
  have line := line_of_weights (q := q) (n := n) (d := d) (t := t) (ds.map u) ht hoff
    (by rw [List.length_map, card]) hsum (by
      intro y hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
      exact allowed a)
  have restore (a : T) : d-t + (u a+t-d) = u a := by
    have hd := (allowed a).2.1
    omega
  simpa only [lineScore, total_map, restore] using line_sound he line

variable {q : Nat} [NeZero q] {F : Alphabet q} {X : Type} {M : Messages F X}

def scoreAt (G : Matrix M) (v : X) (n d : Nat) (w : List Int) (x : X) : Int :=
  cubic q n d w (weight (inside G v) x) (weight (residual G v) x)

private theorem score_positive {n d : Nat} {G : Matrix M}
    (c : Code G n 6 d) (v : X) (hv : weight G v = d)
    {w : List Int} (hc : centerTest q n d w = true) :
    0 ≤ total M.points (scoreAt G v n d w) := by
  obtain ⟨ho, hi⟩ := split_length G v
  rw [hv, c.length] at ho
  rw [hv] at hi
  have hr : (residual G v).length = n-d := by omega
  have mom (i j : Nat) :
      0 ≤ total M.points (fun x => splitTerm q n d i j
        (weight (inside G v) x) (weight (residual G v) x)) := by
    simpa only [splitTerm, fast_eq, entry, hi, hr] using
      split_nonneg (inside G v) (residual G v) i j
  unfold centerTest at hc
  obtain ⟨a,b,e,f,g,h,_,_⟩ := of_decide_eq_true hc
  have h0 := Int.mul_nonneg a (mom 0 1)
  have h1 := Int.mul_nonneg b (mom 0 2)
  have h2 := Int.mul_nonneg e (mom 0 3)
  have h3 := Int.mul_nonneg f (mom 2 0)
  have h4 := Int.mul_nonneg g (mom 2 1)
  have h5 := Int.mul_nonneg h (mom 3 0)
  unfold scoreAt cubic
  simp only [total_add, total_mul]
  omega

private theorem score_line {n d : Nat} {G : Matrix M}
    (c : Code G n 6 d) (v : X) (hv : weight G v = d)
    (hd : 0 < d) (hs : (q-1)*weight G v < q*d) (hn : n-d ≤ d)
    (h7 : ∀ x, weight G x ≠ d+7) (h8 : ∀ x, weight G x ≠ d+8)
    (hoff : ∀ x, q ≠ 4 ∨ weight (residual G v) x ≠ 17)
    {w : List Int} {es : List Envelope}
    (hc : centerTest q n d w = true) (he : lineTest q n d w es = true) (x : X) :
    total (0 :: F.units) (fun a => scoreAt G v n d w (M.move x v a)) ≤
      atI w 7 + (atI w 6 - atI w 7) *
        (if weight (residual G v) x = 0 then 1 else 0) := by
  let u (a : Fin q) := weight (inside G v) (M.move x v a)
  have full (a : Fin q) :
      weight G (M.move x v a) = u a + weight (residual G v) x := by
    rw [split_weight G v, residual_fixed]
  have cap (a : Fin q) : u a ≤ d :=
    Nat.le_trans (weight_le (inside G v) (M.move x v a)) (Nat.le_of_eq ((split_length G v).2.trans hv))
  by_cases hz : weight (residual G v) x = 0
  · obtain ⟨a, ha⟩ := (line_zero c.distance v x hs).mp hz
    have atCenter : scoreAt G v n d w (M.move x v a) = cubic q n d w 0 0 := by
      have e : u a = 0 := by
        have hwt := full a
        omega
      change cubic q n d w (u a) (weight (residual G v) (M.move x v a)) = _
      rw [residual_fixed, hz, e]
    have other (b : Fin q) (ne : b ≠ a) :
        scoreAt G v n d w (M.move x v b) = cubic q n d w d 0 := by
      have nz : weight G (M.move x v b) ≠ 0 := by
        intro hb
        exact ne (line_unique G v x b a (by omega) hb ha)
      have low := (c.distance _).resolve_left nz
      have high := cap b
      have eq := full b
      have e : u b = d := by omega
      change cubic q n d w (u b) (weight (residual G v) (M.move x v b)) = _
      rw [residual_fixed, hz, e]
    have hsum := total_single F.distinct a (F.all a)
      (fun b => scoreAt G v n d w (M.move x v b) + -cubic q n d w d 0)
      (by intro b _ ne; rw [other b ne, Int.add_right_neg])
    rw [total_add, total_const, List.length_cons, F.size, Int.mul_neg, atCenter] at hsum
    unfold centerTest at hc
    obtain ⟨_,_,_,_,_,_,fixed,_⟩ := of_decide_eq_true hc
    rw [Int.sub_mul, Int.one_mul] at fixed
    rw [ite_eq_left hz, Int.mul_one]
    omega
  · have ht := weight_le (residual G v) x
    have ho := (split_length G v).1
    rw [hv, c.length] at ho
    have ht' : weight (residual G v) x ≤ n-d := by omega
    have balance := line_weight G v x
    rw [hv] at balance
    simp only [split_weight G v, residual_fixed, Int.natCast_add, total_add,
               total_const, List.length_cons, F.size] at balance
    have hb : total (0 :: F.units) (fun a => (u a : Int)) =
        ((q : Int)-1) * (d : Int) := by
      unfold u
      omega
    have tested := translated_line he (0 :: F.units) u F.size ht'
      (Nat.le_trans ht' hn) (hoff x) hb (by
        intro a
        have ha := c.distance (M.move x v a)
        have hb7 := h7 (M.move x v a)
        have hb8 := h8 (M.move x v a)
        rw [full] at ha hb7 hb8
        exact ⟨cap a, by omega, hb7, hb8⟩)
    rw [ite_eq_right hz, Int.mul_zero, Int.add_zero]
    simpa only [scoreAt, residual_fixed, u] using tested

theorem no_center {n d : Nat} {G : Matrix M}
    (w : List Int) (es : List Envelope)
    (hc : centerTest q n d w = true) (he : lineTest q n d w es = true)
    (strict : Int.ofNat (q^6) * atI w 7 + (atI w 6 - atI w 7) * (q : Int) < 0)
    (hd : 0 < d) (hs : (q-1)*d < q*d) (hn : n-d ≤ d)
    (c : Code G n 6 d) (v : X) (hv : weight G v = d)
    (h7 : ∀ x, weight G x ≠ d+7) (h8 : ∀ x, weight G x ≠ d+8)
    (hoff : ∀ x, q ≠ 4 ∨ weight (residual G v) x ≠ 17) : False := by
  have hscale : (q-1)*weight G v < q*d := by rw [hv]; exact hs
  have mass := residual_mass c.distance v (by omega) hscale
  rw [c.injective, Int.mul_one] at mass
  have hb := total_le (s := M.points)
    (f := fun x => total (0 :: F.units) (fun a => scoreAt G v n d w (M.move x v a)))
    (g := fun x => atI w 7 + (atI w 6 - atI w 7) *
      (if weight (residual G v) x = 0 then 1 else 0))
    (fun x _ => score_line c v hv hd hscale hn h7 h8 hoff hc he x)
  rw [translate_sum (M := M) v (scoreAt G v n d w),
      total_add, total_const, c.size, total_mul] at hb
  unfold A at mass
  rw [mass] at hb
  have hp := Int.mul_nonneg (Int.natCast_nonneg q) (score_positive c v hv hc)
  exact Int.not_lt_of_ge (Int.le_trans hp hb) strict

theorem exclude4 {K : Alphabet 4} {Y : Type} {N : Messages K Y} {G : Matrix N}
    (c : Code G 81 6 58) (v : Y) (hv : weight G v = 58)
    (h7 : ∀ x, weight G x ≠ 65) (h8 : ∀ x, weight G x ≠ 66)
    (hoff : ∀ x, weight (residual G v) x ≠ 17) : False := by
  exact no_center (n := 81) (d := 58) (G := G) split4 env4
    (by decide +kernel) envelope4_checked
    (by decide +kernel) (by decide) (by decide) (by decide)
    c v hv h7 h8 (fun x => Or.inr (hoff x))

theorem exclude5 {K : Alphabet 5} {Y : Type} {N : Messages K Y} {G : Matrix N}
    (c : Code G 59 6 44) (v : Y) (hv : weight G v = 44)
    (h7 : ∀ x, weight G x ≠ 51) (h8 : ∀ x, weight G x ≠ 52) : False := by
  exact no_center (n := 59) (d := 44) (G := G) split5 env5
    (by decide +kernel) envelope5_checked
    (by decide +kernel) (by decide) (by decide) (by decide)
    c v hv h7 h8 (fun _ => Or.inl (by decide))

end OptimalCodeCerts.D44

namespace OptimalCodeCerts.Records
open Ternary

set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

/- Each price row stores three positive moment multipliers, three
   residue prices, and the contribution at the zero word. -/
def p57 : List Int := [62,8,1,-226,-340,5,-292446]
def p99 : List Int := [91,8,1,-366,-378,-66,-1428408]
def p108 : List Int := [100,8,1,-432,-444,-132,-1840176]
def p111 : List Int := [103,8,1,-466,-154,-454,-1993212]
def r111 : List Int := [467,41,5,-1787,-1391,-1346,-9979281]

def coeff (p : List Int) : Coeff := [(1,p.getD 0 0),(2,p.getD 1 0),(3,p.getD 2 0)]
def pay (p : List Int) : List Int := (p.drop 3).take 3
def fixed (p : List Int) : Int := p.getD 6 0

def ext58 : Coeff := [(1,57),(2,8),(3,1)]
def ext100 : Coeff := [(1,90),(2,9),(3,1)]
def ext109 : Coeff := [(1,99),(2,9),(3,1)]
def leaf7 : Coeff := [(1,10),(2,6),(3,3),(4,1),(7,1)]
def leaf6 : Coeff := [(1,6),(2,3),(3,1),(6,1)]
def leaf8 : Coeff := [(1,70),(2,36),(3,15),(4,4),(7,1)]

theorem leaf8_readback :
    D44.lp8 = [120, (leaf8.getD 0 (0,0)).2, (leaf8.getD 1 (0,0)).2,
      (leaf8.getD 2 (0,0)).2, (leaf8.getD 3 (0,0)).2, 0, 0, (leaf8.getD 4 (0,0)).2,
      120 + fastRow 5 8 leaf8 0] := by decide +kernel

variable {X : Type} {V : Messages gf3 X}

theorem no43 {G : Matrix V} (c : Code G 57 7 35) (x : X) : weight G x ≠ 43 := by
  intro e
  have h : ImageCode (residual G x) 14 7 2187 3 :=
    c.toImage.child x e (by decide) (by decide)
  obtain ⟨H,v,b,r⟩ := h.center (by decide) (by decide)
  have l : ImageCode (residual H v) 7 3 2187 9 :=
    b.child v r (by decide) (by decide)
  exact l.refute 15 leaf7 (by decide +kernel)

theorem upper3_57 (G : Matrix V) : ¬ Code G 57 7 35 := by
  intro c
  apply via_extension (skipWeight := 43) c (fun x _ => no43 c x)
    (coeff p57) (pay p57) (fixed p57) 148 ext58 <;> decide +kernel

theorem upper3_99 (G : Matrix V) : ¬ Code G 99 8 62 := by
  intro c
  apply via_extension (skipWeight := 0) c (fun _ h => h)
    (coeff p99) (pay p99) (fixed p99) 276 ext100 <;> decide +kernel

theorem upper3_108 (G : Matrix V) : ¬ Code G 108 8 68 := by
  intro c
  apply via_extension (skipWeight := 0) c (fun _ h => h)
    (coeff p108) (pay p108) (fixed p108) 351 ext109 <;> decide +kernel

theorem upper3_111 (G : Matrix V) : ¬ Code G 111 8 70 := by
  intro c
  have P := cut (skipWeight := 0) c (fun _ h => h) (coeff p111) (pay p111) (fixed p111)
    (by decide +kernel)
  have R := cut (skipWeight := 0) c (fun _ h => h) (coeff r111) (pay r111) (fixed r111)
    (by decide +kernel)
  exact safe_sound (congrArg Int.ofNat c.size) (norm_quad G) 3
    (prices (pay p111)) (fixed p111) (prices (pay r111)) (fixed r111)
    (by decide +kernel) P R

theorem upper4_81 {M : Messages gf4 X} (G : Matrix M) : ¬ Code G 81 6 58 := by
  intro c
  obtain ⟨H,v,b,hv⟩ := c.toImage.center (by decide) (by decide)
  have h : Code H 81 6 58 := ⟨b.len,b.size,b.zero,b.dist⟩
  have ban {T : Matrix M} (e : ImageCode T 6 3 4096 16) : False :=
    e.refute 10 leaf6 (by decide +kernel)
  apply D44.exclude4 h v hv
  · intro x hx
    have t : ImageCode (residual H x) 16 10 4096 4 := b.child x hx (by decide) (by decide)
    obtain ⟨R,y,s,hy⟩ := t.center (by decide) (by decide)
    exact ban (s.child y hy (by decide) (by decide))
  · intro x hx
    have t : ImageCode (residual H x) 15 9 4096 4 := b.child x hx (by decide) (by decide)
    obtain ⟨R,y,s,hy⟩ := t.center (by decide) (by decide)
    exact ban (s.child y hy (by decide) (by decide))
  · intro x hx
    have t : ImageCode (residual H v) 23 15 4096 4 := b.child v hv (by decide) (by decide)
    exact ban (t.child x hx (by decide) (by decide))

theorem upper5_59 {M : Messages gf5 X} (G : Matrix M) : ¬ Code G 59 6 44 := by
  intro c
  obtain ⟨H,v,b,hv⟩ := c.toImage.center (by decide) (by decide)
  have h : Code H 59 6 44 := ⟨b.len,b.size,b.zero,b.dist⟩
  apply D44.exclude5 h v hv
  · intro x hx
    have t : ImageCode (residual H x) 8 4 15625 5 := b.child x hx (by decide) (by decide)
    exact t.refute 120 leaf8 (by decide +kernel)
  · intro x hx
    have t : ImageCode (residual H x) 7 3 15625 5 := b.child x hx (by decide) (by decide)
    exact t.refute 15 leaf7 (by decide +kernel)

end OptimalCodeCerts.Records

namespace OptimalCodeCerts.D44
open Walsh
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

variable {X : Type} {q : Nat} [NeZero q] {F : Alphabet q} {M : Messages F X}

/- A check matrix is given by its row-space encoder. The first four
   dual frequencies vanish precisely when no nonempty support of
   size at most four gives a linear dependence of the columns. -/
structure Check (G : Matrix M) (n m : Nat) : Prop where
  len : G.length = n
  size : M.points.length = m
  zero : ∃ x, weight G x = 0
  free : ShortFree G
  order : q = 2 → ∃ rest, M.points.map (weight G) = anchors q n ++ rest

def feature (G : Matrix M) (i : Nat) : Int :=
  if i = 2 then total M.points (fun x => feat2 q G.length (weight G x))
  else total M.points (fun x => feat3 q G.length (weight G x))

theorem raw {G : Matrix M} {n m : Nat} (c : Check G n m)
    (v : List Int) (test : rayTest q n v = true) :
    atI v 8 ≤ (m : Int)*atI v 0 +
      atI v 1 * total M.points (fun x => phase q (weight G x)) +
      coeff2 q v * feature G 2 + atI v 7 * feature G 3 := by
  unfold rayTest at test
  obtain ⟨_,_,anchorSum,cols⟩ := of_decide_eq_true test
  have nonneg (x : X) : 0 ≤ ray q n v (weight G x) := by
    have hx := weight_le G x
    rw [c.len] at hx
    exact of_decide_eq_true (List.all_eq_true.mp cols (weight G x)
      (List.mem_range.mpr (Nat.lt_succ_of_le hx)))
  have e : atI v 8 ≤ total M.points (fun x => ray q n v (weight G x)) := by
    by_cases bin : q = 2
    · obtain ⟨rest,eq⟩ := c.order bin
      have lo : 0 ≤ total rest (ray q n v) := by
        apply total_nonneg
        intro j hj
        have hm := List.mem_append_right (anchors q n) hj
        rw [← eq] at hm
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
        exact nonneg x
      rw [← total_map M.points (weight G) (ray q n v), eq,total_append,anchorSum]
      omega
    · obtain ⟨x,hx⟩ := c.zero
      have lo := single_le (s := M.points) (f := fun y => ray q n v (weight G y))
        (fun y _ => nonneg y) (M.full x)
      rw [hx] at lo
      simp only [anchors,ite_eq_right bin,total_cons,total_nil,Int.add_zero] at anchorSum
      exact Int.le_trans (Int.le_of_eq anchorSum.symm) lo
  have z (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 4) :
      total M.points (fun x => fast q n (weight G x) i) = 0 := by
    have t := macWilliams G i
    rw [c.free i hi hi',Int.mul_zero] at t
    simpa only [entry,c.len,fast_eq] using t
  unfold ray at e
  simp only [total_add,total_mul,total_const,c.size,z 1 (by decide) (by decide),
    z 2 (by decide) (by decide),z 3 (by decide) (by decide),z 4 (by decide) (by decide),
    Int.mul_zero,Int.add_zero] at e
  simpa only [feature,c.len,eq_self,ite_true,show (3 : Nat) ≠ 2 by decide,ite_false] using e

theorem two_bound {G : Matrix M} {n m : Nat} (c : Check G n m) (h : RealSigns F)
    (test : pairTest q n = true) {p : X → Form M} (b : Polar M (signal G) p)
    {r : Int} (hr : total M.points (signal G) * r = (m : Int)) (hm : 0 < m) :
    2 * feature G 2 ≤ (m : Int) * (1 + (if 0 ≤ r then r else -r)) := by
  have t := b.capacity (fun x => entry G x 2) 1
    (second_capacity h G c.free c.zero (by rw [c.len]; exact test))
    r (by rw [c.size]; exact hr) (by rw [c.size]; omega)
  have e (x : X) : (if q = 2 then -phase q (weight G x) else phase q (weight G x)) =
      signal G x := by
    unfold signal sign phase
    by_cases eq : q = 2
    · simp only [ite_eq_left eq]; split <;> decide
    · simp only [ite_eq_right eq]
  simp only [feature, eq_self,ite_true, feat2,e,fast_eq]
  rw [c.size,Int.mul_one] at t
  exact t

theorem three_bound {N : Messages gf2 X} {G : Matrix N} (c : Check G 125 16384)
    {p : X → Form N} (b : Polar N (signal G) p)
    {r : Int} (hr : total N.points (signal G) * r = 16384) :
    2 * feature G 3 ≤ 16384 * 41 * (1 + (if 0 ≤ r then r else -r)) := by
  let g (x : X) := chi (parity G) x * entry G x 3
  have u (a : Form N) : inner N.points (chi a) g = twist G (joint a (parity G)) 3 := by
    unfold twist inner g
    apply total_congr
    intro x _
    rw [real_product real2,Int.mul_assoc]
  have t := b.capacity g 41 (by
    intro a
    rw [u]
    exact triple_capacity G c.len c.free c.zero c.size _) r
    (by rw [c.size]; exact hr) (by rw [c.size]; decide)
  rw [c.size] at t
  have s : feature G 3 = inner N.points (signal G) g := by
    simp only [feature,feat3,show (3 : Nat) ≠ 2 by decide,ite_false,eq_self,ite_true,fast_eq]
    apply total_congr
    intro x _
    unfold signal g chi entry
    rw [parity_val,← Int.mul_assoc,third_sign]
  rw [s]
  exact t

theorem ratio {a m d : Int} (hm : 0 < m) (ha : 0 < a) (r : Int) (hr : a*r = m)
    (low : d ≤ a) : 0 < r ∧ d*r ≤ m ∧ m/r = a := by
  have hp : 0 < r := by
    apply Int.lt_of_not_ge
    intro le
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) le
    omega
  exact ⟨hp,Int.le_trans (Int.mul_le_mul_of_nonneg_right low (Int.le_of_lt hp))
    (Int.le_of_eq hr),Int.ediv_eq_of_eq_mul_left (by omega) hr.symm⟩

theorem binary_check {N : Messages gf2 X} (G : Matrix N) : ¬ Check G 125 16384 := by
  intro c
  obtain ⟨p,b⟩ := polar2 G
  have neg : total N.points (fun x => phase 2 (weight G x)) =
      -total N.points (signal G) := by
    have aux (x : X) : phase 2 (weight G x) = (-1)*signal G x := by
      simp only [phase,signal,sign,eq_self,ite_true]
      split <;> decide
    calc
      total N.points (fun x => phase 2 (weight G x))
          = total N.points (fun x => (-1)*signal G x) := by
        apply total_congr; intro x _; exact aux x
      _ = (-1) * total N.points (signal G) := by rw [total_mul]
      _ = -total N.points (signal G) := by simp
  have a := raw c binBase (by decide +kernel)
  have z := raw c binShift (by decide +kernel)
  rw [neg] at a z
  change (59907456 : Int) ≤ 16384*3633 + (-220)*(-total N.points (signal G)) +
    0 * feature G 2 + 0 * feature G 3 at a
  change (81012736 : Int) ≤ 16384*4645 + (-223)*(-total N.points (signal G)) +
    15 * feature G 2 + 1 * feature G 3 at z
  have lo : 1748 ≤ total N.points (signal G) := by omega
  obtain ⟨r,hr⟩ := b.divisor real2 (by omega)
  rw [c.size] at hr
  obtain ⟨pos,le,eq⟩ := ratio (by decide) (by omega) r hr lo
  have t := two_bound c real2 (by decide +kernel) b hr (by decide)
  have u := three_bound c b hr
  rw [ite_eq_left (Int.le_of_lt pos)] at t u
  have cover : ∀ i : Fin 10, let j := (i.val : Int);
      0 < j → (16384 / j)*j = 16384 →
      2*81012736 > 2*(16384*4645+223*(16384/j)) + 56*(16384*(1+j)) := by decide
  have k : (16384/r)*r = 16384 := by
    have eq' : (16384 : Int) / r = total N.points (signal G) := by simpa using eq
    rw [eq']
    exact hr
  have cut := cover ⟨r.toNat, by omega⟩
  simp only [Int.toNat_of_nonneg (Int.le_of_lt pos)] at cut
  have hcut := cut pos k
  let x := (16384 : Int) / r
  have hx : x = (16384 : Int) / r := rfl
  have hS : total N.points (signal G) = x := by simpa [hx] using eq.symm
  rw [hS] at z
  -- z: 81012736 ≤ 16384*4645 + (-223)*(-x) + 15*F2 + F3
  have hneg : (-223 : Int)*(-x) = 223*x := by omega
  rw [hneg] at z
  -- z: 81012736 ≤ 16384*4645 + 223*x + 15*F2 + F3
  let D := 223*x
  have hD : D = 223*x := rfl
  rw [← hD] at z
  -- z: 81012736 ≤ 16384*4645 + D + 15*F2 + F3
  have hsum : 15 * feature G 2 + feature G 3 ≤ 28 * 16384 * (1 + r) := by
    have hF2 : feature G 2 ≤ 8192 * (1 + r) := by omega
    have hF3 : feature G 3 ≤ 8192 * 41 * (1 + r) := by omega
    omega
  have hfinal : 81012736 ≤ 16384*4645 + D + 28*16384*(1+r) := by omega
  have hdouble : 2*81012736 ≤ 2*(16384*4645 + D) + 56*16384*(1+r) := by omega
  have hcutD : 2*81012736 > 2*(16384*4645 + D) + 56*16384*(1+r) := by
    rw [hD, hx, Int.mul_assoc 56 16384 (1+r)]
    exact hcut
  exact Int.not_lt_of_ge hdouble hcutD

section
variable {N : Messages gf4 X} {G : Matrix N}

theorem strict_negative {n m : Nat} (c : Check G n m) :
    -(m : Int) < total N.points (signal G) := by
  obtain ⟨x,hx0⟩ := c.zero
  have hx := N.full x
  have t := single_le (s := N.points) (f := fun y => signal G y + 1)
    (by intro y _; have := signal_unit G y; omega) hx
  have one : signal G x = 1 := by unfold signal; rw [hx0] <;> rfl
  rw [one,total_add,total_const,c.size,Int.mul_one] at t
  omega

theorem flat_second {n m : Nat} (c : Check G n m) (e : total N.points (signal G) = (m : Int)) :
    feature G 2 = 0 := by
  have h (x : X) : signal G x = 1 := by
    have t := single_le (s := N.points) (f := fun y => 1 + (-1) * signal G y)
      (by intro y _; have := signal_unit G y; omega) (N.full x)
    rw [total_add,total_const,total_mul,c.size,e,Int.mul_one] at t
    have := signal_unit G x
    omega
  have t := macWilliams G 2
  rw [c.free 2 (by decide) (by decide),Int.mul_zero] at t
  have k (x : X) : phase 4 (weight G x) = 1 := h x
  simpa only [feature,feat2,eq_self,ite_true,show (4 : Nat) ≠ 2 by decide,ite_false,k,
    Int.one_mul,fast_eq,entry] using t

theorem quat_check59 (G : Matrix N) : ¬ Check G 59 16384 := by
  intro c
  obtain ⟨p,b⟩ := polar4 G
  have a := raw c quat59Base (by decide +kernel)
  have z := raw c quat59Shift (by decide +kernel)
  change (79129600 : Int) ≤ 16384*4777 + (-372)*total N.points (signal G) +
    0 * feature G 2 + 0 * feature G 3 at a
  change (39541496 : Int) ≤ 16384*2378 + (-27)*total N.points (signal G) +
    9 * feature G 2 + 0 * feature G 3 at z
  have lo : 2321 ≤ -total N.points (signal G) := by omega
  obtain ⟨r,hr⟩ := b.divisor real4 (by omega)
  rw [c.size] at hr
  have hr' : -total N.points (signal G) * (-r) = 16384 := by rw [Int.neg_mul_neg]; exact hr
  obtain ⟨pos,le,eq⟩ := ratio (by decide) (by omega) (-r) hr' lo
  have t := two_bound c real4 (by decide +kernel) b hr (by decide)
  rw [ite_eq_right (by omega : ¬ 0 ≤ r)] at t
  have cover : ∀ i : Fin 8, let j := (i.val : Int);
      1 < j → (16384 / j)*j = 16384 →
      2*39541496 > 2*(16384*2378+27*(16384/j)) + 9*(16384*(1+j)) := by decide
  have k : (16384/(-r))*(-r) = 16384 := by
    have h := congrArg (· * (-r)) eq
    rw [hr'] at h
    exact h
  have cut := cover ⟨(-r).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg (Int.le_of_lt pos)] at cut
  have ne : -r ≠ 1 := by
    intro he
    rw [he,Int.mul_one] at hr'
    have := strict_negative c
    omega
  have hcut := cut (by omega) k
  let x := (16384 : Int) / (-r)
  have hx : x = (16384 : Int) / (-r) := rfl
  -- eq : x = -total  (from ratio with -r)
  -- So total = -x
  have hS : total N.points (signal G) = -x := by
    simpa [hx] using eq.symm
  rw [hS] at z
  -- z: 39541496 ≤ 16384*2378 + (-27)*(-x) + 9*F2 + 0*F3
  have hneg : (-27 : Int)*(-x) = 27*x := by omega
  rw [hneg] at z
  -- z: 39541496 ≤ 16384*2378 + 27*x + 9*F2
  let D := 27*x
  have hD : D = 27*x := rfl
  rw [← hD] at z
  have hsum : 9 * feature G 2 ≤ 9 * 8192 * (1 + (-r)) := by
    have hF2 : feature G 2 ≤ 8192 * (1 + (-r)) := by omega
    omega
  have hfinal : 39541496 ≤ 16384*2378 + D + 9*8192*(1+(-r)) := by omega
  have hdouble : 2*39541496 ≤ 2*(16384*2378 + D) + 9*16384*(1+(-r)) := by omega
  have hcutD : 2*39541496 > 2*(16384*2378 + D) + 9*16384*(1+(-r)) := by
    rw [hD, hx, Int.mul_assoc 9 16384 (1+(-r))]
    exact hcut
  exact Int.not_lt_of_ge hdouble hcutD

theorem quat_check119 (G : Matrix N) : ¬ Check G 119 65536 := by
  intro c
  obtain ⟨p,b⟩ := polar4 G
  have a := raw c quat119Base (by decide +kernel)
  have z := raw c quat119Shift (by decide +kernel)
  change (664864256 : Int) ≤ 65536*10135 + 526*total N.points (signal G) +
    0 * feature G 2 + 0 * feature G 3 at a
  change (666380288 : Int) ≤ 65536*9882 + 275*total N.points (signal G) +
    12 * feature G 2 + 0 * feature G 3 at z
  have lo : 1249 ≤ total N.points (signal G) := by omega
  obtain ⟨r,hr⟩ := b.divisor real4 (by omega)
  rw [c.size] at hr
  obtain ⟨pos,le,eq⟩ := ratio (by decide) (by omega) r hr lo
  have t := two_bound c real4 (by decide +kernel) b hr (by decide)
  rw [ite_eq_left (Int.le_of_lt pos)] at t
  have cover : ∀ i : Fin 53, let j := (i.val : Int);
      1 < j → (65536 / j)*j = 65536 →
      2*666380288 > 2*(65536*9882+275*(65536/j)) + 12*(65536*(1+j)) := by decide +kernel
  have k : (65536/r)*r = 65536 := by
    have eq' : (65536 : Int) / r = total N.points (signal G) := by simpa using eq
    rw [eq']
    exact hr
  have cut := cover ⟨r.toNat, by omega⟩
  simp only [Int.toNat_of_nonneg (Int.le_of_lt pos)] at cut
  have ne : r ≠ 1 := by
    intro he
    rw [he,Int.mul_one] at hr
    have := flat_second c hr
    omega
  have hcut := cut (by omega) k
  let x := (65536 : Int) / r
  have hx : x = (65536 : Int) / r := rfl
  have hS : total N.points (signal G) = x := by simpa [hx] using eq.symm
  rw [hS] at z
  -- z: 666380288 ≤ 65536*9882 + 275*x + 12*F2 + 0*F3
  let D := 275*x
  have hD : D = 275*x := rfl
  rw [← hD] at z
  have hsum : 12 * feature G 2 ≤ 12 * 32768 * (1 + r) := by
    have hF2 : feature G 2 ≤ 32768 * (1 + r) := by omega
    omega
  have hfinal : 666380288 ≤ 65536*9882 + D + 12*32768*(1+r) := by omega
  have hdouble : 2*666380288 ≤ 2*(65536*9882 + D) + 12*65536*(1+r) := by omega
  have hcutD : 2*666380288 > 2*(65536*9882 + D) + 12*65536*(1+r) := by
    rw [hD, hx, Int.mul_assoc 12 65536 (1+r)]
    exact hcut
  exact Int.not_lt_of_ge hdouble hcutD

end
end OptimalCodeCerts.D44

namespace OptimalCodeCerts.Geometry
open OptimalCodeCerts.Parity
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Bit := Fin 2
variable {X : Type}

def twice (s : List X) : List (X × Bit) :=
  s.flatMap (fun x => [(x,0),(x,1)])

theorem twice_cons (x : X) (s : List X) :
    twice (x::s) = (x,0)::(x,1)::twice s := rfl

theorem twice_mem (s : List X) (x : X) (b : Bit) : (x,b) ∈ twice s ↔ x ∈ s := by
  unfold twice
  constructor
  · intro h
    obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact hy
  · intro hx
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,?_⟩
    rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) b with rfl | rfl <;> simp

theorem twice_unique {s : List X} (h : s.Nodup) : (twice s).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp h
    rw [twice_cons,List.nodup_cons,List.nodup_cons]
    have ne : (0 : Bit) ≠ 1 := by decide
    exact ⟨by simp [twice_mem,hx,ne],by simp [twice_mem,hx],ih hs⟩

def more (N : Messages gf2 X) : Messages gf2 (X × Bit) where
  points := twice N.points
  unique := twice_unique N.unique
  full := fun x => (twice_mem N.points x.1 x.2).mpr (N.full _)
  move := fun x y a => (N.move x.1 y.1 a,x.2 + a*y.2)
  invariant := by
    intro f v a
    have add (g : X × Bit → Int) :
        total (twice N.points) g = total N.points (fun x => g (x,0) + g (x,1)) := by
      simp only [twice,total_flat,total_cons,total_nil,Int.add_zero]
    rw [add,add,← N.invariant (fun x => f (x,0)+f (x,1)) v.1 a]
    apply total_congr
    intro x _
    rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) (a*v.2) with h | h
    · rw [h] <;> rfl
    · rw [h]
      exact Int.add_comm (f (N.move x v.1 a,1)) (f (N.move x v.1 a,0))

def V : Nat → Type
  | 0 => Unit
  | r+1 => V r × Bit

def space : (r : Nat) → Messages gf2 (V r)
  | 0 => { points := [()]
           unique := by
             show List.Nodup [(() : Unit)]
             decide
           full := by
             intro x
             show x ∈ [(() : Unit)]
             cases x
             decide
           move := fun _ _ _ => ()
           invariant := by intro f v a; rfl }
  | r+1 => more (space r)

def originV : (r : Nat) → V r
  | 0 => ()
  | r+1 => (originV r,0)

theorem initial (r : Nat) : ∃ t, (space r).points = originV r :: t := by
  induction r with
  | zero => exact ⟨[],rfl⟩
  | succ r ih =>
    obtain ⟨t,h⟩ := ih
    change ∃ t, twice (space r).points = (originV r,0) :: t
    rw [h]
    exact ⟨(originV r,1) :: twice t,twice_cons _ _⟩

theorem twice_len (s : List X) : (twice s).length = s.length*2 := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [twice_cons,List.length_cons,List.length_cons,List.length_cons]; omega

theorem card (r : Nat) : (space r).points.length = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (twice (space r).points).length = _
    rw [twice_len,ih,Nat.pow_succ]

def liftBit {N : Messages gf2 X} (g : Form N) (b : Bit) : Form (more N) where
  val := fun x => g.val x.1 + x.2*b
  linear := by
    intro x v a
    change g.val (N.move x.1 v.1 a) + (x.2+a*v.2)*b =
      g.val x.1 + x.2*b + a*(g.val v.1 + v.2*b)
    rw [g.linear]
    exact (show ∀ u v c d a b : Bit, (u+a*v)+(c+a*d)*b =
      u+c*b+a*(v+d*b) by decide) (g.val x.1) (g.val v.1) x.2 v.2 a b

def dot : (r : Nat) → Nat → Form (space r)
  | 0, _ => origin _
  | r+1, a => liftBit (dot r (a/2)) (Fin.ofNat 2 a)

theorem dot_zero (r a : Nat) : (dot r a).val (originV r) = 0 := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    change (dot r (a/2)).val (originV r) + (0 : Bit) * Fin.ofNat 2 a = 0
    rw [ih,show ∀ x : Bit, 0*x = 0 by decide] <;> rfl

theorem dot_detect (r a : Nat) (bound : a < 2^r)
    (h : ∀ x, (dot r a).val x = 0) : a = 0 := by
  induction r generalizing a with
  | zero => rw [Nat.pow_zero] at bound; omega
  | succ r ih =>
    have e := h (originV r,(1 : Bit))
    change (dot r (a/2)).val (originV r) + (1 : Bit)*Fin.ofNat 2 a = 0 at e
    rw [dot_zero,show ∀ x : Bit, 0+1*x = x by decide] at e
    have low : a % 2 = 0 := congrArg Fin.val e
    have high : a/2 = 0 := by
      apply ih
      · rw [Nat.pow_succ] at bound
        omega
      · intro x
        have t := h (x,(0 : Bit))
        change (dot r (a/2)).val x + (0 : Bit)*Fin.ofNat 2 a = 0 at t
        rw [show ∀ x y : Bit, x+0*y = x by decide] at t
        exact t
    omega

theorem bit_xor (a b : Nat) :
    Fin.ofNat 2 (a ^^^ b) = Fin.ofNat 2 a + Fin.ofNat 2 b := by
  apply Fin.ext
  change (a ^^^ b) % 2 = (a%2 + b%2)%2
  rw [show (a ^^^ b)%2 = (a%2 ^^^ b%2) from Nat.xor_mod_two_pow (n := 1)]
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with ea | ea <;>
    rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with eb | eb <;> rw [ea,eb] <;> decide

theorem dot_add (r a b : Nat) (x : V r) :
    (dot r (a ^^^ b)).val x = (dot r a).val x + (dot r b).val x := by
  induction r generalizing a b with
  | zero => rfl
  | succ r ih =>
    let y : V r × Bit := x
    change (dot r ((a ^^^ b)/2)).val y.1 + y.2*Fin.ofNat 2 (a ^^^ b) =
      ((dot r (a/2)).val y.1 + y.2*Fin.ofNat 2 a) +
      ((dot r (b/2)).val y.1 + y.2*Fin.ofNat 2 b)
    rw [show (a ^^^ b)/2 = (a/2 ^^^ b/2) from Nat.xor_div_two_pow (n := 1),ih,bit_xor]
    exact (show ∀ u v w a b : Bit, u+v+w*(a+b) = u+w*a+(v+w*b) by decide)
      ((dot r (a/2)).val y.1) ((dot r (b/2)).val y.1) y.2 (Fin.ofNat 2 a) (Fin.ofNat 2 b)

def columns (r : Nat) (h : Nat → Nat) (i : Nat) : Nat → OptimalCodeCerts.Matrix (more (space r))
  | 0 => []
  | m+1 => liftBit (dot r (h i)) 1 :: columns r h (i+1) m

theorem col_len (r : Nat) (h : Nat → Nat) (m i : Nat) : (columns r h i m).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [columns,List.length_cons,ih]

theorem two_weights (r : Nat) (h : Nat → Nat) (m i : Nat) :
    weight (columns r h i m) (originV r,0) = 0 ∧
    weight (columns r h i m) (originV r,1) = m := by
  induction m generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (i+1)
    rw [columns, weight_cons, weight_cons, a, b]
    have z (t : Bit) : (liftBit (dot r (h i)) 1).val (originV r,t) = t := by
      change (dot r (h i)).val (originV r) + t*1 = t
      rw [dot_zero]
      exact (show ∀ x : Bit, 0+x*1=x by decide) _
    simp only [z,show nz (0 : Bit) = 0 by decide,show nz (1 : Bit) = 1 by decide]
    refine ⟨by decide, ?_⟩
    omega

theorem weaken_first {n i : Nat} {h : Nat → Nat} (xs : List Nat)
    (e : Supported n (binary h) (i+1) xs) : Supported n (binary h) i xs := by
  cases xs with
  | nil => exact True.intro
  | cons a xs =>
    obtain ⟨j,lo,hi,x,t⟩ := e
    exact ⟨j,by omega,hi,x,t⟩

theorem sphere_witness (r n : Nat) (h : Nat → Nat) (m i j : Nat) (top : i+m = n)
    (g : Form (more (space r))) (hg : g ∈ sphere (columns r h i m) j) :
    ∃ xs, Supported n (binary h) i xs ∧ xs.length = j ∧
      ∀ (x : V r) (t : Bit), g.val (x,t) =
        (dot r (syndrome xs)).val x + t * Fin.ofNat 2 j := by
  have empty (i j : Nat) (g : Form (more (space r))) (e : g = origin _) (hj : j = 0) :
      ∃ xs, Supported n (binary h) i xs ∧ xs.length = j ∧
        ∀ (x : V r) (t : Bit), g.val (x,t) =
          (dot r (syndrome xs)).val x + t * Fin.ofNat 2 j := by
    subst g
    subst j
    refine ⟨[],True.intro,rfl,?_⟩
    intro x t
    have u := dot_add r 0 0 x
    rw [Nat.xor_zero] at u
    have z := (show ∀ a : Bit, a = a+a → a = 0 by decide) _ u
    rw [syndrome,z] <;> exact (show ∀ t : Bit, 0 = 0 + t * Fin.ofNat 2 0 by decide) t
  revert hg
  revert g
  revert top
  revert j
  revert i
  induction m with
  | zero =>
    intro i j top g hg
    rw [columns,sphere] at hg
    split at hg
    · rename_i e
      exact empty _ _ _ (List.mem_singleton.mp hg) e
    · simp at hg
  | succ m ih =>
    intro i j top g hg
    cases j with
    | zero =>
      rw [sphere_zero] at hg
      exact empty _ _ _ (List.mem_singleton.mp hg) rfl
    | succ j =>
      rw [columns,sphere] at hg
      rcases List.mem_append.mp hg with e | e
      · obtain ⟨xs,s,l,v⟩ := ih (i+1) (j+1) (by omega) g e
        exact ⟨xs,weaken_first _ s,l,v⟩
      · obtain ⟨f,hf,mem⟩ := List.mem_flatMap.mp e
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
        have ea : a = 1 := List.mem_singleton.mp ha
        subst a
        obtain ⟨xs,s,l,v⟩ := ih (i+1) j (by omega) f hf
        refine ⟨h i :: xs, ⟨i,by omega,by omega,rfl,s⟩,by rw [List.length_cons,l],?_⟩
        intro x t
        change f.val (x,t) + (1 : Bit)*((dot r (h i)).val x + t*1) = _
        rw [v,syndrome,dot_add]
        have z : Fin.ofNat 2 (j+1) = Fin.ofNat 2 j + 1 := by
          apply Fin.ext
          change (j+1)%2 = (j%2+1)%2
          omega
        rw [z]
        exact (show ∀ a b t j : Bit, a+t*j+1*(b+t*1) = b+a+t*(j+1)
          by decide) ((dot r (syndrome xs)).val x) ((dot r (h i)).val x) t (Fin.ofNat 2 j)

theorem short_even {n i : Nat} {h : Nat → Nat} (s : Sidon n h)
    (xs : List Nat) (sup : Supported n (binary h) i xs) (lo : 1 ≤ xs.length)
    (hi : xs.length ≤ 4) (ev : xs.length%2 = 0) : syndrome xs ≠ 0 := by
  cases xs with
  | nil => simp at lo
  | cons a xs =>
    obtain ⟨j,_,hj,ha,s1⟩ := sup
    change a = h j at ha
    cases xs with
    | nil =>
      change 1 % 2 = 0 at ev
      exact False.elim ((by decide : ¬ 1 % 2 = 0) ev)
    | cons b xs =>
      obtain ⟨k,jk,hk,hb,s2⟩ := s1
      change b = h k at hb
      cases xs with
      | nil =>
        intro eq
        rw [ha,hb,syndrome,syndrome,syndrome,Nat.xor_zero,xorZero] at eq
        exact s.1 j k jk hk eq
      | cons c xs =>
        obtain ⟨l,kl,hl,hc,s3⟩ := s2
        change c = h l at hc
        cases xs with
        | nil =>
          change 3 % 2 = 0 at ev
          exact False.elim ((by decide : ¬ 3 % 2 = 0) ev)
        | cons d xs =>
          obtain ⟨u,lu,hu,hd,_⟩ := s3
          change d = h u at hd
          have nil : xs = [] := by
            apply List.eq_nil_of_length_eq_zero
            simp only [List.length_cons] at hi
            omega
          subst xs
          simp only [ha,hb,hc,hd,syndrome,Nat.xor_zero]
          intro eq
          rw [← Nat.xor_assoc,xorZero] at eq
          exact s.2 j k l u jk kl lu hu eq

theorem width_sum {n i r : Nat} {h : Nat → Nat} (w : ∀ j, j < n → h j < 2^r)
    {xs : List Nat} (s : Supported n (binary h) i xs) : syndrome xs < 2^r := by
  induction xs generalizing i with
  | nil => exact Nat.two_pow_pos _
  | cons a xs ih =>
    obtain ⟨j,_,hj,ha,t⟩ := s
    change a = h j at ha
    rw [syndrome,ha]
    exact Nat.xor_lt_two_pow (w j hj) (ih (i := j+1) t)

theorem no125 (h : Nat → Nat) (w : ∀ i, i < 125 → h i < 2^13) : ¬ Sidon 125 h := by
  intro s
  let G := columns 13 h 0 125
  apply D44.binary_check G
  have len : G.length = 125 := col_len 13 h 125 0
  have wt := two_weights 13 h 125 0
  refine ⟨len,?_,?_,?_,?_⟩
  · change (twice (space 13).points).length = _
    rw [twice_len,card] <;> decide
  · exact ⟨(originV 13,0),wt.1⟩
  · intro j lo hi
    unfold B
    have e : total (sphere G j) vanishes = total (sphere G j) (fun _ => 0) := by
      apply total_congr
      intro g hg
      unfold vanishes
      apply ite_eq_right
      intro eq
      have all (x : V 13 × Bit) : g.val x = 0 := of_decide_eq_true
        (List.all_eq_true.mp eq x ((more (space 13)).full x))
      obtain ⟨xs,sup,l,v⟩ := sphere_witness 13 125 h 125 0 j rfl g hg
      have small : syndrome xs = 0 := by
        apply dot_detect 13 (syndrome xs) (width_sum w sup)
        intro x
        have t := all (x,(0 : Bit))
        rw [v, show ∀ a b : Bit, a+0*b=a by decide] at t
        exact t
      have odd := all (originV 13,(1 : Bit))
      rw [v,dot_zero,show ∀ a : Bit, 0+1*a=a by decide] at odd
      have even : j%2 = 0 := congrArg Fin.val odd
      exact short_even s xs sup (by omega) (by omega) (by omega) small
    rw [e,total_const,Int.mul_zero]
  · intro _
    obtain ⟨t,ht⟩ := initial 13
    change ∃ rest, (twice (space 13).points).map (weight G) = [0,125] ++ rest
    rw [ht,twice_cons,List.map_cons,List.map_cons]
    refine ⟨(twice t).map (weight G), ?_⟩
    rw [show weight G (originV 13,0) = 0 from wt.1,show weight G (originV 13,1) = 125 from wt.2]
    <;> rfl

theorem upper2_124 (h : Nat → Nat) (w : ∀ i, i < 124 → h i < 2^13) :
    ¬ Distance 124 (binary h) 5 := by
  intro d
  refine no125 (pointed h) ?_ ((sidonPointed 124 h).mpr d)
  intro i hi
  cases i with
  | zero => exact Nat.two_pow_pos _
  | succ i => exact w i (by omega)

theorem sidon13 {n : Nat} {h : Nat → Nat} (s : Sidon n h)
    (w : ∀ i, i < n → h i < 2^13) : n ≤ 124 :=
  sidon_cap upper2_124 w s

def away (h : Nat → Nat) (j i a : Nat) := a = h i ∧ i ≠ j

theorem insert_pivot {h : Nat → Nat} {j : Nat} (hj : j < 125) (xs : List Nat)
    (lo : Nat) (hl : lo ≤ j) (s : Supported 125 (away h j) lo xs) :
    ∃ ys, Supported 125 (binary h) lo ys ∧ ys.length = xs.length+1 ∧
      syndrome ys = h j ^^^ syndrome xs := by
  have plain (zs : List Nat) (i : Nat) (b : Supported 125 (away h j) i zs) :
      Supported 125 (binary h) i zs := by
    induction zs generalizing i with
    | nil => exact True.intro
    | cons a zs ih =>
      obtain ⟨u,l,r,hx,t⟩ := b
      exact ⟨u,l,r,hx.1,ih _ t⟩
  induction xs generalizing lo with
  | nil => exact ⟨[h j],⟨j,hl,hj,rfl,True.intro⟩,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨i,l,r,hx,t⟩ := s
    by_cases e : i < j
    · obtain ⟨ys,b,v,z⟩ := ih (i+1) e t
      refine ⟨x::ys,⟨i,l,r,hx.1,b⟩,by rw [List.length_cons,v,List.length_cons],?_⟩
      simp only [syndrome,z]
      ac_rfl
    · have ne := hx.2
      exact ⟨h j :: x :: xs,⟨j,hl,hj,rfl,i,by omega,r,hx.1,plain _ _ t⟩,rfl,rfl⟩

def jump (j i : Nat) := if i < j then i else i+1
def project (h : Nat → Nat) (j i : Nat) : Nat :=
  let a := h (jump j i)
  if a < 2^13 then a else a ^^^ h j

theorem lift_projected {h : Nat → Nat} {j : Nat} (xs : List Nat)
    (i : Nat) (s : Supported 124 (binary (project h j)) i xs) :
    ∃ ys, Supported 125 (away h j) (jump j i) ys ∧ ys.length = xs.length ∧
      (syndrome ys = syndrome xs ∨ syndrome ys = h j ^^^ syndrome xs) := by
  induction xs generalizing i with
  | nil => exact ⟨[],True.intro,rfl,Or.inl rfl⟩
  | cons a xs ih =>
    obtain ⟨k,l,r,hx,t⟩ := s
    change a = project h j k at hx
    obtain ⟨ys,b,v,z⟩ := ih (k+1) t
    have k0 : jump j i ≤ jump j k := by unfold jump; split <;> split <;> omega
    have k1 : jump j k < 125 := by unfold jump; split <;> omega
    have k2 : jump j k ≠ j := by unfold jump; split <;> omega
    have k3 : jump j k + 1 ≤ jump j (k+1) := by unfold jump; split <;> split <;> omega
    have b' : Supported 125 (away h j) (jump j k + 1) ys := by
      cases ys with
      | nil => exact True.intro
      | cons u us =>
        obtain ⟨i',a',c',d',e'⟩ := b
        exact ⟨i',Nat.le_trans k3 a',c',d',e'⟩
    refine ⟨h (jump j k) :: ys,⟨_,k0,k1,⟨rfl,k2⟩,b'⟩, by rw [List.length_cons,v,List.length_cons],?_⟩
    simp only [syndrome,hx]
    unfold project
    by_cases low : h (jump j k) < 2^13
    · simp only [ite_eq_left low]
      rcases z with e | e
      · exact Or.inl (by rw [e])
      · right; rw [e]; ac_rfl
    · simp only [ite_eq_right low]
      rcases z with e | e
      · right
        rw [e,Nat.xor_comm (h (jump j k)) (h j),Nat.xor_assoc,
            ← Nat.xor_assoc (h j) (h j),Nat.xor_self,Nat.zero_xor]
      · left; rw [e,Nat.xor_assoc]

theorem upper2_125 (h : Nat → Nat) (w : ∀ i, i < 125 → h i < 2^14) :
    ¬ Distance 125 (binary h) 6 := by
  intro d
  let bit := 2^13
  have ht : ∃ j, j < 125 ∧ bit ≤ h j := by
    by_cases e : ∃ j, j < 125 ∧ bit ≤ h j
    · exact e
    · exfalso
      apply upper2_124 h (by
        intro i hi
        have no : ¬ bit ≤ h i := fun ge => e ⟨i,by omega,ge⟩
        exact Nat.lt_of_not_ge no)
      intro xs hs hz hp
      have u : ∀ (ys : List Nat) (i : Nat), Supported 124 (binary h) i ys →
          Supported 125 (binary h) i ys := by
        intro ys
        induction ys with
        | nil => intro i _; exact True.intro
        | cons a ys ih =>
          intro i s
          obtain ⟨j,l,r,t,b⟩ := s
          exact ⟨j,l,by omega,t,ih _ b⟩
      have := d xs (u xs 0 hs) hz hp
      omega
  obtain ⟨j,hj,bj⟩ := ht
  have bound (i : Nat) (hi : i < 124) : project h j i < 2^13 := by
    have l : jump j i < 125 := by unfold jump; split <;> omega
    have a := w (jump j i) l
    have b := w j hj
    change 8192 ≤ h j at bj
    change h j < 16384 at b
    change h (jump j i) < 16384 at a
    unfold project
    by_cases low : h (jump j i) < 2^13
    · simpa only [ite_eq_left low] using low
    · simp only [ite_eq_right low]
      change ¬ h (jump j i) < 8192 at low
      have div₁ : h (jump j i) / 2^13 = 1 := by
        change h (jump j i) / 8192 = 1
        omega
      have div₂ : h j / 2^13 = 1 := by
        change h j / 8192 = 1
        omega
      have t : (h (jump j i) ^^^ h j) / 2^13 = 0 := by
        rw [Nat.xor_div_two_pow, div₁, div₂, Nat.xor_self]
      change (h (jump j i) ^^^ h j) / 8192 = 0 at t
      change (h (jump j i) ^^^ h j) < 8192
      omega
  apply upper2_124 (project h j) bound
  intro xs s z lo
  obtain ⟨ys,hs,v,u⟩ := lift_projected xs 0 s
  have b : Supported 125 (away h j) 0 ys := by
    cases ys with
    | nil => exact True.intro
    | cons a ys =>
      obtain ⟨i,_,r,t,tl⟩ := hs
      exact ⟨i,Nat.zero_le _,r,t,tl⟩
  rcases u with u | u
  · have plain (zs : List Nat) (i : Nat) (t : Supported 125 (away h j) i zs) :
        Supported 125 (binary h) i zs := by
      induction zs generalizing i with
      | nil => exact True.intro
      | cons a zs ih =>
        obtain ⟨k,l,r,hx,tl⟩ := t
        exact ⟨k,l,r,hx.1,ih _ tl⟩
    have := d ys (plain ys 0 b) (u.trans z) (by omega)
    omega
  · obtain ⟨us,t,k,r⟩ := insert_pivot hj ys 0 (Nat.zero_le _) b
    rw [u,z,Nat.xor_zero,Nat.xor_self] at r
    have := d us t r (by omega)
    omega

end OptimalCodeCerts.Geometry
/-! ## High-rate parity-check certificates -/
namespace OptimalCodeCerts.Parity

set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

def h124 : Nat := 0x816902dad4d6b6ac076c561f4f21123c15883d907bade35e66bcee3cdd11ba237465ad4724bfb1b8a32bcb439327266d09566c9d292cf11ce351c6a38d645f44c28c251869755e948cd1de40a30d3a1fdceedac2b4ef5d8ead9d5bb7a36ae6d5eeeedcb78d37ddafe1d2d59453ef44c105fc3a086290c5ac9d68cac7158e2b1e626cd27ae179bcc289939327ab5b531e775ff1339c56c8bb117622ee718cf599ebbec37826f06ea551349391e0c0de80d735f6ac2d025a068055c748911d5c0b48001000200040008001000200040008001000200040008001

def h59 : Nat := 0xe91793238dae74b64af012bc04afa84dd4a8352a5a97bfc3869676781d9e50ba43f3b99a79bbb7082dc25cade9903a640e99fd1dc1fc307fa579d7e5cb42650de7f839fe59a241b5eed66c681b1a511bbd202f480bd25529ebf1c44798778f7b8ab822ae5f7640001000040001000040001000040001

def h119 : Nat := 0x230d767de6465ae8d7bda1f7972d6a3eda11dc95d94f4d87b8187bb2ab37678076780767b35af7789d64c59e2d6bfa9a39bb91537dc607dc6cb6e6eaeae21cbd0d43d0d61c89a9a9b9b61b1d70b1d74fce66e4aea56bd89ef13bde2775af467b7027b7027b746a86672c2672d353edfe1dccad94abd87e75cad67d29afb3b9d7b7d04b4fcc34fcd27b0127b0127b45f4b773c3773d243f5690d45dc145dd071198100981009810098188f9088f980eebb226f7906d6142d6160ce5a8af6892b6c41b5e89bd89b8f41b0950b09583686a2ec2a2ed3962df240df240df262c76ee756cff1a49e0a49ec6fbdd5b759886780c2780d34cc134cd0000100001000010000100001000010000100001

theorem lower2_124 : Matrix 2 124 110 5 (binary (column 14 h124)) := by
  rw [binary_orbit]
  apply matrix_sound (q := 2) (b := 1) (n := 124) (k := 110) (r := id)
    (h := column 14 h124) rfl (by decide) (by intro x y; rfl)
  · decide +kernel
  · unfold Orbit
    decide +kernel
  · decide +kernel

theorem cap13 {m : Nat} {g : Nat → Nat}
    (ban : ∀ h : Nat → Nat, (∀ i, i < 124 → h i < 2^13) → ¬ Distance 124 (binary h) 5)
    (width : ∀ i, i < m → g i < 2^13) (s : Sidon m g) : m ≤ 124 :=
  sidon_cap ban width s

theorem sidon14 : Sidon 125 (pointed (column 14 h124)) ∧
    (∀ i, i < 125 → pointed (column 14 h124) i < 2^14) := by
  refine ⟨(sidonPointed 124 _).mpr lower2_124.2.2.2, ?_⟩
  intro i hi
  cases i with
  | zero => exact Nat.two_pow_pos 14
  | succ i => exact lower2_124.2.1 i (column 14 h124 i) (by omega) rfl

theorem lower2_125 :
    (∀ x, x < 2^14 → Image (binary (column 14 h124)) 14 x) ∧
    ExtendedDistance 124 (column 14 h124) 6 :=
  ⟨lower2_124.2.2.1, parityExtension.mp lower2_124.2.2.2⟩

theorem lower4_59 : Matrix 4 59 51 5 (fun i => Orbit mulW (column 16 h59 i)) := by
  apply matrix_sound (q := 4) (b := 2) (n := 59) (k := 51) (r := mulW)
    (h := column 16 h59) rfl (by decide) mulW_additive
  · decide +kernel
  · unfold Orbit
    decide +kernel
  · decide +kernel

theorem lower4_119 : Matrix 4 119 110 5 (fun i => Orbit mulW (column 18 h119 i)) := by
  apply matrix_sound (q := 4) (b := 2) (n := 119) (k := 110) (r := mulW)
    (h := column 18 h119) rfl (by decide) mulW_additive
  · decide +kernel
  · unfold Orbit
    decide +kernel
  · decide +kernel

end OptimalCodeCerts.Parity
/-!
## Small generators

The two row blocks form a single generator matrix. A message consists of
one list of coefficients per block. The distance test below is the
minimum over all nonzero linear combinations, so a dependent generator
cannot pass at any positive distance. Computations use one bit per byte.
-/
namespace OptimalCodeCerts.Small

set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

def plus (q a b : Nat) : Nat :=
  if q = 4 then a ^^^ b else (a + b) % q

def minus (q a b : Nat) : Nat :=
  if q = 4 then a ^^^ b else (a + q - b) % q

/-- In the quadratic extension, 2 denotes X and 3 denotes X + 1. -/
def times (q a b : Nat) : Nat :=
  if q = 4 then
    if a = 0 ∨ b = 0 then 0 else
    if a = 1 then b else if b = 1 then a else
    if a = b then 5 - a else 1
  else a * b % q

def Rules (q : Nat) : Prop :=
  0 < q ∧
  (∀ a b : Fin q, times q a.val b.val < q) ∧
  (∀ x y c : Fin q,
    plus q x.val y.val < q ∧ minus q c.val x.val < q ∧
    (plus q x.val y.val = c.val ↔ y.val = minus q c.val x.val))

theorem rules3 : Rules 3 := by unfold Rules; decide +kernel
theorem rules4 : Rules 4 := by unfold Rules; decide +kernel
theorem rules5 : Rules 5 := by unfold Rules; decide +kernel

abbrev Block := List (List Nat)

def validRows (q n : Nat) (g : Block) : Prop :=
  ∀ r ∈ g, r.length = n ∧ ∀ a ∈ r, a < q

def message (q : Nat) (g : Block) (xs : List Nat) : Prop :=
  xs.length = g.length ∧ ∀ a ∈ xs, a < q

def active (xs : List Nat) : Bool := xs.any (fun a => a != 0)

def linear (q : Nat) : Block → List Nat → Nat → Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | r :: rs, a :: xs, j => plus q (times q a (r.getD j 0)) (linear q rs xs j)

def weight : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, v => (if v 0 = 0 then 0 else 1) + weight n (fun i => v (i+1))

def Generator (q n k d : Nat) (g h : Block) : Prop :=
  g.length + h.length = k ∧ validRows q n g ∧ validRows q n h ∧
  ∀ xs ys, message q g xs → message q h ys →
    (active xs || active ys) = true →
    d ≤ weight n (fun i => plus q (linear q g xs i) (linear q h ys i))

/-- The lowest bit of each byte selects one coordinate. -/
def units : Nat → Nat
  | 0 => 0
  | n + 1 => 256 * units n + 1

theorem byteTail (x a i : Nat) (ha : a < 256) :
    (256 * x + a).testBit (8 * (i+1)) = x.testBit (8*i) := by
  rw [show 8*(i+1) = 8*i + 8 by omega, Nat.testBit_add]
  have h : (256 * x + a) / 2^8 = x := by
    change (256 * x + a) / 256 = x
    omega
  rw [h]

theorem units_hit (n : Nat) : ∀ i, i < n → (units n).testBit (8*i) = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero =>
      rw [units, Nat.mul_zero, Nat.testBit_zero, decide_eq_true_eq]
      omega
    | succ i =>
      rw [units, byteTail (units n) 1 i (by decide)]
      exact ih i (by omega)

theorem byteSplit (x u : Nat) :
    (x &&& (256 * u + 1)) = x % 2 + 256 * ((x / 256) &&& u) := by
  have hd : (x &&& (256 * u + 1)) / 256 = (x / 256 &&& u) := by
    have t : (x &&& (256 * u + 1)) / 256 =
        (x / 256 &&& (256 * u + 1) / 256) :=
      Nat.and_div_two_pow (n := 8)
    rw [t, show (256 * u + 1) / 256 = u by omega]
  have hm : (x &&& (256 * u + 1)) % 256 = x % 2 := by
    have t : (x &&& (256 * u + 1)) % 256 =
        (x % 256 &&& (256 * u + 1) % 256) :=
      Nat.and_mod_two_pow (n := 8)
    have h1 : (x % 256 &&& 1) = (x % 256) % 2 :=
      Nat.and_two_pow_sub_one_eq_mod (x % 256) 1
    rw [t, show (256 * u + 1) % 256 = 1 by omega, h1]
    exact Nat.mod_mod_of_dvd x (show 2 ∣ 256 by decide)
  exact (Nat.mod_add_div (x &&& (256 * u + 1)) 256).symm.trans (by rw [hm, hd])

/-- A masked integer modulo 255 counts its selected bytes for n < 255. -/
theorem weight_count (n : Nat) : ∀ (x : Nat) (v : Nat → Nat), n < 255 →
    (∀ i, i < n → (x.testBit (8*i) = true ↔ v i = 0)) →
    weight n v + (x &&& units n) % 255 = n := by
  induction n with
  | zero => intro x v _ _; simp [weight, units]
  | succ n ih =>
    intro x v hn h
    have tail := ih (x / 256) (fun i => v (i+1)) (by omega) (by
      intro i hi
      have t : (x / 256).testBit (8*i) = x.testBit (8*i + 8) :=
        Nat.testBit_div_two_pow (n := 8) x (8*i)
      rw [t, show 8*i + 8 = 8*(i+1) by omega]
      exact h (i+1) (by omega))
    have low : x % 2 = 1 ↔ v 0 = 0 := by
      have t := h 0 (by omega)
      rw [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_eq] at t
      exact t
    let b := (x / 256) &&& units n
    have hb : x % 2 + b % 255 < 255 := by
      dsimp [b]
      omega
    have rem : (x % 2 + 256 * b) % 255 = x % 2 + b % 255 := by
      rw [Nat.add_mod, Nat.mul_mod, show 256 % 255 = 1 by decide,
        Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (show x % 2 < 255 by omega),
        Nat.mod_eq_of_lt hb]
    rw [weight, units, byteSplit, rem]
    by_cases h0 : v 0 = 0
    · rw [ite_eq_left h0, low.mpr h0]
      change _ + (1 + ((x / 256) &&& units n) % 255) = _
      omega
    · have hx : x % 2 ≠ 1 := fun e => h0 (low.mp e)
      rw [ite_eq_right h0]
      change _ + (x % 2 + ((x / 256) &&& units n) % 255) = _
      omega

abbrev Masks := Nat → Nat

def represents (q n : Nat) (m : Masks) (v : Nat → Nat) : Prop :=
  ∀ i, i < n → v i < q ∧ ∀ a, a < q →
    ((m a).testBit (8*i) = true ↔ v i = a)

def scaled (q t a : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => 256 * scaled q t a xs + (if times q t x = a then 1 else 0)

theorem scaled_hit (q t a : Nat) (r : List Nat) : ∀ i, i < r.length →
    ((scaled q t a r).testBit (8*i) = true ↔ times q t (r.getD i 0) = a) := by
  induction r with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      rw [scaled, Nat.mul_zero, Nat.testBit_zero, decide_eq_true_eq, List.getD_cons_zero]
      split <;> omega
    | succ i =>
      rw [scaled, byteTail (scaled q t a xs) (if times q t x = a then 1 else 0) i (by split <;> decide), List.getD_cons_succ]
      exact ih i (by simp at hi; exact hi)

theorem scaled_rep {q n t : Nat} {r : List Nat} (hq : Rules q) (ht : t < q)
    (hr : r.length = n ∧ ∀ x ∈ r, x < q) :
    represents q n (fun a => scaled q t a r) (fun i => times q t (r.getD i 0)) := by
  intro i hi
  have hlen : i < r.length := by rw [hr.1]; exact hi
  have hx : r.getD i 0 < q := by
    rw [← List.getElem_eq_getD (h := hlen)]
    exact hr.2 _ (List.getElem_mem hlen)
  exact ⟨hq.2.1 ⟨t, ht⟩ ⟨_, hx⟩, fun a _ => scaled_hit q t a r i hlen⟩

def bitUnion (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => bitUnion f a ||| f a

theorem bitUnion_hit (f : Nat → Nat) (q j : Nat) :
    (bitUnion f q).testBit j = true ↔ ∃ a, a < q ∧ (f a).testBit j = true := by
  induction q with
  | zero => simp [bitUnion]
  | succ q ih =>
    rw [bitUnion, Nat.testBit_or, Bool.or_eq_true_iff, ih]
    constructor
    · rintro (⟨a, ha, hit⟩ | hit)
      · exact ⟨a, by omega, hit⟩
      · exact ⟨q, by omega, hit⟩
    · rintro ⟨a, ha, hit⟩
      by_cases e : a = q
      · subst a
        exact Or.inr hit
      · exact Or.inl ⟨a, by omega, hit⟩

def merge (q : Nat) (l r : Masks) (c : Nat) : Nat :=
  bitUnion (fun a => l a &&& r (minus q c a)) q

theorem merge_rep {q n : Nat} {l r : Masks} {u v : Nat → Nat} (hq : Rules q)
    (hl : represents q n l u) (hr : represents q n r v) :
    represents q n (merge q l r) (fun i => plus q (u i) (v i)) := by
  intro i hi
  obtain ⟨hu, lu⟩ := hl i hi
  obtain ⟨hv, rv⟩ := hr i hi
  have rule := fun c : Fin q => hq.2.2 ⟨u i, hu⟩ ⟨v i, hv⟩ c
  refine ⟨(rule ⟨0, hq.1⟩).1, ?_⟩
  intro c hc
  have hs : minus q c (u i) < q := (rule ⟨c, hc⟩).2.1
  have he : plus q (u i) (v i) = c ↔ v i = minus q c (u i) :=
    (rule ⟨c, hc⟩).2.2
  unfold merge
  rw [bitUnion_hit]
  constructor
  · rintro ⟨a, ha, hit⟩
    rw [Nat.testBit_and, Bool.and_eq_true_iff] at hit
    have e := (lu a ha).mp hit.1
    subst a
    exact he.mpr ((rv _ hs).mp hit.2)
  · intro h
    refine ⟨u i, hu, ?_⟩
    rw [Nat.testBit_and, Bool.and_eq_true_iff]
    exact ⟨(lu _ hu).mpr rfl, (rv _ hs).mpr (he.mp h)⟩

def scan (q n : Nat) : Block → (Masks → Bool → Bool) → Bool
  | [], f => f (fun a => if a = 0 then units n else 0) false
  | r :: rs, f =>
    scan q n rs (fun m b =>
      (List.range q).all (fun a =>
        f (merge q (fun c => scaled q a c r) m) ((a != 0) || b)))

theorem scan_covers {q n : Nat} (hq : Rules q) (g : Block) : validRows q n g →
    ∀ xs, message q g xs → ∀ f, scan q n g f = true →
    ∃ m, represents q n m (linear q g xs) ∧ f m (active xs) = true := by
  induction g with
  | nil =>
    intro _ xs hx f hs
    have ex : xs = [] := List.eq_nil_of_length_eq_zero hx.1
    subst xs
    refine ⟨fun a => if a = 0 then units n else 0, ?_, hs⟩
    intro i hi
    refine ⟨hq.1, ?_⟩
    intro a _
    change ((if a = 0 then units n else 0).testBit (8*i) = true ↔ 0 = a)
    by_cases h : a = 0
    · subst a
      simp [units_hit n i hi]
    · simp [h, Ne.symm h]
  | cons r rs ih =>
    intro hg xs hx f hs
    cases xs with
    | nil =>
      have bad := hx.1
      simp at bad
    | cons t ts =>
      have hrow := hg r (by simp)
      have hrows : validRows q n rs := by
        intro s h
        exact hg s (List.mem_cons_of_mem _ h)
      have ht : t < q := hx.2 _ (by simp)
      have hts : message q rs ts := by
        refine ⟨Nat.succ.inj hx.1, ?_⟩
        intro a ha
        exact hx.2 _ (List.mem_cons_of_mem _ ha)
      rw [scan] at hs
      obtain ⟨m, hm, e⟩ := ih hrows ts hts _ hs
      have test := List.all_eq_true.mp e t (List.mem_range.mpr ht)
      refine ⟨merge q (fun c => scaled q t c r) m, ?_, test⟩
      intro i hi
      exact merge_rep hq (scaled_rep hq ht hrow) hm i hi

def check (q n d : Nat) (g h : Block) : Bool :=
  scan q n g (fun u b => scan q n h (fun v c =>
    if b || c then decide (d + (merge q u v 0 &&& units n) % 255 ≤ n) else true))

theorem check_sound {q n k d : Nat} {g h : Block} (hq : Rules q) (hn : n < 255)
    (hk : g.length + h.length = k) (hg : validRows q n g) (hh : validRows q n h)
    (ht : check q n d g h = true) : Generator q n k d g h := by
  refine ⟨hk, hg, hh, ?_⟩
  intro xs ys hx hy activePair
  unfold check at ht
  obtain ⟨u, hu, rightTest⟩ := scan_covers hq g hg xs hx _ ht
  obtain ⟨v, hv, test⟩ := scan_covers hq h hh ys hy _ rightTest
  change (if active xs || active ys then decide (d + (merge q u v 0 &&& units n) % 255 ≤ n)
    else true) = true at test
  rw [ite_eq_left activePair, decide_eq_true_eq] at test
  have hcount := weight_count n (merge q u v 0)
    (fun i => plus q (linear q g xs i) (linear q h ys i)) hn
    (fun i hi => (merge_rep hq hu hv i hi).2 0 hq.1)
  omega

def rowsL3_57 : Block := [
  [1,0,0,0,0,0,2,2,1,1,0,1,0,0,1,1,0,2,0,2,1,1,1,1,0,0,1,0,1,2,0,1,0,2,1,2,1,1,1,1,1,2,2,0,0,1,2,0,0,2,0,1,2,2,1,1,0],
  [1,1,0,0,0,0,0,0,2,1,1,0,1,0,2,1,1,0,2,0,2,0,1,1,1,0,0,1,2,1,2,0,1,0,2,1,2,1,1,1,1,1,0,2,0,0,1,2,0,2,2,0,1,2,2,1,0],
  [0,1,1,0,0,0,0,0,0,2,1,1,0,1,1,2,1,1,0,2,0,2,0,1,1,1,0,0,1,2,1,2,0,1,0,2,1,2,1,1,1,1,0,0,2,0,0,1,2,2,2,2,0,1,2,2,0]
  ]

def rowsR3_57 : Block := [
  [0,0,1,1,0,0,0,2,0,0,2,1,1,0,0,1,2,1,1,0,2,0,2,0,1,1,1,0,0,1,2,1,2,0,1,2,2,1,2,1,1,1,1,0,0,2,0,0,1,1,2,2,2,0,1,2,0],
  [0,0,0,1,1,0,0,0,2,0,0,2,1,1,1,0,1,2,1,1,0,0,0,2,0,1,1,1,2,0,1,2,1,2,0,2,2,2,1,2,1,1,2,1,0,0,2,0,0,1,1,2,2,2,0,1,0],
  [0,0,0,0,1,1,0,2,0,2,0,0,2,1,0,1,0,1,2,1,1,2,0,0,2,0,1,1,0,2,0,1,2,1,2,2,2,2,2,1,2,1,0,2,1,0,0,2,0,2,1,1,2,2,2,0,0]
  ]

theorem lower3_57 : Generator 3 57 6 36 rowsL3_57 rowsR3_57 :=
  check_sound rules3 (by decide) (by decide +kernel)
    (by unfold validRows; decide +kernel) (by unfold validRows; decide +kernel)
    (by decide +kernel)

def rowsL3_99 : Block := [
  [1,0,0,0,0,0,0,0,1,1,2,0,1,1,2,1,1,1,0,2,0,1,1,2,0,1,0,0,2,1,0,0,0,2,0,2,0,2,1,2,1,0,2,1,0,1,0,2,0,2,2,2,1,2,2,1,0,1,2,1,1,1,0,1,2,1,0,2,0,1,1,0,2,1,0,2,2,2,0,1,0,0,0,2,2,0,0,1,1,2,0,2,0,2,0,1,1,2,1],
  [0,1,0,0,0,0,0,2,0,2,1,0,2,1,1,1,0,0,2,0,1,1,2,2,1,0,1,0,2,2,2,1,0,1,1,2,2,1,0,0,1,1,1,0,0,1,0,0,1,1,2,0,2,2,2,0,0,0,2,1,2,0,2,2,2,0,0,2,0,0,2,1,2,0,2,1,0,2,2,2,0,2,2,1,2,0,2,0,2,2,2,2,2,0,1,0,0,2,2],
  [0,0,1,0,0,0,0,0,2,1,2,0,1,1,0,0,2,0,0,0,2,0,1,0,1,2,0,0,1,2,0,0,2,1,1,2,0,2,1,1,2,2,1,0,1,2,1,0,1,0,1,2,2,0,0,0,2,1,0,1,0,1,1,2,0,0,0,1,2,1,1,0,1,1,2,0,2,1,1,0,2,2,2,2,2,2,0,0,2,2,2,0,2,1,1,1,2,2,2]
  ]

def rowsR3_99 : Block := [
  [0,0,0,1,0,0,0,1,2,2,0,2,1,2,1,0,1,2,0,2,2,1,2,2,1,0,2,1,2,1,0,2,1,2,0,1,2,0,1,2,2,0,1,1,2,2,2,1,2,2,1,0,2,1,0,0,2,0,1,1,0,2,1,0,2,1,0,0,2,0,0,1,2,2,1,2,0,1,0,0,2,2,2,2,2,2,2,0,0,0,0,1,0,0,0,2,2,1,2],
  [0,0,0,0,1,0,0,1,0,1,0,1,2,2,2,2,0,1,1,0,0,2,0,2,2,2,1,1,2,1,2,0,0,2,1,0,1,1,1,1,0,1,0,2,0,2,1,1,0,2,2,2,2,1,2,0,1,0,2,0,2,2,1,0,2,1,1,0,0,1,1,1,1,1,0,1,1,1,2,0,0,1,2,0,2,1,2,1,1,2,0,0,1,0,0,2,0,0,0],
  [0,0,0,0,0,1,0,2,1,0,0,0,0,0,1,1,0,0,2,2,1,1,0,1,1,1,2,1,0,1,1,2,2,0,1,2,0,2,1,0,0,2,0,1,2,2,0,1,0,0,0,0,0,0,2,1,1,1,1,1,2,1,0,1,2,0,1,2,2,2,2,1,2,2,1,0,1,2,2,1,1,0,2,2,0,2,0,1,2,0,1,0,0,1,1,0,2,1,2],
  [0,0,0,0,0,0,1,0,1,2,2,1,0,0,0,2,0,2,2,0,1,1,0,1,1,1,0,1,1,2,2,1,2,2,2,0,2,2,2,1,0,0,1,2,2,0,0,2,2,0,2,1,1,1,2,2,1,1,2,1,0,2,2,1,0,1,2,0,1,1,0,2,0,0,0,1,1,1,2,0,2,0,0,0,0,0,0,0,2,2,2,2,1,2,0,1,0,2,1]
  ]

theorem lower3_99 : Generator 3 99 7 62 rowsL3_99 rowsR3_99 :=
  check_sound rules3 (by decide) (by decide +kernel)
    (by unfold validRows; decide +kernel) (by unfold validRows; decide +kernel)
    (by decide +kernel)

def rowsL3_108 : Block := [
  [1,0,0,0,0,0,0,0,0,0,0,2,0,0,1,1,2,2,1,0,1,1,1,1,2,0,0,1,1,2,1,2,1,0,0,0,2,0,1,2,1,1,0,0,1,0,0,1,1,1,0,2,2,0,2,1,1,0,2,0,1,2,2,0,1,2,0,2,0,2,2,0,1,2,2,1,2,0,0,1,1,1,1,1,1,2,0,2,2,0,0,2,2,2,1,0,0,2,2,0,2,1,2,2,2,1,1,1],
  [0,1,0,1,2,0,0,0,0,0,0,0,0,1,0,2,2,1,1,1,0,0,2,0,2,1,1,1,1,2,2,1,1,0,0,0,1,2,2,2,0,1,2,0,0,2,0,2,2,2,1,0,0,2,2,2,1,0,1,2,1,1,1,2,2,2,2,1,1,0,0,2,2,2,1,0,2,1,2,1,0,2,2,2,1,0,2,2,2,2,0,0,0,0,0,1,1,0,2,0,2,1,1,2,0,2,0,0],
  [0,0,1,1,1,0,0,0,0,0,0,1,2,1,2,1,1,2,0,2,0,1,0,0,0,0,2,0,2,2,0,2,0,2,1,1,2,1,2,2,0,2,2,0,2,0,0,2,2,2,2,1,0,1,1,1,1,1,1,2,0,0,0,2,2,0,0,1,0,2,2,1,2,1,0,0,2,0,2,0,2,1,0,1,1,2,0,2,1,2,2,0,2,1,2,0,1,2,1,1,2,0,0,1,0,1,1,1]
  ]

def rowsR3_108 : Block := [
  [0,0,0,0,0,1,0,1,2,0,0,1,1,2,1,0,2,0,1,1,2,1,1,2,0,1,1,0,0,1,0,0,2,2,1,0,1,0,1,0,1,0,1,1,2,1,1,0,1,2,1,1,2,1,0,2,2,1,2,1,0,2,0,0,2,2,1,0,0,0,2,2,0,1,1,2,1,1,2,1,0,2,1,1,1,2,0,2,1,0,1,1,2,0,1,0,0,1,0,0,0,0,0,1,2,2,2,1],
  [0,0,0,0,0,0,1,1,1,0,0,2,2,0,1,1,1,1,0,1,2,0,2,1,0,2,1,2,0,0,1,1,2,1,2,2,0,2,0,2,2,1,0,0,1,0,1,1,2,0,0,0,2,2,1,0,2,1,1,2,0,0,1,1,1,1,2,1,2,2,0,1,2,0,1,0,2,0,2,0,2,1,0,1,0,1,2,2,2,0,0,2,2,2,2,1,1,0,1,2,0,1,2,2,1,2,2,1],
  [0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,1,0,1,2,1,1,2,0,2,2,2,0,1,1,2,2,2,1,1,1,0,0,1,1,1,1,0,2,1,0,1,2,0,2,1,2,1,2,1,0,2,0,2,2,0,2,2,0,1,2,0,2,0,2,0,0,2,2,1,1,0,0,0,2,0,2,1,0,0,2,2,2,1,2,2,1,0,1,2,2,0,2,2,2,1,0,2,2,1,1,0,2,1],
  [0,0,0,0,0,0,0,0,0,0,1,1,1,2,2,1,1,2,0,1,1,1,1,2,0,1,2,1,2,2,0,1,2,1,1,1,0,0,2,2,2,0,0,1,0,0,1,1,2,0,2,0,0,2,2,2,0,0,2,2,1,2,0,0,1,0,0,1,2,1,0,0,0,2,2,2,1,2,1,1,2,0,2,1,2,0,1,0,2,2,2,2,1,0,1,1,2,1,0,2,2,2,1,0,0,2,0,1]
  ]

theorem lower3_108 : Generator 3 108 7 69 rowsL3_108 rowsR3_108 :=
  check_sound rules3 (by decide) (by decide +kernel)
    (by unfold validRows; decide +kernel) (by unfold validRows; decide +kernel)
    (by decide +kernel)

def rowsL3_111 : Block := [
  [1,0,0,0,0,0,0,0,0,0,0,0,0,1,2,2,1,2,1,1,1,1,1,1,1,2,2,1,1,1,1,2,2,1,1,1,2,0,0,0,0,2,1,1,1,0,0,0,0,1,1,0,0,0,0,1,2,2,2,1,0,0,0,0,1,1,2,2,2,0,0,0,0,2,2,0,0,0,0,1,1,1,2,0,0,0,0,1,2,1,1,1,2,1,2,2,2,2,2,2,1,2,1,1,2,1,2,2,2,1,1],
  [0,1,0,1,2,0,0,0,0,0,0,0,0,2,1,2,2,1,0,2,0,1,0,0,2,2,2,2,2,1,2,0,2,1,0,0,1,2,2,1,0,1,1,1,1,2,1,0,2,2,0,1,1,2,0,2,2,0,0,1,1,0,1,2,2,2,1,2,1,0,2,2,2,1,2,0,2,2,2,2,0,0,0,2,2,1,0,2,0,1,1,0,0,2,2,0,2,0,1,0,1,2,2,0,2,1,2,0,0,0,2],
  [0,0,1,1,1,0,0,0,0,0,0,0,0,2,2,1,1,2,1,0,1,0,0,2,0,0,2,1,0,2,0,0,1,2,2,2,2,2,1,0,2,1,2,0,2,1,0,1,2,2,2,1,2,0,1,2,2,1,0,1,0,1,1,1,2,0,2,0,0,2,2,1,0,1,0,2,2,1,0,2,1,2,2,2,1,0,2,2,0,0,0,1,2,1,2,2,2,0,0,1,1,0,1,2,1,1,1,0,0,1,0]
  ]

def rowsR3_111 : Block := [
  [0,0,0,0,0,1,0,1,2,0,0,0,0,2,0,0,1,0,2,2,1,1,2,2,2,0,1,1,1,1,0,1,1,1,0,1,1,2,0,2,1,2,2,2,0,0,1,1,1,1,2,2,2,1,0,2,0,1,2,2,0,1,1,1,0,1,0,1,0,1,0,1,2,0,2,2,0,2,1,2,0,0,2,2,2,1,0,0,2,2,1,0,0,2,2,2,2,0,1,0,0,0,1,1,0,0,1,2,1,2,1],
  [0,0,0,0,0,0,1,1,1,0,0,0,0,2,0,0,0,2,0,0,1,0,0,2,1,0,2,1,0,0,1,2,1,1,0,2,0,0,2,2,2,1,0,0,1,1,1,2,0,0,1,2,1,0,2,0,2,0,2,2,1,1,2,0,0,1,1,2,1,0,1,1,1,2,1,0,2,2,2,1,2,2,0,2,1,0,2,2,0,2,1,0,2,1,1,1,2,2,1,2,0,1,2,1,1,2,2,1,1,2,2],
  [0,0,0,0,0,0,0,0,0,1,0,1,2,1,1,2,1,0,2,0,0,2,1,2,0,2,2,2,2,2,2,1,1,1,1,1,0,0,1,1,1,1,0,2,0,2,1,0,2,1,0,1,0,1,2,1,2,1,2,0,0,2,2,2,2,1,0,1,0,0,1,1,1,0,0,2,1,0,2,0,1,0,0,0,2,2,2,2,0,0,0,0,2,1,0,2,1,1,2,2,0,2,1,2,2,2,1,1,0,2,2],
  [0,0,0,0,0,0,0,0,0,0,1,1,1,2,0,1,2,1,1,2,1,2,0,1,1,2,1,1,0,1,2,0,0,0,0,2,0,1,1,2,0,0,1,0,0,1,0,1,2,0,0,0,1,1,1,1,0,1,2,0,2,2,1,0,1,2,2,2,0,1,1,2,0,2,0,1,0,1,2,2,0,2,0,2,2,1,0,2,2,1,2,2,1,1,1,2,1,2,0,2,1,1,0,0,2,0,1,1,1,2,1]
  ]

theorem lower3_111 : Generator 3 111 7 71 rowsL3_111 rowsR3_111 :=
  check_sound rules3 (by decide) (by decide +kernel)
    (by unfold validRows; decide +kernel) (by unfold validRows; decide +kernel)
    (by decide +kernel)

def rowsL4_81 : Block := [
  [1,0,0,0,3,2,2,2,0,0,3,3,1,3,2,0,0,1,2,1,0,2,0,2,3,1,2,2,3,2,2,3,1,2,2,1,3,0,1,2,0,2,1,3,0,2,2,0,2,1,0,3,0,0,3,1,2,1,2,1,3,0,1,2,2,1,2,0,0,3,1,0,3,2,3,1,0,3,0,1,0],
  [0,1,0,0,3,3,0,1,3,3,2,0,3,3,1,0,2,3,3,0,1,0,1,0,1,1,1,0,0,2,0,3,2,1,2,0,1,2,2,1,0,2,3,2,2,2,1,0,3,2,3,2,3,2,1,2,0,1,3,0,2,2,0,3,3,3,2,1,0,1,0,0,0,1,0,2,1,2,1,1,1]
  ]

def rowsR4_81 : Block := [
  [0,0,1,0,1,1,1,1,1,0,0,1,1,1,1,0,0,1,1,1,1,0,0,0,0,1,1,0,1,1,1,1,1,0,0,1,1,1,1,0,0,1,1,1,1,0,1,1,1,1,1,0,1,1,1,1,1,0,0,1,1,1,1,0,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,1],
  [0,0,0,1,2,1,3,2,3,2,3,1,2,3,1,0,2,3,2,2,0,3,3,0,3,3,0,3,3,3,0,3,0,1,3,1,3,1,2,2,2,1,2,2,3,2,2,0,3,2,0,0,1,1,2,0,1,0,1,0,1,3,1,0,1,0,1,2,1,0,3,3,0,3,3,2,2,2,0,1,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,2,2,1,3,2,1,3,2,1,2,2,3,3,3,2,0,0,0,0,0,0,3,3,2,3,3,1,1,2,2,2,2,3,3,3,1,1,1,1,1,3,1,1,2,1,2,3,1,1,1,1,1,2,2,1,3,3,1,2,2,3,3,2]
  ]

theorem lower4_81 : Generator 4 81 5 58 rowsL4_81 rowsR4_81 :=
  check_sound rules4 (by decide) (by decide +kernel)
    (by unfold validRows; decide +kernel) (by unfold validRows; decide +kernel)
    (by decide +kernel)

def rowsL5_59 : Block := [
  [1,0,0,0,4,0,2,1,2,1,0,4,2,0,0,0,1,2,2,0,3,4,4,3,3,1,2,4,0,2,0,3,1,2,3,1,0,1,1,3,3,0,2,4,1,2,1,0,4,2,1,1,4,4,2,4,0,4,4],
  [0,1,0,0,2,0,0,3,3,2,3,3,2,1,3,3,4,4,2,0,0,4,4,4,4,3,0,0,1,0,1,3,4,3,3,3,3,2,2,1,2,3,1,4,2,1,3,2,4,4,3,2,4,3,4,4,1,1,4]
  ]

def rowsR5_59 : Block := [
  [0,0,1,0,1,0,1,0,3,1,0,1,0,0,2,1,4,1,0,3,3,4,1,3,0,2,2,3,4,2,3,1,3,4,4,4,2,0,2,1,3,2,1,2,3,3,1,0,2,0,4,3,0,4,4,1,3,0,3],
  [0,0,0,1,3,0,3,1,0,2,4,4,2,4,3,2,4,0,4,3,3,0,0,3,1,2,4,1,0,2,4,3,1,3,2,1,1,3,0,4,0,3,1,4,4,3,3,2,0,0,3,4,2,0,2,1,3,0,1],
  [0,0,0,0,0,1,2,4,3,1,4,3,1,2,4,4,3,1,2,4,1,2,4,3,1,2,4,3,1,2,1,2,4,3,1,3,1,2,4,3,0,0,0,0,0,2,4,3,1,2,2,4,3,1,2,3,1,2,4]
  ]

theorem lower5_59 : Generator 5 59 5 44 rowsL5_59 rowsR5_59 :=
  check_sound rules5 (by decide) (by decide +kernel)
    (by unfold validRows; decide +kernel) (by unfold validRows; decide +kernel)
    (by decide +kernel)

/- The coefficient test also distinguishes all input messages. The finite
   identities here cover the two levels of addition in the split matrix. -/

structure DeltaRules (q : Nat) : Prop where
  pos : 0 < q
  zero : minus q 0 0 = 0
  digit : ∀ a b : Fin q, minus q a.val b.val < q ∧
    (a.val ≠ b.val → minus q a.val b.val ≠ 0)
  step : ∀ a b c x y : Fin q,
    plus q (times q a.val c.val) x.val < q ∧
    plus q (times q b.val c.val) y.val < q ∧
    plus q (times q (minus q a.val b.val) c.val) (minus q x.val y.val) =
      minus q (plus q (times q a.val c.val) x.val) (plus q (times q b.val c.val) y.val)
  cancel : ∀ x y u v : Fin q,
    plus q x.val u.val = plus q y.val v.val →
    plus q (minus q x.val y.val) (minus q u.val v.val) = 0

theorem delta3 : DeltaRules 3 := by constructor <;> decide +kernel
theorem delta4 : DeltaRules 4 := by constructor <;> decide +kernel
theorem delta5 : DeltaRules 5 := by constructor <;> decide +kernel

theorem block_difference {q n : Nat} (laws : DeltaRules q) (g : Block) :
    validRows q n g → ∀ xs ys, message q g xs → message q g ys →
    ∃ zs, message q g zs ∧ (xs ≠ ys → active zs = true) ∧
      ∀ i, i < n → linear q g xs i < q ∧ linear q g ys i < q ∧
        linear q g zs i = minus q (linear q g xs i) (linear q g ys i) := by
  induction g with
  | nil =>
    intro _ xs ys hx hy
    have ex : xs = [] := List.eq_nil_of_length_eq_zero hx.1
    have ey : ys = [] := List.eq_nil_of_length_eq_zero hy.1
    subst xs
    subst ys
    exact ⟨[], hx, fun h => False.elim (h rfl), fun _ _ => ⟨laws.pos, laws.pos, laws.zero.symm⟩⟩
  | cons r rs ih =>
    intro hg xs ys hx hy
    cases xs with
    | nil =>
      have e := hx.1
      simp at e
    | cons a xs =>
      cases ys with
      | nil =>
        have e := hy.1
        simp at e
      | cons b ys =>
        have ha : a < q := hx.2 a (by simp)
        have hb : b < q := hy.2 b (by simp)
        have hr := hg r (by simp)
        have hrows : validRows q n rs :=
          fun s h => hg s (List.mem_cons_of_mem _ h)
        have mx : message q rs xs :=
          ⟨Nat.succ.inj hx.1, fun t ht => hx.2 t (List.mem_cons_of_mem _ ht)⟩
        have my : message q rs ys :=
          ⟨Nat.succ.inj hy.1, fun t ht => hy.2 t (List.mem_cons_of_mem _ ht)⟩
        obtain ⟨zs, mz, az, ez⟩ := ih hrows xs ys mx my
        have digit := laws.digit ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨minus q a b :: zs, ?_, ?_, ?_⟩
        · refine ⟨congrArg Nat.succ mz.1, ?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with e | h
          · subst t
            exact digit.1
          · exact mz.2 t h
        · intro ne
          change ((minus q a b != 0) || active zs) = true
          apply Bool.or_eq_true_iff.mpr
          by_cases e : a = b
          · exact Or.inr (az (fun h => ne (by rw [e, h])))
          · have hd : minus q a b ≠ 0 := digit.2 e
            exact Or.inl (by simp [hd])
        · intro i hi
          have hlen : i < r.length := by rw [hr.1]; exact hi
          have hc : r.getD i 0 < q := by
            rw [← List.getElem_eq_getD (h := hlen)]
            exact hr.2 _ (List.getElem_mem hlen)
          obtain ⟨hxi, hyi, hzi⟩ := ez i hi
          simp only [linear, hzi]
          exact laws.step ⟨a, ha⟩ ⟨b, hb⟩ ⟨r.getD i 0, hc⟩
            ⟨linear q rs xs i, hxi⟩ ⟨linear q rs ys i, hyi⟩

theorem weight_zero (n : Nat) : ∀ v : Nat → Nat, (∀ i, i < n → v i = 0) →
    weight n v = 0 := by
  induction n with
  | zero => intro v _; rfl
  | succ n ih =>
    intro v h
    rw [weight, ite_eq_left (h 0 (by omega)), Nat.zero_add]
    exact ih _ (fun i hi => h (i+1) (by omega))

theorem generator_injective {q n k d : Nat} {g h : Block} (laws : DeltaRules q)
    (code : Generator q n k d g h) (hd : 0 < d) {xs ys us vs : List Nat}
    (hx : message q g xs) (hy : message q g ys) (hu : message q h us) (hv : message q h vs)
    (same : ∀ i, i < n →
      plus q (linear q g xs i) (linear q h us i) = plus q (linear q g ys i) (linear q h vs i)) :
    xs = ys ∧ us = vs := by
  obtain ⟨zs, hz, az, ez⟩ := block_difference laws g code.2.1 xs ys hx hy
  obtain ⟨ws, hw, aw, ew⟩ := block_difference laws h code.2.2.1 us vs hu hv
  have zeroWeight : weight n (fun i => plus q (linear q g zs i) (linear q h ws i)) = 0 := by
    apply weight_zero
    intro i hi
    obtain ⟨xi, yi, zi⟩ := ez i hi
    obtain ⟨ui, vi, wi⟩ := ew i hi
    rw [zi, wi]
    exact laws.cancel ⟨_, xi⟩ ⟨_, yi⟩ ⟨_, ui⟩ ⟨_, vi⟩ (same i hi)
  have no : (active zs || active ws) = true → False := by
    intro a
    have low := code.2.2.2 zs ws hz hw a
    rw [zeroWeight] at low
    omega
  by_cases xeq : xs = ys
  · by_cases ueq : us = vs
    · exact ⟨xeq, ueq⟩
    · exact False.elim (no (Bool.or_eq_true_iff.mpr (Or.inr (aw ueq))))
  · exact False.elim (no (Bool.or_eq_true_iff.mpr (Or.inl (az xeq))))

theorem weaken_distance {q n k d e : Nat} {g h : Block} (code : Generator q n k d g h)
    (hle : e ≤ d) : Generator q n k e g h := by
  refine ⟨code.1, code.2.1, code.2.2.1, ?_⟩
  intro xs ys hx hy a
  exact Nat.le_trans hle (code.2.2.2 xs ys hx hy a)

theorem at35 : Generator 3 57 6 35 rowsL3_57 rowsR3_57 :=
  weaken_distance lower3_57 (by decide)

theorem at68 : Generator 3 108 7 68 rowsL3_108 rowsR3_108 :=
  weaken_distance lower3_108 (by decide)

theorem at70 : Generator 3 111 7 70 rowsL3_111 rowsR3_111 :=
  weaken_distance lower3_111 (by decide)

end OptimalCodeCerts.Small

/- Each endpoint pairs an actual construction with the adjacent exclusion.
   The upper statements use message spaces, sparse binary supports or
   quaternary check spaces according to the certificate. -/
namespace OptimalCodeCerts.Endpoints

def Excluded {q : Nat} [NeZero q] (F : Alphabet q) (n k d : Nat) : Prop :=
  ∀ (X : Type) (M : Messages F X) (G : Matrix M), ¬ Code G n k d

def NoCheck4 (n r : Nat) : Prop :=
  ∀ (X : Type) (M : Messages gf4 X) (G : Matrix M),
    G.length = n → M.points.length = 4^r → (∃ x, weight G x = 0) → ¬ Walsh.ShortFree G

theorem binary124 :
    Parity.Matrix 2 124 110 5 (Parity.binary (Parity.column 14 Parity.h124)) ∧
    ∀ h : Nat → Nat, (∀ i, i < 124 → h i < 2^13) → ¬ Parity.Distance 124 (Parity.binary h) 5 :=
  ⟨Parity.lower2_124, Geometry.upper2_124⟩

theorem binary125 :
    (∀ x, x < 2^14 → Parity.Image (Parity.binary (Parity.column 14 Parity.h124)) 14 x) ∧
    Parity.ExtendedDistance 124 (Parity.column 14 Parity.h124) 6 ∧
    ∀ h : Nat → Nat, (∀ i, i < 125 → h i < 2^14) → ¬ Parity.Distance 125 (Parity.binary h) 6 :=
  ⟨Parity.lower2_125.1,Parity.lower2_125.2,Geometry.upper2_125⟩

theorem quaternary59 :
    Parity.Matrix 4 59 51 5 (fun i => Parity.Orbit Parity.mulW (Parity.column 16 Parity.h59 i)) ∧
    NoCheck4 59 7 := by
  refine ⟨Parity.lower4_59,?_⟩
  intro X M G len size zero hf
  exact D44.quat_check59 G ⟨len,size,zero,hf,fun e => False.elim ((by decide : (4 : Nat) ≠ 2) e)⟩

theorem quaternary119 :
    Parity.Matrix 4 119 110 5 (fun i => Parity.Orbit Parity.mulW (Parity.column 18 Parity.h119 i)) ∧
    NoCheck4 119 8 := by
  refine ⟨Parity.lower4_119,?_⟩
  intro X M G len size zero hf
  exact D44.quat_check119 G ⟨len,size,zero,hf,fun e => False.elim ((by decide : (4 : Nat) ≠ 2) e)⟩

theorem ternary57 :
    Small.Generator 3 57 6 35 Small.rowsL3_57 Small.rowsR3_57 ∧ Excluded gf3 57 7 35 :=
  ⟨Small.at35,fun _ _ G => Records.upper3_57 G⟩

theorem ternary99 :
    Small.Generator 3 99 7 62 Small.rowsL3_99 Small.rowsR3_99 ∧ Excluded gf3 99 8 62 :=
  ⟨Small.lower3_99,fun _ _ G => Records.upper3_99 G⟩

theorem ternary108 :
    Small.Generator 3 108 7 68 Small.rowsL3_108 Small.rowsR3_108 ∧ Excluded gf3 108 8 68 :=
  ⟨Small.at68,fun _ _ G => Records.upper3_108 G⟩

theorem ternary111 :
    Small.Generator 3 111 7 70 Small.rowsL3_111 Small.rowsR3_111 ∧ Excluded gf3 111 8 70 :=
  ⟨Small.at70,fun _ _ G => Records.upper3_111 G⟩

theorem quaternary81 :
    Small.Generator 4 81 5 58 Small.rowsL4_81 Small.rowsR4_81 ∧ Excluded gf4 81 6 58 :=
  ⟨Small.lower4_81,fun _ _ G => Records.upper4_81 G⟩

theorem quinary59 :
    Small.Generator 5 59 5 44 Small.rowsL5_59 Small.rowsR5_59 ∧ Excluded gf5 59 6 44 :=
  ⟨Small.lower5_59,fun _ _ G => Records.upper5_59 G⟩

end OptimalCodeCerts.Endpoints

/-! ## Packed quaternary parity checks in the basis 1,X -/
namespace OptimalCodeCerts.Quaternary
open OptimalCodeCerts.Parity
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
abbrev Q := Fin 4

def pack (a b : Bool) : Q := Fin.ofNat 4 (a.toNat + 2*b.toNat)
def digit (x i : Nat) : Q := pack (x.testBit (2*i)) (x.testBit (2*i+1))

theorem digit_zero (i : Nat) : digit 0 i = 0 := by
  simp only [digit,Nat.zero_testBit] <;> rfl

theorem digit_add (x y i : Nat) : digit (x ^^^ y) i = gf4.plus (digit x i) (digit y i) := by
  simp only [digit,Nat.testBit_xor]
  exact (show ∀ a b c d : Bool, pack (a ^^ b) (c ^^ d) =
    gf4.plus (pack a c) (pack b d) by decide)
    (x.testBit (2*i)) (y.testBit (2*i)) (x.testBit (2*i+1)) (y.testBit (2*i+1))

theorem digit_detect {x : Nat} (e : ∀ i, digit x i = 0) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have bits := (show ∀ a b : Bool, pack a b = 0 → a = false ∧ b = false by decide)
    (x.testBit (2*(j/2))) (x.testBit (2*(j/2)+1)) (e (j/2))
  rw [Nat.zero_testBit]
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with h | h
  · exact (congrArg (Nat.testBit x) h).trans bits.1
  · exact (congrArg (Nat.testBit x) h).trans bits.2

def Fits (r x : Nat) : Prop := ∀ i, r ≤ i → digit x i = 0

theorem fits {x r : Nat} (h : x < 4^r) : Fits r x := by
  have t : x < 2^(2*r) := by rw [Nat.pow_mul]; exact h
  have b (j : Nat) (hj : 2*r ≤ j) : x.testBit j = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) hj))
  intro i hi
  rw [digit,b (2*i) (by omega),b (2*i+1) (by omega)] <;> rfl

theorem maskOdd (i : Nat) : (0x15555 : Nat).testBit (2*i+1) = false := by
  by_cases h : i < 9
  · exact (show ∀ j : Fin 9, (0x15555 : Nat).testBit (2*j.val+1) = false by decide) ⟨i,h⟩
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x15555 < 2^17)
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem digit_rotate (x i : Nat) : digit (mulW x) i =
    if (0x15555 : Nat).testBit (2*i) then gf4.mul 2 (digit x i) else 0 := by
  have lo : (mulW x).testBit (2*i) =
      (x.testBit (2*i+1) && (0x15555 : Nat).testBit (2*i)) := by
    cases i with
    | zero =>
      simp only [mulW,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft] <;> simp
    | succ k =>
      have d : 2*(k+1) - 1 = 2*k+1 := by omega
      simp only [mulW,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft,d,maskOdd,Nat.add_comm 1 (2*(k+1))] <;> simp
  have hi : (mulW x).testBit (2*i+1) =
      ((x.testBit (2*i) && (0x15555 : Nat).testBit (2*i)) ^^
       (x.testBit (2*i+1) && (0x15555 : Nat).testBit (2*i))) := by
    simp only [mulW,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft,maskOdd,show 2*i+1 ≥ 1 by omega,
      show 2*i+1-1 = 2*i by omega,Nat.add_comm 1 (2*i)] <;> simp
  rw [digit,lo,hi]
  exact (show ∀ a b m : Bool, pack (b && m) ((a && m) ^^ (b && m)) =
    (if m then gf4.mul 2 (pack a b) else 0) by decide)
    (x.testBit (2*i)) (x.testBit (2*i+1)) ((0x15555 : Nat).testBit (2*i))

theorem rotate_fits {r x : Nat} (w : Fits r x) : Fits r (mulW x) := by
  intro i hi
  rw [digit_rotate,w i hi,gf4.mulZero] <;> split <;> rfl

theorem low_rotate (x i : Nat) (hi : i < 9) :
    digit (mulW x) i = gf4.mul 2 (digit x i) := by
  have b : (0x15555 : Nat).testBit (2*i) = true :=
    (show ∀ j : Fin 9, (0x15555 : Nat).testBit (2*j.val) = true by decide) ⟨i,hi⟩
  rw [digit_rotate,ite_eq_left b]

theorem scaled {r x : Nat} (hr : r ≤ 9) (w : x < 4^r) (a : Q) (ha : a ∈ gf4.units) :
    ∃ y, Orbit mulW x y ∧ Fits r y ∧ ∀ i, i < r → digit y i = gf4.mul a (digit x i) := by
  change a ∈ [1,2,3] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨x,Or.inl rfl,fits w,fun i _ => (gf4.mulOne _).symm⟩
  · exact ⟨mulW x,Or.inr (Or.inl rfl),rotate_fits (fits w),fun i hi =>
      low_rotate x i (by omega)⟩
  · refine ⟨mulW (mulW x),Or.inr (Or.inr rfl),rotate_fits (rotate_fits (fits w)),?_⟩
    intro i hi
    rw [low_rotate (mulW x) i (by omega),low_rotate x i (by omega)]
    exact (show ∀ b : Q, gf4.mul 2 (gf4.mul 2 b) = gf4.mul 3 b by decide) _

variable {X : Type}

def four (s : List X) : List (X × Q) := s.flatMap (fun x => [(x,0),(x,1),(x,2),(x,3)])

theorem tags (b : Q) : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 :=
  (show ∀ a : Q, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by decide) b

theorem four_cons (x : X) (s : List X) :
    four (x::s) = (x,0)::(x,1)::(x,2)::(x,3)::four s := rfl

theorem four_mem (s : List X) (x : X) (a : Q) : (x,a) ∈ four s ↔ x ∈ s := by
  unfold four
  constructor
  · intro h
    obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact hy
  · intro h
    refine List.mem_flatMap.mpr ⟨x,h,?_⟩
    rcases tags a with rfl | rfl | rfl | rfl <;> simp

theorem four_unique {s : List X} (h : s.Nodup) : (four s).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp h
    simp only [four_cons,List.nodup_cons,List.mem_cons,Prod.mk.injEq,four_mem]
    simp [hx,ih hs,show (0 : Q) ≠ 1 by decide,show (0 : Q) ≠ 2 by decide,
      show (0 : Q) ≠ 3 by decide,show (1 : Q) ≠ 2 by decide,show (1 : Q) ≠ 3 by decide,
      show (2 : Q) ≠ 3 by decide]

theorem shift_four (f : Q → Int) (a : Q) :
    f (gf4.plus 0 a)+(f (gf4.plus 1 a)+(f (gf4.plus 2 a)+f (gf4.plus 3 a))) =
    f 0+(f 1+(f 2+f 3)) := by
  rcases tags a with rfl | rfl | rfl | rfl
  · rfl
  · change f 1+(f 0+(f 3+f 2)) = _
    omega
  · change f 2+(f 3+(f 0+f 1)) = _
    omega
  · change f 3+(f 2+(f 1+f 0)) = _
    omega

def extendSpace (N : Messages gf4 X) : Messages gf4 (X × Q) where
  points := four N.points
  unique := four_unique N.unique
  full := fun x => (four_mem _ x.1 x.2).mpr (N.full _)
  move := fun x y a => (N.move x.1 y.1 a,gf4.plus x.2 (gf4.mul a y.2))
  invariant := by
    intro f v a
    have expand (g : X × Q → Int) : total (four N.points) g =
        total N.points (fun x => g (x,0)+(g (x,1)+(g (x,2)+g (x,3)))) := by
      simp only [four,total_flat,total_cons,total_nil,Int.add_zero]
    rw [expand,expand,← N.invariant (fun x => f (x,0)+(f (x,1)+(f (x,2)+f (x,3)))) v.1 a]
    apply total_congr
    intro x _
    exact shift_four (fun b => f (N.move x v.1 a,b)) (gf4.mul a v.2)

def V : Nat → Type
  | 0 => Unit
  | r+1 => V r × Q

def space : (r : Nat) → Messages gf4 (V r)
  | 0 => { points := [()]
           unique := by
             show List.Nodup [(() : Unit)]
             decide
           full := by
             intro x
             show x ∈ [(() : Unit)]
             cases x
             decide
           move := fun _ _ _ => ()
           invariant := by intro f v a; rfl }
  | r+1 => extendSpace (space r)

theorem four_len (s : List X) : (four s).length = s.length*4 := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [four_cons,List.length_cons]; omega

theorem size (r : Nat) : (space r).points.length = 4^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (four (space r).points).length = _
    rw [four_len,ih,Nat.pow_succ]

def liftForm {N : Messages gf4 X} (g : Form N) (b : Q) : Form (extendSpace N) where
  val := fun x => gf4.plus (g.val x.1) (gf4.mul b x.2)
  linear := by
    intro x v a
    change gf4.plus (g.val (N.move x.1 v.1 a)) (gf4.mul b (gf4.plus x.2 (gf4.mul a v.2))) =
      gf4.plus (gf4.plus (g.val x.1) (gf4.mul b x.2))
        (gf4.mul a (gf4.plus (g.val v.1) (gf4.mul b v.2)))
    rw [g.linear,gf4.scale b,gf4.scalars b a,gf4.mixAdd,gf4.scale a]

def dot : (r : Nat) → Nat → Form (space r)
  | 0, _ => origin _
  | r+1, h => liftForm (dot r h) (digit h r)

def unitVec : (r : Nat) → Nat → V r
  | 0, _ => ()
  | r+1, i => (unitVec r i, if i = r then 1 else 0)

theorem dot_unit (r h i : Nat) : (dot r h).val (unitVec r i) =
    if i < r then digit h i else 0 := by
  induction r with
  | zero => rw [ite_eq_right (by omega : ¬ i < 0)] <;> rfl
  | succ r ih =>
    change gf4.plus ((dot r h).val (unitVec r i))
      (gf4.mul (digit h r) (if i = r then 1 else 0)) = _
    rw [ih]
    by_cases e : i = r
    · subst i
      rw [ite_eq_right (by omega : ¬ r < r),ite_eq_left (Eq.refl r),ite_eq_left (by omega : r < r+1),gf4.zeroAdd]
      exact (show ∀ b : Q, gf4.mul b 1 = b by decide) _
    · rw [ite_eq_right e,gf4.mulZero,gf4.addZero]
      by_cases l : i < r
      · rw [ite_eq_left l,ite_eq_left (by omega : i < r+1)]
      · rw [ite_eq_right l,ite_eq_right (by omega : ¬ i < r+1)]

def columns (r : Nat) (h : Nat → Nat) (i : Nat) : Nat → OptimalCodeCerts.Matrix (space r)
  | 0 => []
  | m+1 => dot r (h i) :: columns r h (i+1) m

theorem shape (r : Nat) (h : Nat → Nat) (m i : Nat) :
    (columns r h i m).length = m ∧ weight (columns r h i m) (unitVec r r) = 0 := by
  induction m generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (i+1)
    rw [columns,List.length_cons,a,weight_cons,b,dot_unit,ite_eq_right (by omega : ¬ r < r)]
    exact ⟨rfl,rfl⟩

def H (h : Nat → Nat) (i : Nat) := Orbit mulW (h i)

theorem skipIndex {n i : Nat} {h : Nat → Nat} (xs : List Nat)
    (s : Supported n (H h) (i+1) xs) : Supported n (H h) i xs := by
  cases xs with
  | nil => exact True.intro
  | cons x xs =>
    obtain ⟨k,a,b,c,t⟩ := s
    exact ⟨k,by omega,b,c,t⟩

def Realizes (n r i j : Nat) (h : Nat → Nat) (g : Form (space r)) : Prop :=
  ∃ xs, Supported n (H h) i xs ∧ xs.length = j ∧ Fits r (syndrome xs) ∧
    ∀ t, t < r → g.val (unitVec r t) = digit (syndrome xs) t

theorem empty {n r i : Nat} {h : Nat → Nat} : Realizes n r i 0 h (origin _) := by
  refine ⟨[],True.intro,rfl,fun t _ => digit_zero t,?_⟩
  intro t _
  exact (digit_zero t).symm

theorem witness {n r : Nat} {h : Nat → Nat} (hr : r ≤ 9) (w : ∀ i, i < n → h i < 4^r)
    (m : Nat) : ∀ i j, i+m = n → ∀ g, g ∈ sphere (columns r h i m) j → Realizes n r i j h g := by
  induction m with
  | zero =>
    intro i j _ g hg
    rw [columns,sphere] at hg
    split at hg
    · rename_i e
      subst j
      rw [List.mem_singleton.mp hg]
      exact empty
    · simp at hg
  | succ m ih =>
    intro i j top g hg
    cases j with
    | zero =>
      rw [sphere_zero] at hg
      rw [List.mem_singleton.mp hg]
      exact empty
    | succ j =>
      rw [columns,sphere] at hg
      rcases List.mem_append.mp hg with e | e
      · obtain ⟨xs,s,l,b,v⟩ := ih (i+1) (j+1) (by omega) g e
        exact ⟨xs,skipIndex _ s,l,b,v⟩
      · obtain ⟨f,hf,mem⟩ := List.mem_flatMap.mp e
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
        obtain ⟨y,hy,wy,v'⟩ := scaled hr (w i (by omega)) a ha
        obtain ⟨xs,s,l,b,v⟩ := ih (i+1) j (by omega) f hf
        refine ⟨y::xs,⟨i,by omega,by omega,hy,s⟩,by rw [List.length_cons,l],?_,?_⟩
        · intro t ht
          rw [syndrome,digit_add,wy t ht,b t ht,gf4.addZero]
        · intro t ht
          change gf4.plus (f.val (unitVec r t)) (gf4.mul a ((dot r (h i)).val (unitVec r t))) = _
          rw [v t ht,dot_unit,ite_eq_left ht,syndrome,digit_add,v' t ht,gf4.comm]

theorem checks {n r : Nat} {h : Nat → Nat} (hr : r ≤ 9) (w : ∀ i, i < n → h i < 4^r)
    (d : Distance n (H h) 5) : D44.Check (columns r h 0 n) n (4^r) := by
  obtain ⟨a,b⟩ := shape r h n 0
  refine ⟨a,size r,⟨unitVec r r,b⟩,?_,?_⟩
  · intro j lo hi
    unfold B
    have e : total (sphere (columns r h 0 n) j) vanishes =
        total (sphere (columns r h 0 n) j) (fun _ => 0) := by
      apply total_congr
      intro g hg
      unfold vanishes
      apply ite_eq_right
      intro hzero
      obtain ⟨xs,s,l,bx,v⟩ := witness hr w n 0 j (Nat.zero_add n) g hg
      have z : syndrome xs = 0 := by
        apply digit_detect
        intro i
        by_cases u : i < r
        · rw [← v i u]
          exact of_decide_eq_true (List.all_eq_true.mp hzero (unitVec r i) ((space r).full (unitVec r i)))
        · exact bx i (by omega)
      have bad := d xs s z (by omega)
      omega
    rw [e,total_const,Int.mul_zero]
  · intro eq
    exact False.elim ((by decide : (4 : Nat) ≠ 2) eq)

theorem upper4_59 (h : Nat → Nat) (w : ∀ i, i < 59 → h i < 4^7) :
    ¬ Distance 59 (fun i => Orbit mulW (h i)) 5 := by
  intro d
  exact D44.quat_check59 (columns 7 h 0 59) (checks (by decide : 7 ≤ 9) w d)

theorem upper4_119 (h : Nat → Nat) (w : ∀ i, i < 119 → h i < 4^8) :
    ¬ Distance 119 (fun i => Orbit mulW (h i)) 5 := by
  intro d
  exact D44.quat_check119 (columns 8 h 0 119) (checks (by decide : 8 ≤ 9) w d)

end OptimalCodeCerts.Quaternary


/- Select leading rows from each generator block. Unused coefficients
   are set to zero, allowing the same construction at every lower rank. -/
namespace OptimalCodeCerts.Realization
open OptimalCodeCerts.Small
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {q : Nat} [NeZero q] {F : Alphabet q} {X Y : Type}

structure Matching (F : Alphabet q) : Prop where
  add : ∀ a b, (F.plus a b).val = Small.plus q a.val b.val
  mul : ∀ a b, (F.mul b a).val = Small.times q a.val b.val
  translate : ∀ b, ((0 :: F.units).map (fun x => F.plus x b)).Perm (0 :: F.units)

theorem match3 : Matching gf3 := by constructor <;> decide +kernel
theorem match4 : Matching gf4 := by constructor <;> decide +kernel
theorem match5 : Matching gf5 := by constructor <;> decide +kernel

def letter (h : Matching F) : Messages F (Fin q) where
  points := 0 :: F.units
  unique := F.distinct
  full := F.all
  move := fun x y a => F.plus x (F.mul a y)
  invariant := by
    intro f v a
    rw [← total_map (0 :: F.units) (fun x => F.plus x (F.mul a v)) f]
    have p := (h.translate (F.mul a v)).map f
    exact p.foldr_eq' (f := fun x y : Int => x+y) (fun x _ y _ z => by omega) 0

def pairs (s : List X) (t : List Y) : List (X × Y) :=
  s.flatMap (fun x => t.map (fun y => (x,y)))

theorem pairs_unique {s : List X} {t : List Y} (hs : s.Nodup) (ht : t.Nodup) :
    (pairs s t).Nodup := by
  unfold pairs List.Nodup
  unfold List.Nodup at hs ht
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ ht
    intro a b ne e
    exact ne (congrArg Prod.snd e)
  · refine List.Pairwise.imp ?_ hs
    intro a b ne x hx y hy e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst e)

theorem pairs_size (s : List X) (t : List Y) :
    (pairs s t).length = s.length * t.length := by
  unfold pairs
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

def both (M : Messages F X) (N : Messages F Y) : Messages F (X × Y) where
  points := pairs M.points N.points
  unique := pairs_unique M.unique N.unique
  full := by
    rintro ⟨x,y⟩
    unfold pairs
    exact List.mem_flatMap.mpr ⟨x, M.full x, List.mem_map.mpr ⟨y, N.full y, rfl⟩⟩
  move := fun x v a => (M.move x.1 v.1 a, N.move x.2 v.2 a)
  invariant := by
    intro f v a
    simp only [pairs, total_flat, total_map]
    have inner (x : X) : total N.points (fun y => f (M.move x v.1 a, N.move y v.2 a)) =
        total N.points (fun y => f (M.move x v.1 a, y)) :=
      N.invariant (fun y => f (M.move x v.1 a, y)) v.2 a
    simp only [inner]
    exact M.invariant (fun x => total N.points (fun y => f (x,y))) v.1 a

def fuse {M : Messages F X} {N : Messages F Y} (t : Fin q)
    (g : Form M) (h : Form N) : Form (both M N) where
  val := fun x => F.plus (F.mul t (g.val x.1)) (h.val x.2)
  linear := by
    intro x v a
    change F.plus (F.mul t (g.val (M.move x.1 v.1 a))) (h.val (N.move x.2 v.2 a)) = _
    rw [g.linear, h.linear, F.scale t, F.scalars t a, F.mixAdd, F.scale a]

def readLetter (h : Matching F) : Form (letter h) where
  val := fun x => x
  linear := by intro x v a; rfl

structure Model (F : Alphabet q) (n r : Nat) (g : Block) where
  Carrier : Type
  space : Messages F Carrier
  card : space.points.length = q^r
  data : Carrier → List Nat
  valid : ∀ x, message q g (data x)
  base : Carrier
  detects : ∀ x, x ≠ base → active (data x) = true
  col : Nat → Form space
  value : ∀ i, i < n → ∀ x, ((col i).val x).val = Small.linear q g (data x) i
  zero : ∀ i, (col i).val base = 0

def trivialSpace (F : Alphabet q) : Messages F Unit where
  points := [()]
  unique := by simp
  full := by intro x; cases x; simp
  move := fun _ _ _ => ()
  invariant := by intro f v a; rfl

omit [NeZero q] in
theorem zero_input (g : Block) (i : Nat) :
    Small.linear q g (List.replicate g.length 0) i = 0 := by
  induction g with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons, List.replicate_succ, Small.linear, ih]
    by_cases e : q = 4 <;> simp [Small.plus, Small.times, e]

def emptyModel (F : Alphabet q) (n : Nat) (g : Block) : Model F n 0 g where
  Carrier := Unit
  space := trivialSpace F
  card := rfl
  data := fun _ => List.replicate g.length 0
  valid := by
    intro x
    refine ⟨List.length_replicate, ?_⟩
    intro a ha
    have e : a = 0 := (List.mem_replicate.mp ha).2
    rw [e]
    exact Nat.pos_of_ne_zero (NeZero.ne q)
  base := ()
  detects := by intro x h; cases x; exact False.elim (h rfl)
  col := fun _ => origin _
  value := by intro i _ _; exact (zero_input (q := q) g i).symm
  zero := by intro i; rfl

def extendModel (h : Matching F) {n r : Nat} {g : Block} (B : Model F n r g)
    (u : List Nat) (hu : u.length = n ∧ ∀ a ∈ u, a < q) : Model F n (r+1) (u::g) where
  Carrier := Fin q × B.Carrier
  space := both (letter h) B.space
  card := by
    change (pairs (0 :: F.units) B.space.points).length = q^(r+1)
    rw [pairs_size, List.length_cons, F.size, B.card, Nat.pow_succ, Nat.mul_comm]
  data := fun x => x.1.val :: B.data x.2
  valid := by
    intro x
    refine ⟨congrArg Nat.succ (B.valid x.2).1, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with e | e
    · subst a
      exact x.1.isLt
    · exact (B.valid x.2).2 a e
  base := (0, B.base)
  detects := by
    rintro ⟨a,x⟩ ne
    change ((a.val != 0) || active (B.data x)) = true
    by_cases e : a = 0
    · exact Bool.or_eq_true_iff.mpr (Or.inr (B.detects x (fun ex => ne (by rw [e,ex]))))
    · have hv : a.val ≠ 0 := fun hz => e (Fin.val_eq_zero_iff.mp hz)
      simp [hv]
  col := fun i => fuse (Fin.ofNat q (u.getD i 0)) (readLetter h) (B.col i)
  value := by
    intro i hi x
    have hl : i < u.length := by rw [hu.1]; exact hi
    have hu' : u.getD i 0 < q := by
      rw [← List.getElem_eq_getD (h := hl)]
      exact hu.2 _ (List.getElem_mem hl)
    change (F.plus (F.mul (Fin.ofNat q (u.getD i 0)) x.1) ((B.col i).val x.2)).val =
      Small.linear q (u::g) (x.1.val :: B.data x.2) i
    rw [Small.linear, h.add, h.mul, Fin.val_ofNat, Nat.mod_eq_of_lt hu', B.value i hi]
  zero := by
    intro i
    change F.plus (F.mul (Fin.ofNat q (u.getD i 0)) 0) ((B.col i).val B.base) = 0
    rw [F.mulZero, B.zero, F.addZero]

theorem realize (h : Matching F) (n r : Nat) : ∀ g : Block,
    validRows q n g → r ≤ g.length → Nonempty (Model F n r g) := by
  induction r with
  | zero => intro g _ _; exact ⟨emptyModel F n g⟩
  | succ r ih =>
    intro g hg hr
    cases g with
    | nil => simp at hr
    | cons u g =>
      have hv : validRows q n g := fun v hV => hg v (List.mem_cons_of_mem _ hV)
      obtain ⟨B⟩ := ih g hv (Nat.le_of_succ_le_succ hr)
      exact ⟨extendModel h B u (hg u (by simp))⟩

variable {M : Messages F X}

def columns : Nat → (Nat → Form M) → Matrix M
  | 0, _ => []
  | n+1, f => f 0 :: columns n (fun i => f (i+1))

theorem column_count (n : Nat) : ∀ f : Nat → Form M, (columns n f).length = n := by
  induction n with
  | zero => intro f; rfl
  | succ n ih => intro f; rw [columns, List.length_cons, ih]

theorem read_weight (n : Nat) (x : X) :
    ∀ (f : Nat → Form M) (v : Nat → Nat), (∀ i, i < n → ((f i).val x).val = v i) →
      OptimalCodeCerts.weight (columns n f) x = Small.weight n v := by
  induction n with
  | zero => intro f v _; rfl
  | succ n ih =>
    intro f v h
    have e : (f 0).val x = 0 ↔ v 0 = 0 := by
      rw [← h 0 (by omega), Fin.val_eq_zero_iff]
    rw [columns, OptimalCodeCerts.weight_cons, Small.weight,
      ih (fun i => f (i+1)) (fun i => v (i+1)) (fun i hi => h (i+1) (by omega))]
    simp only [nz, e]

theorem realize_code (h : Matching F) {n k d r : Nat} {g j : Small.Block}
    (c : Small.Generator q n k d g j) (hd : 0 < d) (hr : r ≤ k) :
    ∃ (X : Type) (M : Messages F X) (G : Matrix M), Code G n r d := by
  let a := min r g.length
  let b := r - a
  have hk := c.1
  have ha : a ≤ g.length := Nat.min_le_right _ _
  have hb : b ≤ j.length := by dsimp [b,a]; omega
  have hab : a + b = r := by dsimp [b,a]; omega
  obtain ⟨L⟩ := realize h n a g c.2.1 ha
  obtain ⟨R⟩ := realize h n b j c.2.2.1 hb
  let N := both L.space R.space
  let f : Nat → Form N := fun i => fuse 1 (L.col i) (R.col i)
  let z : L.Carrier × R.Carrier := (L.base,R.base)
  have baseWeight : OptimalCodeCerts.weight (columns n f) z = 0 := by
    have e : ∀ i, i < n → ((f i).val z).val = 0 := by
      intro i _
      change (F.plus (F.mul 1 ((L.col i).val L.base)) ((R.col i).val R.base)).val = 0
      rw [F.mulOne, L.zero, R.zero, F.addZero] <;> rfl
    exact (read_weight n z f (fun _ => 0) e).trans (Small.weight_zero n _ (fun _ _ => rfl))
  have lower (x : L.Carrier × R.Carrier) (hx : x ≠ z) :
      d ≤ OptimalCodeCerts.weight (columns n f) x := by
    have live : (active (L.data x.1) || active (R.data x.2)) = true := by
      apply Bool.or_eq_true_iff.mpr
      by_cases e : x.1 = L.base
      · apply Or.inr
        apply R.detects
        intro eq
        apply hx
        change (x.1,x.2) = (L.base,R.base)
        rw [e,eq]
      · exact Or.inl (L.detects x.1 e)
    let v := fun i => Small.plus q (Small.linear q g (L.data x.1) i)
      (Small.linear q j (R.data x.2) i)
    have e : ∀ i, i < n → ((f i).val x).val = v i := by
      intro i hi
      change (F.plus (F.mul 1 ((L.col i).val x.1)) ((R.col i).val x.2)).val =
        Small.plus q (Small.linear q g (L.data x.1) i) (Small.linear q j (R.data x.2) i)
      rw [F.mulOne, h.add, L.value i hi, R.value i hi]
    rw [read_weight n x f v e]
    exact c.2.2.2 _ _ (L.valid x.1) (R.valid x.2) live
  refine ⟨_, N, columns n f, column_count n f, ?_, ?_, ?_⟩
  · change (pairs L.space.points R.space.points).length = _
    rw [pairs_size, L.card, R.card, ← Nat.pow_add, hab]
  · unfold A
    rw [total_single N.unique z (N.full z)]
    · rw [ite_eq_left baseWeight]
    · intro x _ ne
      have nzx : OptimalCodeCerts.weight (columns n f) x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hd (lower x ne))
      rw [ite_eq_right nzx]
  · intro x
    by_cases e : x = z
    · subst x
      exact Or.inl baseWeight
    · exact Or.inr (lower x e)

end OptimalCodeCerts.Realization

namespace OptimalCodeCerts.Optimum
open OptimalCodeCerts.Parity

def Maximum (possible : Nat → Prop) (k : Nat) : Prop :=
  possible k ∧ ∀ j, possible j → j ≤ k

/- A width bound specifies a parity check with at most n-k rows.
   Surjectivity is unnecessary for feasibility and was checked separately
   on the explicit unextended constructions. Multiplication by X works
   on nine quaternary digits, covering both records and all larger k. -/
def Checks (q n d : Nat) (symbols : Nat → Nat → Prop) (k : Nat) : Prop :=
  k ≤ n ∧ (q = 4 → n-k ≤ 9) ∧ ∃ h : Nat → Nat, (∀ i, i < n → h i < q^(n-k)) ∧
    Distance n (fun i => symbols (h i)) d

theorem width_max {q n k d r : Nat} {symbols : Nat → Nat → Prop}
    (hq : 1 < q) (hr : n = k+r+1) (existsK : Checks q n d symbols k)
    (no : ∀ h : Nat → Nat, (∀ i, i < n → h i < q^r) →
      ¬ Distance n (fun i => symbols (h i)) d) :
    Maximum (Checks q n d symbols) k := by
  refine ⟨existsK, ?_⟩
  rintro j ⟨_,_,h,small,dist⟩
  by_cases e : j ≤ k
  · exact e
  · have ht : n-j ≤ r := by omega
    exact False.elim (no h (fun i hi => Nat.lt_of_lt_of_le (small i hi)
      (Nat.pow_le_pow_of_le hq ht)) dist)

def bitSymbol (u x : Nat) := x = u
def appendOne (g : Nat → Nat) (i : Nat) : Nat := 2*g i+1

theorem strip_low {n i : Nat} {g : Nat → Nat} (xs : List Nat)
    (s : Supported n (binary (appendOne g)) i xs) :
    Supported n (binary g) i (xs.map (fun x => x/2)) ∧
    syndrome (xs.map (fun x => x/2)) = syndrome xs / 2 ∧
    syndrome xs % 2 = xs.length % 2 := by
  induction xs generalizing i with
  | nil => exact ⟨True.intro,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨j,l,r,hx,t⟩ := s
    change x = 2*g j+1 at hx
    obtain ⟨u,v,e⟩ := ih t
    rw [List.map_cons,syndrome,syndrome,List.length_cons]
    refine ⟨⟨j,l,r,show x/2 = g j by omega,u⟩,?_,?_⟩
    · rw [v]
      exact (Nat.xor_div_two_pow (a := x) (b := syndrome xs) (n := 1)).symm
    · rw [show (x ^^^ syndrome xs) % 2 = x%2 ^^^ syndrome xs%2 from
        Nat.xor_mod_two_pow (n := 1),e,show x%2 = 1 by omega]
      rcases (show xs.length%2 = 0 ∨ xs.length%2 = 1 by omega) with h | h
      · rw [h,show 1 ^^^ (0 : Nat) = 1 by decide]
        omega
      · rw [h,Nat.xor_self]
        omega

theorem affine_distance {n : Nat} {g : Nat → Nat} (s : Sidon n g) :
    Distance n (binary (appendOne g)) 6 := by
  intro xs sup z ne
  obtain ⟨t,u,e⟩ := strip_low xs sup
  rw [z] at u e
  have even : xs.length%2 = 0 := e.symm
  by_cases low : 6 ≤ xs.length
  · exact low
  · have len := List.length_map (as := xs) (fun x : Nat => x/2)
    exact False.elim (Geometry.short_even s _ t (by omega) (by omega) (by omega) u)

theorem k2_124 : Maximum (Checks 2 124 5 bitSymbol) 110 := by
  refine width_max (r := 13) (by decide) (by decide) ?_ Geometry.upper2_124
  exact ⟨by decide,by decide,column 14 h124,fun i hi => lower2_124.2.1 i _ hi rfl,lower2_124.2.2.2⟩

theorem k2_125 : Maximum (Checks 2 125 6 bitSymbol) 110 := by
  refine width_max (r := 14) (by decide) (by decide) ?_ Geometry.upper2_125
  refine ⟨by decide,by decide,appendOne (pointed (column 14 h124)),?_,affine_distance sidon14.1⟩
  intro i hi
  have t := sidon14.2 i hi
  change pointed (column 14 h124) i < 16384 at t
  change 2*pointed (column 14 h124) i+1 < 32768
  omega

theorem k4_59 : Maximum (Checks 4 59 5 (Orbit mulW)) 51 := by
  refine width_max (r := 7) (by decide) (by decide) ?_ Quaternary.upper4_59
  exact ⟨by decide,by decide,column 16 h59,fun i hi => lower4_59.2.1 i _ hi (Or.inl rfl),lower4_59.2.2.2⟩

theorem k4_119 : Maximum (Checks 4 119 5 (Orbit mulW)) 110 := by
  refine width_max (r := 8) (by decide) (by decide) ?_ Quaternary.upper4_119
  exact ⟨by decide,by decide,column 18 h119,fun i hi => lower4_119.2.1 i _ hi (Or.inl rfl),lower4_119.2.2.2⟩

end OptimalCodeCerts.Optimum

namespace OptimalCodeCerts.Optimum
open Realization

def Generates (q n d k : Nat) : Prop :=
  ∃ g h, Small.Generator q n k d g h

theorem generator_max {q : Nat} [NeZero q] {F : Alphabet q}
    (matchF : Matching F) {n k d : Nat} {g h : Small.Block}
    (code : Small.Generator q n k d g h) (pos : 0 < d)
    (upper : Endpoints.Excluded F n (k+1) d) : Maximum (Generates q n d) k := by
  refine ⟨⟨g,h,code⟩,?_⟩
  rintro j ⟨s,t,other⟩
  by_cases le : j ≤ k
  · exact le
  · obtain ⟨X,M,G,c⟩ := realize_code matchF other pos (show k+1 ≤ j by omega)
    exact False.elim (upper X M G c)

theorem k3_57 : Maximum (Generates 3 57 35) 6 :=
  generator_max match3 Small.at35 (by decide) Endpoints.ternary57.2

theorem k3_99 : Maximum (Generates 3 99 62) 7 :=
  generator_max match3 Small.lower3_99 (by decide) Endpoints.ternary99.2

theorem k3_108 : Maximum (Generates 3 108 68) 7 :=
  generator_max match3 Small.at68 (by decide) Endpoints.ternary108.2

theorem k3_111 : Maximum (Generates 3 111 70) 7 :=
  generator_max match3 Small.at70 (by decide) Endpoints.ternary111.2

theorem k4_81 : Maximum (Generates 4 81 58) 5 :=
  generator_max match4 Small.lower4_81 (by decide) Endpoints.quaternary81.2

theorem k5_59 : Maximum (Generates 5 59 44) 5 :=
  generator_max match5 Small.lower5_59 (by decide) Endpoints.quinary59.2

end OptimalCodeCerts.Optimum
