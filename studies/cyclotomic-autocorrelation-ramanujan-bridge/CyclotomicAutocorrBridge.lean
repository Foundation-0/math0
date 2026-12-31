import Init

/-! Finite Fourier analysis over a commutative ring with involution.
    All sums are unnormalised. The degree must act injectively for inversion. -/
namespace Bridge
open Lean.Grind
attribute [local instance] Semiring.natCast

variable {K X Y : Type} [CommRing K]

theorem add_zero_left (a : K) : 0 + a = a := by rw [Semiring.add_comm, Semiring.add_zero]

def total (xs : List X) (f : X → K) : K :=
  xs.foldr (fun x a => f x + a) 0

theorem split_sum (xs : List X) (f g : X → K) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  unfold total
  induction xs with
  | nil => simp [Semiring.add_zero]
  | cons x xs ih => simp only [List.foldr_cons, ih]; grind

theorem scale (xs : List X) (c : K) (f : X → K) :
    total xs (fun x => c * f x) = c * total xs f := by
  unfold total
  induction xs with
  | nil => simp [Semiring.mul_zero]
  | cons x xs ih => simp only [List.foldr_cons, ih, Semiring.left_distrib]

theorem right_scale (xs : List X) (c : K) (f : X → K) :
    total xs (fun x => f x * c) = total xs f * c := by
  unfold total
  induction xs with
  | nil => simp [Semiring.zero_mul]
  | cons x xs ih => simp only [List.foldr_cons, ih, Semiring.right_distrib]

theorem zeros (xs : List X) : total xs (fun _ => (0 : K)) = 0 := by
  unfold total
  induction xs <;> simp_all [Semiring.add_zero]

theorem swap (xs : List X) (ys : List Y) (f : X → Y → K) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (zeros ys).symm
  | cons x xs ih =>
    change total ys (f x) + total xs _ = total ys (fun y => f x y + total xs (fun z => f z y))
    rw [ih, split_sum]

theorem point [DecidableEq X] (xs : List X) (x : X) (f : X → K) (nd : xs.Nodup) :
    total xs (fun y => if y = x then f y else 0) = if x ∈ xs then f x else 0 := by
  induction xs with
  | nil => simp [total]
  | cons y ys ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp nd
    change (if y = x then f y else 0) + total ys _ = _
    rw [ih hn]
    by_cases e : y = x
    · subst y; simp [hy, Semiring.add_zero]
    · simp [e, Ne.symm e, add_zero_left]

structure Star (K : Type) [CommRing K] where
  bar : K → K
  zero : bar 0 = 0
  plus : ∀ x y, bar (x + y) = bar x + bar y
  times : ∀ x y, bar (x * y) = bar x * bar y
  twice : ∀ x, bar (bar x) = x

theorem Star.over (s : Star K) (xs : List X) (f : X → K) :
    s.bar (total xs f) = total xs (fun x => s.bar (f x)) := by
  unfold total
  induction xs with
  | nil => exact s.zero
  | cons x xs ih => simp only [List.foldr_cons, s.plus, ih]

variable [DecidableEq X] [DecidableEq Y]

/-- A finite abelian character table. Only the displayed laws are needed. -/
structure Table (X Y K : Type) [CommRing K] [DecidableEq X] [DecidableEq Y] extends Star K where
  xs : List X
  ys : List Y
  once : xs.Nodup
  allX : ∀ x, x ∈ xs
  idX : X
  idY : Y
  add : X → X → X
  unit : ∀ x, add x idX = x
  shift : ∀ (x : X) (f : X → K), total xs (fun t => f (add x t)) = total xs f
  chi : Y → X → K
  trivial : ∀ y, chi y idX = 1
  ratio : ∀ y x t, chi y (add x t) * bar (chi y x) = chi y t
  orth : ∀ x t, total ys (fun y => chi y x * bar (chi y t)) =
    if x = t then (xs.length : K) else 0
  mass : ∀ y, total xs (chi y) = if y = idY then (xs.length : K) else 0
  cancel : ∀ a b : K, (xs.length : K) * a = (xs.length : K) * b → a = b

namespace Table
variable (T : Table X Y K)

def ft (f : X → K) (y : Y) := total T.xs (fun x => f x * T.chi y x)
def sq (a : K) := a * T.bar a
def paf (f : X → K) (t : X) := total T.xs (fun x => f (T.add x t) * T.bar (f x))

theorem invert (f : X → K) (t : X) :
    total T.ys (fun y => T.ft f y * T.bar (T.chi y t)) = (T.xs.length : K) * f t := by
  unfold ft
  simp only [← right_scale]
  rw [swap]
  simp only [Semiring.mul_assoc, scale, T.orth]
  have aux (x : X) : f x * (if x = t then (T.xs.length : K) else 0) =
      if x = t then f x * (T.xs.length : K) else 0 := by
    split <;> simp [Semiring.mul_zero]
  simp only [aux]
  rw [point T.xs t (fun x => f x * (T.xs.length : K)) T.once, ite_eq_left (T.allX t)]
  exact CommSemiring.mul_comm _ _

theorem inject (f g : X → K) (h : ∀ y, T.ft f y = T.ft g y) : ∀ x, f x = g x := by
  intro x
  apply T.cancel
  rw [← T.invert, ← T.invert]
  simp only [h]

theorem parseval (f g : X → K) :
    total T.ys (fun y => T.ft f y * T.bar (T.ft g y)) =
      (T.xs.length : K) * total T.xs (fun x => f x * T.bar (g x)) := by
  have h (y : Y) : T.ft f y * T.bar (T.ft g y) =
      total T.xs (fun x => T.ft f y * T.bar (T.chi y x) * T.bar (g x)) := by
    change T.ft f y * T.bar (total T.xs (fun x => g x * T.chi y x)) = _
    rw [T.toStar.over, ← scale]
    apply congrArg (total T.xs)
    funext x
    rw [T.times]
    grind
  simp only [h]
  rw [swap]
  simp only [right_scale, T.invert]
  simp only [Semiring.mul_assoc, scale]

theorem power (f : X → K) (y : Y) : T.ft (T.paf f) y = T.sq (T.ft f y) := by
  unfold ft paf sq
  have h (t : X) : T.paf f t * T.chi y t =
      total T.xs (fun x => f (T.add x t) * T.bar (f x) * T.chi y t) :=
    (right_scale _ _ _).symm
  simp only [paf] at h
  simp only [h]
  rw [swap, T.toStar.over, ← scale]
  apply congrArg (total T.xs)
  funext x
  rw [T.times, ← right_scale, ← T.shift x (fun z => f z * T.chi y z * (T.bar (f x) * T.bar (T.chi y x)))]
  apply congrArg (total T.xs)
  funext t
  rw [← T.ratio y x t]
  grind

theorem quartic (f : X → K) :
    total T.ys (fun y => T.sq (T.sq (T.ft f y))) =
    (T.xs.length : K) * total T.xs (fun t => T.sq (T.paf f t)) := by
  simp only [← T.power f]
  exact T.parseval (T.paf f) (T.paf f)

def impulse (c : K) (x : X) := if x = T.idX then c else 0

theorem impulse_ft (c : K) (y : Y) : T.ft (T.impulse c) y = c := by
  have e (x : X) : T.impulse c x * T.chi y x =
      if x = T.idX then c * T.chi y x else 0 := by
    unfold impulse
    split <;> simp [Semiring.zero_mul]
  unfold ft
  simp only [e]
  rw [point T.xs T.idX (fun x => c * T.chi y x) T.once, ite_eq_left (T.allX _),
      T.trivial, Semiring.mul_one]

theorem flat_iff (f : X → K) (c : K) :
    (∀ y, T.sq (T.ft f y) = c) ↔
    (T.paf f T.idX = c ∧ ∀ t, t ≠ T.idX → T.paf f t = 0) := by
  constructor
  · intro h
    have eq := T.inject (T.paf f) (T.impulse c) (fun y => by rw [T.power, h, T.impulse_ft])
    exact ⟨by rw [eq, impulse, ite_eq_left rfl], fun t ht => by rw [eq, impulse, ite_eq_right ht]⟩
  · rintro ⟨h, h'⟩ y
    have e : T.paf f = T.impulse c := by
      funext t
      unfold impulse
      split
      · subst t; exact h
      · apply h'; assumption
    rw [← T.power, e, T.impulse_ft]

def ambiguity (v : X → K) (s x : X) := v (T.add x s) * T.bar (v x)
def overlap4 (v : X → K) (s t : X) :=
  total T.xs (fun x => v x * v (T.add (T.add x t) s) *
    T.bar (v (T.add x s)) * T.bar (v (T.add x t)))

theorem amb_paf (v : X → K) (s t : X) :
    T.paf (T.ambiguity v s) t = T.overlap4 v s t := by
  unfold paf overlap4 ambiguity
  apply congrArg (total T.xs)
  funext x
  rw [T.times, T.twice]
  grind

theorem wh_fourier (v : X → K) (s : X) (y : Y) :
    T.ft (T.overlap4 v s) y = T.sq (T.ft (T.ambiguity v s) y) := by
  have e : T.paf (T.ambiguity v s) = T.overlap4 v s := funext (T.amb_paf v s)
  rw [← e, T.power]

/-- Use a = d + 1, b = h², c = h² at zero shift and 0 otherwise. -/
theorem wh_iff (v : X → K) (s : X) (a b c : K) :
    (∀ y, a * T.sq (T.ft (T.ambiguity v s) y) =
       b + c * (if y = T.idY then (T.xs.length : K) else 0)) ↔
    (∀ t, a * T.overlap4 v s t = T.impulse b t + c) := by
  let f := fun t => a * T.overlap4 v s t
  let g := fun t => T.impulse b t + c
  have hf (y : Y) : T.ft f y = a * T.sq (T.ft (T.ambiguity v s) y) := by
    rw [← T.wh_fourier]
    simp only [ft, f, Semiring.mul_assoc, scale]
  have hg (y : Y) : T.ft g y = b + c * (if y = T.idY then (T.xs.length : K) else 0) := by
    simp only [ft, g, Semiring.right_distrib, split_sum, scale, T.mass]
    rw [← ft, T.impulse_ft]
  constructor
  · intro h
    exact T.inject f g (fun y => by rw [hf, hg, h])
  · intro h y
    have e : f = g := funext h
    rw [← hf, ← hg, e]
end Table

namespace Blocks

theorem negBar (s : Star K) (x : K) : s.bar (-x) = -s.bar x := by
  have e := s.plus (-x) x
  rw [Ring.neg_add_cancel, s.zero] at e
  grind

/-- (x,y) denotes C(x) + C(y)R in the algebra with R C(x) R = C(x*).
    prod computes the two coefficients of a block times a transposed block. -/
def prod (s : Star K) (u v : K × K) : K × K :=
  (u.1 * s.bar v.1 + u.2 * s.bar v.2, u.1 * v.2 + u.2 * v.1)

inductive Four where | a | b | c | d deriving DecidableEq
structure Row (V : Type) where
  p : V
  q : V
  r : V
  t : V

def gs (s : Star K) (a b c d : K) : Four → Row (K × K)
  | .a => ⟨(a,0), (0,b), (0,c), (0,d)⟩
  | .b => ⟨(0,-b), (a,0), (0,s.bar d), (0,-s.bar c)⟩
  | .c => ⟨(0,-c), (0,-s.bar d), (a,0), (0,s.bar b)⟩
  | .d => ⟨(0,-d), (0,s.bar c), (0,-s.bar b), (a,0)⟩

def gram (s : Star K) (u v : Row (K × K)) : K × K :=
  let w := prod s u.p v.p
  let x := prod s u.q v.q
  let y := prod s u.r v.r
  let z := prod s u.t v.t
  (w.1+x.1+y.1+z.1,w.2+x.2+y.2+z.2)

set_option maxHeartbeats 1200000 in
theorem goethals_seidel (s : Star K) (a b c d : K) (i j : Four) :
    gram s (gs s a b c d i) (gs s a b c d j) =
      (if i = j then a*s.bar a + b*s.bar b + c*s.bar c + d*s.bar d else 0, 0) := by
  cases i <;> cases j <;>
    simp [gram, gs, prod, negBar, s.twice, s.zero, Semiring.zero_mul, Semiring.mul_zero,
      Semiring.add_zero, add_zero_left] <;> grind

inductive Eight where | a | b | c | d | e | f | g | h deriving DecidableEq
structure Oct (V : Type) where
  a : V
  b : V
  c : V
  d : V
  e : V
  f : V
  g : V
  h : V

def oct (a b c d e f g h : K) : Eight → Oct K
  | .a => ⟨a,b,c,d,e,f,g,h⟩
  | .b => ⟨-b,a,d,-c,f,-e,-h,g⟩
  | .c => ⟨-c,-d,a,b,g,h,-e,-f⟩
  | .d => ⟨-d,c,-b,a,h,-g,f,-e⟩
  | .e => ⟨-e,-f,-g,-h,a,b,c,d⟩
  | .f => ⟨-f,e,-h,g,-b,a,-d,c⟩
  | .g => ⟨-g,h,e,-f,-c,d,a,-b⟩
  | .h => ⟨-h,-g,f,e,-d,-c,b,a⟩

def dot (u v : Oct K) := u.a*v.a + u.b*v.b + u.c*v.c + u.d*v.d +
    u.e*v.e + u.f*v.f + u.g*v.g + u.h*v.h

set_option maxHeartbeats 2400000 in
theorem eight_square (a b c d e f g h : K) (i j : Eight) :
    dot (oct a b c d e f g h i) (oct a b c d e f g h j) =
      if i = j then a*a+b*b+c*c+d*d+e*e+f*f+g*g+h*h else 0 := by
  cases i <;> cases j <;> simp [dot, oct] <;> grind

end Blocks

namespace Descent
variable {L : Type} [CommRing L]

/-- Reduction with kernel (p), reduced target and conjugation acting by a power. -/
structure Place (s : Star K) (p : K) (L : Type) [CommRing L] where
  red : K → L
  times : ∀ x y, red (x*y) = red x * red y
  kernel : ∀ x, red x = 0 ↔ ∃ z, x = p*z
  reduced : ∀ (y : L) (n : Nat), y^n = 0 → y = 0
  power : Nat
  frob : ∀ x, red (s.bar x) = (red x)^power
  fixed : s.bar p = p
  cancel : ∀ x y, p*x = p*y → x = y

variable {s : Star K} {p : K} (P : Place s p L)

include P in
theorem norm_div (x a : K) (h : x * s.bar x = p*a) : ∃ y, x = p*y := by
  have e := (P.kernel _).mpr ⟨a, h⟩
  rw [P.times, P.frob, CommSemiring.mul_comm, ← Semiring.pow_succ] at e
  exact (P.kernel _).mp (P.reduced _ _ e)

include P in
theorem odd_obstruction (u : K) (hu : P.red u ≠ 0) (r : Nat) (x : K) :
    x * s.bar x ≠ p^(2*r+1) * u := by
  induction r generalizing x with
  | zero =>
    intro h
    rw [Nat.mul_zero, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] at h
    obtain ⟨y, rfl⟩ := norm_div P x u h
    rw [s.times, P.fixed, Semiring.mul_assoc] at h
    apply hu
    apply (P.kernel _).mpr
    exact ⟨y * s.bar y, by rw [← P.cancel _ _ h]; grind⟩
  | succ r ih =>
    intro h
    rw [show 2*(r+1)+1 = 2*r+1+1+1 by omega, Semiring.pow_succ,
      Semiring.pow_succ p (2*r+1), CommSemiring.mul_comm _ p, Semiring.mul_assoc] at h
    obtain ⟨y, rfl⟩ := norm_div P x _ h
    rw [s.times, P.fixed] at h
    apply ih y
    apply P.cancel
    apply P.cancel
    grind

end Descent
end Bridge
