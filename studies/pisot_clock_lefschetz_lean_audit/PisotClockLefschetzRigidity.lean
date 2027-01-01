import Init

/-!
# Greedy clocks and the Lefschetz discrepancy

The spectral computation takes a split Parry numerator, its boundary cycle
and a list of conjugates as input. All ages start at one. We use positive
moments of lists with multiplicities. The finite separation argument works
over any field of characteristic zero. There is no analytic limit argument.

The last part states the precise realization hypotheses needed to pass from
this algebra to a greedy system on residue classes.
-/

namespace PisotClock
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

section Split
variable {K : Type} [Field K]

def total (f : K → K) : List K → K
  | [] => 0
  | x :: xs => f x + total f xs

def moment (xs : List K) (n : Nat) := total (· ^ n) xs

theorem total_append (f : K → K) (a b : List K) :
    total f (a ++ b) = total f a + total f b := by
  induction a with
  | nil => simp [total, AddCommMonoid.zero_add]
  | cons x xs ih => simp only [List.cons_append, total, ih, Semiring.add_assoc]

theorem mom_append (a b : List K) (n : Nat) :
    moment (a ++ b) n = moment a n + moment b n := total_append _ _ _

theorem mom_scaled (a : K) (xs : List K) (n : Nat) :
    moment (xs.map (a * ·)) n = a ^ n * moment xs n := by
  unfold moment
  induction xs with
  | nil => simp [total, Semiring.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, total, CommSemiring.mul_pow, ih, Semiring.left_distrib]

/-- Applying the shift minus y to the moment sequence multiplies its
weights by x - y, even for repeated roots. -/
def sieve : List K → K → K
  | [], _ => 1
  | y :: ys, x => sieve ys x * (x - y)

def filtered (xs ys : List K) (n : Nat) :=
  total (fun x => x ^ n * sieve ys x) xs

theorem shift (xs ys : List K) (n : Nat) (y : K) :
    filtered xs (y :: ys) n =
      filtered xs ys (n+1) - y * filtered xs ys n := by
  unfold filtered
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    simp only [total, sieve, Semiring.pow_succ] at *
    grind

theorem lift_filter (xs zs ys : List K) (n : Nat)
    (h : ∀ i, i ≤ ys.length → moment xs (n+i) = moment zs (n+i)) :
    filtered xs ys n = filtered zs ys n := by
  induction ys generalizing n with
  | nil => simpa [filtered, moment, sieve, Semiring.mul_one] using h 0 (by simp)
  | cons y ys ih =>
    rw [shift, shift, ih (n+1) (by
      intro i hi
      rw [show n+1+i = n+(i+1) by omega]
      exact h _ (by simp; omega)), ih n (by
      intro i hi
      exact h _ (by simp; omega))]

theorem sieve_zero {ys : List K} {x : K} : sieve ys x = 0 ↔ x ∈ ys := by
  induction ys with
  | nil => simp [sieve, Ne.symm Field.zero_ne_one]
  | cons y ys ih =>
    rw [sieve, List.mem_cons]
    constructor
    · intro h
      rcases Field.of_mul_eq_zero h with hz | hz
      · exact .inr (ih.mp hz)
      · exact .inl (by grind)
    · rintro (rfl | h)
      · grind
      · rw [ih.mpr h, Semiring.zero_mul]

theorem isolate [DecidableEq K] (xs : List K) (a : K) (f : K → K)
    (h : ∀ x ∈ xs, x ≠ a → f x = 0) :
    total f xs = (xs.count a : K) * f a := by
  induction xs with
  | nil => simp [total, Semiring.natCast_zero, Semiring.zero_mul]
  | cons x xs ih =>
    rw [total, ih (by intro z hz; exact h z (by simp [hz]))]
    by_cases hx : x = a
    · subst x
      rw [List.count_cons_self, Semiring.natCast_succ]
      grind
    · rw [h x (by simp) hx, List.count_cons_of_ne hx, AddCommMonoid.zero_add]


/-- A nonzero pole missing from the opposite list is detected in any
window of length 1 + the total number of entries. -/
theorem finite_separation [IsCharP K 0] (xs zs : List K) (a : K)
    (ha : a ≠ 0) (hx : a ∈ xs) (hz : a ∉ zs) (start : Nat) :
    ∃ i, i ≤ xs.length + zs.length ∧
      moment xs (start+i) ≠ moment zs (start+i) := by
  classical
  let ys := (xs ++ zs).filter (· ≠ a)
  have hy : ys.length ≤ xs.length + zs.length := by
    simpa [ys] using (List.length_filter_le (fun z => decide (z ≠ a)) (xs ++ zs))
  apply Classical.byContradiction
  intro contra
  have e := lift_filter xs zs ys start (by
    intro i hi
    exact Classical.byContradiction fun bad => contra ⟨i, Nat.le_trans hi hy, bad⟩)
  unfold filtered at e
  rw [isolate xs a _ (by
        intro z h ne
        rw [sieve_zero.mpr (by simp [ys, h, ne]), Semiring.mul_zero]),
      isolate zs a _ (by
        intro z h ne
        rw [sieve_zero.mpr (by simp [ys, h, ne]), Semiring.mul_zero]),
      List.count_eq_zero_of_not_mem hz, Semiring.natCast_zero, Semiring.zero_mul] at e
  rcases Field.of_mul_eq_zero e with bad | bad
  · exact Field.natCast_ne_zero (Nat.ne_of_gt (List.count_pos_iff.mpr hx)) bad
  rcases Field.of_mul_eq_zero bad with bad | bad
  · exact ha (Field.of_pow_eq_zero _ _ bad)
  · have := sieve_zero.mp bad
    simp [ys] at this

/-- Nonempty exterior spectra beyond degree one. First list even,
second list odd. Inserting a new eigenvalue flips parity. -/
def higher : List K → List K × List K
  | [] => ([], [])
  | a :: t =>
    let w := higher t
    (w.1 ++ (t ++ w.2).map (a * ·), w.2 ++ w.1.map (a * ·))

def detI (n : Nat) : List K → K
  | [] => 1
  | x :: t => (1 - x ^ n) * detI n t

theorem alternating_trace (roots : List K) (n : Nat) :
    detI n roots = 1 - moment roots n + moment (higher roots).1 n -
      moment (higher roots).2 n := by
  induction roots with
  | nil => simp only [detI, higher, moment, total]; grind
  | cons a t ih =>
    rw [detI, ih, higher]
    simp only [mom_append, mom_scaled]
    have hs : moment (a :: t) n = a ^ n + moment t n := rfl
    rw [hs]
    grind

structure SplitData (K : Type) where
  beta : K
  small : List K
  extra : List K
  boundary : List K

namespace SplitData
variable (s : SplitData K)
def roots := s.beta :: s.small
def greedy (n : Nat) := moment (s.roots ++ s.extra) n - moment s.boundary n
def toral (n : Nat) := -detI n s.roots
def defect (n : Nat) := s.greedy n - s.toral n
def poles := (1 : K) :: (s.extra ++ (higher s.roots).1)
def zeros := s.boundary ++ (higher s.roots).2
def Exact := ∀ n : Nat, 0 < n → s.defect n = 0

/-- Coefficients of z times the logarithmic derivative of the defect
zeta. Common degree-one roots cancel before any separation test. -/
theorem closed_form (n : Nat) :
    s.defect n = moment s.poles n - moment s.zeros n := by
  unfold defect greedy toral poles zeros
  rw [alternating_trace, mom_append, mom_append]
  change _ = 1 ^ n + moment (s.extra ++ _) n - _
  rw [mom_append, Semiring.one_pow]
  grind

end SplitData


/-- Integer heights can be obtained by rounding a sufficiently large
positive multiple of log modulus. Only strict drops are used. -/
def Contracts (h : K → Int) (xs : List K) :=
  ∀ x ∈ xs, x ≠ 0 ∧ ∀ u : K, u ≠ 0 → h (u*x) < h u

theorem nz {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro e
  exact (Field.of_mul_eq_zero e).elim hx hy

theorem below (h : K → Int) (xs : List K) (c : Contracts h xs)
    (u : K) (hu : u ≠ 0) (b : Int) (top : ∀ x ∈ xs, h (u*x) ≤ b) :
    ∀ z ∈ (higher xs).1 ++ (higher xs).2, h (u*z) < b := by
  induction xs generalizing u with
  | nil => simp [higher]
  | cons x xs ih =>
    have ct : Contracts h xs := fun y hy => c y (List.mem_cons_of_mem _ hy)
    have tx := top x (by simp)
    have ux := nz hu (c x (by simp)).1
    have drop : ∀ y ∈ xs, h (u*x*y) < b :=
      fun y hy => Int.lt_of_lt_of_le ((ct y hy).2 _ ux) tx
    have lo := ih ct u hu (fun y hy => top y (List.mem_cons_of_mem _ hy))
    have hi := ih ct (u*x) ux (fun y hy => Int.le_of_lt (drop y hy))
    intro z hz
    simp only [higher, List.mem_append, List.mem_map] at hz
    rcases hz with ((he | ⟨y, hy | hy, rfl⟩) | (ho | ⟨y, hy, rfl⟩))
    · exact lo z (List.mem_append_left _ he)
    · rw [← Semiring.mul_assoc]
      exact drop _ hy
    · rw [← Semiring.mul_assoc]
      exact hi _ (List.mem_append_right _ hy)
    · exact lo z (List.mem_append_right _ ho)
    · rw [← Semiring.mul_assoc]
      exact hi _ (List.mem_append_left _ hy)

def multiply (u : K) : List K → K
  | [] => u
  | x :: xs => multiply (u*x) xs

theorem strict_drop (h : K → Int) (xs : List K) (c : Contracts h xs)
    (u : K) (hu : u ≠ 0) (ne : xs ≠ []) : h (multiply u xs) < h u := by
  induction xs generalizing u with
  | nil => contradiction
  | cons x xs ih =>
    have hx := c x (by simp)
    rw [multiply]
    by_cases e : xs = []
    · subst xs
      exact hx.2 u hu
    · exact Int.lt_trans (ih (fun y hy => c y (by simp [hy])) _ (nz hu hx.1) e) (hx.2 u hu)

namespace SplitData
variable (s : SplitData K)

def norm := multiply s.beta s.small
def Metallic := ∃ r : K, s.small = [r] ∧ s.beta*r = -1 ∧
  ∃ m : Nat, 0 < m ∧ s.beta ^ 2 = (m : K)*s.beta + 1
def UnitBase := s.small ≠ [] ∧ (s.norm = -1 ∨ s.norm = 1)

/-- Normalized endpoint factors in degrees one and two use the shortest
cycle. In larger degrees the cofactor is completely unrestricted.
Place a conjugate of maximal modulus first. -/
structure Pisot (s : SplitData K) (h : K → Int) : Prop where
  nonzero : s.beta ≠ 0
  normalized : h 1 = 0
  smallRoots : Contracts h s.small
  first : ∀ r t, s.small = r :: t → ∀ x ∈ s.small, h (s.beta*x) ≤ h (s.beta*r)
  integral : 0 ≤ h s.norm
  nonunit : s.norm ≠ 1 → s.norm ≠ -1 → 0 < h s.norm
  cycle : ∀ x ∈ s.boundary, h x ≤ 0
  rational : s.small = [] → s.extra = [] ∧ s.boundary = [1]
  minus : ∀ r, s.small = [r] → s.beta*r = -1 →
    s.extra = [] ∧ s.boundary = [1,-1] ∧ ∃ m : Nat, 0 < m ∧ s.beta + r = (m : K)
  plus : ∀ r, s.small = [r] → s.beta*r = 1 →
    s.extra = [] ∧ s.boundary = [1]

variable {s} {h : K → Int}

theorem obstruction [IsCharP K 0] (p : s.Pisot h)
    (r : K) (t : List K) (e : s.small = r :: t)
    (large : t ≠ [] ∨ (s.norm ≠ 1 ∧ s.norm ≠ -1)) (start : Nat) :
    ∃ i, i ≤ s.poles.length + s.zeros.length ∧ s.defect (start+i) ≠ 0 := by
  have nzp := nz p.nonzero (p.smallRoots r (by simp [e])).1
  have high : 0 < h (s.beta*r) := by
    by_cases et : t = []
    · subst t
      have nu := large.resolve_left (by simp)
      simpa only [norm, e, multiply] using p.nonunit nu.1 nu.2
    · have d := strict_drop h t (fun y hy => p.smallRoots y (by simp [e, hy]))
        _ nzp et
      have lo := p.integral
      rw [norm, e, multiply] at lo
      omega
  have pos : s.beta*r ∈ s.poles := by
    simp only [poles, roots, higher, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inr (.inr ⟨r, .inl (by simp [e]), rfl⟩))
  have neg : s.beta*r ∉ s.zeros := by
    intro bad
    simp only [zeros, roots, higher, List.mem_append, List.mem_map] at bad
    rcases bad with hb | ho | ⟨y, hy, eq⟩
    · exact (Int.not_le.mpr high) (p.cycle _ hb)
    · have one : (1 : K) ≠ 0 := Ne.symm Field.zero_ne_one
      have b := below h _ p.smallRoots 1 one 0
        (fun x hx => Int.le_trans (Int.le_of_lt ((p.smallRoots x hx).2 _ one))
          (Int.le_of_eq p.normalized)) _ (List.mem_append_right _ ho)
      rw [Semiring.one_mul] at b
      omega
    · have b := below h _ p.smallRoots _ p.nonzero _ (p.first r t e)
        _ (List.mem_append_left _ hy)
      rw [eq] at b
      omega
  obtain ⟨i, hi, bad⟩ := finite_separation _ _ _ nzp pos neg start
  refine ⟨i, hi, ?_⟩
  rw [closed_form]
  intro eq
  exact bad (by grind)

theorem quadratic (r : K) (e : s.small = [r]) (g : s.extra = []) (n : Nat) :
    s.defect n = 1 + (s.beta*r)^n - moment s.boundary n := by
  rw [closed_form]
  simp [poles, zeros, roots, e, g, higher, moment, total, Semiring.one_pow,
    AddCommMonoid.add_zero]

theorem constant_one (p : s.Pisot h) (r : K) (e : s.small = [r])
    (u : s.beta*r = 1) (n : Nat) : s.defect n = 1 := by
  obtain ⟨g,b⟩ := p.plus _ e u
  rw [quadratic r e g, u, b]
  simp only [moment, total, Semiring.one_pow]
  grind

theorem rigidity [IsCharP K 0] (p : s.Pisot h) :
    s.Exact ↔ s.small = [] ∨ s.Metallic := by
  constructor
  · intro he
    cases e : s.small with
    | nil => exact .inl rfl
    | cons r t =>
      right
      have no : ¬ (t ≠ [] ∨ (s.norm ≠ 1 ∧ s.norm ≠ -1)) := by
        intro l
        obtain ⟨i, _, bad⟩ := obstruction p r t e l 1
        exact bad (he _ (by omega))
      have et : t = [] := Classical.byContradiction (fun ht => no (.inl ht))
      subst t
      have u : s.beta*r = -1 := by
        by_cases a : s.beta*r = 1
        · have b := he 1 (by decide)
          rw [constant_one p r e a] at b
          exact False.elim (Field.zero_ne_one b.symm)
        · apply Classical.byContradiction
          intro b
          exact no (.inr (by simp only [norm, e, multiply]; exact ⟨a,b⟩))
      obtain ⟨_,_,m,hm,tm⟩ := p.minus r e u
      refine ⟨r,e,u,m,hm,?_⟩
      rw [← tm, Semiring.pow_two]
      grind
  · rintro (e | ⟨r,e,u,_⟩) n _
    · obtain ⟨g,b⟩ := p.rational e
      rw [closed_form]
      simp only [poles, zeros, roots, e, g, b, higher,
        List.append_nil, List.map_nil, moment, total]
      grind
    · obtain ⟨g,b,_⟩ := p.minus r e u
      rw [quadratic r e g, u, b]
      simp only [moment, total, Semiring.one_pow]
      grind

end SplitData
end Split

section Coefficients
variable {K : Type} [Field K]

/-- Multiplication by 1 - a z on ordinary coefficient streams. -/
def linear (a : K) (f : Nat → K) : Nat → K
  | 0 => f 0
  | n+1 => f (n+1) - a * f n

def act : List K → (Nat → K) → Nat → K
  | [], f => f
  | a :: t, f => act t (linear a f)

def delta : Nat → K
  | 0 => 1
  | _+1 => 0

def coeff (roots : List K) := act roots delta

theorem commute (t : List K) (x : K) (f : Nat → K) :
    act t (linear x f) = linear x (act t f) := by
  induction t generalizing f with
  | nil => rfl
  | cons a t ih =>
    have h : linear a (linear x f) = linear x (linear a f) := by
      funext n
      cases n with
      | zero => rfl
      | succ n => cases n <;> simp only [linear] <;> grind
    rw [act, h, ih, act]

theorem act_add (t : List K) (x : K) (f g : Nat → K) :
    act t (fun n => x * f n + g n) = fun n => x * act t f n + act t g n := by
  induction t generalizing f g with
  | nil => rfl
  | cons a t ih =>
    have h : linear a (fun n => x * f n + g n) =
        fun n => x * linear a f n + linear a g n := by
      funext n
      cases n <;> simp only [linear] <;> grind
    rw [act, h, ih]
    rfl

/-- Newton's identity. Multiplying the positive trace series starting
at age one by the reversed characteristic polynomial gives the negative
derivative of that polynomial. -/
theorem newton (t : List K) (n : Nat) :
    act t (fun j => moment t (j+1)) n = -((n+1 : Nat) : K) * coeff t (n+1) := by
  induction t generalizing n with
  | nil => simp [act, coeff, delta, moment, total, Semiring.mul_zero]
  | cons a t ih =>
    have h : linear a (fun j => moment (a :: t) (j+1)) =
        fun j => a * delta j + linear a (fun i => moment t (i+1)) j := by
      funext j
      cases j with
      | zero => simp [linear, delta, moment, total, Semiring.pow_one, Semiring.mul_one]
      | succ j =>
        simp only [linear, delta, moment, total, Semiring.pow_succ]
        grind
    rw [act, h, act_add, commute, coeff, act, commute, linear]
    cases n with
    | zero =>
      simp only [linear, ih, coeff, Semiring.natCast_succ, Semiring.natCast_zero]
      grind
    | succ n =>
      simp only [linear, ih, coeff, Semiring.natCast_succ]
      grind

/-- Logarithmic derivative of a quotient of split products. -/
def logZ (num den : List K) (j : Nat) := moment den (j+1) - moment num (j+1)

theorem defect_zeta (s : SplitData K) (j : Nat) :
    s.defect (j+1) = logZ s.zeros s.poles j := s.closed_form _

theorem parry_zeta (s : SplitData K) (j : Nat) :
    s.greedy (j+1) = logZ s.boundary (s.roots ++ s.extra) j := rfl

end Coefficients


/-! ## The strict endpoint and the greedy map -/

def iterate {X : Type} (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => f (iterate f x n)

section Dynamics
variable {K : Type} [Field K]

/-- The floor function is supplied by the distinguished real embedding. -/
def greedyMap (b : K) (floor : K → Int) (x : K) : K :=
  b*x - (floor (b*x) : K)

def wordValue (b : K) (digit : Nat → Int) : Nat → K
  | 0 => 0
  | n+1 => b * wordValue b digit n + (digit n : K)

theorem periodic_word (b : K) (floor : K → Int) (x : K) (n : Nat)
    (fix : iterate (greedyMap b floor) x n = x) :
    (b^n-1)*x =
      wordValue b (fun j => floor (b * iterate (greedyMap b floor) x j)) n := by
  have h : iterate (greedyMap b floor) x n = b^n*x -
      wordValue b (fun j => floor (b * iterate (greedyMap b floor) x j)) n := by
    clear fix
    induction n with
    | zero => simp only [iterate, wordValue, Semiring.pow_zero]; grind
    | succ n ih =>
      rw [iterate, greedyMap, wordValue, Semiring.pow_succ]
      grind
  grind

def partialSum (f : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => partialSum f n + f n

/-- A closed walk kills every scalar coboundary. -/
theorem walk (b : K) (v d : Nat → K) (step : ∀ i, v (i+1) = b * v i - d i)
    (n : Nat) (closed : v n = v 0) :
    (b-1)*partialSum v n = partialSum d n := by
  have h : v n - v 0 = (b-1)*partialSum v n - partialSum d n := by
    clear closed
    induction n with
    | zero => simp only [partialSum]; grind
    | succ i ih =>
      rw [step, partialSum, partialSum]
      grind
  grind
end Dynamics

def Admissible (d barrier : Nat → Int) : Prop :=
  ∀ k, ∃ j, (∀ i, i < j → d (k+i) = barrier i) ∧ d (k+j) < barrier j

def metallicBarrier (m : Nat) (j : Nat) : Int :=
  if j % 2 = 0 then m else 0

/-- For two distinct periodic representatives with gap a + b*beta,
the next coefficient is b' = a + m*b. The strip condition follows
from |b' + b/beta| < 1 and integrality. Nonzero gaps persist. -/
structure Gap (m : Nat) where
  b : Nat → Int
  left : Nat → Int
  right : Nat → Int
  nonzero : ∀ n, b n ≠ 0
  strip : ∀ n, (0 < b n → -b n ≤ b (n+1) ∧ b (n+1) ≤ 0) ∧
    (b n < 0 → 0 ≤ b (n+1) ∧ b (n+1) ≤ -b n)
  step : ∀ n, b (n+2) = (m : Int)*b (n+1) + b n - (left n - right n)
  digits : ∀ n, 0 ≤ left n ∧ left n ≤ m ∧ 0 ≤ right n ∧ right n ≤ m
  strictLeft : Admissible left (metallicBarrier m)
  strictRight : Admissible right (metallicBarrier m)

theorem attains_min (f : Nat → Nat) : ∃ k, ∀ i, f k ≤ f i := by
  suffices ∀ a, ∀ j, f j = a → ∃ k, ∀ i, f k ≤ f i from this _ 0 rfl
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro j hj
    by_cases h : ∀ i, f j ≤ f i
    · exact ⟨j,h⟩
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp h
      exact ih (f i) (by omega) i rfl

/-- The strict greedy endpoint excludes the alternating extremal tail. -/
theorem metallic_no_gap (m : Nat) (g : Gap m) : False := by
  obtain ⟨k,hk⟩ := attains_min (fun i => (g.b i).natAbs)
  have flip : ∀ j, g.b (k+j+1) = -g.b (k+j) := by
    intro j
    have minj : (g.b (k+j)).natAbs = (g.b k).natAbs := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have := g.strip (k+j)
        have := g.nonzero (k+j)
        have := hk (k+j+1)
        rw [← Nat.add_assoc]
        omega
    have := g.strip (k+j)
    have := g.nonzero (k+j)
    have := hk (k+j+1)
    omega
  have sign : ∀ j, g.b (k+j) = if j%2 = 0 then g.b k else -g.b k := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, flip, ih]
      split <;> split <;> omega
  have eq : ∀ j, g.left (k+j) - g.right (k+j) = (m : Int)*(-g.b (k+j)) := by
    intro j
    have a := g.step (k+j)
    have b := flip (j+1)
    rw [← Nat.add_assoc] at b
    rw [flip j] at a b
    grind
  have pos : ∀ t : Int, 0 < t → (m : Int) ≤ (m : Int)*t := by
    intro t ht
    simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (Int.natCast_nonneg m)
  have neg : ∀ t : Int, t < 0 → (m : Int)*t ≤ -(m : Int) := by
    intro t ht
    simpa using Int.mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (Int.natCast_nonneg m)
  have z := g.nonzero k
  by_cases hp : 0 < g.b k
  · obtain ⟨j,_,hj⟩ := g.strictRight k
    have de := eq j
    have := g.digits (k+j)
    rw [sign] at de
    unfold metallicBarrier at hj
    split at de
    · have := neg (-g.b k) (by omega)
      split at hj <;> omega
    · have := pos (- -g.b k) (by omega)
      split at hj <;> omega
  · obtain ⟨j,_,hj⟩ := g.strictLeft k
    have de := eq j
    have := g.digits (k+j)
    rw [sign] at de
    unfold metallicBarrier at hj
    split at de
    · have := pos (-g.b k) (by omega)
      split at hj <;> omega
    · have := neg (- -g.b k) (by omega)
      split at hj <;> omega


/-! ## Finite fibres and Smith counts -/

/-- One row for each class, with the fixed counts of its points and
its base indicator. These inequalities follow from equivariance. -/
structure Fibre where
  size : Nat
  points : Nat → Nat
  base : Nat → Nat
  inhabited : 1 ≤ size
  bit : ∀ n, base n ≤ 1
  capacity : ∀ n, points n ≤ size
  support : ∀ n, base n = 0 → points n = 0
  singleton : size = 1 → ∀ n, points n = base n

def count (f : Fibre → Nat) : List Fibre → Nat
  | [] => 0
  | c :: cs => f c + count f cs

def states := count Fibre.size
def fixed (n : Nat) := count (fun c => c.points n)
def classes (n : Nat) := count (fun c => c.base n)
def surplus (l : List Fibre) : Int := (states l : Int) - l.length
def traceDiff (l : List Fibre) (n : Nat) : Int := (fixed n l : Int) - classes n l
def variation (n : Nat) := count (fun c => ((c.points n : Int) - c.base n).natAbs)

theorem coercive_bound (l : List Fibre) (n : Nat) :
    (traceDiff l n).natAbs ≤ variation n l ∧ (variation n l : Int) ≤ surplus l := by
  unfold traceDiff surplus fixed classes states variation
  induction l with
  | nil => simp [count]
  | cons c cs ih =>
    have := c.inhabited
    have := c.bit n
    have := c.capacity n
    have := c.support n
    have one : c.size = 1 → c.points n = c.base n := fun e => c.singleton e n
    simp only [count, List.length_cons]
    omega

theorem budget_trap (l : List Fibre) :
    states l = l.length ↔ ∀ c ∈ l, c.size = 1 := by
  unfold states
  induction l with
  | nil => simp [count]
  | cons c cs ih =>
    have := c.inhabited
    have lo := (coercive_bound cs 1).2
    unfold surplus states at lo
    simp only [List.forall_mem_cons, count, List.length_cons, ← ih]
    omega

theorem return_bound (l : List Fibre) (n : Nat) :
    ((traceDiff l n).natAbs : Int) ≤ surplus l := by
  have := coercive_bound l n
  omega

def smith (q : Nat) (factors : List Nat) := (factors.map (Nat.gcd q)).prod

section Classification
variable {K : Type} [Field K] {s : SplitData K}

/-- The input consists of a finite fibre table at every positive modulus,
the Smith reduction for the class action, a full level at each age and
the coefficient description of two different periodic lifts in degree two.
The two counts at a full level are specified separately. -/
structure Realization (s : SplitData K) where
  table : Nat → List Fibre
  factors : Nat → List Nat
  cardinal : ∀ q, 0 < q → (table q).length = q ^ s.roots.length
  smithClasses : ∀ q n, 0 < q → 0 < n → classes n (table q) = smith q (factors n)
  full : ∀ n, 0 < n → ∃ q, 0 < q ∧
    (fixed n (table q) : K) = s.greedy n ∧ (classes n (table q) : K) = s.toral n
  coordinates : ∀ (r : K) (m : Nat), s.small = [r] → s.beta*r = -1 →
    0 < m → s.beta^2 = (m : K)*s.beta + 1 →
    ∀ q, 0 < q → ∀ c ∈ table q, 1 < c.size → Nonempty (Gap m)

namespace Realization
variable (C : Realization s)
def Unique := ∀ q, 0 < q → ∀ c ∈ C.table q, c.size = 1
def Census := ∀ q, 0 < q → states (C.table q) = q ^ s.roots.length
def SmithLaw := ∀ q n, 0 < q → 0 < n → fixed n (C.table q) = smith q (C.factors n)

theorem census_iff : C.Unique ↔ C.Census := by
  unfold Unique Census
  constructor
  · intro h q hq
    rw [← C.cardinal q hq, budget_trap]
    exact h q hq
  · intro h q hq
    apply (budget_trap _).mp
    rw [h q hq, C.cardinal q hq]

theorem smith_of_census (h : C.Census) : C.SmithLaw := by
  intro q n hq hn
  rw [← C.smithClasses q n hq hn]
  have b := return_bound (C.table q) n
  unfold traceDiff surplus at b
  rw [h q hq, C.cardinal q hq] at b
  omega

theorem exact_of_smith (h : C.SmithLaw) : s.Exact := by
  intro n hn
  obtain ⟨q,hq,f,k⟩ := C.full n hn
  rw [SplitData.defect, ← f, ← k, h q n hq hn, C.smithClasses q n hq hn]
  grind

theorem unique_metallic (h : s.Metallic) : C.Unique := by
  obtain ⟨r,e,u,m,hm,poly⟩ := h
  intro q hq c hc
  have := c.inhabited
  by_cases gt : 1 < c.size
  · obtain ⟨g⟩ := C.coordinates r m e u hm poly q hq c hc gt
    exact False.elim (metallic_no_gap _ g)
  · omega

/-- The five assertions for a unit, with separate interfaces for
spectral data and periodic lifts. -/
theorem classification [IsCharP K 0] {h : K → Int} (p : s.Pisot h) (u : s.UnitBase) :
    (C.Unique ↔ s.Metallic) ∧ (C.Census ↔ s.Metallic) ∧
    (C.SmithLaw ↔ s.Metallic) ∧ (s.Exact ↔ s.Metallic) := by
  have a := C.census_iff
  have b := C.smith_of_census
  have c := C.exact_of_smith
  have d : s.Exact → s.Metallic := fun e => ((SplitData.rigidity p).mp e).resolve_left u.1
  have e := C.unique_metallic
  exact ⟨⟨fun x => d (c (b (a.mp x))), e⟩, ⟨fun x => d (c (b x)), fun x => a.mp (e x)⟩,
    ⟨fun x => d (c x), fun x => b (a.mp (e x))⟩,
    ⟨d, fun x => c (b (a.mp (e x)))⟩⟩

end Realization
end Classification


/-! ## Quadratic companion, transition and rational return grid -/
namespace Quadratic

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def mul (X Y : Mat) : Mat :=
  ⟨X.a*Y.a + X.b*Y.c, X.a*Y.b + X.b*Y.d,
   X.c*Y.a + X.d*Y.c, X.c*Y.b + X.d*Y.d⟩

def pow (X : Mat) : Nat → Mat
  | 0 => ⟨1,0,0,1⟩
  | n+1 => mul (pow X n) X

def companion (m : Int) : Mat := ⟨0,1,1,m⟩
def transition (m : Int) : Mat := ⟨m,1,1,0⟩
def trace (X : Mat) := X.a + X.d
def det (X : Mat) := X.a*X.d - X.b*X.c
def minusId (X : Mat) : Mat := ⟨X.a-1,X.b,X.c,X.d-1⟩
def swap (X : Mat) : Mat := ⟨X.d,X.c,X.b,X.a⟩

theorem basis_swap (m : Int) (n : Nat) :
    pow (transition m) n = swap (pow (companion m) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow, pow, ih]
    simp [swap, mul, companion, transition, Int.add_comm]

theorem norm_power (m : Int) (n : Nat) : det (pow (companion m) n) = (-1)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow, Int.pow_succ, ← ih]
    unfold det mul companion
    grind

/-- The all-tight orbit of the two-state transition graph has trace
1 + (-1)^n. Its removal gives the negative Lefschetz determinant. -/
theorem metallic_count (m : Int) (n : Nat) :
    trace (pow (transition m) n) - (1 + (-1)^n) =
      -det (minusId (pow (companion m) n)) := by
  rw [basis_swap, ← norm_power m n]
  unfold trace det swap minusId
  grind

def pair (m : Int) : Nat → Int × Int
  | 0 => (0,1)
  | n+1 => let (x,y) := pair m n; (y,x+m*y)

def U (m : Int) (n : Nat) := (pair m n).1

theorem recurrence (m : Int) (n : Nat) :
    U m (n+2) = U m n + m*U m (n+1) := rfl

theorem companion_power (m : Int) (n : Nat) :
    pow (companion m) (n+1) = ⟨U m n,U m (n+1),U m (n+1),U m (n+2)⟩ := by
  induction n with
  | zero => simp [pow, companion, mul, U, pair]
  | succ n ih =>
    rw [pow, ih, recurrence m (n+1)]
    simp [mul, companion, recurrence, Int.mul_comm]

def grid (m : Int) (n : Nat) := Nat.gcd (U m n).natAbs (U m (n-1) - 1).natAbs

def divisible (q : Int) (X : Mat) :=
  q ∣ X.a ∧ q ∣ X.b ∧ q ∣ X.c ∧ q ∣ X.d

theorem return_grid (m : Int) (n q : Nat) :
    divisible q (minusId (pow (companion m) (n+1))) ↔ q ∣ grid m (n+1) := by
  rw [companion_power, grid, Nat.add_sub_cancel, Nat.dvd_gcd_iff]
  change (_ ∣ U m n - 1 ∧ _ ∣ U m (n+1) ∧ _ ∣ U m (n+1) ∧ _ ∣ U m (n+2)-1) ↔ _
  have lift : ∀ z : Int, q ∣ z.natAbs ↔ (q : Int) ∣ z := by
    intro z
    simpa using (Int.natAbs_dvd_natAbs (a := (q : Int)) (b := z))
  rw [lift, lift]
  constructor
  · exact fun h => ⟨h.2.1,h.1⟩
  · rintro ⟨a,b⟩
    refine ⟨b,a,a,?_⟩
    rw [recurrence, show U m n + m*U m (n+1)-1 = U m n-1 + m*U m (n+1) by omega]
    exact Int.dvd_add b (Int.dvd_mul_of_dvd_right a)

theorem golden :
    grid 1 24 = 144 ∧ det (minusId (pow (companion 1) 24)) = -(144*720) ∧
    smith 144 [144,720] = 20736 := by decide +kernel

theorem silver : pow (companion 2) 2 = ⟨1,2,2,5⟩ := by decide

end Quadratic


/-! ## A collision of least saturated moduli for the plastic constant -/
namespace Plastic

abbrev Vec := Int × Int × Int

/-- Power basis of the order with X^3 = X + 1. -/
def mul (x y : Vec) : Vec :=
  let (a,b,c) := x
  let (u,v,w) := y
  (a*u+b*w+c*v, a*v+b*u+b*w+c*v+c*w, a*w+b*v+c*u+c*w)

def companion (x : Vec) : Vec := (x.2.2, x.1+x.2.2, x.2.1)
def v (n : Nat) : Vec :=
  let (a,b,c) := iterate companion (1,0,0) n
  (a-1,b,c)

def saturated (n : Nat) (q : Int) := ∃ w, mul (v n) w = (q,0,0)

def determinant (x y z : Vec) :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) - y.1*(x.2.1*z.2.2-x.2.2*z.2.1) +
    z.1*(x.2.1*y.2.2-x.2.2*y.2.1)

def norm (n : Nat) := determinant (v n) (companion (v n)) (companion (companion (v n)))

/-- Prefix states for the word 10000. The first state has a loose
self-loop. Every state has one tight successor. -/
abbrev Five := Int × Int × Int × Int × Int
def transition (x : Five) : Five :=
  let (a,b,c,d,e) := x
  (a+b,c,d,e,a)

def tr (n : Nat) : Int :=
  (iterate transition (1,0,0,0,0) n).1 +
  (iterate transition (0,1,0,0,0) n).2.1 +
  (iterate transition (0,0,1,0,0) n).2.2.1 +
  (iterate transition (0,0,0,1,0) n).2.2.2.1 +
  (iterate transition (0,0,0,0,1) n).2.2.2.2

def points (n : Nat) := tr n - if n % 5 = 0 then 5 else 0
def error (n : Nat) := points n - (norm n).natAbs

theorem collision (q : Int) :
    (saturated 11 q ↔ 23 ∣ q) ∧ (saturated 22 q ↔ 23 ∣ q) := by
  unfold saturated
  rw [show v 11 = (3,7,5) by decide +kernel, show v 22 = (85,151,114) by decide +kernel]
  constructor
  · constructor
    · rintro ⟨⟨a,b,c⟩,eq⟩
      simp only [mul, Prod.mk.injEq] at eq
      exact ⟨c-2*b, by omega⟩
    · rintro ⟨t,rfl⟩
      refine ⟨(-20*t,4*t,9*t), ?_⟩
      simp only [mul, Prod.mk.injEq]
      omega
  · constructor
    · rintro ⟨⟨a,b,c⟩,eq⟩
      simp only [mul, Prod.mk.injEq] at eq
      exact ⟨3*c-2*b, by omega⟩
    · rintro ⟨t,rfl⟩
      refine ⟨(-18*t,7*t,5*t), ?_⟩
      simp only [mul, Prod.mk.injEq]
      omega

theorem counts :
    points 11 = 23 ∧ norm 11 = 23 ∧ error 11 = 0 ∧
    points 22 = 485 ∧ norm 22 = 529 ∧ error 22 = -44 := by decide +kernel

/-- A universal equality at least saturated moduli is impossible for
any surplus function whatsoever, even without invoking a census. -/
def Least (n : Nat) (q : Int) :=
  0 < q ∧ saturated n q ∧ ∀ r, 0 < r → saturated n r → q ≤ r

theorem no_equality (D : Int → Nat) :
    ¬ ∀ n q, 0 < n → Least n q → D q = (error n).natAbs := by
  intro h
  have l : ∀ n, (∀ q, saturated n q ↔ 23 ∣ q) → Least n 23 := by
    intro n hn
    refine ⟨by decide, (hn 23).mpr (Int.dvd_refl _), ?_⟩
    intro r hr sat
    obtain ⟨t,eq⟩ := (hn r).mp sat
    omega
  have a := h 11 23 (by decide) (l 11 fun q => (collision q).1)
  have b := h 22 23 (by decide) (l 22 fun q => (collision q).2)
  rw [counts.2.2.1] at a
  rw [counts.2.2.2.2.2] at b
  omega

theorem first_failure (l : List Fibre) (f : (fixed 22 l : Int) = points 22)
    (k : (classes 22 l : Int) = norm 22) :
    44 ≤ surplus l ∧ ((error 11).natAbs : Int) < surplus l := by
  have b := return_bound l 22
  unfold traceDiff at b
  rw [f,k,counts.2.2.2.1,counts.2.2.2.2.1] at b
  rw [counts.2.2.1]
  omega

end Plastic



/-! ## Full levels and fixed-modulus attainment -/
section Orders
variable {K : Type} [Field K]

/-- The subring generated by the base, specified by closure rules. -/
inductive InOrder (b : K) : K → Prop where
  | integer (z : Int) : InOrder b (z : K)
  | generator : InOrder b b
  | add {x y} : InOrder b x → InOrder b y → InOrder b (x+y)
  | mul {x y} : InOrder b x → InOrder b y → InOrder b (x*y)

def Saturates (b : K) (n q : Nat) :=
  ∃ w, InOrder b w ∧ (q : K) = w * (b^n - 1)

theorem full_class {b x : K} {q n : Nat} (sat : Saturates b n q)
    (fix : InOrder b ((b^n-1)*x)) : InOrder b ((q : K)*x) := by
  obtain ⟨w,hw,eq⟩ := sat
  rw [eq, Semiring.mul_assoc]
  exact .mul hw fix

theorem full_state {b x : K} {q n : Nat} (sat : Saturates b n q)
    (floor : K → Int) (fix : iterate (greedyMap b floor) x n = x) :
    InOrder b ((q : K)*x) := by
  apply full_class sat
  rw [periodic_word b floor x n fix]
  generalize (fun j => floor (b * iterate (greedyMap b floor) x j)) = d
  clear sat fix
  induction n with
  | zero =>
    rw [wordValue, ← Ring.intCast_zero]
    exact .integer _
  | succ n ih =>
    rw [wordValue]
    exact .add (.mul .generator ih) (.integer _)

theorem saturated_return (s : SplitData K) (l : List Fibre) (n : Nat)
    (f : (fixed n l : K) = s.greedy n) (k : (classes n l : K) = s.toral n) :
    (traceDiff l n : K) = s.defect n ∧ ((traceDiff l n).natAbs : Int) ≤ surplus l := by
  refine ⟨?_,return_bound l n⟩
  rw [traceDiff, SplitData.defect, ← f, ← k, Ring.intCast_sub,
    Ring.intCast_natCast, Ring.intCast_natCast]

end Orders

/-- Taking a common multiple of all state periods realizes the entire
surplus as one trace. No saturation hypothesis is needed here. -/
theorem maximal_return (l : List Fibre) (L : Nat)
    (allReturn : ∀ c ∈ l, c.points L = c.size) :
    traceDiff l L = surplus l ∧
    ∀ n, ((traceDiff l n).natAbs : Int) ≤ traceDiff l L := by
  have h : traceDiff l L = surplus l := by
    unfold traceDiff fixed classes surplus states
    induction l with
    | nil => rfl
    | cons c cs ih =>
      have f := allReturn c (by simp)
      have := c.inhabited
      have := c.support L
      have := c.bit L
      have := ih (fun y hy => allReturn y (by simp [hy]))
      simp only [count, List.length_cons]
      omega
  exact ⟨h, fun n => h.symm ▸ return_bound l n⟩



/-! ## Presentation changes and finite matrices -/
namespace SplitData
variable {K : Type} [Field K]

/-- Extending the period inserts the same cyclotomic factors on both
sides. This calculation allows any common list of reciprocal roots. -/
theorem common_factors (s : SplitData K) (w : List K) (n : Nat) :
    ({s with extra := s.extra ++ w, boundary := s.boundary ++ w} : SplitData K).defect n =
      s.defect n := by
  simp only [defect, greedy, toral, roots, mom_append]
  grind

theorem quadratic_negative (s : SplitData K) (r : K) (e : s.small = [r])
    (g : s.extra = []) (b : s.boundary = [1,-1]) (n : Nat) :
    s.defect n = (s.beta*r)^n - (-1)^n := by
  rw [quadratic r e g, b]
  simp only [moment, total, Semiring.one_pow]
  grind

theorem quadratic_positive (s : SplitData K) (r : K) (e : s.small = [r])
    (g : s.extra = []) (b : s.boundary = [1]) (n : Nat) :
    s.defect n = (s.beta*r)^n := by
  rw [quadratic r e g, b]
  simp only [moment, total, Semiring.one_pow]
  grind

theorem cubic (s : SplitData K) (u v : K) (e : s.small = [u,v]) (n : Nat) :
    s.defect n = 1 + moment s.extra n - moment s.boundary n +
      (u*v)^n + (s.beta*u)^n + (s.beta*v)^n - (s.beta*(u*v))^n := by
  rw [closed_form]
  simp only [poles, zeros, roots, e, higher, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, mom_append]
  simp only [moment, total, Semiring.one_pow]
  simp only [total_append, total]
  grind
end SplitData

namespace Matrix
abbrev Square (d : Nat) := Fin d → Fin d → Int

def companion {d : Nat} (c : Fin d → Int) : Square d :=
  fun i j => if j.val+1 = d then c i else if i.val = j.val+1 then 1 else 0

/-- Last tight edge returns to the start of the periodic part. Parallel
edges are added, including when both targets are zero. -/
def transition {d : Nat} (digits : Fin d → Nat) (pre : Fin d) : Square d :=
  fun i j => (if j.val = 0 then (digits i : Int) else 0) +
    if j.val = (if i.val+1 = d then pre.val else i.val+1) then 1 else 0

def dot {d : Nat} (f : Fin d → Int) := ((List.finRange d).map f).sum
def power {d : Nat} (A : Square d) : Nat → Square d
  | 0 => fun i j => if i = j then 1 else 0
  | n+1 => fun i j => dot fun k => A i k * power A n k j

def trace {d : Nat} (A : Square d) (n : Nat) := dot fun i => power A n i i

def greedyCount {d : Nat} (digits : Fin d → Nat) (pre : Fin d) (n : Nat) :=
  trace (transition digits pre) n -
    if (d-pre.val) ∣ n then ((d-pre.val : Nat) : Int) else 0

theorem integer_count (b : Nat) (n : Nat) :
    greedyCount (d := 1) (fun _ => b) 0 n = ((b : Int)+1)^n-1 := by
  have h : power (transition (d := 1) (fun _ => b) 0) n 0 0 = ((b : Int)+1)^n := by
    induction n with
    | zero => simp [power]
    | succ n ih =>
      rw [power, Int.pow_succ]
      change ((b : Int)+1)*power (transition (d := 1) (fun _ => b) 0) n 0 0 + 0 = _
      rw [ih, Int.add_zero, Int.mul_comm]
  unfold greedyCount trace
  change power _ n 0 0 + 0 - _ = _
  rw [h]
  simp

theorem tribonacci :
    greedyCount (d := 3) (fun i => if i.val = 2 then 0 else 1) 0 4 = 11 ∧
    trace (companion (d := 3) (fun _ => 1)) 3 = 7 := by decide +kernel

end Matrix

namespace Plastic

theorem second_collision (q : Int) :
    (saturated 12 q ↔ 35 ∣ q) ∧ (saturated 24 q ↔ 35 ∣ q) := by
  unfold saturated
  rw [show v 12 = (4,9,7) by decide +kernel, show v 24 = (150,265,200) by decide +kernel]
  constructor
  · constructor
    · rintro ⟨⟨a,b,c⟩,eq⟩
      simp only [mul, Prod.mk.injEq] at eq
      exact ⟨b-3*c, by omega⟩
    · rintro ⟨t,rfl⟩
      refine ⟨(-23*t,13*t,4*t), ?_⟩
      simp only [mul, Prod.mk.injEq]
      omega
  · constructor
    · rintro ⟨⟨a,b,c⟩,eq⟩
      simp only [mul, Prod.mk.injEq] at eq
      exact ⟨b-c, by omega⟩
    · rintro ⟨t,rfl⟩
      refine ⟨(-29*t,10*t,9*t), ?_⟩
      simp only [mul, Prod.mk.injEq]
      omega

theorem second_counts : error 12 = -4 ∧ error 24 = -20 := by decide +kernel

end Plastic
end PisotClock


#print axioms PisotClock.total_append
#print axioms PisotClock.mom_append
#print axioms PisotClock.mom_scaled
#print axioms PisotClock.shift
#print axioms PisotClock.lift_filter
#print axioms PisotClock.sieve_zero
#print axioms PisotClock.isolate
#print axioms PisotClock.finite_separation
#print axioms PisotClock.alternating_trace
#print axioms PisotClock.SplitData.closed_form
#print axioms PisotClock.nz
#print axioms PisotClock.below
#print axioms PisotClock.strict_drop
#print axioms PisotClock.SplitData.obstruction
#print axioms PisotClock.SplitData.quadratic
#print axioms PisotClock.SplitData.constant_one
#print axioms PisotClock.SplitData.rigidity
#print axioms PisotClock.commute
#print axioms PisotClock.act_add
#print axioms PisotClock.newton
#print axioms PisotClock.defect_zeta
#print axioms PisotClock.parry_zeta
#print axioms PisotClock.periodic_word
#print axioms PisotClock.walk
#print axioms PisotClock.attains_min
#print axioms PisotClock.metallic_no_gap
#print axioms PisotClock.coercive_bound
#print axioms PisotClock.budget_trap
#print axioms PisotClock.return_bound
#print axioms PisotClock.Realization.census_iff
#print axioms PisotClock.Realization.smith_of_census
#print axioms PisotClock.Realization.exact_of_smith
#print axioms PisotClock.Realization.unique_metallic
#print axioms PisotClock.Realization.classification
#print axioms PisotClock.Quadratic.basis_swap
#print axioms PisotClock.Quadratic.norm_power
#print axioms PisotClock.Quadratic.metallic_count
#print axioms PisotClock.Quadratic.recurrence
#print axioms PisotClock.Quadratic.companion_power
#print axioms PisotClock.Quadratic.return_grid
#print axioms PisotClock.Quadratic.golden
#print axioms PisotClock.Quadratic.silver
#print axioms PisotClock.Plastic.collision
#print axioms PisotClock.Plastic.counts
#print axioms PisotClock.Plastic.no_equality
#print axioms PisotClock.Plastic.first_failure
#print axioms PisotClock.full_class
#print axioms PisotClock.full_state
#print axioms PisotClock.saturated_return
#print axioms PisotClock.maximal_return
#print axioms PisotClock.SplitData.common_factors
#print axioms PisotClock.SplitData.quadratic_negative
#print axioms PisotClock.SplitData.quadratic_positive
#print axioms PisotClock.SplitData.cubic
#print axioms PisotClock.Matrix.integer_count
#print axioms PisotClock.Matrix.tribonacci
#print axioms PisotClock.Plastic.second_collision
#print axioms PisotClock.Plastic.second_counts
