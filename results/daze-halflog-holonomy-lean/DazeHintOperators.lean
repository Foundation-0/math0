import Init

namespace SignedPascal

/-- Pascal's recursion, with zero padding beyond the end of each row. -/
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binom n (k + 1) + binom n k

theorem binom_empty (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom, ih _ (by omega), ih _ (by omega)]

theorem binom_edge (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, binom_empty _ _ (by omega), ih, Nat.zero_add]

theorem binom_flip (n k : Nat) (h : k ≤ n) : binom n (n-k) = binom n k := by
  induction n generalizing k with
  | zero => rw [show k = 0 by omega]
  | succ n ih =>
    cases k with
    | zero => rw [Nat.sub_zero, binom_edge, binom]
    | succ k =>
      by_cases hx : k = n
      · subst k
        rw [Nat.sub_self, binom_edge, binom]
      · rw [show n+1-(k+1) = n-(k+1)+1 by omega, binom, binom,
            show n-(k+1)+1 = n-k by omega, ih k (by omega), ih (k+1) (by omega), Nat.add_comm]

/-- Row m, indexed from zero. -/
def coeff (m k : Nat) : Int := (-1 : Int)^k * binom m k

theorem signSquare (k : Nat) : (-1 : Int)^k * (-1 : Int)^k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ]; grind

theorem reversal (m k : Nat) (h : k ≤ m) :
    coeff m (m-k) = (-1 : Int)^m * coeff m k := by
  unfold coeff
  rw [binom_flip m k h]
  have hs : (-1 : Int)^m = (-1 : Int)^(m-k) * (-1 : Int)^k := by
    rw [← Int.pow_add, Nat.sub_add_cancel h]
  have := signSquare k
  grind

def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumN n f + f n

theorem sumN_front (n : Nat) (f : Nat → Int) :
    sumN (n+1) f = f 0 + sumN n (fun k => f (k+1)) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN, ih, sumN, Int.add_assoc]

theorem sumN_diff (n : Nat) (f g : Nat → Int) :
    sumN n (fun k => f k - g k) = sumN n f - sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN, ih]
    omega

/-- Powers of I minus the shift, acting on the sample sequence k ↦ f(t + k h). -/
def diff : Nat → (Nat → Int) → Nat → Int
  | 0, f, x => f x
  | m+1, f, x => diff m f x - diff m f (x+1)

theorem coeff_rec (m k : Nat) :
    coeff (m+1) (k+1) = coeff m (k+1) - coeff m k := by
  simp only [coeff, binom, Int.natCast_add, Int.pow_succ]
  grind

theorem stencil (m : Nat) (f : Nat → Int) (x : Nat) :
    diff m f x = sumN (m+1) (fun k => coeff m k * f (x+k)) := by
  induction m generalizing x with
  | zero => simp [diff, sumN, coeff, binom]
  | succ m ih =>
    rw [diff, ih, ih, sumN_front (m+1)]
    have hr : (fun k => coeff (m+1) (k+1) * f (x+(k+1))) =
        (fun k => coeff m (k+1) * f (x+(k+1)) - coeff m k * f (x+1+k)) := by
      funext k
      rw [coeff_rec, Int.sub_mul, show x+1+k = x+(k+1) by omega]
    rw [hr, sumN_diff, sumN.eq_2 (fun k => coeff m (k+1) * f (x+(k+1))) m,
        sumN_front m (fun k => coeff m k * f (x+k))]
    have hz : coeff m (m+1) = 0 := by simp [coeff, binom_empty m (m+1) (by omega)]
    have he : coeff (m+1) 0 = coeff m 0 := by cases m <;> simp [coeff, binom]
    rw [hz, he]
    omega

/-- The signed triangular matrix action. -/
def transform (f : Nat → Int) (m : Nat) := diff m f 0

theorem shift (f : Nat → Int) (m x : Nat) :
    diff m (fun k => f (k+1)) x = diff m f (x+1) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [diff, ih, ih, diff]

theorem intertwinement (f : Nat → Int) (m x : Nat) :
    diff m (transform f) x = transform (fun k => f (k+m)) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [diff, ih, ih]
    unfold transform
    rw [diff]
    have h : (fun k => f (k+(m+1))) = (fun k => f (k+1+m)) := by
      funext k
      rw [show k+1+m = k+(m+1) by omega]
    rw [h, shift (fun k => f (k+m)) x 0]
    omega

theorem involution (f : Nat → Int) : transform (transform f) = f := by
  funext m
  change diff m (transform f) 0 = f m
  rw [intertwinement]
  simp [transform, diff]

theorem lower_counterexample : diff 1 (fun k => (k : Int)^2) 0 = -1 := by decide

/-- Product commutator for the position operator. -/
theorem diff_position (r : Nat) (f : Nat → Int) (x : Nat) :
    diff (r+1) (fun n => (n : Int) * f n) x =
      (x : Int) * diff (r+1) f x - ((r : Int)+1) * diff r f (x+1) := by
  induction r generalizing x with
  | zero =>
    simp only [diff, Int.natCast_add, Int.natCast_one]
    grind
  | succ r ih =>
    rw [diff, ih, ih]
    simp only [diff, Int.natCast_add, Int.natCast_one]
    grind

def monomial (d n : Nat) : Int := (n : Int)^d

theorem next_monomial (d : Nat) :
    monomial (d+1) = (fun n : Nat => (n : Int) * monomial d n) := by
  funext n
  simp only [monomial, Int.pow_succ]
  rw [Int.mul_comm]

/-- Moments of the signed stencil below its row index vanish. -/
theorem zero_moment (r d x : Nat) (h : d < r) : diff r (monomial d) x = 0 := by
  induction d generalizing r x with
  | zero =>
    induction r generalizing x with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => simp [diff, monomial]
      | succ r => rw [diff, ih _ (by omega), ih _ (by omega), Int.sub_self]
  | succ d ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [next_monomial, diff_position, ih _ _ (by omega), ih _ _ (by omega)]
      simp

def factorial : Nat → Int
  | 0 => 1
  | n+1 => ((n : Int)+1) * factorial n

theorem factorial_pos (m : Nat) : 0 < factorial m := by
  induction m with
  | zero => decide
  | succ m ih => exact Int.mul_pos (by omega : 0 < (m : Int)+1) ih

theorem top_moment (m x : Nat) : diff m (monomial m) x = (-1 : Int)^m * factorial m := by
  induction m generalizing x with
  | zero => simp [diff, monomial, factorial]
  | succ m ih =>
    rw [next_monomial, diff_position, zero_moment (m+1) m x (by omega), ih, factorial, Int.pow_succ]
    grind

/-- The coefficient of h^d in the stencil applied to a series with d-th
coefficient c, centered at its expansion point. -/
def jetCoeff (r d : Nat) (c : Int) := c * diff r (monomial d) 0

theorem jets_exact (r : Nat) (c : Nat → Int) :
    (∀ d, d < r → jetCoeff r d (c d) = 0) ∧
    jetCoeff r r (c r) = (-1 : Int)^r * factorial r * c r ∧
    (jetCoeff r r (c r) ≠ 0 ↔ c r ≠ 0) := by
  constructor
  · intro d h
    simp [jetCoeff, zero_moment _ _ _ h]
  · have hp := factorial_pos r
    have hs := signSquare r
    have hn : (-1 : Int)^r ≠ 0 := by intro h; rw [h] at hs; contradiction
    simp only [jetCoeff, top_moment]
    constructor
    · exact Int.mul_comm _ _
    · constructor
      · intro h hz; rw [hz, Int.zero_mul] at h; contradiction
      · exact fun h => Int.mul_ne_zero h (Int.mul_ne_zero hn (by omega))

def firstAt (a : Nat → Int) (m : Nat) : Prop :=
  a m ≠ 0 ∧ ∀ r, r < m → a r = 0

/-- First nonzero *diagonal* coefficient, with no claim that lower
differences at fixed nonzero mesh vanish. -/
theorem first_jet (c : Nat → Int) (m : Nat) :
    firstAt (fun r => jetCoeff r r (c r)) m ↔ firstAt c m := by
  have he (r : Nat) : jetCoeff r r (c r) = 0 ↔ c r = 0 := by
    have h := (jets_exact r c).2.2
    omega
  simp only [firstAt, ne_eq, he]

/-- Uncentered samples and the shifted reversal identity. -/
def gridDiff (r : Nat) (f : Int → Int) (x h : Int) : Int :=
  diff r (fun k => f (x + (k : Int)*h)) 0

theorem grid_step (r : Nat) (f : Int → Int) (x h : Int) :
    gridDiff (r+1) f x h = gridDiff r f x h - gridDiff r f (x+h) h := by
  unfold gridDiff
  rw [diff, ← shift _ r 0]
  have eq : (fun k : Nat => f (x + ((k+1 : Nat) : Int)*h)) =
            (fun k : Nat => f (x+h + (k : Int)*h)) := by
    funext k
    simp only [Int.natCast_add, Int.natCast_one]
    congr 1
    grind
  rw [eq]

theorem grid_reversal (r : Nat) (f : Int → Int) (x h : Int) :
    gridDiff r f x (-h) = (-1 : Int)^r * gridDiff r f (x - (r : Int)*h) h := by
  induction r generalizing x with
  | zero => simp [gridDiff, diff]
  | succ r ih =>
    rw [grid_step, ih, ih, grid_step, Int.natCast_add, Int.natCast_one, Int.pow_succ]
    rw [show x - ((r : Int)+1)*h + h = x - (r : Int)*h by grind,
        show x - ((r : Int)+1)*h = x + -h - (r : Int)*h by grind]
    grind

/-- With integer half-mesh h, the center can be fixed. -/
def centered (r : Nat) (f : Int → Int) (x h : Int) : Int :=
  gridDiff r f (x - (r : Int)*h) (2*h)

theorem centered_reversal (r : Nat) (f : Int → Int) (x h : Int) :
    centered r f x (-h) = (-1 : Int)^r * centered r f x h := by
  unfold centered
  rw [Int.mul_neg 2 h, grid_reversal]
  rw [show x - (r : Int)*(-h) - (r : Int)*(2*h) = x - (r : Int)*h by grind]

end SignedPascal

namespace Daze

/- Algebra of the sign representation. On the double cover q = w²,
the deck transformation is w ↦ -w. No analytic continuation is assumed
in the statements about powers. -/

def phase (m : Nat) := (-1 : Int)^m

theorem phase_add (m n : Nat) : phase (m+n) = phase m * phase n :=
  Int.pow_add _ _ _

theorem phase_period (m : Nat) : phase (m+2) = phase m := by
  rw [phase_add, show phase 2 = 1 by decide, Int.mul_one]

theorem no_multiplicity_decoder :
    ¬ ∃ decode : Int → Nat, ∀ m, decode (phase m) = m := by
  rintro ⟨decode, h⟩
  have h2 := h (0 + 2)
  rw [phase_period, h] at h2
  contradiction

theorem deck_action (w : Int) (m : Nat) : (-w)^m = phase m * w^m := by
  induction m with
  | zero => simp [phase]
  | succ m ih =>
    rw [Int.pow_succ, ih, Int.pow_succ, phase_add]
    rw [show phase 1 = -1 by decide]
    grind

theorem base_unchanged (w : Int) (m : Nat) :
    ((-w)*(-w))^m = (w*w)^m := by rw [Int.neg_mul_neg]

theorem simple_mismatch (w : Int) (hw : w ≠ 0) :
    (-w)*(-w) = w*w ∧ -w ≠ w := ⟨Int.neg_mul_neg _ _, by omega⟩

/-- The signed row spans a copy of the same character, explicitly. -/
theorem row_deck (w : Int) (m k : Nat) (h : k ≤ m) :
    SignedPascal.coeff m (m-k) * w^m =
    SignedPascal.coeff m k * (-w)^m := by
  rw [SignedPascal.reversal m k h, deck_action w m]
  unfold phase
  grind

/-- The positive eigenline of [[a,b],[b,-a]] for
(a,b) = (x²-y²,2xy). Its vector reverses on the other sheet. -/
theorem real_eigenline (x y : Int) :
    (x*x-y*y)*x + (2*x*y)*y = (x*x+y*y)*x ∧
    (2*x*y)*x - (x*x-y*y)*y = (x*x+y*y)*y ∧
    ((-x)*(-x)-(-y)*(-y), 2*(-x)*(-y)) = (x*x-y*y, 2*x*y) := by
  refine ⟨?_, ?_, Prod.ext ?_ ?_⟩ <;> grind

/-- Scalar rational chart z=(1-u)/(1+u), cleared of denominators. -/
theorem scalar_chart (d n : Int) :
    (d+n)-(d-n) = 2*n ∧ (d+n)+(d-n) = 2*d := by omega

theorem vacuum (z : Int) : 1 - (-1)*z = 1+z := by omega

/-- (1-vz)/(1+z) reflected at z ↦ 1/z, for a real unit v.
This is a polynomial identity, with divisions cleared. -/
theorem real_reflection (v z : Int) (h : v*v = 1) :
    z-v = (-v)*(1-v*z) := by grind

/-- n numerator modes and d reference modes contribute the quotient
character since the inverse of a sign is itself. -/
def relative (n d : Nat) := phase n * phase d

theorem reference_cancels (m : Nat) : relative m m = 1 :=
  SignedPascal.signSquare m

theorem relative_ambiguous :
    relative 1 0 = -1 ∧ relative 0 1 = -1 ∧
    relative 1 1 = 1 ∧ relative 2 0 = 1 := by decide

theorem pole_no_fixed :
    1 + (-1 : Int) = 0 ∧ 1 - 1*(-1 : Int) ≠ 0 ∧
    ∀ x : Int, x = 1 * (-1 * x) → x = 0 := by
  refine ⟨rfl, by decide, ?_⟩
  intro x h
  omega

theorem vacuum_hidden :
    1 - (-1)*(-1 : Int) = 0 ∧ (1 : Int) = -1 * (-1 * 1) ∧
    relative 1 1 = relative 0 0 := by decide

/-- The graph of U=(A-B)(A+B)⁻¹. We isolate the additive assumptions
and the bijective chart so this result applies to an arbitrary domain D.
Take A=H-tI and B=iI. -/
theorem cayley_crossing {D X : Type} [Zero D] [Zero X] [Add X] [Neg X]
    (A B : D → X) (U : X → X)
    (negAdd : ∀ a b : X, -(a+b) = -a + -b)
    (cancel : ∀ a b c : X, a+c = b+c → a=b)
    (noTwoTorsion : ∀ a : X, a = -a ↔ a = 0)
    (faithful : ∀ x, A x + B x = 0 ↔ x = 0)
    (onto : ∀ y, ∃ x, A x + B x = y)
    (graph : ∀ x, U (A x + B x) = A x + -B x) :
    (∃ y, y ≠ 0 ∧ U y = -y) ↔ (∃ x, x ≠ 0 ∧ A x = 0) := by
  constructor
  · rintro ⟨y, hy, hu⟩
    obtain ⟨x, rfl⟩ := onto y
    rw [graph, negAdd] at hu
    exact ⟨x, fun h => hy ((faithful x).mpr h),
      (noTwoTorsion _).mp (cancel _ _ _ hu)⟩
  · rintro ⟨x, hx, ha⟩
    refine ⟨A x + B x, fun h => hx ((faithful x).mp h), ?_⟩
    rw [graph, negAdd]
    exact congrArg (fun a => a + -B x) ((noTwoTorsion _).mpr ha)

/-- A marked input, operator intertwining and a left inverse suffice
to transfer a kernel. The domain must be built into the type D. -/
theorem marked_transfer {B D Y Z : Type} [Zero B] [Zero D] [Zero Y] [Zero Z]
    (M : B → Y) (A : D → Z) (lift : B → D) (trace : D → B) (J : Y → Z)
    (hz : trace 0 = 0) (hj : J 0 = 0)
    (b : B) (hb : b ≠ 0) (hm : M b = 0)
    (htrace : trace (lift b) = b) (hint : A (lift b) = J (M b)) :
    ∃ x, x ≠ 0 ∧ A x = 0 := by
  refine ⟨lift b, ?_, by rw [hint, hm, hj]⟩
  intro h
  rw [h, hz] at htrace
  exact hb htrace.symm

/-- A constant return phase -1 for every vector supplies no kernel
of an unrelated scalar operator at height zero. -/
theorem unrelated_seam :
    (∃ y : Int, y ≠ 0 ∧ (-1)*y = -y) ∧
    ¬ ∃ x : Int, x ≠ 0 ∧ 1*x = 0 := by
  exact ⟨⟨1, by decide, by decide⟩, by simp⟩

/-- W-5. Positivity on every rational argument a/b after clearing b². -/
theorem positive_factor (a b : Int) (hb : b ≠ 0) : 0 < a*a + b*b := by
  have ha : 0 ≤ a*a := by
    by_cases h : a < 0
    · have := Int.mul_pos (Int.neg_pos_of_neg h) (Int.neg_pos_of_neg h)
      rw [Int.neg_mul_neg] at this
      omega
    · exact Int.mul_nonneg (by omega) (by omega)
  have hp : 0 < b*b := by
    by_cases h : b < 0
    · have := Int.mul_pos (Int.neg_pos_of_neg h) (Int.neg_pos_of_neg h)
      rw [Int.neg_mul_neg] at this
      exact this
    · exact Int.mul_pos (by omega) (by omega)
  omega

def pairPoly (a b : Int) := (a*a-b*b+1, 2*a*b)

theorem nonreal_pair : pairPoly 0 1 = (0,0) ∧ pairPoly 0 (-1) = (0,0) := by decide

theorem double_zero :
    phase 2 = phase 0 ∧ SignedPascal.gridDiff 1 (fun x => x*x) 0 1 = -1 ∧
    SignedPascal.gridDiff 2 (fun x => x*x) 0 1 = 2 := by decide

/-- The homogeneous Dirichlet numerator at X=a/b. -/
def pal (a b : Int) := (a*a+b*b)*(a-2*b)*(2*a-b)

theorem reciprocal (a b : Int) : pal a b = pal b a := by unfold pal; grind

theorem off_circle : pal 2 1 = 0 ∧ pal 1 2 = 0 ∧ (2 : Int)^2 ≠ 1 := by decide

/-- After clearing the positive denominator, the difference in the
rank-one radial estimate is a square times 2-2 cos(theta). -/
theorem radial_bound_identity (r c : Int) :
    4*(1+2*r*c+r*r) - (1+r)*(1+r)*(2+2*c) = 2*(1-r)*(1-r)*(1-c) := by grind

end Daze

namespace Daze

/-- Complex scalar reflection, clearing denominators. Write
v=(a+ib)/d with a²+b²=d² and put x+iy=conj(z).
Then d² conj(z)-d(a+ib) = -(a+ib)(d-(a-ib)conj(z)). -/
theorem gaussian_reflection (a b d x y : Int) (h : a*a + b*b = d*d) :
    (d*d*x - d*a, d*d*y - d*b) =
    (-a*(d-a*x-b*y)+b*(b*x-a*y), -b*(d-a*x-b*y)-a*(b*x-a*y)) := by
  apply Prod.ext <;> simp only <;> grind

/-- Every rational t=a/b has the same observed sign for t²-1 and
(t²-1)(t²+1), after multiplication by positive denominators. -/
theorem same_real_observation (a b : Int) (hb : b ≠ 0) :
    let q := a*a-b*b
    let p := a*a+b*b
    (0 < q*p ↔ 0 < q) ∧ (q*p = 0 ↔ q = 0) ∧ (q*p < 0 ↔ q < 0) := by
  have hp := positive_factor a b hb
  dsimp only
  rcases Int.lt_trichotomy (a*a-b*b) 0 with h | h | h
  · have hn := Int.mul_pos (Int.neg_pos_of_neg h) hp
    rw [Int.neg_mul] at hn
    omega
  · simp [h]
  · have := Int.mul_pos h hp
    omega

/-- The antiperiodic spatial circuit repeated m times. -/
def turns : Nat → Int → Int
  | 0, x => x
  | m+1, x => -turns m x

theorem spatial_power (m : Nat) (x : Int) : turns m x = phase m * x := by
  induction m with
  | zero => simp [turns, phase]
  | succ m ih =>
    rw [turns, ih, phase_add, show phase 1 = -1 by decide]
    grind

theorem one_turn_disagrees : turns 1 1 ≠ phase 2 * 1 := by decide

end Daze
