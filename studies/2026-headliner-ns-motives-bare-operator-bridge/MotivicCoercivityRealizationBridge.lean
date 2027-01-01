import Std

/-! Three algebraic results. All arithmetic is rational. Each comparison
specifies what is observed, projected or conserved. -/

namespace MotivicCoercivityRealizationBridge

section Realisation

variable {X I Y Z : Type}

/-- Two inputs agree exactly on the declared observations. -/
def Agree (obs : I → X → Y) (x y : X) : Prop :=
  ∀ i, obs i x = obs i y

/-- A function descends precisely when it respects the given relation.
Uniqueness is pointwise on all classes, including when the source is empty. -/
theorem factor_iff (R : X → X → Prop) (f : X → Z) :
    (∀ x y, R x y → f x = f y) ↔
    ∃ g : Quot R → Z, (∀ x, g (Quot.mk R x) = f x) ∧
      ∀ h : Quot R → Z, (∀ x, h (Quot.mk R x) = f x) → ∀ w, h w = g w := by
  constructor
  · intro hf
    refine ⟨Quot.lift f hf, fun _ => rfl, ?_⟩
    intro h hh w
    exact Quot.inductionOn w hh
  · rintro ⟨g, hg, _⟩ x y hxy
    rw [← hg x, ← hg y, Quot.sound hxy]

theorem joint_kernel (obs : I → X → Y) (x y : X) :
    Quot.mk (Agree obs) x = Quot.mk (Agree obs) y ↔ Agree obs x y := by
  constructor
  · intro he i
    exact congrArg (Quot.lift (r := Agree obs) (obs i) (fun _ _ h => h i)) he
  · exact Quot.sound

/-- Every quotient carrying all observations maps uniquely and onto the
joint quotient. Quotients with fewer distinctions cannot carry the data. -/
theorem minimal_observation_quotient (obs : I → X → Y) (R : X → X → Prop)
    (readout : I → Quot R → Y) (ok : ∀ i x, readout i (Quot.mk R x) = obs i x) :
    ∃ g : Quot R → Quot (Agree obs),
      (∀ x, g (Quot.mk R x) = Quot.mk (Agree obs) x) ∧ Function.Surjective g ∧
      ∀ h : Quot R → Quot (Agree obs),
        (∀ x, h (Quot.mk R x) = Quot.mk (Agree obs) x) → ∀ w, h w = g w := by
  have compat : ∀ x y, R x y → Quot.mk (Agree obs) x = Quot.mk (Agree obs) y := by
    intro x y hxy
    apply Quot.sound
    intro i
    rw [← ok i x, ← ok i y, Quot.sound hxy]
  obtain ⟨g, hg, hu⟩ := (factor_iff R _).mp compat
  refine ⟨g, hg, ?_, hu⟩
  intro w
  exact Quot.inductionOn w (fun x => ⟨Quot.mk R x, hg x⟩)

/-- Closure under precomposition is sufficient for an induced transition. -/
theorem transition_descent (obs : I → X → Y) (step : X → X)
    (closed : ∀ i, ∃ j, ∀ x, obs i (step x) = obs j x) :
    ∃ g : Quot (Agree obs) → Quot (Agree obs),
      ∀ x, g (Quot.mk (Agree obs) x) = Quot.mk (Agree obs) (step x) := by
  have compat : ∀ x y, Agree obs x y →
      Quot.mk (Agree obs) (step x) = Quot.mk (Agree obs) (step y) := by
    intro x y hxy
    apply Quot.sound
    intro i
    obtain ⟨j, hj⟩ := closed i
    rw [hj x, hj y, hxy j]
  obtain ⟨g, hg, _⟩ := (factor_iff (Agree obs) _).mp compat
  exact ⟨g, hg⟩

theorem comparison_defect (obs : I → X → Y) (f : X → Z) (x y : X)
    (same : Agree obs x y) (diff : f x ≠ f y) :
    ¬ ∃ g : Quot (Agree obs) → Z, ∀ u, g (Quot.mk (Agree obs) u) = f u := by
  rintro ⟨g, hg⟩
  apply diff
  rw [← hg x, ← hg y, Quot.sound same]

/-- A discrepancy in a commuting square survives an injective readout. -/
theorem discrepancy_survives (f g : X → Y) (test : Y → Z)
    (inj : Function.Injective test) (x : X) (bad : f x ≠ g x) :
    test (f x) ≠ test (g x) :=
  fun e => bad (inj e)

end Realisation

section Slicing

open Lean.Grind

variable {E P : Type} [AddCommGroup E]

private theorem cancel_add {x y : E} (h : x + y = 0) : x = -y := by
  calc
    x = x + (y + -y) := by rw [AddCommGroup.add_neg_cancel, AddCommMonoid.add_zero]
    _ = -y := by rw [← AddCommMonoid.add_assoc, h, AddCommMonoid.zero_add]

/-- A symmetric eliminated block, the mixed pairing, and the diagonal
of the retained block. The solver represents the mixed pairing by B.
No dimension or basis is needed for completion of the square. -/
structure Block (E P : Type) [AddCommGroup E] where
  B : E → E → Rat
  T : E → P → Rat
  D : P → Rat
  N : P → E
  symm : ∀ x y, B x y = B y x
  add : ∀ x y z, B x (y + z) = B x y + B x z
  solve : ∀ x p, B x (N p) = T x p

namespace Block

variable (A : Block E P)

def form (x : E) (p : P) := A.B x x + 2 * A.T x p + A.D p
def schur (p : P) := A.D p - A.B (A.N p) (A.N p)
def orthogonal (x : E) (p : P) := ∀ z, A.B z x + A.T z p = 0
def negative := ∀ x, x ≠ 0 → A.B x x < 0

theorem right_zero (x : E) : A.B x 0 = 0 := by
  have h := A.add x 0 0
  rw [AddCommMonoid.add_zero] at h
  grind

theorem complete_square (x : E) (p : P) :
    A.form x p = A.B (x + A.N p) (x + A.N p) + A.schur p := by
  unfold form schur
  rw [A.add, A.symm (x + A.N p) x, A.add,
      A.symm (x + A.N p) (A.N p), A.add, A.symm (A.N p) x, A.solve]
  grind

theorem representative (p : P) : A.orthogonal (-(A.N p)) p := by
  intro z
  rw [← A.solve, ← A.add, AddCommGroup.neg_add_cancel, A.right_zero]

theorem slice_value (p : P) : A.form (-(A.N p)) p = A.schur p := by
  rw [A.complete_square, AddCommGroup.neg_add_cancel, A.right_zero]
  grind

/-- For a negative eliminated block this representative is the unique
maximiser in each fibre. -/
theorem strict_maximum (neg : A.negative) (x : E) (p : P) (hx : x ≠ -(A.N p)) :
    A.form x p < A.schur p := by
  have ne : x + A.N p ≠ 0 := fun h => hx (cancel_add h)
  have lt := neg _ ne
  rw [A.complete_square]
  grind

theorem unique_representative (neg : A.negative) (x : E) (p : P)
    (hx : A.orthogonal x p) : x = -(A.N p) := by
  apply cancel_add
  apply Classical.byContradiction
  intro h
  have lt := neg _ h
  rw [A.add, A.solve, hx] at lt
  exact Rat.lt_irrefl lt

/-- The quotient is indexed by p since the eliminated coordinates vary
freely. Its strict lower bound is equivalent to that on the orthogonal
slice, with the bound itself pulled back along the representative. -/
theorem schur_coercivity_iff [Zero P] (neg : A.negative) (bound : E → P → Rat) :
    (∀ p, p ≠ 0 → bound (-(A.N p)) p < A.schur p) ↔
    (∀ x p, p ≠ 0 → A.orthogonal x p → bound x p < A.form x p) := by
  constructor
  · intro h x p hp hx
    rw [A.unique_representative neg x p hx, A.slice_value]
    exact h p hp
  · intro h p hp
    rw [← A.slice_value]
    exact h _ p hp (A.representative p)

end Block

/-- Explicit rational two by two instance. -/
def scalarBlock (a b c : Rat) (ha : a ≠ 0) : Block Rat Rat where
  B x z := a*x*z
  T x y := b*x*y
  D y := c*y*y
  N y := b/a*y
  symm := by intros; grind
  add := by intros; grind
  solve := by intros; grind

theorem square_pos (x : Rat) (hx : x ≠ 0) : 0 < x*x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  have hn : 0 < -x := by grind
  have hp := Rat.mul_pos hn hn
  grind

theorem scalar_negative (a b c : Rat) (ha : a < 0) :
    (scalarBlock a b c (by grind)).negative := by
  intro x hx
  change a*x*x < 0
  have h := Rat.mul_pos (a := -a) (by grind) (square_pos x hx)
  grind

theorem scalar_schur (a b c y : Rat) (ha : a ≠ 0) :
    (scalarBlock a b c ha).schur y = (c - b*b/a) * (y*y) := by
  change c*y*y - a*(b/a*y)*(b/a*y) = _
  grind

theorem scalar_margin_iff (a b c γ : Rat) (ha : a < 0) :
    let A := scalarBlock a b c (by grind)
    γ * (1 + (b/a)*(b/a)) < c - b*b/a ↔
      ∀ x y, y ≠ 0 → A.orthogonal x y → γ * (x*x + y*y) < A.form x y := by
  intro A
  rw [← A.schur_coercivity_iff (scalar_negative a b c ha) (fun x y => γ * (x*x + y*y))]
  constructor
  · intro h y hy
    unfold A
    rw [scalar_schur]
    change γ * ((-(b/a*y))*(-(b/a*y)) + y*y) < _
    have hp := Rat.mul_pos (a := c - b*b/a - γ * (1 + (b/a)*(b/a)))
      (by grind) (square_pos y hy)
    grind
  · intro h
    have hu := h 1 (by decide)
    unfold A at hu
    rw [scalar_schur] at hu
    change γ * ((-(b/a*1))*(-(b/a*1)) + 1*1) < _ at hu
    grind

end Slicing

section Dissipation

variable {X Y : Type}

/-- A single strict drop excludes any left inverse that cannot increase
energy, even if that inverse is tested only on the forward image. -/
theorem no_contractive_inverse (T : X → X) (E : X → Rat) (x : X)
    (drop : E (T x) < E x) :
    ¬ ∃ S : X → X, (∀ z, S (T z) = z) ∧ (∀ z, E (S (T z)) ≤ E (T z)) := by
  rintro ⟨S, undo, bound⟩
  have h := bound x
  rw [undo] at h
  exact Rat.not_le.mpr drop h

/-- In particular the same state cannot recur at any positive integral
time in a nonexpansive semigroup after the first strict drop. -/
theorem no_return (F : Nat → X → X) (E : X → Rat)
    (compose : ∀ m n z, F (m + n) z = F m (F n z))
    (contract : ∀ n z, E (F n z) ≤ E z)
    (x : X) (drop : E (F 1 x) < E x) (n : Nat) : F (n+1) x ≠ x := by
  intro h
  rw [compose] at h
  have hle := contract n (F 1 x)
  rw [h] at hle
  exact Rat.not_le.mpr drop hle

/-- This also excludes a conjugacy to a conservative step if the
dissipated quantity can be recovered from its conserved observations. -/
theorem no_conservative_comparison (T : X → X) (E : X → Rat) (x : X)
    (drop : E (T x) < E x) (U : Y → Y) (H : Y → Rat)
    (invariant : ∀ y, H (U y) = H y) :
    ¬ ∃ f : X → Y, (∀ z, f (T z) = U (f z)) ∧ (∀ z, H (f z) = E z) := by
  rintro ⟨f, commute, readout⟩
  rw [← readout, ← readout x, commute, invariant] at drop
  exact Rat.lt_irrefl drop

/-- A family of increasingly attenuated unit modes excludes every
uniformly bounded left inverse. The quantifier over modes is essential. -/
theorem no_bounded_inverse (T : X → X) (E : X → Rat)
    (modes : ∀ r : Rat, 0 < r → ∃ x, E x = 1 ∧ 0 ≤ E (T x) ∧ r * E (T x) ≤ 1) :
    ¬ ∃ (S : X → X) (C : Rat), 0 ≤ C ∧ (∀ x, S (T x) = x) ∧
      ∀ y, E (S y) ≤ C * E y := by
  rintro ⟨S, C, hc, undo, bound⟩
  obtain ⟨x, unit, hn, small⟩ := modes (C+1) (by grind)
  have h := bound (T x)
  rw [undo, unit] at h
  have hz : E (T x) ≠ 0 := by
    intro z
    rw [z] at h
    grind
  grind

/-- Evaluation preserved by two actions with a Cauchy bound and a
norming dual vector. If one action strictly contracts that vector's
partner, the dual action must expand it. -/
theorem dual_must_expand (T : X → X) (U : Y → Y)
    (E : X → Rat) (D : Y → Rat) (pair : X → Y → Rat)
    (preserve : ∀ x y, pair (T x) (U y) = pair x y)
    (cauchy : ∀ x y, pair x y * pair x y ≤ E x * D y)
    (x : X) (y : Y) (tight : pair x y * pair x y = E x * D y)
    (dy : 0 < D y) (nt : 0 ≤ E (T x)) (drop : E (T x) < E x) :
    D y < D (U y) := by
  apply Rat.not_le.mp
  intro h
  have upper := Rat.mul_le_mul_of_nonneg_left h nt
  have strict := Rat.mul_lt_mul_of_pos_right drop dy
  have lower := cauchy (T x) (U y)
  rw [preserve, tight] at lower
  exact Rat.not_le.mpr strict (Rat.le_trans lower upper)

/-- Sharpness. Halving has a two-sided inverse and a pairing-preserving
dual action, even though the square energy strictly decreases off zero. -/
theorem reversible_halving :
    (∀ x : Rat, 2*(x/2) = x ∧ (2*x)/2 = x) ∧
    (∀ x y : Rat, (x/2)*(2*y) = x*y) ∧
    (∀ x : Rat, x ≠ 0 → (x/2)*(x/2) < x*x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    grind
  · intro x y
    grind
  · intro x hx
    have h := square_pos x hx
    grind

end Dissipation

end MotivicCoercivityRealizationBridge
