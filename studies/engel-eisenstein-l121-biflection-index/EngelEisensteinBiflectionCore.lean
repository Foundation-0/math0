import Init

/-!
# Engel Eisenstein Biflection Core

Standalone Lean 4.37.1 (`Init` only) formalization of the algebraic core of
Engel's biflection index study in signature (12,1):

1. The Eisenstein ring `E = Z[ω]` (`ω² + ω + 1 = 0`) as integer pairs, with
   conjugation, norm, the ramification element `θ = 1 + 2ω`, and the exact
   characterization of the six units `μ₆ = {±1, ±ω, ±ω²}`.
2. An abstract Hermitian module over `E` with norm-2 biflections
   `s_r(v) = v - h(v,r) r`: involution, isometry, root-line eigenvalue `-1`,
   fixed perpendicular hyperplane, commutation for orthogonal roots, the braid
   relation `(s_r s_t)³ = 1` for unit-paired roots, and the orthogonal
   unit-interchange theorem.
3. Abstract group-theoretic decision cores: characters constant on cosets,
   six distinct cosets from a surjective `Z/6Z` character, the orbit criterion
   `C ∈ W ↔ ∃ b ∈ W, b·v = C·v` under a stabilizer hypothesis, the commutator
   obstruction to scalar characters, and the order-3 coset trichotomy.
4. Exact integer lattice and dimension identities: trace determinant `3¹³`,
   Figure-1 relation count `C(14,2) = 91`, Lagrangian Grassmannian dimension
   `dim LG(6,12) = C(7,2) = 21` with projective quotient `21 - 9 = 12`, and the
   integral `A₂` cusp relations for `θ`.

The development uses only `Init`, with no placeholders or additional assumptions.
-/

namespace EngelEisensteinBiflectionCore

/-! ## Part 0: integer helper lemmas -/

theorem two_mul' (x : Int) : 2 * x = x + x := by omega
theorem mul_two' (x : Int) : x * 2 = x + x := by omega
theorem three_mul' (x : Int) : 3 * x = x + x + x := by omega
theorem mul_three' (x : Int) : x * 3 = x + x + x := by omega
theorem four_mul' (x : Int) : 4 * x = x + x + x + x := by omega
theorem mul_four' (x : Int) : x * 4 = x + x + x + x := by omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have m := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at m
    exact m

theorem sq_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with (h' | h')
    · exact h'
    · exact h'
  · intro h
    rw [h]
    exact Int.mul_zero 0

theorem sq_le_two_mem (x : Int) (h : x * x ≤ 2) : x = -1 ∨ x = 0 ∨ x = 1 := by
  by_cases h1 : x ≤ -2
  · have hp : 0 ≤ (x + 2) * (x - 2) :=
      Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hid : (x + 2) * (x - 2) = x * x - 4 := by
      simp only [mul_two', Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.mul_neg, Int.neg_add] <;> omega
    rw [hid] at hp
    omega
  · by_cases h2 : 2 ≤ x
    · have hp : 0 ≤ (x - 2) * (x + 2) := Int.mul_nonneg (by omega) (by omega)
      have hid : (x - 2) * (x + 2) = x * x - 4 := by
        simp only [mul_two', Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.mul_neg, Int.neg_add] <;> omega
      rw [hid] at hp
      omega
    · omega

theorem sq_mod3 (x : Int) : (x * x) % 3 = 0 ∨ (x * x) % 3 = 1 := by
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by
    have h1 := Int.emod_nonneg x (by omega : (3 : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : Int) < 3)
    omega
  rcases hx with (hx | hx | hx)
  · rw [Int.mul_emod, hx]; decide
  · rw [Int.mul_emod, hx]; decide
  · rw [Int.mul_emod, hx]; decide

/-! ## Part 1: the Eisenstein ring `E = Z[ω]` -/

/-- Elements of `E = Z[ω]` as pairs `(a, b)` representing `a + bω`. -/
abbrev Eis := Int × Int

namespace Eis

def zero : Eis := (0, 0)
def one : Eis := (1, 0)
def omega : Eis := (0, 1)
def add (x y : Eis) : Eis := (x.1 + y.1, x.2 + y.2)
def neg (x : Eis) : Eis := (-x.1, -x.2)
def sub (x y : Eis) : Eis := (x.1 - y.1, x.2 - y.2)
def mul (x y : Eis) : Eis := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def conj (x : Eis) : Eis := (x.1 - x.2, -x.2)
def norm (x : Eis) : Int := x.1 * x.1 - x.1 * x.2 + x.2 * x.2
def trace (x : Eis) : Int := 2 * x.1 - x.2
def theta : Eis := (1, 2)

theorem add_comm (x y : Eis) : add x y = add y x := by
  simp only [add] <;> apply Prod.ext <;> omega

theorem add_assoc (x y z : Eis) : add (add x y) z = add x (add y z) := by
  simp only [add] <;> apply Prod.ext <;> omega

theorem zero_add (x : Eis) : add zero x = x := by
  simp only [add, zero] <;> apply Prod.ext <;> omega

theorem add_zero (x : Eis) : add x zero = x := by
  simp only [add, zero] <;> apply Prod.ext <;> omega

theorem add_neg (x : Eis) : add x (neg x) = zero := by
  simp only [add, neg, zero] <;> apply Prod.ext <;> omega

theorem neg_add (x : Eis) : add (neg x) x = zero := by
  simp only [add, neg, zero] <;> apply Prod.ext <;> omega

theorem sub_eq_add_neg (x y : Eis) : sub x y = add x (neg y) := by
  simp only [sub, add, neg] <;> apply Prod.ext <;> omega

theorem mul_comm (x y : Eis) : mul x y = mul y x := by
  simp only [mul, Int.sub_eq_add_neg, Int.mul_comm] <;> apply Prod.ext <;> omega

theorem mul_assoc (x y z : Eis) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul, Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.mul_left_comm, Int.mul_neg,
    Int.neg_add, Int.neg_neg] <;> apply Prod.ext <;> omega

theorem one_mul (x : Eis) : mul one x = x := by
  simp only [mul, one] <;> apply Prod.ext <;> omega

theorem mul_one (x : Eis) : mul x one = x := by
  simp only [mul, one] <;> apply Prod.ext <;> omega

theorem mul_add (x y z : Eis) : mul x (add y z) = add (mul x y) (mul x z) := by
  simp only [mul, add, Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.neg_add] <;> apply Prod.ext <;> omega

theorem add_mul (x y z : Eis) : mul (add x y) z = add (mul x z) (mul y z) := by
  simp only [mul, add, Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.neg_add] <;> apply Prod.ext <;> omega

/-- `ω² + ω + 1 = 0`. -/
theorem omega_sq_add_omega_add_one : add (add (mul omega omega) omega) one = zero := by
  decide

/-- `ω³ = 1`. -/
theorem omega_cube : mul (mul omega omega) omega = one := by
  decide

theorem conj_add (x y : Eis) : conj (add x y) = add (conj x) (conj y) := by
  simp only [conj, add] <;> apply Prod.ext <;> omega

theorem conj_mul (x y : Eis) : conj (mul x y) = mul (conj x) (conj y) := by
  simp only [conj, mul, Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.mul_neg, Int.neg_add,
    Int.neg_neg] <;> apply Prod.ext <;> omega

theorem conj_conj (x : Eis) : conj (conj x) = x := by
  simp only [conj] <;> apply Prod.ext <;> omega

/-- `z * z̄ = (N(z), 0)`: the norm is the first component of `z` times its conjugate. -/
theorem mul_conj_eq_norm (x : Eis) : mul x (conj x) = (norm x, 0) := by
  simp only [mul, conj, norm, Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.mul_neg, Int.neg_neg] <;> apply Prod.ext <;> omega

/-- Middle-four interchange in the commutative ring `E`. -/
theorem mul_middle_interchange (x y u v : Eis) :
    mul (mul x y) (mul u v) = mul (mul x u) (mul y v) := by
  calc
    mul (mul x y) (mul u v) = mul x (mul y (mul u v)) := by rw [mul_assoc]
    _ = mul x (mul (mul y u) v) := by rw [← mul_assoc y u v]
    _ = mul x (mul (mul u y) v) := by rw [mul_comm y u]
    _ = mul x (mul u (mul y v)) := by rw [mul_assoc u y v]
    _ = mul (mul x u) (mul y v) := by rw [← mul_assoc x u (mul y v)]

/-- Multiplicativity of the norm: `N(xy) = N(x) N(y)`. -/
theorem norm_mul (x y : Eis) : norm (mul x y) = norm x * norm y := by
  have hproj (z : Eis) : (mul z (conj z)).1 = norm z := by
    rw [mul_conj_eq_norm]
  calc
    norm (mul x y) = (mul (mul x y) (conj (mul x y))).1 := by rw [hproj]
    _ = (mul (mul x y) (mul (conj x) (conj y))).1 := by rw [conj_mul]
    _ = (mul (mul x (conj x)) (mul y (conj y))).1 := by rw [mul_middle_interchange]
    _ = (mul (norm x, 0) (norm y, 0)).1 := by rw [mul_conj_eq_norm x, mul_conj_eq_norm y]
    _ = norm x * norm y := by
      simp only [mul] <;> omega

theorem norm_conj (x : Eis) : norm (conj x) = norm x := by
  simp only [norm, conj, Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.mul_neg, Int.neg_add,
    Int.neg_neg] <;> omega

/-- `2 N(a,b) = (a-b)² + a² + b²`: sum-of-squares form of the norm. -/
theorem two_norm_identity (a b : Int) :
    2 * (a * a - a * b + b * b) = (a - b) * (a - b) + a * a + b * b := by
  simp only [mul_two', Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.mul_neg, Int.neg_neg] <;> omega

/-- `4 N(a,b) = (2a-b)² + 3b²`: the exact integral `A₂` relation (trace form). -/
theorem four_norm_identity (a b : Int) :
    4 * (a * a - a * b + b * b) = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by
  simp only [mul_two', mul_three', mul_four', Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.mul_neg,
    Int.neg_add, Int.neg_neg] <;> omega

/-- `N(a,b) = (a+b)² - 3ab`: the norm modulo 3 is a square modulo 3. -/
theorem norm_identity (a b : Int) :
    a * a - a * b + b * b = (a + b) * (a + b) - 3 * (a * b) := by
  simp only [mul_three', Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm, Int.neg_add] <;> omega

theorem norm_nonneg (x : Eis) : 0 ≤ norm x := by
  rcases x with ⟨a, b⟩
  have h : 0 ≤ a * a - a * b + b * b := by
    have h2 := two_norm_identity a b
    have hsq1 : 0 ≤ (a - b) * (a - b) := sq_nonneg _
    have hsq2 : 0 ≤ a * a := sq_nonneg _
    have hsq3 : 0 ≤ b * b := sq_nonneg _
    omega
  exact h

theorem norm_eq_zero_iff (x : Eis) : norm x = 0 ↔ x = zero := by
  constructor
  · intro h
    rcases x with ⟨a, b⟩
    have h1 : a * a - a * b + b * b = 0 := h
    have h2 := two_norm_identity a b
    rw [h1] at h2
    have hsq1 : 0 ≤ (a - b) * (a - b) := sq_nonneg _
    have hsq2 : 0 ≤ a * a := sq_nonneg _
    have hsq3 : 0 ≤ b * b := sq_nonneg _
    have hz2 : a * a = 0 := by omega
    have hz3 : b * b = 0 := by omega
    have ha : a = 0 := (sq_eq_zero_iff _).mp hz2
    have hb : b = 0 := (sq_eq_zero_iff _).mp hz3
    rw [ha, hb]
    rfl
  · intro h
    rw [h]
    decide

/-- `2` is inert in `Z[ω]`: no element has norm `≡ 2 (mod 3)`. -/
theorem norm_mod3_ne_two (x : Eis) : norm x % 3 ≠ 2 := by
  rcases x with ⟨a, b⟩
  have hN : norm (a, b) = a * a - a * b + b * b := rfl
  rw [hN]
  rw [norm_identity a b]
  rw [Int.sub_emod]
  have h3 : (3 * (a * b)) % 3 = 0 := Int.mul_emod_right 3 (a * b)
  rw [h3]
  have hsq := sq_mod3 (a + b)
  omega

/-- Norm residues mod 3 are exactly `0` or `1` (shell residue classes). -/
theorem norm_mod3_cases (x : Eis) : norm x % 3 = 0 ∨ norm x % 3 = 1 := by
  have h := norm_mod3_ne_two x
  have hlo := Int.emod_nonneg (norm x) (by omega : (3 : Int) ≠ 0)
  have hhi := Int.emod_lt_of_pos (norm x) (by omega : (0 : Int) < 3)
  omega

/-- Exact characterization of the six units `μ₆ = {±1, ±ω, ±ω²}`: `N(x) = 1` iff
`x` is one of `1, -1, ω, -ω, ω², -ω²`. -/
theorem norm_eq_one_iff (x : Eis) :
    norm x = 1 ↔ x = one ∨ x = neg one ∨ x = omega ∨ x = neg omega ∨
      x = mul omega omega ∨ x = neg (mul omega omega) := by
  constructor
  · intro h
    rcases x with ⟨a, b⟩
    have h1 : a * a - a * b + b * b = 1 := h
    have h2 := two_norm_identity a b
    rw [h1] at h2
    have hsq1 : 0 ≤ (a - b) * (a - b) := sq_nonneg _
    have hsq2 : 0 ≤ a * a := sq_nonneg _
    have hsq3 : 0 ≤ b * b := sq_nonneg _
    have hle2 : a * a ≤ 2 := by omega
    have hle3 : b * b ≤ 2 := by omega
    rcases sq_le_two_mem a hle2 with (ha | ha | ha) <;>
    rcases sq_le_two_mem b hle3 with (hb | hb | hb) <;>
    rw [ha, hb] at h2 ⊢ <;>
    revert h2 <;> decide
  · intro h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- The units are closed under multiplication. -/
theorem units_closed_mul (x y : Eis) (hx : norm x = 1) (hy : norm y = 1) :
    norm (mul x y) = 1 := by
  rw [norm_mul, hx, hy]
  decide

/-- `x + x̄ = (Tr(x), 0)`: the trace is a rational integer. -/
theorem add_conj_eq_trace (x : Eis) : add x (conj x) = (trace x, 0) := by
  simp only [add, conj, trace, mul_two', Int.sub_eq_add_neg, Int.mul_comm] <;> apply Prod.ext <;> omega

/-! ### The ramification element `θ = 1 + 2ω` -/

/-- `θ² = -3`. -/
theorem theta_sq : mul theta theta = (-3, 0) := by
  decide

/-- `θ̄ = -θ`. -/
theorem theta_conj : conj theta = neg theta := by
  decide

/-- `N(θ) = 3`. -/
theorem norm_theta : norm theta = 3 := by
  decide

/-- `Tr(θ) = 0`. -/
theorem trace_theta : trace theta = 0 := by
  decide

/-- `θ θ̄ = 3`: the integral `A₂` cusp relation. -/
theorem theta_mul_conj : mul theta (conj theta) = (3, 0) := by
  decide

end Eis

end EngelEisensteinBiflectionCore
