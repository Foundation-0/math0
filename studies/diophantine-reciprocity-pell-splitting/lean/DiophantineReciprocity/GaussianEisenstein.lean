import DiophantineReciprocity.QuadraticReciprocity

/-!
# Gaussian and Eisenstein integers

Both rings are instances of `ℤ[θ]` with `θ² = s θ + n`.

* Gaussian integers: `θ = i`, `s = 0`, `n = -1`, norm `a² + b²`.
* Eisenstein integers: `θ = ω`, `s = -1`, `n = -1`, so `ω² + ω + 1 = 0`, norm `a² - a b + b²`.

The form `a² + a b + b²` is the Eisenstein norm of `a - b ω`.
-/

namespace DiophantineReciprocity

/-! ## The rings `ℤ[θ]` -/

/-- The element `re + im θ` of `ℤ[θ]`, where `θ² = s θ + n`. -/
structure Quad (s n : Int) where
  re : Int
  im : Int
deriving DecidableEq

namespace Quad

variable {s n : Int}

theorem eq_of {x y : Quad s n} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

def ofInt (k : Int) : Quad s n := ⟨k, 0⟩
def zero : Quad s n := ⟨0, 0⟩
def one : Quad s n := ⟨1, 0⟩
def theta : Quad s n := ⟨0, 1⟩
def add (x y : Quad s n) : Quad s n := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : Quad s n) : Quad s n := ⟨-x.re, -x.im⟩
def sub (x y : Quad s n) : Quad s n := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : Quad s n) : Quad s n :=
  ⟨x.re * y.re + n * (x.im * y.im), x.re * y.im + x.im * y.re + s * (x.im * y.im)⟩

/-- The conjugate, which sends `θ` to `s - θ`. -/
def conj (x : Quad s n) : Quad s n := ⟨x.re + s * x.im, -x.im⟩

/-- The norm `a² + s a b - n b²`. -/
def norm (x : Quad s n) : Int := x.re * x.re + s * (x.re * x.im) - n * (x.im * x.im)

instance : Add (Quad s n) := ⟨add⟩
instance : Neg (Quad s n) := ⟨neg⟩
instance : Sub (Quad s n) := ⟨sub⟩
instance : Mul (Quad s n) := ⟨mul⟩

theorem add_re (x y : Quad s n) : (x + y).re = x.re + y.re := rfl
theorem add_im (x y : Quad s n) : (x + y).im = x.im + y.im := rfl
theorem neg_re (x : Quad s n) : (-x).re = -x.re := rfl
theorem neg_im (x : Quad s n) : (-x).im = -x.im := rfl
theorem sub_re (x y : Quad s n) : (x - y).re = x.re - y.re := rfl
theorem sub_im (x y : Quad s n) : (x - y).im = x.im - y.im := rfl
theorem mul_re (x y : Quad s n) : (x * y).re = x.re * y.re + n * (x.im * y.im) := rfl
theorem mul_im (x y : Quad s n) :
    (x * y).im = x.re * y.im + x.im * y.re + s * (x.im * y.im) := rfl

/-! ### Ring laws -/

theorem add_assoc (x y z : Quad s n) : x + y + z = x + (y + z) := by
  apply eq_of <;> simp only [add_re, add_im] <;> omega
theorem add_comm (x y : Quad s n) : x + y = y + x := by
  apply eq_of <;> simp only [add_re, add_im] <;> omega
theorem add_zero (x : Quad s n) : x + zero = x := by
  apply eq_of <;> simp only [add_re, add_im, zero] <;> omega
theorem add_neg (x : Quad s n) : x + -x = zero := by
  apply eq_of <;> simp only [add_re, add_im, neg_re, neg_im, zero] <;> omega
theorem sub_eq (x y : Quad s n) : x - y = x + -y := by
  apply eq_of <;> simp only [add_re, add_im, neg_re, neg_im, sub_re, sub_im] <;> omega
theorem mul_comm (x y : Quad s n) : x * y = y * x := by
  apply eq_of <;> simp only [mul_re, mul_im] <;> grind
theorem mul_assoc (x y z : Quad s n) : x * y * z = x * (y * z) := by
  apply eq_of <;> simp only [mul_re, mul_im] <;> grind
theorem one_mul (x : Quad s n) : one * x = x := by
  apply eq_of <;> simp only [mul_re, mul_im, one] <;> grind
theorem mul_one (x : Quad s n) : x * one = x := by rw [mul_comm, one_mul]
theorem mul_add (x y z : Quad s n) : x * (y + z) = x * y + x * z := by
  apply eq_of <;> simp only [mul_re, mul_im, add_re, add_im] <;> grind
theorem zero_mul (x : Quad s n) : zero * x = zero := by
  apply eq_of <;> simp only [mul_re, mul_im, zero] <;> grind

/-- The defining relation `θ² = s θ + n`. -/
theorem theta_sq : (theta : Quad s n) * theta = ofInt s * theta + ofInt n := by
  apply eq_of <;> simp only [mul_re, mul_im, add_re, add_im, theta, ofInt] <;> grind

/-! ### Norm and units -/

/-- **The norm is multiplicative.** -/
theorem norm_mul (x y : Quad s n) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_re, mul_im]; grind

theorem mul_conj (x : Quad s n) : x * conj x = ofInt (norm x) := by
  apply eq_of <;> simp only [mul_re, mul_im, conj, ofInt, norm] <;> grind

theorem norm_conj (x : Quad s n) : norm (conj x) = norm x := by
  simp only [norm, conj]; grind

theorem norm_ofInt (k : Int) : norm (ofInt k : Quad s n) = k * k := by
  simp only [norm, ofInt]; grind

theorem norm_one : norm (one : Quad s n) = 1 := by simp [norm, one]

def IsUnit (x : Quad s n) : Prop := ∃ y, x * y = one

/-- `x` divides `y`. -/
def Divides (x y : Quad s n) : Prop := ∃ c, y = x * c

/-- A nonunit that has no factorization into two nonunits. -/
def Irreducible (x : Quad s n) : Prop :=
  ¬ IsUnit x ∧ ∀ y z, x = y * z → IsUnit y ∨ IsUnit z

theorem isUnit_of_norm_one {x : Quad s n} (h : norm x = 1) : IsUnit x :=
  ⟨conj x, by rw [mul_conj, h]; rfl⟩

/-- What the two rings have in common: a definite norm and division with remainder. -/
structure Euclidean (s n : Int) : Prop where
  norm_nonneg : ∀ x : Quad s n, 0 ≤ norm x
  norm_eq_zero : ∀ x : Quad s n, norm x = 0 → x = zero
  division : ∀ a b : Quad s n, b ≠ zero → ∃ q, norm (a - b * q) < norm b

theorem norm_eq_one_of_isUnit (E : Euclidean s n) {x : Quad s n} (h : IsUnit x) :
    norm x = 1 := by
  obtain ⟨y, hy⟩ := h
  have h1 : norm x * norm y = 1 := by rw [← norm_mul, hy, norm_one]
  have h2 := E.norm_nonneg x
  have h3 : (norm x).natAbs * (norm y).natAbs = 1 := by rw [← Int.natAbs_mul, h1]; rfl
  have h4 : (norm x).natAbs = 1 := Nat.dvd_one.mp ⟨_, h3.symm⟩
  omega

/-- **Bezout in `ℤ[θ]`**, by the Euclidean algorithm. -/
theorem bezout (E : Euclidean s n) (k : Nat) (a b : Quad s n) (hk : norm b < k) :
    ∃ g u v, g = a * u + b * v ∧ Divides g a ∧ Divides g b := by
  induction k generalizing a b with
  | zero => have := E.norm_nonneg b; omega
  | succ k ih =>
    by_cases hb : b = zero
    · refine ⟨a, one, zero, ?_, ⟨one, (mul_one a).symm⟩, ⟨zero, ?_⟩⟩
      · rw [hb, zero_mul, mul_one, add_zero]
      · rw [hb, mul_comm, zero_mul]
    · obtain ⟨q, hq⟩ := E.division a b hb
      obtain ⟨g, u, v, hg, ⟨c, hc⟩, ⟨e, he⟩⟩ := ih b (a - b * q) (by omega)
      refine ⟨g, v, u - q * v, ?_, ⟨q * c + e, ?_⟩, ⟨c, hc⟩⟩
      · rw [hg]
        apply eq_of <;> simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im] <;> grind
      · have h1 : a = b * q + (a - b * q) := by
          apply eq_of <;> simp only [add_re, add_im, sub_re, sub_im] <;> omega
        rw [mul_add, ← he, h1]
        have h2 : b * q = g * (q * c) := by
          rw [mul_comm q c, ← mul_assoc, ← hc]
        rw [← h2]
        apply eq_of <;> simp only [add_re, add_im, sub_re, sub_im] <;> omega

end Quad

open Quad

/-- The divisors of the square of a prime. -/
theorem divisor_prime_sq {p m k : Nat} (hp : Prime p) (h : m * k = p * p) :
    m = 1 ∨ m = p ∨ m = p * p := by
  have hp0 := hp.pos
  by_cases h1 : p ∣ m
  · obtain ⟨c, rfl⟩ := h1
    have h2 : c * k = p := by
      rw [Nat.mul_assoc] at h; exact Nat.eq_of_mul_eq_mul_left hp0 h
    rcases hp.2 c ⟨k, h2.symm⟩ with h3 | h3
    · right; left; rw [h3, Nat.mul_one]
    · right; right; rw [h3]
  · have h2 : p ∣ k := (euclid_lemma hp ⟨p, h⟩).resolve_left h1
    obtain ⟨c, rfl⟩ := h2
    have h3 : m * c = p := by
      have : p * (m * c) = p * p := by rw [← h]; grind
      exact Nat.eq_of_mul_eq_mul_left hp0 this
    rcases hp.2 m ⟨c, h3.symm⟩ with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (Or.inl h4)

theorem im_ofInt_mul {s n : Int} (k : Int) (x : Quad s n) : (ofInt k * x).im = k * x.im := by
  simp only [mul_im, ofInt]; grind

/-- **Splitting principle.** If a prime `p` divides the norm of an element whose `θ`
coordinate is `±1`, then `p` is itself a norm. -/
theorem prime_is_norm {s n : Int} (E : Euclidean s n) {p : Nat} (hp : Prime p) {z : Quad s n}
    (him : z.im = 1 ∨ z.im = -1) (hd : (p : Int) ∣ norm z) : ∃ w : Quad s n, norm w = p := by
  have hp2 := hp.two_le
  have hbad : ∀ c : Int, (p : Int) * c ≠ 1 ∧ (p : Int) * c ≠ -1 := by
    intro c
    constructor
    · intro h; exact not_dvd_of_lt (p := p) (k := 1) (by omega) (by omega) ⟨c, h.symm⟩
    · intro h; exact not_dvd_neg_one hp ⟨c, h.symm⟩
  obtain ⟨g, u, v, hg, ⟨c, hc⟩, ⟨e, he⟩⟩ :=
    Quad.bezout E ((norm z).toNat + 1) (ofInt p) z (by have := E.norm_nonneg z; omega)
  have h1 : norm g * norm c = (p : Int) * p := by rw [← norm_mul, ← hc, norm_ofInt]
  have h2 : (norm g).toNat * (norm c).toNat = p * p := by
    have e1 := Int.toNat_of_nonneg (E.norm_nonneg g)
    have e2 := Int.toNat_of_nonneg (E.norm_nonneg c)
    have : (((norm g).toNat * (norm c).toNat : Nat) : Int) = ((p * p : Nat) : Int) := by
      rw [Int.natCast_mul, e1, e2, h1, Int.natCast_mul]
    exact Int.ofNat_inj.mp this
  have hg0 := E.norm_nonneg g
  rcases divisor_prime_sq hp h2 with h3 | h3 | h3
  · -- `g` is a unit, so `p` divides the conjugate of `z`
    exfalso
    have h4 : norm g = 1 := by omega
    obtain ⟨t, ht⟩ := hd
    have h5 : g * conj z = ofInt p * (u * conj z + ofInt t * v) := by
      have h6 : g * conj z = ofInt p * (u * conj z) + (z * conj z) * v := by
        rw [hg]
        apply eq_of <;> simp only [mul_re, mul_im, add_re, add_im] <;> grind
      rw [h6, mul_conj, ht]
      apply eq_of <;> simp only [mul_re, mul_im, add_re, add_im, ofInt] <;> grind
    have h7 : conj z = ofInt p * ((u * conj z + ofInt t * v) * conj g) := by
      rw [← mul_assoc, ← h5, mul_comm g, mul_assoc, mul_conj, h4]
      exact (mul_one _).symm
    have h8 : (conj z).im = -z.im := rfl
    have h9 := h8
    rw [h7, im_ofInt_mul] at h9
    rcases him with h | h <;> rw [h] at h9
    · exact (hbad _).2 h9
    · exact (hbad _).1 h9
  · exact ⟨g, by omega⟩
  · -- `g` is an associate of `p`, so `p` divides `z`
    exfalso
    have h4 : norm c = 1 := by
      have h5 : p * p * (norm c).toNat = p * p * 1 := by rw [← h3, h2, h3, Nat.mul_one]
      have h6 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) h5
      omega
    have h5 : g = ofInt p * conj c := by
      rw [hc, mul_assoc, mul_conj, h4]; exact (mul_one _).symm
    have h6 : z.im = (p : Int) * (conj c * e).im := by
      rw [← im_ofInt_mul, ← mul_assoc, ← h5, ← he]
    rcases him with h | h <;> rw [h] at h6
    · exact (hbad _).1 h6.symm
    · exact (hbad _).2 h6.symm

/-- If no element has norm `p`, the prime `p` stays irreducible. -/
theorem irreducible_of_no_norm {s n : Int} (E : Euclidean s n) {p : Nat} (hp : Prime p)
    (h : ∀ w : Quad s n, norm w ≠ p) : Irreducible (ofInt p : Quad s n) := by
  have hp2 := hp.two_le
  constructor
  · intro hu
    have h1 := norm_eq_one_of_isUnit E hu
    rw [norm_ofInt] at h1
    have := Int.mul_le_mul (show (2 : Int) ≤ p by omega) (show (2 : Int) ≤ p by omega)
      (by decide) (by omega)
    omega
  · intro y z hyz
    have h1 : norm y * norm z = (p : Int) * p := by rw [← norm_mul, ← hyz, norm_ofInt]
    have e1 := Int.toNat_of_nonneg (E.norm_nonneg y)
    have e2 := Int.toNat_of_nonneg (E.norm_nonneg z)
    have h2 : (norm y).toNat * (norm z).toNat = p * p := by
      have : (((norm y).toNat * (norm z).toNat : Nat) : Int) = ((p * p : Nat) : Int) := by
        rw [Int.natCast_mul, e1, e2, h1, Int.natCast_mul]
      exact Int.ofNat_inj.mp this
    rcases divisor_prime_sq hp h2 with h3 | h3 | h3
    · exact Or.inl (isUnit_of_norm_one (by omega))
    · exact absurd (by omega) (h y)
    · have h5 : p * p * (norm z).toNat = p * p * 1 := by rw [← h3, h2, h3, Nat.mul_one]
      have h6 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) h5
      exact Or.inr (isUnit_of_norm_one (by omega))

/-- If `p` is the norm of `w`, then `p = w · conj w` is a proper factorization. -/
theorem not_irreducible_of_norm {s n : Int} (E : Euclidean s n) {p : Nat} (hp : Prime p)
    {w : Quad s n} (hw : norm w = p) : ¬ Irreducible (ofInt p : Quad s n) := by
  have hp2 := hp.two_le
  intro h
  rcases h.2 w (conj w) (by rw [mul_conj, hw]) with h1 | h1
  · have := norm_eq_one_of_isUnit E h1; omega
  · have := norm_eq_one_of_isUnit E h1; rw [norm_conj] at this; omega

/-! ## Rounded division -/

/-- The integer nearest to `x / m`, for `m > 0`. -/
def roundDiv (x m : Int) : Int := (2 * x + m) / (2 * m)

theorem roundDiv_spec {x m : Int} (hm : 0 < m) :
    -m ≤ 2 * (x - m * roundDiv x m) ∧ 2 * (x - m * roundDiv x m) ≤ m := by
  have h1 := Int.mul_ediv_add_emod (2 * x + m) (2 * m)
  have h2 := Int.emod_nonneg (2 * x + m) (show 2 * m ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * x + m) (show 0 < 2 * m by omega)
  have h4 : 2 * m * ((2 * x + m) / (2 * m)) = 2 * (m * roundDiv x m) := Int.mul_assoc _ _ _
  omega

theorem four_sq_le {e m : Int} (h1 : -m ≤ 2 * e) (h2 : 2 * e ≤ m) : 4 * (e * e) ≤ m * m := by
  have := Int.mul_nonneg (show 0 ≤ m - 2 * e by omega) (show 0 ≤ m + 2 * e by omega)
  grind

/-- The quotient of `a` by `b`: round both coordinates of `a · conj b / N(b)`. -/
def quot {s n : Int} (a b : Quad s n) : Quad s n :=
  ⟨roundDiv (a * conj b).re (norm b), roundDiv (a * conj b).im (norm b)⟩

/-- The remainder that goes with `quot`. -/
def rem {s n : Int} (a b : Quad s n) : Quad s n := a - b * quot a b

theorem division_identity {s n : Int} (a b : Quad s n) : a = b * quot a b + rem a b := by
  unfold rem; apply eq_of <;> simp only [add_re, add_im, sub_re, sub_im] <;> omega

theorem rem_mul_conj {s n : Int} (a b : Quad s n) :
    rem a b * conj b = ⟨(a * conj b).re - norm b * roundDiv (a * conj b).re (norm b),
      (a * conj b).im - norm b * roundDiv (a * conj b).im (norm b)⟩ := by
  obtain ⟨q, hq⟩ : ∃ q, q = quot a b := ⟨_, rfl⟩
  have h1 : roundDiv (a * conj b).re (norm b) = q.re := by rw [hq]; rfl
  have h2 : roundDiv (a * conj b).im (norm b) = q.im := by rw [hq]; rfl
  rw [h1, h2, rem, ← hq]
  apply eq_of <;> simp only [mul_re, mul_im, sub_re, sub_im, conj, norm] <;> grind

theorem quad_norm_mk (s n a b : Int) :
    norm (⟨a, b⟩ : Quad s n) = a * a + s * (a * b) - n * (b * b) := rfl

/-! ## Gaussian integers -/

/-- `ℤ[i]` with `i² = -1`. -/
abbrev GaussianInt := Quad 0 (-1)

theorem gaussian_i_sq : (theta : GaussianInt) * theta = ofInt (-1) := by decide

theorem gaussian_norm (a b : Int) : norm (⟨a, b⟩ : GaussianInt) = a * a + b * b := by
  rw [quad_norm_mk]; omega

/-- **Euclidean division in `ℤ[i]`**: the explicit remainder satisfies `2 N(r) ≤ N(b)`. -/
theorem gaussian_division (a b : GaussianInt) (hb : b ≠ zero) :
    a = b * quot a b + rem a b ∧ 2 * norm (rem a b) ≤ norm b ∧ norm (rem a b) < norm b := by
  have hN : 0 < norm b := by
    obtain ⟨x, y⟩ := b
    rw [gaussian_norm]
    have h1 := int_sq_nonneg x
    have h2 := int_sq_nonneg y
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · subst hx; subst hy; exact absurd rfl hb
      · have := int_sq_pos hy; omega
    · have := int_sq_pos hx; omega
  have h0 : norm (rem a b) * norm b = norm (rem a b * conj b) := by rw [norm_mul, norm_conj]
  rw [rem_mul_conj] at h0
  have h1 := h0.trans (gaussian_norm _ _)
  clear h0
  have hr := roundDiv_spec (x := (a * conj b).re) hN
  have hi := roundDiv_spec (x := (a * conj b).im) hN
  have e1 := four_sq_le hr.1 hr.2
  have e2 := four_sq_le hi.1 hi.2
  have key : 2 * norm (rem a b) ≤ norm b := by
    refine Int.le_of_mul_le_mul_right (a := norm b) ?_ hN
    rw [Int.mul_assoc, h1]; omega
  exact ⟨division_identity a b, key, by omega⟩

theorem gaussian_euclidean : Euclidean 0 (-1) where
  norm_nonneg := fun ⟨a, b⟩ => by
    rw [gaussian_norm]; have := int_sq_nonneg a; have := int_sq_nonneg b; omega
  norm_eq_zero := fun ⟨a, b⟩ h => by
    rw [gaussian_norm] at h
    have h1 := int_sq_nonneg a; have h2 := int_sq_nonneg b
    have ha : a = 0 := by
      by_cases ha : a = 0
      · exact ha
      · have := int_sq_pos ha; omega
    have hb : b = 0 := by
      by_cases hb : b = 0
      · exact hb
      · have := int_sq_pos hb; omega
    rw [ha, hb]; rfl
  division := fun a b hb => ⟨quot a b, (gaussian_division a b hb).2.2⟩

theorem abs_le_one_of_sq {a : Int} (h : a * a ≤ 1) : a = 0 ∨ a = 1 ∨ a = -1 := by
  by_cases h1 : 2 ≤ a
  · have := Int.mul_le_mul h1 h1 (by decide) (by omega); omega
  · by_cases h2 : a ≤ -2
    · have h3 := Int.mul_le_mul (show 2 ≤ -a by omega) (show 2 ≤ -a by omega) (by decide)
        (by omega)
      rw [Int.neg_mul_neg] at h3; omega
    · omega

/-- **The four Gaussian units** `1, -1, i, -i`. -/
theorem gaussian_units (x : GaussianInt) :
    IsUnit x ↔ x = ⟨1, 0⟩ ∨ x = ⟨-1, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ := by
  constructor
  · intro h
    have h1 := norm_eq_one_of_isUnit gaussian_euclidean h
    obtain ⟨a, b⟩ := x
    rw [gaussian_norm] at h1
    have h2 := int_sq_nonneg a; have h3 := int_sq_nonneg b
    rcases abs_le_one_of_sq (show a * a ≤ 1 by omega) with rfl | rfl | rfl <;>
      rcases abs_le_one_of_sq (show b * b ≤ 1 by omega) with rfl | rfl | rfl <;>
      first | omega | simp
  · rintro (h | h | h | h) <;> rw [h] <;> exact isUnit_of_norm_one (by decide)

/-! ## Eisenstein integers -/

/-- `ℤ[ω]` with `ω² + ω + 1 = 0`. -/
abbrev EisensteinInt := Quad (-1) (-1)

theorem eisenstein_omega : (theta : EisensteinInt) * theta + theta + one = zero := by decide

theorem eisenstein_norm (a b : Int) :
    norm (⟨a, b⟩ : EisensteinInt) = a * a - a * b + b * b := by
  rw [quad_norm_mk]; omega

/-- `a² + a b + b²` is the norm of `a - b ω`. -/
theorem loeschian_norm (a b : Int) :
    norm (⟨a, -b⟩ : EisensteinInt) = a * a + a * b + b * b := by
  rw [eisenstein_norm]; grind

theorem four_eisenstein_norm (a b : Int) :
    4 * (a * a - a * b + b * b) = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by grind

theorem eisenstein_norm_symm (a b : Int) : a * a - a * b + b * b = b * b - b * a + a * a := by
  grind

/-- **Euclidean division in `ℤ[ω]`**: the explicit remainder satisfies `4 N(r) ≤ 3 N(b)`. -/
theorem eisenstein_division (a b : EisensteinInt) (hb : b ≠ zero) :
    a = b * quot a b + rem a b ∧ 4 * norm (rem a b) ≤ 3 * norm b ∧
      norm (rem a b) < norm b := by
  have hN : 0 < norm b := by
    obtain ⟨x, y⟩ := b
    rw [eisenstein_norm]
    have h := four_eisenstein_norm x y
    have h1 := int_sq_nonneg (2 * x - y)
    have h2 := int_sq_nonneg y
    by_cases hy : y = 0
    · by_cases hx : x = 0
      · subst hx; subst hy; exact absurd rfl hb
      · have := int_sq_pos hx; subst hy; omega
    · have := int_sq_pos hy; omega
  have h0 : norm (rem a b) * norm b = norm (rem a b * conj b) := by rw [norm_mul, norm_conj]
  rw [rem_mul_conj] at h0
  have h1 := h0.trans (eisenstein_norm _ _)
  clear h0
  have hr := roundDiv_spec (x := (a * conj b).re) hN
  have hi := roundDiv_spec (x := (a * conj b).im) hN
  generalize (a * conj b).re - norm b * roundDiv (a * conj b).re (norm b) = e at h1 hr
  generalize (a * conj b).im - norm b * roundDiv (a * conj b).im (norm b) = f at h1 hi
  have e1 := four_sq_le hr.1 hr.2
  have e2 := four_sq_le hi.1 hi.2
  have e3 : 0 ≤ (e + f) * (e + f) := int_sq_nonneg _
  have e4 : (e + f) * (e + f) = e * e + 2 * (e * f) + f * f := by grind
  have key : 4 * norm (rem a b) ≤ 3 * norm b := by
    refine Int.le_of_mul_le_mul_right (a := norm b) ?_ hN
    rw [Int.mul_assoc, h1, Int.mul_assoc]; omega
  exact ⟨division_identity a b, key, by omega⟩

theorem eisenstein_euclidean : Euclidean (-1) (-1) where
  norm_nonneg := fun ⟨a, b⟩ => by
    rw [eisenstein_norm]
    have := four_eisenstein_norm a b
    have := int_sq_nonneg (2 * a - b); have := int_sq_nonneg b; omega
  norm_eq_zero := fun ⟨a, b⟩ h => by
    rw [eisenstein_norm] at h
    have h0 := four_eisenstein_norm a b
    have h1 := int_sq_nonneg (2 * a - b); have h2 := int_sq_nonneg b
    have hb : b = 0 := by
      by_cases hb : b = 0
      · exact hb
      · have := int_sq_pos hb; omega
    subst hb
    have ha : a = 0 := by
      by_cases ha : a = 0
      · exact ha
      · have := int_sq_pos ha; omega
    rw [ha]; rfl
  division := fun a b hb => ⟨quot a b, (eisenstein_division a b hb).2.2⟩

/-- **The six Eisenstein units** `±1, ±ω, ±(1 + ω)`. -/
theorem eisenstein_units (x : EisensteinInt) :
    IsUnit x ↔ x = ⟨1, 0⟩ ∨ x = ⟨-1, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ ∨ x = ⟨1, 1⟩ ∨
      x = ⟨-1, -1⟩ := by
  constructor
  · intro h
    have h1 := norm_eq_one_of_isUnit eisenstein_euclidean h
    obtain ⟨a, b⟩ := x
    rw [eisenstein_norm] at h1
    have h2 := four_eisenstein_norm a b
    have h3 := four_eisenstein_norm b a
    have h4 := int_sq_nonneg (2 * a - b); have h5 := int_sq_nonneg (2 * b - a)
    have h6 := eisenstein_norm_symm a b
    rcases abs_le_one_of_sq (show a * a ≤ 1 by omega) with rfl | rfl | rfl <;>
      rcases abs_le_one_of_sq (show b * b ≤ 1 by omega) with rfl | rfl | rfl <;>
      first | omega | simp
  · rintro (h | h | h | h | h | h) <;> rw [h] <;> exact isUnit_of_norm_one (by decide)

/-! ## Sums of two squares -/

/-- `n` is a sum of two integer squares. -/
def SumTwoSquares (n : Nat) : Prop := ∃ a b : Int, (n : Int) = a * a + b * b

/-- `n` has the form `a² + a b + b²`. -/
def Loeschian (n : Nat) : Prop := ∃ a b : Int, (n : Int) = a * a + a * b + b * b

/-- **Brahmagupta-Fibonacci identity.** -/
theorem two_square_identity (a b c d : Int) :
    (a * a + b * b) * (c * c + d * d) =
      (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) := by grind

/-- **Loeschian composition identity.** -/
theorem loeschian_identity (a b c d : Int) :
    (a * a + a * b + b * b) * (c * c + c * d + d * d) =
      (a * c - b * d) * (a * c - b * d) + (a * c - b * d) * (a * d + b * c + b * d) +
        (a * d + b * c + b * d) * (a * d + b * c + b * d) := by grind

theorem SumTwoSquares.mul {m n : Nat} (h : SumTwoSquares m) (h' : SumTwoSquares n) :
    SumTwoSquares (m * n) := by
  obtain ⟨a, b, h1⟩ := h; obtain ⟨c, d, h2⟩ := h'
  exact ⟨_, _, by rw [Int.natCast_mul, h1, h2, two_square_identity]⟩

theorem Loeschian.mul {m n : Nat} (h : Loeschian m) (h' : Loeschian n) :
    Loeschian (m * n) := by
  obtain ⟨a, b, h1⟩ := h; obtain ⟨c, d, h2⟩ := h'
  exact ⟨a * c - b * d, a * d + b * c + b * d, by
    rw [Int.natCast_mul, h1, h2, loeschian_identity]⟩

/-- **Fermat's two-square theorem.** Every prime `p ≡ 1 (mod 4)` is a sum of two squares. The
square root of `-1` comes from the first supplementary law. -/
theorem fermat_two_squares {p : Nat} (hp : Prime p) (h : p % 4 = 1) : SumTwoSquares p := by
  obtain ⟨x, hx⟩ := (neg_one_square_iff hp (by omega)).mpr h
  obtain ⟨w, hw⟩ := prime_is_norm gaussian_euclidean hp (z := ⟨x, 1⟩) (Or.inl rfl) (by
    rw [gaussian_norm]; obtain ⟨c, hc⟩ := hx; exact ⟨c, by omega⟩)
  obtain ⟨a, b⟩ := w
  exact ⟨a, b, by rw [← hw, gaussian_norm]⟩

theorem two_is_sum : SumTwoSquares 2 := ⟨1, 1, by decide⟩

/-- **Two-square obstruction**: no `n ≡ 3 (mod 4)` is a sum of two squares. -/
theorem two_square_obstruction {n : Nat} (h : n % 4 = 3) : ¬ SumTwoSquares n := by
  rintro ⟨a, b, hab⟩
  have h1 := sq_mod_four a
  have h2 := sq_mod_four b
  omega

/-- **Gaussian splitting law**: a prime stays irreducible in `ℤ[i]` exactly when it is
`3 (mod 4)`. -/
theorem gaussian_irreducible_iff {p : Nat} (hp : Prime p) :
    Irreducible (ofInt p : GaussianInt) ↔ p % 4 = 3 := by
  constructor
  · intro h
    by_cases h3 : p % 4 = 3
    · exact h3
    · exfalso
      have hs : SumTwoSquares p := by
        by_cases h2 : p = 2
        · rw [h2]; exact two_is_sum
        · have := odd_of_prime hp h2; exact fermat_two_squares hp (by omega)
      obtain ⟨a, b, hab⟩ := hs
      exact not_irreducible_of_norm gaussian_euclidean hp (w := ⟨a, b⟩)
        (by rw [gaussian_norm, hab]) h
  · intro h
    refine irreducible_of_no_norm gaussian_euclidean hp fun ⟨a, b⟩ hw => ?_
    rw [gaussian_norm] at hw
    exact two_square_obstruction h ⟨a, b, hw.symm⟩

/-- A prime `p ≡ 1 (mod 4)` has only one representation by positive squares, up to order. -/
theorem two_squares_unique {p : Nat} (hp : Prime p) {a b c d : Int} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h1 : (p : Int) = a * a + b * b) (h2 : (p : Int) = c * c + d * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have key : ∀ a b c d : Int, 0 < a → 0 < b → 0 < c → 0 < d → (p : Int) = a * a + b * b →
      (p : Int) = c * c + d * d → (p : Int) ∣ a * d - b * c → a = c ∧ b = d := by
    intro a b c d ha hb hc hd h1 h2 h3
    have e1 : (p : Int) * p = (a * c + b * d) * (a * c + b * d) +
        (a * d - b * c) * (a * d - b * c) := by
      have : (p : Int) * p = (a * a + b * b) * (c * c + d * d) := by rw [← h1, ← h2]
      rw [this]; grind
    have hac := Int.mul_pos ha hc
    have hbd := Int.mul_pos hb hd
    have hsum := Int.mul_pos (show 0 < a * c + b * d by omega) (show 0 < a * c + b * d by omega)
    have h4 : a * d - b * c = 0 := by
      by_cases h4 : a * d - b * c = 0
      · exact h4
      · exfalso
        obtain ⟨t, ht⟩ := h3
        have ht0 : t ≠ 0 := by intro h; rw [h] at ht; omega
        have h5 := int_sq_pos ht0
        have h6 : (a * d - b * c) * (a * d - b * c) = (p : Int) * p * (t * t) := by
          rw [ht]; grind
        have h7 := Int.mul_le_mul_of_nonneg_left h5 (int_sq_nonneg (p : Int))
        omega
    have h5 : a * c + b * d = p := by
      have h6 : (a * c + b * d) * (a * c + b * d) = (p : Int) * p := by
        rw [e1, h4]; omega
      have h7 : ¬ a * c + b * d < p := fun h => by
        have := Int.mul_self_lt_mul_self (show 0 ≤ a * c + b * d by omega) h; omega
      have h8 : ¬ (p : Int) < a * c + b * d := fun h => by
        have := Int.mul_self_lt_mul_self (show 0 ≤ (p : Int) by omega) h; omega
      omega
    have h6 : (a - c) * (a - c) + (b - d) * (b - d) = 0 := by grind
    have h7 := int_sq_nonneg (a - c)
    have h8 := int_sq_nonneg (b - d)
    have h9 : a - c = 0 := (Int.mul_eq_zero.mp (show (a - c) * (a - c) = 0 by omega)).elim id id
    have h10 : b - d = 0 := (Int.mul_eq_zero.mp (show (b - d) * (b - d) = 0 by omega)).elim id id
    omega
  have hprod : (p : Int) ∣ (a * d - b * c) * (a * d + b * c) := by
    refine ⟨a * a - c * c, ?_⟩
    have e1 : (a * d - b * c) * (a * d + b * c) =
        a * a * (c * c + d * d) - (a * a + b * b) * (c * c) := by grind
    rw [e1, ← h1, ← h2]; grind
  rcases euclid_lemma_int hp hprod with h | h
  · exact Or.inl (key a b c d ha hb hc hd h1 h2 h)
  · refine Or.inr (key a b d c ha hb hd hc h1 (by omega) (hp.dvd_of_dvd_sq ?_))
    obtain ⟨t, ht⟩ := h
    refine ⟨p - p * (t * t), ?_⟩
    have e1 : (a * c - b * d) * (a * c - b * d) =
        (a * a + b * b) * (c * c + d * d) - (a * d + b * c) * (a * d + b * c) := by grind
    rw [e1, ← h1, ← h2, ht]; grind

/-! ## The splitting theorem for `a² + a b + b²` -/

/-- **Euler's theorem.** Every prime `p ≡ 1 (mod 3)` has the form `a² + a b + b²`. The square
root of `-3` comes from quadratic reciprocity. -/
theorem euler_loeschian {p : Nat} (hp : Prime p) (h : p % 3 = 1) : Loeschian p := by
  have h2 : p ≠ 2 := by omega
  have hodd := odd_of_prime hp h2
  obtain ⟨x, hx⟩ := (neg_three_square_iff hp h2 (by omega)).mpr h
  -- choose an odd square root and halve it
  obtain ⟨y, hy⟩ : ∃ y : Int, Cong p ((2 * y + 1) * (2 * y + 1)) (-3) := by
    by_cases ho : x % 2 = 1
    · exact ⟨(x - 1) / 2, by rw [show 2 * ((x - 1) / 2) + 1 = x by omega]; exact hx⟩
    · refine ⟨(x + p - 1) / 2, ?_⟩
      rw [show 2 * ((x + p - 1) / 2) + 1 = x + p by omega]
      obtain ⟨c, hc⟩ := hx
      exact ⟨c + 2 * x + p, by grind⟩
  have h4 : (p : Int) ∣ 4 * (y * y + y + 1) := by
    obtain ⟨c, hc⟩ := hy; exact ⟨c, by grind⟩
  have hn4 : ¬ (p : Int) ∣ 4 := by
    intro h5
    have h6 : (p : Int) ∣ 2 * 2 := h5
    exact not_dvd_of_lt (p := p) (k := 2) (by omega) (by have := hp.two_le; omega)
      (hp.dvd_of_dvd_sq h6)
  have h5 := (euclid_lemma_int hp h4).resolve_left hn4
  obtain ⟨w, hw⟩ := prime_is_norm eisenstein_euclidean hp (z := ⟨y, -1⟩) (Or.inr rfl) (by
    rw [loeschian_norm]; obtain ⟨c, hc⟩ := h5; exact ⟨c, by omega⟩)
  obtain ⟨a, b⟩ := w
  refine ⟨a, -b, ?_⟩
  rw [← hw, eisenstein_norm]; grind

theorem three_is_loeschian : Loeschian 3 := ⟨1, 1, by decide⟩

/-- **Obstruction**: no `n ≡ 2 (mod 3)` has the form `a² + a b + b²`. -/
theorem loeschian_obstruction {n : Nat} (h : n % 3 = 2) : ¬ Loeschian n := by
  rintro ⟨a, b, hab⟩
  have h1 : 4 * (n : Int) = (2 * a + b) * (2 * a + b) + 3 * (b * b) := by rw [hab]; grind
  generalize 2 * a + b = u at h1
  have hu : u * u % 3 = 0 ∨ u * u % 3 = 1 := by
    have hc : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases hc with hc | hc | hc <;> simp [Int.mul_emod, hc]
  omega

/-- **Eisenstein splitting law**: a prime stays irreducible in `ℤ[ω]` exactly when it is
`2 (mod 3)`. -/
theorem eisenstein_irreducible_iff {p : Nat} (hp : Prime p) :
    Irreducible (ofInt p : EisensteinInt) ↔ p % 3 = 2 := by
  constructor
  · intro h
    by_cases h3 : p % 3 = 2
    · exact h3
    · exfalso
      have hs : Loeschian p := by
        by_cases h2 : p = 3
        · rw [h2]; exact three_is_loeschian
        · have h4 := not_dvd_prime prime_three hp (Ne.symm h2)
          have : p % 3 ≠ 0 := fun h0 =>
            h4 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0))
          exact euler_loeschian hp (by omega)
      obtain ⟨a, b, hab⟩ := hs
      exact not_irreducible_of_norm eisenstein_euclidean hp (w := ⟨a, -b⟩)
        (by rw [loeschian_norm, hab]) h
  · intro h
    refine irreducible_of_no_norm eisenstein_euclidean hp fun ⟨a, b⟩ hw => ?_
    rw [eisenstein_norm] at hw
    exact loeschian_obstruction h ⟨a, -b, by rw [← hw]; grind⟩

/-! ## Multiplicity: exactly which numbers are represented -/

/-- A prime `q ≡ 3 (mod 4)` that divides `a² + b²` divides both `a` and `b`. -/
theorem dvd_both_of_two_squares {q : Nat} (hq : Prime q) (h3 : q % 4 = 3) {a b : Int}
    (h : (q : Int) ∣ a * a + b * b) : (q : Int) ∣ a ∧ (q : Int) ∣ b := by
  have hb : (q : Int) ∣ b := by
    by_cases hb : (q : Int) ∣ b
    · exact hb
    · exfalso
      obtain ⟨c, k, hc⟩ := exists_inverse hq hb
      obtain ⟨m, hm⟩ := h
      have h1 : Cong q ((a * c) * (a * c)) (-1) := by
        refine ⟨m * (c * c) - k * (b * c + 1), ?_⟩
        have e1 : a * a = q * m - b * b := by omega
        have e2 : b * c = q * k + 1 := by omega
        have e3 : (a * c) * (a * c) = a * a * (c * c) := by grind
        have e4 : b * b * (c * c) = (b * c) * (b * c) := by grind
        rw [e3, e1, Int.sub_mul, e4, e2]; grind
      have := (neg_one_square_iff hq (by omega)).mp ⟨_, h1⟩
      omega
  refine ⟨hq.dvd_of_dvd_sq ?_, hb⟩
  obtain ⟨m, hm⟩ := h; obtain ⟨t, ht⟩ := hb
  exact ⟨m - t * b, by
    have : b * b = q * (t * b) := by rw [← Int.mul_assoc, ← ht]
    rw [Int.mul_sub]; omega⟩

/-- A prime `q ≡ 2 (mod 3)` that divides `a² + a b + b²` divides both `a` and `b`. -/
theorem dvd_both_of_loeschian {q : Nat} (hq : Prime q) (h3 : q % 3 = 2) {a b : Int}
    (h : (q : Int) ∣ a * a + a * b + b * b) : (q : Int) ∣ a ∧ (q : Int) ∣ b := by
  by_cases h2 : q = 2
  · subst h2
    have hp : ∀ x y : Int, x * y % 2 = (x % 2) * (y % 2) % 2 := fun x y => Int.mul_emod x y 2
    have h0 : (a * a + a * b + b * b) % 2 = 0 := Int.emod_eq_zero_of_dvd h
    have h4 := hp a a; have h5 := hp a b; have h6 := hp b b
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha] at h4 h5 <;>
      rw [hb] at h5 h6 <;> first
      | exact ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩
      | (exfalso; omega)
  · have hb : (q : Int) ∣ b := by
      by_cases hb : (q : Int) ∣ b
      · exact hb
      · exfalso
        obtain ⟨c, k, hc⟩ := exists_inverse hq hb
        obtain ⟨m, hm⟩ := h
        have h1 : Cong q (((2 * a + b) * c) * ((2 * a + b) * c)) (-3) := by
          refine ⟨4 * m * (c * c) - 3 * (k * (b * c + 1)), ?_⟩
          have e1 : (2 * a + b) * (2 * a + b) = 4 * (q * m) - 3 * (b * b) := by
            rw [← hm]; grind
          have e2 : b * c = q * k + 1 := by omega
          have e3 : ((2 * a + b) * c) * ((2 * a + b) * c) =
              (2 * a + b) * (2 * a + b) * (c * c) := by grind
          have e4 : 3 * (b * b) * (c * c) = 3 * ((b * c) * (b * c)) := by grind
          rw [e3, e1, Int.sub_mul, e4, e2]; grind
        have := (neg_three_square_iff hq h2 (by omega)).mp ⟨_, h1⟩
        omega
    refine ⟨hq.dvd_of_dvd_sq ?_, hb⟩
    obtain ⟨m, hm⟩ := h; obtain ⟨t, ht⟩ := hb
    refine ⟨m - a * t - t * b, ?_⟩
    have e1 : b * b = q * (t * b) := by rw [← Int.mul_assoc, ← ht]
    have e2 : a * b = q * (a * t) := by rw [ht]; grind
    rw [Int.mul_sub, Int.mul_sub]; omega

/-- Every prime in the class `Bad` occurs in `n` to an even power. -/
def EvenAt (Bad : Nat → Prop) (n : Nat) : Prop :=
  ∀ q k, Prime q → Bad q → q ^ (2 * k + 1) ∣ n → q ^ (2 * k + 2) ∣ n

/-- Descent: if each bad prime divisor can be removed twice, bad primes have even exponent. -/
theorem evenAt_of_descent {Bad R : Nat → Prop}
    (hdesc : ∀ q n, Prime q → Bad q → R n → q ∣ n → ∃ m, n = q * q * m ∧ R m)
    {n : Nat} (hn : R n) : EvenAt Bad n := by
  intro q k hq hb
  induction k generalizing n with
  | zero =>
    intro h
    obtain ⟨m, hm, -⟩ := hdesc q n hq hb hn (by simpa using h)
    exact ⟨m, by rw [hm]; simp [Nat.pow_succ]⟩
  | succ k ih =>
    intro h
    have h1 : q ∣ n := Nat.dvd_trans ⟨q ^ (2 * k + 2), by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩ h
    obtain ⟨m, hm, hR⟩ := hdesc q n hq hb hn h1
    have hqq := Nat.mul_pos hq.pos hq.pos
    have e : ∀ j, q ^ (j + 2) = q * q * q ^ j := fun j => by
      rw [Nat.pow_succ, Nat.pow_succ]; grind
    rw [hm, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, e] at h
    rw [hm, show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, e]
    exact Nat.mul_dvd_mul_left _ (ih hR (Nat.dvd_of_mul_dvd_mul_left hqq h))

/-- Assembly: a multiplicative class that contains `1`, the good primes and the squares of bad
primes contains every number whose bad primes have even exponent. -/
theorem of_evenAt {Bad R : Nat → Prop} (h1 : R 1) (hmul : ∀ m n, R m → R n → R (m * n))
    (hgood : ∀ p, Prime p → ¬ Bad p → R p) (hsq : ∀ p, R (p * p)) (n : Nat) (hn : 0 < n)
    (h : EvenAt Bad n) : R n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact h1
    · obtain ⟨p, hp, m, hm⟩ := exists_prime_dvd n (by omega)
      have hp2 := hp.two_le
      have hcop : ∀ q j m, Prime q → q ≠ p → q ^ j ∣ p * m → q ^ j ∣ m := by
        intro q j m hq hne hd
        have h2 : Nat.Coprime q p := hq.coprime_of_not_dvd fun h3 => by
          rcases hp.2 q h3 with h4 | h4
          · have := hq.two_le; omega
          · exact hne h4
        exact (Nat.Coprime.pow_left j h2).dvd_of_dvd_mul_left hd
      by_cases hb : Bad p
      · -- a bad prime divides twice
        have h2 := h p 0 hp hb ⟨m, by rw [hm]; simp⟩
        obtain ⟨t, ht⟩ := h2
        have ht' : n = p * p * t := by rw [ht]; simp [Nat.pow_succ]
        have ht0 : 0 < t := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · subst h0; omega
          · exact h0
        have hpp := Nat.mul_pos hp.pos hp.pos
        have hlt : t < n := by
          rw [ht']
          have := Nat.mul_le_mul hp2 hp2
          have := Nat.mul_le_mul_right t this
          omega
        rw [ht']
        refine hmul _ _ (hsq p) (ih t hlt ht0 fun q k hq hbq hd => ?_)
        by_cases hqp : q = p
        · subst hqp
          have e : ∀ j, q ^ (j + 2) = q * q * q ^ j := fun j => by
            rw [Nat.pow_succ, Nat.pow_succ]; grind
          have h3 := h q (k + 1) hq hbq (by
            rw [ht', show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, e]
            exact Nat.mul_dvd_mul_left _ hd)
          rw [ht', show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, e] at h3
          exact Nat.dvd_of_mul_dvd_mul_left hpp h3
        · have h3 := h q k hq hbq (by rw [ht']; exact Nat.dvd_mul_left_of_dvd hd _)
          rw [ht', Nat.mul_assoc] at h3
          exact hcop q _ _ hq hqp (hcop q _ _ hq hqp h3)
      · have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0; omega
          · exact h0
        have hlt : m < n := by
          rw [hm]; have := Nat.mul_le_mul_right m hp2; omega
        rw [hm]
        refine hmul _ _ (hgood p hp hb) (ih m hlt hm0 fun q k hq hbq hd => ?_)
        have hqp : q ≠ p := fun h2 => hb (h2 ▸ hbq)
        have h3 := h q k hq hbq (by rw [hm]; exact Nat.dvd_mul_left_of_dvd hd _)
        rw [hm] at h3
        exact hcop q _ _ hq hqp h3

/-- **Two-square multiplicity theorem.** A positive integer is a sum of two squares exactly
when every prime `q ≡ 3 (mod 4)` divides it to an even power. -/
theorem sum_two_squares_iff {n : Nat} (hn : 0 < n) :
    SumTwoSquares n ↔ EvenAt (fun q => q % 4 = 3) n := by
  constructor
  · refine evenAt_of_descent fun q n hq hb hR hd => ?_
    obtain ⟨a, b, hab⟩ := hR
    obtain ⟨⟨c, hc⟩, ⟨e, he⟩⟩ := dvd_both_of_two_squares hq hb
      (hab ▸ Int.natCast_dvd_natCast.mpr hd)
    have h1 : (n : Int) = (q * q : Int) * (c * c + e * e) := by rw [hab, hc, he]; grind
    have h2 : 0 ≤ c * c + e * e := by
      have := int_sq_nonneg c; have := int_sq_nonneg e; omega
    refine ⟨(c * c + e * e).toNat, ?_, c, e, Int.toNat_of_nonneg h2⟩
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul, Int.natCast_mul, Int.toNat_of_nonneg h2, h1]
  · refine of_evenAt ⟨1, 0, by decide⟩ (fun _ _ => SumTwoSquares.mul) (fun p hp hb => ?_)
      (fun p => ⟨p, 0, by simp⟩) n hn
    by_cases h2 : p = 2
    · rw [h2]; exact two_is_sum
    · have := odd_of_prime hp h2; exact fermat_two_squares hp (by omega)

/-- **Loeschian multiplicity theorem.** A positive integer has the form `a² + a b + b²` exactly
when every prime `q ≡ 2 (mod 3)` divides it to an even power. -/
theorem loeschian_iff {n : Nat} (hn : 0 < n) :
    Loeschian n ↔ EvenAt (fun q => q % 3 = 2) n := by
  constructor
  · refine evenAt_of_descent fun q n hq hb hR hd => ?_
    obtain ⟨a, b, hab⟩ := hR
    obtain ⟨⟨c, hc⟩, ⟨e, he⟩⟩ := dvd_both_of_loeschian hq hb
      (hab ▸ Int.natCast_dvd_natCast.mpr hd)
    have h1 : (n : Int) = (q * q : Int) * (c * c + c * e + e * e) := by
      rw [hab, hc, he]; grind
    have h2 : 0 ≤ c * c + c * e + e * e := by
      rw [← loeschian_norm]; exact eisenstein_euclidean.norm_nonneg _
    refine ⟨(c * c + c * e + e * e).toNat, ?_, c, e, Int.toNat_of_nonneg h2⟩
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul, Int.natCast_mul, Int.toNat_of_nonneg h2, h1]
  · refine of_evenAt ⟨1, 0, by decide⟩ (fun _ _ => Loeschian.mul) (fun p hp hb => ?_)
      (fun p => ⟨p, 0, by simp⟩) n hn
    by_cases h2 : p = 3
    · rw [h2]; exact three_is_loeschian
    · have h4 := not_dvd_prime prime_three hp (Ne.symm h2)
      have : p % 3 ≠ 0 := fun h0 =>
        h4 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0))
      exact euler_loeschian hp (by omega)

/-! ## Sums of three squares -/

/-- `n` is a sum of three integer squares. -/
def SumThreeSquares (n : Nat) : Prop := ∃ x y z : Int, (n : Int) = x * x + y * y + z * z

theorem sq_mod_eight (a : Int) : a * a % 8 = 0 ∨ a * a % 8 = 1 ∨ a * a % 8 = 4 := by
  have h : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨ a % 8 = 5 ∨
      a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [Int.mul_emod, h]

/-- No `n ≡ 7 (mod 8)` is a sum of three squares. -/
theorem three_square_mod_eight {n : Nat} (h : n % 8 = 7) : ¬ SumThreeSquares n := by
  rintro ⟨x, y, z, hn⟩
  have h1 := sq_mod_eight x
  have h2 := sq_mod_eight y
  have h3 := sq_mod_eight z
  omega

theorem even_of_sq_mod_four {a : Int} (h : a * a % 4 = 0) : ∃ b, a = 2 * b := by
  refine ⟨a / 2, ?_⟩
  have h1 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h1 with h1 | h1 | h1 | h1
  · omega
  · simp [Int.mul_emod, h1] at h
  · omega
  · simp [Int.mul_emod, h1] at h

/-- Descent step: if `4 n` is a sum of three squares, so is `n`. -/
theorem three_square_descent {n : Nat} (h : SumThreeSquares (4 * n)) : SumThreeSquares n := by
  obtain ⟨x, y, z, hn⟩ := h
  have h1 := sq_mod_four x
  have h2 := sq_mod_four y
  have h3 := sq_mod_four z
  obtain ⟨a, rfl⟩ := even_of_sq_mod_four (show x * x % 4 = 0 by omega)
  obtain ⟨b, rfl⟩ := even_of_sq_mod_four (show y * y % 4 = 0 by omega)
  obtain ⟨c, rfl⟩ := even_of_sq_mod_four (show z * z % 4 = 0 by omega)
  refine ⟨a, b, c, ?_⟩
  have e : ∀ t : Int, 2 * t * (2 * t) = 4 * (t * t) := fun t => by grind
  rw [e, e, e] at hn
  omega

/-- **Three-square obstruction**: no number `4^a (8 b + 7)` is a sum of three squares. -/
theorem three_square_obstruction (a b : Nat) : ¬ SumThreeSquares (4 ^ a * (8 * b + 7)) := by
  induction a with
  | zero => rw [Nat.pow_zero, Nat.one_mul]; exact three_square_mod_eight (by omega)
  | succ a ih =>
    intro h
    rw [Nat.pow_succ, Nat.mul_comm (4 ^ a), Nat.mul_assoc] at h
    exact ih (three_square_descent h)

end DiophantineReciprocity
