import Init

/-!
# Algebraic certificates for cosine polynomials

The variable `x` represents the cosine of the angle. The coefficient list
is dense, starting at frequency zero. All proofs are valid in the indicated
ordered structures, in particular over the rationals. Square roots, when
needed, are specified by their equations and signs. No analytic facts about
zeros, convergence, or logarithmic derivatives are implicit in the hypotheses.
-/

namespace ExplicitZetaPolynomials
open Lean.Grind Std

section Algebra
variable {R : Type} [CommRing R]

/-- The first-kind Chebyshev recurrence, valid over integers and rationals. -/
def T (x : R) : Nat → R
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * T x (n + 1) - T x n

@[simp] theorem T_zero (x : R) : T x 0 = 1 := by rw [T]
@[simp] theorem T_one (x : R) : T x 1 = x := by rw [T]
theorem T_step (x : R) (n : Nat) :
    T x (n+2) = 2 * x * T x (n+1) - T x n := by rw [T]

/-- Pair a coefficient list with samples beginning at index `n`. -/
def dot (f : Nat → R) : Nat → List R → R
  | _, [] => 0
  | n, c :: cs => c * f n + dot f (n+1) cs

theorem dot_step (x : R) (cs : List R) (n : Nat) :
    dot (T x) (n+2) cs = 2*x * dot (T x) (n+1) cs - dot (T x) n cs := by
  induction cs generalizing n with
  | nil => simp only [dot]; grind
  | cons c cs ih =>
    simp only [dot]
    rw [T_step x n, ih (n+1)]
    grind

/-- Horner evaluation at z = x + i y with y² = 1 - x².
The pair stores A, B in A + i y B, including when y = 0. -/
def horner (x : R) : List R → R × R
  | [] => (0, 0)
  | c :: cs =>
    let (a, b) := horner x cs
    (c + x*a - (1-x^2)*b, a + x*b)

theorem horner_real (x : R) (q : List R) :
    (horner x q).1 = dot (T x) 0 q ∧
    x*(horner x q).1 - (1-x^2)*(horner x q).2 = dot (T x) 1 q := by
  induction q with
  | nil => simp only [horner, dot]; grind
  | cons c cs ih =>
    simp only [horner, dot, T_zero, T_one]
    rw [dot_step x cs 0]
    grind

/-- The expansion has diagonal terms c² and off-diagonal terms
2 cᵢ cⱼ T_{j-i}(x) for i < j. -/
def corr (x : R) : List R → R
  | [] => 0
  | c :: cs => c^2 + 2*c * dot (T x) 1 cs + corr x cs

theorem corr_norm (x : R) (q : List R) :
    corr x q = (horner x q).1 ^ 2 + (1-x^2) * (horner x q).2 ^ 2 := by
  induction q with
  | nil => simp only [horner, corr]; grind
  | cons c cs ih =>
    simp only [horner, corr]
    rw [ih, ← (horner_real x cs).2]
    grind

theorem corr_abs_square (x y : R) (circle : x^2 + y^2 = 1) (q : List R) :
    corr x q = (horner x q).1 ^ 2 + (y * (horner x q).2) ^ 2 := by
  rw [corr_norm]
  grind

/-- A finite weighted sum, used for both square factors and dual atoms. -/
def integrate {α : Type} (f : α → R) : List (R × α) → R
  | [] => 0
  | (w, z) :: rest => w * f z + integrate f rest

structure Poly (R : Type) where
  a₀ : R
  a₁ : R
  tail : List R

/-- Weighted sum of samples at the harmonics 0, ..., 1 + tail.length. -/
def lin (p : Poly R) (f : Nat → R) : R :=
  p.a₀ * f 0 + p.a₁ * f 1 + dot f 2 p.tail

def eval (p : Poly R) (x : R) : R := lin p (T x)

theorem dot_affine (c : R) (f g : Nat → R) (n : Nat) (q : List R) :
    dot (fun k => c*f k + g k) n q = c*dot f n q + dot g n q := by
  induction q generalizing n with
  | nil => simp only [dot]; grind
  | cons b bs ih => simp only [dot]; rw [ih]; grind

theorem dot_const (c : R) (n : Nat) (q : List R) :
    dot (fun _ => c) n q = c*dot (fun _ => 1) n q := by
  induction q generalizing n with
  | nil => simp only [dot]; grind
  | cons b bs ih => simp only [dot]; rw [ih]; grind

theorem lin_affine (p : Poly R) (c : R) (f g : Nat → R) :
    lin p (fun k => c*f k + g k) = c*lin p f + lin p g := by
  unfold lin
  rw [dot_affine]
  grind

def moment (μ : List (R × R)) (k : Nat) : R := integrate (fun x => T x k) μ

/-- Exchange the two finite sums exactly. -/
theorem moment_pairing (p : Poly R) (μ : List (R × R)) :
    lin p (moment μ) = integrate (eval p) μ := by
  induction μ with
  | nil =>
    unfold lin moment
    simp only [integrate]
    rw [dot_const]
    grind
  | cons atom μ ih =>
    rcases atom with ⟨w,x⟩
    change lin p (fun k => w * T x k + moment μ k) = w * eval p x + integrate (eval p) μ
    rw [lin_affine, ih]
    rfl
end Algebra

section Positivity
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem integrate_nonneg {α : Type} (f : α → R) (μ : List (R × α))
    (h : ∀ a ∈ μ, 0 ≤ a.1 ∧ 0 ≤ f a.2) : 0 ≤ integrate f μ := by
  induction μ with
  | nil => exact Std.le_refl _
  | cons atom μ ih =>
    rcases atom with ⟨w,x⟩
    obtain ⟨hw,hx⟩ := h (w,x) (by simp)
    have h₁ : 0 ≤ w * f x := OrderedRing.mul_nonneg hw hx
    have h₂ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [integrate]
    grind

theorem corr_nonneg (x : R) (hx : x^2 ≤ 1) (q : List R) : 0 ≤ corr x q := by
  rw [corr_norm]
  have h₁ : 0 ≤ (horner x q).1 ^ 2 := OrderedRing.sq_nonneg
  have h₂ : 0 ≤ (1-x^2) * (horner x q).2 ^ 2 :=
    OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hx) OrderedRing.sq_nonneg
  grind

/-- Soundness of a supplied Fejér-Riesz sum of squares on the full interval. -/
theorem fejer_riesz (p : Poly R) (s : List (R × List R))
    (hw : ∀ a ∈ s, 0 ≤ a.1)
    (identity : ∀ x, eval p x = integrate (corr x) s) :
    ∀ x : R, x^2 ≤ 1 → 0 ≤ eval p x := by
  intro x hx
  rw [identity]
  exact integrate_nonneg _ _ fun a ha => ⟨hw a ha, corr_nonneg x hx a.2⟩

/-- A finite nonnegative combination of shifted cosine samples. -/
def MeasureOK (μ : List (R × R)) : Prop := ∀ a ∈ μ, 0 ≤ a.1 ∧ a.2^2 ≤ 1

theorem lin_nonneg (p : Poly R) (μ : List (R × R)) (hm : MeasureOK μ)
    (hp : ∀ x : R, x^2 ≤ 1 → 0 ≤ eval p x) : 0 ≤ lin p (moment μ) := by
  rw [moment_pairing]
  exact integrate_nonneg _ _ fun a ha => ⟨(hm a ha).1, hp a.2 (hm a ha).2⟩

def Admissible (p : Poly R) : Prop :=
  0 ≤ p.a₀ ∧ p.a₀ < p.a₁ ∧ ∀ c ∈ p.tail, 0 ≤ c

theorem dot_mono (q : List R) (n : Nat) (f g : Nat → R)
    (hq : ∀ c ∈ q, 0 ≤ c)
    (h : ∀ k, n ≤ k → k < n + q.length → f k ≤ g k) : dot f n q ≤ dot g n q := by
  induction q generalizing n with
  | nil => exact Std.le_refl _
  | cons c cs ih =>
    rw [dot, dot]
    apply OrderedAdd.add_le_add
    · exact OrderedRing.mul_le_mul_of_nonneg_left (h n (by omega) (by simp)) (hq c (by simp))
    · apply ih (n+1) (fun a ha => hq a (List.mem_cons_of_mem _ ha))
      intro k hk ht
      exact h k (by omega) (by simp; omega)

/-- The cost of all frequencies after the first is multiplied by τ. -/
def cost (p : Poly R) (τ : R) := p.a₁ + τ * dot (fun _ => 1) 2 p.tail

theorem lin_le (p : Poly R) (hp : Admissible p) (f : Nat → R) (b₀ b₁ b : R)
    (h₀ : f 0 ≤ b₀) (h₁ : f 1 ≤ b₁)
    (hh : ∀ k, 2 ≤ k → k < 2 + p.tail.length → f k ≤ b) :
    lin p f ≤ p.a₀ * b₀ + p.a₁ * b₁ + b * dot (fun _ => 1) 2 p.tail := by
  have h := dot_mono p.tail 2 f (fun _ => b) hp.2.2 hh
  rw [dot_const] at h
  exact OrderedAdd.add_le_add
    (OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left h₀ hp.1)
      (OrderedRing.mul_le_mul_of_nonneg_left h₁ (Std.le_trans hp.1 (Preorder.le_of_lt hp.2.1)))) h
end Positivity

section Ratios
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

/-- Here u and v are the nonnegative square roots of a₀ and a₁.
Taking τ = 0 gives numerator a₁. Taking τ = 1 gives the sum over k ≥ 1. -/
def V (p : Poly R) (τ u v : R) := cost p τ / (v-u)^2

/-- Remove the pole at 1 and the candidate zero from the weighted samples. -/
def remainder (p : Poly R) (F : Nat → R) (δ η : R) :=
  lin p F - p.a₀/δ + p.a₁/(δ+η)

/-- Completion of the square for the two pole terms, δ = σ-1 and η = 1-β. -/
theorem pole_identity (δ η u v : R) (hd : 0 < δ) (he : 0 < η) :
    η * (δ * (δ+η)) * (u^2/δ - v^2/(δ+η)) + (δ * (δ+η)) * (v-u)^2 =
    ((v-u)*δ - u*η)^2 := by
  have h₁ : 0 < δ+η := by grind
  have c₁ := Field.div_mul_cancel (x := u^2) (Preorder.ne_of_gt hd)
  have c₂ := Field.div_mul_cancel (x := v^2) (Preorder.ne_of_gt h₁)
  grind

/-- The exact identity for any sampled real parts F k, before analytic bounds. -/
theorem stechkin_identity (p : Poly R) (F : Nat → R) (δ η u v : R)
    (h₀ : p.a₀ = u^2) (h₁ : p.a₁ = v^2) (hd : 0 < δ) (he : 0 < η) :
    η * (δ * (δ+η)) * lin p F + (δ * (δ+η)) * (v-u)^2 =
    ((v-u)*δ - u*η)^2 + η * (δ * (δ+η)) * remainder p F δ η := by
  unfold remainder
  rw [h₀, h₁, ← pole_identity δ η u v hd he]
  grind

theorem optimal_shift (u v η : R) (h : u < v) (he : 0 < η) (hu : 0 < u) :
    0 < u*η/(v-u) ∧ (v-u) * (u*η/(v-u)) = u*η := by
  have dh := OrderedAdd.sub_pos_iff.mpr h
  constructor
  · rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (OrderedRing.mul_pos hu he) (Field.IsOrdered.inv_pos_iff.mpr dh)
  · grind

/-- Analytic input supplied as componentwise upper bounds on the samples.
An extra error B₀ on frequency zero is kept separate. -/
theorem remainder_le (p : Poly R) (hp : Admissible p) (F : Nat → R) (δ η τ B₀ B : R)
    (h₀ : F 0 ≤ 1/δ + B₀) (h₁ : F 1 ≤ B - 1/(δ+η))
    (hh : ∀ k, 2 ≤ k → k < 2 + p.tail.length → F k ≤ τ*B) :
    remainder p F δ η ≤ B₀*p.a₀ + B*cost p τ := by
  have hl := lin_le p hp F _ _ _ h₀ h₁ hh
  unfold cost remainder
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv] at hl
  grind

/-- The algebraic zero exclusion inequality at the optimal shift.
For negative logarithmic derivative samples the nonnegativity and analytic
bounds are hypotheses. This implication also applies to differenced samples. -/
theorem stechkin_bound (p : Poly R) (hp : Admissible p) (F : Nat → R) (δ η τ B₀ B u v : R)
    (h₀ : p.a₀ = u^2) (h₁ : p.a₁ = v^2) (hu : 0 < u) (hv : u < v)
    (he : 0 < η) (shift : δ = u*η/(v-u)) (hn : 0 ≤ lin p F)
    (f₀ : F 0 ≤ 1/δ + B₀) (f₁ : F 1 ≤ B - 1/(δ+η))
    (fh : ∀ k, 2 ≤ k → k < 2 + p.tail.length → F k ≤ τ*B) :
    1 ≤ η * (B₀ * (p.a₀/(v-u)^2) + B * V p τ u v) := by
  obtain ⟨hd, hs⟩ := optimal_shift u v η hv he hu
  rw [← shift] at hd hs
  have hD := OrderedRing.mul_pos hd (show 0 < δ+η by grind)
  have hη := OrderedRing.mul_pos he hD
  have hI := stechkin_identity p F δ η u v h₀ h₁ hd he
  rw [hs] at hI
  have hN := OrderedRing.mul_nonneg (Preorder.le_of_lt hη) hn
  have hR := OrderedRing.mul_le_mul_of_nonneg_left
    (remainder_le p hp F δ η τ B₀ B f₀ f₁ fh) (Preorder.le_of_lt hη)
  have hL : (v-u)^2 ≤ η * (B₀*p.a₀ + B*cost p τ) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hD).mp
    grind
  have hV := OrderedRing.sq_pos (Preorder.ne_of_gt (OrderedAdd.sub_pos_iff.mpr hv))
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hV).mp
  unfold V
  have c₀ := Field.div_mul_cancel (x := p.a₀) (Preorder.ne_of_gt hV)
  have c₁ := Field.div_mul_cancel (x := cost p τ) (Preorder.ne_of_gt hV)
  grind

/-- The dual constraints involve only the moments up to the degree bound. -/
def Dual (μ : List (R × R)) (d : Nat) (τ : R) : Prop :=
  MeasureOK μ ∧ ∀ k, 2 ≤ k → k ≤ d → moment μ k ≤ τ

/-- Weak duality in affine form. No probability normalization is needed. -/
theorem dual_affine (p : Poly R) (hp : Admissible p)
    (hn : ∀ x : R, x^2 ≤ 1 → 0 ≤ eval p x)
    (μ : List (R × R)) (d : Nat) (τ : R) (hm : Dual μ d τ)
    (hd : 1 + p.tail.length ≤ d) :
    (1 - moment μ 1)*p.a₁ - moment μ 0*p.a₀ ≤ cost p τ := by
  have h := lin_nonneg p μ hm.1 hn
  have hh := lin_le p hp (moment μ) (moment μ 0) (moment μ 1) τ
    (Std.le_refl _) (Std.le_refl _) (fun k hk ht => hm.2 k hk (by omega))
  unfold cost
  grind

theorem weak_duality (p : Poly R) (hp : Admissible p)
    (hn : ∀ x : R, x^2 ≤ 1 → 0 ≤ eval p x)
    (μ : List (R × R)) (d : Nat) (τ u v L : R) (hm : Dual μ d τ)
    (hd : 1 + p.tail.length ≤ d) (h₀ : p.a₀ = u^2) (h₁ : p.a₁ = v^2) (hv : u < v)
    (hl : L*(v-u)^2 ≤ (1 - moment μ 1)*v^2 - moment μ 0*u^2) :
    L ≤ V p τ u v := by
  have h := dual_affine p hp hn μ d τ hm hd
  rw [h₀, h₁] at h
  unfold V
  rw [Field.div_eq_mul_inv]
  have hV := OrderedRing.sq_pos (Preorder.ne_of_gt (OrderedAdd.sub_pos_iff.mpr hv))
  exact (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hV).mpr (Std.le_trans hl h)

/-- Concavity reduces the comparison on a whole interval of v/u to two
endpoint tests. This form avoids all division in the interval certificate. -/
theorem dual_interval (l r u v L m₀ m₁ : R) (h : l < r) (hu : 0 ≤ u)
    (hl : l*u ≤ v) (hr : v ≤ r*u) (hc : 1-m₁ ≤ L)
    (hₗ : L*(l-1)^2 ≤ (1-m₁)*l^2 - m₀)
    (hᵣ : L*(r-1)^2 ≤ (1-m₁)*r^2 - m₀) :
    L*(v-u)^2 ≤ (1-m₁)*v^2 - m₀*u^2 := by
  have h₁ := OrderedAdd.sub_nonneg_iff.mpr hl
  have h₂ := OrderedAdd.sub_nonneg_iff.mpr hr
  have h₃ := OrderedAdd.sub_pos_iff.mpr h
  have t₁ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hu h₂)
    (OrderedAdd.sub_nonneg_iff.mpr hₗ)
  have t₂ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hu h₁)
    (OrderedAdd.sub_nonneg_iff.mpr hᵣ)
  have t₃ := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (Preorder.le_of_lt h₃) (OrderedAdd.sub_nonneg_iff.mpr hc))
    (OrderedRing.mul_nonneg h₂ h₁)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left h₃).mp
  grind

private theorem le_of_sq_le {x y : R} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  apply LinearOrder.le_of_not_lt
  intro h'
  have h₁ := OrderedAdd.sub_pos_iff.mpr h'
  have h₂ : 0 < x+y := by grind
  have h₃ := OrderedRing.mul_pos h₁ h₂
  grind

private theorem sq_mono {x y : R} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  have h₁ := OrderedAdd.sub_nonneg_iff.mpr h
  have h₂ : 0 ≤ x+y := by grind
  have h₃ := OrderedRing.mul_nonneg h₁ h₂
  grind

/-- A dual with nonpositive higher moments bounds the first coefficient.
The formulation is unchanged by scaling the nonzero measure. -/
theorem dual_first (p : Poly R) (hp : Admissible p)
    (hn : ∀ x : R, x^2 ≤ 1 → 0 ≤ eval p x)
    (μ : List (R × R)) (d : Nat) (M : R) (hm : Dual μ d 0)
    (hd : 1 + p.tail.length ≤ d)
    (h₀ : moment μ 0 ≤ -moment μ 1*M) (h₁ : moment μ 1 < 0) :
    p.a₁ ≤ M*p.a₀ := by
  have h := dual_affine p hp hn μ d 0 hm hd
  unfold cost at h
  have h' := OrderedRing.mul_le_mul_of_nonneg_right h₀ hp.1
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (OrderedAdd.neg_pos_iff.mpr h₁)).mp
  grind

/-- A bound a₁ ≤ t² a₀ gives a uniform obstruction for every τ ≥ 0. -/
theorem ratio_floor (p : Poly R) (hp : Admissible p) (τ t u v : R)
    (ht : 1 < t) (hτ : 0 ≤ τ) (h₀ : p.a₀ = u^2) (h₁ : p.a₁ = v^2)
    (hu : 0 ≤ u) (hv : u < v) (hc : p.a₁ ≤ t^2*p.a₀) :
    t^2/(t-1)^2 ≤ V p τ u v := by
  have ht' : 0 ≤ t := by grind
  have htu := OrderedRing.mul_nonneg ht' hu
  have hvt : v ≤ t*u := le_of_sq_le htu (by rw [h₀, h₁] at hc; grind)
  have hs := sq_mono (OrderedRing.mul_nonneg ht'
    (OrderedAdd.sub_nonneg_iff.mpr (Preorder.le_of_lt hv))) (show t*(v-u) ≤ (t-1)*v by grind)
  have htail := dot_mono p.tail 2 (fun _ => 0) (fun _ => 1) hp.2.2
    (fun _ _ _ => OrderedRing.zero_le_one)
  rw [dot_const 0] at htail
  have hcost : v^2 ≤ cost p τ := by
    have hterm := OrderedRing.mul_nonneg hτ
      (show 0 ≤ dot (fun _ => 1) 2 p.tail by grind)
    unfold cost
    grind
  have hfactor := OrderedRing.sq_pos (Preorder.ne_of_gt (OrderedAdd.sub_pos_iff.mpr ht))
  have hD := OrderedRing.sq_pos (Preorder.ne_of_gt (OrderedAdd.sub_pos_iff.mpr hv))
  have hbound := OrderedRing.mul_le_mul_of_nonneg_right hcost (Preorder.le_of_lt hfactor)
  unfold V
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hD]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hfactor).mp
  have hcancel := Field.inv_mul_cancel (Preorder.ne_of_gt hfactor)
  rw [show t^2 * ((t-1)^2)⁻¹ * (v-u)^2 * (t-1)^2 =
       (t*(v-u))^2 * (((t-1)^2)⁻¹ * (t-1)^2) by grind, hcancel, Semiring.mul_one]
  exact Std.le_trans hs (by rw [show ((t-1)*v)^2 = v^2 * (t-1)^2 by grind]; exact hbound)

/-- A root-free comparison suited to rational computation. The right side
uses only polynomial expressions in the supplied coefficients, τ and L. -/
theorem rational_comparison (p : Poly R) (τ u v L : R)
    (h₀ : p.a₀ = u^2) (h₁ : p.a₁ = v^2) (hu : 0 ≤ u) (hv : u < v) (hL : 0 ≤ L) :
    L ≤ V p τ u v ↔ L*(p.a₀+p.a₁) ≤ cost p τ ∨
      (L*(p.a₀+p.a₁)-cost p τ)^2 ≤ 4*L^2*p.a₀*p.a₁ := by
  have hD := OrderedRing.sq_pos (Preorder.ne_of_gt (OrderedAdd.sub_pos_iff.mpr hv))
  have hP : 0 ≤ 2*L*u*v := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hL) hu)
    (Std.le_trans hu (Preorder.le_of_lt hv))
  unfold V
  rw [Field.div_eq_mul_inv, Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hD, h₀, h₁]
  constructor
  · intro h
    cases Std.le_total (a := L*(u^2+v^2)) (b := cost p τ) with
    | inl ha => exact Or.inl ha
    | inr ha =>
      have hsq := sq_mono (OrderedAdd.sub_nonneg_iff.mpr ha)
        (show L*(u^2+v^2)-cost p τ ≤ 2*L*u*v by grind)
      exact Or.inr (by grind)
  · intro h
    rcases h with h|h
    · grind
    · have hh : L*(u^2+v^2)-cost p τ ≤ 2*L*u*v := le_of_sq_le hP (by grind)
      grind

end Ratios

section FirstCoefficient
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

/-- The constant and first cosine coefficients of the autocorrelation. -/
def diagonal : List R → R
  | [] => 0
  | c :: cs => c^2 + diagonal cs

def adjacent : List R → R
  | [] => 0
  | c :: cs => 2*c * cs.headD 0 + adjacent cs

/-- The pivots are allowed to be rounded down, with a zero final pivot. -/
def Pivots (M : R) (d : Nat) (b : Nat → R) : Prop :=
  b 0 ≤ M ∧ (∀ i, i < d → 0 < b i ∧ b i * b (i+1) + 1 ≤ M * b i) ∧ 0 ≤ b d

private theorem pivot_step (x y a b M : R) (ha : 0 < a) (hb : a*b + 1 ≤ M*a) :
    2*x*y + b*x^2 ≤ M*x^2 + a*y^2 := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hb (OrderedRing.sq_nonneg (a := x))
  have h₂ : 0 ≤ (x-a*y)^2 := OrderedRing.sq_nonneg
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left ha).mp
  grind

theorem adjacent_le (M : R) (d : Nat) (b : Nat → R) (hb : Pivots M d b)
    (q : List R) (hq : q.length ≤ d+1) :
    adjacent q + b d * (q.headD 0)^2 ≤ M * diagonal q := by
  induction d generalizing q with
  | zero =>
    cases q with
    | nil => simp only [adjacent, diagonal, List.headD]; grind
    | cons c cs =>
      have h : cs = [] := by simpa using hq
      rw [h]
      have hh := OrderedRing.mul_le_mul_of_nonneg_right hb.1 (OrderedRing.sq_nonneg (a := c))
      simp only [adjacent, diagonal, List.headD]
      grind
  | succ d ih =>
    cases q with
    | nil => simp only [adjacent, diagonal, List.headD]; grind
    | cons c cs =>
      obtain ⟨hpos,hstep⟩ := hb.2.1 d (by omega)
      have hprev : Pivots M d b :=
        ⟨hb.1, fun i hi => hb.2.1 i (by omega), Preorder.le_of_lt hpos⟩
      have h₁ := ih hprev cs (by simp at hq; omega)
      have h₂ := pivot_step c (cs.headD 0) _ _ _ hpos hstep
      rw [adjacent, diagonal]
      change 2*c * cs.headD 0 + adjacent cs + b (d+1)*c^2 ≤ M*(c^2 + diagonal cs)
      grind

/-- An exact tridiagonal certificate for the first coefficient of every
weighted sum of squared factors of degrees at most d. -/
theorem sos_first_bound (M : R) (d : Nat) (b : Nat → R) (hb : Pivots M d b)
    (s : List (R × List R)) (hs : ∀ a ∈ s, 0 ≤ a.1 ∧ a.2.length ≤ d+1) :
    integrate adjacent s ≤ M * integrate diagonal s := by
  induction s with
  | nil => simp only [integrate]; grind
  | cons a s ih =>
    rcases a with ⟨w,q⟩
    obtain ⟨hw,hq⟩ := hs (w,q) (by simp)
    have h₁ := adjacent_le M d b hb q hq
    have h₂ := OrderedRing.mul_nonneg hb.2.2 (OrderedRing.sq_nonneg (a := q.headD 0))
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left
      (show adjacent q ≤ M*diagonal q by grind) (show 0 ≤ w from hw)
    have h₄ := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    rw [integrate, integrate]
    grind

theorem universal_pivots (d : Nat) : Pivots (2 : R) d (fun _ => 1) := by
  unfold Pivots
  grind

end FirstCoefficient
end ExplicitZetaPolynomials
