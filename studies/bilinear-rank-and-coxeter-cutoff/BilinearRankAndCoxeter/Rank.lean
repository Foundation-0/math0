import BilinearRankAndCoxeter.Linear
import BilinearRankAndCoxeter.Products

/-! # Split and compact rank bounds -/

/-! ## Pencil -/

/-!
# The compact pencil argument

A pencil is taken over a real field R, then evaluated over a field K
that supplies an isotropic direction. The hypotheses on these fields
are stated explicitly in `Extension`. The two slice identities are
uniform for the two tensors, with c = 0 for compact octonions and
c = 1 for the imaginary cross product.
-/

namespace BilinearRankAndCoxeter.Tensor.Pencil
open BilinearRankAndCoxeter.Tensor.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (neg_zero neg_neg sub_eq_zero_iff add_neg_cancel)

variable {K R : Type} [Field K] [Field R] {n m r k : Nat}

abbrev V (K : Type) (n : Nat) := Fin n → K
abbrev Slice (K : Type) (n : Nat) := V K n → Mat K n n

def norm (x : V K n) : K := fsum (fun i => x i * x i)

def gram (c : K) (x : V K n) : Mat K n n :=
  fun i j => norm x * ident i j - c * x i * x j

def Laws (T : Slice K n) (c : K) : Prop :=
  ∀ x, mm (transpose (T x)) (T x) = gram c x ∧ mm (T x) (transpose (T x)) = gram c x

def Trivial (x : V K n) : Prop := ∀ i, x i = 0

/-- On a nonisotropic slice, every kernel vector lies on the input line. -/
theorem kernel_line {S : Mat K n n} {c : K} {x y : V K n}
    (h : mm (transpose S) S = gram c x) (hx : norm x ≠ 0)
    (hy : Trivial (mv S y)) : ∃ a, ∀ i, y i = a * x i := by
  let b := fsum (fun j => x j * y j)
  refine ⟨(norm x)⁻¹ * (c * b), fun i => ?_⟩
  have he : mv (gram c x) y i = 0 := by
    rw [← h, mv_mm, funext hy, mv_zero]
  have t : norm x * y i - c * x i * b = 0 := by
    simp only [mv, gram, sub_eq_add_neg, right_distrib, neg_mul, mul_assoc,
      fsum_add, fsum_neg, fsum_mul_left, fsum_ident] at he
    simpa only [sub_eq_add_neg, mul_assoc] using he
  calc
    y i = (norm x)⁻¹ * (norm x * y i) := by rw [← mul_assoc, inv_mul_cancel hx, one_mul]
    _ = _ := by
      rw [sub_eq_zero_iff.mp t]
      simp only [mul_assoc, mul_left_comm, mul_comm]

theorem common_kernel {S T : Mat K n n} {c : K} {x y v : V K n}
    (hs : mm (transpose S) S = gram c x) (ht : mm (transpose T) T = gram c y)
    (hx : norm x ≠ 0) (hy : norm y ≠ 0) {p : Fin n} (hp : x p ≠ 0) (hp' : y p = 0)
    (hsv : Trivial (mv S v)) (htv : Trivial (mv T v)) : Trivial v := by
  obtain ⟨a, ha⟩ := kernel_line hs hx hsv
  obtain ⟨b, hb⟩ := kernel_line ht hy htv
  have h : a * x p = 0 := by rw [← ha, hb, hp', mul_zero]
  intro i
  rw [ha, (of_mul_eq_zero h).resolve_right hp, zero_mul]

/-- At an isotropic input SᵀS factors through one dimension. A rank
factorization of S and Sylvester give 2 rank(S) ≤ n + 1. -/
theorem isotropic_rank {S : Mat K n n} {c : K} {x : V K n}
    (hs : mm (transpose S) S = gram c x) (hz : norm x = 0) :
    ∃ (d : Nat) (X : Mat K n d) (Y : Mat K d n), S = mm X Y ∧ d + d ≤ n + 1 := by
  obtain ⟨d, X, Y, C, he, hi, hC⟩ := rank_factorization S
  obtain ⟨L, hL⟩ := hi.left_inverse
  have hR : mm (transpose X) (transpose L) = ident := by
    rw [← transpose_mm, hL, transpose_ident]
  let P : Mat K n 1 := fun i _ => -(c * x i)
  let Q : Mat K 1 n := fun _ j => x j
  have hg : gram c x = mm P Q := by
    funext i j
    simp only [gram, hz, zero_mul, sub_eq_add_neg, zero_add, mm, fsum, P, Q,
      neg_mul, add_zero]
  have hX : mm S C = X := by rw [he, mm_assoc, hC, mm_ident]
  have t : mm (transpose X) X = mm (mm (transpose C) P) (mm Q C) := by
    rw [← hX, transpose_mm, mm_assoc, ← mm_assoc (transpose S), hs, hg]
    simp only [mm_assoc]
  exact ⟨d, X, Y, he, sylvester hR hi t⟩

def scaled (U : Mat K n m) (s : V K m) : Mat K n m := fun i j => U i j * s j

theorem lift_null {U : Mat K n m} {a b : V K m} {v : V K n}
    (h : ∀ i, a i = 0 → b i = 0) (hv : Trivial (mv (transpose (scaled U a)) v)) :
    Trivial (mv (transpose (scaled U b)) v) := by
  have eq (s : V K m) (i : Fin m) :
      mv (transpose (scaled U s)) v i = s i * mv (transpose U) v i := by
    simp only [mv, transpose, scaled, mul_assoc, mul_left_comm _ (s i), fsum_mul_left]
  intro i
  have t := hv i
  rw [eq] at t ⊢
  rcases of_mul_eq_zero t with hz | hz
  · rw [h i hz, zero_mul]
  · rw [hz, mul_zero]

theorem pencil_budget {T : Slice K n} {c : K} (ht : Laws T c)
    {x y z : V K n} (hx : norm x ≠ 0) (hy : norm y ≠ 0) (hz : norm z = 0)
    {p : Fin n} (hp : x p ≠ 0) (hp' : y p = 0)
    {U : Mat K n m} {W : Mat K m n} {a b d : V K m}
    (h : ∀ i, d i = 0 → a i = 0 ∧ b i = 0)
    (e : T x = mm (scaled U a) W) (f : T y = mm (scaled U b) W)
    (g : T z = mm (scaled U d) W) : 3 * n ≤ 2 * m + 1 := by
  have hW : Independent W := by
    intro v hv
    apply common_kernel (ht x).1 (ht y).1 hx hy hp hp'
    · rw [e, mv_mm, funext hv, mv_zero]; exact fun _ => rfl
    · rw [f, mv_mm, funext hv, mv_zero]; exact fun _ => rfl
  have hU : Independent (transpose (scaled U d)) := by
    intro v hv
    apply common_kernel (S := transpose (T x)) (T := transpose (T y)) (ht x).2 (ht y).2 hx hy hp hp'
    · have ha := lift_null (U := U) (a := d) (b := a) (v := v) (fun i h0 => (h i h0).1) hv
      rw [e, transpose_mm, mv_mm, funext ha, mv_zero]; exact fun _ => rfl
    · have hb := lift_null (U := U) (a := d) (b := b) (v := v) (fun i h0 => (h i h0).2) hv
      rw [f, transpose_mm, mv_mm, funext hb, mv_zero]; exact fun _ => rfl
  obtain ⟨C, hC⟩ := transpose_right_inverse hU
  obtain ⟨u, X, Y, eq, rank⟩ := isotropic_rank (ht z).1 hz
  have := sylvester hC hW (g.symm.trans eq)
  omega

/-- Interface for the two base fields. The last condition asks only for roots
of the quadratics ∑(Xᵢ + tYᵢ)² with nonzero leading coefficient. -/
structure Extension (R K : Type) [Field R] [Field K] (n : Nat) where
  cast : R → K
  zero : cast 0 = 0
  faithful : ∀ a, cast a = 0 → a = 0
  add : ∀ a b, cast (a + b) = cast a + cast b
  mul : ∀ a b, cast (a * b) = cast a * cast b
  positive : ∀ x : V R n, norm (fun i => cast (x i)) = 0 → Trivial x
  roots : ∀ x y : V K n, norm y ≠ 0 → ∃ t : K, norm (fun i => x i + t * y i) = 0

def liftV (E : Extension R K n) (x : V R m) : V K m := fun i => E.cast (x i)

def liftM (E : Extension R K n) (A : Mat R m n) : Mat K m n := fun i => liftV E (A i)

theorem lift_sum (E : Extension R K n) (x : V R m) :
    E.cast (fsum x) = fsum (liftV E x) := by
  induction m with
  | zero => exact E.zero
  | succ m ih =>
    rw [fsum, E.add, ih]
    rfl

theorem lift_mv (E : Extension R K n) (A : Mat R m n) (x : V R n) :
    mv (liftM E A) (liftV E x) = liftV E (mv A x) := by
  funext i
  simp only [mv, liftM, liftV, lift_sum]
  apply congrArg fsum
  funext j
  exact (E.mul _ _).symm

/-- A nonzero null vector of fewer than n equations. -/
theorem kernel_vector (A : Mat R k n) (hk : k < n) :
    ∃ x : V R n, Trivial (mv A x) ∧ ∃ p, x p ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have hi : Independent A := by
    intro x hx p
    exact Classical.byContradiction (fun hp => h ⟨x, hx, p, hp⟩)
  exact Nat.not_le_of_lt hk (independent_le hi)

/-- Intersect the kernel with one additional coordinate hyperplane to get
a second vector that is visibly independent over every extension. -/
theorem kernel_plane (A : Mat R k n) (hk : k+2 ≤ n) :
    ∃ (x y : V R n) (p q : Fin n), Trivial (mv A x) ∧ Trivial (mv A y) ∧
      x p ≠ 0 ∧ y p = 0 ∧ y q ≠ 0 := by
  obtain ⟨x, hx, p, hp⟩ := kernel_vector A (by omega)
  let B : Mat R (k+1) n := Fin.cases (motive := fun _ => V R n) (ident p) A
  obtain ⟨y, hy, q, hq⟩ := kernel_vector B (by omega)
  refine ⟨x, y, p, q, hx, ?_, hp, ?_, hq⟩
  · intro i
    have e := hy i.succ
    simpa only [mv, B, Fin.cases_succ] using e
  · have e := hy 0
    simpa only [mv, B, Fin.cases_zero, fsum_ident] using e

/-- No nonzero real two-coordinate form can vanish at the isotropic
parameter. Multiply by its second coefficient and use anisotropy. -/
theorem survives (E : Extension R K n) {x y : V R n} {t : K} {p : Fin n}
    (hp : x p ≠ 0) (hy : y p = 0)
    (hz : norm (fun i => E.cast (x i) + t * E.cast (y i)) = 0)
    {a b : R} (h : E.cast a + t * E.cast b = 0) : E.cast a = 0 ∧ E.cast b = 0 := by
  have ha : -(E.cast a) = t * E.cast b := by
    rw [← AddCommGroup.add_right_inj (E.cast a), add_neg_cancel, h]
  have em (a b : R) : E.cast (a - b) = E.cast a - E.cast b := by
    symm
    rw [AddCommGroup.sub_eq_iff, ← E.add, AddCommGroup.sub_add_cancel]
  let w : V R n := fun j => b * x j - a * y j
  have he (i : Fin n) :
      E.cast (w i) = E.cast b * (E.cast (x i) + t * E.cast (y i)) := by
    unfold w
    rw [em, E.mul, E.mul, sub_eq_add_neg, ← neg_mul, ha, left_distrib]
    rw [mul_assoc, mul_left_comm t]
  have h0 : norm (liftV E w) = 0 := by
    have eq (a b : K) : a * b * (a * b) = (a * a) * (b * b) := by
      simp only [mul_assoc, mul_left_comm]
    simp only [norm, liftV, he, eq, fsum_mul_left]
    exact (congrArg (fun v => E.cast b * E.cast b * v) hz).trans (mul_zero _)
  have hw := E.positive w h0 p
  change b * x p - a * y p = 0 at hw
  rw [sub_eq_zero_iff, hy, mul_zero] at hw
  have hb := (of_mul_eq_zero hw).resolve_right hp
  rw [hb, E.zero, mul_zero, add_zero] at h
  exact ⟨h, hb ▸ E.zero⟩

def RealAlgorithm (E : Extension R K n) (T : Slice K n)
    (A : Mat R r n) (U : Mat K n r) (W : Mat K r n) : Prop :=
  ∀ x, T x = mm (scaled U (mv (liftM E A) x)) W

theorem kill_first {U : Mat K n (k+m)} {W : Mat K (k+m) n} {s : V K (k+m)}
    (h : ∀ i : Fin k, s (i.castAdd m) = 0) :
    mm (scaled U s) W =
      mm (scaled (fun i j => U i (j.natAdd k)) (fun j : Fin m => s (j.natAdd k)))
        (fun j => W (j.natAdd k)) := by
  funext i j
  unfold mm
  rw [fsum_split]
  simp only [scaled, h, mul_zero, zero_mul, fsum_zero, zero_add]

theorem reduced_budget (E : Extension R K n) {T : Slice K n} {c : K} (ht : Laws T c)
    {A : Mat R (k+m) n} {U : Mat K n (k+m)} {W : Mat K (k+m) n}
    (ha : RealAlgorithm E T A U W) (hk : k+2 ≤ n) : 3 * n ≤ 2 * m + 1 := by
  let B : Mat R k n := fun i => A (i.castAdd m)
  obtain ⟨x, y, p, q, hx, hy, hp, hp', hq⟩ := kernel_plane B hk
  let X := liftV E x
  let Y := liftV E y
  have hX : norm X ≠ 0 := fun h => hp (E.positive x h p)
  have hY : norm Y ≠ 0 := fun h => hq (E.positive y h q)
  obtain ⟨t, hZ⟩ := E.roots X Y hY
  let Z := fun i => X i + t * Y i
  let s := fun v => mv (liftM E A) v
  have sx (i : Fin (k+m)) : s X i = E.cast (mv A x i) := congrFun (lift_mv E A x) i
  have sy (i : Fin (k+m)) : s Y i = E.cast (mv A y i) := congrFun (lift_mv E A y) i
  have sz (i : Fin (k+m)) : s Z i = s X i + t * s Y i := by
    unfold s Z
    rw [mv_add, mv_scale]
  have ax (i : Fin k) : s X (i.castAdd m) = 0 := by
    rw [sx, show mv A x (i.castAdd m) = 0 from hx i, E.zero]
  have ay (i : Fin k) : s Y (i.castAdd m) = 0 := by
    rw [sy, show mv A y (i.castAdd m) = 0 from hy i, E.zero]
  have az (i : Fin k) : s Z (i.castAdd m) = 0 := by rw [sz, ax, ay, mul_zero, add_zero]
  have live (i : Fin m) : s Z (i.natAdd k) = 0 →
      s X (i.natAdd k) = 0 ∧ s Y (i.natAdd k) = 0 := by
    rw [sz, sx, sy]
    exact survives E hp hp' hZ
  have hpx : X p ≠ 0 := fun h => hp (E.faithful _ h)
  have hpy : Y p = 0 := by simp only [Y, liftV, hp', E.zero]
  exact pencil_budget ht hX hY hZ hpx hpy live
    ((ha X).trans (kill_first ax)) ((ha Y).trans (kill_first ay)) ((ha Z).trans (kill_first az))

theorem lower (E : Extension R K n) {T : Slice K n} {c : K} (ht : Laws T c)
    {A : Mat R r n} {U : Mat K n r} {W : Mat K r n}
    (ha : RealAlgorithm E T A U W) (hn : 2 ≤ n) : 5 * n ≤ 2 * r + 5 := by
  generalize h : min r (n-2) = k
  have hk : k + 2 ≤ n := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show k ≤ r by omega)
  subst r
  have := reduced_budget E ht ha hk
  omega

theorem compact_lower (E : Extension R K 8) {T : Slice K 8} (ht : Laws T 0)
    {A : Mat R r 8} {U : Mat K 8 r} {W : Mat K r 8}
    (ha : RealAlgorithm E T A U W) : 18 ≤ r := by
  have := lower E ht ha (by decide)
  omega

theorem fano_lower (E : Extension R K 7) {T : Slice K 7} (ht : Laws T 1)
    {A : Mat R r 7} {U : Mat K 7 r} {W : Mat K r 7}
    (ha : RealAlgorithm E T A U W) : 15 ≤ r := by
  have := lower E ht ha (by decide)
  omega

end BilinearRankAndCoxeter.Tensor.Pencil

/- End Pencil -/

/-! ## GramCoefficients -/

/-!
# Coefficientwise proof of the slice laws for both compact tensors

Expand the quadratic identities, combine the two orders of each input
pair, and transport the resulting integer equalities to a field.
-/

namespace BilinearRankAndCoxeter.Tensor.Pencil
open BilinearRankAndCoxeter.Tensor.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (sub_eq_zero_iff)

variable {K R : Type} [Field K] [Field R] {n m r : Nat}

abbrev Law := Vec → Vec → Vec

def sumZ : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + sumZ (n := n) (fun i => f i.succ)

def basis (op : Law) (rev : Bool) (i a b : Fin n) : Int :=
  if rev then op (unit i) (unit a) b else op (unit i) (unit b) a

def gramCoeff (op : Law) (rev : Bool) (i j a b : Fin n) : Int :=
  sumZ (fun k => basis op rev i k a * basis op rev j k b)

def rhs (c : Int) (i j a b : Fin n) : Int :=
  unit i j * unit a b - c * unit a i * unit b j

abbrev Verified (op : Law) (c : Int) (n : Nat) : Prop :=
  ∀ (rev : Bool) (i j a b : Fin n),
    gramCoeff op rev i j a b + gramCoeff op rev j i a b =
    rhs c i j a b + rhs c j i a b

section
set_option maxHeartbeats 100000000
set_option maxRecDepth 4096

theorem fano_coeff : Verified fano 1 7 := by decide +kernel
theorem compact_coeff : Verified compact 0 8 := by decide +kernel

end
end BilinearRankAndCoxeter.Tensor.Pencil

/- End GramCoefficients -/

/-! ## CompactRank -/

/-!
# Compact lower bounds from entrywise tensor decompositions

The only field-specific input is `Extension`. The tensor laws are
deduced from both orders of the checked integer Gram coefficients.
-/

namespace BilinearRankAndCoxeter.Tensor.Pencil
open BilinearRankAndCoxeter.Tensor.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (sub_eq_zero_iff)

variable {K R : Type} [Field K] [Field R] {n m r : Nat}

attribute [local instance] Ring.intCast
def scalar (op : Law) (rev : Bool) (x : V K n) : Mat K n n :=
  fun a b => fsum (fun i => x i * (IntCast.intCast (basis op rev i a b) : K))

def tensor (op : Law) : Slice K n := scalar op false

theorem scalar_rev (op : Law) (x : V K n) :
    scalar op true x = transpose (tensor op x) := rfl

def quad (x : V K n) (M : Mat K n n) :=
  fsum (fun i => fsum (fun j => x i * (x j * M i j)))

theorem quad_symm (x : V K n) (M : Mat K n n) :
    quad x (fun i j => M i j + M j i) = quad x M + quad x M := by
  simp only [quad, left_distrib, fsum_add]
  rw [fsum_comm (fun i j => x i * (x j * M j i))]
  apply congrArg (fun z => _ + z)
  apply congrArg fsum
  funext i
  apply congrArg fsum
  funext j
  exact mul_left_comm _ _ _

theorem quad_eq [IsCharP K 0] (x : V K n) (M N : Mat K n n)
    (h : ∀ i j, M i j + M j i = N i j + N j i) : quad x M = quad x N := by
  have he : quad x M + quad x M = quad x N + quad x N := by
    rw [← quad_symm, ← quad_symm, funext (fun i => funext (h i))]
  have two : (1 : K) + 1 ≠ 0 := by
    rw [← ofNat_add 1 1, ofNat_eq_natCast]
    exact natCast_ne_zero (n := 2) (by decide)
  have half (a : K) : ((1 : K) + 1)⁻¹ * (a+a) = a := by
    have e : a+a = (1+1)*a := by rw [right_distrib, one_mul]
    rw [e, ← mul_assoc, inv_mul_cancel two, one_mul]
  exact (half _).symm.trans ((congrArg (fun z => ((1 : K)+1)⁻¹ * z) he).trans (half _))

theorem cast_sumZ (f : Fin n → Int) : (IntCast.intCast (sumZ f) : K) = fsum (fun i => (IntCast.intCast (f i) : K)) := by
  induction n with
  | zero => exact intCast_zero
  | succ n ih => simp only [sumZ, fsum, intCast_add, ih]

theorem unit_ident (i j : Fin n) : (IntCast.intCast (unit i j) : K) = ident i j := by
  by_cases h : i = j
  · subst i; simp only [unit, ident, ite_true, intCast_one]
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp only [unit, ident, h, hn, ite_false, intCast_zero]

theorem quad_gram (op : Law) (rev : Bool) (x : V K n) (a b : Fin n) :
    mm (transpose (scalar op rev x)) (scalar op rev x) a b =
    quad x (fun i j => (IntCast.intCast (gramCoeff op rev i j a b) : K)) := by
  let B := fun i k j : Fin n => (IntCast.intCast (basis op rev i k j) : K)
  calc
    _ = fsum (fun k => fsum (fun i => fsum (fun j =>
        x i * B i k a * (x j * B j k b)))) := by
      simp only [mm, transpose, scalar, B, ← fsum_mul_right]
      simp only [← fsum_mul_left]
    _ = _ := by
      rw [fsum_comm (fun k i => fsum (fun j => x i * B i k a * (x j * B j k b)))]
      unfold quad
      apply congrArg fsum
      funext i
      rw [fsum_comm (fun k j => x i * B i k a * (x j * B j k b))]
      simp only [gramCoeff, cast_sumZ, intCast_mul, ← fsum_mul_left, B]
      apply congrArg fsum
      funext j
      apply congrArg fsum
      funext k
      simp only [mul_assoc, mul_left_comm]

theorem quad_rhs (c : Int) (x : V K n) (a b : Fin n) :
    quad x (fun i j => (IntCast.intCast (rhs c i j a b) : K)) =
    gram (IntCast.intCast c) x a b := by
  have hsingle (i : Fin n) : fsum (fun j => x j * ident i j) = x i := by
    simp only [mul_comm _ (ident _ _), fsum_ident]
  have h1 (i j : Fin n) : x i * (x j * (ident i j * (ident a b : K))) =
      x i * (x j * ident i j) * ident a b := by simp only [mul_assoc]
  have h2 (i j : Fin n) : x i * (x j * (IntCast.intCast c * ident a i * ident b j)) =
      IntCast.intCast c * (x i * ident a i) * (x j * ident b j) := by
    simp only [mul_assoc, mul_left_comm]
  simp only [quad, rhs, intCast_sub, intCast_mul, unit_ident]
  simp only [sub_eq_add_neg, left_distrib,
    mul_neg, fsum_add, fsum_neg, h1, h2]
  simp only [fsum_mul_right, fsum_mul_left, hsingle, gram, norm, sub_eq_add_neg]

theorem gram_eq [IsCharP K 0] {op : Law} {c : Int} (h : Verified op c n)
    (rev : Bool) (x : V K n) :
    mm (transpose (scalar op rev x)) (scalar op rev x) = gram (IntCast.intCast c) x := by
  funext a b
  rw [quad_gram, ← quad_rhs c x a b]
  apply quad_eq
  intro i j
  rw [← intCast_add, ← intCast_add, h rev i j a b]

theorem verified_laws [IsCharP K 0] {op : Law} {c : Int} (h : Verified op c n) :
    Laws (K := K) (n := n) (tensor op) (IntCast.intCast c) :=
  fun x => ⟨gram_eq h false x, gram_eq h true x⟩

theorem compact_laws [IsCharP K 0] : Laws (K := K) (n := 8) (tensor compact) 0 := by
  simpa only [intCast_zero] using verified_laws (K := K) compact_coeff

theorem fano_laws [IsCharP K 0] : Laws (K := K) (n := 7) (tensor fano) 1 := by
  simpa only [intCast_one] using verified_laws (K := K) fano_coeff

theorem cast_one (E : Extension R K n) : E.cast 1 = 1 := by
  have h : E.cast 1 ≠ 0 := fun hz => zero_ne_one (E.faithful _ hz).symm
  have t := E.mul 1 1
  rw [mul_one] at t
  have e := congrArg (fun z => (E.cast 1)⁻¹ * z) t
  simp only [← mul_assoc, inv_mul_cancel h, one_mul] at e
  exact e.symm

theorem cast_neg (E : Extension R K n) (x : R) : E.cast (-x) = -E.cast x := by
  rw [← AddCommGroup.add_right_inj (E.cast x), ← E.add, AddCommGroup.add_neg_cancel,
    E.zero, AddCommGroup.add_neg_cancel]

theorem cast_integral (E : Extension R K n) (d : Int) :
    E.cast (IntCast.intCast d) = IntCast.intCast d := by
  have pos (a : Nat) : E.cast (IntCast.intCast (Int.ofNat a)) = IntCast.intCast (Int.ofNat a) := by
    induction a with
    | zero => exact (congrArg E.cast intCast_zero).trans (E.zero.trans intCast_zero.symm)
    | succ a ih =>
      have ha : Int.ofNat (a+1) = Int.ofNat a + 1 := rfl
      simp only [ha, intCast_add, E.add, ih, intCast_one, cast_one]
  cases d with
  | ofNat a => exact pos a
  | negSucc a =>
    have ha : Int.negSucc a = -Int.ofNat (a+1) := rfl
    simp only [ha, intCast_neg, cast_neg, pos]

/-- The first factor A has terms as rows. U stores output columns and W
stores right forms. Here all coefficients lie in the base field. -/
def Decomposes (op : Law) (A : Mat R r n) (U : Mat R n r) (W : Mat R r n) : Prop :=
  ∀ i a b : Fin n, IntCast.intCast (op (unit i) (unit b) a) =
    fsum (fun s => U a s * A s i * W s b)

theorem extend_algorithm (E : Extension R K n) {op : Law}
    {A : Mat R r n} {U : Mat R n r} {W : Mat R r n} (h : Decomposes op A U W) :
    RealAlgorithm E (tensor op) A (fun i => liftV E (U i)) (liftM E W) := by
  intro x
  funext a b
  have he (i : Fin n) : IntCast.intCast (basis op false i a b) =
      fsum (fun s => E.cast (U a s) * E.cast (A s i) * E.cast (W s b)) := by
    have e := congrArg E.cast (h i a b)
    rw [cast_integral, lift_sum] at e
    exact e.trans (congrArg fsum (funext fun s => by simp only [liftV, E.mul]))
  simp only [tensor, scalar, he, ← fsum_mul_left, mm, scaled, mv, liftM, liftV,
    ← fsum_mul_right]
  rw [fsum_comm (fun i s => x i * (E.cast (U a s) * E.cast (A s i) * E.cast (W s b)))]
  apply congrArg fsum
  funext s
  apply congrArg fsum
  funext i
  simp only [mul_assoc, mul_comm]

theorem compact_rank_ge_18 [IsCharP K 0] (E : Extension R K 8)
    {A : Mat R r 8} {U : Mat R 8 r} {W : Mat R r 8}
    (h : Decomposes compact A U W) : 18 ≤ r :=
  compact_lower E compact_laws (extend_algorithm E h)

theorem fano_rank_ge_15 [IsCharP K 0] (E : Extension R K 7)
    {A : Mat R r 7} {U : Mat R 7 r} {W : Mat R r 7}
    (h : Decomposes fano A U W) : 15 ≤ r :=
  fano_lower E fano_laws (extend_algorithm E h)

end BilinearRankAndCoxeter.Tensor.Pencil

/- End CompactRank -/

/-! ## OrderedRank -/

/-!
# Base-field formulation of the two pencil bounds

Only a homomorphism from the ordered base field into a characteristic-zero
field admitting square roots is needed. Positivity follows from order.
Completing the square supplies the isotropic parameter.
-/

namespace BilinearRankAndCoxeter.Tensor.Pencil

open BilinearRankAndCoxeter.Tensor.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add add_left_comm)
open AddCommGroup (add_neg_cancel sub_add_cancel)
variable {R K : Type} [Field R] [Field K] {n r : Nat}

def inner (x y : V K n) : K := fsum fun i => x i * y i

theorem norm_pencil (x y : V K n) (t : K) :
    norm (fun i => x i + t * y i) =
    norm x + t * inner x y + t * (inner x y + norm y * t) := by
  have e (a b : K) : (a + t * b) * (a + t * b) =
      a * a + t * (a * b) + t * (a * b + b * b * t) := by
    rw [right_distrib, left_distrib, mul_left_comm a t, mul_assoc t,
      left_distrib b, mul_comm b a, mul_left_comm b t, mul_comm t (b * b)]
  simp only [norm, inner, e, fsum_add, fsum_mul_left, fsum_mul_right]

theorem complete_square (a b c s : K) (hc : c ≠ 0) (hs : s*s = b*b - c*a) :
    ∃ t, a + t * b + t * (b + c * t) = 0 := by
  let t := (s - b) / c
  have ht : c * t = s - b := by rw [mul_comm]; exact div_mul_cancel hc
  refine ⟨t, ?_⟩
  apply Or.resolve_left _ hc
  apply of_mul_eq_zero
  have et : b + c*t = s := by rw [add_comm, ht, sub_add_cancel]
  rw [et, left_distrib, left_distrib, ← mul_assoc c t, ← mul_assoc c t, ht]
  calc
    _ = (c*a + s*s) + -(b*b) + (s*b + -(b*s)) := by
      simp only [sub_eq_add_neg, right_distrib, neg_mul, add_assoc, add_left_comm]
    _ = 0 := by
      rw [mul_comm b s, add_neg_cancel, add_zero, hs, add_comm (c*a), sub_add_cancel,
        add_neg_cancel]

theorem quadratic_root (sq : ∀ a : K, ∃ b, b*b = a)
    (x y : V K n) (hy : norm y ≠ 0) :
    ∃ t, norm (fun i => x i + t * y i) = 0 := by
  obtain ⟨s, hs⟩ := sq (inner x y * inner x y - norm y * norm x)
  obtain ⟨t, ht⟩ := complete_square _ _ _ s hy hs
  exact ⟨t, (norm_pencil x y t).trans ht⟩

structure Embedding (R K : Type) [Field R] [Field K] where
  toFun : R → K
  one : toFun 1 = 1
  add : ∀ a b, toFun (a + b) = toFun a + toFun b
  mul : ∀ a b, toFun (a * b) = toFun a * toFun b

theorem Embedding.zero (e : Embedding R K) : e.toFun 0 = 0 := by
  rw [← AddCommGroup.add_right_inj (e.toFun 0), ← e.add, add_zero, add_zero]

theorem Embedding.reflect (e : Embedding R K) (a : R) (ha : e.toFun a = 0) : a = 0 := by
  apply Classical.byContradiction
  intro hn
  have h := e.mul a a⁻¹
  rw [mul_inv_cancel hn, e.one, ha, zero_mul] at h
  exact zero_ne_one h.symm

theorem Embedding.norm (e : Embedding R K) (x : V R n) :
    e.toFun (Pencil.norm x) = Pencil.norm (fun i => e.toFun (x i)) := by
  induction n with
  | zero => exact e.zero
  | succ n ih =>
    unfold Pencil.norm at *
    rw [fsum, e.add, e.mul, ih (fun i => x i.succ)]
    rfl

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem nonneg (a : R) : 0 ≤ a * a := by
  rcases Std.le_total (a := 0) (b := a) with h | h
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos h h

theorem norm_nonneg (x : V R n) : 0 ≤ norm x := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    have e := OrderedAdd.add_le_add (nonneg (x 0)) (ih (fun i => x i.succ))
    rw [add_zero] at e
    exact e

theorem positive_definite (x : V R n) (h : norm x = 0) : Trivial x := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    let y := fun i : Fin n => x i.succ
    change x 0 * x 0 + norm y = 0 at h
    have a : x 0 * x 0 ≤ 0 := by
      have e := (OrderedAdd.add_le_right_iff (x 0 * x 0)).mp (norm_nonneg y)
      rw [add_zero, h] at e
      exact e
    have b := Std.le_antisymm a (nonneg (x 0))
    rw [b, zero_add] at h
    exact Fin.cases (Or.elim (of_mul_eq_zero b) id id) (ih y h)

def orderedExtension (n : Nat) (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a) :
    Extension R K n where
  cast := e.toFun
  zero := e.zero
  faithful := e.reflect
  add := e.add
  mul := e.mul
  positive x h := positive_definite x (e.reflect _ ((e.norm x).trans h))
  roots := quadratic_root sq

theorem compact_ordered [IsCharP K 0] (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a)
    {A : Mat R r 8} {U : Mat R 8 r} {W : Mat R r 8}
    (h : Decomposes compact A U W) : 18 ≤ r :=
  compact_rank_ge_18 (orderedExtension 8 e sq) h

theorem fano_ordered [IsCharP K 0] (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a)
    {A : Mat R r 7} {U : Mat R 7 r} {W : Mat R r 7}
    (h : Decomposes fano A U W) : 15 ≤ r :=
  fano_rank_ge_15 (orderedExtension 7 e sq) h

end BilinearRankAndCoxeter.Tensor.Pencil

/- End OrderedRank -/

/-! ## FieldBounds -/

/-!
# The field bounds in a common language

Each list of terms gives a factorization over every characteristic-zero
field. This also relates the cleared integer identity to the field
notion of a tensor decomposition used by the pencil argument.
-/

namespace BilinearRankAndCoxeter.Tensor.Pencil
open BilinearRankAndCoxeter.Tensor.LA
open Lean.Grind Semiring CommSemiring Ring Field

attribute [local instance] Ring.intCast
variable {R K : Type} [Field R] [Field K] {n r : Nat}

def HasScheme (K : Type) [Field K] (op : Law) (n r : Nat) : Prop :=
  ∃ (A : Mat K r n) (U : Mat K n r) (W : Mat K r n), Decomposes op A U W

theorem cast_list (l : List Term) (f : Term → Int) :
    (Int.cast (l.map f).sum : K) = fsum (fun i : Fin l.length => Int.cast (f (l.get i))) := by
  induction l with
  | nil => exact intCast_zero
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, intCast_add, ih]
    rfl

theorem field_scheme [IsCharP K 0] {op : Law} {l : List Term} {D : Int}
    (h : Valid l D n r) (he : Entrywise l D n op) : HasScheme K op n r := by
  have hd : (Int.cast D : K) ≠ 0 := by
    intro e
    have he' := (IsCharP.intCast_eq_zero_iff 0 D).mp e
    exact Int.ne_of_gt h.2.1 ((Int.emod_zero D).symm.trans he')
  rw [← h.1]
  refine ⟨fun s i => Int.cast (coord (l.get s).u i),
    fun a s => (Int.cast D)⁻¹ * (Int.cast (D / (l.get s).d) * Int.cast (coord (l.get s).w a)),
    fun s b => Int.cast (coord (l.get s).v b), ?_⟩
  intro i a b
  have eq := congrArg (Int.cast (R := K)) (he i b a)
  rw [entry, cast_list, intCast_mul] at eq
  calc
    _ = (Int.cast D)⁻¹ * (Int.cast D * (Int.cast (op (unit i) (unit b) a) : K)) := by
      rw [← mul_assoc, inv_mul_cancel hd, one_mul]
    _ = _ := by
      rw [← eq, ← fsum_mul_left]
      apply congrArg fsum
      funext s
      simp only [intCast_mul, mul_comm, mul_left_comm]
      simp only [mul_assoc]

theorem zorn_upper [IsCharP K 0] : HasScheme K zorn 8 21 := field_scheme z21_valid.1 z21_exact
theorem fano_upper [IsCharP K 0] : HasScheme K fano 7 20 := field_scheme f20_valid f20_exact
theorem compact_upper [IsCharP K 0] : HasScheme K compact 8 24 := field_scheme o24_valid o24_exact

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable [IsCharP R 0] [IsCharP K 0]

theorem fano_bounds (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a) :
    HasScheme R fano 7 20 ∧ ∀ r, HasScheme R fano 7 r → 15 ≤ r := by
  refine ⟨fano_upper, ?_⟩
  rintro r ⟨_, _, _, h⟩
  exact fano_ordered e sq h

theorem compact_bounds (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a) :
    HasScheme R compact 8 24 ∧ ∀ r, HasScheme R compact 8 r → 18 ≤ r := by
  refine ⟨compact_upper, ?_⟩
  rintro r ⟨_, _, _, h⟩
  exact compact_ordered e sq h

end BilinearRankAndCoxeter.Tensor.Pencil

/- End FieldBounds -/

/-! ## Dual -/

/-!
# Dual Gram matrix of independent first forms

For a row basis A and diagonal sign matrix Q, the primal vectors dual
under the quadratic pairing to the selected forms are Q Aᵀ eᵢ. Thus the
dual Gram matrix is A Q Aᵀ. Every projection and frame obtained in these
coordinates is transported back to the original tensor coordinates.
-/

namespace BilinearRankAndCoxeter.Tensor.Lower
open Lean.Grind Semiring CommSemiring Ring
open BilinearRankAndCoxeter.Tensor.LA BilinearRankAndCoxeter.Tensor.Pivot

variable {K : Type} [Field K] {n d : Nat}

def diagSigns (σ : Fin n → K) : Mat K n n := fun i j => σ i * ident i j

def dualMap (σ : Fin n → K) (A : Mat K n n) := mm (diagSigns σ) (transpose A)

def dualGram (σ : Fin n → K) (A : Mat K n n) := mm A (dualMap σ A)

theorem signs_symmetric (σ : Fin n → K) : transpose (diagSigns σ) = diagSigns σ := by
  funext i j
  by_cases h : i = j
  · subst j; rfl
  · simp only [transpose, diagSigns, ident, h, Ne.symm h, ite_false, mul_zero]

theorem dual_symm (σ : Fin n → K) (A : Mat K n n) (i j : Fin n) :
    dualGram σ A i j = dualGram σ A j i := by
  have e : transpose (dualGram σ A) = dualGram σ A := by
    rw [dualGram, dualMap, transpose_mm, transpose_mm, signs_symmetric,
      transpose_transpose, mm_assoc]
  exact congrFun (congrFun e j) i

theorem signs_mv (σ : Fin n → K) (x : V K n) (i : Fin n) :
    mv (diagSigns σ) x i = σ i * x i := by
  simp only [mv, diagSigns, mul_assoc, fsum_mul_left, fsum_ident]

theorem signs_involutive {σ : Fin n → K} (sgn : ∀ i, σ i * σ i = 1) :
    mm (diagSigns σ) (diagSigns σ) = ident := by
  funext i j
  change mv (diagSigns σ) (fun k => σ k * ident k j) i = ident i j
  rw [signs_mv, ← mul_assoc, sgn, one_mul]

theorem mm_independent {A B : Mat K n n} (ha : Independent A) (hb : Independent B) :
    Independent (mm A B) := by
  intro x h
  rw [mv_mm] at h
  exact hb x (ha _ h)

theorem dual_independent {σ : Fin n → K} (sgn : ∀ i, σ i * σ i = 1)
    {A : Mat K n n} (ha : Independent A) : Independent (dualGram σ A) := by
  obtain ⟨B, ba⟩ := ha.left_inverse
  have ab := saturated_inverse ba
  have ht : mm (transpose B) (transpose A) = ident := by
    rw [← transpose_mm, ab, transpose_ident]
  exact mm_independent ha (mm_independent (independent_of_left_inverse (signs_involutive sgn))
    (independent_of_left_inverse ht))

theorem move_transpose (A : Mat K n n) (x y : V K n) :
    fsum (fun i => mv (transpose A) x i * y i) = fsum (fun i => x i * mv A y i) := by
  simp only [mv, transpose, ← fsum_mul_right, ← fsum_mul_left]
  rw [fsum_comm (fun i j => A j i * x j * y i)]
  apply congrArg fsum
  funext i
  apply congrArg fsum
  funext j
  rw [mul_comm (A i j), mul_assoc]

theorem dual_pair {σ : Fin n → K} (sgn : ∀ i, σ i * σ i = 1)
    (A : Mat K n n) (x y : V K n) :
    fsum (fun i => mv (dualMap σ A) y i * (σ i * mv (dualMap σ A) x i)) =
      gram (dualGram σ A) x y := by
  rw [dualGram, gram, mv_mm A, ← move_transpose]
  apply congrArg fsum
  funext i
  unfold dualMap
  rw [mv_mm, signs_mv, mul_comm (σ i) (mv (transpose A) y i), mul_assoc,
    ← mul_assoc (σ i), sgn, one_mul]

variable [IsCharP K 0]

theorem dual_frame {σ : Fin n → K} (sgn : ∀ i, σ i * σ i = 1)
    {A : Mat K n n} (ha : Independent A) {s : List (Fin n)}
    (sq : ∀ z : K, ∃ t, t*t = z) (p : Projects (gram (dualGram σ A)) s)
    (hd : s.length + d ≤ n) :
    ∃ w : Fin d → V K n, (∀ i, ∀ j ∈ s, mv A (w i) j = 0) ∧
      ∀ i j, fsum (fun k => w j k * (σ k * w i k)) = ident i j := by
  have reg := gram_regular _ (dual_symm σ A) (dual_independent sgn ha)
  obtain ⟨u, hu, he⟩ := orthonormal sq reg p hd
  refine ⟨fun i => mv (dualMap σ A) (u i), ?_, ?_⟩
  · intro i j hj
    have eq := hu i j hj
    rw [gram_axis, dualGram, mv_mm A] at eq
    exact eq
  · intro i j
    exact (dual_pair sgn A (u i) (u j)).trans (he i j)

end BilinearRankAndCoxeter.Tensor.Lower

/- End Dual -/

/-! ## SplitCoeffs -/

namespace BilinearRankAndCoxeter.Tensor.Lower

def splitLCoeff (i u v : Fin 8) : Int := split (unit i) (unit v) u
def splitDCoeff (i u v : Fin 8) : Int := split (bar (unit i)) (unit v) u

def splitSumZ : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + splitSumZ (n := n) (fun i => f i.succ)

def splitDL (i j u v : Fin 8) : Int :=
  splitSumZ (fun k => splitDCoeff i u k * splitLCoeff j k v)

theorem split_unit_coeff : ∀ i j : Fin 8,
    splitLCoeff i j 0 = if i = j then 1 else 0 := by decide +kernel

set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

/-- Every coefficient of the polarized adjoint identity on basis vectors. -/
theorem split_clifford_coeff : ∀ i j u v : Fin 8,
    splitDL i j u v + splitDL j i u v =
      (if i = j then 1 else 0) * (2 * (if i.val < 4 then 1 else -1) *
      (if u = v then 1 else 0)) := by decide +kernel

end BilinearRankAndCoxeter.Tensor.Lower

/- End SplitCoeffs -/

/-! ## SplitL -/

/-!
## The split adjoint identity over fields

First cast the integer coefficient equations, then sum with the two
independent vectors. This proves both the normalized inverse identity
and anticommutation for every orthogonal pair.
-/

namespace BilinearRankAndCoxeter.Tensor.Lower
open BilinearRankAndCoxeter.Tensor.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommGroup (add_neg_cancel sub_eq_zero_iff add_left_inj)

attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K]

def splitL (x : Fin 8 → K) : Sq K 8 :=
  ⟨fun u v => fsum fun i => x i * Int.cast (splitLCoeff i u v)⟩

def splitD (x : Fin 8 → K) : Sq K 8 :=
  ⟨fun u v => fsum fun i => x i * Int.cast (splitDCoeff i u v)⟩

def q (x y : Fin 8 → K) := fsum fun i =>
  y i * ((if i.val < 4 then 1 else -1) * x i)

theorem split_id_cast (i j : Fin 8) :
    (Int.cast (if i = j then 1 else 0) : K) = ident i j := by
  unfold ident
  split <;> simp only [intCast_zero, intCast_one]

theorem split_sign_cast (i : Fin 8) :
    (Int.cast (if i.val < 4 then 1 else -1) : K) = (if i.val < 4 then 1 else -1) := by
  split <;> simp only [intCast_neg, intCast_one]

theorem splitL_unit (w : Fin 8 → K) (i : Fin 8) : (splitL w).val i 0 = w i := by
  simp only [splitL, split_unit_coeff, split_id_cast]
  exact fsum_ident_right w i

theorem splitL_zero (w : Fin 8 → K) (h : splitL w = 0) : ∀ i, w i = 0 := by
  intro i
  rw [← splitL_unit w i, h, Sq.val_zero]

theorem splitSumZ_cast {n : Nat} (f : Fin n → Int) :
    (Int.cast (splitSumZ f) : K) = fsum (fun i => Int.cast (f i)) := by
  induction n with
  | zero => exact intCast_zero
  | succ n ih =>
    rw [splitSumZ, intCast_add, ih, fsum]

theorem split_clifford_cast (i j u v : Fin 8) :
    (Int.cast (splitDL i j u v) : K) + Int.cast (splitDL j i u v) =
      ident i j * (2 * (if i.val < 4 then 1 else -1) * ident u v) := by
  rw [← intCast_add, split_clifford_coeff]
  simp only [intCast_mul, split_id_cast, split_sign_cast]
  rw [show (Int.cast 2 : K) = 2 from Ring.intCast_ofNat 2]

theorem exchange_three {n : Nat} (f : Fin n → Fin n → Fin n → K) :
    fsum (fun k => fsum fun i => fsum fun j => f k i j) =
    fsum (fun i => fsum fun j => fsum fun k => f k i j) := by
  rw [fsum_comm (fun k i => fsum (f k i))]
  apply congrArg fsum
  funext i
  exact fsum_comm (fun k j => f k i j)

theorem split_product (x y : Fin 8 → K) (u v : Fin 8) :
    (splitD x * splitL y).val u v =
      fsum fun i => fsum fun j => x i * y j * Int.cast (splitDL i j u v) := by
  simp only [Sq.val_mul, mm, splitD, splitL, splitDL, splitSumZ_cast,
    intCast_mul, ← fsum_mul_right, ← fsum_mul_left]
  rw [exchange_three, fsum_comm]
  apply congrArg fsum
  funext i
  apply congrArg fsum
  funext j
  apply congrArg fsum
  funext k
  simp only [mul_assoc, mul_left_comm]

theorem split_pair (x y : Fin 8 → K) (u v : Fin 8) :
    (splitD x * splitL y).val u v + (splitD y * splitL x).val u v =
    2 * q x y * ident u v := by
  rw [split_product, split_product,
    fsum_comm (fun i j => y i * x j * Int.cast (splitDL i j u v))]
  simp only [← fsum_add, mul_comm (y _) (x _), ← left_distrib, split_clifford_cast]
  calc
    _ = fsum fun i : Fin 8 => fsum fun j =>
        ident i j * (2 * (y j * ((if i.val < 4 then 1 else -1) * x i)) * ident u v) := by
      apply congrArg fsum
      funext i
      apply congrArg fsum
      funext j
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by simp only [fsum_ident, fsum_mul_right, fsum_mul_left, q]

theorem split_cross (x y : Fin 8 → K) (h : q x y = 0) :
    splitD x * splitL y = -(splitD y * splitL x) := by
  apply Sq.ext
  intro i j
  have hp := split_pair x y i j
  rw [h, mul_zero, zero_mul] at hp
  rw [Sq.val_neg, ← add_left_inj ((splitD y * splitL x).val i j), hp,
    AddCommGroup.neg_add_cancel]

variable [IsCharP K 0]

theorem split_left (x : Fin 8 → K) (hx : q x x = 1) :
    splitD x * splitL x = 1 := by
  apply Sq.ext
  intro i j
  have hp := split_pair x x i j
  rw [hx, mul_one] at hp
  rw [Sq.val_one, ← sub_eq_zero_iff]
  apply Or.resolve_left _ (two_ne_zero (K := K))
  apply of_mul_eq_zero
  rw [sub_eq_add_neg, left_distrib, mul_neg]
  have hd (z : K) : 2 * z = z + z := by
    rw [show (2 : K) = 1 + 1 from Semiring.ofNat_add 1 1, right_distrib, one_mul]
  rw [hd, hp, add_neg_cancel]

theorem split_right (x : Fin 8 → K) (hx : q x x = 1) :
    splitL x * splitD x = 1 := by
  have h := congrArg Sq.val (split_left x hx)
  rw [Sq.val_mul, Sq.val_one] at h
  apply Sq.ext
  intro i j
  rw [Sq.val_mul, Sq.val_one, saturated_inverse h]

end BilinearRankAndCoxeter.Tensor.Lower

/- End SplitL -/

/-! ## SplitRank -/

/-!
# Rank at least 17 for split multiplication

The matrices a, y, x contain respectively the first forms, second forms
and output vectors, one summand per row. All square roots may be taken in
the coefficient field after extending scalars. No bound on the intermediate
ranks or the selected restrictions is assumed.
-/

namespace BilinearRankAndCoxeter.Tensor.Lower

open Lean.Grind Semiring CommSemiring Ring
open BilinearRankAndCoxeter.Tensor.LA BilinearRankAndCoxeter.Tensor.Pivot

attribute [local instance] Ring.intCast

variable {K : Type} [Field K] {m d : Nat}
variable {a x y : Mat K m 8}

/-- First slot, second slot, output, in that order. -/
def SplitExpansion (a x y : Mat K m 8) : Prop :=
  ∀ i j k : Fin 8, (Int.cast (splitLCoeff i k j) : K) =
    fsum (fun s => a s i * (x s k * y s j))

theorem split_expands (h : SplitExpansion a x y) (w : V K 8) :
    splitL w = slice x y (mv a w) := by
  apply Sq.ext
  intro k j
  unfold SplitExpansion at h
  simp only [splitL, slice, sumSq, atom, h, mv, ← fsum_mul_left, ← fsum_mul_right]
  rw [fsum_comm (fun i s => w i * (a s i * (x s k * y s j)))]
  apply congrArg fsum
  funext s
  apply congrArg fsum
  funext i
  rw [← mul_assoc, mul_comm (w i)]

theorem first_independent (h : SplitExpansion a x y) : Independent a := by
  intro w hw
  apply splitL_zero
  rw [split_expands h]
  apply Sq.ext
  intro k j
  simp only [slice, sumSq, atom, hw, zero_mul, fsum_zero, Sq.val_zero]

def signature8 (i : Fin 8) : K := if i.val < 4 then 1 else -1

theorem signature_sq (i : Fin 8) : signature8 i * signature8 i = (1 : K) := by
  unfold signature8
  split <;> simp only [one_mul, neg_mul, AddCommGroup.neg_neg]

variable [IsCharP K 0]

theorem split_frame (h : SplitExpansion a x y) (w : Fin d → V K 8)
    (orth : ∀ i j, q (w i) (w j) = ident i j) :
    SliceFrame x y (fun i => mv a (w i)) (fun i => splitD (w i)) := by
  constructor
  · intro i
    rw [← split_expands h]
    apply split_left
    rw [orth, ident, ite_eq_left rfl]
  · intro i
    rw [← split_expands h]
    apply split_right
    rw [orth, ident, ite_eq_left rfl]
  · intro i j ne
    rw [← split_expands h, ← split_expands h]
    apply split_cross
    rw [orth, ident, ite_eq_right ne]

/-- The chosen basis indices correspond to actual terms: removing all
of them preserves every slice on the resulting frame. -/
theorem restrict_split (h : SplitExpansion a x y) (sq : ∀ z : K, ∃ r, r*r = z)
    {b : Fin 8 → Fin m} (basis : Independent (fun i => a (b i))) {s : List (Fin 8)}
    (p : Projects (gram (dualGram signature8 (fun i => a (b i)))) s)
    (hd : s.length + d ≤ 8) :
    ∃ (x' y' : Mat K (outside (s.map b)).length 8)
      (a' : Fin d → Fin (outside (s.map b)).length → K) (D : Fin d → Sq K 8),
      SliceFrame x' y' a' D := by
  obtain ⟨w, kills, orth⟩ := dual_frame signature_sq basis sq p hd
  have full := split_frame h w orth
  have zero (i : Fin d) (j : Fin m) (hj : j ∈ s.map b) : mv a (w i) j = 0 := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    exact kills i k hk
  exact ⟨_, _, _, _, erase_frame full (s.map b) zero⟩

/-- Over every quadratically closed characteristic-zero field, every
entrywise split multiplication algorithm has at least seventeen terms. -/
theorem split_rank (sq : ∀ z : K, ∃ r, r*r = z) (h : SplitExpansion a x y) : 17 ≤ m := by
  obtain ⟨b, inj, basis⟩ := extract_rows (first_independent h)
  have sym := dual_symm signature8 (fun i => a (b i))
  have inv := dual_independent signature_sq basis
  obtain ⟨s, nd, sizes, p, _, _⟩ := gram_stops _ sym inv
  have count := outside_length (nodup_map inj nd)
  rw [List.length_map] at count
  rcases sizes with ⟨h4, _⟩ | ⟨h5, _⟩
  · obtain ⟨_, _, _, _, frame⟩ := restrict_split (d := 4) h sq basis p (by omega)
    have := frame4_price frame sq
    omega
  · obtain ⟨_, _, _, _, frame⟩ := restrict_split (d := 3) h sq basis p (by omega)
    have := frame3_price frame
    omega

end BilinearRankAndCoxeter.Tensor.Lower

/- End SplitRank -/

/-! ## ZornPullback -/

/-! # Lower bound in the stored Zorn basis and after scalar extension -/

namespace BilinearRankAndCoxeter.Tensor.Lower



def P (u i : Fin 8) : Int := toZorn (unit i) u

def zornTensor (u v w : Fin 8) : Int := zorn (unit u) (unit v) w

def pullInputs (i j w : Fin 8) : Int :=
  splitSumZ fun u => P u i * splitSumZ (fun v => P v j * zornTensor u v w)

/-- Transform the two inputs by P and the output by its transpose.
The latter gives the factor of two on the right. -/
theorem zorn_pullback : ∀ i j k : Fin 8,
    (splitSumZ fun w => P w k * pullInputs i j w) = 2 * splitLCoeff i k j := by
  set_option maxHeartbeats 100000000 in
  set_option maxRecDepth 16384 in
  decide +kernel
end BilinearRankAndCoxeter.Tensor.Lower

/- End ZornPullback -/
