import Init

/-! # Linear algebra for substitution and exterior flattenings -/

/-! ## Matrix -/

/-! # Finite sums and matrices for the rank arguments -/

namespace BilinearRankAndCoxeter.Tensor.LA

open Lean.Grind

abbrev Mat (K : Type) (n m : Nat) := Fin n → Fin m → K

variable {K : Type} [Field K] {n m p : Nat}

def fsum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + fsum (n := n) (fun i => f i.succ)

def mv (A : Mat K n m) (x : Fin m → K) (i : Fin n) := fsum fun j => A i j * x j

def mm (A : Mat K n m) (B : Mat K m p) (i : Fin n) (j : Fin p) := fsum fun k => A i k * B k j

def ident (i j : Fin n) : K := if i = j then 1 else 0

def Independent (A : Mat K n m) : Prop :=
  ∀ x : Fin m → K, (∀ i, mv A x i = 0) → ∀ j, x j = 0

open Semiring CommSemiring Ring
open AddCommMonoid (zero_add add_left_comm)
open AddCommGroup (neg_zero neg_add)

theorem fsum_zero : fsum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n <;> simp_all [fsum, add_zero]

theorem fsum_add (f g : Fin n → K) :
    fsum (fun i => f i + g i) = fsum f + fsum g := by
  induction n with
  | zero => simp [fsum, add_zero]
  | succ n ih =>
    simp only [fsum, ih, add_assoc]
    rw [add_left_comm (g 0)]

theorem fsum_neg (f : Fin n → K) : fsum (fun i => -f i) = -fsum f := by
  induction n with
  | zero => simp [fsum, neg_zero]
  | succ n ih => simp only [fsum, ih, neg_add]

theorem fsum_sub (f g : Fin n → K) :
    fsum (fun i => f i - g i) = fsum f - fsum g := by
  simp only [sub_eq_add_neg, fsum_add, fsum_neg]

theorem fsum_mul_left (a : K) (f : Fin n → K) :
    fsum (fun i => a * f i) = a * fsum f := by
  induction n with
  | zero => simp [fsum, mul_zero]
  | succ n ih => simp only [fsum, ih, left_distrib]

theorem fsum_mul_right (f : Fin n → K) (a : K) :
    fsum (fun i => f i * a) = fsum f * a := by
  induction n with
  | zero => simp [fsum, zero_mul]
  | succ n ih => simp only [fsum, ih, right_distrib]

theorem fsum_comm (f : Mat K n m) :
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j)) := by
  induction n with
  | zero => simp [fsum, fsum_zero]
  | succ n ih =>
    simp only [fsum, fsum_add]
    rw [ih (fun i j => f i.succ j)]

theorem ident_symm (i j : Fin n) : (ident i j : K) = ident j i := by
  simp [ident, eq_comm]

theorem fsum_ident (i : Fin n) (f : Fin n → K) :
    fsum (fun j => ident i j * f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [fsum, ident, one_mul, Ne.symm (Fin.succ_ne_zero _), zero_mul, fsum_zero, add_zero]
    · have h := ih k (fun j => f j.succ)
      simp only [ident] at h
      simp [fsum, ident, Fin.succ_ne_zero, zero_mul, zero_add, h]

theorem fsum_ident_right (f : Fin n → K) (i : Fin n) :
    fsum (fun j => f j * ident j i) = f i := by
  simp only [mul_comm _ (ident _ _), ident_symm _ i]
  exact fsum_ident i f

theorem mv_ident (x : Fin n → K) : mv ident x = x := by
  funext i
  exact fsum_ident i x

theorem mv_zero (A : Mat K n m) : mv A (fun _ => 0) = fun _ => 0 := by
  funext i
  simp only [mv, mul_zero, fsum_zero]

theorem mv_mm (A : Mat K n m) (B : Mat K m p) (x : Fin p → K) :
    mv (mm A B) x = mv A (mv B x) := by
  funext i
  simp only [mv, mm, ← fsum_mul_right, ← fsum_mul_left, mul_assoc]
  exact fsum_comm (fun j k => A i k * (B k j * x j))

theorem mm_ident (A : Mat K n m) : mm A ident = A := by
  funext i j
  exact fsum_ident_right (A i) j

theorem ident_mm (A : Mat K n m) : mm ident A = A := by
  funext i j
  exact fsum_ident i (fun k => A k j)

theorem mm_assoc {r : Nat} (A : Mat K n m) (B : Mat K m p) (C : Mat K p r) :
    mm (mm A B) C = mm A (mm B C) := by
  funext i j
  exact congrFun (mv_mm A B (fun k => C k j)) i

end BilinearRankAndCoxeter.Tensor.LA

/- End Matrix -/

/-! ## Dimension -/

/-!
# Dimension, saturation and the Sylvester inequality

Over any field, eliminate a nonzero entry of the first column and
remove its row. The remaining columns are still independent, by lifting
any dependency with the uniquely determined first coordinate.
-/

namespace BilinearRankAndCoxeter.Tensor.LA

open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (sub_eq_zero_iff)

variable {K : Type} [Field K] {n m p r : Nat}

/-- Enumerate all rows except the pivot, putting row 0 in its place. -/
def omitRow (pivot : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  if i.succ = pivot then 0 else i.succ

theorem omitRow_covers (pivot i : Fin (n+1)) (hi : i ≠ pivot) :
    ∃ j, omitRow pivot j = i := by
  by_cases h : i = 0
  · subst i
    exact ⟨pivot.pred (Ne.symm hi), by simp [omitRow]⟩
  · exact ⟨i.pred h, by simp [omitRow, hi]⟩

def pivotTail (A : Mat K (n+1) (m+1)) (pivot : Fin (n+1)) : Mat K n m := fun k j =>
  let i := omitRow pivot k
  A i j.succ - (A i 0 * (A pivot 0)⁻¹) * A pivot j.succ

/-- A dependency of the Schur complement lifts to one of the original columns. -/
theorem pivot_independent {A : Mat K (n+1) (m+1)} (hA : Independent A)
    (pivot : Fin (n+1)) (hp : A pivot 0 ≠ 0) : Independent (pivotTail A pivot) := by
  intro x hx j
  let t := fsum (fun k : Fin m => A pivot k.succ * x k)
  let y : Fin (m+1) → K := Fin.cases (-(A pivot 0)⁻¹ * t) x
  have hy (i : Fin (n+1)) : mv A y i = 0 := by
    simp only [mv, fsum, y, Fin.cases_zero, Fin.cases_succ, neg_mul, mul_neg, ← mul_assoc]
    by_cases hi : i = pivot
    · subst i
      rw [mul_inv_cancel hp, one_mul]
      exact neg_add_cancel t
    · obtain ⟨k, rfl⟩ := omitRow_covers pivot i hi
      have hk := hx k
      simp only [mv, pivotTail, sub_eq_add_neg, right_distrib, neg_mul, mul_assoc,
        fsum_add, fsum_neg, fsum_mul_left] at hk
      rw [add_comm, mul_assoc]
      exact hk
  exact hA y hy j.succ

theorem exists_pivot {A : Mat K n (m+1)} (hA : Independent A) : ∃ i, A i 0 ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have z (i : Fin n) : A i 0 = 0 := Classical.byContradiction (fun hi => h ⟨i, hi⟩)
  have h1 := hA (fun j => ident j 0)
    (fun i => (fsum_ident_right (A i) 0).trans (z i)) 0
  exact zero_ne_one h1.symm

/-- Steinitz's bound for independent columns in an n-dimensional coordinate space. -/
theorem independent_le {A : Mat K n m} (hA : Independent A) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨pivot, hp⟩ := exists_pivot hA
    cases n with
    | zero => exact Fin.elim0 pivot
    | succ n => exact Nat.succ_le_succ (ih (pivot_independent hA pivot hp))

theorem mv_add (A : Mat K n m) (x y : Fin m → K) (i : Fin n) :
    mv A (fun j => x j + y j) i = mv A x i + mv A y i := by
  simp only [mv, left_distrib, fsum_add]

theorem mv_scale (A : Mat K n m) (c : K) (x : Fin m → K) (i : Fin n) :
    mv A (fun j => c * x j) i = c * mv A x i := by
  simp only [mv, mul_left_comm _ c, fsum_mul_left]

theorem Independent.injective {A : Mat K n m} (hA : Independent A)
    {x y : Fin m → K} (h : mv A x = mv A y) : x = y := by
  have g (i : Fin n) : mv A (fun j => x j - y j) i = 0 := by
    have h' := congrFun h i
    simp only [mv, sub_eq_add_neg, left_distrib, mul_neg, fsum_add, fsum_neg]
    exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero_iff.mpr h')
  funext i
  exact sub_eq_zero_iff.mp (hA _ g i)

theorem independent_of_left_inverse {A : Mat K n m} {B : Mat K m n}
    (h : mm A B = ident) : Independent B := by
  intro x hx j
  have e := mv_mm A B x
  rw [h, mv_ident, funext hx, mv_zero] at e
  exact congrFun e j

theorem factor_identity_le {A : Mat K n m} {B : Mat K m n}
    (h : mm A B = ident) : n ≤ m :=
  independent_le (independent_of_left_inverse h)

/-- At saturation a kernel vector would give an extra independent column. -/
theorem saturated_independent {A B : Mat K n n} (h : mm A B = ident) : Independent A := by
  intro x hx j
  apply Classical.byContradiction
  intro hj
  let C : Mat K n (n+1) := fun i => Fin.cases (x i) (B i)
  have hC : Independent C := by
    intro z hz
    let y : Fin n → K := fun k => z k.succ
    have hzero : (fun i => z 0 * x i + mv B y i) = fun _ => 0 := by
      funext i
      have hi := hz i
      simp only [mv, C, fsum, Fin.cases_zero, Fin.cases_succ] at hi
      rw [mul_comm (z 0)]
      exact hi
    have hy (i : Fin n) : y i = 0 := by
      have he := congrFun (congrArg (mv A) hzero) i
      rw [mv_add, mv_scale, hx, mul_zero, zero_add, ← mv_mm, h, mv_ident, mv_zero] at he
      exact he
    have he := congrFun hzero j
    have hy' : y = fun _ => 0 := funext hy
    simp only [hy', mv_zero, add_zero] at he
    have hz0 := (of_mul_eq_zero he).resolve_right hj
    exact Fin.cases hz0 hy
  exact Nat.not_succ_le_self n (independent_le hC)

theorem saturated_inverse {A B : Mat K n n} (h : mm A B = ident) : mm B A = ident := by
  funext i j
  have e : mm A (mm B A) = mm A ident := by rw [← mm_assoc, h, ident_mm, mm_ident]
  have g : mv A (fun k => mm B A k j) = mv A (fun k => ident k j) :=
    funext (fun k => congrFun (congrFun e k) j)
  exact congrFun ((saturated_independent h).injective g) i

/-- Contribution of one intermediate coordinate in an identity factorization. -/
def piece (A B : Mat K n n) (i : Fin n) : Mat K n n := fun a b => A a i * B i b

def trace (M : Mat K n n) : K := fsum (fun i => M i i)

theorem piece_product {A B : Mat K n n} (h : mm A B = ident) (i j a b : Fin n) :
    mm (piece A B i) (piece A B j) a b = A a i * ident i j * B j b := by
  have e := congrFun (congrFun (saturated_inverse h) i) j
  calc
    _ = A a i * mm B A i j * B j b := by
      simp only [mm, piece, ← fsum_mul_left, ← fsum_mul_right, mul_assoc]
    _ = _ := by rw [e]

theorem piece_trace {A B : Mat K n n} (h : mm A B = ident) (i : Fin n) :
    trace (piece A B i) = 1 := by
  have e := congrFun (congrFun (saturated_inverse h) i) i
  simp only [trace, piece, mul_comm (A _ i)]
  exact e.trans (by simp [ident])

def pairPiece (A B : Mat K n n) (i j : Fin n) : Mat K n n :=
  fun a b => piece A B i a b + piece A B j a b

theorem pair_projector {A B : Mat K n n} (h : mm A B = ident) {i j : Fin n} (hij : i ≠ j) :
    mm (pairPiece A B i j) (pairPiece A B i j) = pairPiece A B i j := by
  funext a b
  have hsum : mm (pairPiece A B i j) (pairPiece A B i j) a b =
      (mm (piece A B i) (piece A B i) a b + mm (piece A B j) (piece A B i) a b) +
      (mm (piece A B i) (piece A B j) a b + mm (piece A B j) (piece A B j) a b) := by
    simp only [mm, pairPiece, right_distrib, left_distrib, fsum_add]
  rw [hsum]
  simp only [piece_product h, ident, hij, Ne.symm hij, ite_true, ite_false, mul_one, mul_zero,
    zero_mul, add_zero, zero_add, pairPiece, piece]

theorem pair_trace {A B : Mat K n n} (h : mm A B = ident) (i j : Fin n) :
    trace (pairPiece A B i j) = 1 + 1 := by
  have t : trace (pairPiece A B i j) = trace (piece A B i) + trace (piece A B j) :=
    fsum_add _ _
  rw [t, piece_trace h, piece_trace h]

theorem fsum_last (f : Fin (n+1) → K) :
    fsum f = fsum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  induction n with
  | zero => simp only [fsum, zero_add, add_zero]; rfl
  | succ n ih =>
    rw [fsum, ih (fun i => f i.succ), fsum, add_assoc (α := K)]
    rfl

theorem fsum_split (f : Fin (n+m) → K) :
    fsum f = fsum (fun i : Fin n => f (i.castAdd m)) +
             fsum (fun j : Fin m => f (j.natAdd n)) := by
  induction m with
  | zero => exact (add_zero _).symm
  | succ m ih =>
    rw [fsum_last (n := n+m) f, ih (fun i => f i.castSucc), fsum_last (n := m), add_assoc (α := K)]
    rfl

def concatRows (U : Mat K n m) (V : Mat K p m) : Mat K (n+p) m :=
  Fin.addCases (motive := fun _ => Fin m → K) U V

def concatCols (U : Mat K n m) (V : Mat K n p) : Mat K n (m+p) :=
  fun i => Fin.addCases (motive := fun _ => K) (U i) (V i)

theorem mv_concatCols (U : Mat K n m) (V : Mat K n p) (x : Fin (m+p) → K) (i : Fin n) :
    mv (concatCols U V) x i =
    mv U (fun j => x (j.castAdd p)) i + mv V (fun j => x (j.natAdd m)) i := by
  unfold mv
  rw [fsum_split]
  simp only [concatCols, Fin.addCases_left, Fin.addCases_right]

/-- If A has a right inverse, B is injective and AB factors through r coordinates,
then n + p ≤ m + r. The proof embeds the direct sum by (x,y) ↦ (Cx + By,Yy). -/
theorem sylvester {A : Mat K n m} {B : Mat K m p} {C : Mat K m n}
    {X : Mat K n r} {Y : Mat K r p}
    (hA : mm A C = ident) (hB : Independent B) (h : mm A B = mm X Y) : n + p ≤ m + r := by
  let O : Mat K r n := fun _ _ => 0
  let T := concatRows (concatCols C B) (concatCols O Y)
  have hT : Independent T := by
    intro z hz
    let x : Fin n → K := fun i => z (i.castAdd p)
    let y : Fin p → K := fun j => z (j.natAdd n)
    have hy (i : Fin r) : mv Y y i = 0 := by
      have e := hz (i.natAdd m)
      simp only [T, mv, concatRows, Fin.addCases_right] at e
      change mv (concatCols O Y) z i = 0 at e
      rw [mv_concatCols] at e
      simp only [O, mv, zero_mul, fsum_zero, zero_add] at e
      exact e
    have hx (i : Fin m) : mv C x i + mv B y i = 0 := by
      have e := hz (i.castAdd r)
      simp only [T, mv, concatRows, Fin.addCases_left] at e
      exact (mv_concatCols C B z i).symm.trans e
    have hzero (i : Fin n) : x i = 0 := by
      have e := congrFun (congrArg (mv A) (funext hx)) i
      rw [mv_add, ← mv_mm, ← mv_mm, hA, mv_ident, h, mv_mm X Y, funext hy, mv_zero,
          add_zero, mv_zero] at e
      exact e
    have hBy (i : Fin m) : mv B y i = 0 := by
      have e := hx i
      rw [funext hzero, mv_zero, zero_add] at e
      exact e
    exact Fin.addCases hzero (hB y hBy)
  exact independent_le hT

end BilinearRankAndCoxeter.Tensor.LA

/- End Dimension -/

/-! ## Rank -/

/-!
# Rank factorizations over a field

Construct a maximal family of independent image vectors. Its coefficient
matrix has a right inverse, since the family came from the image.
-/

namespace BilinearRankAndCoxeter.Tensor.LA

open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (add_neg_cancel neg_neg)

variable {K : Type} [Field K] {n m p r : Nat}

def withHead (x : Fin n → K) (A : Mat K n m) : Mat K n (m+1) :=
  fun i => Fin.cases (x i) (A i)

theorem extend {A : Mat K n m} (hA : Independent A)
    {x : Fin n → K} (hx : ¬∃ y, mv A y = x) : Independent (withHead x A) := by
  intro z hz
  let y : Fin m → K := fun j => z j.succ
  have e (i : Fin n) : x i * z 0 + mv A y i = 0 := by
    have hi := hz i
    simp only [mv, withHead, fsum, Fin.cases_zero, Fin.cases_succ] at hi
    exact hi
  have h0 : z 0 = 0 := by
    apply Classical.byContradiction
    intro hne
    apply hx
    refine ⟨fun j => -(z 0)⁻¹ * y j, ?_⟩
    funext i
    have t : mv A y i = -(x i * z 0) := by
      rw [← AddCommGroup.add_right_inj (x i * z 0), e, add_neg_cancel]
    rw [mv_scale, t, neg_mul, mul_neg, neg_neg, mul_left_comm, inv_mul_cancel hne, mul_one]
  have hy (i : Fin n) : mv A y i = 0 := by
    have t := e i
    rw [h0, mul_zero, zero_add] at t
    exact t
  exact Fin.cases h0 (hA y hy)

theorem Independent.cancel {A : Mat K n m} (hA : Independent A)
    {B C : Mat K m p} (h : mm A B = mm A C) : B = C := by
  funext i j
  have e : mv A (fun k => B k j) = mv A (fun k => C k j) :=
    funext (fun k => congrFun (congrFun h k) j)
  exact congrFun (hA.injective e) i

theorem Independent.left_inverse {m : Nat} {A : Mat K n m} (hA : Independent A) :
    ∃ B : Mat K m n, mm B A = ident := by
  by_cases hs : ∀ x, ∃ y, mv A y = x
  · obtain ⟨f, hf⟩ := Classical.axiomOfChoice hs
    let B : Mat K m n := fun i j => f (fun k => ident k j) i
    have h : mm A B = ident := by
      funext i j
      exact congrFun (hf (fun k => ident k j)) i
    refine ⟨B, hA.cancel ?_⟩
    rw [← mm_assoc, h, ident_mm, mm_ident]
  · obtain ⟨x, hx⟩ := Classical.not_forall.mp hs
    have h' := extend hA hx
    obtain ⟨B, hB⟩ := Independent.left_inverse (A := withHead x A) h'
    refine ⟨fun i => B i.succ, ?_⟩
    funext i j
    have e := congrFun (congrFun hB i.succ) j.succ
    simpa only [mm, withHead, Fin.cases_succ, ident, Fin.succ_inj] using e
termination_by n - m
decreasing_by
  have := independent_le h'
  omega

theorem maximal_image {r : Nat} (A : Mat K n m) (F : Mat K m r) (hi : Independent (mm A F)) :
    ∃ (d : Nat) (C : Mat K m d), Independent (mm A C) ∧ ∀ x, ∃ y, mv (mm A C) y = mv A x := by
  by_cases hs : ∀ x, ∃ y, mv (mm A F) y = mv A x
  · exact ⟨r, F, hi, hs⟩
  · obtain ⟨x, hx⟩ := Classical.not_forall.mp hs
    have h : mm A (withHead x F) = withHead (mv A x) (mm A F) := by
      funext i j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [mm, withHead, Fin.cases_zero, mv]
      · simp only [mm, withHead, Fin.cases_succ]
    have hi' : Independent (mm A (withHead x F)) := h.symm ▸ extend hi hx
    exact maximal_image A (withHead x F) hi'
termination_by n - r
decreasing_by
  have := independent_le hi'
  omega

theorem rank_factorization (A : Mat K n m) :
    ∃ (r : Nat) (X : Mat K n r) (Y : Mat K r m) (C : Mat K m r),
      A = mm X Y ∧ Independent X ∧ mm Y C = ident := by
  let O : Mat K m 0 := fun _ _ => 0
  obtain ⟨r, C, hX, hs⟩ := maximal_image A O (fun _ _ i => Fin.elim0 i)
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hs
  let X := mm A C
  let Y : Mat K r m := fun i j => f (fun k => ident k j) i
  have h : mm X Y = A := by
    funext i j
    exact (congrFun (hf (fun k => ident k j)) i).trans (fsum_ident_right (A i) j)
  refine ⟨r, X, Y, C, h.symm, hX, hX.cancel ?_⟩
  change mm X (mm Y C) = mm X ident
  rw [← mm_assoc, h, mm_ident]

def transpose (A : Mat K n m) : Mat K m n := fun i j => A j i

theorem transpose_mm (A : Mat K n m) (B : Mat K m p) :
    transpose (mm A B) = mm (transpose B) (transpose A) := by
  funext i j
  simp only [transpose, mm, mul_comm (A j _)]

theorem transpose_ident : transpose (ident : Mat K n n) = ident := by
  funext i j
  exact ident_symm j i

omit [Field K] in
theorem transpose_transpose (A : Mat K n m) : transpose (transpose A) = A := rfl

theorem transpose_right_inverse {A : Mat K n m} (hi : Independent (transpose A)) :
    ∃ B : Mat K m n, mm A B = ident := by
  obtain ⟨C, hC⟩ := hi.left_inverse
  exact ⟨transpose C, by rw [← transpose_transpose A, ← transpose_mm, hC, transpose_ident]⟩

end BilinearRankAndCoxeter.Tensor.LA

/- End Rank -/

/-! ## Square -/

/-! # The endomorphism ring in coordinates -/

namespace BilinearRankAndCoxeter.Tensor.LA

open Lean.Grind
open Semiring CommSemiring Ring

structure Sq (K : Type) (n : Nat) where
  val : Mat K n n

namespace Sq
attribute [local instance] Ring.intCast Semiring.natCast
variable {K : Type} [Field K] {n : Nat}

omit [Field K] in
theorem ext {a b : Sq K n} (h : ∀ i j, a.val i j = b.val i j) : a = b := by
  cases a
  cases b
  exact congrArg Sq.mk (funext fun i => funext (h i))

instance : Add (Sq K n) := ⟨fun a b => ⟨fun i j => a.val i j + b.val i j⟩⟩
instance : Mul (Sq K n) := ⟨fun a b => ⟨mm a.val b.val⟩⟩
instance : Neg (Sq K n) := ⟨fun a => ⟨fun i j => -a.val i j⟩⟩
instance : Sub (Sq K n) := ⟨fun a b => a + -b⟩

def scalar (x : K) : Sq K n := ⟨fun i j => x * ident i j⟩

instance (r : Nat) : OfNat (Sq K n) r := ⟨scalar (OfNat.ofNat r)⟩
instance : NatCast (Sq K n) := ⟨fun r => scalar (OfNat.ofNat r)⟩
instance : IntCast (Sq K n) := ⟨fun r => scalar (Int.cast r)⟩
instance : SMul Nat (Sq K n) := ⟨fun r a => OfNat.ofNat r * a⟩
instance : SMul Int (Sq K n) := ⟨fun r a => ⟨fun i j => Int.cast r * a.val i j⟩⟩

def power (a : Sq K n) : Nat → Sq K n
  | 0 => 1
  | k+1 => power a k * a

instance : HPow (Sq K n) Nat (Sq K n) := ⟨power⟩

theorem val_add (a b : Sq K n) : (a+b).val = fun i j => a.val i j + b.val i j := rfl
theorem val_mul (a b : Sq K n) : (a*b).val = mm a.val b.val := rfl
theorem val_neg (a : Sq K n) : (-a).val = fun i j => -a.val i j := rfl
theorem val_ofNat (r : Nat) : (OfNat.ofNat r : Sq K n).val =
    fun i j => OfNat.ofNat r * ident i j := rfl
theorem val_zero : (0 : Sq K n).val = fun _ _ => 0 := by
  funext i j
  exact zero_mul _
theorem val_one : (1 : Sq K n).val = ident := by
  funext i j
  exact one_mul _

theorem val_scalar_mul (x : K) (a : Sq K n) :
    (scalar x * a).val = fun i j => x * a.val i j := by
  funext i j
  change fsum (fun k => x * ident i k * a.val k j) = _
  simp only [mul_assoc, fsum_mul_left, fsum_ident]

instance : Semiring (Sq K n) where
  add_zero := by intro a; apply ext; simp only [val_add, val_zero, add_zero, implies_true]
  add_comm := by intro a b; apply ext; intro i j; exact add_comm _ _
  add_assoc := by intro a b c; apply ext; intro i j; exact add_assoc _ _ _
  mul_assoc := by intro a b c; exact congrArg Sq.mk (mm_assoc a.val b.val c.val)
  mul_one := by intro a; apply ext; simp only [val_mul, val_one, mm_ident, implies_true]
  one_mul := by intro a; apply ext; simp only [val_mul, val_one, ident_mm, implies_true]
  left_distrib := by
    intro a b c; apply ext; intro i j
    simp only [val_mul, val_add, mm, left_distrib, fsum_add]
  right_distrib := by
    intro a b c; apply ext; intro i j
    simp only [val_mul, val_add, mm, right_distrib, fsum_add]
  zero_mul := by
    intro a; apply ext; intro i j
    simp only [val_mul, val_zero, mm, zero_mul, fsum_zero]
  mul_zero := by
    intro a; apply ext; intro i j
    simp only [val_mul, val_zero, mm, mul_zero, fsum_zero]
  pow_zero := by intro a; rfl
  pow_succ := by intro a r; rfl
  ofNat_succ := by
    intro r; apply ext; intro i j
    simp only [val_add, val_ofNat, Semiring.ofNat_succ r, right_distrib, val_one, one_mul]

instance : Ring (Sq K n) where
  neg_add_cancel := by
    intro a; apply ext; intro i j
    simp only [val_add, val_neg, neg_add_cancel, val_zero]
  sub_eq_add_neg := by intro a b; rfl
  neg_zsmul := by
    intro z a; apply ext; intro i j
    change Int.cast (-z) * a.val i j = -(Int.cast z * a.val i j)
    rw [Ring.intCast_neg, neg_mul]
  zsmul_natCast_eq_nsmul := by
    intro r a; apply ext; intro i j
    change Int.cast (r : Int) * a.val i j = (scalar (OfNat.ofNat r) * a).val i j
    rw [Ring.intCast_natCast, ← ofNat_eq_natCast, val_scalar_mul]
  intCast_ofNat := by
    intro r
    exact congrArg scalar (Ring.intCast_ofNat r)
  intCast_neg := by
    intro r; apply ext; intro i j
    change Int.cast (-r) * ident i j = -(Int.cast r * ident i j : K)
    rw [Ring.intCast_neg, neg_mul]

end Sq
end BilinearRankAndCoxeter.Tensor.LA

/- End Square -/

/-! ## Clifford -/

/-!
# The three-slice exterior flattening

The block arithmetic is valid in a noncommutative ring, so it applies
directly to endomorphisms satisfying the two Clifford relations.
-/

namespace BilinearRankAndCoxeter.Tensor.Lower

open Lean.Grind

structure Blocks (S : Type u) where
  xx : S
  xy : S
  xz : S
  yx : S
  yy : S
  yz : S
  zx : S
  zy : S
  zz : S

section
variable {S : Type u} [Ring S]

def blockMul (X Y : Blocks S) : Blocks S :=
  ⟨X.xx*Y.xx + X.xy*Y.yx + X.xz*Y.zx,
   X.xx*Y.xy + X.xy*Y.yy + X.xz*Y.zy,
   X.xx*Y.xz + X.xy*Y.yz + X.xz*Y.zz,
   X.yx*Y.xx + X.yy*Y.yx + X.yz*Y.zx,
   X.yx*Y.xy + X.yy*Y.yy + X.yz*Y.zy,
   X.yx*Y.xz + X.yy*Y.yz + X.yz*Y.zz,
   X.zx*Y.xx + X.zy*Y.yx + X.zz*Y.zx,
   X.zx*Y.xy + X.zy*Y.yy + X.zz*Y.zy,
   X.zx*Y.xz + X.zy*Y.yz + X.zz*Y.zz⟩

def blockDiag (x : S) : Blocks S := ⟨x,0,0,0,x,0,0,0,x⟩

def blockTrace (M : Blocks S) := M.xx + M.yy + M.zz

def koszul (A B C : S) : Blocks S := ⟨0,C,-B,-C,0,A,B,-A,0⟩

def inverseBlocks (B C : S) : Blocks S := ⟨B*C,C,-B,-C,B*C,-1,B,1,B*C⟩

/-- RK = KR = 2I, with no division. -/
theorem clifford_inverse (B C : S) (bb : B * B = -1) (cc : C * C = -1)
    (cb : C * B = -(B * C)) :
    blockMul (inverseBlocks B C) (koszul 1 B C) = blockDiag (1 + 1) ∧
    blockMul (koszul 1 B C) (inverseBlocks B C) = blockDiag (1 + 1) := by
  have cbc : C * (B * C) = B := by
    rw [← Semiring.mul_assoc, cb, Ring.neg_mul, Semiring.mul_assoc, cc,
      Ring.mul_neg, Semiring.mul_one, AddCommGroup.neg_neg]
  have bbc : B * (B * C) = -C := by
    rw [← Semiring.mul_assoc, bb, Ring.neg_mul, Semiring.one_mul]
  constructor <;>
    simp only [blockMul, inverseBlocks, koszul, blockDiag,
      Semiring.zero_mul, Semiring.mul_zero, Semiring.one_mul, Semiring.mul_one,
      Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg, AddCommGroup.neg_zero,
      Semiring.mul_assoc, cbc, bbc, bb, cc, cb, Semiring.add_zero,
      AddCommMonoid.zero_add, AddCommGroup.neg_add_cancel, AddCommGroup.add_neg_cancel]

/-- Coefficients of a summand under the trace.  This equality even holds
before applying the scalar trace to each diagonal block. -/
theorem clifford_trace (B C X Y Z : S) :
    blockTrace (blockMul (inverseBlocks B C) (koszul X Y Z)) =
    (X + (-B) * Y + (-C) * Z) + (X + (-B) * Y + (-C) * Z) := by
  simp only [blockTrace, blockMul, inverseBlocks, koszul, Semiring.mul_zero,
    Semiring.one_mul, Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg,
    Semiring.add_zero, Semiring.add_assoc,
    Semiring.add_comm, AddCommMonoid.add_left_comm]


/-- A,U,V are the three slices.  The lowercase letters are their adjoints.
These hypotheses are the two inverse and cross identities in an
orthonormal triple. -/
theorem normalize_triple (A U V a u v : S)
    (Aa : A * a = 1) (uU : u * U = 1) (vV : v * V = 1)
    (uA : u * A = -(a * U)) (vA : v * A = -(a * V))
    (vU : v * U = -(u * V)) :
    let B := a * U
    let C := a * V
    (-(B) * a = u ∧ -(C) * a = v) ∧
    (B * B = -1 ∧ C * C = -1 ∧ C * B = -(B * C)) := by
  have ub : -(a * U) * a = u := by
    rw [← uA, Semiring.mul_assoc, Aa, Semiring.mul_one]
  have vc : -(a * V) * a = v := by
    rw [← vA, Semiring.mul_assoc, Aa, Semiring.mul_one]
  refine ⟨⟨ub, vc⟩, ?_, ?_, ?_⟩
  · rw [← ub] at uU
    rw [Semiring.mul_assoc, Ring.neg_mul] at uU
    rw [← uU, AddCommGroup.neg_neg]
  · rw [← vc] at vV
    rw [Semiring.mul_assoc, Ring.neg_mul] at vV
    rw [← vV, AddCommGroup.neg_neg]
  · rw [← ub, ← vc, Semiring.mul_assoc, Semiring.mul_assoc (-(a * U)),
      Ring.neg_mul, Ring.neg_mul, AddCommGroup.neg_neg] at vU
    rw [← vU, AddCommGroup.neg_neg]

end
end BilinearRankAndCoxeter.Tensor.Lower

/- End Clifford -/

/-! ## Trace -/

/-!
# Four-dimensional trace obstruction

All equations are denominator-cleared.  For normal eᵢ + eⱼ the squared
length is two.  The argument works over any characteristic-zero field,
including when the chosen orthonormal frame is complex.
-/

namespace BilinearRankAndCoxeter.Tensor.Lower
open Lean.Grind

section
variable {K : Type u} [Field K]

/-- Trace of the four-dimensional matrix. -/
def tr4 (D : Fin 4 → Fin 4 → K) : K :=
  D 0 0 + D 1 1 + D 2 2 + D 3 3

/-- tr((I − uuᵀ/(uᵀu)) D) = 2 for the four unit and six pair normals. -/
def PlaneEquations (D : Fin 4 → Fin 4 → K) : Prop :=
  (∀ i, tr4 D = 2 + D i i) ∧
  ∀ i j, i < j →
    tr4 D + tr4 D = (2 + 2) + ((D i i + D i j) + (D j i + D j j))

theorem cancel_sum {a b c : K} (h : a + b = a + c) : b = c := by
  have t := congrArg (fun x => -a + x) h
  simpa only [← Semiring.add_assoc, AddCommGroup.neg_add_cancel,
    AddCommMonoid.zero_add] using t

theorem shuffle_sum (a b c d : K) : a + b + (c + d) = a + c + (b + d) := by
  rw [Semiring.add_assoc, AddCommMonoid.add_left_comm b c, ← Semiring.add_assoc]

/-- Exact elimination.  For the symmetric part H of D this gives 3Hᵢᵢ=2
and all off-diagonal entries zero. -/
theorem eliminate_planes {D : Fin 4 → Fin 4 → K} (h : PlaneEquations D) :
    (∀ i, D i i + D i i + D i i = 2) ∧
    (∀ i j, i < j → D i j + D j i = 0) := by
  have diag (i j : Fin 4) : D i i = D j j :=
    cancel_sum ((h.1 i).symm.trans (h.1 j))
  constructor
  · intro i
    have t := h.1 i
    unfold tr4 at t
    rw [diag 0 i, diag 1 i, diag 2 i, diag 3 i] at t
    rw [Semiring.add_comm _ (D i i), Semiring.add_comm (2:K)] at t
    exact cancel_sum t
  · intro i j hij
    have t := h.2 i j hij
    have t' : tr4 D + tr4 D = (2 + D i i) + (2 + D j j) :=
      congr (congrArg (fun x : K => fun y => x + y) (h.1 i)) (h.1 j)
    rw [shuffle_sum] at t'
    have u := cancel_sum (t'.symm.trans t)
    rw [Semiring.add_assoc, ← Semiring.add_assoc (D i j),
      Semiring.add_comm (D i j + D j i)] at u
    have v := cancel_sum ((Semiring.add_zero (D j j)).trans (cancel_sum u))
    exact v.symm

/-- A simple summand would supply the same two forms in every plane. -/
def TenPlanes (a f : Fin 4 → K) : Prop :=
  PlaneEquations (fun i j => a i * f j)

variable [IsCharP K 0]

theorem two_ne_zero : (2 : K) ≠ 0 := by
  intro h
  exact (by decide : ¬ 2 % 0 = 0) ((IsCharP.ofNat_eq_zero_iff 0 2).mp h)

theorem neg_fixed_zero {x : K} (h : x = -x) : x = 0 := by
  have w : (2 : K) * x = 0 := by
    have one : (2 : K) = 1 + 1 := Semiring.ofNat_add 1 1
    rw [one, Semiring.right_distrib, Semiring.one_mul]
    exact (congrArg (fun y => x + y) h).trans (AddCommGroup.add_neg_cancel x)
  exact (Field.of_mul_eq_zero w).resolve_left two_ne_zero

/-- A 3×3 obstruction already suffices. A rank-one matrix has equal
diagonal and cyclic triple products. The skew conditions give opposite
signs for the two cycles, whereas the diagonal product is nonzero. -/
theorem no_ten_planes (a f : Fin 4 → K) : ¬ TenPlanes a f := by
  intro h
  obtain ⟨diags, off⟩ := eliminate_planes h
  have nz (i : Fin 4) : a i * f i ≠ 0 := by
    intro z
    have t := diags i
    rw [z, Semiring.add_zero, Semiring.add_zero] at t
    exact two_ne_zero t.symm
  have swap (i j : Fin 4) (ij : i < j) : a i * f j = -(a j * f i) := by
    apply cancel_sum (a := a j * f i)
    rw [Semiring.add_comm (a j * f i) (a i * f j), off i j ij,
      AddCommGroup.add_neg_cancel]
  let p := (a 0 * f 0) * (a 1 * f 1) * (a 2 * f 2)
  have cycle : (a 0 * f 1) * (a 1 * f 2) * (a 2 * f 0) = p := by
    simp only [p, Semiring.mul_assoc, CommSemiring.mul_comm, CommSemiring.mul_left_comm]
  have rev : (a 1 * f 0) * (a 2 * f 1) * (a 0 * f 2) = p := by
    simp only [p, Semiring.mul_assoc, CommSemiring.mul_comm, CommSemiring.mul_left_comm]
  have hp : p = -p := by
    have s : a 2 * f 0 = -(a 0 * f 2) := by
      rw [swap 0 2 (by decide), AddCommGroup.neg_neg]
    calc
      p = _ := cycle.symm
      _ = -p := by
        rw [swap 0 1 (by decide), swap 1 2 (by decide), s,
          Ring.neg_mul, Ring.mul_neg (a 1 * f 0), AddCommGroup.neg_neg, Ring.mul_neg, rev]
  have p0 := neg_fixed_zero hp
  exact (Field.of_mul_eq_zero ((Field.of_mul_eq_zero p0).resolve_right (nz 2))).elim
    (nz 0) (nz 1)

end
end BilinearRankAndCoxeter.Tensor.Lower

/- End Trace -/

/-! ## Pivots -/

/-!
# Symmetric principal pivots for substitution

Work in the coordinates of a basis extracted from the first forms. The
Gram form is the dual norm in those coordinates. The orthogonal projection
criterion below avoids determinants: for every coordinate vector we can
subtract a vector supported on the selected indices to clear its pairings
with those indices. We prove both restrictions nondegenerate.
-/

namespace BilinearRankAndCoxeter.Tensor.Pivot
open Lean.Grind

variable {K : Type u} [Field K] {n : Nat}

abbrev V (K : Type u) (n : Nat) := Fin n → K

def axis (i : Fin n) : V K n := fun j => if i = j then 1 else 0

def clear (x : V K n) (c : K) (y : V K n) : V K n := fun j => x j - c * y j

/-- Symmetric bilinearity in elementary row-operation form and trivial radical. -/
structure Regular (B : V K n → V K n → K) : Prop where
  symm : ∀ x y, B x y = B y x
  row : ∀ x c y z, B (clear x c y) z = B x z - c * B y z
  radical : ∀ x, (∀ i, B x (axis i) = 0) → ∀ i, x i = 0

def Supported (s : List (Fin n)) (x : V K n) := ∀ i, i ∉ s → x i = 0

def Orth (B : V K n → V K n → K) (s : List (Fin n)) (x : V K n) :=
  ∀ i, i ∈ s → B x (axis i) = 0

def Projects (B : V K n → V K n → K) (s : List (Fin n)) :=
  ∀ x : V K n, ∃ y, Orth B s y ∧ ∀ i, i ∉ s → y i = x i

def Nondegenerate (B : V K n → V K n → K) (W : V K n → Prop) :=
  ∀ x, W x → (∀ y, W y → B x y = 0) → ∀ i, x i = 0

variable {B : V K n → V K n → K} {s : List (Fin n)}

theorem sub_zero (x : K) : x - 0 = x := by
  rw [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero]

theorem clear_same (x y : V K n) (c : K) (i : Fin n) (h : y i = 0) :
    clear x c y i = x i := by
  rw [clear, h, Semiring.mul_zero, sub_zero]

theorem clear_orth (reg : Regular B) (x y : V K n) (c : K) (z : V K n)
    (h : B y z = 0) : B (clear x c y) z = B x z := by
  rw [reg.row, h, Semiring.mul_zero, sub_zero]

theorem supported_orth (reg : Regular B) {x y : V K n}
    (hx : Supported s x) (hy : Orth B s y) : B x y = 0 := by
  induction s generalizing x with
  | nil =>
    have zero : x = clear x 1 x := by
      funext i
      rw [clear, Semiring.one_mul, AddCommGroup.sub_self]
      exact hx i (by simp)
    have w := reg.row x 1 x y
    rw [Semiring.one_mul, AddCommGroup.sub_self, ← zero] at w
    exact w
  | cons i t ih =>
    have sup : Supported t (clear x (x i) (axis i)) := by
      intro j hj
      by_cases h : i = j
      · subst j
        rw [clear, axis, ite_eq_left rfl, Semiring.mul_one, AddCommGroup.sub_self]
      · rw [clear_same _ _ _ _ (by simp [axis, h])]
        exact hx j (by simp [Ne.symm h, hj])
    have w := ih sup (fun j hj => hy j (List.mem_cons_of_mem i hj))
    rw [clear_orth reg _ _ _ _ ((reg.symm _ _).trans (hy i List.mem_cons_self))] at w
    exact w

/-- The orthogonal residual has the same pairing with every vector
orthogonal to the selected coordinates as the original vector. -/
theorem residual_pairing (reg : Regular B) {x y z : V K n}
    (res : ∀ i, i ∉ s → y i = x i) (hz : Orth B s z) : B y z = B x z := by
  have sup : Supported s (clear y 1 x) := by
    intro i hi
    rw [clear, res i hi, Semiring.one_mul, AddCommGroup.sub_self]
  have w := supported_orth reg sup hz
  rw [reg.row, Semiring.one_mul, Ring.sub_eq_add_neg] at w
  calc
    B y z = (B y z + -(B x z)) + B x z := by
      rw [Semiring.add_assoc, AddCommGroup.neg_add_cancel, Semiring.add_zero]
    _ = B x z := by rw [w, AddCommMonoid.zero_add]

theorem principal_regular (reg : Regular B) (p : Projects B s) :
    Nondegenerate B (Supported s) := by
  intro x hx rad
  have ox : Orth B s x := by
    intro i hi
    apply rad
    intro j hj
    exact ite_eq_right (by intro h; subst j; exact hj hi)
  apply reg.radical x
  intro i
  obtain ⟨y, hy, res⟩ := p (axis i)
  rw [reg.symm, ← residual_pairing reg res ox, reg.symm]
  exact supported_orth reg hx hy

theorem complement_regular (reg : Regular B) (p : Projects B s) :
    Nondegenerate B (Orth B s) := by
  intro x hx rad
  apply reg.radical x
  intro i
  obtain ⟨y, hy, res⟩ := p (axis i)
  rw [reg.symm, ← residual_pairing reg res hx, reg.symm]
  exact rad y hy

/-- Orthogonal elimination of a nonzero pivot. -/
def eliminate (B : V K n → V K n → K) (x y : V K n) (i : Fin n) :=
  clear x (B x (axis i) / B y (axis i)) y

theorem eliminate_axis (reg : Regular B) {i : Fin n} (x y : V K n)
    (h : B y (axis i) ≠ 0) : B (eliminate B x y i) (axis i) = 0 := by
  rw [eliminate, reg.row, Field.div_mul_cancel h, AddCommGroup.sub_self]

theorem eliminate_preserves (reg : Regular B) {i : Fin n} {x y : V K n}
    (hx : Orth B s x) (hy : Orth B s y) : Orth B s (eliminate B x y i) := by
  intro j hj
  rw [eliminate, clear_orth reg _ _ _ _ (hy j hj)]
  exact hx j hj

theorem residual_off {i j : Fin n} {y : V K n}
    (res : ∀ k, k ∉ s → y k = axis i k) (hj : j ∉ s) (hne : j ≠ i) : y j = 0 := by
  rw [res j hj, axis, ite_eq_right (Ne.symm hne)]

theorem pivot_one (reg : Regular B) (p : Projects B s) {i : Fin n}
    {y : V K n} (hy : Orth B s y) (res : ∀ k, k ∉ s → y k = axis i k)
    (h : B y (axis i) ≠ 0) : Projects B (i :: s) := by
  intro x
  obtain ⟨z, hz, r⟩ := p x
  refine ⟨eliminate B z y i, ?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact eliminate_axis reg z y h
    · exact eliminate_preserves reg hz hy j hj
  · intro j hj
    simp only [List.mem_cons, _root_.not_or] at hj
    rw [eliminate, clear_same _ _ _ _ (residual_off res hj.2 hj.1), r j hj.2]

/-- For a zero diagonal pivot, pair the index with a nonzero off-diagonal
entry. Clearing with the second residual first then the first residual
implements the inverse of the two-by-two Schur pivot. -/
theorem pivot_two (reg : Regular B) (p : Projects B s) {i j : Fin n}
    {u v : V K n} (hu : Orth B s u) (hv : Orth B s v)
    (ru : ∀ k, k ∉ s → u k = axis i k) (rv : ∀ k, k ∉ s → v k = axis j k)
    (zero : B u (axis i) = 0) (cross : B u (axis j) ≠ 0) :
    Projects B (i :: j :: s) := by
  have rev : B v (axis i) ≠ 0 := by
    rw [reg.symm, ← residual_pairing reg ru hv, reg.symm,
      residual_pairing reg rv hu, reg.symm]
    exact cross
  intro x
  obtain ⟨z, hz, r⟩ := p x
  refine ⟨eliminate B (eliminate B z v i) u j, ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons] at hk
    rcases hk with rfl | rfl | hk
    · rw [eliminate, clear_orth reg _ _ _ _ zero]
      exact eliminate_axis reg z v rev
    · exact eliminate_axis reg _ u cross
    · exact eliminate_preserves reg (eliminate_preserves reg hz hv) hu k hk
  · intro k hk
    simp only [List.mem_cons, _root_.not_or] at hk
    rw [eliminate, clear_same _ _ _ _ (residual_off ru hk.2.2 hk.1),
      eliminate, clear_same _ _ _ _ (residual_off rv hk.2.2 hk.2.1), r k hk.2.2]

theorem step (reg : Regular B) (p : Projects B s) (nd : s.Nodup) (lt : s.length < n) :
    ∃ t : List (Fin n), Projects B t ∧ t.Nodup ∧
      (t.length = s.length + 1 ∨ t.length = s.length + 2) := by
  have missing : ∃ i, i ∉ s := by
    apply Classical.byContradiction
    intro all
    have sub : List.finRange n ⊆ s := by
      intro i _
      exact Classical.byContradiction fun hi => all ⟨i, hi⟩
    have count := (List.nodup_finRange n).length_le_of_subset sub
    rw [List.length_finRange] at count
    omega
  obtain ⟨i, hi⟩ := missing
  obtain ⟨u, hu, ru⟩ := p (axis i)
  by_cases z : B u (axis i) = 0
  · have nz : ¬∀ j, B u (axis j) = 0 := by
      intro all
      have eq := reg.radical u all i
      rw [ru i hi, axis, ite_eq_left rfl] at eq
      exact Field.zero_ne_one eq.symm
    obtain ⟨j, cross⟩ := Classical.not_forall.mp nz
    have hj : j ∉ s := fun h => cross (hu j h)
    have ne : i ≠ j := by
      intro e
      subst j
      exact cross z
    obtain ⟨v, hv, rv⟩ := p (axis j)
    refine ⟨i :: j :: s, pivot_two reg p hu hv ru rv z cross, ?_, Or.inr rfl⟩
    simp [ne, hi, hj, nd]
  · exact ⟨i :: s, pivot_one reg p hu ru z, List.nodup_cons.mpr ⟨hi, nd⟩, Or.inl rfl⟩

/-- Starting with any valid selection of size at most k, extend by
principal pivots until the size first reaches k or k+1. -/
theorem iterate {s : List (Fin n)} (reg : Regular B) {k : Nat} (hk : k ≤ n) (p : Projects B s)
    (nd : s.Nodup) (hs : s.length ≤ k + 1) :
    ∃ t : List (Fin n), Projects B t ∧ t.Nodup ∧
      (t.length = k ∨ t.length = k + 1) := by
  by_cases lt : s.length < k
  · obtain ⟨t, pt, nt, sz⟩ := step reg p nd (Nat.lt_of_lt_of_le lt hk)
    exact iterate reg hk pt nt (by omega)
  · exact ⟨s, p, nd, by omega⟩
termination_by k - s.length
decreasing_by omega

theorem principal_stops (reg : Regular B) {k : Nat} (hk : k ≤ n) :
    ∃ s : List (Fin n), s.Nodup ∧ (s.length = k ∨ s.length = k + 1) ∧
      Projects B s ∧ Nondegenerate B (Supported s) ∧ Nondegenerate B (Orth B s) := by
  have p : Projects B [] := fun x => ⟨x, by simp [Orth], fun _ _ => rfl⟩
  obtain ⟨s, ps, nd, len⟩ := iterate reg hk p (by simp) (by simp)
  exact ⟨s, nd, len, ps, principal_regular reg ps, complement_regular reg ps⟩

/-- Four or five basis forms can be annihilated while preserving a
nondegenerate restriction. -/
theorem split_stops {G : V K 8 → V K 8 → K} (reg : Regular G) :
    ∃ s : List (Fin 8), s.Nodup ∧ (s.length = 4 ∨ s.length = 5) ∧
      Projects G s ∧ Nondegenerate G (Supported s) ∧ Nondegenerate G (Orth G s) :=
  principal_stops reg (k := 4) (by decide)


/-- The unselected coordinates parametrize the annihilator bijectively:
existence is Projects; this is injectivity. -/
theorem residual_unique (reg : Regular B) (p : Projects B s) {x y : V K n}
    (ox : Orth B s x) (oy : Orth B s y) (he : ∀ i, i ∉ s → x i = y i) :
    x = y := by
  have hs : Supported s (clear x 1 y) := by
    intro i hi
    rw [clear, he i hi, Semiring.one_mul, AddCommGroup.sub_self]
  have ho : Orth B s (clear x 1 y) := by
    intro i hi
    rw [clear_orth reg _ _ _ _ (oy i hi), ox i hi]
  funext i
  have hz := principal_regular reg p _ hs
    (fun z hz => (reg.symm _ _).trans (supported_orth reg hz ho)) i
  rw [clear, Semiring.one_mul, AddCommGroup.sub_eq_zero_iff] at hz
  exact hz

def outside (s : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun i => !decide (i ∈ s))

theorem outside_mem (i : Fin n) : i ∈ outside s ↔ i ∉ s := by
  simp [outside, List.mem_finRange]

theorem outside_length (nd : s.Nodup) : s.length + (outside s).length = n := by
  let t := (List.finRange n).filter (fun i => decide (i ∈ s))
  have nt : t.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have e : s.length = t.length := by
    apply Nat.le_antisymm
    · apply nd.length_le_of_subset
      intro i hi
      simp [t, List.mem_finRange, hi]
    · apply nt.length_le_of_subset
      intro i hi
      simpa only [t, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using hi
  have h := (List.filter_append_perm (fun i => decide (i ∈ s)) (List.finRange n)).length_eq
  rw [List.length_append, List.length_finRange] at h
  rw [e]
  exact h

end BilinearRankAndCoxeter.Tensor.Pivot

/- End Pivots -/

/-! ## Gram -/

/-! # Specialization of the pivot lemma to a nonsingular symmetric matrix -/

namespace BilinearRankAndCoxeter.Tensor.Pivot
open Lean.Grind Semiring CommSemiring Ring
open BilinearRankAndCoxeter.Tensor.LA

variable {K : Type} [Field K] {n : Nat}

/-- Pairing (Gx)ᵀy in the chosen dual basis. -/
def gram (G : Mat K n n) (x y : V K n) := fsum fun i => y i * mv G x i

theorem gram_axis (G : Mat K n n) (x : V K n) (i : Fin n) :
    gram G x (axis i) = mv G x i := fsum_ident i (mv G x)

theorem gram_symm (G : Mat K n n) (sym : ∀ i j, G i j = G j i) (x y : V K n) :
    gram G x y = gram G y x := by
  simp only [gram, mv, ← fsum_mul_left]
  rw [fsum_comm (fun i j => y i * (G i j * x j))]
  apply congrArg fsum
  funext j
  apply congrArg fsum
  funext i
  rw [sym i j]
  simp only [mul_comm, mul_left_comm]

theorem gram_clear (G : Mat K n n) (x : V K n) (c : K) (y z : V K n) :
    gram G (clear x c y) z = gram G x z - c * gram G y z := by
  have row (a b d : K) : a * (b - c * d) = a * b - c * (a * d) := by
    rw [sub_eq_add_neg, left_distrib, mul_neg, mul_left_comm a c, sub_eq_add_neg]
  simp only [gram, mv, clear, row, fsum_sub, fsum_mul_left]

theorem gram_regular (G : Mat K n n) (sym : ∀ i j, G i j = G j i)
    (inv : Independent G) : Regular (gram G) where
  symm := gram_symm G sym
  row := gram_clear G
  radical x h := inv x (fun i => (gram_axis G x i).symm.trans (h i))

/-- A nonsingular symmetric eight-by-eight Gram matrix has a principal
four- or five-coordinate block and a complementary nondegenerate
annihilator parametrized by the remaining four or three coordinates. -/
theorem gram_stops (G : Mat K 8 8) (sym : ∀ i j, G i j = G j i) (inv : Independent G) :
    ∃ s : List (Fin 8), s.Nodup ∧
      ((s.length = 4 ∧ (outside s).length = 4) ∨
       (s.length = 5 ∧ (outside s).length = 3)) ∧
      Projects (gram G) s ∧ Nondegenerate (gram G) (Supported s) ∧
      Nondegenerate (gram G) (Orth (gram G) s) := by
  obtain ⟨s, nd, len, p, pr, co⟩ := split_stops (gram_regular G sym inv)
  have count := outside_length nd
  exact ⟨s, nd, by omega, p, pr, co⟩

end BilinearRankAndCoxeter.Tensor.Pivot

/- End Gram -/

/-! ## Ortho -/

/-!
## Frames in a nondegenerate restriction

Fewer than n equations leave a nonzero solution. Each new unit vector
supplies one more equation. Projection preserves nondegeneracy.
-/
namespace BilinearRankAndCoxeter.Tensor.Pivot
open BilinearRankAndCoxeter.Tensor.LA Lean.Grind Semiring Ring CommSemiring Field
open AddCommGroup (sub_self)
open AddCommMonoid (zero_add)

variable {K : Type} [Field K] {n d : Nat} {G : Mat K n n}

def annihilator (B : V K n → V K n → K) (l : List (V K n)) (x : V K n) :=
  ∀ y ∈ l, B x y = 0

theorem has_vector {l : List (V K n)} (reg : Regular (gram G)) (hl : l.length < n) :
    ∃ x, annihilator (gram G) l x ∧ ∃ i, x i ≠ 0 := by
  let A : Mat K l.length n := fun i => mv G l[i]
  apply Classical.byContradiction
  intro h
  have hi : Independent A := by
    intro x hx j
    apply Classical.byContradiction
    intro hj
    refine h ⟨x, ?_, j, hj⟩
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
    rw [reg.symm, gram]
    have hh := hx ⟨i,hi⟩
    simp only [A, mv, mul_comm (x _)] at hh ⊢
    exact hh
  exact Nat.not_le_of_lt hl (independent_le hi)

theorem scale_pair (G : Mat K n n) (x y : V K n) (c : K) :
    gram G (fun i => c * x i) y = c * gram G x y := by
  simp only [gram, mv_scale, mul_left_comm _ c, fsum_mul_left]

theorem extend_regular (reg : Regular (gram G)) {l : List (V K n)}
    (nd : Nondegenerate (gram G) (annihilator (gram G) l))
    {v : V K n} (hv : annihilator (gram G) l v) (h : gram G v v = 1) :
    Nondegenerate (gram G) (annihilator (gram G) (v :: l)) := by
  intro x hx rad
  apply nd x (fun y hy => hx y (List.mem_cons_of_mem _ hy))
  intro y hy
  have hz : annihilator (gram G) (v :: l) (clear y (gram G y v) v) := by
    intro z hz
    cases List.mem_cons.mp hz with
    | inl he => rw [he, reg.row, h, mul_one, sub_self]
    | inr hm => rw [clear_orth reg _ _ _ _ (hv z hm), hy z hm]
  have hh := rad _ hz
  rw [reg.symm, clear_orth reg _ _ _ _
    ((reg.symm v x).trans (hx v List.mem_cons_self)), reg.symm] at hh
  exact hh

variable [IsCharP K 0]

theorem has_unit (sq : ∀ a : K, ∃ b, b*b = a) {l : List (V K n)}
    (reg : Regular (gram G)) (nd : Nondegenerate (gram G) (annihilator (gram G) l))
    (hl : l.length < n) :
    ∃ v, annihilator (gram G) l v ∧ gram G v v = 1 := by
  have ex : ∃ x, annihilator (gram G) l x ∧ gram G x x ≠ 0 := by
    apply Classical.byContradiction
    intro he
    have zero (x) (hx : annihilator (gram G) l x) : gram G x x = 0 :=
      Classical.byContradiction (fun h => he ⟨x,hx,h⟩)
    obtain ⟨x,hx,i,hi⟩ := has_vector reg hl
    apply hi
    apply nd x hx _ i
    intro y hy
    have hc : annihilator (gram G) l (clear x 1 y) := by
      intro z hz
      rw [clear_orth reg _ _ _ _ (hy z hz),hx z hz]
    have ht := zero _ hc
    rw [reg.row, reg.symm x, reg.row, reg.symm y (clear _ _ _), reg.row,
        zero _ hx, zero _ hy, reg.symm y x, one_mul, one_mul, one_mul, sub_zero,
        AddCommGroup.sub_eq_zero_iff, sub_eq_add_neg, zero_add] at ht
    exact Lower.neg_fixed_zero ht.symm
  obtain ⟨x,hx,hq⟩ := ex
  obtain ⟨b,hb⟩ := sq (gram G x x)⁻¹
  refine ⟨fun i => b * x i, ?_, ?_⟩
  · intro z hz
    rw [scale_pair, hx z hz, mul_zero]
  · rw [scale_pair, reg.symm, scale_pair, ← mul_assoc, hb, inv_mul_cancel hq]

theorem units (sq : ∀ a : K, ∃ b, b*b = a)
    (reg : Regular (gram G)) {l : List (V K n)}
    (nd : Nondegenerate (gram G) (annihilator (gram G) l))
    (hd : l.length + d ≤ n) :
    ∃ w : Fin d → V K n, (∀ i, annihilator (gram G) l (w i)) ∧
      ∀ i j, gram G (w i) (w j) = ident i j := by
  induction d generalizing l with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨v,hv,h⟩ := has_unit sq reg nd (by omega)
    obtain ⟨u,hu,e⟩ := ih (extend_regular reg nd hv h) (by simp; omega)
    refine ⟨Fin.cases v u, ?_, ?_⟩
    · exact Fin.cases hv (fun i y hy => hu i y (List.mem_cons_of_mem _ hy))
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · simpa [ident] using h
      · rename_i j
        simpa [ident, Ne.symm (Fin.succ_ne_zero j)] using
          ((reg.symm v (u j)).trans (hu j v List.mem_cons_self))
      · rename_i i
        simpa [ident, Fin.succ_ne_zero] using hu i v List.mem_cons_self
      · rename_i i j
        simpa [ident] using e i j

theorem orthonormal {s : List (Fin n)} (sq : ∀ a : K, ∃ b, b*b = a)
    (reg : Regular (gram G)) (p : Projects (gram G) s) (hd : s.length + d ≤ n) :
    ∃ w : Fin d → V K n, (∀ i, Orth (gram G) s (w i)) ∧
      ∀ i j, gram G (w i) (w j) = ident i j := by
  have h : Orth (gram G) s = annihilator (gram G) (s.map axis) := by
    funext x
    simp [Orth, annihilator]
  rw [h]
  have nd := complement_regular reg p
  rw [h] at nd
  exact units sq reg nd (by simpa using hd)

end BilinearRankAndCoxeter.Tensor.Pivot

/- End Ortho -/

/-! ## Flatten -/

/-! # Conversion of three-by-three block arithmetic to ordinary matrix arithmetic -/

namespace BilinearRankAndCoxeter.Tensor.Lower

open Lean.Grind Semiring CommSemiring Ring
open BilinearRankAndCoxeter.Tensor.LA

variable {K : Type} [Field K] {n m : Nat}

abbrev three (n : Nat) := n+n+n
def ix (i : Fin n) := (i.castAdd n).castAdd n
def iy (i : Fin n) := (i.natAdd n).castAdd n
def iz (i : Fin n) := i.natAdd (n+n)

theorem three_cases {P : Fin (three n) → Prop}
    (x : ∀ i, P (ix i)) (y : ∀ i, P (iy i)) (z : ∀ i, P (iz i)) :
    ∀ i, P i :=
  Fin.addCases (motive := P)
    (Fin.addCases (motive := fun i => P (i.castAdd n)) x y) z

def flat (A : Blocks (Sq K n)) : Mat K (three n) (three n) :=
  concatRows (concatRows
    (concatCols (concatCols A.xx.val A.xy.val) A.xz.val)
    (concatCols (concatCols A.yx.val A.yy.val) A.yz.val))
    (concatCols (concatCols A.zx.val A.zy.val) A.zz.val)

theorem sum_three (f : Fin (three n) → K) :
    fsum f = fsum (fun i => f (ix i)) + fsum (fun i => f (iy i)) +
      fsum (fun i => f (iz i)) := by
  rw [fsum_split (n := n+n) (m := n), fsum_split (n := n) (m := n)]
  rfl

theorem flat_mul (A B : Blocks (Sq K n)) :
    mm (flat A) (flat B) = flat (blockMul A B) := by
  apply funext
  apply three_cases
  all_goals
    intro i
    apply funext
    apply three_cases
    all_goals
      intro j
      unfold mm
      rw [sum_three]
      simp only [flat, ix, iy, iz, concatRows, concatCols, Fin.addCases_left,
        Fin.addCases_right, blockMul, Sq.val_add, Sq.val_mul, mm]

theorem flat_trace (A : Blocks (Sq K n)) :
    trace (flat A) = trace (blockTrace A).val := by
  unfold trace
  rw [sum_three]
  simp only [flat, ix, iy, iz, concatRows, concatCols, Fin.addCases_left,
    Fin.addCases_right, blockTrace, Sq.val_add, fsum_add]

theorem flat_double :
    flat (blockDiag ((1 : Sq K n) + 1)) = fun i j => ident i j + ident i j := by
  have xx (i j : Fin n) : ix i = ix j ↔ i = j := by
    simp [ix, Fin.ext_iff]
  have yy (i j : Fin n) : iy i = iy j ↔ i = j := by
    simp [iy, Fin.ext_iff]
  have zz (i j : Fin n) : iz i = iz j ↔ i = j := by
    simp [iz, Fin.ext_iff]
  have xy (i j : Fin n) : ix i ≠ iy j := by simp [ix, iy, Fin.ext_iff]; omega
  have xz (i j : Fin n) : ix i ≠ iz j := by simp [ix, iz, Fin.ext_iff]; omega
  have yz (i j : Fin n) : iy i ≠ iz j := by simp [iy, iz, Fin.ext_iff]; omega
  apply funext
  apply three_cases
  all_goals
    intro i
    apply funext
    apply three_cases
    all_goals
      intro j
      simp only [ident, xx, yy, zz, xy, xz, yz, Ne.symm (xy j i), Ne.symm (xz j i),
        Ne.symm (yz j i), ite_false, add_zero]
      simp only [flat, blockDiag, ix, iy, iz, concatRows, concatCols, Fin.addCases_left,
        Fin.addCases_right, Sq.val_add, Sq.val_one, Sq.val_zero, ident]

def sumSq (X : Fin m → Sq K n) : Sq K n := ⟨fun i j => fsum fun s => (X s).val i j⟩

theorem flat_sum (X Y Z : Fin m → Sq K n) (i j : Fin (three n)) :
    flat (koszul (sumSq X) (sumSq Y) (sumSq Z)) i j =
      fsum (fun s => flat (koszul (X s) (Y s) (Z s)) i j) := by
  revert i j
  apply three_cases
  all_goals
    intro i
    apply three_cases
    all_goals
      intro j
      simp only [flat, ix, iy, iz, concatRows, concatCols, Fin.addCases_left,
        Fin.addCases_right, koszul, Sq.val_neg, Sq.val_zero, sumSq, fsum_zero, fsum_neg]

end BilinearRankAndCoxeter.Tensor.Lower

/- End Flatten -/

/-! ## Skew -/

/-! # Two rank-one pieces for a simple term of the exterior flattening -/

namespace BilinearRankAndCoxeter.Tensor.Lower
open Lean.Grind Semiring CommSemiring Ring Field
open BilinearRankAndCoxeter.Tensor.LA
open AddCommGroup (neg_zero neg_neg neg_add add_neg_cancel)
open AddCommMonoid (zero_add)

variable {K : Type} [Field K] {n : Nat}

def TwoPieces (M : Mat K n n) : Prop :=
  ∃ u v w z : Fin n → K, ∀ i j, M i j = u i * v j + w i * z j

def minor2 (a b c d : K) := a * d + -(b * c)

theorem minor_diag (a b : K) : minor2 a b a b = 0 := by
  rw [minor2, mul_comm b a, add_neg_cancel]

theorem minor_flip (a b c d : K) : minor2 a b c d = -minor2 c d a b := by
  simp only [minor2, neg_add, neg_neg, mul_comm, add_comm]

/-- The three minors of a two-column matrix realize any skew form in
dimension three, including when the chosen pivot is zero. -/
theorem skew_factors (a b c : K) :
    ∃ u v w p q r : K,
      minor2 u p v q = c ∧ minor2 u p w r = -b ∧ minor2 v q w r = a := by
  by_cases h : c = 0
  · refine ⟨-b, a, 0, 0, 0, 1, ?_⟩
    simp only [minor2, zero_mul, mul_zero, mul_one, neg_zero, add_zero, h, and_self]
  · refine ⟨c, 0, -a, 0, 1, -b/c, ?_⟩
    simp only [minor2, zero_mul, mul_one, one_mul, neg_zero, neg_neg, add_zero,
      zero_add, mul_comm c (_ / _), div_mul_cancel h, and_self]

def vector3 (u v w : K) (x : Fin n → K) : Fin (three n) → K :=
  Fin.addCases (motive := fun _ => K)
    (Fin.addCases (motive := fun _ => K) (fun i => u * x i) (fun i => v * x i))
    (fun i => w * x i)

def atom (x y : Fin n → K) (c : K) : Sq K n :=
  ⟨fun i j => c * (x i * y j)⟩

theorem piece_entry (u p v q x y : K) :
    u*x*(q*y) + -(p*x*(v*y)) = minor2 u p v q * (x*y) := by
  rw [minor2, right_distrib, neg_mul]
  simp only [mul_comm, mul_left_comm]

theorem koszul_two (x y : Fin n → K) (a b c : K) :
    TwoPieces (flat (koszul (atom x y a) (atom x y b) (atom x y c))) := by
  obtain ⟨u,v,w,p,q,r,uv,uw,vw⟩ := skew_factors a b c
  have vu : minor2 v q u p = -c := (minor_flip _ _ _ _).trans (congrArg Neg.neg uv)
  have wu : minor2 w r u p = b := by rw [minor_flip, uw, neg_neg]
  have wv : minor2 w r v q = -a := (minor_flip _ _ _ _).trans (congrArg Neg.neg vw)
  refine ⟨vector3 u v w x, vector3 p q r y, (fun i => -vector3 p q r x i), vector3 u v w y, ?_⟩
  apply three_cases
  all_goals
    intro i
    apply three_cases
    all_goals
      intro j
      simp only [flat, vector3, ix, iy, iz, concatRows, concatCols,
        Fin.addCases_left, Fin.addCases_right, koszul, Sq.val_zero, Sq.val_neg, atom,
        piece_entry, minor_diag, uv, uw, vw, vu, wu, wv, zero_mul, neg_mul]

theorem two_left {M : Mat K n n} (h : TwoPieces M) (A : Mat K n n) :
    TwoPieces (mm A M) := by
  obtain ⟨u,v,w,z,e⟩ := h
  refine ⟨mv A u, v, mv A w, z, ?_⟩
  intro i j
  simp only [mm, e, left_distrib, ← mul_assoc, fsum_add, fsum_mul_right, mv]

end BilinearRankAndCoxeter.Tensor.Lower

/- End Skew -/

/-! ## Triple -/

/-!
# Rank of a normalized three-slice tensor

Each simple tensor contributes at most two intermediate columns in the
exterior flattening. At equality the two corresponding diagonal pieces
are projectors of trace one, so the trace of every summand is forced.
-/

namespace BilinearRankAndCoxeter.Tensor.Lower
open Lean.Grind Semiring CommSemiring Ring Field
open BilinearRankAndCoxeter.Tensor.LA

variable {K : Type} [Field K] {n m : Nat}

theorem trace_sum (X Y : Sq K n) :
    trace (X + Y).val = trace X.val + trace Y.val := fsum_add _ _

theorem two_sum (W : Fin m → Mat K n n) (h : ∀ s, TwoPieces (W s))
    (hsum : ∀ i j, fsum (fun s => W s i j) = ident i j) :
    n ≤ m + m ∧ (n = m + m → ∀ s, trace (W s) = 2) := by
  unfold TwoPieces at h
  obtain ⟨u, hu⟩ := Classical.skolem.mp h
  obtain ⟨v, hv⟩ := Classical.skolem.mp hu
  obtain ⟨w, hw⟩ := Classical.skolem.mp hv
  obtain ⟨z, hz⟩ := Classical.skolem.mp hw
  let A := concatCols (fun i s => u s i) (fun i s => w s i)
  let D := concatRows v z
  have ad : mm A D = ident := by
    funext i j
    rw [← hsum, mm, fsum_split]
    simp only [A, D, concatCols, concatRows, Fin.addCases_left, Fin.addCases_right,
      hz, fsum_add]
  refine ⟨factor_identity_le ad, ?_⟩
  intro eq s
  subst n
  have e : W s = pairPiece A D (s.castAdd m) (s.natAdd m) := by
    funext i j
    simp only [pairPiece, piece, A, D, concatCols, concatRows,
      Fin.addCases_left, Fin.addCases_right, hz]
  rw [e, pair_trace ad]
  exact (Semiring.ofNat_add 1 1).symm

def half (M : Mat K n n) : Mat K n n := fun i j => (2 : K)⁻¹ * M i j

theorem half_mul (A B : Mat K n n) (i j : Fin n) :
    mm (half A) B i j = (2 : K)⁻¹ * mm A B i j := by
  simp only [half, mm, mul_assoc, fsum_mul_left]

variable [IsCharP K 0]

theorem halve (x : K) : (2 : K)⁻¹ * (x+x) = x := by
  have t : (2 : K) = 1 + 1 := ofNat_add 1 1
  have d : x + x = 2 * x := by rw [t, right_distrib, one_mul]
  rw [d, ← mul_assoc, inv_mul_cancel two_ne_zero, one_mul]

theorem normalize_sum (X Y Z : Fin m → Sq K n) (B C : Sq K n)
    (sx : sumSq X = 1) (sy : sumSq Y = B) (sz : sumSq Z = C)
    (bb : B * B = -1) (cc : C * C = -1) (cb : C * B = -(B*C))
    (i j : Fin (three n)) :
    fsum (fun s => mm (half (flat (inverseBlocks B C)))
      (flat (koszul (X s) (Y s) (Z s))) i j) = ident i j := by
  let H := half (flat (inverseBlocks B C))
  calc
    _ = mm H (flat (koszul (sumSq X) (sumSq Y) (sumSq Z))) i j := by
      simp only [mm, flat_sum, ← fsum_mul_left]
      exact fsum_comm (fun s k => H i k * flat (koszul (X s) (Y s) (Z s)) k j)
    _ = _ := by
      rw [sx, sy, sz, half_mul, flat_mul, (clifford_inverse B C bb cc cb).1,
        flat_double, halve]

theorem normalize_trace (B C X Y Z : Sq K n) :
    trace (mm (half (flat (inverseBlocks B C))) (flat (koszul X Y Z))) =
      trace (X + (-B) * Y + (-C) * Z).val := by
  have v (i : Fin (three n)) :=
    half_mul (flat (inverseBlocks B C)) (flat (koszul X Y Z)) i i
  calc
    _ = (2 : K)⁻¹ * trace (mm (flat (inverseBlocks B C)) (flat (koszul X Y Z))) := by
      simp only [trace, v, fsum_mul_left]
    _ = _ := by
      rw [flat_mul, flat_trace, clifford_trace, trace_sum, halve]

def SimpleTriple (X Y Z : Sq K n) : Prop :=
  ∃ (x y : Fin n → K) (a b c : K),
    X = atom x y a ∧ Y = atom x y b ∧ Z = atom x y c

/-- Rank bound and the saturation equations for every term. -/
theorem triple_price (X Y Z : Fin m → Sq K n) (B C : Sq K n)
    (simple : ∀ s, SimpleTriple (X s) (Y s) (Z s))
    (sx : sumSq X = 1) (sy : sumSq Y = B) (sz : sumSq Z = C)
    (bb : B * B = -1) (cc : C * C = -1) (cb : C * B = -(B*C)) :
    three n ≤ m + m ∧
    (three n = m + m → ∀ s, trace (X s + (-B) * Y s + (-C) * Z s).val = 2) := by
  let W := fun s => mm (half (flat (inverseBlocks B C)))
    (flat (koszul (X s) (Y s) (Z s)))
  have pieces (s) : TwoPieces (W s) := by
    obtain ⟨x,y,a,b,c,hx,hy,hz⟩ := simple s
    unfold W
    rw [hx, hy, hz]
    exact two_left (koszul_two x y a b c) _
  obtain ⟨price, sat⟩ := two_sum W pieces (normalize_sum X Y Z B C sx sy sz bb cc cb)
  exact ⟨price, fun e s => (normalize_trace B C (X s) (Y s) (Z s)).symm.trans (sat e s)⟩

end BilinearRankAndCoxeter.Tensor.Lower

/- End Triple -/

/-! ## Slices -/

/-!
# Slices from a rank decomposition

The three input coefficients of a summand vary with the chosen
directions. Its right form and output vector stay fixed. Normalize the
slices on the left, hence also normalizing each output vector.
-/

namespace BilinearRankAndCoxeter.Tensor.Lower

open Lean.Grind Semiring CommSemiring Ring
open BilinearRankAndCoxeter.Tensor.LA

variable {K : Type} [Field K] {n m : Nat}

/-- Sum of all terms on a first-slot direction with coordinates a. -/
def slice (x y : Fin m → Fin n → K) (a : Fin m → K) :=
  sumSq fun s => atom (x s) (y s) (a s)

/-- Value of the second linear form on the adjoint applied to the output. -/
def moment (D : Sq K n) (x y : Fin n → K) := trace (D * atom x y 1).val

theorem atom_left (L : Sq K n) (x y : Fin n → K) (a : K) :
    L * atom x y a = atom (mv L.val x) y a := by
  apply Sq.ext
  intro i j
  simp only [Sq.val_mul, mm, atom, mv, ← fsum_mul_right, ← fsum_mul_left]
  apply congrArg fsum
  funext k
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem trace_atom (L : Sq K n) (x y : Fin n → K) (a : K) :
    trace (L * atom x y a).val = a * moment L x y := by
  rw [moment, atom_left, atom_left]
  simp only [trace, atom, one_mul, fsum_mul_left]

theorem sum_left (L : Sq K n) (X : Fin m → Sq K n) :
    sumSq (fun s => L * X s) = L * sumSq X := by
  apply Sq.ext
  intro i j
  simp only [Sq.val_mul, mm, sumSq, ← fsum_mul_left]
  exact fsum_comm (fun s k => L.val i k * (X s).val k j)

variable [IsCharP K 0]

theorem slice_price (x y : Fin m → Fin n → K) (a b c : Fin m → K)
    (D E F : Sq K n)
    (aa : slice x y a * D = 1) (da : D * slice x y a = 1)
    (eb : E * slice x y b = 1) (fc : F * slice x y c = 1)
    (ea : E * slice x y a = -(D * slice x y b))
    (fa : F * slice x y a = -(D * slice x y c))
    (fb : F * slice x y b = -(E * slice x y c)) :
    three n ≤ m + m ∧
    (three n = m + m → ∀ s,
      a s * moment D (x s) (y s) + b s * moment E (x s) (y s) +
      c s * moment F (x s) (y s) = 2) := by
  obtain ⟨⟨de,df⟩,bb,cc,cb⟩ :=
    normalize_triple _ _ _ _ _ _ aa eb fc ea fa fb
  let terms := fun (d : Fin m → K) (s : Fin m) => D * atom (x s) (y s) (d s)
  have simple (s) : SimpleTriple (terms a s) (terms b s) (terms c s) :=
    ⟨mv D.val (x s), y s, a s, b s, c s,
      atom_left _ _ _ _, atom_left _ _ _ _, atom_left _ _ _ _⟩
  have sums (d) : sumSq (terms d) = D * slice x y d := sum_left D _
  obtain ⟨lb, sat⟩ := triple_price _ _ _ _ _ simple ((sums a).trans da)
    (sums b) (sums c) bb cc cb
  refine ⟨lb, ?_⟩
  intro h s
  have w := sat h s
  unfold terms at w
  rw [← mul_assoc _ D, ← mul_assoc _ D, de, df, trace_sum, trace_sum,
    trace_atom, trace_atom, trace_atom] at w
  exact w

end BilinearRankAndCoxeter.Tensor.Lower

/- End Slices -/

/-! ## Normals -/

/-! # Unit and two-coordinate plane normals for the four-slice obstruction -/

namespace BilinearRankAndCoxeter.Tensor.Lower

open Lean.Grind Semiring CommSemiring Ring
open AddCommGroup (neg_add neg_neg add_neg_cancel)
open BilinearRankAndCoxeter.Tensor.LA

variable {K : Type} [Field K] {n m d : Nat}

/-- Orthonormal slice identities in a restricted first-slot frame. -/
structure SliceFrame (x y : Fin m → Fin n → K) (a : Fin d → Fin m → K)
    (D : Fin d → Sq K n) : Prop where
  left : ∀ i, D i * slice x y (a i) = 1
  right : ∀ i, slice x y (a i) * D i = 1
  cross : ∀ i j, i ≠ j → D i * slice x y (a j) = -(D j * slice x y (a i))

theorem scalar_mul_comm (a : K) (M : Sq K n) : Sq.scalar a * M = M * Sq.scalar a := by
  apply Sq.ext
  intro i j
  rw [Sq.val_scalar_mul]
  change _ = fsum (fun k => M.val i k * (a * ident k j))
  simp only [mul_left_comm _ a, fsum_mul_left, fsum_ident_right]

theorem double_square (r : K) (hr : r*r+r*r = 1) :
    (Sq.scalar r : Sq K n) * Sq.scalar r + Sq.scalar r * Sq.scalar r = 1 := by
  apply Sq.ext
  intro i j
  rw [Sq.val_add, Sq.val_scalar_mul, Sq.val_one]
  change r * (r * ident i j) + r * (r * ident i j) = ident i j
  rw [← mul_assoc, ← right_distrib, hr, one_mul]

/-- (U−V)/√2 lies in the plane perpendicular to the pair normal. -/
def tilt (r : K) (U V : Sq K n) := Sq.scalar r * (U + -V)

def tiltForm (r : K) (a b : Fin m → K) := fun s => r * (a s + -b s)

theorem tilt_slice (x y : Fin m → Fin n → K) (r : K) (a b : Fin m → K) :
    slice x y (tiltForm r a b) = tilt r (slice x y a) (slice x y b) := by
  apply Sq.ext
  intro i j
  rw [tilt, Sq.val_scalar_mul]
  simp only [Sq.val_add, Sq.val_neg, slice, sumSq, atom, tiltForm, mul_assoc,
    right_distrib, neg_mul, fsum_mul_left, fsum_add, fsum_neg]

theorem tilt_moment (r : K) (D E : Sq K n) (x y : Fin n → K) :
    moment (tilt r D E) x y = r * (moment D x y + -moment E x y) := by
  unfold moment tilt
  rw [mul_assoc, right_distrib, neg_mul]
  simp only [Sq.val_scalar_mul, Sq.val_add, Sq.val_neg, trace,
    fsum_mul_left, fsum_add, fsum_neg]

theorem tilt_norm (r : K) (hr : r*r+r*r = 1) (U V D E : Sq K n)
    (du : D*U = 1) (ev : E*V = 1) (dv : D*V = -(E*U)) :
    tilt r D E * tilt r U V = 1 := by
  have t : (D + -E) * (U + -V) = 1 + 1 := by
    rw [right_distrib, left_distrib, left_distrib, du, mul_neg, neg_mul, neg_mul,
      mul_neg, ev, neg_neg, dv, neg_neg, add_assoc, ← add_assoc (E * U),
      add_neg_cancel, AddCommMonoid.zero_add]
  rw [tilt, tilt, mul_assoc, ← mul_assoc (D + -E), ← scalar_mul_comm,
    mul_assoc (Sq.scalar r) (D + -E), t, ← mul_assoc, left_distrib, mul_one,
    double_square r hr]

theorem tilt_cross (r : K) (U V D E A L : Sq K n)
    (da : D*A = -(L*U)) (ea : E*A = -(L*V)) :
    tilt r D E * A = -(L * tilt r U V) := by
  rw [tilt, tilt, mul_assoc, ← mul_assoc L, ← scalar_mul_comm r L,
    mul_assoc (Sq.scalar r) L, right_distrib, neg_mul, da, ea,
    left_distrib L, mul_neg L, ← mul_neg (Sq.scalar r), neg_add]

variable [IsCharP K 0]
variable {x y : Fin m → Fin n → K} {a : Fin d → Fin m → K} {D : Fin d → Sq K n}

theorem frame_triple (h : SliceFrame x y a D) (i j k : Fin d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    three n ≤ m + m ∧
    (three n = m + m → ∀ s,
      a i s * moment (D i) (x s) (y s) + a j s * moment (D j) (x s) (y s) +
      a k s * moment (D k) (x s) (y s) = 2) :=
  slice_price x y (a i) (a j) (a k) (D i) (D j) (D k) (h.right i) (h.left i)
    (h.left j) (h.left k) (h.cross j i (Ne.symm ij)) (h.cross k i (Ne.symm ik))
    (h.cross k j (Ne.symm jk))

theorem frame_tilt (h : SliceFrame x y a D) (r : K) (hr : r*r+r*r = 1)
    (sat : three n = m + m) (s : Fin m) (i j k l : Fin d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    a i s * moment (D i) (x s) (y s) + a j s * moment (D j) (x s) (y s) +
      r * (a k s + -a l s) * (r * (moment (D k) (x s) (y s) +
        -moment (D l) (x s) (y s))) = 2 := by
  have t := (slice_price x y (a i) (a j) (tiltForm r (a k) (a l)) (D i) (D j)
    (tilt r (D k) (D l)) (h.right i) (h.left i) (h.left j)
    (by rw [tilt_slice]; exact tilt_norm r hr _ _ _ _ (h.left k) (h.left l) (h.cross k l kl))
    (h.cross j i (Ne.symm ij))
    (by rw [tilt_slice]; exact tilt_cross r _ _ _ _ _ _ (h.cross k i (Ne.symm ik))
                              (h.cross l i (Ne.symm il)))
    (by rw [tilt_slice]; exact tilt_cross r _ _ _ _ _ _ (h.cross k j (Ne.symm jk))
                              (h.cross l j (Ne.symm jl)))).2 sat s
  rw [tilt_moment] at t
  exact t

omit [IsCharP K 0] in
theorem off_vanish (r : K) (hr : r*r+r*r = 1) (a b u v : K)
    (h : a*u = r*(a + -b) * (r * (u + -v)))
    (k : b*v = r*(a + -b) * (r * (u + -v))) :
    a*v + b*u = 0 := by
  have t : a*u + b*v = (a + -b) * (u + -v) := by
    rw [h, k, mul_assoc, mul_left_comm (a + -b) r, ← mul_assoc,
      ← right_distrib, hr, one_mul]
  have q : (a + -b)*(u + -v) = (a*u + b*v) + -(a*v + b*u) := by
    rw [right_distrib, left_distrib, left_distrib, neg_mul, neg_mul, mul_neg, mul_neg,
      neg_neg, neg_add, add_comm (-(b*u)), shuffle_sum]
  rw [q] at t
  have e := cancel_sum ((add_zero (a*u + b*v)).trans t)
  rw [← neg_neg (a*v + b*u), ← e, AddCommGroup.neg_zero]

theorem pick_pair : ∀ k l : Fin 4, k < l → ∃ i j : Fin 4,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l := by decide

theorem saturation_planes {a : Fin 4 → Fin m → K} {D : Fin 4 → Sq K n}
    (h : SliceFrame x y a D) (r : K) (hr : r*r+r*r = 1)
    (sat : three n = m + m) (s : Fin m) :
    TenPlanes (fun i => a i s) (fun i => moment (D i) (x s) (y s)) := by
  let P := fun i j => a i s * moment (D j) (x s) (y s)
  have triple (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      P i i + P j j + P k k = 2 :=
    (frame_triple h i j k ij ik jk).2 sat s
  have units (i : Fin 4) : tr4 P = 2 + P i i := by
    have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases all with rfl | rfl | rfl | rfl
    · rw [← triple 1 2 3 (by decide) (by decide) (by decide)]
      simp only [tr4, add_assoc, add_comm]
    · rw [← triple 0 2 3 (by decide) (by decide) (by decide)]
      simp only [tr4, add_assoc, add_comm, AddCommMonoid.add_left_comm]
    · rw [← triple 0 1 3 (by decide) (by decide) (by decide)]
      simp only [tr4, add_assoc, add_comm, AddCommMonoid.add_left_comm]
    · rw [← triple 0 1 2 (by decide) (by decide) (by decide)]
      rfl
  refine ⟨units, ?_⟩
  intro k l kl
  obtain ⟨i, j, ij, ik, jk, il, jl⟩ := pick_pair k l kl
  have t := frame_tilt h r hr sat s i j k l ij ik jk il jl (by omega)
  have off : P k l + P l k = 0 :=
    off_vanish r hr _ _ _ _
      (cancel_sum ((triple i j k ij ik jk).trans t.symm))
      (cancel_sum ((triple i j l ij il jl).trans t.symm))
  change tr4 P + tr4 P = (2 + 2) + ((P k k + P k l) + (P l k + P l l))
  have sum : tr4 P + tr4 P = (2 + P k k) + (2 + P l l) :=
    congr (congrArg (fun a : K => fun b => a + b) (units k)) (units l)
  rw [sum, shuffle_sum (2 : K), add_assoc (P k k), ← add_assoc (P k l), off,
    AddCommMonoid.zero_add]

theorem frame3_price {x y : Fin m → Fin 8 → K} {a : Fin 3 → Fin m → K}
    {D : Fin 3 → Sq K 8} (h : SliceFrame x y a D) : 12 ≤ m := by
  have lb := (frame_triple h 0 1 2 (by decide) (by decide) (by decide)).1
  unfold three at lb
  omega

theorem frame4_price {x y : Fin m → Fin 8 → K} {a : Fin 4 → Fin m → K}
    {D : Fin 4 → Sq K 8} (h : SliceFrame x y a D)
    (sq : ∀ z : K, ∃ r, r*r = z) : 13 ≤ m := by
  have lb := (frame_triple h 0 1 2 (by decide) (by decide) (by decide)).1
  unfold three at lb
  by_cases smaller : m < 13
  · obtain ⟨r, hr⟩ := sq (2 : K)⁻¹
    have e : r*r+r*r = 1 := by
      rw [hr, ← mul_one ((2:K)⁻¹), ← left_distrib, ← ofNat_add 1 1]
      exact Field.inv_mul_cancel two_ne_zero
    have sat : three 8 = m + m := by unfold three; omega
    exact False.elim (no_ten_planes _ _ (saturation_planes h r e sat ⟨0, by omega⟩))
  · omega

end BilinearRankAndCoxeter.Tensor.Lower

/- End Normals -/

/-! ## Extract -/

/-! # Independent coordinate rows selected by pivoting -/
namespace BilinearRankAndCoxeter.Tensor.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (add_neg_cancel sub_eq_zero_iff)
variable {K : Type} [Field K] {n m : Nat}

theorem select_rows {n m : Nat} {A : Mat K m n} (h : Independent A) :
    ∃ b : Fin n → Fin m, Independent (fun i => A (b i)) := by
  induction n generalizing m with
  | zero => exact ⟨Fin.elim0, fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := exists_pivot h
    cases m with
    | zero => exact Fin.elim0 p
    | succ m =>
      obtain ⟨b, hb⟩ := ih (pivot_independent h p hp)
      let f : Fin (n+1) → Fin (m+1) := Fin.cases p (fun i => omitRow p (b i))
      refine ⟨f, ?_⟩
      intro x hx
      let z := fun i : Fin (m+1) => fsum (fun j : Fin n => A i j.succ * x j.succ)
      have e (i : Fin (n+1)) : A (f i) 0 * x 0 + z (f i) = 0 := hx i
      have ep : A p 0 * x 0 + z p = 0 := e 0
      have hy (i : Fin n) : mv (fun j => pivotTail A p (b j)) (fun j => x j.succ) i = 0 := by
        let k := omitRow p (b i)
        have ek : A k 0 * x 0 + z k = 0 := e i.succ
        have en (a b : K) (he : a+b=0) : b = -a := by
          rw [← AddCommGroup.add_right_inj a, he, add_neg_cancel]
        have et : z k - A k 0 * (A p 0)⁻¹ * z p = 0 := by
          rw [en _ _ ep, en _ _ ek, mul_neg, ← mul_assoc, mul_assoc (A k 0), inv_mul_cancel hp,
            mul_one, sub_eq_zero_iff]
        simp only [mv, pivotTail, sub_eq_add_neg, right_distrib, neg_mul, mul_assoc,
          fsum_add, fsum_neg, fsum_mul_left]
        simpa only [z, k, sub_eq_add_neg, mul_assoc] using et
      have ht (j : Fin n) : x j.succ = 0 := hb _ hy j
      have h0 : x 0 = 0 := by
        simp only [z, ht, mul_zero, fsum_zero, add_zero] at ep
        exact (of_mul_eq_zero ep).resolve_left hp
      exact Fin.cases h0 ht

theorem extract_rows {A : Mat K m n} (h : Independent A) :
    ∃ b : Fin n → Fin m, (∀ i j, b i = b j → i = j) ∧ Independent (fun i => A (b i)) := by
  obtain ⟨b, hb⟩ := select_rows h
  obtain ⟨C, hc⟩ := hb.left_inverse
  have he := saturated_inverse hc
  refine ⟨b, ?_, hb⟩
  intro i j hbij
  apply Classical.byContradiction
  intro hne
  have e : (ident i j : K) = ident j j := by
    rw [← he]
    simp only [mm, hbij]
  simp only [ident, hne, ite_false, ite_true] at e
  exact zero_ne_one e

end BilinearRankAndCoxeter.Tensor.LA

/- End Extract -/

/-! ## Deletion -/

/-! # Deleting summands vanishing on every restricted direction -/

namespace BilinearRankAndCoxeter.Tensor.Lower

open Lean.Grind Semiring
open AddCommMonoid (zero_add)
open BilinearRankAndCoxeter.Tensor.LA BilinearRankAndCoxeter.Tensor.Pivot

variable {K : Type} [Field K] {n m d : Nat}

def sumOn {ι : Type} (f : ι → K) : List ι → K
  | [] => 0
  | i :: l => f i + sumOn f l

theorem sumOn_map {ι κ : Type} (f : ι → K) (g : κ → ι) (l : List κ) :
    sumOn f (l.map g) = sumOn (fun i => f (g i)) l := by
  induction l <;> simp_all only [List.map_nil, List.map_cons, sumOn]

theorem sumOn_get {ι : Type} (f : ι → K) (l : List ι) :
    sumOn f l = fsum (fun i => f (l.get i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sumOn, ih]
    rfl

theorem sumOn_range (f : Fin m → K) : sumOn f (List.finRange m) = fsum f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.finRange_succ, sumOn, sumOn_map, ih, fsum]

theorem sumOn_filter (f : Fin m → K) (s : List (Fin m)) (zero : ∀ i ∈ s, f i = 0)
    (l : List (Fin m)) :
    sumOn f (l.filter (fun i => !decide (i ∈ s))) = sumOn f l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i ∈ s
    · simp only [List.filter_cons, h, decide_true, Bool.not_true, Bool.false_eq_true,
        ite_false, ih, sumOn, zero i h, zero_add]
    · simp only [List.filter_cons, h, decide_false, Bool.not_false, ite_true, sumOn, ih]

theorem erase_sum (f : Fin m → K) (s : List (Fin m)) (zero : ∀ i ∈ s, f i = 0) :
    fsum (fun j => f ((outside s).get j)) = fsum f := by
  rw [← sumOn_get, outside, sumOn_filter f s zero, sumOn_range]

theorem nodup_map {b : Fin n → Fin m} (inj : ∀ i j, b i = b j → i = j)
    {s : List (Fin n)} (hs : s.Nodup) : (s.map b).Nodup := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨ni, ns⟩ := List.nodup_cons.mp hs
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih ns⟩
    intro h
    obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    exact ni ((inj j i e) ▸ hj)

/-- Reindex the surviving terms by the complement of the killed list. -/
theorem erase_slice (x y : Fin m → Fin n → K) (a : Fin m → K)
    (s : List (Fin m)) (zero : ∀ i ∈ s, a i = 0) :
    slice (fun j => x ((outside s).get j)) (fun j => y ((outside s).get j))
      (fun j => a ((outside s).get j)) = slice x y a := by
  apply Sq.ext
  intro i j
  exact erase_sum (fun k => a k * (x k i * y k j)) s
    (fun k hk => by rw [zero k hk, zero_mul])

theorem erase_frame {x y : Fin m → Fin n → K} {a : Fin d → Fin m → K} {D : Fin d → Sq K n}
    (h : SliceFrame x y a D) (s : List (Fin m)) (zero : ∀ i, ∀ j ∈ s, a i j = 0) :
    SliceFrame (fun j => x ((outside s).get j)) (fun j => y ((outside s).get j))
      (fun i j => a i ((outside s).get j)) D := by
  constructor
  · intro i
    rw [erase_slice x y (a i) s (zero i)]
    exact h.left i
  · intro i
    rw [erase_slice x y (a i) s (zero i)]
    exact h.right i
  · intro i j ij
    rw [erase_slice x y (a i) s (zero i), erase_slice x y (a j) s (zero j)]
    exact h.cross i j ij

end BilinearRankAndCoxeter.Tensor.Lower

/- End Deletion -/
