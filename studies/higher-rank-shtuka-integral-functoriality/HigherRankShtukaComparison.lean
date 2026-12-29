import Init

/-!
# HigherRankShtukaComparison
Status: compiled_verified. Lean v4.37.1. lake build + leanchecker --fresh exit 0.
Algebraic comparisons, integral precision and the finite shear identities.
Analytic bounds and filter arguments are in the companion report.
-/
/-!
## The adjoint comparison in any positive rank
The pivot p chooses the representative with (p,p) entry zero. All formulas
use matrices over an arbitrary commutative ring, even when its rank scalar
is a zero divisor. The two sections used for exactness are linear sections
of underlying modules. Equivariance uses the induced action on the quotient.
-/
namespace HigherRankShtuka.Adjoint

open Lean.Grind
universe u
variable {R : Type u} [CommRing R] {n m : Nat}

def totalAux : (k : Nat) → (Fin k → R) → R
  | 0, _ => 0
  | k+1, f => f 0 + totalAux k (fun i : Fin k => f i.succ)

def total (f : Fin n → R) : R := totalAux n f

theorem total_succ (f : Fin (n+1) → R) :
    total f = f 0 + total (fun i : Fin n => f i.succ) := rfl

theorem total_zero (k : Nat) : total (fun _ : Fin k => (0 : R)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total_succ, ih, Semiring.add_zero]

theorem total_add (f g : Fin n → R) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => exact (Semiring.add_zero _).symm
  | succ k ih =>
    simp only [total_succ]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem total_sub (f g : Fin n → R) :
    total (fun i => f i - g i) = total f - total g := by
  induction n with
  | zero => exact (AddCommGroup.sub_self _).symm
  | succ k ih =>
    simp only [total_succ]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem total_left (t : R) (f : Fin n → R) :
    total (fun i => t * f i) = t * total f := by
  induction n with
  | zero => exact (Semiring.mul_zero _).symm
  | succ k ih =>
    simp only [total_succ]
    rw [ih (fun i => f i.succ), Semiring.left_distrib]

theorem total_right (f : Fin n → R) (t : R) :
    total (fun i => f i * t) = total f * t := by
  induction n with
  | zero => exact (Semiring.zero_mul _).symm
  | succ k ih =>
    simp only [total_succ]
    rw [ih (fun i => f i.succ), Semiring.right_distrib]

theorem total_swap (f : Fin n → Fin m → R) :
    total (fun i => total (fun j => f i j)) =
    total (fun j => total (fun i => f i j)) := by
  induction n with
  | zero => exact (total_zero m).symm
  | succ k ih =>
    simp only [total_succ]
    rw [ih (fun i j => f i.succ j)]
    exact (total_add (fun j => f 0 j) (fun j => total (fun i : Fin k => f i.succ j))).symm

theorem total_pick (f : Fin n → R) (p : Fin n) :
    total (fun i => if i = p then f i else 0) = f p := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    cases p using Fin.cases with
    | zero =>
      rw [total_succ]
      simp only [eq_self, ite_true, Fin.succ_ne_zero, ite_false, total_zero, Semiring.add_zero]
    | succ a =>
      rw [total_succ]
      simp only [ite_eq_right (Ne.symm (Fin.succ_ne_zero a)), Fin.succ_inj]
      rw [ih (fun i => f i.succ) a, AddCommMonoid.zero_add]

/-- The image of the rank integer in the coefficient ring. -/
def degree (k : Nat) : R := OfNat.ofNat k

theorem total_const (k : Nat) (t : R) :
    total (fun _ : Fin k => t) = degree k * t := by
  induction k with
  | zero => exact (Semiring.zero_mul _).symm
  | succ k ih =>
    rw [total_succ, ih]
    have hs : (degree (k+1) : R) = degree k + 1 := Semiring.ofNat_succ k
    rw [hs, Semiring.right_distrib, Semiring.one_mul, Semiring.add_comm t]

abbrev Mat (k : Nat) (A : Type u) := Fin k → Fin k → A
def scale (t : R) (x : Mat n R) : Mat n R := fun i j => t * x i j
def diff (x y : Mat n R) : Mat n R := fun i j => x i j - y i j
def scalar (k : Nat) (t : R) : Mat k R := fun i j => if i = j then t else 0
def cell (a b : Fin n) (t : R) : Mat n R :=
  fun i j => if i = a then (if j = b then t else 0) else 0
def tr (x : Mat n R) : R := total (fun i => x i i)
def mm (x y : Mat n R) : Mat n R := fun i j => total (fun k => x i k * y k j)
def tp (x y : Mat n R) := tr (mm x y)

theorem tr_diff (x y : Mat n R) : tr (diff x y) = tr x - tr y :=
  total_sub (fun i => x i i) (fun i => y i i)

theorem tr_scale (t : R) (x : Mat n R) : tr (scale t x) = t * tr x :=
  total_left t (fun i => x i i)

theorem tr_scalar (k : Nat) (t : R) : tr (scalar k t) = degree k * t := by
  simp only [tr, scalar, eq_self, ite_true, total_const]

theorem tr_cell (a b : Fin n) (t : R) :
    tr (cell a b t) = if a = b then t else 0 :=
  total_pick (fun i => if i = b then t else 0) a

theorem mm_assoc (x y z : Mat n R) : mm (mm x y) z = mm x (mm y z) := by
  funext i j
  simp only [mm, ← total_right, ← total_left, Semiring.mul_assoc]
  exact total_swap (fun k l => x i l * (y l k * z k j))

theorem tr_cyclic (x y : Mat n R) : tr (mm x y) = tr (mm y x) := by
  unfold tr mm
  rw [total_swap (fun i j => x i j * y j i)]
  apply congrArg total
  funext j
  apply congrArg total
  funext i
  exact CommSemiring.mul_comm _ _

theorem mm_scale_left (t : R) (x y : Mat n R) :
    mm (scale t x) y = scale t (mm x y) := by
  funext i j
  simp only [mm, scale, Semiring.mul_assoc, total_left]

theorem mm_scale_right (t : R) (x y : Mat n R) :
    mm x (scale t y) = scale t (mm x y) := by
  funext i j
  simp only [mm, scale, ← total_left]
  apply congrArg total
  funext k
  grind

theorem mm_diff_left (x y z : Mat n R) :
    mm (diff x y) z = diff (mm x z) (mm y z) := by
  funext i j
  simp only [mm, diff, ← total_sub]
  apply congrArg total
  funext k
  grind

theorem mm_diff_right (x y z : Mat n R) :
    mm x (diff y z) = diff (mm x y) (mm x z) := by
  funext i j
  simp only [mm, diff, ← total_sub]
  apply congrArg total
  funext k
  grind

theorem scalar_mm (t : R) (x : Mat n R) : mm (scalar n t) x = scale t x := by
  funext i j
  refine Eq.trans ?_ (total_pick (fun k => t * x k j) i)
  unfold mm
  apply congrArg total
  funext k
  by_cases h : k = i
  · subst k
    simp only [scalar, eq_self, ite_true]
  · simp only [scalar, ite_eq_right h, ite_eq_right (Ne.symm h), Semiring.zero_mul]

theorem mm_scalar (x : Mat n R) (t : R) : mm x (scalar n t) = scale t x := by
  funext i j
  refine Eq.trans ?_ (total_pick (fun k => t * x i k) j)
  unfold mm
  apply congrArg total
  funext k
  by_cases h : k = j
  · subst k
    simp only [scalar, eq_self, ite_true]
    exact CommSemiring.mul_comm _ _
  · simp only [scalar, ite_eq_right h, Semiring.mul_zero]

theorem cell_mm (a b : Fin n) (t : R) (x : Mat n R) (i j : Fin n) :
    mm (cell a b t) x i j = if i = a then t * x b j else 0 := by
  by_cases h : i = a
  · simp only [mm, cell, ite_eq_left h]
    refine Eq.trans ?_ (total_pick (fun k => t * x k j) b)
    apply congrArg total
    funext k
    by_cases e : k = b
    · simp only [ite_eq_left e]
    · simp only [ite_eq_right e, Semiring.zero_mul]
  · simp only [mm, cell, ite_eq_right h, Semiring.zero_mul, total_zero]

theorem tp_cell (x : Mat n R) (a b : Fin n) (t : R) :
    tp x (cell a b t) = t * x b a := by
  rw [tp, tr_cyclic]
  simp only [tr, cell_mm]
  exact total_pick (fun i => t * x b i) a

theorem tp_diff (x y z : Mat n R) : tp x (diff y z) = tp x y - tp x z := by
  unfold tp
  rw [mm_diff_right, tr_diff]

theorem tp_scalar (t : R) (y : Mat n R) : tp (scalar n t) y = t * tr y := by
  rw [tp, scalar_mm, tr_scale]

/-- Full matrix trace separates entries, including in residue rings. -/
theorem trace_separates (x y : Mat n R) (h : ∀ z, tp x z = tp y z) : x = y := by
  funext i j
  have e := h (cell j i 1)
  rw [tp_cell, tp_cell, Semiring.one_mul, Semiring.one_mul] at e
  exact e

abbrev SL (k : Nat) (A : Type u) [CommRing A] := {x : Mat k A // tr x = 0}
abbrev PGL (p : Fin n) (A : Type u) [CommRing A] := {x : Mat n A // x p p = 0}

theorem trace_section (p : Fin n) (t : R) : tr (cell p p t) = t := by
  rw [tr_cell, ite_eq_left rfl]

theorem exact_trace (x : Mat n R) :
    (∃ y : SL n R, y.val = x) ↔ tr x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro h
    exact ⟨⟨x, h⟩, rfl⟩

theorem scalar_injective (p : Fin n) {s t : R} (h : scalar n s = scalar n t) : s = t := by
  have e := congrArg (fun x : Mat n R => x p p) h
  simpa only [scalar, eq_self, ite_true] using e

def project (p : Fin n) (x : Mat n R) : PGL p R :=
  ⟨diff x (scalar n (x p p)), by
    simp only [diff, scalar, eq_self, ite_true, AddCommGroup.sub_self]⟩

theorem project_val (p : Fin n) (x : Mat n R) (h : x p p = 0) :
    (project p x).val = x := by
  funext i j
  simp only [project, diff, scalar, h, ite_self, Ring.sub_eq_add_neg,
    AddCommGroup.neg_zero, Semiring.add_zero]

theorem project_section {p : Fin n} (z : PGL p R) : project p z.val = z :=
  Subtype.ext (project_val p z.val z.property)

theorem project_diff_scalar (p : Fin n) (x : Mat n R) (t : R) :
    project p (diff x (scalar n t)) = project p x := by
  apply Subtype.ext
  funext i j
  by_cases h : i = j
  · simp only [project, diff, scalar, ite_eq_left h, eq_self, ite_true] <;> grind
  · simp only [project, diff, scalar, ite_eq_right h, eq_self, ite_true] <;> grind

theorem project_iff (p : Fin n) (x y : Mat n R) :
    project p x = project p y ↔ ∃ t, x = diff y (scalar n t) := by
  constructor
  · intro h
    refine ⟨y p p - x p p, ?_⟩
    funext i j
    have e := congrArg (fun z : PGL p R => z.val i j) h
    by_cases hij : i = j
    · simp only [project, diff, scalar, ite_eq_left hij] at e ⊢
      grind
    · simp only [project, diff, scalar, ite_eq_right hij] at e ⊢
      grind
  · rintro ⟨t, rfl⟩
    exact project_diff_scalar p y t

theorem exact_project (p : Fin n) (x : Mat n R) :
    (project p x).val = (fun _ _ => 0) ↔ ∃ t, x = scalar n t := by
  constructor
  · intro h
    refine ⟨x p p, ?_⟩
    funext i j
    have e : x i j - scalar n (x p p) i j = 0 := congrFun (congrFun h i) j
    exact AddCommGroup.sub_eq_zero_iff.mp e
  · rintro ⟨t, rfl⟩
    funext i j
    simp only [project, diff, scalar, eq_self, ite_true, AddCommGroup.sub_self]

theorem tr_project (p : Fin n) (x : Mat n R) :
    tr (project p x).val = tr x - degree n * x p p := by
  change tr (diff x (scalar n (x p p))) = _
  rw [tr_diff, tr_scalar]

def center (x : Mat n R) : Mat n R := diff (scale (degree n) x) (scalar n (tr x))

theorem tr_center (x : Mat n R) : tr (center x) = 0 := by
  rw [center, tr_diff, tr_scale, tr_scalar, AddCommGroup.sub_self]

theorem center_diff_scalar (x : Mat n R) (t : R) :
    center (diff x (scalar n t)) = center x := by
  unfold center
  rw [tr_diff, tr_scalar]
  funext i j
  by_cases h : i = j
  · simp only [diff, scale, scalar, ite_eq_left h] <;> grind
  · simp only [diff, scale, scalar, ite_eq_right h] <;> grind

def D (p : Fin n) (x : SL n R) : PGL p R := project p x.val
def N {p : Fin n} (z : PGL p R) : SL n R := ⟨center z.val, tr_center z.val⟩

theorem project_linear (p : Fin n) (x y : Mat n R) (t : R) :
    (project p (diff x (scale t y))).val =
      diff (project p x).val (scale t (project p y).val) := by
  funext i j
  by_cases h : i = j
  · simp only [project, diff, scale, scalar, ite_eq_left h] <;> grind
  · simp only [project, diff, scale, scalar, ite_eq_right h] <;> grind

theorem center_linear (x y : Mat n R) (t : R) :
    center (diff x (scale t y)) = diff (center x) (scale t (center y)) := by
  unfold center
  rw [tr_diff, tr_scale]
  funext i j
  by_cases h : i = j
  · simp only [diff, scale, scalar, ite_eq_left h] <;> grind
  · simp only [diff, scale, scalar, ite_eq_right h] <;> grind

theorem N_project (p : Fin n) (x : Mat n R) : (N (project p x)).val = center x :=
  center_diff_scalar x (x p p)

theorem ND (p : Fin n) (x : SL n R) : (N (D p x)).val = scale (degree n) x.val := by
  rw [D, N_project, center, x.property]
  funext i j
  simp only [diff, scalar, ite_self, Ring.sub_eq_add_neg, AddCommGroup.neg_zero,
    Semiring.add_zero]

theorem DN {p : Fin n} (z : PGL p R) :
    (D p (N z)).val = scale (degree n) z.val := by
  change (project p (diff (scale (degree n) z.val) (scalar n (tr z.val)))).val = _
  rw [project_diff_scalar]
  apply project_val
  rw [scale, z.property, Semiring.mul_zero]

theorem D_kernel (p : Fin n) (x : SL n R) :
    (D p x).val = (fun _ _ => 0) ↔
    ∃ t : R, x.val = scalar n t ∧ degree n * t = 0 := by
  rw [D, exact_project]
  constructor
  · rintro ⟨t, h⟩
    refine ⟨t, h, ?_⟩
    rw [← tr_scalar, ← h]
    exact x.property
  · rintro ⟨t, h, _⟩
    exact ⟨t, h⟩

/-- The image is precisely the kernel of trace modulo the rank. -/
theorem D_image {p : Fin n} (z : PGL p R) :
    (∃ x : SL n R, D p x = z) ↔ ∃ t : R, tr z.val = degree n * t := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨-(x.val p p), ?_⟩
    rw [D, tr_project, x.property]
    grind
  · rintro ⟨t, h⟩
    have e : tr (diff z.val (scalar n t)) = 0 := by
      rw [tr_diff, tr_scalar, h, AddCommGroup.sub_self]
    refine ⟨⟨diff z.val (scalar n t), e⟩, ?_⟩
    change project p (diff z.val (scalar n t)) = z
    rw [project_diff_scalar, project_section]

theorem cokernel_onto (p : Fin n) (t : R) :
    ∃ z : PGL p R, ∃ a : R, tr z.val = t - degree n * a := by
  refine ⟨project p (cell p p t), cell p p t p p, ?_⟩
  rw [tr_project, trace_section]

/-- Restricting the second variable to trace zero descends in the first. -/
theorem tp_project (p : Fin n) (x : Mat n R) (y : SL n R) :
    tp (project p x).val y.val = tp x y.val := by
  change tr (mm (diff x (scalar n (x p p))) y.val) = tr (mm x y.val)
  rw [mm_diff_left, tr_diff, scalar_mm, tr_scale, y.property, Semiring.mul_zero]
  grind

theorem trace_annihilator (p : Fin n) (x : Mat n R) :
    (∀ y : SL n R, tp x y.val = 0) ↔ ∃ t : R, x = scalar n t := by
  constructor
  · intro h
    refine ⟨x p p, ?_⟩
    funext i j
    let t : R := if j = i then 1 else 0
    have he : tr (diff (cell j i (1 : R)) (cell p p t)) = 0 := by
      rw [tr_diff, trace_section, tr_cell]
      exact AddCommGroup.sub_self t
    have e := h ⟨_, he⟩
    change tp x (diff (cell j i 1) (cell p p t)) = 0 at e
    rw [tp_diff, tp_cell, tp_cell, Semiring.one_mul] at e
    rw [AddCommGroup.sub_eq_zero_iff.mp e]
    by_cases hij : i = j
    · subst j
      simp only [t, scalar, eq_self, ite_true, Semiring.one_mul]
    · simp only [t, scalar, ite_eq_right hij, ite_eq_right (Ne.symm hij), Semiring.zero_mul]
  · rintro ⟨t, rfl⟩ y
    rw [tp_scalar, y.property, Semiring.mul_zero]

theorem mixed_separates {p : Fin n} (z : PGL p R)
    (h : ∀ y : SL n R, tp z.val y.val = 0) : z.val = (fun _ _ => 0) := by
  have e := (exact_project p z.val).mpr ((trace_annihilator p z.val).mp h)
  rw [project_section] at e
  exact e

theorem restricted_radical (p : Fin n) (x : SL n R) :
    (∀ y : SL n R, tp x.val y.val = 0) ↔
    ∃ t : R, x.val = scalar n t ∧ degree n * t = 0 := by
  rw [← D_kernel p x, trace_annihilator p x.val, D, exact_project]

theorem tp_cyclic (x y : Mat n R) : tp x y = tp y x := tr_cyclic x y

theorem mixed_separates_right (p : Fin n) (y : SL n R)
    (h : ∀ z : PGL p R, tp z.val y.val = 0) : y.val = (fun _ _ => 0) := by
  funext i j
  have e := h (project p (cell j i 1))
  rw [tp_project, tp_cyclic, tp_cell, Semiring.one_mul] at e
  exact e

/-- The identity is invisible to all trace-zero probes in characteristic
dividing the rank. The quotient class of one matrix unit still detects it. -/
theorem scalar_witness (p : Fin n) (hc : (degree n : R) = 0) (hne : (1 : R) ≠ 0) :
    ∃ x : SL n R, x.val ≠ (fun _ _ => 0) ∧ (∀ y : SL n R, tp x.val y.val = 0) ∧
      ∃ z : PGL p R, tp z.val x.val = 1 := by
  have hx : tr (scalar n (1 : R)) = 0 := by rw [tr_scalar, hc, Semiring.zero_mul]
  let x : SL n R := ⟨scalar n 1, hx⟩
  refine ⟨x, ?_, ?_, project p (cell p p 1), ?_⟩
  · intro e
    apply hne
    simpa only [x, scalar, eq_self, ite_true] using congrFun (congrFun e p) p
  · exact (restricted_radical p x).mpr ⟨1, rfl, by rw [hc, Semiring.zero_mul]⟩
  · rw [tp_project, tp_cyclic]
    change tp (scalar n (1 : R)) (cell p p 1) = 1
    rw [tp_scalar, trace_section, Semiring.one_mul]

/-- Use h = g⁻¹ for conjugation. The multiplication law works for all pairs. -/
def act (g h x : Mat n R) := mm (mm g x) h

theorem act_comp (g h a b x : Mat n R) :
    act (mm g a) (mm b h) x = act g h (act a b x) := by
  simp only [act, mm_assoc]

theorem act_trace (g h : Mat n R) (hg : mm h g = scalar n 1) (x : Mat n R) :
    tr (act g h x) = tr x := by
  rw [act, tr_cyclic, ← mm_assoc, hg, scalar_mm, tr_scale, Semiring.one_mul]

theorem act_diff (g h x y : Mat n R) :
    act g h (diff x y) = diff (act g h x) (act g h y) := by
  unfold act
  rw [mm_diff_right, mm_diff_left]

theorem act_scale (g h : Mat n R) (t : R) (x : Mat n R) :
    act g h (scale t x) = scale t (act g h x) := by
  unfold act
  rw [mm_scale_right, mm_scale_left]

theorem act_scalar (g h : Mat n R) (gh : mm g h = scalar n 1) (t : R) :
    act g h (scalar n t) = scalar n t := by
  rw [act, mm_scalar, mm_scale_left, gh]
  funext i j
  by_cases e : i = j
  · simp only [scale, scalar, ite_eq_left e, Semiring.mul_one]
  · simp only [scale, scalar, ite_eq_right e, Semiring.mul_zero]

theorem act_tp (g h : Mat n R) (hg : mm h g = scalar n 1) (x y : Mat n R) :
    tp (act g h x) (act g h y) = tp x y := by
  have idL : ∀ z : Mat n R, mm (scalar n 1) z = z := by
    intro z
    rw [scalar_mm]
    funext i j
    exact Semiring.one_mul _
  have e : mm (act g h x) (act g h y) = act g h (mm x y) := by
    simp only [act, mm_assoc]
    rw [← mm_assoc h g, hg, idL]
  unfold tp
  rw [e, act_trace g h hg]

def actL (g h : Mat n R) (hg : mm h g = scalar n 1) (x : SL n R) : SL n R :=
  ⟨act g h x.val, (act_trace g h hg x.val).trans x.property⟩

def actQ (p : Fin n) (g h : Mat n R) (z : PGL p R) : PGL p R :=
  project p (act g h z.val)

theorem actQ_project (p : Fin n) (g h : Mat n R) (gh : mm g h = scalar n 1)
    (x : Mat n R) : actQ p g h (project p x) = project p (act g h x) := by
  change project p (act g h (diff x (scalar n (x p p)))) = _
  rw [act_diff, act_scalar g h gh, project_diff_scalar]

theorem intertwine_D (p : Fin n) (g h : Mat n R)
    (gh : mm g h = scalar n 1) (hg : mm h g = scalar n 1) (x : SL n R) :
    actQ p g h (D p x) = D p (actL g h hg x) :=
  actQ_project p g h gh x.val

theorem intertwine_N {p : Fin n} (g h : Mat n R)
    (gh : mm g h = scalar n 1) (hg : mm h g = scalar n 1) (z : PGL p R) :
    N (actQ p g h z) = actL g h hg (N z) := by
  apply Subtype.ext
  change (N (project p (act g h z.val))).val = act g h (center z.val)
  rw [N_project]
  unfold center
  rw [act_trace g h hg, act_diff, act_scale, act_scalar g h gh]

theorem actQ_comp (p : Fin n) (g h a b : Mat n R)
    (gh : mm g h = scalar n 1) (z : PGL p R) :
    actQ p g h (actQ p a b z) = actQ p (mm g a) (mm b h) z := by
  change actQ p g h (project p (act a b z.val)) = project p (act (mm g a) (mm b h) z.val)
  rw [actQ_project p g h gh, act_comp]

def Comparison (p : Fin n) (c : R) : Prop :=
  (∀ x : SL n R, (N (D p x)).val = scale c x.val) ∧
  (∀ z : PGL p R, (D p (N z)).val = scale c z.val) ∧
  (∀ z : PGL p R, (∃ x : SL n R, D p x = z) ↔ ∃ t : R, tr z.val = c * t) ∧
  (∀ x : SL n R, (∀ y : SL n R, tp x.val y.val = 0) ↔
    ∃ t : R, x.val = scalar n t ∧ c * t = 0)

theorem comparison (p : Fin n) : Comparison p (degree n : R) :=
  ⟨ND p, DN, D_image, restricted_radical p⟩

theorem rank_two : Comparison (0 : Fin 2) (2 : R) := comparison (R := R) _
theorem rank_three : Comparison (0 : Fin 3) (3 : R) := comparison (R := R) _
theorem rank_four : Comparison (0 : Fin 4) (4 : R) := comparison (R := R) _

end HigherRankShtuka.Adjoint

/-! ## Symmetric and divided powers of a binary module
All polynomial actions below have the column convention (a + c X, b + d X).
The ring operations and laws are those of the commutative ring class in Init.
The determinants are explicit complementary minors and a Laplace expansion.
-/
namespace HigherRankShtuka.Symmetric

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

universe u

structure Binary (R : Type u) where
  a : R
  b : R
  c : R
  d : R

variable {R : Type u} [Lean.Grind.CommRing R]

def swap (g : Binary R) : Binary R := ⟨g.a, g.c, g.b, g.d⟩

def mul (g h : Binary R) : Binary R :=
  ⟨g.a*h.a + g.b*h.c, g.a*h.b + g.b*h.d, g.c*h.a + g.d*h.c, g.c*h.b + g.d*h.d⟩

def unitMatrix : Binary R := ⟨1, 0, 0, 1⟩

def delta (g : Binary R) := g.a*g.d - g.b*g.c

theorem delta_mul (g h : Binary R) : delta (mul g h) = delta g * delta h := by
  simp only [delta, mul] <;> grind

namespace Cube

structure Vec (R : Type u) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R

structure Rows (R : Type u) where
  r0 : Vec R
  r1 : Vec R
  r2 : Vec R
  r3 : Vec R

def trp (M : Rows R) : Rows R :=
  ⟨⟨M.r0.x0, M.r1.x0, M.r2.x0, M.r3.x0⟩,
   ⟨M.r0.x1, M.r1.x1, M.r2.x1, M.r3.x1⟩,
   ⟨M.r0.x2, M.r1.x2, M.r2.x2, M.r3.x2⟩,
   ⟨M.r0.x3, M.r1.x3, M.r2.x3, M.r3.x3⟩⟩

def dot (x y : Vec R) := x.x0*y.x0 + x.x1*y.x1 + x.x2*y.x2 + x.x3*y.x3

def mv (M : Rows R) (x : Vec R) : Vec R := ⟨dot M.r0 x, dot M.r1 x, dot M.r2 x, dot M.r3 x⟩

def alt (a b c d : Vec R) : R :=
    (a.x0*b.x1-a.x1*b.x0)*(c.x2*d.x3-c.x3*d.x2)
  - (a.x0*b.x2-a.x2*b.x0)*(c.x1*d.x3-c.x3*d.x1)
  + (a.x0*b.x3-a.x3*b.x0)*(c.x1*d.x2-c.x2*d.x1)
  + (a.x1*b.x2-a.x2*b.x1)*(c.x0*d.x3-c.x3*d.x0)
  - (a.x1*b.x3-a.x3*b.x1)*(c.x0*d.x2-c.x2*d.x0)
  + (a.x2*b.x3-a.x3*b.x2)*(c.x0*d.x1-c.x1*d.x0)

def det (M : Rows R) := alt M.r0 M.r1 M.r2 M.r3

def sym (g : Binary R) : Rows R :=
  ⟨⟨g.a^3, g.a^2*g.b, g.a*g.b^2, g.b^3⟩,
   ⟨3*g.a^2*g.c, g.a^2*g.d+2*g.a*g.b*g.c, 2*g.a*g.b*g.d+g.b^2*g.c, 3*g.b^2*g.d⟩,
   ⟨3*g.a*g.c^2, 2*g.a*g.c*g.d+g.b*g.c^2, g.a*g.d^2+2*g.b*g.c*g.d, 3*g.b*g.d^2⟩,
   ⟨g.c^3, g.c^2*g.d, g.c*g.d^2, g.d^3⟩⟩

def divPow (g : Binary R) := trp (sym (swap g))

def D (x : Vec R) : Vec R := ⟨x.x0, 3*x.x1, 3*x.x2, x.x3⟩
def N (x : Vec R) : Vec R := ⟨6*x.x0, 2*x.x1, 2*x.x2, 6*x.x3⟩
def scale (t : R) (x : Vec R) : Vec R := ⟨t*x.x0, t*x.x1, t*x.x2, t*x.x3⟩

theorem DN (x : Vec R) : D (N x) = scale 6 x ∧ N (D x) = scale 6 x := by
  simp only [D, N, scale, Vec.mk.injEq] <;> grind

theorem D_equivariant (g : Binary R) (x : Vec R) :
    D (mv (divPow g) x) = mv (sym g) (D x) := by
  simp only [D, mv, dot, divPow, trp, sym, swap, Vec.mk.injEq] <;> grind

theorem N_equivariant (g : Binary R) (x : Vec R) :
    N (mv (sym g) x) = mv (divPow g) (N x) := by
  simp only [N, mv, dot, divPow, trp, sym, swap, Vec.mk.injEq] <;> grind

theorem identity (x : Vec R) :
    mv (sym unitMatrix) x = x ∧ mv (divPow unitMatrix) x = x := by
  cases x
  simp only [mv, dot, divPow, trp, sym, swap, unitMatrix, Vec.mk.injEq] <;> grind

theorem sym_comp (g h : Binary R) (x : Vec R) :
    mv (sym (mul g h)) x = mv (sym g) (mv (sym h) x) := by
  simp only [mv, dot, sym, mul, Vec.mk.injEq] <;> grind

theorem divPow_comp (g h : Binary R) (x : Vec R) :
    mv (divPow (mul g h)) x = mv (divPow g) (mv (divPow h) x) := by
  simp only [mv, dot, divPow, trp, sym, swap, mul, Vec.mk.injEq] <;> grind

theorem sym_det (g : Binary R) : det (sym g) = delta g ^ 6 := by
  simp only [det, alt, sym, delta] <;> grind

theorem divPow_det (g : Binary R) : det (divPow g) = delta g ^ 6 := by
  simp only [det, alt, divPow, trp, sym, swap, delta] <;> grind

theorem transpose_duality (g : Binary R) (x y : Vec R) :
    dot (mv (sym g) x) y = dot x (mv (divPow (swap g)) y) := by
  simp only [mv, dot, divPow, trp, sym, swap] <;> grind

end Cube

namespace Quartic

structure Vec (R : Type u) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R

structure Rows (R : Type u) where
  r0 : Vec R
  r1 : Vec R
  r2 : Vec R
  r3 : Vec R
  r4 : Vec R

def trp (M : Rows R) : Rows R :=
  ⟨⟨M.r0.x0, M.r1.x0, M.r2.x0, M.r3.x0, M.r4.x0⟩,
   ⟨M.r0.x1, M.r1.x1, M.r2.x1, M.r3.x1, M.r4.x1⟩,
   ⟨M.r0.x2, M.r1.x2, M.r2.x2, M.r3.x2, M.r4.x2⟩,
   ⟨M.r0.x3, M.r1.x3, M.r2.x3, M.r3.x3, M.r4.x3⟩,
   ⟨M.r0.x4, M.r1.x4, M.r2.x4, M.r3.x4, M.r4.x4⟩⟩

def dot (x y : Vec R) :=
  x.x0*y.x0 + x.x1*y.x1 + x.x2*y.x2 + x.x3*y.x3 + x.x4*y.x4

def mv (M : Rows R) (x : Vec R) : Vec R :=
  ⟨dot M.r0 x, dot M.r1 x, dot M.r2 x, dot M.r3 x, dot M.r4 x⟩

def omit0 (x : Vec R) : Cube.Vec R := ⟨x.x1, x.x2, x.x3, x.x4⟩
def omit1 (x : Vec R) : Cube.Vec R := ⟨x.x0, x.x2, x.x3, x.x4⟩
def omit2 (x : Vec R) : Cube.Vec R := ⟨x.x0, x.x1, x.x3, x.x4⟩
def omit3 (x : Vec R) : Cube.Vec R := ⟨x.x0, x.x1, x.x2, x.x4⟩
def omit4 (x : Vec R) : Cube.Vec R := ⟨x.x0, x.x1, x.x2, x.x3⟩

def minor4 (f : Vec R → Cube.Vec R) (M : Rows R) :=
  Cube.alt (f M.r1) (f M.r2) (f M.r3) (f M.r4)

def det (M : Rows R) :=
    M.r0.x0 * minor4 omit0 M - M.r0.x1 * minor4 omit1 M
  + M.r0.x2 * minor4 omit2 M - M.r0.x3 * minor4 omit3 M
  + M.r0.x4 * minor4 omit4 M

def sym (g : Binary R) : Rows R :=
  ⟨⟨g.a^4, g.a^3*g.b, g.a^2*g.b^2, g.a*g.b^3, g.b^4⟩,
   ⟨4*g.a^3*g.c, g.a^3*g.d+3*g.a^2*g.b*g.c, 2*g.a^2*g.b*g.d+2*g.a*g.b^2*g.c,
    3*g.a*g.b^2*g.d+g.b^3*g.c, 4*g.b^3*g.d⟩,
   ⟨6*g.a^2*g.c^2, 3*g.a^2*g.c*g.d+3*g.a*g.b*g.c^2,
    g.a^2*g.d^2+4*g.a*g.b*g.c*g.d+g.b^2*g.c^2,
    3*g.a*g.b*g.d^2+3*g.b^2*g.c*g.d, 6*g.b^2*g.d^2⟩,
   ⟨4*g.a*g.c^3, 3*g.a*g.c^2*g.d+g.b*g.c^3, 2*g.a*g.c*g.d^2+2*g.b*g.c^2*g.d,
    g.a*g.d^3+3*g.b*g.c*g.d^2, 4*g.b*g.d^3⟩,
   ⟨g.c^4, g.c^3*g.d, g.c^2*g.d^2, g.c*g.d^3, g.d^4⟩⟩

def divPow (g : Binary R) := trp (sym (swap g))

def D (x : Vec R) : Vec R := ⟨x.x0, 4*x.x1, 6*x.x2, 4*x.x3, x.x4⟩
def N (x : Vec R) : Vec R := ⟨24*x.x0, 6*x.x1, 4*x.x2, 6*x.x3, 24*x.x4⟩
def scale (t : R) (x : Vec R) : Vec R := ⟨t*x.x0, t*x.x1, t*x.x2, t*x.x3, t*x.x4⟩

theorem DN (x : Vec R) : D (N x) = scale 24 x ∧ N (D x) = scale 24 x := by
  simp only [D, N, scale, Vec.mk.injEq] <;> grind

theorem D_equivariant (g : Binary R) (x : Vec R) :
    D (mv (divPow g) x) = mv (sym g) (D x) := by
  simp only [D, mv, dot, divPow, trp, sym, swap, Vec.mk.injEq] <;> grind

theorem N_equivariant (g : Binary R) (x : Vec R) :
    N (mv (sym g) x) = mv (divPow g) (N x) := by
  simp only [N, mv, dot, divPow, trp, sym, swap, Vec.mk.injEq] <;> grind

theorem identity (x : Vec R) :
    mv (sym unitMatrix) x = x ∧ mv (divPow unitMatrix) x = x := by
  cases x
  simp only [mv, dot, divPow, trp, sym, swap, unitMatrix, Vec.mk.injEq] <;> grind

theorem sym_comp (g h : Binary R) (x : Vec R) :
    mv (sym (mul g h)) x = mv (sym g) (mv (sym h) x) := by
  simp only [mv, dot, sym, mul, Vec.mk.injEq] <;> grind

theorem divPow_comp (g h : Binary R) (x : Vec R) :
    mv (divPow (mul g h)) x = mv (divPow g) (mv (divPow h) x) := by
  simp only [mv, dot, divPow, trp, sym, swap, mul, Vec.mk.injEq] <;> grind

theorem sym_det (g : Binary R) : det (sym g) = delta g ^ 10 := by
  simp only [det, minor4, Cube.alt, omit0, omit1, omit2, omit3, omit4, sym, delta] <;> grind

theorem divPow_det (g : Binary R) : det (divPow g) = delta g ^ 10 := by
  simp only [det, minor4, Cube.alt, omit0, omit1, omit2, omit3, omit4,
    divPow, trp, sym, swap, delta] <;> grind

theorem transpose_duality (g : Binary R) (x y : Vec R) :
    dot (mv (sym g) x) y = dot x (mv (divPow (swap g)) y) := by
  simp only [mv, dot, divPow, trp, sym, swap] <;> grind

end Quartic

end HigherRankShtuka.Symmetric

/-! ## All binary degrees
The two Pascal arguments count the two letters separately.
A term of bidegree (i,j) is indexed by the exponent table ((a,b),(c,d)).
All cancellation is in natural numbers, before moving to the coefficient ring.
-/
namespace HigherRankShtuka.Symmetric.General

set_option maxHeartbeats 1000000

universe u

def fac : Nat → Nat
  | 0 => 1
  | a+1 => (a+1) * fac a

def advance (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j+1 => f (j+1) + advance f j

def pascal : Nat → Nat → Nat
  | 0 => fun _ => 1
  | a+1 => advance (pascal a)

theorem fac_succ (a : Nat) : fac (a+1) = (a+1) * fac a := rfl

theorem fac_pos (a : Nat) : 0 < fac a := by
  induction a with
  | zero => exact Nat.zero_lt_succ 0
  | succ a ih => exact Nat.mul_pos (Nat.zero_lt_succ a) ih

theorem pascal_step (a b : Nat) :
    pascal (a+1) (b+1) = pascal a (b+1) + pascal (a+1) b := rfl

theorem pascal_factorial (a b : Nat) :
    pascal a b * (fac a * fac b) = fac (a+b) := by
  induction a generalizing b with
  | zero =>
    change 1 * (1 * fac b) = fac (0+b)
    rw [Nat.zero_add, Nat.one_mul, Nat.one_mul]
  | succ a iha =>
    induction b with
    | zero =>
      change 1 * (fac (a+1) * 1) = fac (a+1)
      rw [Nat.mul_one, Nat.one_mul]
    | succ b ihb =>
      have ha : fac ((a+1)+b) = fac (a+(b+1)) := congrArg fac (by omega)
      have hb : fac ((a+1)+(b+1)) = ((a+1)+(b+1)) * fac (a+(b+1)) := by
        rw [Nat.succ_add a (b+1)] <;> exact fac_succ (a+(b+1))
      have hs : pascal (a+1) (b+1) * (fac (a+1) * fac (b+1)) =
          (a+1) * (pascal a (b+1) * (fac a * fac (b+1))) +
          (b+1) * (pascal (a+1) b * (fac (a+1) * fac b)) := by
        rw [pascal_step, fac_succ a, fac_succ b]
        grind
      rw [hs, iha (b+1), ihb, ha, hb, ← Nat.add_mul]

def D (m j : Nat) := pascal (m-j) j
def N (m j : Nat) := fac (m-j) * fac j

theorem DN_entry (m j : Nat) (h : j ≤ m) : D m j * N m j = fac m := by
  unfold D N
  rw [pascal_factorial, Nat.sub_add_cancel h]

theorem diagonal_dvd (m j : Nat) (h : j ≤ m) :
    D m j ∣ fac m ∧ N m j ∣ fac m :=
  ⟨⟨N m j, (DN_entry m j h).symm⟩,
   ⟨D m j, (DN_entry m j h).symm.trans (Nat.mul_comm _ _)⟩⟩

def profile (m : Nat) : List Nat × List Nat :=
  ((List.range (m+1)).map (D m), (List.range (m+1)).map (N m))

theorem profiles :
    profile 2 = ([1,2,1], [2,1,2]) ∧
    profile 3 = ([1,3,3,1], [6,2,2,6]) ∧
    profile 4 = ([1,4,6,4,1], [24,6,4,6,24]) ∧
    profile 5 = ([1,5,10,10,5,1], [120,24,12,12,24,120]) ∧
    profile 6 = ([1,6,15,20,15,6,1], [720,120,48,36,48,120,720]) := by
  decide

def coin (a b c d : Nat) := pascal a c * pascal b d
def invt (a b c d : Nat) := pascal a b * pascal c d
def block (a b c d : Nat) := (fac a * fac b) * (fac c * fac d)

theorem block_pos (a b c d : Nat) : 0 < block a b c d :=
  Nat.mul_pos (Nat.mul_pos (fac_pos a) (fac_pos b)) (Nat.mul_pos (fac_pos c) (fac_pos d))

theorem count_coin (a b c d : Nat) :
    coin a b c d * block a b c d = fac (a+c) * fac (b+d) := by
  rw [← pascal_factorial a c, ← pascal_factorial b d]
  unfold coin block
  grind

theorem count_invt (a b c d : Nat) :
    invt a b c d * block a b c d = fac (a+b) * fac (c+d) := by
  rw [← pascal_factorial a b, ← pascal_factorial c d]
  unfold invt block
  grind

theorem margins (m i j a b c d : Nat)
    (h₁ : m-j = a+c) (h₂ : m-i = a+b) (h₃ : j = b+d) (h₄ : i = c+d) :
    D m j * coin a b c d = D m i * invt a b c d ∧
    N m i * coin a b c d = N m j * invt a b c d := by
  unfold D N
  rw [h₁, h₂, h₃, h₄]
  constructor
  · apply Nat.mul_right_cancel (block_pos a b c d)
    rw [Nat.mul_assoc (pascal (a+c) (b+d)), Nat.mul_assoc (pascal (a+b) (c+d)),
      count_coin, count_invt, pascal_factorial, pascal_factorial]
    exact congrArg fac (by omega)
  · rw [← count_invt, ← count_coin]
    grind

variable {R : Type u} [Lean.Grind.CommRing R]

def num (n : Nat) : R := OfNat.ofNat n

theorem num_mul (a b : Nat) (x : R) : num a * (num b * x) = num (a*b) * x := by
  unfold num
  rw [Lean.Grind.Semiring.ofNat_mul, Lean.Grind.Semiring.mul_assoc]

def diag (m : Nat) (v : Nat → Nat) (x : Fin (m+1) → R) : Fin (m+1) → R :=
  fun i => num (v i.val) * x i

theorem DN (m : Nat) (x : Fin (m+1) → R) :
    diag m (D m) (diag m (N m) x) = (fun i => num (fac m) * x i) ∧
    diag m (N m) (diag m (D m) x) = (fun i => num (fac m) * x i) := by
  constructor
  · funext i
    unfold diag
    rw [num_mul, DN_entry m i.val (Nat.le_of_lt_succ i.isLt)]
  · funext i
    unfold diag
    rw [num_mul, Nat.mul_comm (N m i.val), DN_entry m i.val (Nat.le_of_lt_succ i.isLt)]

def term (w : Nat → Nat → Nat → Nat → Nat) (g : Binary R) (m i j z : Nat) : R :=
  if z ≤ i ∧ z ≤ j ∧ i-z ≤ m-j ∧ j ≤ m then
    let a := m-j-(i-z)
    let b := j-z
    let c := i-z
    num (w a b c z) * (g.a^a * g.b^b * g.c^c * g.d^z)
  else 0

theorem term_law (g : Binary R) (m i j z : Nat) :
    num (D m j) * term coin g m i j z = num (D m i) * term invt g m i j z ∧
    num (N m i) * term coin g m i j z = num (N m j) * term invt g m i j z := by
  by_cases h : z ≤ i ∧ z ≤ j ∧ i-z ≤ m-j ∧ j ≤ m
  · have hm := margins m i j (m-j-(i-z)) (j-z) (i-z) z
      (by omega) (by omega) (by omega) (by omega)
    constructor <;> simp only [term, ite_eq_left h, num_mul, hm.1, hm.2]
  · constructor <;> simp only [term, ite_eq_right h, Lean.Grind.Semiring.mul_zero]

def sumTo (f : Nat → R) : Nat → R
  | 0 => 0
  | k+1 => sumTo f k + f k

theorem sum_weight (a b : R) (f g : Nat → R) (h : ∀ z, a * f z = b * g z) (k : Nat) :
    a * sumTo f k = b * sumTo g k := by
  induction k with
  | zero => simp only [sumTo, Lean.Grind.Semiring.mul_zero]
  | succ k ih => simp only [sumTo, Lean.Grind.Semiring.left_distrib, ih, h k]

def sym (g : Binary R) (m i j : Nat) := sumTo (term coin g m i j) (i+1)
def divPow (g : Binary R) (m i j : Nat) := sumTo (term invt g m i j) (i+1)

/-- The (i,j) entry of S D = D G, including vanishing entries outside the square. -/
theorem D_equivariant (g : Binary R) (m i j : Nat) :
    num (D m j) * sym g m i j = num (D m i) * divPow g m i j :=
  sum_weight _ _ (term coin g m i j) (term invt g m i j)
    (fun z => (term_law g m i j z).1) (i+1)

/-- The (i,j) entry of N S = G N. -/
theorem N_equivariant (g : Binary R) (m i j : Nat) :
    num (N m i) * sym g m i j = num (N m j) * divPow g m i j :=
  sum_weight _ _ (term coin g m i j) (term invt g m i j)
    (fun z => (term_law g m i j z).2) (i+1)

end HigherRankShtuka.Symmetric.General

/-! ## Ordered tensor products and the trace pairing -/
namespace HigherRankShtuka.Tensor

open HigherRankShtuka.Adjoint Lean.Grind
variable {R : Type} [CommRing R] {n m : Nat}

abbrev Block (n m : Nat) (R : Type) :=
  (Fin n × Fin m) → (Fin n × Fin m) → R

def kron (g : Mat n R) (h : Mat m R) : Block n m R :=
  fun i j => g i.1 j.1 * h i.2 j.2

def blockMul (A B : Block n m R) : Block n m R :=
  fun i j => total (fun k => total (fun l => A i (k,l) * B (k,l) j))

def blockTr (A : Block n m R) := total (fun i => total (fun j => A (i,j) (i,j)))

theorem comp (a c : Mat n R) (b d : Mat m R) :
    blockMul (kron a b) (kron c d) = kron (mm a c) (mm b d) := by
  funext i j
  change total (fun k => total (fun l =>
    (a i.1 k * b i.2 l) * (c k j.1 * d l j.2))) =
    total (fun k => a i.1 k * c k j.1) * total (fun l => b i.2 l * d l j.2)
  rw [← total_right]
  apply congrArg total
  funext k
  rw [← total_left]
  apply congrArg total
  funext l
  grind

theorem tr_kron (a : Mat n R) (b : Mat m R) :
    blockTr (kron a b) = tr a * tr b := by
  simp only [blockTr, kron, tr, total_left, total_right]

theorem pairing (a c : Mat n R) (b d : Mat m R) :
    blockTr (blockMul (kron a b) (kron c d)) = tp a c * tp b d := by
  rw [comp, tr_kron] <;> rfl

def flip (A : Block n m R) : Block m n R := fun i j => A (i.2,i.1) (j.2,j.1)

theorem flip_kron (a : Mat n R) (b : Mat m R) : flip (kron a b) = kron b a := by
  funext i j
  exact CommSemiring.mul_comm _ _

omit [CommRing R] in
theorem flip_inverse (A : Block n m R) : flip (flip A) = A := rfl

theorem pair22 (a c : Mat 2 R) (b d : Mat 2 R) :
    blockTr (blockMul (kron a b) (kron c d)) = tp a c * tp b d :=
  pairing a c b d

theorem pair23 (a c : Mat 2 R) (b d : Mat 3 R) :
    blockTr (blockMul (kron a b) (kron c d)) = tp a c * tp b d :=
  pairing a c b d

end HigherRankShtuka.Tensor

/-! ## Six coordinates for ternary quadratics and bivectors -/
namespace HigherRankShtuka.Six

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

structure V (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

variable {R : Type} [Lean.Grind.CommRing R]
def dot (x y : V R) :=
  x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d + x.e*y.e + x.f*y.f

def scale (s : R) (x : V R) : V R :=
  ⟨s*x.a,s*x.b,s*x.c,s*x.d,s*x.e,s*x.f⟩

namespace Ternary

structure Row (R : Type) where
  x : R
  y : R
  z : R

structure Rows (R : Type) where
  u : Row R
  v : Row R
  w : Row R

def rowMul (a : Row R) (h : Rows R) : Row R :=
  ⟨a.x*h.u.x + a.y*h.v.x + a.z*h.w.x,
   a.x*h.u.y + a.y*h.v.y + a.z*h.w.y,
   a.x*h.u.z + a.y*h.v.z + a.z*h.w.z⟩
def mul (g h : Rows R) : Rows R := ⟨rowMul g.u h, rowMul g.v h, rowMul g.w h⟩

/-- Order xx, yy, zz, xy, xz, yz. -/
def eval (a : Row R) (q : V R) :=
  dot ⟨a.x*a.x,a.y*a.y,a.z*a.z,a.x*a.y,a.x*a.z,a.y*a.z⟩ q
def cross (a b : Row R) (q : V R) :=
  dot ⟨2*a.x*b.x,2*a.y*b.y,2*a.z*b.z,
       a.x*b.y+a.y*b.x,a.x*b.z+a.z*b.x,a.y*b.z+a.z*b.y⟩ q
def bil (a b : Row R) (q : V R) :=
  dot ⟨a.x*b.x,a.y*b.y,a.z*b.z,
       a.x*b.y+a.y*b.x,a.x*b.z+a.z*b.x,a.y*b.z+a.z*b.y⟩ q

def sym (g : Rows R) (q : V R) : V R :=
  ⟨eval g.u q, eval g.v q, eval g.w q, cross g.u g.v q, cross g.u g.w q, cross g.v g.w q⟩
def dp (g : Rows R) (q : V R) : V R :=
  ⟨bil g.u g.u q, bil g.v g.v q, bil g.w g.w q,
   bil g.u g.v q, bil g.u g.w q, bil g.v g.w q⟩

def D (q : V R) : V R := ⟨q.a,q.b,q.c,2*q.d,2*q.e,2*q.f⟩
def N (q : V R) : V R := ⟨2*q.a,2*q.b,2*q.c,q.d,q.e,q.f⟩

theorem DN (q : V R) : D (N q) = scale 2 q ∧ N (D q) = scale 2 q := ⟨rfl,rfl⟩

theorem D_equivariant (g : Rows R) (q : V R) : D (dp g q) = sym g (D q) := by
  simp only [dp, D, sym, eval, cross, bil, dot, V.mk.injEq] <;> grind

theorem N_equivariant (g : Rows R) (q : V R) : N (sym g q) = dp g (N q) := by
  simp only [dp, N, sym, eval, cross, bil, dot, V.mk.injEq] <;> grind

theorem eval_comp (a : Row R) (h : Rows R) (q : V R) :
    eval (rowMul a h) q = eval a (sym h q) := by
  simp only [sym, rowMul, eval, cross, dot] <;> grind

theorem cross_comp (a b : Row R) (h : Rows R) (q : V R) :
    cross (rowMul a h) (rowMul b h) q = cross a b (sym h q) := by
  simp only [sym, rowMul, eval, cross, dot] <;> grind

theorem bil_comp (a b : Row R) (h : Rows R) (q : V R) :
    bil (rowMul a h) (rowMul b h) q = bil a b (dp h q) := by
  simp only [dp, rowMul, bil, dot] <;> grind

theorem sym_comp (g h : Rows R) (q : V R) : sym (mul g h) q = sym g (sym h q) := by
  simp only [mul, sym, eval_comp, cross_comp]

theorem dp_comp (g h : Rows R) (q : V R) : dp (mul g h) q = dp g (dp h q) := by
  simp only [mul, dp, bil_comp]

end Ternary

namespace Exterior

structure Row (R : Type) where
  x : R
  y : R
  z : R
  t : R

structure Rows (R : Type) where
  u : Row R
  v : Row R
  w : Row R
  s : Row R

def rowMul (a : Row R) (h : Rows R) : Row R :=
  ⟨a.x*h.u.x + a.y*h.v.x + a.z*h.w.x + a.t*h.s.x,
   a.x*h.u.y + a.y*h.v.y + a.z*h.w.y + a.t*h.s.y,
   a.x*h.u.z + a.y*h.v.z + a.z*h.w.z + a.t*h.s.z,
   a.x*h.u.t + a.y*h.v.t + a.z*h.w.t + a.t*h.s.t⟩
def mul (g h : Rows R) : Rows R :=
  ⟨rowMul g.u h, rowMul g.v h, rowMul g.w h, rowMul g.s h⟩

/-- Order 12, 13, 14, 23, 24, 34. -/
def wedge (a b : Row R) : V R :=
  ⟨a.x*b.y-a.y*b.x, a.x*b.z-a.z*b.x, a.x*b.t-a.t*b.x,
   a.y*b.z-a.z*b.y, a.y*b.t-a.t*b.y, a.z*b.t-a.t*b.z⟩
def act (g : Rows R) (q : V R) : V R :=
  ⟨dot (wedge g.u g.v) q, dot (wedge g.u g.w) q, dot (wedge g.u g.s) q,
   dot (wedge g.v g.w) q, dot (wedge g.v g.s) q, dot (wedge g.w g.s) q⟩
def pf (x : V R) := x.a*x.f - x.b*x.e + x.c*x.d
def polar (x y : V R) :=
  x.a*y.f + x.f*y.a - x.b*y.e - x.e*y.b + x.c*y.d + x.d*y.c
def det (g : Rows R) := polar (wedge g.u g.v) (wedge g.w g.s)

theorem minors (a b : Row R) (g : Rows R) (q : V R) :
    dot (wedge (rowMul a g) (rowMul b g)) q = dot (wedge a b) (act g q) := by
  simp only [act, dot, wedge, rowMul] <;> grind

theorem comp (g h : Rows R) (q : V R) : act (mul g h) q = act g (act h q) := by
  simp only [mul, act, minors]

theorem plucker (a b : Row R) : pf (wedge a b) = 0 := by
  simp only [pf, wedge] <;> grind

theorem pf_act (g : Rows R) (q : V R) : pf (act g q) = det g * pf q := by
  simp only [pf, act, dot, det, polar, wedge] <;> grind

theorem det_mul (g h : Rows R) : det (mul g h) = det g * det h := by
  let q : V R := ⟨1,0,0,0,0,1⟩
  have e : pf q = 1 := by simp only [pf, q] <;> grind
  have s := pf_act (mul g h) q
  rw [comp, pf_act, pf_act, e] at s
  grind

def dual (x : V R) : V R := ⟨x.f,-x.e,x.d,x.c,-x.b,x.a⟩

theorem dual_basis (x y : V R) :
    dual (dual x) = x ∧ polar x y = dot (dual x) y := by
  cases x
  simp only [dual, dot, polar, V.mk.injEq] <;> grind

theorem symplectic_line (g : Rows R) (u : R)
    (h : act g ⟨1,0,0,0,0,1⟩ = scale u ⟨1,0,0,0,0,1⟩) : det g = u*u := by
  have e := pf_act g ⟨1,0,0,0,0,1⟩
  rw [h] at e
  simp only [pf, scale] at e
  grind

end Exterior
end HigherRankShtuka.Six

/-! ## Intertwiners on endomorphisms
The relation is closed under linear combinations and products. Regularity
of the composite scalar is used on the initial domain, before reduction.
-/
namespace HigherRankShtuka.Order

open Lean.Grind HigherRankShtuka.Adjoint
universe u
variable {R : Type u} [CommRing R] {n : Nat}
variable {D N x x' y y' : Mat n R} {c : R}

def Matches (a b b' : Mat n R) : Prop := mm a b = mm b' a

theorem combine (hx : Matches D x x') (hy : Matches D y y') (t : R) :
    Matches D (diff x (scale t y)) (diff x' (scale t y')) := by
  unfold Matches at *
  rw [mm_diff_right, mm_scale_right, mm_diff_left, mm_scale_left, hx, hy]

theorem product (hx : Matches D x x') (hy : Matches D y y') :
    Matches D (mm x y) (mm x' y') := by
  unfold Matches at *
  rw [← mm_assoc, hx, mm_assoc, hy, mm_assoc]

theorem transfer (hx : Matches D x x') (hd : mm D N = scalar n c) :
    mm (mm D x) N = scale c x' := by
  rw [show mm D x = mm x' D from hx, mm_assoc, hd, mm_scalar]

theorem unique_target (hx : Matches D x x') (hy : Matches D x y')
    (hd : mm D N = scalar n c) (hc : ∀ a b : R, c*a = c*b → a = b) : x' = y' := by
  have h := (transfer hx hd).symm.trans (transfer hy hd)
  funext i j
  exact hc _ _ (congrFun (congrFun h i) j)

theorem unique_source (hx : Matches D x x') (hy : Matches D y x')
    (hn : mm N D = scalar n c) (hc : ∀ a b : R, c*a = c*b → a = b) : x = y := by
  have h : mm N (mm D x) = mm N (mm D y) :=
    congrArg (mm N) (Eq.trans hx (Eq.symm hy))
  rw [← mm_assoc, ← mm_assoc N D y, hn, scalar_mm, scalar_mm] at h
  funext i j
  exact hc _ _ (congrFun (congrFun h i) j)

theorem trace_scaled (hx : Matches D x x') (hd : mm D N = scalar n c)
    (hn : mm N D = scalar n c) : c * tr x = c * tr x' := by
  have h := congrArg tr (transfer hx hd)
  rw [tr_cyclic, ← mm_assoc, hn, scalar_mm, tr_scale, tr_scale] at h
  exact h

theorem trace_product (hx : Matches D x x') (hy : Matches D y y')
    (hd : mm D N = scalar n c) (hn : mm N D = scalar n c)
    (hc : ∀ a b : R, c*a = c*b → a = b) : tp x y = tp x' y' :=
  hc _ _ (trace_scaled (product hx hy) hd hn)

end HigherRankShtuka.Order

/-! ## Residue precision, order transport, and finite shears -/
namespace HigherRankShtuka.Precision

/-- In a Smith coordinate the multiplier is u*d with a unit u modulo b*d. -/
theorem smith_coordinate (b d u v w x y : Int) (hd : d ≠ 0)
    (hu : v*u = 1+w*(b*d)) :
    b*d ∣ u*d*x - u*d*y ↔ b ∣ x-y := by
  constructor
  · rintro ⟨k,hk⟩
    apply Int.dvd_of_mul_dvd_mul_left hd
    refine ⟨v*k-w*d*(x-y), ?_⟩
    have e : d*(x-y) = v*(u*d*x-u*d*y)-(v*u-1)*d*(x-y) := by grind
    rw [e, hk, hu]
    grind
  · rintro ⟨k,hk⟩
    exact ⟨u*k, by
      have e : u*d*x-u*d*y = u*d*(x-y) := by grind
      rw [e,hk]
      grind⟩

theorem collision (t u d p : Int) (ht : t ≠ 0) (hp : 1 < p) :
    t*d ∣ u*d*t ∧ ¬ t*p ∣ t := by
  refine ⟨⟨u,by grind⟩, ?_⟩
  rintro ⟨k,hk⟩
  have e : t*1 = t*(p*k) := by grind
  have h := Int.eq_of_mul_eq_mul_left ht e
  by_cases hc : k ≤ 0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ p) hc
    omega
  · have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ k) (by omega : 0 ≤ p)
    omega

theorem recovery {I J : Type} (D : (I → Int) → J → Int) (N : (J → Int) → I → Int)
    (b c : Int) (hc : c ≠ 0)
    (hN : ∀ x y : J → Int, (∀ j, c*b ∣ x j - y j) → ∀ i, c*b ∣ N x i - N y i)
    (inv : ∀ x i, N (D x) i = c*x i) (x y : I → Int) (h : ∀ j, c*b ∣ D x j - D y j) :
    ∀ i, b ∣ x i-y i := by
  intro i
  have e := hN (D x) (D y) h i
  rw [inv, inv, ← Int.mul_sub] at e
  exact Int.dvd_of_mul_dvd_mul_left hc e

theorem trace_right {A B T : Type} (mulA : A → A → A) (mulB : B → B → B)
    (trA : A → T) (trB : B → T) (e : A → B)
    (mult : ∀ x y, e (mulA x y) = mulB (e x) (e y))
    (trace : ∀ x, trB (e x) = trA x) (x : A) :
    (fun z => trB (mulB (e z) (e x))) = (fun z => trA (mulA z x)) := by
  funext z
  rw [← mult, trace]

end HigherRankShtuka.Precision

namespace HigherRankShtuka.Shear

variable {R : Type} [Lean.Grind.CommRing R]
def lower (p : R × R) := (p.1,p.2+p.1)
def upper (p : R × R) := (p.1+p.2,p.2)
def reflect (p : R × R) := (p.1,-p.2)

theorem swap_word (p : R × R) : upper p.swap = lower (reflect (upper p)) := by
  apply Prod.ext <;> simp only [upper, lower, reflect, Prod.swap] <;> grind

def along {X : Type} (f : X → R) (p : X × R) : X × R := (p.1,p.2 + f p.1)

theorem add {X : Type} (f g : X → R) (p : X × R) :
    along (fun x => f x + g x) p = along g (along f p) := by
  apply Prod.ext <;> simp only [along] <;> grind

theorem inverse {X : Type} (f : X → R) (p : X × R) :
    along (fun x => -f x) (along f p) = p := by
  apply Prod.ext <;> simp only [along] <;> grind

def readings (p : R × R) := (p.2,p.2-p.1)
def decode (p : R × R) := (p.1-p.2,p.1)

theorem chart (p : R × R) : decode (readings p) = p ∧ readings (decode p) = p := by
  constructor <;> apply Prod.ext <;> simp only [decode, readings] <;> grind

theorem digit_inverse (q l h : Int) :
    (1-q)*(l+q*h) = l+q*(h-l)-q*q*h := by grind

end HigherRankShtuka.Shear
