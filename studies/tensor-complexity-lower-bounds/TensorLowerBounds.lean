import Init

/-!
# Finite tensor certificates
Lean v4.37.1, verified: lake build RC=0 and leanchecker --fresh RC=0.

A rank bound is quantified over actual decompositions. A CP decomposition of
length r can have zero summands. A lower bound says every such r is at least
the claimed number. Matrices are tensors with singleton last index.
-/
namespace TensorLowerBounds

open Lean.Grind

universe u
abbrev Tensor (A B C : Type) (K : Type u) := A → B → C → K

variable {A B C D E : Type} {K : Type u} [Field K]
variable {r s n : Nat} {T U : Tensor A B C K}

def plus (T U : Tensor A B C K) : Tensor A B C K :=
  fun i j k => T i j k + U i j k

def pureTerm (a : A → K) (b : B → K) (c : C → K) : Tensor A B C K :=
  fun i j k => a i * b j * c k

inductive CP {A B C : Type} {K : Type u} [Field K] :
    Nat → Tensor A B C K → Prop where
  | nil : CP 0 (fun (_ : A) (_ : B) (_ : C) => (0 : K))
  | step {r : Nat} {T : Tensor A B C K} (a : A → K) (b : B → K) (c : C → K)
      (rest : CP r T) : CP (r + 1) (plus (pureTerm a b c) T)

def RankGE (n : Nat) (T : Tensor A B C K) : Prop :=
  ∀ {r}, CP r T → n ≤ r

theorem plus_zero_left (U : Tensor A B C K) :
    plus (fun (_ : A) (_ : B) (_ : C) => (0 : K)) U = U := by
  funext i j k
  simp only [plus, AddCommMonoid.zero_add]

theorem plus_assoc (T U V : Tensor A B C K) :
    plus (plus T U) V = plus T (plus U V) := by
  funext i j k
  simp only [plus, Semiring.add_assoc]

theorem pureTerm_zero_left (b : B → K) (c : C → K) (U : Tensor A B C K) :
    plus (pureTerm (fun _ => (0 : K)) b c) U = U := by
  funext i j k
  simp only [plus, pureTerm, Semiring.zero_mul, AddCommMonoid.zero_add]

theorem subadditive (h : CP r T) (g : CP s U) : CP (r + s) (plus T U) := by
  induction h with
  | nil =>
    rw [Nat.zero_add, plus_zero_left]
    exact g
  | @step m V a b c _ ih =>
    rw [show m + 1 + s = m + s + 1 by omega, plus_assoc]
    exact CP.step a b c ih

/-- A linear flattening costing d matrix terms on each simple tensor. -/
theorem flatten_cost (F : Tensor A B C K → Tensor D E Unit K) (d : Nat)
    (zero : F (fun _ _ _ => 0) = (fun _ _ _ => 0))
    (add : ∀ X Y, F (plus X Y) = plus (F X) (F Y))
    (one : ∀ a b c, CP d (F (pureTerm a b c))) (h : CP r T) :
    CP (r * d) (F T) := by
  induction h with
  | nil =>
    rw [Nat.zero_mul, zero]
    exact CP.nil
  | @step m V a b c _ ih =>
    rw [show (m + 1) * d = d + m * d from
      (Nat.succ_mul m d).trans (Nat.add_comm _ _), add]
    exact subadditive (one a b c) ih

def ordinary (T : Tensor A B C K) : Tensor A (B × C) Unit K :=
  fun i p _ => T i p.1 p.2

theorem ordinary_plus (T U : Tensor A B C K) :
    ordinary (plus T U) = plus (ordinary T) (ordinary U) := by
  funext i p t
  simp only [ordinary, plus]

theorem ordinary_pureTerm (a : A → K) (b : B → K) (c : C → K) :
    ordinary (pureTerm a b c) =
    pureTerm a (fun p : B × C => b p.1 * c p.2) (fun _ : Unit => (1 : K)) := by
  funext i p t
  simp only [ordinary, pureTerm, Semiring.mul_one, Semiring.mul_assoc]

theorem ordinary_cost (h : CP r T) : CP r (ordinary T) := by
  induction h with
  | nil => exact CP.nil
  | @step m V a b c _ ih =>
    rw [ordinary_plus, ordinary_pureTerm]
    exact CP.step a (fun p : B × C => b p.1 * c p.2) (fun _ : Unit => (1 : K)) ih

theorem ordinary_lower (h : RankGE n (ordinary T)) : RankGE n T := by
  intro k g
  exact h (ordinary_cost g)

/-! ## Substitution, with the surviving slices indexed by any given map. -/

def shear (T : Tensor A B C K) (p : A) (keep : D → A) (q : D → K) :
    Tensor D B C K :=
  fun i j k => T (keep i) j k - q i * T p j k

theorem shear_step (a : A → K) (b : B → K) (c : C → K) (V : Tensor A B C K)
    (p : A) (keep : D → A) (q : D → K) :
    shear (plus (pureTerm a b c) V) p keep q =
    plus (pureTerm (fun i => a (keep i) - q i * a p) b c) (shear V p keep q) := by
  funext i j k
  simp only [shear, plus, pureTerm]
  grind

theorem shear_zero (p : A) (keep : D → A) (q : D → K) :
    shear (fun (_ : A) (_ : B) (_ : C) => (0 : K)) p keep q =
    (fun (_ : D) (_ : B) (_ : C) => (0 : K)) := by
  funext i j k
  simp only [shear, Semiring.mul_zero, AddCommGroup.sub_self]

theorem shear_cost (h : CP r T) (p : A) (keep : D → A) (q : D → K) :
    CP r (shear T p keep q) := by
  induction h with
  | nil =>
    rw [shear_zero]
    exact CP.nil
  | @step m V a b c _ ih =>
    rw [shear_step]
    exact CP.step _ b c ih

/-- A nonzero pivot slice suffices. Search the decomposition until its first
nonzero pivot coefficient, then kill that summand in all surviving slices. -/
theorem substitution (h : CP r T) (p : A) (keep : D → A)
    (hne : T p ≠ (fun _ _ => 0)) :
    ∃ (q : D → K) (k : Nat), r = k + 1 ∧ CP k (shear T p keep q) := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | @step m V a b c hv ih =>
    by_cases ha : a p = 0
    · have hn : V p ≠ (fun _ _ => 0) := by
        intro e
        apply hne
        funext j k
        simp only [plus, pureTerm, ha, e, Semiring.zero_mul, Semiring.add_zero]
      obtain ⟨q, k, e, g⟩ := ih hn
      refine ⟨q, k + 1, congrArg Nat.succ e, ?_⟩
      rw [shear_step]
      exact CP.step _ b c g
    · let q : D → K := fun i => a (keep i) / a p
      refine ⟨q, m, rfl, ?_⟩
      have he : (fun i => a (keep i) - q i * a p) = (fun _ => (0 : K)) := by
        funext i
        exact (AddCommGroup.sub_eq_zero_iff).mpr (Field.div_mul_cancel ha).symm
      rw [shear_step, he, pureTerm_zero_left]
      exact shear_cost hv p keep q

/-! ## Independent rows and invertible minors. -/

def totalAux : (m : Nat) → (Fin m → K) → K
  | 0, _ => 0
  | m + 1, f => f 0 + totalAux m (fun i : Fin m => f i.succ)

def total (f : Fin n → K) : K := totalAux n f

theorem total_succ (f : Fin (n+1) → K) :
    total f = f 0 + total (fun i : Fin n => f i.succ) := rfl

theorem total_zero (m : Nat) : total (fun _ : Fin m => (0 : K)) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => rw [total_succ, ih, Semiring.add_zero]

def Independent (V : Tensor (Fin n) B C K) : Prop :=
  ∀ a : Fin n → K, (∀ j k, total (fun i => a i * V i j k) = 0) → ∀ i, a i = 0

theorem independent_substitution {V : Tensor (Fin (n+1)) B C K}
    (h : CP r V) (hi : Independent V) :
    ∃ (q : Fin n → K) (k : Nat), r = k + 1 ∧ CP k (shear V 0 Fin.succ q) := by
  apply substitution h 0 Fin.succ
  intro e
  have hz : ∀ j k, total (fun i : Fin (n+1) =>
      (if i = 0 then (1 : K) else 0) * V i j k) = 0 := by
    intro j k
    rw [total_succ]
    simp only [e, eq_self, ite_true, Fin.succ_ne_zero, ite_false, Semiring.mul_zero,
      Semiring.zero_mul, total_zero, Semiring.add_zero]
  have h0 := hi (fun i => if i = 0 then 1 else 0) hz 0
  exact Field.zero_ne_one (α := K) (by simpa only [eq_self, ite_true] using h0.symm)

/-- A dual system on selected rows certifies dimension. The elimination proof
also covers witnesses specified by sparse column operations. -/
theorem dual_bound (h : CP r T) (row : Fin n → A)
    (L : Fin n → (B → C → K) → K)
    (hz : ∀ j, L j (fun _ _ => 0) = 0)
    (hs : ∀ j (f g : B → C → K) (q : K),
      L j (fun b c => f b c - q * g b c) = L j f - q * L j g)
    (hit : ∀ i j, L j (T (row i)) = if i = j then 1 else 0) : n ≤ r := by
  induction n generalizing r T with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hn : T (row 0) ≠ (fun _ _ => 0) := by
      intro e
      have h0 := hit 0 0
      rw [e, hz, ite_eq_left rfl] at h0
      exact Field.zero_ne_one h0
    obtain ⟨q, k, e, g⟩ := substitution h (row 0) id hn
    rw [e]
    apply Nat.succ_le_succ
    refine ih g (fun i => row i.succ) (fun j => L j.succ)
      (fun j => hz j.succ) (fun j => hs j.succ) ?_
    intro i j
    change L j.succ (fun b c => T (row i.succ) b c -
      q (row i.succ) * T (row 0) b c) = _
    rw [hs j.succ (T (row i.succ)) (T (row 0)) (q (row i.succ)),
      hit, hit, ite_eq_right (Ne.symm (Fin.succ_ne_zero j))]
    simp only [Fin.succ_inj, Semiring.mul_zero, Ring.sub_eq_add_neg,
      AddCommGroup.neg_zero, Semiring.add_zero]

theorem dot_shear (f g w : Fin n → K) (q : K) :
    total (fun i => (f i - q * g i) * w i) =
    total (fun i => f i * w i) - q * total (fun i => g i * w i) := by
  induction n with
  | zero =>
    change (0 : K) = 0 - q * 0
    rw [Semiring.mul_zero, AddCommGroup.sub_self]
  | succ m ih =>
    simp only [total_succ]
    rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => w i.succ)]
    grind

/-- The selected ordinary flattening M has M N = I. -/
theorem minor_lower (row : Fin n → A) (col : Fin n → B × C)
    (N : Fin n → Fin n → K)
    (cert : ∀ i j, total (fun t => T (row i) (col t).1 (col t).2 * N t j) =
      if i = j then 1 else 0) : RankGE n T := by
  intro k h
  refine dual_bound h row
    (fun j f => total (fun t => f (col t).1 (col t).2 * N t j)) ?_ ?_ cert
  · intro j
    simp only [Semiring.zero_mul, total_zero]
  · intro j f g q
    exact dot_shear (fun t => f (col t).1 (col t).2)
      (fun t => g (col t).1 (col t).2) (fun t => N t j) q

/-- The constant input of unital multiplication gives an identity minor. -/
theorem unit_minor {V : Tensor (Fin n) B (Fin n) K} (e : B)
    (unitLaw : ∀ i j, V i e j = if i = j then 1 else 0) : RankGE n V := by
  intro k h
  exact dual_bound h id (fun j f => f e j) (fun _ => rfl)
    (fun _ _ _ _ => rfl) unitLaw

/-! ## Three-slice Koszul flattening -/

namespace Koszul

inductive Leg where | u | v | w
  deriving DecidableEq
open Leg

def triple (x y z : K) : Leg → K
  | u => x
  | v => y
  | w => z

/-- Input basis u,v,w and output basis uv,uw,vw. -/
def exterior (a : Leg → K) : Leg → Leg → K
  | u, u => -a v
  | u, v => a u
  | u, w => 0
  | v, u => -a w
  | v, v => 0
  | v, w => a u
  | w, u => 0
  | w, v => -a w
  | w, w => a v

theorem two_terms (a : Leg → K) :
    ∃ f g h k : Leg → K, ∀ i j, exterior a i j = f i * g j + h i * k j := by
  by_cases ha : a u = 0
  · refine ⟨triple (-a v) (-a w) 0, triple 1 0 0,
      triple 0 0 1, triple 0 (-a w) (a v), ?_⟩
    intro i j
    cases i <;> cases j <;> simp only [triple, exterior, ha] <;> grind
  · refine ⟨triple 1 0 (-(a w / a u)), triple (-a v) (a u) 0,
      triple 0 1 (a v / a u), triple (-a w) 0 (a u), ?_⟩
    intro i j
    have hv : a v / a u * a u = a v := Field.div_mul_cancel ha
    have hw : a w / a u * a u = a w := Field.div_mul_cancel ha
    have he : a w / a u * a v = a v / a u * a w := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      grind
    cases i <;> cases j <;>
      simp only [triple, exterior, Semiring.zero_mul, Semiring.mul_zero,
        Semiring.one_mul, Semiring.add_zero, AddCommMonoid.zero_add,
        Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg, AddCommGroup.neg_zero, hv, hw, he,
        AddCommGroup.add_neg_cancel]

def matrix (V : Tensor Leg B C K) : Tensor (Leg × B) (Leg × C) Unit K :=
  fun i j _ => exterior (fun l => V l i.2 j.2) i.1 j.1

theorem matrix_zero :
    matrix (fun (_ : Leg) (_ : B) (_ : C) => (0 : K)) = (fun _ _ _ => 0) := by
  funext i j t
  obtain ⟨i, b⟩ := i
  obtain ⟨j, c⟩ := j
  cases i <;> cases j <;> simp only [matrix, exterior, AddCommGroup.neg_zero]

theorem matrix_add (V W : Tensor Leg B C K) :
    matrix (plus V W) = plus (matrix V) (matrix W) := by
  funext i j t
  obtain ⟨i, b⟩ := i
  obtain ⟨j, c⟩ := j
  cases i <;> cases j <;> simp only [matrix, exterior, plus] <;> grind

theorem matrix_one (a : Leg → K) (b : B → K) (c : C → K) :
    CP 2 (matrix (pureTerm a b c)) := by
  obtain ⟨f, g, h, k, he⟩ := two_terms a
  let X := fun i : Leg × B => f i.1 * b i.2
  let Y := fun j : Leg × C => g j.1 * c j.2
  let Z := fun i : Leg × B => h i.1 * b i.2
  let W := fun j : Leg × C => k j.1 * c j.2
  let one := fun _ : Unit => (1 : K)
  have eqn : matrix (pureTerm a b c) =
      plus (pureTerm X Y one) (plus (pureTerm Z W one) (fun _ _ _ => 0)) := by
    funext i j t
    have e : matrix (pureTerm a b c) i j t =
        exterior a i.1 j.1 * b i.2 * c j.2 := by
      obtain ⟨i, p⟩ := i
      obtain ⟨j, q⟩ := j
      cases i <;> cases j <;> simp only [matrix, exterior, pureTerm] <;> grind
    rw [e, he]
    simp only [plus, pureTerm, X, Y, Z, W, one]
    grind
  rw [eqn]
  exact CP.step X Y one (CP.step Z W one CP.nil)

theorem matrix_cost {V : Tensor Leg B C K} (h : CP r V) :
    CP (r * 2) (matrix V) :=
  flatten_cost matrix 2 matrix_zero matrix_add matrix_one h

/-! ## Matrix multiplication of order two, in coordinates X, XY, Y -/

abbrev Cell := Bool × Bool
abbrev Index := Leg × Cell

def mm : Tensor Cell Cell Cell K := fun p q t =>
  if p.1 = q.1 ∧ p.2 = t.1 ∧ q.2 = t.2 then 1 else 0

/-- Select I, E₁₂, E₂₁ on the first factor. -/
def restrict (V : Tensor Cell B C K) : Tensor Leg B C K :=
  fun l b c => triple (V (false,false) b c + V (true,true) b c)
    (V (false,true) b c) (V (true,false) b c) l

theorem restrict_cost {V : Tensor Cell B C K} (h : CP r V) :
    CP r (restrict V) := by
  induction h with
  | nil =>
    have e : restrict (fun (_ : Cell) (_ : B) (_ : C) => (0 : K)) =
        (fun _ _ _ => 0) := by
      funext l b c
      cases l <;> simp only [restrict, triple, Semiring.add_zero]
    rw [e]
    exact CP.nil
  | @step m W a b c _ ih =>
    let x := triple (a (false,false) + a (true,true)) (a (false,true)) (a (true,false))
    have e : restrict (plus (pureTerm a b c) W) =
        plus (pureTerm x b c) (restrict W) := by
      funext l p q
      cases l <;> simp only [restrict, pureTerm, plus, triple, x] <;> grind
    rw [e]
    exact CP.step x b c ih

/-- Six inverse columns per right-input column. These formulas are integral. -/
def dual (j : Index) (f : Index → Unit → K) : K :=
  let b := j.2.2
  match j.1, j.2.1 with
  | u, false => -f (u,true,b) ()
  | u, true => f (v,true,b) ()
  | v, false => f (w,false,b) ()
  | v, true => -f (u,false,b) ()
  | w, false => f (w,true,b) () + f (u,false,b) ()
  | w, true => -f (v,false,b) () - f (u,true,b) ()

theorem dual_zero (j : Index) : dual j (fun _ _ => (0 : K)) = 0 := by
  obtain ⟨j, p, b⟩ := j
  cases j <;> cases p <;> simp only [dual] <;> grind

theorem dual_shear (j : Index) (f g : Index → Unit → K) (q : K) :
    dual j (fun i t => f i t - q * g i t) = dual j f - q * dual j g := by
  obtain ⟨j, p, b⟩ := j
  cases j <;> cases p <;> simp only [dual] <;> grind

set_option maxHeartbeats 1200000 in
theorem inverse_columns (i j : Index) :
    dual j (matrix (restrict (mm (K := K))) i) = if i = j then 1 else 0 := by
  obtain ⟨i, p, a⟩ := i
  obtain ⟨j, q, b⟩ := j
  cases i <;> cases p <;> cases j <;> cases q <;>
    simp [dual, matrix, exterior, restrict, triple, mm, Prod.mk.injEq, Semiring.add_zero,
      AddCommMonoid.zero_add, AddCommGroup.neg_zero, AddCommGroup.neg_neg,
      Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel, Ring.neg_add_cancel]

def index (i : Fin 12) : Index :=
  match i.val with
  | 0  => (u,false,false)
  | 1  => (u,false,true)
  | 2  => (u,true,false)
  | 3  => (u,true,true)
  | 4  => (v,false,false)
  | 5  => (v,false,true)
  | 6  => (v,true,false)
  | 7  => (v,true,true)
  | 8  => (w,false,false)
  | 9  => (w,false,true)
  | 10 => (w,true,false)
  | _  => (w,true,true)

set_option maxHeartbeats 600000 in
theorem index_eq : ∀ i j : Fin 12, index i = index j ↔ i = j := by decide

theorem full_minor : RankGE 12 (matrix (restrict (mm (K := K)))) := by
  intro k h
  refine dual_bound h index (fun j => dual (index j))
    (fun j => dual_zero (index j)) (fun j => dual_shear (index j)) ?_
  intro i j
  rw [inverse_columns]
  simp only [index_eq]

/-- This particular rank-two-per-summand flattening gives six. -/
theorem mm_lower : RankGE 6 (mm (K := K)) := by
  intro k h
  have hk : 12 ≤ k * 2 := full_minor (matrix_cost (restrict_cost h))
  omega

end Koszul

/-! ## Unital examples -/

def negacyclic (n : Nat) : Tensor (Fin (n+1)) (Fin (n+1)) (Fin (n+1)) K :=
  fun i j k =>
    if i.val + j.val < n+1 then
      if i.val + j.val = k.val then 1 else 0
    else
      if i.val + j.val - (n+1) = k.val then -1 else 0

theorem negacyclic_lower (n : Nat) : RankGE (n+1) (negacyclic (K := K) n) := by
  apply unit_minor (0 : Fin (n+1))
  intro i j
  simp only [negacyclic, Fin.val_zero, Nat.add_zero, i.isLt, ite_true, Fin.val_inj]

/-- Conjugation fixes the scalar basis vector and negates the others. -/
def conjugateSign (j : Nat) (z : K) : K := if j = 0 then z else -z

/-- Cayley-Dickson basis signs for (a,b)(c,d) = (ac - conj(d)b, da + b conj(c)). -/
def cdSign : Nat → Nat → Nat → K
  | 0, _, _ => 1
  | m+1, i, j =>
    if i < 2^m then
      if j < 2^m then cdSign m i j else cdSign m (j - 2^m) i
    else
      if j < 2^m then conjugateSign j (cdSign m (i - 2^m) j)
      else -conjugateSign (j - 2^m) (cdSign m (j - 2^m) (i - 2^m))

def cayleyDickson (m : Nat) : Tensor (Fin (2^m)) (Fin (2^m)) (Fin (2^m)) K :=
  fun i j k => if i.val ^^^ j.val = k.val then cdSign m i.val j.val else 0

theorem cdSign_zero (m i : Nat) : cdSign (K := K) m i 0 = 1 := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [cdSign, Nat.two_pow_pos, ite_true, conjugateSign, eq_self, ih, ite_self]

theorem cayleyDickson_lower (m : Nat) : RankGE (2^m) (cayleyDickson (K := K) m) := by
  apply unit_minor (⟨0, Nat.two_pow_pos m⟩ : Fin (2^m))
  intro i j
  simp only [cayleyDickson, Nat.xor_zero, cdSign_zero, Fin.val_inj]

theorem quaternion_lower : RankGE 4 (cayleyDickson (K := K) 2) :=
  cayleyDickson_lower 2

theorem octonion_lower : RankGE 8 (cayleyDickson (K := K) 3) :=
  cayleyDickson_lower 3

/-! ## Filtration height and exceptional terms

The sums below are over a finite set of probes and a decomposition with r
summands. Clear common denominators before using the integer bounds.
-/

namespace Height

def sumAux : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m+1, f => f 0 + sumAux m (fun i : Fin m => f i.succ)

def sum (f : Fin n → Nat) : Nat := sumAux n f

theorem sum_succ (f : Fin (n+1) → Nat) :
    sum f = f 0 + sum (fun i : Fin n => f i.succ) := rfl

theorem sum_zero (m : Nat) : sum (fun _ : Fin m => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_succ, ih]

theorem sum_mono (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) : sum f ≤ sum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [sum_succ, sum_succ]
    exact Nat.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

theorem sum_add (f g : Fin n → Nat) : sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sum_succ]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sum_scale (q : Nat) (f : Fin n → Nat) : q * sum f = sum (fun i => q * f i) := by
  induction n with
  | zero => exact Nat.mul_zero q
  | succ m ih =>
    simp only [sum_succ, Nat.mul_add]
    rw [ih (fun i => f i.succ)]

theorem sum_const (m a : Nat) : sum (fun _ : Fin m => a) = m * a := by
  induction m with
  | zero => exact (Nat.zero_mul a).symm
  | succ m ih =>
    rw [sum_succ, ih, Nat.succ_mul, Nat.add_comm a]

theorem sum_swap (f : Fin n → Fin r → Nat) :
    sum (fun i => sum (fun j => f i j)) = sum (fun j => sum (fun i => f i j)) := by
  induction n with
  | zero => exact (sum_zero r).symm
  | succ m ih =>
    simp only [sum_succ]
    rw [ih (fun i j => f i.succ j)]
    exact (sum_add (fun j => f 0 j) (fun j => sum (fun i : Fin m => f i.succ j))).symm

/-- One local rank estimate from a regular part and exceptional terms. -/
theorem local_bound {g δ e d : Nat} (hd : RankGE d (plus T U))
    (regular : CP (g + δ) T) (bad : CP e U) : d - g ≤ δ + e := by
  have h := hd (subadditive regular bad)
  omega

/-- H pays for the weighted excess dimension δ at all probes. Each of the
r summands carries exceptional mass at most b. -/
theorem aggregate (w d g δ : Fin n → Nat) (e : Fin n → Fin r → Nat)
    {H b : Nat} (probe : ∀ i, d i - g i ≤ δ i + sum (e i))
    (height : sum (fun i => w i * δ i) ≤ H)
    (budget : ∀ j, sum (fun i => w i * e i j) ≤ b) :
    sum (fun i => w i * (d i - g i)) ≤ H + r * b := by
  have hp := sum_mono (fun i => w i * (d i - g i))
    (fun i => w i * (δ i + sum (e i))) (fun i => Nat.mul_le_mul_left _ (probe i))
  simp only [Nat.mul_add, sum_add, sum_scale] at hp
  rw [sum_swap (fun i j => w i * e i j)] at hp
  have he := sum_mono (fun j => sum (fun i => w i * e i j)) (fun _ => b) budget
  rw [sum_const] at he
  exact Nat.le_trans hp (Nat.add_le_add height he)

/-- Squared height comparison, with natural subtraction for the positive part. -/
theorem height_rank {D H r b m s U : Nat} (demand : D ≤ H + r * b)
    (scale : m * m * H * H ≤ s * s * U) :
    m * m * (D - r * b) * (D - r * b) ≤ s * s * U := by
  have hd : D - r * b ≤ H := by omega
  exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left (m * m) hd) hd) scale

theorem weighted_height_rank (w d g δ : Fin n → Nat) (e : Fin n → Fin r → Nat)
    {H b m s U : Nat} (probe : ∀ i, d i - g i ≤ δ i + sum (e i))
    (height : sum (fun i => w i * δ i) ≤ H)
    (budget : ∀ j, sum (fun i => w i * e i j) ≤ b)
    (scale : m * m * H * H ≤ s * s * U) :
    let D := sum (fun i => w i * (d i - g i))
    m * m * (D - r * b) * (D - r * b) ≤ s * s * U :=
  height_rank (aggregate w d g δ e probe height budget) scale

end Height
end TensorLowerBounds
