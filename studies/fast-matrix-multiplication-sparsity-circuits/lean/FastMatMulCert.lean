import Init

/-!
# Finite tensor certificates

A decomposition is a list of triples of linear forms. The rank of a
representable tensor is the minimum length of such a list. Indices can have
any type. Coefficient identities keep the factors in the order U,V,W.
The factorwise Kronecker construction uses commutative coefficients.
-/

namespace FastMatMulCert

open Lean.Grind
open Semiring

abbrev ZMod2 := Fin 2
example : CommRing Int := inferInstance
example : CommRing Rat := inferInstance
example : CommRing ZMod2 := inferInstance

variable {R I J K I' J' K' X Y : Type}

abbrev Tensor (I J K R : Type) := I → J → K → R

structure Term (I J K R : Type) where
  u : I → R
  v : J → R
  w : K → R

abbrev Scheme (I J K R : Type) := List (Term I J K R)

section Basic

variable [Ring R]

def total : List X → (X → R) → R
  | [], _ => 0
  | a :: xs, f => f a + total xs f

theorem total_append (xs ys : List X) (f : X → R) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp only [List.nil_append, total, AddCommMonoid.zero_add]
  | cons a xs ih => simp only [List.cons_append, total, ih, add_assoc]

theorem total_map (xs : List X) (g : X → Y) (f : Y → R) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs <;> simp_all only [List.map_nil, List.map_cons, total]

theorem total_zero (xs : List X) : total xs (fun _ => (0 : R)) = 0 := by
  induction xs <;> simp_all only [total, add_zero]

theorem total_add (xs : List X) (f g : X → R) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp only [total, add_zero]
  | cons x xs ih =>
    simp only [total, ih, add_assoc]
    rw [AddCommMonoid.add_left_comm (g x)]

theorem total_mul (xs : List X) (f : X → R) (c : R) :
    total xs (fun x => f x * c) = total xs f * c := by
  induction xs <;> simp_all only [total, right_distrib, zero_mul]

theorem mul_total (xs : List X) (c : R) (f : X → R) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs <;> simp_all only [total, left_distrib, mul_zero]

def value (D : Scheme I J K R) : Tensor I J K R :=
  fun i j k => total D (fun a => a.u i * a.v j * a.w k)

def Exact (D : Scheme I J K R) (T : Tensor I J K R) : Prop := value D = T

def RankLE (T : Tensor I J K R) (r : Nat) : Prop :=
  ∃ D : Scheme I J K R, Exact D T ∧ D.length ≤ r

def plus (A B : Tensor I J K R) : Tensor I J K R :=
  fun i j k => A i j k + B i j k

theorem value_append (D E : Scheme I J K R) :
    value (D ++ E) = plus (value D) (value E) := by
  funext i j k
  exact total_append D E _

theorem RankLE.add {A B : Tensor I J K R} {r s : Nat}
    (hA : RankLE A r) (hB : RankLE B s) : RankLE (plus A B) (r + s) := by
  obtain ⟨D, rfl, hD⟩ := hA
  obtain ⟨E, rfl, hE⟩ := hB
  exact ⟨D ++ E, value_append D E, List.length_append ▸ Nat.add_le_add hD hE⟩

/-- A flip on the shared first factor in arbitrary surrounding context. -/
theorem flip_invariant (before after : Scheme I J K R)
    (a : I → R) (b d : J → R) (c e : K → R) :
    value (before ++ [⟨a, b, c⟩, ⟨a, d, e⟩] ++ after) =
    value (before ++ [⟨a, fun j => b j + d j, c⟩, ⟨a, d, fun k => e k - c k⟩] ++ after) := by
  funext i j k
  simp only [value, total_append, total, add_zero, Ring.sub_eq_add_neg, left_distrib,
    right_distrib, Ring.mul_neg, add_assoc]
  rw [AddCommMonoid.add_left_comm (a i * d j * c k),
      ← add_assoc (a i * d j * c k), AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add]

/-- Splitting the second first-mode factor and flipping the shared part gives
the two-to-three transition used to leave a fixed-length component. -/
theorem plus_transition (a f : I → R) (b d : J → R) (c e : K → R) :
    value [⟨a, b, c⟩, ⟨f, d, e⟩] =
    value [⟨a, fun j => b j + d j, c⟩, ⟨a, d, fun k => e k - c k⟩,
           ⟨fun i => f i - a i, d, e⟩] := by
  refine Eq.trans ?_ (flip_invariant [] [⟨fun i => f i - a i, d, e⟩] a b d c e)
  funext i j k
  simp only [List.nil_append, List.cons_append, total, value,
    add_zero, Ring.sub_eq_add_neg, right_distrib, Ring.neg_mul]
  rw [AddCommMonoid.add_left_comm (a i * d j * e k), AddCommGroup.add_neg_cancel, add_zero]

def Representable (T : Tensor I J K R) : Prop := ∃ r, RankLE T r

private theorem least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases q : ∃ m, m < n ∧ P m
    · obtain ⟨m, hmn, hm⟩ := q
      exact ih m hmn hm
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_gt (fun lt => q ⟨m, lt, hm⟩)⟩

noncomputable def rank (T : Tensor I J K R) (h : Representable T) : Nat :=
  Classical.choose (least (P := RankLE T) h)

theorem rank_witness {T : Tensor I J K R} (h : Representable T) : RankLE T (rank T h) :=
  (Classical.choose_spec (least (P := RankLE T) h)).1

theorem rank_min {T : Tensor I J K R} (h : Representable T) {s : Nat} (hs : RankLE T s) :
    rank T h ≤ s :=
  (Classical.choose_spec (least (P := RankLE T) h)).2 s hs

theorem Representable.add {A B : Tensor I J K R}
    (hA : Representable A) (hB : Representable B) : Representable (plus A B) :=
  ⟨_, (rank_witness hA).add (rank_witness hB)⟩

theorem rank_subadditive {A B : Tensor I J K R}
    (hA : Representable A) (hB : Representable B) :
    rank (plus A B) (hA.add hB) ≤ rank A hA + rank B hB :=
  rank_min _ ((rank_witness hA).add (rank_witness hB))

end Basic

section Product

variable [CommRing R]

def kron (A : Tensor I J K R) (B : Tensor I' J' K' R) :
    Tensor (I × I') (J × J') (K × K') R :=
  fun i j k => A i.1 j.1 k.1 * B i.2 j.2 k.2

def pair (a : Term I J K R) (b : Term I' J' K' R) :
    Term (I × I') (J × J') (K × K') R :=
  ⟨fun i => a.u i.1 * b.u i.2, fun j => a.v j.1 * b.v j.2, fun k => a.w k.1 * b.w k.2⟩

def product (D : Scheme I J K R) (E : Scheme I' J' K' R) :
    Scheme (I × I') (J × J') (K × K') R :=
  D.flatMap (fun a => E.map (pair a))

theorem product_length (D : Scheme I J K R) (E : Scheme I' J' K' R) :
    (product D E).length = D.length * E.length := by
  unfold product
  induction D with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons a D ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem product_value (D : Scheme I J K R) (E : Scheme I' J' K' R) :
    value (product D E) = kron (value D) (value E) := by
  funext i j k
  simp only [value, product, kron]
  induction D with
  | nil => simp only [List.flatMap_nil, total, zero_mul]
  | cons a D ih =>
    rw [List.flatMap_cons, total_append, ih]
    rw [total, right_distrib, total_map]
    congr 1
    rw [← mul_total]
    simp only [pair, mul_assoc, CommSemiring.mul_left_comm]

theorem RankLE.kron {A : Tensor I J K R} {B : Tensor I' J' K' R} {r s : Nat}
    (hA : RankLE A r) (hB : RankLE B s) : RankLE (kron A B) (r * s) := by
  obtain ⟨D, rfl, hD⟩ := hA
  obtain ⟨E, rfl, hE⟩ := hB
  refine ⟨product D E, product_value D E, ?_⟩
  rw [product_length]
  exact Nat.mul_le_mul hD hE

theorem Representable.kron {A : Tensor I J K R} {B : Tensor I' J' K' R}
    (hA : Representable A) (hB : Representable B) : Representable (kron A B) :=
  ⟨_, (rank_witness hA).kron (rank_witness hB)⟩

theorem rank_submultiplicative {A : Tensor I J K R} {B : Tensor I' J' K' R}
    (hA : Representable A) (hB : Representable B) :
    rank (kron A B) (hA.kron hB) ≤ rank A hA * rank B hB :=
  rank_min _ ((rank_witness hA).kron (rank_witness hB))

end Product

section Evaluation

variable [Ring R]

def contract (T : Tensor I J K R) (xs : List I) (ys : List J)
    (x : I → R) (y : J → R) (k : K) : R :=
  total xs (fun i => total ys (fun j => T i j k * (x i * y j)))

def run (D : Scheme I J K R) (xs : List I) (ys : List J)
    (x : I → R) (y : J → R) (k : K) : R :=
  total D (fun a => total xs (fun i => a.u i * x i) * total ys (fun j => a.v j * y j) * a.w k)

/-- Only the second and third coefficients move past inputs. -/
def Central (D : Scheme I J K R) : Prop :=
  ∀ a ∈ D, (∀ j (z : R), a.v j * z = z * a.v j) ∧ (∀ k (z : R), a.w k * z = z * a.w k)

theorem run_eq_contract {D : Scheme I J K R} {T : Tensor I J K R}
    (h : Exact D T) (hc : Central D) (xs : List I) (ys : List J)
    (x : I → R) (y : J → R) (k : K) :
    run D xs ys x y k = contract T xs ys x y k := by
  cases h
  simp only [run, contract, value]
  induction D with
  | nil => simp only [total, zero_mul, total_zero]
  | cons a D ih =>
    have ha := hc a (List.mem_cons.mpr (.inl rfl))
    have hd : Central D := fun b hb => hc b (List.mem_cons.mpr (.inr hb))
    simp only [total, ih hd, right_distrib]
    simp only [total_add]
    congr 1
    rw [← total_mul, ← total_mul]
    congr 1
    funext i
    rw [← mul_total, ← total_mul]
    congr 1
    funext j
    rw [mul_assoc (a.u i * a.v j), ha.2 k]
    simp only [mul_assoc]
    rw [← mul_assoc (a.v j) (x i), ha.1 j (x i), mul_assoc]

attribute [local instance] Ring.intCast

def extend (D : Scheme I J K Int) : Scheme I J K R :=
  D.map (fun a => ⟨fun i => ↑(a.u i), fun j => ↑(a.v j), fun k => ↑(a.w k)⟩)

theorem extend_central (D : Scheme I J K Int) : Central (extend (R := R) D) := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact ⟨fun _ _ => Ring.intCast_mul_comm _ _, fun _ _ => Ring.intCast_mul_comm _ _⟩

theorem extend_value (D : Scheme I J K Int) (i : I) (j : J) (k : K) :
    value (extend (R := R) D) i j k = ↑(value D i j k) := by
  simp only [extend, value, total_map]
  induction D <;> simp_all only [total, Ring.intCast_zero, Ring.intCast_add, Ring.intCast_mul]

theorem total_pairs (xs : List X) (ys : List Y) (f : X × Y → R) :
    total (xs.flatMap fun x => ys.map fun y => (x, y)) f =
      total xs (fun x => total ys (fun y => f (x, y))) := by
  induction xs <;> simp_all only [List.flatMap_nil, List.flatMap_cons, total, total_append, total_map]

private theorem sum_select [DecidableEq X] (xs : List X) (hn : xs.Nodup) (a : X) (f : X → R) :
    total xs (fun x => if x = a then f x else 0) = if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hn
    rw [total, ih hd]
    by_cases e : x = a
    · subst x
      simp only [hx, List.mem_cons, true_or, ite_true, ite_false, add_zero]
    · simp [e, Ne.symm e, AddCommMonoid.zero_add]

theorem select (n : Nat) (a : Fin n) (f : Fin n → R) :
    total (List.finRange n) (fun x => if x = a then f x else 0) = f a := by
  rw [sum_select _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange a)]

/-- A finite pair of input index sets suffices for rank to be defined. -/
theorem finite_representable {a b : Nat} (T : Tensor (Fin a) (Fin b) K R) :
    Representable T := by
  let ds := (List.finRange a).flatMap fun i => (List.finRange b).map fun j => (i, j)
  let atom : Fin a × Fin b → Term (Fin a) (Fin b) K R :=
    fun z => ⟨fun i => if z.1 = i then 1 else 0, fun j => if z.2 = j then 1 else 0, T z.1 z.2⟩
  refine ⟨(ds.map atom).length, ds.map atom, ?_, Nat.le_refl _⟩
  funext i j k
  have point (r : Fin a) (s : Fin b) :
      (if r = i then (1 : R) else 0) * (if s = j then 1 else 0) * T r s k =
      if s = j then (if r = i then T r s k else 0) else 0 := by
    by_cases hi : r = i <;> by_cases hj : s = j <;>
      simp only [hi, hj, ite_true, ite_false, zero_mul, one_mul]
  simp only [value, total_map, ds, total_pairs, atom, point, select]

end Evaluation

abbrev Pos (n m : Nat) := Fin n × Fin m

def positions (n m : Nat) : List (Pos n m) :=
  (List.finRange n).flatMap fun i => (List.finRange m).map fun j => (i, j)

def mm [Ring R] (n m p : Nat) : Tensor (Pos n m) (Pos m p) (Pos n p) R :=
  fun i j k => if i.1 = k.1 ∧ j.1 = i.2 ∧ j.2 = k.2 then 1 else 0

variable {n m p : Nat}

abbrev Algorithm (n m p : Nat) := Scheme (Pos n m) (Pos m p) (Pos n p) Int

section Matrix

variable [Ring R]

theorem contract_mm (x : Pos n m → R) (y : Pos m p → R) (k : Pos n p) :
    contract (mm n m p) (positions n m) (positions m p) x y k =
    total (List.finRange m) (fun t => x (k.1, t) * y (t, k.2)) := by
  simp only [contract, positions, total_pairs, mm]
  have step (i : Fin n) (a : Fin m) (b : Fin m) (j : Fin p) :
      (if i = k.1 ∧ b = a ∧ j = k.2 then (1 : R) else 0) * (x (i, a) * y (b, j)) =
      if j = k.2 then (if b = a then (if i = k.1 then x (i, a) * y (b, j) else 0) else 0) else 0 := by
    by_cases ei : i = k.1 <;> by_cases eb : b = a <;> by_cases ej : j = k.2 <;>
      simp only [ei, eb, ej, and_true, and_false, ite_true, ite_false,
        zero_mul, one_mul]
  simp only [step, select]
  have last (i : Fin n) :
      total (List.finRange m) (fun a => if i = k.1 then x (i, a) * y (a, k.2) else 0) =
      if i = k.1 then total (List.finRange m) (fun a => x (i, a) * y (a, k.2)) else 0 := by
    by_cases e : i = k.1 <;> simp only [e, ite_true, ite_false, total_zero]
  simp only [last, select]

theorem extend_mm {D : Algorithm n m p} (h : Exact D (mm n m p)) :
    Exact (extend (R := R) D) (mm n m p) := by
  funext i j k
  rw [extend_value, show value D = mm n m p from h]
  unfold mm
  split <;> simp only [Ring.intCast_zero, Ring.intCast_one]

theorem RankLE.extend_mm {r : Nat} (h : RankLE (R := Int) (mm n m p) r) :
    RankLE (R := R) (mm n m p) r := by
  obtain ⟨D, hD, hlen⟩ := h
  refine ⟨extend D, FastMatMulCert.extend_mm hD, ?_⟩
  simpa only [extend, List.length_map] using hlen

/-- Integer coefficient equality yields a matrix product over every ring,
including rings with noncommuting inputs. -/
theorem matrix_identity {D : Algorithm n m p} (h : Exact D (mm n m p))
    (x : Pos n m → R) (y : Pos m p → R) (k : Pos n p) :
    run (extend D) (positions n m) (positions m p) x y k =
    total (List.finRange m) (fun t => x (k.1, t) * y (t, k.2)) := by
  rw [run_eq_contract (extend_mm h) (extend_central D), contract_mm]

end Matrix

/-! ## Row-major certificates -/

def entry (v : List Int) (i : Pos n m) : Int := v.getD (i.1.val * m + i.2.val) 0

def term (u v w : List Int) (_hu : u.length = n*m := by decide)
    (_hv : v.length = m*p := by decide) (_hw : w.length = n*p := by decide) :
    Term (Pos n m) (Pos m p) (Pos n p) Int :=
  ⟨entry u, entry v, entry w⟩

theorem exhaustive (D : Algorithm n m p)
    (h : ∀ (i : Fin n) (a b : Fin m) (j : Fin p) (s : Fin n) (t : Fin p),
      value D (i, a) (b, j) (s, t) = mm n m p (i, a) (b, j) (s, t)) :
    Exact D (mm n m p) := by
  funext x y z
  exact h x.1 x.2 y.1 y.2 z.1 z.2

def supportSize (D : Algorithm n m p) : Nat :=
  (D.map fun a =>
    ((positions n m).filter fun i => a.u i != 0).length +
    ((positions m p).filter fun j => a.v j != 0).length +
    ((positions n p).filter fun k => a.w k != 0).length).sum

def ternary (D : Algorithm n m p) : Bool :=
  D.all fun a =>
    (positions n m).all (fun i => (a.u i).natAbs ≤ 1) &&
    (positions m p).all (fun j => (a.v j).natAbs ≤ 1) &&
    (positions n p).all (fun k => (a.w k).natAbs ≤ 1)

def strassen : Algorithm 2 2 2 := [
  term [1,0,0,1] [1,0,0,1] [1,0,0,1],
  term [0,0,1,1] [1,0,0,0] [0,0,1,-1],
  term [1,0,0,0] [0,1,0,-1] [0,1,0,1],
  term [0,0,0,1] [-1,0,1,0] [1,0,1,0],
  term [1,1,0,0] [0,0,0,1] [-1,1,0,0],
  term [-1,0,1,0] [1,1,0,0] [0,0,0,1],
  term [0,1,0,-1] [0,0,1,1] [1,0,0,0]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem strassen_exact : Exact strassen (mm 2 2 2) := by
  apply exhaustive
  decide +kernel

theorem strassen_rank : RankLE (R := Int) (mm 2 2 2) 7 :=
  ⟨strassen, strassen_exact, by decide⟩

theorem strassen_cost : strassen.length = 7 ∧ supportSize strassen = 36 ∧ ternary strassen := by
  decide +kernel

theorem strassen_identity [Ring R] (x y : Pos 2 2 → R) (k : Pos 2 2) :
    run (extend strassen) (positions 2 2) (positions 2 2) x y k =
    total (List.finRange 2) (fun t => x (k.1, t) * y (t, k.2)) :=
  matrix_identity strassen_exact x y k

/-- Column shear of the 17-addition seed for format 2 by 2 by 3.
For each row, add V column zero to V column one and subtract W column
one from W column zero. The support reduction is local to that seed. -/
def sparse223 : Algorithm 2 2 3 := [
  term [1,-1,-1,0] [1,0,0,1,1,0] [0,-1,0,-1,0,0],
  term [0,0,0,1] [0,0,0,0,0,1] [0,0,0,0,0,1],
  term [1,0,0,0] [0,0,1,0,0,0] [0,0,1,0,0,0],
  term [1,-1,-1,1] [0,0,0,1,1,0] [0,0,0,1,0,0],
  term [1,-1,0,0] [1,0,0,0,0,0] [1,0,0,1,0,0],
  term [1,0,-1,0] [1,1,0,1,1,0] [0,1,0,0,0,0],
  term [0,0,1,0] [0,1,0,0,0,0] [0,1,0,0,1,0],
  term [0,0,1,0] [0,0,1,0,0,0] [0,0,0,0,0,1],
  term [0,0,0,1] [0,0,0,0,1,0] [0,0,0,-1,1,0],
  term [0,1,0,0] [1,0,0,1,0,0] [1,-1,0,0,0,0],
  term [0,1,0,0] [0,0,0,0,0,1] [0,0,1,0,0,0]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem sparse223_exact : Exact sparse223 (mm 2 2 3) := by
  apply exhaustive
  decide +kernel

theorem sparse223_rank : RankLE (R := Int) (mm 2 2 3) 11 :=
  ⟨sparse223, sparse223_exact, by decide⟩

theorem sparse223_cost :
    sparse223.length = 11 ∧ supportSize sparse223 = 52 ∧ ternary sparse223 := by
  decide +kernel

theorem sparse223_identity [Ring R] (x : Pos 2 2 → R) (y : Pos 2 3 → R) (k : Pos 2 3) :
    run (extend sparse223) (positions 2 2) (positions 2 3) x y k =
    total (List.finRange 2) (fun t => x (k.1, t) * y (t, k.2)) :=
  matrix_identity sparse223_exact x y k

def sparse335 : Algorithm 3 3 5 := [
  term [1,0,0,0,0,0,0,0,0] [-1,0,0,0,0,-1,0,0,0,0,1,0,0,0,0] [-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
  term [-1,0,0,-1,0,0,0,0,0] [1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0] [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
  term [-1,0,0,0,-1,0,0,0,0] [0,0,0,0,1,1,0,0,0,0,-1,0,0,0,0] [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0],
  term [0,0,1,0,-1,0,0,0,0] [0,0,0,0,0,0,0,0,1,0,-1,0,0,0,1] [0,0,0,0,1,0,0,0,-1,0,0,0,0,0,0],
  term [0,0,0,0,1,1,-1,0,-1] [0,0,0,0,1,0,0,0,0,0,-1,0,0,0,0] [0,0,0,0,0,-1,0,0,0,-1,0,0,0,0,-1],
  term [0,0,0,1,0,1,-1,0,-1] [0,1,1,0,0,0,0,0,0,0,0,0,0,0,0] [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
  term [0,0,0,0,1,0,0,0,0] [0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,1] [0,0,0,0,1,0,1,0,0,-1,0,0,0,0,0],
  term [0,0,0,0,1,1,0,0,-1] [0,0,0,0,1,0,1,1,0,1,0,0,0,0,-1] [0,0,0,0,0,0,1,0,0,0,0,0,0,0,1],
  term [0,0,0,0,0,0,-1,0,0] [-1,0,0,0,0,-1,0,0,0,0,1,0,0,0,0] [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
  term [0,0,0,0,1,1,0,-1,-1] [0,0,0,0,0,0,1,1,0,1,0,0,0,0,0] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
  term [0,1,0,0,1,0,0,0,0] [0,0,0,0,0,-1,0,0,1,1,0,0,0,0,0] [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  term [0,1,1,0,0,0,0,0,0] [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0] [0,0,0,1,-1,0,0,0,0,0,0,0,0,-1,0],
  term [0,0,0,0,1,1,0,0,0] [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1] [0,0,0,0,0,0,0,0,-1,1,0,0,0,0,1],
  term [0,0,1,0,0,1,0,0,0] [0,0,0,0,0,0,0,0,0,0,-1,0,1,1,1] [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
  term [0,1,1,0,0,0,-1,1,0] [0,0,0,1,0,0,0,0,0,0,1,0,0,0,0] [1,0,0,0,1,0,0,0,0,0,0,0,0,-1,0],
  term [1,0,1,0,0,0,0,0,0] [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0] [-1,0,-1,1,-1,0,0,0,0,0,0,0,0,0,0],
  term [0,1,1,0,0,0,0,1,0] [0,0,0,-1,0,0,0,0,-1,0,0,1,0,1,0] [0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0],
  term [0,0,0,0,0,0,-1,1,0] [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0] [-1,0,0,0,-1,0,0,0,0,0,1,0,0,0,0],
  term [0,0,0,0,0,0,1,0,1] [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0] [0,0,0,0,0,1,0,0,0,1,1,0,0,-1,1],
  term [0,0,0,0,0,0,0,1,0] [0,0,0,0,0,0,1,1,0,0,0,0,0,0,0] [0,-1,0,0,0,0,0,0,0,0,0,1,0,0,-1],
  term [0,0,0,1,0,1,0,0,-1] [0,1,1,0,0,0,0,0,0,0,0,0,-1,0,0] [0,0,0,0,0,0,1,0,0,0,0,0,1,0,0],
  term [0,0,1,-1,0,0,0,0,0] [0,0,0,1,0,0,0,0,0,0,0,0,1,0,0] [0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0],
  term [-1,1,0,0,0,0,0,1,0] [0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0] [0,-1,0,0,0,0,0,0,0,0,0,1,-1,0,0],
  term [-1,1,0,0,0,0,-1,1,0] [0,0,0,-1,0,1,0,0,0,0,-1,0,0,0,0] [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  term [0,0,0,1,0,1,-1,0,-1] [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0] [0,0,0,0,0,-1,0,0,0,-1,0,0,0,0,0],
  term [0,1,1,0,0,0,0,1,1] [0,0,0,0,0,0,0,0,0,0,1,1,0,1,0] [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
  term [0,0,0,0,0,0,0,0,1] [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] [0,0,0,0,0,0,1,0,0,0,0,1,0,-1,0],
  term [0,0,0,0,0,1,0,0,-1] [0,-1,-1,0,-1,0,-1,-1,0,-1,0,1,1,0,1] [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
  term [0,0,0,1,0,1,0,0,0] [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0] [0,0,0,0,0,0,0,1,-1,0,0,0,1,0,0],
  term [-1,1,0,0,0,0,-1,1,0] [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0] [0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0],
  term [-1,0,0,-1,0,0,0,0,0] [0,0,-1,-1,0,0,0,-1,0,0,0,0,0,0,0] [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
  term [0,0,0,-1,0,0,0,0,0] [0,0,-1,0,0,0,0,-1,0,0,0,0,1,0,0] [0,0,-1,0,0,0,-1,1,0,0,0,0,0,0,0],
  term [0,1,0,0,0,0,0,1,0] [0,-1,0,-1,0,0,-1,0,-1,0,0,1,0,1,0] [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  term [0,0,1,0,0,0,0,0,0] [0,0,0,-1,0,0,0,0,-1,0,0,0,0,1,0] [0,-1,0,1,0,0,0,0,-1,0,0,0,0,0,0],
  term [1,-1,0,0,0,0,0,0,0] [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0] [0,1,-1,0,0,0,0,0,0,0,0,-1,1,0,0],
  term [0,0,0,1,-1,0,0,0,0] [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0] [0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem sparse335_exact : Exact sparse335 (mm 3 3 5) := by
  apply exhaustive
  decide +kernel

theorem sparse335_rank : RankLE (R := Int) (mm 3 3 5) 36 :=
  ⟨sparse335, sparse335_exact, by decide⟩

set_option maxHeartbeats 5000000 in
theorem sparse335_cost :
    sparse335.length = 36 ∧ supportSize sparse335 = 259 ∧ ternary sparse335 := by
  decide +kernel

theorem sparse335_identity [Ring R] (x : Pos 3 3 → R) (b : Pos 3 5 → R) (k : Pos 3 5) :
    run (extend sparse335) (positions 3 3) (positions 3 5) x b k =
    total (List.finRange 3) (fun t => x (k.1, t) * b (t, k.2)) :=
  matrix_identity sparse335_exact x b k

end FastMatMulCert
