import Init

/-!
# Bounded-occurrence CNF syntax, weighted CNF polynomials, and occurrence splitting

A minimal commutative-ring interface `CRing` with `Int` and `F2` instances; CNF
syntax and evaluation; the weighted satisfying-assignment polynomial
`weightedPoly`; Tseitin gate gadgets; and the occurrence-splitting construction
`splitCNF`, which renames the `k`-th occurrence of `v` to the copy `(v, k)` and
links the copies of `v` by a cycle of two-literal implication clauses.

Proved here about `splitCNF`:
- lifted assignments are preserved (`splitCNF_eval_lift`);
- every body copy index of `v` lies below `occurrenceCount v Φ`
  (`splitBodyAux_bound`);
- 3-CNF formulas stay 3-CNF (`splitCNF_isThreeCNF`);
- `splitCNF_sat_iff`: an assignment satisfies `splitCNF Φ` exactly when it is
  constant on the copies of each variable and its restriction to the copies
  `(v, 0)` satisfies `Φ` (via `cycleClausesFor_copyConstant` and
  `splitCNF_eval_eq_of_copyConstant`);
- `weightedPoly_splitCNF`: with weight `z v` on copy `(v, 0)` and weight `1` on
  every other copy, `weightedPoly` of `splitCNF Φ` equals `weightedPoly` of `Φ`
  over every `CRing`. Its proof also shows that the variables of `splitCNF Φ`
  are exactly the copies (`mem_formulaVars_splitCNF_iff`).

Not proved here: that every copy variable of `splitCNF Φ` occurs at most three
times.
-/

namespace VPVNP

/-! ## Minimal commutative-ring interface (pure `Init`) -/

class CRing (R : Type) extends Add R, Mul R, Neg R, Sub R where
  [ofNat : ∀ n : Nat, OfNat R n]
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  neg_add_cancel : ∀ a : R, -a + a = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + -b
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_one : ∀ a : R, a * 1 = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  zero_mul : ∀ a : R, 0 * a = 0

attribute [implicit_reducible] CRing.ofNat
attribute [instance 100] CRing.ofNat

namespace CRing

variable {R : Type} [CRing R]

theorem zero_add (a : R) : 0 + a = a := by
  rw [CRing.add_comm, CRing.add_zero]

theorem one_mul (a : R) : 1 * a = a := by
  rw [CRing.mul_comm, CRing.mul_one]

theorem mul_zero (a : R) : a * 0 = 0 := by
  rw [CRing.mul_comm, CRing.zero_mul]

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← CRing.add_assoc, CRing.add_comm a b, CRing.add_assoc]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← CRing.mul_assoc, CRing.mul_comm a b, CRing.mul_assoc]

theorem add_left_cancel_zero (a : R) : a + 0 + 0 = a := by
  rw [CRing.add_assoc, CRing.add_zero, CRing.add_zero]

end CRing

/-! ### Integer ring -/

instance : CRing Int where
  ofNat := fun _ => inferInstance
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  neg_add_cancel := by
    intro a
    have h := Int.neg_add_cancel_left a 0
    rw [Int.add_zero] at h
    exact h
  sub_eq_add_neg := fun a b => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  left_distrib := fun a b c => Int.mul_add a b c
  right_distrib := fun a b c => Int.add_mul a b c
  zero_mul := Int.zero_mul

/-! ### Two-element field `F2` (characteristic two) -/

inductive F2 where
  | zero
  | one
deriving DecidableEq, BEq, Repr

namespace F2

def add : F2 → F2 → F2
  | zero, b => b
  | one, zero => one
  | one, one => zero

def mul : F2 → F2 → F2
  | zero, _ => zero
  | one, zero => zero
  | one, one => one

def neg : F2 → F2
  | zero => zero
  | one => one

def sub (a b : F2) : F2 := add a (neg b)

def natToF2 : Nat → F2
  | 0 => zero
  | n + 1 => add one (natToF2 n)

instance : Add F2 := ⟨add⟩
instance : Mul F2 := ⟨mul⟩
instance : Neg F2 := ⟨neg⟩
instance : Sub F2 := ⟨sub⟩

theorem add_comm (a b : F2) : add a b = add b a := by
  cases a <;> cases b <;> rfl

theorem add_assoc (a b c : F2) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add_zero (a : F2) : add a zero = a := by
  cases a <;> rfl

theorem neg_add_cancel (a : F2) : add (neg a) a = zero := by
  cases a <;> rfl

theorem sub_eq_add_neg (a b : F2) : sub a b = add a (neg b) := rfl

theorem mul_comm (a b : F2) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : F2) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_one (a : F2) : mul a one = a := by
  cases a <;> rfl

theorem left_distrib (a b c : F2) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem right_distrib (a b c : F2) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem zero_mul (a : F2) : mul zero a = zero := by
  cases a <;> rfl

end F2

instance : CRing F2 where
  ofNat := fun n => ⟨F2.natToF2 n⟩
  add_assoc := F2.add_assoc
  add_comm := F2.add_comm
  add_zero := F2.add_zero
  neg_add_cancel := F2.neg_add_cancel
  sub_eq_add_neg := F2.sub_eq_add_neg
  mul_assoc := F2.mul_assoc
  mul_comm := F2.mul_comm
  mul_one := F2.mul_one
  left_distrib := F2.left_distrib
  right_distrib := F2.right_distrib
  zero_mul := F2.zero_mul

/-! ## CNF syntax and semantics -/

inductive Lit (V : Type) where
  | pos : V → Lit V
  | neg : V → Lit V
deriving DecidableEq, BEq

namespace Lit

variable {V : Type}

def var : Lit V → V
  | .pos v => v
  | .neg v => v

def negate : Lit V → Lit V
  | .pos v => .neg v
  | .neg v => .pos v

def eval (a : V → Bool) : Lit V → Bool
  | .pos v => a v
  | .neg v => !(a v)

end Lit

abbrev Clause (V : Type) := List (Lit V)
abbrev CNF (V : Type) := List (Clause V)

def clauseEval {V : Type} (a : V → Bool) (C : Clause V) : Bool :=
  C.any (fun l => l.eval a)

def cnfEval {V : Type} (a : V → Bool) (Φ : CNF V) : Bool :=
  Φ.all (fun C => clauseEval a C)

def occurrenceCount {V : Type} [DecidableEq V] (v : V) (Φ : CNF V) : Nat :=
  (Φ.map (fun C => C.countP (fun l => decide (Lit.var l = v)))).sum

def maxClauseWidth {V : Type} (Φ : CNF V) : Nat :=
  (Φ.map List.length).foldl max 0

def isThreeCNF {V : Type} (Φ : CNF V) : Prop :=
  ∀ C ∈ Φ, C.length ≤ 3

def clauseVars {V : Type} : CNF V → List V
  | [] => []
  | C :: Cs => C.map Lit.var ++ clauseVars Cs

def maxOccurrences {V : Type} [DecidableEq V] (Φ : CNF V) : Nat :=
  (clauseVars Φ).eraseDups.foldl (fun acc v => max acc (occurrenceCount v Φ)) 0

def isBoundedThreeOccurrence {V : Type} [DecidableEq V] (Φ : CNF V) : Prop :=
  isThreeCNF Φ ∧ ∀ v : V, occurrenceCount v Φ ≤ 3

/-! ## Weighted monomial evaluation over an arbitrary commutative ring -/

def update {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b : Bool) : V → Bool :=
  fun u => if decide (u = v) then b else a u

def sumOver (V : Type) [DecidableEq V] (R : Type) [Add R] [OfNat R 0]
    (vars : List V) (f : (V → Bool) → R) : R :=
  match vars with
  | [] => f (fun _ => false)
  | v :: vs =>
      sumOver V R vs (fun a => f (update a v false)) +
      sumOver V R vs (fun a => f (update a v true))

theorem update_self {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b : Bool) :
    update a v b v = b := by
  unfold update
  simp

theorem update_other {V : Type} [DecidableEq V] (a : V → Bool) {u v : V} (b : Bool)
    (h : u ≠ v) : update a v b u = a u := by
  unfold update
  simp [h]

theorem update_idem {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b c : Bool) :
    update (update a v b) v c = update a v c := by
  funext u
  unfold update
  by_cases h : u = v <;> simp [h]

theorem update_comm {V : Type} [DecidableEq V] (a : V → Bool) {u v : V} (hu : u ≠ v)
    (bu bv : Bool) :
    update (update a v bv) u bu = update (update a u bu) v bv := by
  funext w
  by_cases hwu : w = u
  · have huv : decide (u = v) = false := decide_eq_false hu
    simp [update, hwu, huv]
  · by_cases hwv : w = v
    · have hvu : decide (v = u) = false := decide_eq_false (fun h => hu h.symm)
      simp [update, hwv, hvu]
    · simp [update, hwu, hwv]

theorem sumOver_congr (V : Type) [DecidableEq V] (R : Type) [Add R] [OfNat R 0]
    (vars : List V) {f g : (V → Bool) → R} (h : ∀ a, f a = g a) :
    sumOver V R vars f = sumOver V R vars g := by
  induction vars generalizing f g with
  | nil => simp [sumOver, h]
  | cons v vs ih =>
      simp only [sumOver]
      have hfalse := ih (f := fun a => f (update a v false))
                         (g := fun a => g (update a v false))
                         (h := fun a => h (update a v false))
      have htrue := ih (f := fun a => f (update a v true))
                        (g := fun a => g (update a v true))
                        (h := fun a => h (update a v true))
      rw [hfalse, htrue]

theorem sumOver_zero (V : Type) [DecidableEq V] (R : Type) [CRing R]
    (vars : List V) : sumOver V R vars (fun _ => 0) = 0 := by
  induction vars with
  | nil => simp [sumOver]
  | cons v vs ih =>
      simp only [sumOver]
      rw [ih]
      exact CRing.add_zero 0

theorem add_swap_mid {R : Type} [CRing R] (a b c d : R) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + (b + (c + d)) := by rw [CRing.add_assoc]
    _ = a + ((b + c) + d) := by rw [← CRing.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [CRing.add_comm b c]
    _ = a + (c + (b + d)) := by rw [CRing.add_assoc c b d]
    _ = (a + c) + (b + d) := by rw [← CRing.add_assoc a c (b + d)]

theorem sumOver_add (V : Type) [DecidableEq V] (R : Type) [CRing R]
    (vars : List V) (f g h : (V → Bool) → R) (hfg : ∀ a, f a = g a + h a) :
    sumOver V R vars f = sumOver V R vars g + sumOver V R vars h := by
  induction vars generalizing f g h with
  | nil => simp [sumOver, hfg]
  | cons v vs ih =>
      simp only [sumOver]
      have hf := ih (f := fun a => f (update a v false))
                     (g := fun a => g (update a v false))
                     (h := fun a => h (update a v false))
                     (hfg := fun a => hfg (update a v false))
      have ht := ih (f := fun a => f (update a v true))
                     (g := fun a => g (update a v true))
                     (h := fun a => h (update a v true))
                     (hfg := fun a => hfg (update a v true))
      rw [hf, ht]
      rw [add_swap_mid]

theorem sumOver_update_sum (V : Type) [DecidableEq V] (R : Type) [CRing R]
    (w : V) (rest : List V) (f : (V → Bool) → R) :
    sumOver V R (w :: rest) f =
      sumOver V R rest (fun a => f (update a w false) + f (update a w true)) := by
  simp only [sumOver]
  exact (sumOver_add V R rest
    (f := fun a => f (update a w false) + f (update a w true))
    (g := fun a => f (update a w false))
    (h := fun a => f (update a w true))
    (fun _ => rfl)).symm

theorem sumOver_swap (V : Type) [DecidableEq V] (R : Type) [CRing R]
    (x y : V) (hxy : x ≠ y) (rest : List V) (f : (V → Bool) → R) :
    sumOver V R (x :: y :: rest) f = sumOver V R (y :: x :: rest) f := by
  have L : sumOver V R (x :: y :: rest) f =
      sumOver V R rest (fun a =>
        (f (update (update a y false) x false) + f (update (update a y false) x true)) +
        (f (update (update a y true) x false) + f (update (update a y true) x true))) := by
    rw [sumOver_update_sum V R x (y :: rest) f]
    rw [sumOver_update_sum V R y rest (fun a => f (update a x false) + f (update a x true))]
  have R : sumOver V R (y :: x :: rest) f =
      sumOver V R rest (fun a =>
        (f (update (update a x false) y false) + f (update (update a x false) y true)) +
        (f (update (update a x true) y false) + f (update (update a x true) y true))) := by
    rw [sumOver_update_sum V R y (x :: rest) f]
    rw [sumOver_update_sum V R x rest (fun a => f (update a y false) + f (update a y true))]
  rw [L, R]
  apply sumOver_congr
  intro a
  have e1 := update_comm (V := V) a hxy false false
  have e2 := update_comm (V := V) a hxy true false
  have e3 := update_comm (V := V) a hxy false true
  have e4 := update_comm (V := V) a hxy true true
  rw [show update (update a y false) x false = update (update a x false) y false from e1]
  rw [show update (update a y false) x true = update (update a x true) y false from e2]
  rw [show update (update a y true) x false = update (update a x false) y true from e3]
  rw [show update (update a y true) x true = update (update a x true) y true from e4]
  rw [add_swap_mid]

theorem sumOver_perm (V : Type) [DecidableEq V] (R : Type) [CRing R]
    {l1 l2 : List V} (p : l1.Perm l2) :
    ∀ f : (V → Bool) → R, sumOver V R l1 f = sumOver V R l2 f := by
  induction p using List.Perm.recOnSwap' with
  | nil => intro f; rfl
  | cons x _ ih =>
      intro f
      simp only [sumOver]
      rw [ih (fun a => f (update a x false)), ih (fun a => f (update a x true))]
  | trans _ _ ih1 ih2 =>
      intro f
      exact (ih1 f).trans (ih2 f)
  | swap' x y h ih =>
      intro f
      have hRed : ∀ (l : List V),
          sumOver V R (x :: y :: l) f =
            sumOver V R l (fun a =>
              (f (update (update a y false) x false) + f (update (update a y false) x true)) +
              (f (update (update a y true) x false) + f (update (update a y true) x true))) := by
        intro l
        rw [sumOver_update_sum V R x (y :: l) f]
        rw [sumOver_update_sum V R y l (fun a => f (update a x false) + f (update a x true))]
      rename_i l1 l2
      by_cases hxy : x = y
      · subst hxy
        rw [hRed l1, hRed l2]
        exact ih _
      · have hyx : y ≠ x := fun h => hxy h.symm
        rw [sumOver_swap V R y x hyx l1 f]
        rw [hRed l1, hRed l2]
        exact ih _

theorem sumOver_ext_nodup (V : Type) [DecidableEq V] (R : Type) [CRing R]
    {l1 l2 : List V} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hmem : ∀ v, v ∈ l1 ↔ v ∈ l2) (f : (V → Bool) → R) :
    sumOver V R l1 f = sumOver V R l2 f := by
  have hp := (List.perm_ext_iff_of_nodup h1 h2).mpr hmem
  exact sumOver_perm V R hp f

def copiesList {V : Type} (v : V) : Nat → List (V × Nat)
  | 0 => []
  | r + 1 => (v, r) :: copiesList v r

theorem mem_copiesList {V : Type} (v : V) (r k : Nat) :
    ((v, k) ∈ copiesList v r) ↔ k < r := by
  induction r with
  | zero => simp [copiesList]
  | succ r ih =>
      rw [copiesList]
      constructor
      · intro h
        rcases List.mem_cons.mp h with heq | hlt
        · have hk : k = r := (Prod.mk.inj heq).2
          omega
        · exact Nat.lt_succ_of_lt (ih.mp hlt)
      · intro hlt
        by_cases hk : k = r
        · exact List.mem_cons.mpr (Or.inl (by rw [hk]))
        · exact List.mem_cons.mpr (Or.inr (ih.mpr (by omega)))

theorem copiesList_fst {V : Type} (v : V) (r : Nat) :
    ∀ p ∈ copiesList v r, p.1 = v := by
  intro p hp
  induction r with
  | zero => simp [copiesList] at hp
  | succ r ih =>
      rw [copiesList] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · exact ih hp

theorem copiesList_disjoint {V : Type} {v w : V} (hvw : v ≠ w) (r s : Nat) :
    ∀ p ∈ copiesList v r, p ∉ copiesList w s := by
  intro p hp hq
  have h1 := copiesList_fst v r p hp
  have h2 := copiesList_fst w s p hq
  exact hvw (h1.symm.trans h2)

theorem nodup_copiesList {V : Type} (v : V) (r : Nat) :
    (copiesList v r).Nodup := by
  induction r with
  | zero => simp [copiesList, List.Nodup]
  | succ r ih =>
      rw [copiesList]
      rw [List.nodup_cons]
      constructor
      · intro hmem
        have hlt := (mem_copiesList v r r).mp hmem
        omega
      · exact ih

def setMany {W : Type} [DecidableEq W] (xs : List W) (b : Bool) (a : W → Bool) : W → Bool :=
  xs.foldl (fun acc x => update acc x b) a

theorem setMany_cons {W : Type} [DecidableEq W] (x : W) (xs : List W) (b : Bool)
    (a : W → Bool) :
    setMany (x :: xs) b a = setMany xs b (update a x b) := rfl

theorem setMany_eval {W : Type} [DecidableEq W] (xs : List W) (b : Bool) (a : W → Bool)
    (x : W) :
    (x ∈ xs → setMany xs b a x = b) ∧ (x ∉ xs → setMany xs b a x = a x) := by
  induction xs generalizing a with
  | nil => simp [setMany]
  | cons y ys ih =>
      rw [setMany_cons]
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with hyx | hx
        · subst hyx
          by_cases hmem : x ∈ ys
          · exact (ih (a := update a x b)).1 hmem
          · have hval := (ih (a := update a x b)).2 hmem
            rw [update_self] at hval
            exact hval
        · exact (ih (a := update a y b)).1 hx
      · intro hx
        have hxy : x ≠ y := by
          intro h; subst h; exact hx (List.mem_cons_self)
        have hxys : x ∉ ys := by
          intro h
          exact hx (List.mem_cons_of_mem y h)
        have hval := (ih (a := update a y b)).2 hxys
        rw [update_other (a := a) (u := x) (v := y) b hxy] at hval
        exact hval

theorem setMany_mem {W : Type} [DecidableEq W] (xs : List W) (b : Bool) (a : W → Bool)
    {x : W} (hx : x ∈ xs) : setMany xs b a x = b :=
  (setMany_eval xs b a x).1 hx

theorem setMany_not_mem {W : Type} [DecidableEq W] (xs : List W) (b : Bool) (a : W → Bool)
    {x : W} (hx : x ∉ xs) : setMany xs b a x = a x :=
  (setMany_eval xs b a x).2 hx

theorem setMany_cons_not_mem {W : Type} [DecidableEq W] {x : W} {xs : List W}
    (hx : x ∉ xs) (b : Bool) (a : W → Bool) :
    setMany (x :: xs) b a = update (setMany xs b a) x b := by
  funext y
  rw [setMany_cons]
  by_cases hyx : y = x
  · subst hyx
    by_cases hmem : y ∈ xs
    · rw [setMany_mem xs b (update a y b) hmem, update_self]
    · rw [setMany_not_mem xs b (update a y b) hmem, update_self, update_self]
  · by_cases hmem : y ∈ xs
    · rw [setMany_mem xs b (update a x b) hmem]
      rw [update_other (a := setMany xs b a) (u := y) (v := x) b hyx]
      rw [setMany_mem xs b a hmem]
    · rw [setMany_not_mem xs b (update a x b) hmem]
      rw [update_other (a := a) (u := y) (v := x) b hyx]
      rw [update_other (a := setMany xs b a) (u := y) (v := x) b hyx]
      exact (setMany_not_mem xs b a hmem).symm

theorem sumOver_group_collapse (W : Type) [DecidableEq W] (R : Type) [CRing R]
    (group rest : List W) (hne : group ≠ []) (hnodup : group.Nodup)
    (hdisj : ∀ w ∈ group, w ∉ rest) (F : (W → Bool) → R)
    (hdiag : ∀ b, (∃ a, a ∈ group ∧ ∃ c, c ∈ group ∧ b a ≠ b c) → F b = 0) :
    sumOver W R (group ++ rest) F =
      sumOver W R rest (fun a => F (setMany group false a) + F (setMany group true a)) := by
  match group with
  | [] => exact absurd rfl hne
  | [w] =>
      have hlist : [w] ++ rest = w :: rest := rfl
      rw [hlist]
      rw [sumOver_update_sum W R w rest F]
      apply sumOver_congr
      intro a
      have hf : setMany [w] false a = update a w false := rfl
      have ht : setMany [w] true a = update a w true := rfl
      rw [hf, ht]
  | w :: y :: ws =>
      have hgroup : (w :: y :: ws) = w :: (y :: ws) := rfl
      have hcons : (w :: y :: ws) ++ rest = w :: ((y :: ws) ++ rest) := rfl
      rw [hcons, sumOver_update_sum W R w ((y :: ws) ++ rest) F]
      have hne' : (y :: ws) ≠ [] := by simp
      have hnodup' : (y :: ws).Nodup := by
        rw [List.nodup_cons] at hnodup
        exact hnodup.2
      have hdisj' : ∀ u ∈ y :: ws, u ∉ rest := by
        intro u hu
        exact hdisj u (List.mem_cons_of_mem w hu)
      let H : (W → Bool) → R := fun b => F (update b w false) + F (update b w true)
      have hdiagH : ∀ b, (∃ a, a ∈ y :: ws ∧ ∃ c, c ∈ y :: ws ∧ b a ≠ b c) → H b = 0 := by
        intro b ⟨a, ha, c, hc, hneac⟩
        have hw_nota : w ≠ a := by
          intro h; subst h; exact (List.nodup_cons.mp hnodup).1 ha
        have hw_notc : w ≠ c := by
          intro h; subst h; exact (List.nodup_cons.mp hnodup).1 hc
        have h1 : F (update b w false) = 0 := by
          apply hdiag
          refine ⟨a, List.mem_cons_of_mem w ha, c, List.mem_cons_of_mem w hc, ?_⟩
          rw [update_other (a := b) (u := a) (v := w) false hw_nota.symm,
              update_other (a := b) (u := c) (v := w) false hw_notc.symm]
          exact hneac
        have h2 : F (update b w true) = 0 := by
          apply hdiag
          refine ⟨a, List.mem_cons_of_mem w ha, c, List.mem_cons_of_mem w hc, ?_⟩
          rw [update_other (a := b) (u := a) (v := w) true hw_nota.symm,
              update_other (a := b) (u := c) (v := w) true hw_notc.symm]
          exact hneac
        simp only [H, h1, h2]
        exact CRing.add_zero 0
      have hIH := sumOver_group_collapse W R (y :: ws) rest hne' hnodup' hdisj' H hdiagH
      rw [hIH]
      apply sumOver_congr
      intro a
      have hw_notmem : w ∉ y :: ws := (List.nodup_cons.mp hnodup).1
      have hsetc : ∀ c : Bool, setMany (w :: y :: ws) c a = update (setMany (y :: ws) c a) w c :=
        fun c => setMany_cons_not_mem hw_notmem c a
      have hwy : w ≠ y := by
        intro h; subst h; exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_self)
      have hother : ∀ c : Bool, F (update (setMany (y :: ws) c a) w (!c)) = 0 := by
        intro c
        apply hdiag
        refine ⟨w, by simp, y, List.mem_cons_of_mem w (List.mem_cons_self), ?_⟩
        rw [update_self]
        have hyw : y ≠ w := fun h => hwy h.symm
        rw [update_other (a := setMany (y :: ws) c a) (u := y) (v := w) (!c) hyw]
        rw [setMany_mem (y :: ws) c a List.mem_cons_self]
        cases c <;> decide
      have hHc : ∀ c : Bool,
          H (setMany (y :: ws) c a) = F (setMany (w :: y :: ws) c a) := by
        intro c
        simp only [H]
        cases c
        · have h0 : F (update (setMany (y :: ws) false a) w true) = 0 := by
            simpa using hother false
          rw [← hsetc false, h0, CRing.add_zero]
        · have h0 : F (update (setMany (y :: ws) true a) w false) = 0 := by
            simpa using hother true
          rw [← hsetc true, h0, CRing.zero_add]
      rw [hHc false, hHc true]

theorem clauseEval_cons {V : Type} (a : V → Bool) (l : Lit V) (ls : Clause V) :
    clauseEval a (l :: ls) = (l.eval a || clauseEval a ls) := rfl

theorem cnfEval_cons {V : Type} (a : V → Bool) (C : Clause V) (Cs : CNF V) :
    cnfEval a (C :: Cs) = (clauseEval a C && cnfEval a Cs) := rfl

def dedupList {V : Type} [DecidableEq V] : List V → List V
  | [] => []
  | x :: xs =>
      let r := dedupList xs
      if r.any (fun y => decide (x = y)) then r else x :: r

theorem mem_dedupList_cons {V : Type} [DecidableEq V] (x z : V) (xs : List V) :
    x ∈ dedupList (z :: xs) ↔ x = z ∨ x ∈ dedupList xs := by
  simp only [dedupList]
  split
  · rename_i hany
    have hmem : ∃ y, y ∈ dedupList xs ∧ decide (z = y) = true := List.any_eq_true.mp hany
    rcases hmem with ⟨y, hy, hzy⟩
    have hzy' : z = y := of_decide_eq_true hzy
    constructor
    · intro hx
      exact Or.inr hx
    · intro hx
      rcases hx with rfl | hx
      · rw [← hzy'] at hy; exact hy
      · exact hx
  · rename_i hany
    simp [List.mem_cons]

theorem mem_dedupList {V : Type} [DecidableEq V] (x : V) (xs : List V) :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons z zs ih =>
      rw [mem_dedupList_cons, ih]
      simp [List.mem_cons]

theorem nodup_dedupList {V : Type} [DecidableEq V] (xs : List V) :
    (dedupList xs).Nodup := by
  induction xs with
  | nil => simp [dedupList, List.Nodup]
  | cons z zs ih =>
      simp only [dedupList]
      split
      · exact ih
      · rename_i hany
        rw [List.nodup_cons]
        constructor
        · intro hmem
          apply hany
          exact List.any_eq_true.mpr ⟨z, hmem, decide_eq_true rfl⟩
        · exact ih

def formulaVars {V : Type} [DecidableEq V] (Φ : CNF V) : List V :=
  dedupList (Φ.flatMap (fun C => C.map Lit.var))

theorem mem_formulaVars_iff {V : Type} [DecidableEq V] (v : V) (Φ : CNF V) :
    v ∈ formulaVars Φ ↔ ∃ C ∈ Φ, ∃ l ∈ C, l.var = v := by
  unfold formulaVars
  rw [mem_dedupList]
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨C, hC, hl⟩
    rcases List.mem_map.mp hl with ⟨l, hl, hlv⟩
    exact ⟨C, hC, l, hl, hlv⟩
  · intro h
    rcases h with ⟨C, hC, l, hl, hlv⟩
    exact List.mem_flatMap.mpr ⟨C, hC, List.mem_map.mpr ⟨l, hl, hlv⟩⟩

/-! ## Occurrence splitting with implication cycles -/

def occInClause {V : Type} [DecidableEq V] (v : V) (C : Clause V) : Nat :=
  C.countP (fun l => decide (Lit.var l = v))

theorem occInClause_nil {V : Type} [DecidableEq V] (v : V) :
    occInClause v ([] : Clause V) = 0 := rfl

theorem occInClause_cons {V : Type} [DecidableEq V] (v : V) (l : Lit V) (ls : Clause V) :
    occInClause v (l :: ls) =
      occInClause v ls + (if decide (Lit.var l = v) then 1 else 0) := by
  unfold occInClause
  exact List.countP_cons

theorem occurrenceCount_cons {V : Type} [DecidableEq V] (v : V) (C : Clause V) (Cs : CNF V) :
    occurrenceCount v (C :: Cs) = occInClause v C + occurrenceCount v Cs := by
  unfold occurrenceCount occInClause
  simp [List.map_cons, List.sum_cons]

def splitLit {V : Type} (k : Nat) : Lit V → Lit (V × Nat)
  | .pos v => .pos (v, k)
  | .neg v => .neg (v, k)

theorem splitLit_var {V : Type} (k : Nat) (l : Lit V) :
    (splitLit k l).var = (l.var, k) := by
  cases l <;> rfl

def splitClauseAux {V : Type} [DecidableEq V] :
    (V → Nat) → Clause V → Clause (V × Nat) × (V → Nat)
  | cnt, [] => ([], cnt)
  | cnt, l :: ls =>
      let v := l.var
      let k := cnt v
      let cnt' := fun u => if decide (v = u) then cnt u + 1 else cnt u
      let rest := splitClauseAux cnt' ls
      (splitLit k l :: rest.1, rest.2)

def splitBodyAux {V : Type} [DecidableEq V] :
    (V → Nat) → CNF V → CNF (V × Nat)
  | _, [] => []
  | cnt, C :: Cs =>
      let p := splitClauseAux cnt C
      p.1 :: splitBodyAux p.2 Cs

def cycleTail {W : Type} (first prev : W) : List W → List (W × W)
  | [] => [(prev, first)]
  | z :: zs => (prev, z) :: cycleTail first z zs

def cycleEdges {W : Type} : List W → List (W × W)
  | [] => []
  | [_] => []
  | x :: y :: rest => (x, y) :: cycleTail x y rest

def cycleClausesFor {V : Type} [DecidableEq V] (Φ : CNF V) (v : V) : CNF (V × Nat) :=
  let r := occurrenceCount v Φ
  let cs := copiesList v r
  (cycleEdges cs).map (fun p => [Lit.neg p.1, Lit.pos p.2])

def splitCNF {V : Type} [DecidableEq V] (Φ : CNF V) : CNF (V × Nat) :=
  splitBodyAux (fun _ => 0) Φ ++ (formulaVars Φ).flatMap (cycleClausesFor Φ)

def liftAssign {V : Type} [DecidableEq V] (a : V → Bool) : (V × Nat) → Bool :=
  fun p => a p.1

theorem splitLit_eval {V : Type} [DecidableEq V] (a : V → Bool) (l : Lit V) (k : Nat) :
    (splitLit k l).eval (liftAssign a) = l.eval a := by
  cases l <;> rfl

theorem splitClauseAux_eval {V : Type} [DecidableEq V] (cnt : V → Nat) (C : Clause V)
    (a : V → Bool) :
    clauseEval (liftAssign a) (splitClauseAux cnt C).1 = clauseEval a C := by
  induction C generalizing cnt with
  | nil => rfl
  | cons l ls ih =>
      have hsplit : (splitClauseAux cnt (l :: ls)).1 =
          splitLit (cnt l.var) l ::
            (splitClauseAux (fun u => if decide (l.var = u) then cnt u + 1 else cnt u) ls).1 := rfl
      rw [hsplit, clauseEval_cons]
      rw [splitLit_eval]
      rw [ih]
      rfl

theorem splitBodyAux_eval {V : Type} [DecidableEq V] (cnt : V → Nat) (Φ : CNF V)
    (a : V → Bool) :
    cnfEval (liftAssign a) (splitBodyAux cnt Φ) = cnfEval a Φ := by
  induction Φ generalizing cnt with
  | nil => rfl
  | cons C Cs ih =>
      have hsplit : splitBodyAux cnt (C :: Cs) =
          (splitClauseAux cnt C).1 :: splitBodyAux (splitClauseAux cnt C).2 Cs := rfl
      rw [hsplit, cnfEval_cons]
      rw [splitClauseAux_eval]
      rw [ih]
      rfl


theorem splitClauseAux_spec {V : Type} [DecidableEq V] (cnt : V → Nat) (C : Clause V) :
    (∀ lit ∈ (splitClauseAux cnt C).1,
        cnt (Lit.var lit).1 ≤ (Lit.var lit).2 ∧
        (Lit.var lit).2 < cnt (Lit.var lit).1 + occInClause (Lit.var lit).1 C)
    ∧ (splitClauseAux cnt C).2 = fun u => cnt u + occInClause u C := by
  induction C generalizing cnt with
  | nil =>
      constructor
      · intro lit hlit
        simp [splitClauseAux] at hlit
      · funext u
        simp [splitClauseAux, occInClause]
  | cons l ls ih =>
      let v0 := l.var
      let k := cnt v0
      let cnt' : V → Nat := fun u => if decide (v0 = u) = true then cnt u + 1 else cnt u
      have hsplit : splitClauseAux cnt (l :: ls) =
          (splitLit k l :: (splitClauseAux cnt' ls).1, (splitClauseAux cnt' ls).2) := rfl
      constructor
      · intro lit hlit
        rw [hsplit] at hlit
        rcases List.mem_cons.mp hlit with heq | htail
        · rw [heq, splitLit_var]
          change cnt v0 ≤ k ∧ k < cnt v0 + occInClause v0 (l :: ls)
          have hk : k = cnt v0 := rfl
          rw [hk, occInClause_cons v0 l ls]
          have hvar : Lit.var l = v0 := rfl
          have hif : (if decide (Lit.var l = v0) = true then (1 : Nat) else 0) = 1 := by
            rw [decide_eq_true hvar]
            simp
          rw [hif]
          constructor
          · exact Nat.le_refl _
          · omega
        · have hs := (ih cnt').1 lit htail
          generalize hvar : Lit.var lit = p at hs ⊢
          cases p with
          | mk p1 p2 =>
            simp only at hs ⊢
            by_cases hp : p1 = v0
            · have hv : v0 = p1 := hp.symm
              have hf : decide (v0 = p1) = true := decide_eq_true hv
              have hcnt' : cnt' p1 = cnt p1 + 1 := by
                unfold cnt'
                rw [ite_eq_left hf]
              have hl : Lit.var l = p1 := hv
              have hold : decide (Lit.var l = p1) = true := decide_eq_true hl
              have hocc : occInClause p1 (l :: ls) = occInClause p1 ls + 1 := by
                rw [occInClause_cons, hold]
                simp
              rw [hcnt'] at hs
              rw [hocc]
              omega
            · have hne : v0 ≠ p1 := fun h => hp h.symm
              have hf : decide (v0 = p1) = false := decide_eq_false hne
              have hnot : ¬ (decide (v0 = p1) = true) := by
                simp [hf]
              have hcnt' : cnt' p1 = cnt p1 := by
                unfold cnt'
                rw [ite_eq_right hnot]
              have hl : Lit.var l ≠ p1 := fun h => hp h.symm
              have hold : decide (Lit.var l = p1) = false := decide_eq_false hl
              have hocc : occInClause p1 (l :: ls) = occInClause p1 ls := by
                rw [occInClause_cons, hold]
                simp
              rw [hcnt'] at hs
              rw [hocc]
              exact hs
      · funext u
        have hs2 := (ih cnt').2
        show (splitClauseAux cnt' ls).2 u = cnt u + occInClause u (l :: ls)
        rw [hs2]
        change cnt' u + occInClause u ls = cnt u + occInClause u (l :: ls)
        have hifu : cnt' u = cnt u + (if decide (v0 = u) = true then 1 else 0) := by
          unfold cnt'
          by_cases h : decide (v0 = u) = true
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h]
            exact (Nat.add_zero (cnt u)).symm
        rw [hifu, occInClause_cons]
        change cnt u + (if decide (v0 = u) = true then 1 else 0) + occInClause u ls =
          cnt u + (occInClause u ls + (if decide (v0 = u) = true then 1 else 0))
        omega

theorem splitClauseAux_origin {V : Type} [DecidableEq V] (cnt : V → Nat) (C : Clause V) :
    ∀ lit ∈ (splitClauseAux cnt C).1,
      ∃ l ∈ C, Lit.var l = (Lit.var lit).1 := by
  induction C generalizing cnt with
  | nil =>
      intro lit h
      simp [splitClauseAux] at h
  | cons l ls ih =>
      intro lit hlit
      let v0 := l.var
      let k := cnt v0
      let cnt' : V → Nat := fun u => if decide (v0 = u) = true then cnt u + 1 else cnt u
      have hsplit : splitClauseAux cnt (l :: ls) =
          (splitLit k l :: (splitClauseAux cnt' ls).1, (splitClauseAux cnt' ls).2) := rfl
      rw [hsplit] at hlit
      rcases List.mem_cons.mp hlit with heq | htail
      · refine ⟨l, List.mem_cons_self, ?_⟩
        rw [heq, splitLit_var]
      · rcases ih cnt' lit htail with ⟨l', hl', hv'⟩
        exact ⟨l', List.mem_cons_of_mem l hl', hv'⟩

theorem splitBodyAux_bound {V : Type} [DecidableEq V] (cnt : V → Nat) (Φ : CNF V) :
    (∀ lit ∈ (splitBodyAux cnt Φ).flatMap (fun C => C),
        cnt (Lit.var lit).1 ≤ (Lit.var lit).2 ∧
        (Lit.var lit).2 < cnt (Lit.var lit).1 + occurrenceCount (Lit.var lit).1 Φ)
    ∧ (∀ lit ∈ (splitBodyAux cnt Φ).flatMap (fun C => C),
        (Lit.var lit).1 ∈ formulaVars Φ) := by
  induction Φ generalizing cnt with
  | nil =>
      constructor <;> (intro lit hlit; simp [splitBodyAux] at hlit)
  | cons C Cs ih =>
      have hsplit : splitBodyAux cnt (C :: Cs) =
          (splitClauseAux cnt C).1 ::
            splitBodyAux (splitClauseAux cnt C).2 Cs := rfl
      have hflat : (splitBodyAux cnt (C :: Cs)).flatMap (fun D => D) =
          (splitClauseAux cnt C).1 ++
            (splitBodyAux (splitClauseAux cnt C).2 Cs).flatMap (fun D => D) := by
        rw [hsplit]
        rfl
      constructor
      · intro lit hlit
        rw [hflat, List.mem_append] at hlit
        rcases hlit with hin | htail
        · have hs := (splitClauseAux_spec cnt C).1 lit hin
          have hoccc := occurrenceCount_cons (Lit.var lit).1 C Cs
          rw [hoccc]
          omega
        · have hs := (ih (splitClauseAux cnt C).2).1 lit htail
          have hfinal := (splitClauseAux_spec cnt C).2
          have hcnte : (splitClauseAux cnt C).2 (Lit.var lit).1 =
              cnt (Lit.var lit).1 + occInClause (Lit.var lit).1 C := by
            rw [hfinal]
          rw [hcnte] at hs
          have hoccc := occurrenceCount_cons (Lit.var lit).1 C Cs
          rw [hoccc]
          omega
      · intro lit hlit
        rw [hflat, List.mem_append] at hlit
        rcases hlit with hin | htail
        · rcases splitClauseAux_origin cnt C lit hin with ⟨l, hl, hlv⟩
          rw [mem_formulaVars_iff]
          exact ⟨C, List.mem_cons_self, l, hl, hlv⟩
        · have hm := (ih (splitClauseAux cnt C).2).2 lit htail
          rw [mem_formulaVars_iff] at hm ⊢
          rcases hm with ⟨C', hC', l', hl', hv'⟩
          exact ⟨C', List.mem_cons_of_mem C hC', l', hl', hv'⟩

theorem mem_cycleTail {W : Type} (first prev : W) (rest : List W) {a b : W}
    (h : (a, b) ∈ cycleTail first prev rest) :
    a ∈ first :: prev :: rest ∧ b ∈ first :: prev :: rest := by
  induction rest generalizing prev with
  | nil =>
      simp only [cycleTail, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      constructor <;> simp
  | cons z zs ih =>
      simp only [cycleTail, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨ha, hb⟩ | ht
      · subst ha; subst hb
        constructor <;> simp
      · have hmem := ih z ht
        constructor
        · rcases List.mem_cons.mp hmem.1 with hf | hy
          · subst hf
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem first (List.mem_cons_of_mem prev hy)
        · rcases List.mem_cons.mp hmem.2 with hf | hy
          · subst hf
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem first (List.mem_cons_of_mem prev hy)

theorem mem_cycleEdges {W : Type} (vs : List W) {a b : W}
    (h : (a, b) ∈ cycleEdges vs) : a ∈ vs ∧ b ∈ vs := by
  cases vs with
  | nil => simp [cycleEdges] at h
  | cons x rest =>
      cases rest with
      | nil => simp [cycleEdges] at h
      | cons y ys =>
          simp only [cycleEdges, List.mem_cons, Prod.mk.injEq] at h
          rcases h with heq | ht
          · have ha : a = x := heq.1
            have hb : b = y := heq.2
            constructor
            · rw [ha]; exact List.mem_cons_self
            · rw [hb]; exact List.mem_cons_of_mem x List.mem_cons_self
          · exact mem_cycleTail x y ys ht

theorem impClause_lift {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (i j : Nat) :
    clauseEval (liftAssign a) [Lit.neg (v, i), Lit.pos (v, j)] = true := by
  unfold clauseEval liftAssign
  cases a v <;> simp [Lit.eval]

theorem cycleClausesFor_eval_lift {V : Type} [DecidableEq V] (Φ : CNF V) (v : V)
    (a : V → Bool) :
    cnfEval (liftAssign a) (cycleClausesFor Φ v) = true := by
  unfold cycleClausesFor cnfEval
  apply List.all_eq_true.mpr
  intro C hC
  rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩
  rcases p with ⟨p1, p2⟩
  have hm := mem_cycleEdges _ hp
  have h1 : p1.1 = v := copiesList_fst v (occurrenceCount v Φ) p1 hm.1
  have h2 : p2.1 = v := copiesList_fst v (occurrenceCount v Φ) p2 hm.2
  cases p1 with | mk v1 i => cases p2 with | mk v2 j =>
  simp only at h1 h2
  rw [h1, h2]
  exact impClause_lift a v i j

theorem cnfEval_append {V : Type} (a : V → Bool) (Φ1 Φ2 : CNF V) :
    cnfEval a (Φ1 ++ Φ2) = (cnfEval a Φ1 && cnfEval a Φ2) := List.all_append

theorem splitCNF_eval_lift {V : Type} [DecidableEq V] (Φ : CNF V) (a : V → Bool) :
    cnfEval (liftAssign a) (splitCNF Φ) = cnfEval a Φ := by
  unfold splitCNF
  rw [cnfEval_append, splitBodyAux_eval]
  have hcyc : cnfEval (liftAssign a)
      ((formulaVars Φ).flatMap (cycleClausesFor Φ)) = true := by
    unfold cnfEval
    apply List.all_eq_true.mpr
    intro C hC
    rcases List.mem_flatMap.mp hC with ⟨v, hv, hCv⟩
    have hall := cycleClausesFor_eval_lift Φ v a
    unfold cnfEval at hall
    exact List.all_eq_true.mp hall C hCv
  rw [hcyc]
  simp

/-! ### Clause-width preservation, copy-constant converse, and `weightedPoly`

`splitCNF` keeps every original clause at its original width (each literal is
renamed to a copy variable) and adds two-literal implication clauses, so it
maps 3-CNF formulas to 3-CNF formulas. The copy-constancy converse — that the
implication cycles force every satisfying assignment to be copy-constant — is
proved below (`cycleClausesFor_copyConstant`, `splitCNF_sat_iff`). The proof
that `weightedPoly` is preserved (`weightedPoly_splitCNF`) is at the end of the
file. -/

theorem splitClauseAux_length {V : Type} [DecidableEq V] (cnt : V → Nat) (C : Clause V) :
    (splitClauseAux cnt C).1.length = C.length := by
  induction C generalizing cnt with
  | nil => rfl
  | cons l ls ih =>
      show (splitLit (cnt l.var) l ::
          (splitClauseAux (fun u => if decide (l.var = u) then cnt u + 1 else cnt u) ls).1).length =
        (l :: ls).length
      rw [List.length_cons, List.length_cons, ih]

theorem splitBodyAux_isThreeCNF {V : Type} [DecidableEq V] (cnt : V → Nat) (Φ : CNF V)
    (h : isThreeCNF Φ) : isThreeCNF (splitBodyAux cnt Φ) := by
  induction Φ generalizing cnt with
  | nil => intro C hC; simp [splitBodyAux] at hC
  | cons D Ds ih =>
      intro C hC
      have hsplit : splitBodyAux cnt (D :: Ds) =
          (splitClauseAux cnt D).1 :: splitBodyAux (splitClauseAux cnt D).2 Ds := rfl
      rw [hsplit] at hC
      rcases List.mem_cons.mp hC with heq | htail
      · rw [heq, splitClauseAux_length]
        exact h D List.mem_cons_self
      · exact ih (splitClauseAux cnt D).2
          (fun E hE => h E (List.mem_cons_of_mem D hE)) C htail

theorem cycleClausesFor_width {V : Type} [DecidableEq V] (Φ : CNF V) (v : V) :
    ∀ C ∈ cycleClausesFor Φ v, C.length = 2 := by
  intro C hC
  unfold cycleClausesFor at hC
  rcases List.mem_map.mp hC with ⟨p, _, rfl⟩
  rfl

theorem splitCNF_isThreeCNF {V : Type} [DecidableEq V] (Φ : CNF V) (h : isThreeCNF Φ) :
    isThreeCNF (splitCNF Φ) := by
  intro C hC
  unfold splitCNF at hC
  rcases List.mem_append.mp hC with hbody | hcyc
  · exact splitBodyAux_isThreeCNF (fun _ => 0) Φ h C hbody
  · rcases List.mem_flatMap.mp hcyc with ⟨v, _, hCv⟩
    rw [cycleClausesFor_width Φ v C hCv]
    decide

theorem splitCNF_eval_copyConstant {V : Type} [DecidableEq V] (Φ : CNF V)
    (b : (V × Nat) → Bool) (hconst : ∀ v k, b (v, k) = b (v, 0)) :
    cnfEval b (splitCNF Φ) = cnfEval (fun v => b (v, 0)) Φ := by
  have hb : b = liftAssign (fun v => b (v, 0)) := by
    funext p
    rcases p with ⟨v, k⟩
    exact hconst v k
  rw [hb, splitCNF_eval_lift]
  rfl

def monomialWeight (V : Type) [DecidableEq V] (R : Type) [CRing R]
    (z : V → R) (a : V → Bool) (vars : List V) : R :=
  match vars with
  | [] => 1
  | v :: vs =>
      (if a v then z v else 1) * monomialWeight V R z a vs

def weightedPoly {V : Type} [DecidableEq V] (R : Type) [CRing R]
    (z : V → R) (Φ : CNF V) : R :=
  sumOver V R (formulaVars Φ) (fun a =>
    if cnfEval a Φ then monomialWeight V R z a (formulaVars Φ) else 0)

/-! ## Tseitin gate gadget algebra -/

def andClauses {V : Type} (z x y : V) : CNF V :=
  [[Lit.neg z, Lit.pos x], [Lit.neg z, Lit.pos y],
   [Lit.pos z, Lit.neg x, Lit.neg y]]

def orClauses {V : Type} (z x y : V) : CNF V :=
  [[Lit.neg x, Lit.pos z], [Lit.neg y, Lit.pos z],
   [Lit.pos x, Lit.pos y, Lit.neg z]]

def eqClauses {V : Type} (z x : V) : CNF V :=
  [[Lit.neg z, Lit.pos x], [Lit.pos z, Lit.neg x]]

def notBothClause {V : Type} (x y : V) : Clause V :=
  [Lit.neg x, Lit.neg y]

def unitClause {V : Type} (x : V) : Clause V :=
  [Lit.pos x]

theorem andClauses_sat {V : Type} [DecidableEq V] (a : V → Bool) (z x y : V) :
    cnfEval a (andClauses z x y) = true ↔ a z = (a x && a y) := by
  unfold andClauses cnfEval clauseEval
  cases hz : a z <;> cases hx : a x <;> cases hy : a y <;>
    simp [Lit.eval, List.all, List.any, hz, hx, hy]

theorem orClauses_sat {V : Type} [DecidableEq V] (a : V → Bool) (z x y : V) :
    cnfEval a (orClauses z x y) = true ↔ a z = (a x || a y) := by
  unfold orClauses cnfEval clauseEval
  cases hz : a z <;> cases hx : a x <;> cases hy : a y <;>
    simp [Lit.eval, List.all, List.any, hz, hx, hy]

theorem eqClauses_sat {V : Type} [DecidableEq V] (a : V → Bool) (z x : V) :
    cnfEval a (eqClauses z x) = true ↔ a z = a x := by
  unfold eqClauses cnfEval clauseEval
  cases hz : a z <;> cases hx : a x <;>
    simp [Lit.eval, List.all, List.any, hz, hx]

theorem notBothClause_sat {V : Type} [DecidableEq V] (a : V → Bool) (x y : V) :
    clauseEval a (notBothClause x y) = true ↔ ¬(a x = true ∧ a y = true) := by
  unfold notBothClause clauseEval
  cases hx : a x <;> cases hy : a y <;>
    simp [Lit.eval, List.any, hx, hy]

/-! ### Copy-constancy converse: every satisfying assignment of `splitCNF` is copy-constant

The implication cycle `x_0 → x_1 → … → x_{k-1} → x_0` encoded by the 2-clauses
`[¬x_i, x_{i+1}]` forces any satisfying assignment to be constant on each split
variable's copies.  We prove this by characterizing the edges of
`cycleEdges (copiesList v r)` and chaining the implications around the cycle.
-/

theorem mem_cycleTail_copiesList_down {V : Type} (v : V) (first : V × Nat) {r k : Nat}
    (hk : k < r) : ((v, k + 1), (v, k)) ∈ cycleTail first (v, r) (copiesList v r) := by
  induction r generalizing first k with
  | zero => omega
  | succ r ih =>
      rw [copiesList, cycleTail]
      simp only [List.mem_cons]
      by_cases hkr : k = r
      · left; subst hkr; rfl
      · right
        have hk' : k < r := by omega
        exact ih first hk'

theorem mem_cycleTail_copiesList_wrap {V : Type} (v : V) (first : V × Nat) (r : Nat) :
    ((v, 0), first) ∈ cycleTail first (v, r) (copiesList v r) := by
  induction r generalizing first with
  | zero =>
      rw [copiesList, cycleTail]
      simp
  | succ r ih =>
      rw [copiesList, cycleTail]
      simp only [List.mem_cons]
      right
      exact ih first

theorem mem_cycleEdges_copiesList_down {V : Type} (v : V) {r k : Nat} (hk : k + 1 < r) :
    ((v, k + 1), (v, k)) ∈ cycleEdges (copiesList v r) := by
  cases r with
  | zero => omega
  | succ r' =>
      cases r' with
      | zero => omega
      | succ r'' =>
          rw [copiesList, copiesList, cycleEdges]
          simp only [List.mem_cons]
          by_cases hkeq : k = r''
          · left; subst hkeq; rfl
          · right
            have hk_lt : k < r'' := by omega
            exact mem_cycleTail_copiesList_down v (v, r'' + 1) hk_lt

theorem mem_cycleEdges_copiesList_wrap {V : Type} (v : V) {r : Nat} (hr : 2 ≤ r) :
    ((v, 0), (v, r - 1)) ∈ cycleEdges (copiesList v r) := by
  cases r with
  | zero => omega
  | succ r' =>
      cases r' with
      | zero => omega
      | succ r'' =>
          rw [copiesList, copiesList, cycleEdges]
          simp only [List.mem_cons]
          right
          exact mem_cycleTail_copiesList_wrap v (v, r'' + 1) r''

theorem clauseEval_imp_iff {W : Type} (b : W → Bool) (p q : W) :
    clauseEval b [Lit.neg p, Lit.pos q] = true ↔ (b p = true → b q = true) := by
  unfold clauseEval Lit.eval
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases b p <;> cases b q <;> simp

/-- Every assignment satisfying the implication-cycle clauses of `v` is
copy-constant on `v`'s copies: `b (v, k) = b (v, 0)` for all `k < occurrenceCount v Φ`. -/
theorem cycleClausesFor_copyConstant {V : Type} [DecidableEq V] (Φ : CNF V) (v : V)
    (b : (V × Nat) → Bool) (h : cnfEval b (cycleClausesFor Φ v) = true) :
    ∀ k, k < occurrenceCount v Φ → b (v, k) = b (v, 0) := by
  let r := occurrenceCount v Φ
  have h_ALL : ∀ p ∈ cycleEdges (copiesList v r),
      clauseEval b [Lit.neg p.1, Lit.pos p.2] = true := by
    intro p hp
    unfold cycleClausesFor at h
    unfold cnfEval at h
    rw [List.all_eq_true] at h
    apply h
    apply List.mem_map.mpr
    exact ⟨p, hp, rfl⟩
  have h_down : ∀ k, k + 1 < r → (b (v, k + 1) = true → b (v, k) = true) := by
    intro k hk
    have hmem : ((v, k + 1), (v, k)) ∈ cycleEdges (copiesList v r) :=
      mem_cycleEdges_copiesList_down v hk
    have hclause := h_ALL ((v, k + 1), (v, k)) hmem
    rw [clauseEval_imp_iff] at hclause
    exact hclause
  have h_wrap : 2 ≤ r → (b (v, 0) = true → b (v, r - 1) = true) := by
    intro hr2
    have hmem : ((v, 0), (v, r - 1)) ∈ cycleEdges (copiesList v r) :=
      mem_cycleEdges_copiesList_wrap v hr2
    have hclause := h_ALL ((v, 0), (v, r - 1)) hmem
    rw [clauseEval_imp_iff] at hclause
    exact hclause
  have h_forward : ∀ k, k < r → (b (v, k) = true → b (v, 0) = true) := by
    intro k
    induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
        intro hk hb
        have hk_lt_r : k < r := by omega
        have hstep := h_down k hk
        have hbk : b (v, k) = true := hstep hb
        exact ih hk_lt_r hbk
  have h_backward : 2 ≤ r → ∀ k, k < r → (b (v, 0) = true → b (v, k) = true) := by
    intro hr2 k hk hb0
    have hbr1 : b (v, r - 1) = true := h_wrap hr2 hb0
    have h_iter : ∀ j, k ≤ j → j < r → (b (v, j) = true → b (v, k) = true) := by
      intro j
      induction j with
      | zero =>
          intro hkle _ hbj
          have hk0 : k = 0 := by omega
          subst hk0; exact hbj
      | succ j ih =>
          intro hkle hjr hbj
          by_cases hkj : k = j + 1
          · subst hkj; exact hbj
          · have hkle' : k ≤ j := by omega
            have hjr' : j < r := by omega
            have hstep := h_down j hjr
            have hbj' : b (v, j) = true := hstep hbj
            exact ih hkle' hjr' hbj'
    have hkle : k ≤ r - 1 := by omega
    have hjr : r - 1 < r := by omega
    exact h_iter (r - 1) hkle hjr hbr1
  intro k hk
  by_cases hr2 : 2 ≤ r
  · have hf := h_forward k hk
    have hb := h_backward hr2 k hk
    cases hb0 : b (v, 0) with
    | false =>
        cases hbk : b (v, k) with
        | false => rfl
        | true =>
            have : b (v, 0) = true := hf hbk
            rw [hb0] at this; simp at this
    | true =>
        cases hbk : b (v, k) with
        | false =>
            have : b (v, k) = true := hb hb0
            rw [hbk] at this; simp at this
        | true => rfl
  · have hk0 : k = 0 := by omega
    subst hk0; rfl

/-! ### Congruence of `cnfEval` under agreement on appearing variables -/

theorem clauseEval_congr {V : Type} {b1 b2 : V → Bool} (C : Clause V)
    (h : ∀ l ∈ C, b1 l.var = b2 l.var) : clauseEval b1 C = clauseEval b2 C := by
  unfold clauseEval
  induction C with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.any_cons]
      have hl : b1 l.var = b2 l.var := h l List.mem_cons_self
      have hrest : ∀ l' ∈ ls, b1 l'.var = b2 l'.var := by
        intro l' hl'; exact h l' (List.mem_cons_of_mem l hl')
      rw [ih hrest]
      have h_eval : l.eval b1 = l.eval b2 := by
        cases l with
        | pos v =>
            simp only [Lit.eval, Lit.var] at hl ⊢
            rw [hl]
        | neg v =>
            simp only [Lit.eval, Lit.var] at hl ⊢
            rw [hl]
      rw [h_eval]

theorem cnfEval_congr {V : Type} {b1 b2 : V → Bool} (Φ : CNF V)
    (h : ∀ C ∈ Φ, ∀ l ∈ C, b1 l.var = b2 l.var) : cnfEval b1 Φ = cnfEval b2 Φ := by
  unfold cnfEval
  induction Φ with
  | nil => rfl
  | cons C Cs ih =>
      simp only [List.all_cons]
      rw [clauseEval_congr C (h C List.mem_cons_self)]
      rw [ih (fun C' hC' => h C' (List.mem_cons_of_mem C hC'))]

/-! ### Bidirectional `splitCNF` satisfaction theorem -/

/-- If `b` is copy-constant (agrees with `a` on every copy of every formula variable),
then `b` satisfies `splitCNF Φ` exactly when `a` satisfies `Φ`. -/
theorem splitCNF_eval_eq_of_copyConstant {V : Type} [DecidableEq V] (Φ : CNF V)
    (b : (V × Nat) → Bool) (a : V → Bool)
    (hconst : ∀ v ∈ formulaVars Φ, ∀ k, k < occurrenceCount v Φ → b (v, k) = a v) :
    cnfEval b (splitCNF Φ) = cnfEval a Φ := by
  rw [← splitCNF_eval_lift Φ a]
  apply cnfEval_congr
  intro C hC lit hlit
  unfold splitCNF at hC
  rcases List.mem_append.mp hC with (hbody | hcyc)
  · -- body clause
    have hmem : lit ∈ (splitBodyAux (fun _ => 0) Φ).flatMap (fun C => C) :=
      List.mem_flatMap.mpr ⟨C, hbody, hlit⟩
    have hbound := splitBodyAux_bound (fun _ => 0) Φ
    have hv : (Lit.var lit).1 ∈ formulaVars Φ := hbound.2 lit hmem
    have hk_raw : (Lit.var lit).2 < (fun _ => 0) (Lit.var lit).1 +
        occurrenceCount (Lit.var lit).1 Φ := (hbound.1 lit hmem).2
    have hk : (Lit.var lit).2 < occurrenceCount (Lit.var lit).1 Φ := by
      simpa using hk_raw
    simpa [liftAssign] using hconst (Lit.var lit).1 hv (Lit.var lit).2 hk
  · -- cycle clause
    rcases List.mem_flatMap.mp hcyc with ⟨v, hv, hCv⟩
    unfold cycleClausesFor at hCv
    rcases List.mem_map.mp hCv with ⟨p, hp, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
    rcases hlit with (rfl | rfl)
    · -- lit = Lit.neg p.1; goal is definitionally b p.1 = a p.1.1
      have hm := mem_cycleEdges _ hp
      have h1 : p.1.1 = v := copiesList_fst v (occurrenceCount v Φ) p.1 hm.1
      have hp1_eq : p.1 = (v, p.1.2) :=
        calc
          p.1 = (p.1.1, p.1.2) := Prod.eta _
          _ = (v, p.1.2) := by rw [h1]
      rw [hp1_eq]
      apply hconst v hv p.1.2
      rw [hp1_eq] at hm
      exact (mem_copiesList v (occurrenceCount v Φ) p.1.2).mp hm.1
    · -- lit = Lit.pos p.2; goal is definitionally b p.2 = a p.2.1
      have hm := mem_cycleEdges _ hp
      have h2 : p.2.1 = v := copiesList_fst v (occurrenceCount v Φ) p.2 hm.2
      have hp2_eq : p.2 = (v, p.2.2) :=
        calc
          p.2 = (p.2.1, p.2.2) := Prod.eta _
          _ = (v, p.2.2) := by rw [h2]
      rw [hp2_eq]
      apply hconst v hv p.2.2
      rw [hp2_eq] at hm
      exact (mem_copiesList v (occurrenceCount v Φ) p.2.2).mp hm.2

/-- Full bidirectional theorem: `b` satisfies `splitCNF Φ` iff its restriction
`fun v => b (v, 0)` satisfies `Φ` AND `b` is copy-constant on every split
variable's implication cycle. -/
theorem splitCNF_sat_iff {V : Type} [DecidableEq V] (Φ : CNF V) (b : (V × Nat) → Bool) :
    cnfEval b (splitCNF Φ) = true ↔
    cnfEval (fun v => b (v, 0)) Φ = true ∧
    ∀ v ∈ formulaVars Φ, ∀ k, k < occurrenceCount v Φ → b (v, k) = b (v, 0) := by
  let a : V → Bool := fun v => b (v, 0)
  constructor
  · intro h
    unfold splitCNF at h
    rw [cnfEval_append] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hbody, hcyc⟩
    have hconst : ∀ v ∈ formulaVars Φ, ∀ k, k < occurrenceCount v Φ → b (v, k) = b (v, 0) := by
      intro v hv k hk
      have hcycv : cnfEval b (cycleClausesFor Φ v) = true := by
        unfold cnfEval
        rw [List.all_eq_true]
        intro C hC
        unfold cnfEval at hcyc
        rw [List.all_eq_true] at hcyc
        apply hcyc
        apply List.mem_flatMap.mpr
        exact ⟨v, hv, hC⟩
      exact cycleClausesFor_copyConstant Φ v b hcycv k hk
    have hconst_a : ∀ v ∈ formulaVars Φ, ∀ k, k < occurrenceCount v Φ → b (v, k) = a v := by
      intro v hv k hk
      rw [hconst v hv k hk]
    have hfull := splitCNF_eval_eq_of_copyConstant Φ b a hconst_a
    unfold splitCNF at hfull
    rw [cnfEval_append] at hfull
    rw [hcyc] at hfull
    simp at hfull
    rw [hfull] at hbody
    exact ⟨hbody, hconst⟩
  · intro ⟨ha, hconst⟩
    have hconst_a : ∀ v ∈ formulaVars Φ, ∀ k, k < occurrenceCount v Φ → b (v, k) = a v := by
      intro v hv k hk
      rw [hconst v hv k hk]
    rw [splitCNF_eval_eq_of_copyConstant Φ b a hconst_a]
    exact ha


/-! ### `weightedPoly` preservation under `splitCNF`

Give copy `(v, 0)` the weight `z v` and every other copy `(v, k + 1)` the weight
`1`. Then `weightedPoly` of `splitCNF Φ` equals `weightedPoly` of `Φ`
(`weightedPoly_splitCNF`). By `splitCNF_sat_iff`, an assignment of the copies
that is not copy-constant on some variable contributes `0`. Each copy-constant
assignment is the lift of a unique assignment of `Φ`, and its monomial weight is
the same as that assignment's. The variables of `splitCNF Φ` are exactly the
copies `(v, k)` with `v ∈ formulaVars Φ` and `k < occurrenceCount v Φ`
(`mem_formulaVars_splitCNF_iff`). -/

/-- Weight function on copy variables: `z v` on `(v, 0)` and `1` on `(v, k+1)`. -/
def copyWeight {V : Type} (R : Type) [CRing R] (z : V → R) : (V × Nat) → R
  | (v, 0) => z v
  | (_, _+1) => 1

/-- The list of all copy variables `(v, k)` with `v ∈ formulaVars Φ` and
`k < occurrenceCount v Φ`. -/
def splitVars {V : Type} [DecidableEq V] (Φ : CNF V) : List (V × Nat) :=
  (formulaVars Φ).flatMap (fun v => copiesList v (occurrenceCount v Φ))

theorem mem_copiesList_iff {V : Type} (v : V) (r : Nat) (p : V × Nat) :
    p ∈ copiesList v r ↔ p.1 = v ∧ p.2 < r := by
  rcases p with ⟨p1, p2⟩
  constructor
  · intro h
    have h1 : p1 = v := copiesList_fst v r (p1, p2) h
    subst h1
    exact ⟨rfl, (mem_copiesList p1 r p2).mp h⟩
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    subst h1
    exact (mem_copiesList p1 r p2).mpr h2

theorem mem_splitVars_iff {V : Type} [DecidableEq V] (Φ : CNF V) (p : V × Nat) :
    p ∈ splitVars Φ ↔ p.1 ∈ formulaVars Φ ∧ p.2 < occurrenceCount p.1 Φ := by
  unfold splitVars
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨v, hv, hp⟩
    rcases (mem_copiesList_iff v (occurrenceCount v Φ) p).mp hp with ⟨hp1, hp2⟩
    rw [hp1]
    exact ⟨hv, hp2⟩
  · rintro ⟨hv, hk⟩
    exact List.mem_flatMap.mpr
      ⟨p.1, hv, (mem_copiesList_iff p.1 (occurrenceCount p.1 Φ) p).mpr ⟨rfl, hk⟩⟩

theorem nodup_flatMap_copiesList {V : Type} (c : V → Nat) :
    ∀ vs : List V, vs.Nodup → (vs.flatMap (fun v => copiesList v (c v))).Nodup := by
  intro vs
  induction vs with
  | nil => intro _; exact List.nodup_nil
  | cons v vs ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hv, hvs⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_copiesList v (c v), ih hvs, ?_⟩
      intro p hp q hq hpq
      subst hpq
      rcases List.mem_flatMap.mp hq with ⟨u, hu, hpu⟩
      have h1 : p.1 = v := copiesList_fst v (c v) p hp
      have h2 : p.1 = u := copiesList_fst u (c u) p hpu
      exact hv (h1.symm.trans h2 ▸ hu)

theorem nodup_splitVars {V : Type} [DecidableEq V] (Φ : CNF V) :
    (splitVars Φ).Nodup :=
  nodup_flatMap_copiesList (fun v => occurrenceCount v Φ) (formulaVars Φ)
    (nodup_dedupList _)

theorem occInClause_pos {V : Type} [DecidableEq V] {v : V} :
    ∀ {C : Clause V} {l : Lit V}, l ∈ C → l.var = v → 1 ≤ occInClause v C := by
  intro C
  induction C with
  | nil => intro l hl; simp at hl
  | cons m ms ih =>
      intro l hl hlv
      rw [occInClause_cons]
      rcases List.mem_cons.mp hl with rfl | hl'
      · simp [hlv]
      · have := ih hl' hlv
        omega

theorem occurrenceCount_pos_of_mem_formulaVars {V : Type} [DecidableEq V]
    {v : V} {Φ : CNF V} (h : v ∈ formulaVars Φ) : 1 ≤ occurrenceCount v Φ := by
  rw [mem_formulaVars_iff] at h
  rcases h with ⟨C, hC, l, hl, hlv⟩
  induction Φ with
  | nil => simp at hC
  | cons D Ds ih =>
      rw [occurrenceCount_cons]
      rcases List.mem_cons.mp hC with rfl | hC'
      · have := occInClause_pos hl hlv
        omega
      · have := ih hC'
        omega

/-- Every literal of `C` has a renamed copy in `(splitClauseAux cnt C).1`. -/
theorem splitClauseAux_complete {V : Type} [DecidableEq V] (cnt : V → Nat) (C : Clause V) :
    ∀ l ∈ C, ∃ lit ∈ (splitClauseAux cnt C).1, (Lit.var lit).1 = Lit.var l := by
  induction C generalizing cnt with
  | nil => intro l hl; simp at hl
  | cons m ms ih =>
      intro l hl
      let cnt' : V → Nat := fun u => if decide (m.var = u) = true then cnt u + 1 else cnt u
      have hsplit : (splitClauseAux cnt (m :: ms)).1 =
          splitLit (cnt m.var) m :: (splitClauseAux cnt' ms).1 := rfl
      rw [hsplit]
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact ⟨splitLit (cnt l.var) l, List.mem_cons_self, by rw [splitLit_var]⟩
      · rcases ih cnt' l hl' with ⟨lit, hlit, hv⟩
        exact ⟨lit, List.mem_cons_of_mem _ hlit, hv⟩

/-- Every literal of `Φ` has a renamed copy in the body `splitBodyAux cnt Φ`. -/
theorem splitBodyAux_complete {V : Type} [DecidableEq V] (cnt : V → Nat) (Φ : CNF V) :
    ∀ C ∈ Φ, ∀ l ∈ C, ∃ D ∈ splitBodyAux cnt Φ, ∃ lit ∈ D,
      (Lit.var lit).1 = Lit.var l := by
  induction Φ generalizing cnt with
  | nil => intro C hC; simp at hC
  | cons E Es ih =>
      intro C hC l hl
      have hsplit : splitBodyAux cnt (E :: Es) =
          (splitClauseAux cnt E).1 :: splitBodyAux (splitClauseAux cnt E).2 Es := rfl
      rw [hsplit]
      rcases List.mem_cons.mp hC with rfl | hC'
      · rcases splitClauseAux_complete cnt C l hl with ⟨lit, hlit, hv⟩
        exact ⟨_, List.mem_cons_self, lit, hlit, hv⟩
      · rcases ih (splitClauseAux cnt E).2 C hC' l hl with ⟨D, hD, lit, hlit, hv⟩
        exact ⟨D, List.mem_cons_of_mem _ hD, lit, hlit, hv⟩

/-- The variables of `splitCNF Φ` are exactly the copies `(v, k)` with
`v ∈ formulaVars Φ` and `k < occurrenceCount v Φ`. -/
theorem mem_formulaVars_splitCNF_iff {V : Type} [DecidableEq V] (Φ : CNF V) (p : V × Nat) :
    p ∈ formulaVars (splitCNF Φ) ↔ p.1 ∈ formulaVars Φ ∧ p.2 < occurrenceCount p.1 Φ := by
  constructor
  · intro h
    rw [mem_formulaVars_iff] at h
    rcases h with ⟨C, hC, l, hl, hlv⟩
    subst hlv
    unfold splitCNF at hC
    rcases List.mem_append.mp hC with hbody | hcyc
    · have hmem : l ∈ (splitBodyAux (fun _ => 0) Φ).flatMap (fun C => C) :=
        List.mem_flatMap.mpr ⟨C, hbody, hl⟩
      have hbound := splitBodyAux_bound (fun _ => 0) Φ
      refine ⟨hbound.2 l hmem, ?_⟩
      have hk := (hbound.1 l hmem).2
      simpa using hk
    · rcases List.mem_flatMap.mp hcyc with ⟨v, hv, hCv⟩
      unfold cycleClausesFor at hCv
      rcases List.mem_map.mp hCv with ⟨e, he, rfl⟩
      have hm := mem_cycleEdges _ he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      have hq : ∀ q ∈ copiesList v (occurrenceCount v Φ),
          q.1 ∈ formulaVars Φ ∧ q.2 < occurrenceCount q.1 Φ := by
        intro q hq
        rcases (mem_copiesList_iff v _ q).mp hq with ⟨h1, h2⟩
        rw [h1]
        exact ⟨hv, h2⟩
      rcases hl with rfl | rfl
      · exact hq e.1 hm.1
      · exact hq e.2 hm.2
  · rintro ⟨hv, hk⟩
    rcases p with ⟨v, k⟩
    simp only at hv hk
    rw [mem_formulaVars_iff]
    by_cases hr : 2 ≤ occurrenceCount v Φ
    · -- `(v, k)` is the target of an implication edge of `v`'s cycle.
      have hedge : ∃ e ∈ cycleEdges (copiesList v (occurrenceCount v Φ)), e.2 = (v, k) := by
        by_cases hk1 : k + 1 < occurrenceCount v Φ
        · exact ⟨_, mem_cycleEdges_copiesList_down v hk1, rfl⟩
        · have hkr : k = occurrenceCount v Φ - 1 := by omega
          exact ⟨_, mem_cycleEdges_copiesList_wrap v hr, by rw [hkr]⟩
      rcases hedge with ⟨e, he, he2⟩
      refine ⟨[Lit.neg e.1, Lit.pos e.2], ?_, Lit.pos e.2, by simp, he2⟩
      unfold splitCNF
      refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨v, hv, ?_⟩))
      unfold cycleClausesFor
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    · -- a single occurrence: `k = 0` and `(v, 0)` occurs in the body.
      have hpos := occurrenceCount_pos_of_mem_formulaVars hv
      have hk0 : k = 0 := by omega
      subst hk0
      rcases (mem_formulaVars_iff v Φ).mp hv with ⟨C, hC, l, hl, hlv⟩
      rcases splitBodyAux_complete (fun _ => 0) Φ C hC l hl with ⟨D, hD, lit, hlit, hv1⟩
      have hmem : lit ∈ (splitBodyAux (fun _ => 0) Φ).flatMap (fun C => C) :=
        List.mem_flatMap.mpr ⟨D, hD, hlit⟩
      have hb := (splitBodyAux_bound (fun _ => 0) Φ).1 lit hmem
      have hv1' : (Lit.var lit).1 = v := hv1.trans hlv
      rw [hv1'] at hb
      have hk2 : (Lit.var lit).2 = 0 := by simp at hb; omega
      refine ⟨D, List.mem_append.mpr (Or.inl hD), lit, hlit, ?_⟩
      rcases hvar : Lit.var lit with ⟨x, y⟩
      rw [hvar] at hv1' hk2
      simp only at hv1' hk2
      rw [hv1', hk2]

theorem formulaVars_splitCNF_perm_splitVars {V : Type} [DecidableEq V] (Φ : CNF V) :
    (formulaVars (splitCNF Φ)).Perm (splitVars Φ) :=
  (List.perm_ext_iff_of_nodup (nodup_dedupList _) (nodup_splitVars Φ)).mpr
    (fun p => (mem_formulaVars_splitCNF_iff Φ p).trans (mem_splitVars_iff Φ p).symm)

theorem monomialWeight_perm {V : Type} [DecidableEq V] {R : Type} [CRing R]
    (z : V → R) (a : V → Bool) {l1 l2 : List V} (p : l1.Perm l2) :
    monomialWeight V R z a l1 = monomialWeight V R z a l2 := by
  induction p with
  | nil => rfl
  | cons x _ ih =>
      simp only [monomialWeight]
      rw [ih]
  | swap x y l =>
      simp only [monomialWeight]
      exact CRing.mul_left_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem monomialWeight_congr {V : Type} [DecidableEq V] {R : Type} [CRing R]
    (z : V → R) {a b : V → Bool} (vars : List V) (h : ∀ v ∈ vars, a v = b v) :
    monomialWeight V R z a vars = monomialWeight V R z b vars := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
      simp only [monomialWeight]
      rw [h v List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem v hu))]

theorem monomialWeight_append {V : Type} [DecidableEq V] {R : Type} [CRing R]
    (z : V → R) (a : V → Bool) (l1 l2 : List V) :
    monomialWeight V R z a (l1 ++ l2) =
      monomialWeight V R z a l1 * monomialWeight V R z a l2 := by
  induction l1 with
  | nil => exact (CRing.one_mul _).symm
  | cons v vs ih =>
      simp only [List.cons_append, monomialWeight]
      rw [ih, CRing.mul_assoc]

theorem monomialWeight_copyWeight_copies {V : Type} [DecidableEq V] {R : Type} [CRing R]
    (z : V → R) (a : V → Bool) (v : V) :
    ∀ n : Nat, monomialWeight (V × Nat) R (copyWeight R z) (liftAssign a)
        (copiesList v (n + 1)) = if a v then z v else 1 := by
  intro n
  induction n with
  | zero =>
      show (if a v then z v else 1) * (1 : R) = if a v then z v else 1
      exact CRing.mul_one _
  | succ n ih =>
      show (if a v then (1 : R) else 1) *
          monomialWeight (V × Nat) R (copyWeight R z) (liftAssign a)
            (copiesList v (n + 1)) = if a v then z v else 1
      rw [ih, ite_self, CRing.one_mul]

theorem monomialWeight_copyWeight_lift {V : Type} [DecidableEq V] {R : Type} [CRing R]
    (z : V → R) (a : V → Bool) (c : V → Nat) :
    ∀ vs : List V, (∀ v ∈ vs, 1 ≤ c v) →
      monomialWeight (V × Nat) R (copyWeight R z) (liftAssign a)
          (vs.flatMap (fun v => copiesList v (c v))) =
        monomialWeight V R z a vs := by
  intro vs
  induction vs with
  | nil => intro _; rfl
  | cons v vs ih =>
      intro hpos
      rw [List.flatMap_cons, monomialWeight_append,
        ih (fun u hu => hpos u (List.mem_cons_of_mem v hu))]
      have hcv : c v = (c v - 1) + 1 := by
        have := hpos v List.mem_cons_self
        omega
      rw [hcv, monomialWeight_copyWeight_copies]
      rfl

/-- Summing over all copy variables collapses to summing over the original
variables, for any `F` that vanishes on non-copy-constant assignments and
depends only on the copy variables. -/
theorem sumOver_copies_collapse {V : Type} [DecidableEq V] (R : Type) [CRing R]
    (c : V → Nat) :
    ∀ (vs : List V) (F : ((V × Nat) → Bool) → R), vs.Nodup → (∀ v ∈ vs, 1 ≤ c v) →
      (∀ b, (∃ v ∈ vs, ∃ k1 k2, k1 < c v ∧ k2 < c v ∧ b (v, k1) ≠ b (v, k2)) →
        F b = 0) →
      (∀ b1 b2, (∀ v ∈ vs, ∀ k, k < c v → b1 (v, k) = b2 (v, k)) → F b1 = F b2) →
      sumOver (V × Nat) R (vs.flatMap (fun v => copiesList v (c v))) F =
        sumOver V R vs (fun a => F (liftAssign a)) := by
  intro vs
  induction vs with
  | nil =>
      intro F _ _ _ _
      rfl
  | cons v vs ih =>
      intro F hnd hpos hdiag hcongr
      rcases List.nodup_cons.mp hnd with ⟨hv, hvs⟩
      have hcv : 1 ≤ c v := hpos v List.mem_cons_self
      rw [List.flatMap_cons]
      have hne : copiesList v (c v) ≠ [] := by
        have hcv' : c v = (c v - 1) + 1 := by omega
        rw [hcv', copiesList]
        exact List.cons_ne_nil _ _
      have hdisj : ∀ w ∈ copiesList v (c v),
          w ∉ vs.flatMap (fun u => copiesList u (c u)) := by
        intro w hw hw'
        rcases List.mem_flatMap.mp hw' with ⟨u, hu, hwu⟩
        have h1 := copiesList_fst v (c v) w hw
        have h2 := copiesList_fst u (c u) w hwu
        exact hv (h1.symm.trans h2 ▸ hu)
      have hdiagG : ∀ b, (∃ x, x ∈ copiesList v (c v) ∧ ∃ y, y ∈ copiesList v (c v) ∧
          b x ≠ b y) → F b = 0 := by
        rintro b ⟨x, hx, y, hy, hxy⟩
        rcases (mem_copiesList_iff v _ x).mp hx with ⟨hx1, hx2⟩
        rcases (mem_copiesList_iff v _ y).mp hy with ⟨hy1, hy2⟩
        apply hdiag b
        refine ⟨v, List.mem_cons_self, x.2, y.2, hx2, hy2, ?_⟩
        have ex : x = (v, x.2) := by rw [← hx1]
        have ey : y = (v, y.2) := by rw [← hy1]
        rw [← ex, ← ey]
        exact hxy
      rw [sumOver_group_collapse (V × Nat) R (copiesList v (c v)) _ hne
        (nodup_copiesList v (c v)) hdisj F hdiagG]
      rw [sumOver_update_sum V R v vs]
      -- values of `setMany` on the copies of the remaining variables
      have hset_other : ∀ (x : Bool) (b : (V × Nat) → Bool) (u : V) (k : Nat), u ∈ vs →
          setMany (copiesList v (c v)) x b (u, k) = b (u, k) := by
        intro x b u k hu
        apply setMany_not_mem
        intro hmem
        have := copiesList_fst v (c v) (u, k) hmem
        exact hv (this ▸ hu)
      have hset_self : ∀ (x : Bool) (b : (V × Nat) → Bool) (k : Nat), k < c v →
          setMany (copiesList v (c v)) x b (v, k) = x := by
        intro x b k hk
        exact setMany_mem _ x b ((mem_copiesList v (c v) k).mpr hk)
      have hIH := ih (fun b => F (setMany (copiesList v (c v)) false b) +
          F (setMany (copiesList v (c v)) true b)) hvs
        (fun u hu => hpos u (List.mem_cons_of_mem v hu))
        (by
          rintro b ⟨u, hu, k1, k2, hk1, hk2, hne⟩
          have hz : ∀ x : Bool, F (setMany (copiesList v (c v)) x b) = 0 := by
            intro x
            apply hdiag
            refine ⟨u, List.mem_cons_of_mem v hu, k1, k2, hk1, hk2, ?_⟩
            rw [hset_other x b u k1 hu, hset_other x b u k2 hu]
            exact hne
          simp only [hz]
          exact CRing.add_zero 0)
        (by
          intro b1 b2 h
          have hx : ∀ x : Bool, F (setMany (copiesList v (c v)) x b1) =
              F (setMany (copiesList v (c v)) x b2) := by
            intro x
            apply hcongr
            intro u hu k hk
            rcases List.mem_cons.mp hu with rfl | hu'
            · rw [hset_self x b1 k hk, hset_self x b2 k hk]
            · rw [hset_other x b1 u k hu', hset_other x b2 u k hu']
              exact h u hu' k hk
          simp only [hx])
      rw [hIH]
      apply sumOver_congr
      intro a
      have hx : ∀ x : Bool, F (setMany (copiesList v (c v)) x (liftAssign a)) =
          F (liftAssign (update a v x)) := by
        intro x
        apply hcongr
        intro u hu k hk
        rcases List.mem_cons.mp hu with rfl | hu'
        · rw [hset_self x _ k hk]
          show x = update a u x u
          rw [update_self]
        · rw [hset_other x _ u k hu']
          have huv : u ≠ v := fun h => hv (h ▸ hu')
          show a u = update a v x u
          rw [update_other a x huv]
      simp only [hx]

theorem weightedPoly_splitCNF {V : Type} [DecidableEq V] (R : Type) [CRing R]
    (z : V → R) (Φ : CNF V) :
    weightedPoly R (copyWeight R z) (splitCNF Φ) = weightedPoly R z Φ := by
  unfold weightedPoly
  have hperm := formulaVars_splitCNF_perm_splitVars Φ
  rw [sumOver_perm (V × Nat) R hperm]
  have hmw : ∀ b, monomialWeight (V × Nat) R (copyWeight R z) b (formulaVars (splitCNF Φ)) =
      monomialWeight (V × Nat) R (copyWeight R z) b (splitVars Φ) :=
    fun b => monomialWeight_perm (copyWeight R z) b hperm
  simp only [hmw]
  have hpos : ∀ v ∈ formulaVars Φ, 1 ≤ occurrenceCount v Φ :=
    fun v hv => occurrenceCount_pos_of_mem_formulaVars hv
  unfold splitVars
  rw [sumOver_copies_collapse R (fun v => occurrenceCount v Φ) (formulaVars Φ) _
    (nodup_dedupList _) hpos]
  · apply sumOver_congr
    intro a
    rw [splitCNF_eval_lift, monomialWeight_copyWeight_lift z a _ _ hpos]
  · -- non-copy-constant assignments do not satisfy `splitCNF Φ`
    rintro b ⟨v, hv, k1, k2, hk1, hk2, hne⟩
    have hns : cnfEval b (splitCNF Φ) = false := by
      cases hb : cnfEval b (splitCNF Φ) with
      | false => rfl
      | true =>
          have hc := ((splitCNF_sat_iff Φ b).mp hb).2 v hv
          exact absurd ((hc k1 hk1).trans (hc k2 hk2).symm) hne
    simp [hns]
  · -- the summand depends only on the copy variables
    intro b1 b2 h
    have hvar : ∀ p ∈ formulaVars (splitCNF Φ), b1 p = b2 p := by
      intro p hp
      rcases (mem_formulaVars_splitCNF_iff Φ p).mp hp with ⟨hv, hk⟩
      exact h p.1 hv p.2 hk
    have hcnf : cnfEval b1 (splitCNF Φ) = cnfEval b2 (splitCNF Φ) :=
      cnfEval_congr _ (fun C hC l hl =>
        hvar l.var ((mem_formulaVars_iff _ _).mpr ⟨C, hC, l, hl, rfl⟩))
    have hmon : monomialWeight (V × Nat) R (copyWeight R z) b1
          ((formulaVars Φ).flatMap (fun v => copiesList v (occurrenceCount v Φ))) =
        monomialWeight (V × Nat) R (copyWeight R z) b2
          ((formulaVars Φ).flatMap (fun v => copiesList v (occurrenceCount v Φ))) := by
      apply monomialWeight_congr
      intro p hp
      rcases (mem_splitVars_iff Φ p).mp hp with ⟨hv, hk⟩
      exact h p.1 hv p.2 hk
    rw [hcnf, hmon]

end VPVNP
