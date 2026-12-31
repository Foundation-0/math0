/-
  UNCOMPILED_BLUEPRINT  -- never run through Lean; expect small API/name fixes.

  Parameter-free interpretation of second-order arithmetic in lim A_m.
  Companion proof: RECONSTRUCTION.md (section numbers below).

  There is no `sorry`.  Every unproved statement is an explicit `axiom`:
    `lit_*`  published result, imported
    `ob_*`   proof obligation, proved on paper in the companion file
  A finished formalization must replace every axiom by a theorem.

  Dependency DAG (A <- B, C means A uses B and C)
    ob_submask      <- lit_row, lit_reduction
    ob_truncation   <- lit_row, lit_reduction
    ob_num          <- ob_truncation, lit_two_bit
    ob_le, ob_succ  <- ob_num, ob_truncation
    ob_mem          <- ob_succ, ob_truncation
    ob_full         <- ob_mem
    ob_interval     <- ob_submask, ob_truncation, ob_full, lit_drapal
    ob_next         <- ob_interval
    ob_pow, ob_val  <- ob_next, ob_mem
    ob_bit          <- ob_val
    ob_add          <- ob_bit, ob_pow
    ob_dvd          <- ob_add, ob_mem
    ob_mul          <- ob_dvd, ob_add, least_multiplier (pure arithmetic)
    ob_rigid        <- ob_num, ob_mem
    interpretation  <- ob_num, ob_le, ob_mem, ob_add, ob_mul, mask bijection
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace LaverArith

/-! ## 1. Tables and the inverse limit (section 1) -/

/-- The m-th Laver table on `ZMod (2^m)`; the class of `0` plays the role of `2^m`. -/
structure Table (m : ℕ) where
  op : ZMod (2 ^ m) → ZMod (2 ^ m) → ZMod (2 ^ m)
  gen : ∀ a, op a 1 = a + 1
  ld : ∀ a b c, op a (op b c) = op (op a b) (op a c)

axiom lit_exists (m : ℕ) : Nonempty (Table m)
axiom lit_unique (m : ℕ) (S T : Table m) : S.op = T.op

noncomputable def tab (m : ℕ) : Table m := Classical.choice (lit_exists m)

/-- Reduction modulo `2^m`. -/
def red (m : ℕ) : ZMod (2 ^ (m + 1)) →+* ZMod (2 ^ m) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) _

axiom lit_reduction (m : ℕ) (a b : ZMod (2 ^ (m + 1))) :
  red m ((tab (m + 1)).op a b) = (tab m).op (red m a) (red m b)

/-- Coherent threads. -/
def Lim : Type := {x : ∀ m, ZMod (2 ^ m) // ∀ m, red m (x (m + 1)) = x m}

noncomputable def Lim.op (x y : Lim) : Lim :=
  ⟨fun m => (tab m).op (x.1 m) (y.1 m), fun m => by
    rw [lit_reduction, x.2 m, y.2 m]⟩

/-- Negated coordinate, as a natural number below `2^m`. -/
def neg {m : ℕ} (a : ZMod (2 ^ m)) : ℕ := (-a).val

/-- Rows in negated coordinates: strictly increasing on one period, then zero. -/
axiom lit_row (m : ℕ) (a : ZMod (2 ^ m)) (ha : a ≠ 0) :
  ∃ k ≤ m, (∀ q : ℕ, neg ((tab m).op a (-(q : ZMod (2 ^ m)))) =
      neg ((tab m).op a (-((q % 2 ^ k : ℕ) : ZMod (2 ^ m))))) ∧
    (∀ q r : ℕ, q < r → r < 2 ^ k →
      neg ((tab m).op a (-(q : ZMod (2 ^ m)))) < neg ((tab m).op a (-(r : ZMod (2 ^ m)))))

/-- The period of `-(2^i + 2^j)` is `2^(i+1)` (Biane, Prop. 6.1). -/
axiom lit_two_bit (m i j : ℕ) (hij : i < j) (hj : j < m) (q r : ℕ) :
  (tab m).op (-((2 ^ i + 2 ^ j : ℕ) : ZMod (2 ^ m))) (-(q : ZMod (2 ^ m))) =
    (tab m).op (-((2 ^ i + 2 ^ j : ℕ) : ZMod (2 ^ m))) (-(r : ZMod (2 ^ m))) ↔
  q % 2 ^ (i + 1) = r % 2 ^ (i + 1)

/-- `x ↦ 2^c x : A_s → A_(c+s)` is a homomorphism. -/
def ScaleHom (c s : ℕ) : Prop :=
  ∀ x y : ℕ, (tab (c + s)).op ((2 ^ c * x : ℕ) : ZMod (2 ^ (c + s))) ((2 ^ c * y : ℕ)) =
    ((2 ^ c * ((tab s).op (x : ZMod (2 ^ s)) (y : ZMod (2 ^ s))).val : ℕ) : ZMod (2 ^ (c + s)))

/-- Theorem D (Drapal). The one deep import. -/
axiom lit_drapal (c s : ℕ) (hc : 0 < c) :
  ScaleHom c s ↔ s ≤ 2 ^ (padicValNat 2 c + 1)

/-! ## 2. Formulas. All quantifiers range over the carrier `M`; the only symbol is `op`. -/

section Formulas
variable {M : Type*} (op : M → M → M)

def IsId (e : M) : Prop := ∀ r, op e r = r
def Comp (x y z : M) : Prop := ∀ r, op x (op y r) = op z r
def Idem (x : M) : Prop := ∀ r, op x (op x r) = op x r
def Num (x : M) : Prop := Idem op x ∧ ¬ IsId op x
def Le (x y : M) : Prop := Idem op x ∧ Idem op y ∧ ∀ r, op x (op y r) = op x r
def Lt (x y : M) : Prop := Le op x y ∧ x ≠ y
def Succ (x y : M) : Prop := Lt op x y ∧ ¬ ∃ w, Lt op x w ∧ Lt op w y
def Zero (x : M) : Prop := Num op x ∧ ∀ y, Num op y → Le op x y
def One (x : M) : Prop := Num op x ∧ ∃ z, Zero op z ∧ Succ op z x
def Mem (n s : M) : Prop := Num op n ∧ ∃ k, Succ op n k ∧ op k s ≠ op n s
def Full (u : M) : Prop := ∀ n, Num op n → Mem op n u
def Sub (t w : M) : Prop := ∀ n, Num op n → Mem op n t → Mem op n w
def Int (c d w : M) : Prop := ∀ n, Num op n → (Mem op n w ↔ Le op c n ∧ Lt op n d)
def Max (w : M) : Prop :=
  ∃ u p, Full op u ∧ op p u = w ∧ ∀ t, Sub op t w → ∃ q, op p q = t
def H (c d : M) : Prop := Num op c ∧ Lt op c d ∧ ∃ w, Int op c d w ∧ Max op w
def Next (c f : M) : Prop :=
  Num op c ∧ Num op f ∧ ¬ Zero op c ∧ H op c f ∧ ¬ ∃ d, Lt op f d ∧ H op c d
def Pow (v : M) : Prop := Num op v ∧ ¬ Zero op v ∧ ¬ ∃ x, Next op x v
def Cl (S : M) : Prop := ∀ a b, Next op a b → Mem op a S → Mem op b S
def Val (x v : M) : Prop :=
  Num op x ∧ Pow op v ∧ ∀ S, Mem op v S → Cl op S → Mem op x S
def PDiv (u y : M) : Prop :=
  Pow op u ∧ Num op y ∧ (Zero op y ∨ ∃ v, Val op y v ∧ Le op u v)
def Floor (u x y : M) : Prop :=
  PDiv op u y ∧ Le op y x ∧ ¬ ∃ w, Lt op y w ∧ Le op w x ∧ PDiv op u w
def Bit (u x : M) : Prop := ∃ y, Floor op u x y ∧ Val op y u
def NextPow (u v : M) : Prop :=
  Pow op u ∧ Pow op v ∧ Lt op u v ∧ ¬ ∃ w, Pow op w ∧ Lt op u w ∧ Lt op w v
def Maj (p q r : Prop) : Prop := (p ∧ q) ∨ (p ∧ r) ∨ (q ∧ r)
def Add (x y z : M) : Prop :=
  Num op x ∧ Num op y ∧ Num op z ∧ ∃ C, ∀ u, Pow op u →
    (Bit op u z ↔ Xor' (Xor' (Bit op u x) (Bit op u y)) (Mem op u C)) ∧
    (Maj (Bit op u x) (Bit op u y) (Mem op u C) ↔ ∃ v, NextPow op u v ∧ Mem op v C) ∧
    (Mem op u C → ∃ w, NextPow op w u)
def Dvd (x z : M) : Prop :=
  Num op x ∧ Num op z ∧ ∀ S, (∃ o, Zero op o ∧ Mem op o S) →
    (∀ s t, Mem op s S → Add op s x t → Mem op t S) → Mem op z S
def Q (x y z : M) : Prop :=
  ¬ Zero op z ∧ Dvd op y z ∧ ∃ w k, Add op w x z ∧ Succ op k y ∧ Dvd op k w
def Mlt (x y z : M) : Prop := Q op x y z ∧ ¬ ∃ t, Lt op t z ∧ Q op x y t
def Mul (x y z : M) : Prop :=
  Num op x ∧ Num op y ∧ Num op z ∧
  (((Zero op x ∨ Zero op y) ∧ Zero op z) ∨
   (One op x ∧ ¬ Zero op y ∧ z = y) ∨ (One op y ∧ ¬ Zero op x ∧ z = x) ∨
   (¬ Zero op x ∧ ¬ One op x ∧ ¬ Zero op y ∧ ¬ One op y ∧
     ((Lt op x y ∧ Mlt op x y z) ∨ (Lt op y x ∧ Mlt op y x z) ∨
      (x = y ∧ ∃ k w, Succ op k x ∧ Mlt op k x w ∧ Add op w x z))))
end Formulas

/-! ## 3. Codes -/

/-- Code of the number `i`: the thread `-(2^i)`. -/
def num (i : ℕ) : Lim :=
  ⟨fun m => -((2 ^ i : ℕ) : ZMod (2 ^ m)), fun m => by simp [red]⟩

/-- The set coded by a thread: digit `i` of the negated coordinate. -/
def mask (s : Lim) : Set ℕ := {i | (neg (s.1 (i + 1))).testBit i = true}

axiom ob_mask_bijective : Function.Bijective mask

/-! ## 4. Correctness statements (sections 1-6) -/

axiom ob_submask (m : ℕ) (a b : ZMod (2 ^ m)) (ha : a ≠ 0) (j : ℕ) :
  (neg ((tab m).op a b)).testBit j = true → (neg a - 1).testBit j = true
axiom ob_truncation (m i q : ℕ) (hi : i ≤ m) :
  neg ((tab m).op (-((2 ^ i : ℕ) : ZMod (2 ^ m))) (-(q : ZMod (2 ^ m)))) = q % 2 ^ i

axiom ob_num (x : Lim) : Num Lim.op x ↔ ∃ i, x = num i
axiom ob_num_injective : Function.Injective num
axiom ob_le (i j : ℕ) : Le Lim.op (num i) (num j) ↔ i ≤ j
axiom ob_succ (i : ℕ) (y : Lim) : Succ Lim.op (num i) y ↔ y = num (i + 1)
axiom ob_mem (i : ℕ) (s : Lim) : Mem Lim.op (num i) s ↔ i ∈ mask s
axiom ob_full (u : Lim) : Full Lim.op u ↔ mask u = Set.univ

/-- Lemma 4, the maximal-mask partition lemma in interval form. -/
axiom ob_interval (c d : ℕ) (h : c < d) :
  H Lim.op (num c) (num d) ↔ c = 0 ∨ d - c ≤ 2 ^ (padicValNat 2 c + 1)
/-- The top cut is not a maximal endpoint (needed for `Next`). -/
axiom ob_interval_top (c : ℕ) (hc : 0 < c) (e : Lim) (he : IsId Lim.op e) :
  ¬ H Lim.op (num c) e
axiom ob_next (c f : ℕ) :
  Next Lim.op (num c) (num f) ↔ 0 < c ∧ f = c + 2 ^ (padicValNat 2 c + 1)
axiom ob_pow (v : ℕ) : Pow Lim.op (num v) ↔ ∃ a, v = 2 ^ a
axiom ob_val (x v : ℕ) :
  Val Lim.op (num x) (num v) ↔ 0 < x ∧ v = 2 ^ padicValNat 2 x
axiom ob_bit (a x : ℕ) : Bit Lim.op (num (2 ^ a)) (num x) ↔ x.testBit a = true
axiom ob_add (x y z : ℕ) : Add Lim.op (num x) (num y) (num z) ↔ x + y = z
axiom ob_dvd (x z : ℕ) : Dvd Lim.op (num x) (num z) ↔ x ∣ z
axiom ob_mul (x y z : ℕ) : Mul Lim.op (num x) (num y) (num z) ↔ x * y = z

/-- Lemma 6: pure arithmetic, a good first target. -/
axiom ob_least_multiplier (x y k : ℕ) (hx : 1 ≤ x) (hxy : x < y) (hk : 1 ≤ k)
  (hle : x ≤ k * y) (h : (y - 1) ∣ (k * y - x)) : x ≤ k

/-- Exactness at finite width: the same formulas in `A_m`. -/
axiom ob_add_finite (m x y z : ℕ) (hx : x < m) (hy : y < m) (hz : z < m) :
  Add (tab m).op (-((2 ^ x : ℕ) : ZMod (2 ^ m))) (-((2 ^ y : ℕ) : ZMod (2 ^ m)))
    (-((2 ^ z : ℕ) : ZMod (2 ^ m))) ↔ x + y = z
axiom ob_mul_finite (m x y z : ℕ) (hx : x < m) (hy : y < m) (hz : z < m) :
  Mul (tab m).op (-((2 ^ x : ℕ) : ZMod (2 ^ m))) (-((2 ^ y : ℕ) : ZMod (2 ^ m)))
    (-((2 ^ z : ℕ) : ZMod (2 ^ m))) ↔ x * y = z

/-! ## 5. Main theorem, assembled from the obligations -/

/-- Theorem 1.1, semantic form. -/
theorem interpretation :
    (∀ x, Num Lim.op x ↔ ∃ i, x = num i) ∧ Function.Injective num ∧
    Function.Bijective mask ∧
    (∀ i j, Le Lim.op (num i) (num j) ↔ i ≤ j) ∧
    (∀ i s, Mem Lim.op (num i) s ↔ i ∈ mask s) ∧
    (∀ x y z, Add Lim.op (num x) (num y) (num z) ↔ x + y = z) ∧
    (∀ x y z, Mul Lim.op (num x) (num y) (num z) ↔ x * y = z) :=
  ⟨ob_num, ob_num_injective, ob_mask_bijective, ob_le, ob_mem, ob_add, ob_mul⟩

/-- Automorphism rigidity (Theorem 3, algebraic part). -/
axiom ob_rigid (f : Lim ≃ Lim) (hf : ∀ x y, f (Lim.op x y) = Lim.op (f x) (f y)) :
  ∀ x, f x = x

/-
  Remaining work outside this file:
  * restate the formulas with `FirstOrder.Language` (one binary function symbol) and
    prove `Realize` agrees with the shallow definitions above (unfolding, no new mathematics);
  * Theorem 2 (many-one equivalence) needs a computable translation on codes of sentences;
  * Theorem 4 (separation) needs Mathlib's downward Lowenheim-Skolem for part (c);
  * `lit_drapal` is the hard item; by Lemma 5 it suffices to prove it for c = 2^a.
-/

end LaverArith
