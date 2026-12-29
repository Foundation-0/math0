/-!
# Ring and linear arithmetic without the axiom of choice

`omega` and `grind` in Lean 4.37.1 reach `Classical.choice` through the lemmas they cite.
This file supplies two small replacements that do not. `ring_int` proves identities between
integer polynomials. `lin_int` refutes integer linear systems by Fourier-Motzkin elimination
with rounding. Both read the goal through type classes and run a checker in the kernel.
-/
namespace Eim1

/-- Integer expressions over numbered atoms. -/
inductive Ex where
  | at (i : Nat) | num (z : Int) | add (a b : Ex) | sub (a b : Ex) | neg (a : Ex)
  | mul (a b : Ex) | pow (a : Ex) (k : Nat)

def nth : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => nth l i

def Ex.den (L : List Int) : Ex → Int
  | .at i => nth L i
  | .num z => z
  | .add a b => a.den L + b.den L
  | .sub a b => a.den L - b.den L
  | .neg a => - a.den L
  | .mul a b => a.den L * b.den L
  | .pow a k => a.den L ^ k

/-- A monomial is a sorted list of atoms, a polynomial a sorted list of terms. -/
abbrev Mono := List Nat
abbrev Poly := List (Int × Mono)

def mden (L : List Int) : Mono → Int
  | [] => 1
  | i :: m => nth L i * mden L m

def pden (L : List Int) : Poly → Int
  | [] => 0
  | (c, m) :: p => c * mden L m + pden L p

def mlt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: m, j :: n => bif Nat.beq i j then mlt m n else Nat.blt i j

def meq : Mono → Mono → Bool
  | [], [] => true
  | i :: m, j :: n => bif Nat.beq i j then meq m n else false
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem meq_eq : ∀ m n, meq m n = true → m = n
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | i :: m, j :: n, h => by
    unfold meq at h
    cases e : Nat.beq i j with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; rw [Nat.eq_of_beq_eq_true e, meq_eq m n h]

/-- Add one term to a polynomial. -/
def ins (c : Int) (m : Mono) : Poly → Poly
  | [] => bif decide (c = 0) then [] else [(c, m)]
  | (d, n) :: p =>
    bif meq m n then (bif decide (c + d = 0) then p else (c + d, n) :: p)
    else bif mlt m n then (c, m) :: (d, n) :: p else (d, n) :: ins c m p

theorem beq0 {c : Int} (h : decide (c = 0) = true) : c = 0 := of_decide_eq_true h

theorem ins_den (L : List Int) (c : Int) (m : Mono) :
    ∀ p, pden L (ins c m p) = c * mden L m + pden L p
  | [] => by
    unfold ins
    cases e : (decide (c = 0)) with
    | false => rfl
    | true => rw [beq0 e]; simp only [Bool.cond_true, pden, Int.zero_mul, Int.zero_add]
  | (d, n) :: p => by
    unfold ins
    cases e : meq m n with
    | true =>
      rw [meq_eq m n e]
      cases f : (decide (c + d = 0)) with
      | true =>
        have := beq0 f
        simp only [Bool.cond_true, pden]
        rw [← Int.add_assoc, ← Int.add_mul, this, Int.zero_mul, Int.zero_add]
      | false =>
        simp only [Bool.cond_true, Bool.cond_false, pden]
        rw [← Int.add_assoc, ← Int.add_mul]
    | false =>
      cases g : mlt m n with
      | true => simp only [Bool.cond_true, Bool.cond_false, pden]
      | false =>
        simp only [Bool.cond_false, pden]
        rw [ins_den L c m p, Int.add_left_comm]

def minsert (i : Nat) : Mono → Mono
  | [] => [i]
  | j :: m => bif Nat.ble i j then i :: j :: m else j :: minsert i m

theorem minsert_den (L : List Int) (i : Nat) : ∀ m, mden L (minsert i m) = nth L i * mden L m
  | [] => rfl
  | j :: m => by
    unfold minsert
    cases Nat.ble i j with
    | true => rfl
    | false =>
      simp only [Bool.cond_false, mden]
      rw [minsert_den L i m, Int.mul_left_comm]

def mmul : Mono → Mono → Mono
  | [], n => n
  | i :: m, n => minsert i (mmul m n)

theorem mmul_den (L : List Int) : ∀ m n, mden L (mmul m n) = mden L m * mden L n
  | [], n => (Int.one_mul _).symm
  | i :: m, n => by
    simp only [mmul, minsert_den, mden, mmul_den L m n, Int.mul_assoc]

/-- `acc + a * m * p`. -/
def axpy (a : Int) (m : Mono) : Poly → Poly → Poly
  | [], acc => acc
  | (c, n) :: p, acc => ins (a * c) (mmul m n) (axpy a m p acc)

theorem axpy_den (L : List Int) (a : Int) (m : Mono) :
    ∀ p acc, pden L (axpy a m p acc) = a * mden L m * pden L p + pden L acc
  | [], acc => by simp only [axpy, pden, Int.mul_zero, Int.zero_add]
  | (c, n) :: p, acc => by
    simp only [axpy, ins_den, mmul_den, pden, axpy_den L a m p acc, Int.mul_add, Int.add_assoc]
    congr 1
    simp only [Int.mul_assoc, Int.mul_left_comm]

def pmul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: p, q => axpy c m q (pmul p q)

theorem pmul_den (L : List Int) : ∀ p q, pden L (pmul p q) = pden L p * pden L q
  | [], q => (Int.zero_mul _).symm
  | (c, m) :: p, q => by
    simp only [pmul, axpy_den, pden, pmul_den L p q, Int.add_mul]

def ppow (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | k + 1 => pmul (ppow p k) p

theorem ppow_den (L : List Int) (p : Poly) : ∀ k, pden L (ppow p k) = pden L p ^ k
  | 0 => by simp only [ppow, pden, mden, Int.mul_one, Int.add_zero, Int.pow_zero]
  | k + 1 => by simp only [ppow, pmul_den, ppow_den L p k, Int.pow_succ]

def Ex.norm : Ex → Poly
  | .at i => [(1, [i])]
  | .num z => bif decide (z = 0) then [] else [(z, [])]
  | .add a b => axpy 1 [] a.norm b.norm
  | .sub a b => axpy (-1) [] b.norm a.norm
  | .neg a => axpy (-1) [] a.norm []
  | .mul a b => pmul a.norm b.norm
  | .pow a k => ppow a.norm k

theorem Ex.norm_den (L : List Int) : ∀ e : Ex, pden L e.norm = e.den L
  | .at i => by simp only [norm, pden, mden, den, Int.one_mul, Int.mul_one, Int.add_zero]
  | .num z => by
    unfold norm
    cases h : (decide (z = 0)) with
    | true => rw [beq0 h]; rfl
    | false => simp only [Bool.cond_false, pden, mden, den, Int.mul_one, Int.add_zero]
  | .add a b => by
    simp only [norm, axpy_den, norm_den L a, norm_den L b, mden, den, Int.one_mul]
  | .sub a b => by
    simp only [norm, axpy_den, norm_den L a, norm_den L b, mden, den, Int.mul_one, Int.neg_mul,
      Int.one_mul, Int.sub_eq_add_neg, Int.add_comm]
  | .neg a => by
    simp only [norm, axpy_den, norm_den L a, mden, pden, den, Int.mul_one, Int.neg_mul,
      Int.one_mul, Int.add_zero]
  | .mul a b => by simp only [norm, pmul_den, norm_den L a, norm_den L b, den]
  | .pow a k => by simp only [norm, ppow_den, norm_den L a, den]

/-! ### Reading terms -/

class Ix (L : List Int) (x : Int) (i : outParam Nat) : Prop where
  eq : x = nth L i
instance (priority := high) ixHead {x L} : Ix (x :: L) x 0 := ⟨rfl⟩
instance (priority := low) ixTail {x y L i} [h : Ix L x i] : Ix (y :: L) x (i + 1) := ⟨h.eq⟩

class Rd (L : List Int) (x : Int) (e : outParam Ex) : Prop where
  eq : x = e.den L
instance (priority := low) rdAt {L x i} [h : Ix L x i] : Rd L x (.at i) := ⟨h.eq⟩
instance (priority := 10) rdNum {L n} [OfNat Int n] : Rd L (no_index (OfNat.ofNat n)) (.num (OfNat.ofNat n)) :=
  ⟨rfl⟩
instance rdAdd {L x y e f} [h : Rd L x e] [g : Rd L y f] : Rd L (x + y) (.add e f) :=
  ⟨by rw [h.eq, g.eq]; rfl⟩
instance rdSub {L x y e f} [h : Rd L x e] [g : Rd L y f] : Rd L (x - y) (.sub e f) :=
  ⟨by rw [h.eq, g.eq]; rfl⟩
instance rdMul {L x y e f} [h : Rd L x e] [g : Rd L y f] : Rd L (x * y) (.mul e f) :=
  ⟨by rw [h.eq, g.eq]; rfl⟩
instance rdNeg {L x e} [h : Rd L x e] : Rd L (-x) (.neg e) := ⟨by rw [h.eq]; rfl⟩
instance rdPow {L x e} {k : Nat} [h : Rd L x e] : Rd L (x ^ k) (.pow e k) := ⟨by rw [h.eq]; rfl⟩
instance rdCastAdd {L} {a b : Nat} {e f} [h : Rd L (a : Int) e] [g : Rd L (b : Int) f] :
    Rd L ((a + b : Nat) : Int) (.add e f) := ⟨by rw [Int.natCast_add, h.eq, g.eq]; rfl⟩
instance rdCastMul {L} {a b : Nat} {e f} [h : Rd L (a : Int) e] [g : Rd L (b : Int) f] :
    Rd L ((a * b : Nat) : Int) (.mul e f) := ⟨by rw [Int.natCast_mul, h.eq, g.eq]; rfl⟩
instance (priority := 10) rdCastNum {L} {n : Nat} : Rd L ((no_index (OfNat.ofNat n) : Nat) : Int) (.num (Int.ofNat n)) :=
  ⟨rfl⟩

theorem ring_sound (L : List Int) {x y : Int} {e f : Ex} [h : Rd L x e] [g : Rd L y f]
    (c : (Ex.sub e f).norm.isEmpty = true) : x = y := by
  have z : pden L (Ex.sub e f).norm = 0 := by
    cases q : (Ex.sub e f).norm with
    | nil => rfl
    | cons _ _ => rw [q] at c; cases c
  rw [Ex.norm_den] at z
  rw [h.eq, g.eq]
  exact Int.eq_of_sub_eq_zero z

/-- `ring_int [x, y]` proves an identity between polynomials in the listed integers. -/
macro "ring_int" "[" xs:term,* "]" : tactic =>
  `(tactic| set_option synthInstance.maxHeartbeats 1000000 in set_option synthInstance.maxSize 8192 in exact Eim1.ring_sound [$xs,*] (by decide +kernel))

/-! ### Linear systems -/

/-- Split a form into its constant and the rest. The constant monomial sorts first. -/
def konst : Poly → Int
  | [] => 0
  | (c, []) :: _ => c
  | (_, _ :: _) :: _ => 0
def rest : Poly → Poly
  | [] => []
  | (_, []) :: p => p
  | (c, i :: m) :: p => (c, i :: m) :: p

theorem split_den (L : List Int) : ∀ p, pden L p = konst p + pden L (rest p)
  | [] => rfl
  | (c, []) :: p => by simp only [konst, rest, pden, mden, Int.mul_one]
  | (c, i :: m) :: p => by simp only [konst, rest, Int.zero_add]

def content : Poly → Nat
  | [] => 0
  | (c, _) :: p => Nat.gcd c.natAbs (content p)

def divAll (g : Int) : Poly → Poly
  | [] => []
  | (c, m) :: p => (c / g, m) :: divAll g p

def divOk (g : Int) : Poly → Bool
  | [] => true
  | (c, _) :: p => decide (g * (c / g) = c) && divOk g p

theorem divAll_den (L : List Int) (g : Int) :
    ∀ p, divOk g p = true → g * pden L (divAll g p) = pden L p
  | [], _ => Int.mul_zero _
  | (c, m) :: p, h => by
    unfold divOk at h
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    have h1 : g * (c / g) = c := of_decide_eq_true h1
    simp only [divAll, pden, Int.mul_add, divAll_den L g p h2]
    rw [← Int.mul_assoc, h1]

def tightenBy (p : Poly) (g k : Int) : Poly :=
  bif decide (1 < g) && (divOk g (rest p) && decide (0 < g * (1 - k) + konst p)) then
    (bif decide (k = 0) then divAll g (rest p) else (k, []) :: divAll g (rest p))
  else p

/-- Divide `p <= 0` by the content of its variable part and round the constant. -/
def tighten (p : Poly) : Poly :=
  tightenBy p (content (rest p)) (-((-(konst p)) / (content (rest p) : Int)))

theorem round_step {g y c k : Int} (hg : 0 < g) (h : c + g * y ≤ 0) (hk : 0 < g * (1 - k) + c) :
    k + y ≤ 0 := by
  have h1 : g * y < g * (1 - k) := by
    have a : g * y ≤ -c := by
      have := Int.add_le_add_left h (-c)
      rwa [Int.neg_add_cancel_left, Int.add_zero] at this
    have b : -c < g * (1 - k) := by
      have := Int.add_lt_add_right hk (-c)
      rwa [Int.zero_add, Int.add_neg_cancel_right] at this
    exact Int.lt_of_le_of_lt a b
  have h2 : y < 1 - k := Int.lt_of_mul_lt_mul_left h1 (Int.le_of_lt hg)
  have h3 := Int.add_lt_add_left h2 k
  rw [Int.add_comm k (1 - k), Int.sub_add_cancel] at h3
  exact Int.le_of_lt_add_one (by rwa [Int.zero_add])

theorem tightenBy_le (L : List Int) (p : Poly) (g k : Int) (h : pden L p ≤ 0) :
    pden L (tightenBy p g k) ≤ 0 := by
  unfold tightenBy
  cases c : (decide (1 < g) && (divOk g (rest p) && decide (0 < g * (1 - k) + konst p))) with
  | false => exact h
  | true =>
    have ⟨c1, c2⟩ := (Bool.and_eq_true _ _).mp c
    have ⟨c2, c3⟩ := (Bool.and_eq_true _ _).mp c2
    have c1 : 1 < g := of_decide_eq_true c1
    have c3 : 0 < g * (1 - k) + konst p := of_decide_eq_true c3
    rw [split_den, ← divAll_den L g _ c2] at h
    have := round_step (Int.lt_trans (by decide) c1) h c3
    cases e : (decide (k = 0)) with
    | true => rw [beq0 e, Int.zero_add] at this; exact this
    | false => simpa only [Bool.cond_true, Bool.cond_false, pden, mden, Int.mul_one] using this

theorem tighten_le (L : List Int) (p : Poly) (h : pden L p ≤ 0) : pden L (tighten p) ≤ 0 :=
  tightenBy_le L p _ _ h

def coef (m : Mono) : Poly → Int
  | [] => 0
  | (c, n) :: p => bif meq m n then c else coef m p

def comb (m : Mono) (p q : Poly) : Poly :=
  let a := coef m p
  let b := coef m q
  tighten (axpy (-b) [] p (axpy a [] q []))

theorem comb_le (L : List Int) (m : Mono) (p q : Poly) (ha : 0 < coef m p) (hb : coef m q < 0)
    (hp : pden L p ≤ 0) (hq : pden L q ≤ 0) : pden L (comb m p q) ≤ 0 := by
  unfold comb
  apply tighten_le
  simp only [axpy_den, mden, Int.mul_one, pden, Int.add_zero]
  have h1 := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt (Int.neg_pos_of_neg hb))
  have h2 := Int.mul_le_mul_of_nonneg_left hq (Int.le_of_lt ha)
  rw [Int.mul_zero] at h1 h2
  exact Int.add_le_add h1 h2

/-- Every form is at most zero. -/
def Sat (L : List Int) : List Poly → Prop
  | [] => True
  | p :: hs => pden L p ≤ 0 ∧ Sat L hs

theorem Sat.app {L} : ∀ {a b}, Sat L a → Sat L b → Sat L (a ++ b)
  | [], _, _, h => h
  | _ :: _, _, h, g => ⟨h.1, Sat.app h.2 g⟩

def pairs (m : Mono) (p : Poly) : List Poly → List Poly
  | [] => []
  | q :: qs => bif decide (coef m q < 0) then comb m p q :: pairs m p qs else pairs m p qs

theorem pairs_sat (L : List Int) (m : Mono) (p : Poly) (ha : 0 < coef m p) (hp : pden L p ≤ 0) :
    ∀ qs, Sat L qs → Sat L (pairs m p qs)
  | [], _ => trivial
  | q :: qs, h => by
    unfold pairs
    cases e : decide (coef m q < 0) with
    | true => exact ⟨comb_le L m p q ha (of_decide_eq_true e) hp h.1, pairs_sat L m p ha hp qs h.2⟩
    | false => exact pairs_sat L m p ha hp qs h.2

def elim (m : Mono) (all : List Poly) : List Poly → List Poly
  | [] => []
  | p :: ps =>
    bif decide (coef m p = 0) then p :: elim m all ps
    else bif decide (0 < coef m p) then pairs m p all ++ elim m all ps else elim m all ps

theorem elim_sat (L : List Int) (m : Mono) (all : List Poly) (ha : Sat L all) :
    ∀ ps, Sat L ps → Sat L (elim m all ps)
  | [], _ => trivial
  | p :: ps, h => by
    unfold elim
    cases decide (coef m p = 0) with
    | true => exact ⟨h.1, elim_sat L m all ha ps h.2⟩
    | false =>
      cases e : decide (0 < coef m p) with
      | true =>
        exact Sat.app (pairs_sat L m p (of_decide_eq_true e) h.1 all ha) (elim_sat L m all ha ps h.2)
      | false => exact elim_sat L m all ha ps h.2

def bad : List Poly → Bool
  | [] => false
  | p :: hs => ((rest p).isEmpty && decide (0 < konst p)) || bad hs

theorem bad_unsat (L : List Int) : ∀ hs, bad hs = true → ¬ Sat L hs
  | [], h => by cases h
  | p :: hs, h => fun s => by
    unfold bad at h
    cases e : ((rest p).isEmpty && decide (0 < konst p)) with
    | false => rw [e, Bool.false_or] at h; exact bad_unsat L hs h s.2
    | true =>
      have ⟨e1, e2⟩ := (Bool.and_eq_true _ _).mp e
      have e2 : 0 < konst p := of_decide_eq_true e2
      have := s.1
      rw [split_den] at this
      cases r : rest p with
      | nil => rw [r] at this; simp only [pden, Int.add_zero] at this; exact absurd e2 (Int.not_lt.mpr this)
      | cons _ _ => rw [r] at e1; cases e1

def count (m : Mono) : List Poly → Nat × Nat
  | [] => (0, 0)
  | p :: hs =>
    let r := count m hs
    bif decide (coef m p = 0) then r
    else bif decide (0 < coef m p) then (r.1 + 1, r.2) else (r.1, r.2 + 1)

/-- The cheapest monomial to eliminate. -/
def pick (all : List Poly) : List Poly → Option (Nat × Mono) → Option (Nat × Mono)
  | [], b => b
  | p :: hs, b => pick all hs ((rest p).foldl (fun b t =>
      let r := count t.2 all
      let s := r.1 * r.2
      match b with
      | none => some (s, t.2)
      | some (k, _) => bif Nat.blt s k then some (s, t.2) else b) b)

def refute : Nat → List Poly → Bool
  | 0, hs => bad hs
  | n + 1, hs => bif bad hs then true else
    match pick hs hs none with
    | none => false
    | some (_, m) => refute n (elim m hs hs)

theorem refute_unsat (L : List Int) : ∀ n hs, refute n hs = true → ¬ Sat L hs
  | 0, hs, h => bad_unsat L hs h
  | n + 1, hs, h => fun s => by
    unfold refute at h
    cases e : bad hs with
    | true => exact bad_unsat L hs e s
    | false =>
      rw [e] at h
      cases f : pick hs hs none with
      | none => rw [f] at h; cases h
      | some b => rw [f] at h; exact refute_unsat L n _ h (elim_sat L b.2 hs s hs s)

/-! ### Reading hypotheses and goals -/

def All (L : List Int) : List Ex → Prop
  | [] => True
  | e :: es => e.den L ≤ 0 ∧ All L es

theorem All.app {L} : ∀ {a b}, All L a → All L b → All L (a ++ b)
  | [], _, _, h => h
  | _ :: _, _, h, g => ⟨h.1, All.app h.2 g⟩

theorem All.sat {L} : ∀ {es}, All L es → Sat L (es.map fun e => tighten e.norm)
  | [], _ => trivial
  | e :: _, h => ⟨tighten_le L _ (by rw [Ex.norm_den]; exact h.1), All.sat h.2⟩

class Hy (L : List Int) (p : Prop) (es : outParam (List Ex)) : Prop where
  out : p → All L es

theorem le_form {a b : Int} (h : a ≤ b) : a - b ≤ 0 := Int.sub_nonpos_of_le h
theorem lt_form {a b : Int} (h : a < b) : a + 1 - b ≤ 0 := Int.sub_nonpos_of_le h

instance hyTrue {L} : Hy L True [] := ⟨fun _ => trivial⟩
instance hyAnd {L p q a b} [h : Hy L p a] [g : Hy L q b] : Hy L (p ∧ q) (a ++ b) :=
  ⟨fun w => All.app (h.out w.1) (g.out w.2)⟩
instance hyLe {L} {a b : Int} {e f} [h : Rd L a e] [g : Rd L b f] : Hy L (a ≤ b) [.sub e f] :=
  ⟨fun w => ⟨by have := le_form w; rw [h.eq, g.eq] at this; exact this, trivial⟩⟩
instance hyLt {L} {a b : Int} {e f} [h : Rd L a e] [g : Rd L b f] :
    Hy L (a < b) [.sub (.add e (.num 1)) f] :=
  ⟨fun w => ⟨by have := lt_form w; rw [h.eq, g.eq] at this; exact this, trivial⟩⟩
instance hyEq {L} {a b : Int} {e f} [h : Rd L a e] [g : Rd L b f] :
    Hy L (a = b) [.sub e f, .sub f e] :=
  ⟨fun w => ⟨by have := le_form (Int.le_of_eq w); rw [h.eq, g.eq] at this; exact this,
    by have := le_form (Int.le_of_eq w.symm); rw [h.eq, g.eq] at this; exact this, trivial⟩⟩
instance hyNle {L} {a b : Int} {es} [h : Hy L (b < a) es] : Hy L (¬ a ≤ b) es :=
  ⟨fun w => h.out (Int.not_le.mp w)⟩
instance hyNlt {L} {a b : Int} {es} [h : Hy L (b ≤ a) es] : Hy L (¬ a < b) es :=
  ⟨fun w => h.out (Int.not_lt.mp w)⟩
instance hyNatLe {L} {a b : Nat} {es} [h : Hy L ((a : Int) ≤ (b : Int)) es] : Hy L (a ≤ b) es :=
  ⟨fun w => h.out (Int.ofNat_le.mpr w)⟩
instance hyNatLt {L} {a b : Nat} {es} [h : Hy L ((a : Int) < (b : Int)) es] : Hy L (a < b) es :=
  ⟨fun w => h.out (Int.ofNat_lt.mpr w)⟩
instance hyNatEq {L} {a b : Nat} {es} [h : Hy L ((a : Int) = (b : Int)) es] : Hy L (a = b) es :=
  ⟨fun w => h.out (congrArg _ w)⟩
instance hyNatNle {L} {a b : Nat} {es} [h : Hy L (b < a) es] : Hy L (¬ a ≤ b) es :=
  ⟨fun w => h.out (Nat.lt_of_not_le w)⟩
instance hyNatNlt {L} {a b : Nat} {es} [h : Hy L (b ≤ a) es] : Hy L (¬ a < b) es :=
  ⟨fun w => h.out (Nat.le_of_not_lt w)⟩

/-- A goal holds as soon as each of the listed systems is contradictory. -/
class Go (L : List Int) (p : Prop) (cs : outParam (List (List Ex))) : Prop where
  out : (∀ c, c ∈ cs → ¬ All L c) → p

instance goFalse {L} : Go L False [[]] := ⟨fun w => w [] (.head _) trivial⟩
instance goLe {L} {a b : Int} {es} [h : Hy L (b < a) es] : Go L (a ≤ b) [es] :=
  ⟨fun w => Int.not_lt.mp fun q => w es (.head _) (h.out q)⟩
instance goLt {L} {a b : Int} {es} [h : Hy L (b ≤ a) es] : Go L (a < b) [es] :=
  ⟨fun w => Int.not_le.mp fun q => w es (.head _) (h.out q)⟩
instance goEq {L} {a b : Int} {es fs} [h : Hy L (b < a) es] [g : Hy L (a < b) fs] :
    Go L (a = b) [es, fs] :=
  ⟨fun w => Int.le_antisymm (Int.not_lt.mp fun q => w es (.head _) (h.out q))
    (Int.not_lt.mp fun q => w fs (.tail _ (.head _)) (g.out q))⟩
instance goNot {L} {p : Prop} {es} [h : Hy L p es] : Go L (¬ p) [es] :=
  ⟨fun w q => w es (.head _) (h.out q)⟩
instance goNatLe {L} {a b : Nat} {cs} [h : Go L ((a : Int) ≤ (b : Int)) cs] : Go L (a ≤ b) cs :=
  ⟨fun w => Int.ofNat_le.mp (h.out w)⟩
instance goNatLt {L} {a b : Nat} {cs} [h : Go L ((a : Int) < (b : Int)) cs] : Go L (a < b) cs :=
  ⟨fun w => Int.ofNat_lt.mp (h.out w)⟩
instance goNatEq {L} {a b : Nat} {cs} [h : Go L ((a : Int) = (b : Int)) cs] : Go L (a = b) cs :=
  ⟨fun w => Int.ofNat.inj (h.out w)⟩

def allRefuted (hs : List Ex) : List (List Ex) → Bool
  | [] => true
  | c :: cs => refute 40 ((c ++ hs).map fun e => tighten e.norm) && allRefuted hs cs

theorem allRefuted_out {L : List Int} {hs : List Ex} (h : All L hs) :
    ∀ cs, allRefuted hs cs = true → ∀ c, c ∈ cs → ¬ All L c
  | [], _, _, m => by cases m
  | d :: cs, w, c, m => fun a => by
    have ⟨w1, w2⟩ := (Bool.and_eq_true _ _).mp w
    cases m with
    | head => exact refute_unsat L _ _ w1 (All.sat (All.app a h))
    | tail _ m => exact allRefuted_out h cs w2 c m a

theorem lin_sound (L : List Int) {q p : Prop} {es : List Ex} {cs : List (List Ex)}
    [h : Hy L q es] [g : Go L p cs] (w : q) (c : allRefuted es cs = true) : p :=
  g.out (allRefuted_out (h.out w) cs c)

theorem pos_cast (n : Nat) : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n

/-- `lin_int [x, y] [n, m] [h, k]` proves a linear goal from the listed integers, naturals
and facts. Products of atoms count as atoms of their own. -/
syntax "lin_int" "[" term,* "]" "[" term,* "]" "[" term,* "]" : tactic
macro_rules
  | `(tactic| lin_int [$xs,*] [$ns,*] [$hs,*]) => do
    let mut w : Lean.TSyntax `term ← `(True.intro)
    for n in ns.getElems.reverse do w ← `(And.intro (Eim1.pos_cast $n) $w)
    for h in hs.getElems.reverse do w ← `(And.intro $h $w)
    let mut l : Lean.TSyntax `term ← `(([] : List Int))
    for n in ns.getElems.reverse do l ← `((($n : Nat) : Int) :: $l)
    for x in xs.getElems.reverse do l ← `(($x : Int) :: $l)
    `(tactic| set_option synthInstance.maxHeartbeats 1000000 in set_option synthInstance.maxSize 8192 in exact Eim1.lin_sound $l $w (by decide +kernel))

end Eim1
