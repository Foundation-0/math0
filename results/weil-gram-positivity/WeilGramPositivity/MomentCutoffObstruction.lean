/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import WeilGramPositivity.WeilGram

namespace WeilGramPositivity.Moments

/-- Sparse Newton recursion. The coefficient at lag d contributes -d*a_d at
the boundary, then -a_d*s_(n-d). Only lags m and 2m can contribute. -/
def newton (m : Nat) (q c : Int) (n : Nat) : Int :=
  if n = 0 then 2*m else
    (if n = m then m*c else if _h : 0 < m ∧ m < n then c*newton m q c (n-m) else 0) -
    (if n = 2*m then (2*m : Int)*q^m
      else if _h : 0 < m ∧ 2*m < n then q^m*newton m q c (n-2*m) else 0)
termination_by n
decreasing_by all_goals omega

def large (m : Nat) (q : Int) := 2*q^m+1

theorem initial_zero (m : Nat) (q c : Int) (n : Nat) (hn : 0 < n) (h : n < m) :
    newton m q c n = 0 := by
  rw [newton]
  rw [ite_eq_right (show n ≠ 0 by omega)]
  simp [show n ≠ m by omega,show ¬m < n by omega,show n ≠ 2*m by omega,
    show ¬2*m < n by omega]

theorem middle (m : Nat) (q c : Int) (hm : 2 ≤ m) : newton m q c m = m*c := by
  rw [newton]
  simp [show m ≠ 0 by omega, show m ≠ 2*m by omega, show ¬2*m < m by omega]

theorem first_difference (m : Nat) (q : Int) (hm : 2 ≤ m) (hq : 1 ≤ q) :
    newton m q 0 m = 0 ∧ newton m q (large m q) m = m*(2*q^m+1) ∧
    0 < newton m q (large m q) m := by
  rw [middle _ _ _ hm, middle _ _ _ hm]
  have := Int.pow_pos (m := m) (show 0 < q by omega)
  exact ⟨Int.mul_zero _,rfl,Int.mul_pos (by omega) (by unfold large; omega)⟩

def poly (m : Nat) (q c x : Int) := x^(2*m)-c*x^m+q^m

/-- Clear the denominator in x^(2m) P(q/x) = q^m P(x). -/
theorem reciprocal (m : Nat) (q c x : Int) :
    q^(2*m)-c*q^m*x^m+q^m*x^(2*m) = q^m*poly m q c x := by
  unfold poly
  rw [Nat.two_mul,Int.pow_add,Int.pow_add]
  grind

theorem negative_value (m : Nat) (q : Int) (hq : 1 ≤ q) :
    poly m q (large m q) q = -(q^(2*m)) ∧ poly m q (large m q) q < 0 := by
  have e : poly m q (large m q) q = -(q^(2*m)) := by
    unfold poly large
    rw [Nat.two_mul,Int.pow_add]
    grind
  have := Int.pow_pos (m := 2*m) (show 0 < q by omega)
  omega

/-- Even giving a test the entire block, including the degree and diagonal,
cannot recover the middle coefficient. -/
def block (K m : Nat) (q c : Int) (i j : Fin (K+1)) :=
  gram q (newton m q c) i.val j.val

theorem diagonal (K m : Nat) (q c : Int) (h : K < m) (i j : Fin (K+1)) :
    block K m q c i j = if i = j then q^i.val * (2*m : Int) else 0 := by
  unfold block gram
  split
  · next e =>
    subst j
    simp [newton]
  · next ne =>
    rw [initial_zero _ _ _ _ (by omega) (by omega), Int.mul_zero]

theorem positive_diagonal (K m : Nat) (q c : Int) (h : K < m) (hq : 1 ≤ q)
    (i : Fin (K+1)) : 0 < block K m q c i i := by
  rw [diagonal _ _ _ _ h,ite_eq_left rfl]
  exact Int.mul_pos (Int.pow_pos (by omega)) (by omega)

theorem indistinguishable (K m : Nat) (q a b : Int) (h : K < m) :
    (∀ n, 1 ≤ n → n ≤ K → newton m q a n = newton m q b n) ∧
    block K m q a = block K m q b := by
  constructor
  · intro n hn hk
    rw [initial_zero _ _ _ _ hn (by omega),initial_zero _ _ _ _ hn (by omega)]
  · funext i j
    rw [diagonal _ _ _ _ h,diagonal _ _ _ _ h]

open Lean.Grind
attribute [local instance] Ring.intCast

section Roots
variable {R : Type} [Field R]

def normSq (z : R × R) := z.1*z.1 + z.2*z.2

def power (z : R × R) : Nat → R × R
  | 0 => (1,0)
  | n+1 =>
    let (u,v) := power z n
    (u*z.1-v*z.2, u*z.2+v*z.1)

theorem norm_power (z : R × R) (m : Nat) :
    normSq (power z m) = (normSq z)^m := by
  induction m with
  | zero => simp [normSq,power,Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ, ← ih]
    simp only [power,normSq]
    grind

/-- Evaluate (z^m)^2 - c*z^m + q^m in real and imaginary coordinates. -/
def Root (m : Nat) (q c : Int) (z : R × R) : Prop :=
  let (u,v) := power z m
  u*u-v*v-(c : R)*u+(q : R)^m = 0 ∧ 2*u*v-(c : R)*v = 0

def Pure (R : Type) [Field R] (m : Nat) (q c : Int) : Prop :=
  ∀ z : R × R, Root m q c z → normSq z = (q : R)

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

private theorem pow_bounds {x B : R} (hx : 0 ≤ x) (h : x ≤ B) (k : Nat) :
    0 ≤ x^k ∧ x^k ≤ B^k := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; grind
  | succ k ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    have := OrderedRing.mul_le_mul_of_nonneg_right ih.2 hx
    have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ B^k by grind)
    exact ⟨OrderedRing.mul_nonneg ih.1 hx, by grind⟩

private theorem pow_strict {a b : R} (ha : 0 ≤ a) (h : a < b) (n : Nat) :
    a^(n+1) < b^(n+1) := by
  induction n with
  | zero => rw [Semiring.pow_one,Semiring.pow_one]; exact h
  | succ n ih =>
    rw [Semiring.pow_succ _ (n+1),Semiring.pow_succ _ (n+1)]
    have := OrderedRing.mul_le_mul_of_nonneg_left (show a ≤ b by grind) (pow_bounds ha (show a ≤ b by grind) (n+1)).1
    have := OrderedRing.mul_lt_mul_of_pos_right ih (show 0 < b by grind)
    grind

theorem pure_zero (m : Nat) (q : Int) (hm : 2 ≤ m) (hq : 1 ≤ q) :
    Pure R m q 0 := by
  intro z hz
  have hq' := OrderedRing.pos_intCast_of_pos (R := R) q (by omega)
  have hQ : 0 < (q : R)^m := by
    rw [← Ring.intCast_pow]
    exact OrderedRing.pos_intCast_of_pos _ (Int.pow_pos (by omega))
  have e : normSq (power z m) = (q : R)^m := by
    simp only [Root,Ring.intCast_zero] at hz
    unfold normSq
    generalize power z m = w at *
    have zero : w.1 = 0 ∨ w.2 = 0 := by grind
    have hs : 0 ≤ w.1^2 := OrderedRing.sq_nonneg
    rcases zero with h|h
    · have : w.1*w.1-w.2*w.2+(q : R)^m = 0 := by grind
      grind
    · have : w.1^2 + (q : R)^m = 0 := by grind
      grind
  rw [norm_power] at e
  have nn : 0 ≤ normSq z := by
    have := OrderedRing.sq_nonneg (a := z.1)
    have := OrderedRing.sq_nonneg (a := z.2)
    have : normSq z = z.1^2 + z.2^2 := by unfold normSq; grind
    grind
  cases m with
  | zero => omega
  | succ k =>
    have left := pow_strict nn (b := (q : R))
    have right := pow_strict (a := (q : R)) (b := normSq z) (by grind)
    have h₁ : ¬ normSq z < (q : R) := fun h => by have := left h k; grind
    have h₂ : ¬ (q : R) < normSq z := fun h => by have := right h k; grind
    grind

/-- The real witness uses positive nth roots in the ordered field. -/
def Radicals (R : Type) [Field R] [LT R] :=
  ∀ a : R, 0 < a → ∀ n : Nat, 0 < n → ∃ x : R, 0 < x ∧ x^n = a

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem real_power (x : R) (n : Nat) : power (x,0) n = (x^n,0) := by
  induction n with
  | zero => rw [power, Semiring.pow_zero]
  | succ n ih =>
    simp only [power,ih,Semiring.pow_succ,Prod.mk.injEq]
    grind

theorem escaping_root (rad : Radicals R) (m : Nat) (q : Int) (hm : 2 ≤ m) (hq : 1 ≤ q) :
    ∃ x : R, 0 < x ∧ (q : R) < x ∧ (q : R) < x*x ∧ Root m q (large m q) (x,0) := by
  let Q := (q : R)^m
  have one : (1 : R) ≤ q := by
    have := OrderedRing.nonneg_intCast_of_nonneg (R := R) (q-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_one] at this
    grind
  have sq : 0 ≤ Q^2 := OrderedRing.sq_nonneg
  obtain ⟨d,hd,ed⟩ := rad (4*Q^2+1) (by grind) 2 (by decide)
  let u := (2*Q+1+d)/2
  have eq : 2*u = 2*Q+1+d := by unfold u; grind
  have hu : Q < u := by grind
  have positive : 0 < Q := by
    unfold Q
    rw [← Ring.intCast_pow]
    exact OrderedRing.pos_intCast_of_pos _ (Int.pow_pos (by omega))
  obtain ⟨x,hx,ex⟩ := rad u (by grind) m (by omega)
  have gt : (q : R) < x := by
    have h : (q : R)^m < x^m := by rw [ex]; exact hu
    cases m with
    | zero => omega
    | succ k =>
      have ne : x ≠ (q : R) := by grind
      have le : ¬ x < (q : R) := fun e => by
        have := pow_strict (show 0 ≤ x by grind) e k
        grind
      grind
  have gt₂ := OrderedRing.mul_lt_mul_of_pos_right (show 1 < x by grind) hx
  refine ⟨x,hx,gt,by grind,?_⟩
  have cast : (large m q : R) = 2*Q+1 := by
    unfold large Q
    rw [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_pow,Ring.intCast_one,Ring.intCast_ofNat]
  simp only [Root,real_power,ex,cast]
  change u*u-0*0-(2*Q+1)*u+Q = 0 ∧ 2*u*0-(2*Q+1)*0 = 0
  grind

theorem impure_large (rad : Radicals R) (m : Nat) (q : Int) (hm : 2 ≤ m) (hq : 1 ≤ q) :
    ¬ Pure R m q (large m q) := by
  obtain ⟨x,_,_,gt,hx⟩ := escaping_root rad m q hm hq
  intro h
  have e := h _ hx
  simp only [normSq] at e
  grind

/-- A classifier may see the degree, all K initial moments, and every entry
of the leading (K+1)-block, hence any collection of its minors. -/
theorem no_fixed_cutoff_of_radicals (rad : Radicals R) (K : Nat) (q : Int) (hq : 1 ≤ q) :
    ¬ ∃ test : Nat → (Fin K → Int) → (Fin (K+1) → Fin (K+1) → Int) → Prop,
      ∀ m : Nat, 2 ≤ m → 2*K < 2*m → ∀ c : Int,
        test (2*m) (fun i => newton m q c (i.val+1)) (block K m q c) ↔ Pure R m q c := by
  rintro ⟨test,correct⟩
  let m := K+2
  have hm : 2 ≤ m := by unfold m; omega
  have big : K < m := by unfold m; omega
  have ok := correct m hm (by omega)
  obtain ⟨same,mat⟩ := indistinguishable K m q 0 (large m q) big
  have moments : (fun i : Fin K => newton m q 0 (i.val+1)) =
      (fun i : Fin K => newton m q (large m q) (i.val+1)) :=
    funext fun i => same _ (by omega) (by omega)
  have yes := (ok 0).mpr (pure_zero m q hm hq)
  rw [moments,mat] at yes
  exact impure_large rad m q hm hq ((ok _).mp yes)

/-- Least upper bounds for nonempty bounded subsets of the ordered field. -/
def Complete (R : Type) [LE R] : Prop :=
  ∀ S : R → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) →
    ∃ s, (∀ x, S x → x ≤ s) ∧ ∀ b, (∀ x, S x → x ≤ b) → s ≤ b

/-- On [0,B] a change of size d changes the power by at most L*d. -/
private theorem power_bound (B : R) (hB : 0 < B) (k : Nat) :
    ∃ L : R, 0 < L ∧ ∀ x y : R, 0 ≤ x → x ≤ y → y ≤ B →
      y^k-x^k ≤ L*(y-x) := by
  induction k with
  | zero =>
    refine ⟨1,by grind,?_⟩
    intro x y hx h hy
    rw [Semiring.pow_zero,Semiring.pow_zero]
    grind
  | succ k ih =>
    obtain ⟨L,hL,bound⟩ := ih
    have pos := OrderedRing.mul_pos hL hB
    have nn := (pow_bounds (x := B) (B := B) (by grind) (by grind) k).1
    refine ⟨L*B+B^k,by grind,?_⟩
    intro x y hx h hy
    have a := OrderedRing.mul_le_mul_of_nonneg_right (bound x y hx h hy) hx
    have b := OrderedRing.mul_le_mul_of_nonneg_left (show x ≤ B by grind)
      (OrderedRing.mul_nonneg (show 0 ≤ L by grind) (show 0 ≤ y-x by grind))
    have c := OrderedRing.mul_le_mul_of_nonneg_right
      (pow_bounds (by grind) hy k).2 (show 0 ≤ y-x by grind)
    have e : y^(k+1)-x^(k+1) = (y^k-x^k)*x + y^k*(y-x) := by
      rw [Semiring.pow_succ,Semiring.pow_succ]
      grind
    have f : (L*B+B^k)*(y-x) = L*(y-x)*B+B^k*(y-x) := by grind
    grind

private theorem small_step (L ε b : R) (hL : 0 < L) (he : 0 < ε) (hb : 0 < b) :
    ∃ d, 0 < d ∧ d ≤ b ∧ L*d < ε := by
  let t := ε/(2*L)
  have e : L*t = ε/2 := by unfold t; grind
  have e' : 2*(ε/2) = ε := by grind
  have hp : 0 < L*t := by grind
  have := OrderedRing.mul_pos_iff.mp hp
  by_cases h : t ≤ b
  · exact ⟨t,by grind,h,by grind⟩
  · have := OrderedRing.mul_lt_mul_of_pos_left (show b < t by grind) hL
    exact ⟨b,hb,by grind,by grind⟩


theorem radicals_of_complete (complete : Complete R) : Radicals R := by
  intro a ha n hn
  cases n with
  | zero => omega
  | succ k =>
    let B := a+1
    have hB : 1 < B := by unfold B; grind
    have largeB : a < B^(k+1) := by
      have h := (pow_bounds (show (0 : R) ≤ 1 by grind) (show 1 ≤ B by grind) k).2
      rw [Semiring.one_pow] at h
      have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ B by grind)
      rw [Semiring.pow_succ]
      unfold B at *
      grind
    let S := fun x : R => 0 ≤ x ∧ x ≤ B ∧ x^(k+1) ≤ a
    have z : (0 : R)^(k+1) = 0 := by rw [Semiring.pow_succ]; grind
    have member : S 0 := by unfold S; grind
    obtain ⟨s,ub,least⟩ := complete S ⟨0,member⟩ ⟨B, fun _ h => h.2.1⟩
    have slo := ub _ member
    have shi := least B (fun _ h => h.2.1)
    obtain ⟨L,hL,bound⟩ := power_bound B (by grind) (k+1)
    have lower : ¬ s^(k+1) < a := by
      intro h
      have ne : s ≠ B := by grind
      obtain ⟨d,hd,hb,he⟩ := small_step L (a-s^(k+1)) (B-s) hL (by grind) (by grind)
      have e := bound s (s+d) slo (by grind) (by grind)
      have id : s+d-s = d := by grind
      rw [id] at e
      have := ub (s+d) (by unfold S; grind)
      grind
    have pos : 0 < s := by grind
    have upper : ¬ a < s^(k+1) := by
      intro h
      obtain ⟨d,hd,hb,he⟩ := small_step L (s^(k+1)-a) s hL (by grind) pos
      have e := bound (s-d) s (by grind) (by grind) shi
      have id : s-(s-d) = d := by grind
      rw [id] at e
      have smaller : ∀ x, S x → x ≤ s-d := by
        intro x hx
        have hx' := hx.2.2
        by_cases hle : x ≤ s-d
        · exact hle
        · have := pow_strict (show 0 ≤ s-d by grind) (show s-d < x by grind) k
          grind
      have := least _ smaller
      grind
    exact ⟨s,pos,by grind⟩

theorem no_fixed_cutoff (complete : Complete R) (K : Nat) (q : Int) (hq : 1 ≤ q) :
    ¬ ∃ test : Nat → (Fin K → Int) → (Fin (K+1) → Fin (K+1) → Int) → Prop,
      ∀ m : Nat, 2 ≤ m → 2*K < 2*m → ∀ c : Int,
        test (2*m) (fun i => newton m q c (i.val+1)) (block K m q c) ↔ Pure R m q c :=
  no_fixed_cutoff_of_radicals (radicals_of_complete complete) K q hq

end Roots

private theorem le_power (a : Int) (ha : 1 ≤ a) (m : Nat) (hm : 2 ≤ m) :
    a ≤ a^m := by
  have h := Nat.le_self_pow (show m ≠ 0 by omega) a.toNat
  have e : (a.toNat : Int)^m = a^m := by rw [Int.toNat_of_nonneg (by omega)]
  rw [← Int.natCast_pow] at e
  omega

/-- A strict integer sign bracket for the escaping root, independent of a choice
of ordered field. In particular it works at q = 1. -/
theorem sign_bracket (m : Nat) (q : Int) (hm : 2 ≤ m) (hq : 1 ≤ q) :
    q < large m q ∧ poly m q (large m q) q < 0 ∧ 0 < poly m q (large m q) (large m q) := by
  have := le_power q hq m hm
  have h : q < large m q := by unfold large; omega
  refine ⟨h,(negative_value m q hq).2,?_⟩
  let c := large m q
  have hc : c ≤ c^m := le_power c (by unfold c; omega) m hm
  have e : poly m q c c = (c^m-c)*c^m+q^m := by
    unfold poly
    rw [Nat.two_mul,Int.pow_add,Int.sub_mul]
  rw [e]
  have := Int.mul_nonneg (show 0 ≤ c^m-c by omega) (show 0 ≤ c^m by unfold c at *; omega)
  omega

def decisiveMinor (m : Nat) (q c : Int) := Weil.minor₂ (gram q (newton m q c)) 0 m

theorem minor_formula (m : Nat) (q c : Int) (hm : 2 ≤ m) :
    decisiveMinor m q c = (m : Int)^2*(4*q^m-c^2) := by
  have zero : newton m q c 0 = 2*m := by rw [newton]; simp
  simp [decisiveMinor,Weil.minor₂,gram,zero,middle _ _ _ hm]
  grind

/-- The first additional row gives opposite strict signs over the integers. -/
theorem minor_flip (m : Nat) (q : Int) (hm : 2 ≤ m) (hq : 1 ≤ q) :
    0 < decisiveMinor m q 0 ∧ decisiveMinor m q (large m q) < 0 := by
  rw [minor_formula _ _ _ hm, minor_formula _ _ _ hm]
  have mp : 0 < (m : Int)^2 := Int.pow_pos (by omega)
  have qp : 0 < q^m := Int.pow_pos (by omega)
  have e : 4*q^m - (large m q)^2 = -(4*(q^m)^2+1) := by unfold large; grind
  have := Int.sq_nonneg (q^m)
  constructor
  · exact Int.mul_pos mp (by omega)
  · have := Int.mul_lt_mul_of_pos_left (show 4*q^m-(large m q)^2 < 0 by omega) mp
    omega

end WeilGramPositivity.Moments
