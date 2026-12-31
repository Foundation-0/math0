import Init

namespace LaverRank
open Lean.Grind

section Frame
variable {K : Type} [Field K]

abbrev Vec (K : Type) (n : Nat) := Fin n → K

/-- Additive linearity of a scalar form. -/
def IsLin {n : Nat} (f : Vec K n → K) : Prop :=
  ∀ (u v : Vec K n) (t : K), f (fun i => u i + t * v i) = f u + t * f v

/-- Additive linearity of a coordinate map. -/
def IsLinMap {n m : Nat} (L : Vec K n → Vec K m) : Prop :=
  ∀ (u v : Vec K n) (t : K), L (fun i => u i + t * v i) = fun j => L u j + t * L v j

abbrev Tri (K : Type) (a b c : Nat) := Vec K a → Vec K b → Vec K c → K

/-- A length-`r` sum of products of three linear forms. -/
inductive CP {a b c : Nat} : Nat → Tri K a b c → Prop where
  | zero : CP 0 (fun _ _ _ => 0)
  | term {r : Nat} {T : Tri K a b c} (f : Vec K a → K) (g : Vec K b → K) (h : Vec K c → K)
      (hf : IsLin f) (hg : IsLin g) (hh : IsLin h) (rest : CP r T) :
      CP (r+1) (fun x y z => f x * g y * h z + T x y z)

theorem CP.congr {a b c r : Nat} {T U : Tri K a b c} (h : CP r T) (e : T = U) : CP r U := e ▸ h

/-- Cyclic rotation of the three legs. -/
theorem CP.rot {a b c r : Nat} {T : Tri K a b c} (h : CP r T) :
    CP r (fun y z x => T x y z) := by
  induction h with
  | zero => exact CP.zero
  | @term r T f g h hf hg hh _ ih =>
    refine (CP.term g h f hg hh hf ih).congr ?_
    funext y z x
    grind

/-- Exchange of the first two legs. -/
theorem CP.swap {a b c r : Nat} {T : Tri K a b c} (h : CP r T) :
    CP r (fun y x z => T x y z) := by
  induction h with
  | zero => exact CP.zero
  | @term r T f g h hf hg hh _ ih =>
    refine (CP.term g f h hg hf hh ih).congr ?_
    funext y x z
    grind

theorem IsLin.comp {n m : Nat} {f : Vec K m → K} {L : Vec K n → Vec K m}
    (hf : IsLin f) (hL : IsLinMap L) : IsLin (fun x => f (L x)) := by
  intro u v t
  show f (L (fun i => u i + t * v i)) = f (L u) + t * f (L v)
  rw [hL u v t]
  exact hf (L u) (L v) t

/-- Linear change of coordinates on the first leg. -/
theorem CP.pre {a a' b c r : Nat} {T : Tri K a b c} (h : CP r T)
    (L : Vec K a' → Vec K a) (hL : IsLinMap L) : CP r (fun x y z => T (L x) y z) := by
  induction h with
  | zero => exact CP.zero
  | @term r T f g h hf hg hh _ ih =>
    exact CP.term (fun x => f (L x)) g h (hf.comp hL) hg hh ih

def head (K : Type) [Field K] (n : Nat) : Vec K (n+1) := fun i => if i = 0 then 1 else 0

def pad (x : Vec K n) : Vec K (n+1) := Fin.cases 0 x

theorem pad_lin : IsLinMap (pad (K := K) (n := n)) := by
  intro u v t
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · show (0 : K) = 0 + t * 0
    grind
  · rfl

/-- Elimination of one term whose form is nonzero on the head vector. -/
theorem eliminate {n : Nat} (f : Vec K (n+1) → K) (hf : IsLin f) (nz : f (head K n) ≠ 0) :
    ∃ s : Vec K n → Vec K (n+1), IsLinMap s ∧ (∀ x (i : Fin n), s x i.succ = x i) ∧
      ∀ x, f (s x) = 0 := by
  let e := head K n
  let s : Vec K n → Vec K (n+1) := fun x i => pad x i + (-(f (pad x) / f e)) * e i
  have fs : ∀ x, f (s x) = 0 := by
    intro x
    show f (fun i => pad x i + (-(f (pad x) / f e)) * e i) = 0
    rw [hf]
    have := Field.div_mul_cancel (x := f (pad x)) nz
    grind
  refine ⟨s, ?_, ?_, fs⟩
  · intro u v t
    funext i
    show pad (fun i => u i + t * v i) i + (-(f (pad (fun i => u i + t * v i)) / f e)) * e i =
      (pad u i + (-(f (pad u) / f e)) * e i) + t * (pad v i + (-(f (pad v) / f e)) * e i)
    rw [pad_lin u v t, hf]
    simp only [Field.div_eq_mul_inv]
    grind
  · intro x i
    show pad x i.succ + (-(f (pad x) / f e)) * e i.succ = x i
    have he : e i.succ = 0 := by simp [e, head, Fin.succ_ne_zero]
    rw [he]
    show x i + (-(f (pad x) / f e)) * 0 = x i
    grind

theorem pivot {n b c r : Nat} {T : Tri K (n+1) b c} (h : CP r T)
    (nz : ¬ ∀ y z, T (head K n) y z = 0) :
    ∃ s : Vec K n → Vec K (n+1), IsLinMap s ∧ (∀ x (i : Fin n), s x i.succ = x i) ∧
      ∃ k, r = k+1 ∧ CP k (fun x y z => T (s x) y z) := by
  induction h with
  | zero => exact (nz fun _ _ => rfl).elim
  | @term k T f g h hf hg hh rest ih =>
    by_cases z : f (head K n) = 0
    · have tn : ¬ ∀ y z, T (head K n) y z = 0 := by
        intro e
        apply nz
        intro y w
        show f (head K n) * g y * h w + T (head K n) y w = 0
        rw [z, e]
        grind
      obtain ⟨s, sl, st, l, el, cp⟩ := ih tn
      exact ⟨s, sl, st, l+1, by rw [el], CP.term (fun x => f (s x)) g h (hf.comp sl) hg hh cp⟩
    · obtain ⟨s, sl, st, kill⟩ := eliminate f hf z
      refine ⟨s, sl, st, k, rfl, (rest.pre s sl).congr ?_⟩
      funext x y w
      show T (s x) y w = f (s x) * g y * h w + T (s x) y w
      rw [kill]
      grind

/-- The flattening lower bound: a separating first leg forces `n ≤ r`. -/
theorem flat_lower {n b c r : Nat} {T : Tri K n b c} (h : CP r T)
    (sep : ∀ x, (∀ y z, T x y z = 0) → ∀ i, x i = 0) : n ≤ r := by
  induction n generalizing r with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have nz : ¬ ∀ y z, T (head K m) y z = 0 := by
      intro e
      have h0 := sep _ e 0
      have h1 : head K m 0 = (1 : K) := by simp [head]
      exact Field.zero_ne_one (h1.symm.trans h0).symm
    obtain ⟨s, _, st, k, rfl, cp⟩ := pivot h nz
    exact Nat.succ_le_succ (ih cp fun x e i => (st x i).symm.trans (sep _ e i.succ))

/-- Remaining coordinates after killing the first `k`. -/
def lift : (k : Nat) → Fin n → Fin (n+k)
  | 0, i => i
  | k+1, i => (lift k i).succ

theorem lift_val : ∀ (k : Nat) (i : Fin n), (lift k i).val = i.val + k
  | 0, _ => rfl
  | k+1, i => by
    show (lift k i).val + 1 = i.val + (k+1)
    rw [lift_val k i]; omega

/-- Iterated substitution: if the first leg is separating on the first `k`
    coordinates, then `k` terms can be removed while keeping the last `n`. -/
theorem kill {b c : Nat} : ∀ (k : Nat) {n r : Nat} {T : Tri K (n+k) b c}, CP r T →
    (∀ v : Vec K (n+k), (∀ i : Fin n, v (lift k i) = 0) → (∃ i, v i ≠ 0) →
      ¬ ∀ y z, T v y z = 0) →
    ∃ s : Vec K n → Vec K (n+k), IsLinMap s ∧ (∀ x (i : Fin n), s x (lift k i) = x i) ∧
      ∃ r', r = r' + k ∧ CP r' (fun x y z => T (s x) y z)
  | 0, n, r, T, h, _ => ⟨fun x => x, fun _ _ _ => rfl, fun _ _ => rfl, r, rfl, h⟩
  | k+1, n, r, T, h, sep => by
    have nz : ¬ ∀ y z, T (head K (n+k)) y z = 0 := by
      apply sep
      · intro i
        show head K (n+k) (lift k i).succ = 0
        simp [head, Fin.succ_ne_zero]
      · exact ⟨0, by
          show head K (n+k) 0 ≠ 0
          rw [show head K (n+k) 0 = 1 by simp [head]]
          exact fun e => Field.zero_ne_one e.symm⟩
    obtain ⟨s1, l1, t1, r1, e1, cp1⟩ := pivot h nz
    have sep' : ∀ v : Vec K (n+k), (∀ i : Fin n, v (lift k i) = 0) → (∃ i, v i ≠ 0) →
        ¬ ∀ y z, T (s1 v) y z = 0 := by
      intro v hv ⟨j, hj⟩
      apply sep (s1 v)
      · intro i
        show s1 v (lift k i).succ = 0
        rw [t1]; exact hv i
      · exact ⟨j.succ, by rw [t1]; exact hj⟩
    obtain ⟨s2, l2, t2, r2, e2, cp2⟩ := kill k cp1 sep'
    refine ⟨fun x => s1 (s2 x), ?_, ?_, r2, ?_, cp2⟩
    · intro u v t
      show s1 (s2 fun i => u i + t * v i) = _
      rw [l2]
      exact l1 (s2 u) (s2 v) t
    · intro x i
      show s1 (s2 x) (lift k i).succ = x i
      rw [t1, t2]
    · rw [e1, e2]; omega

end Frame

/-! ## The free linearization of the width-3 Laver table -/
section Laver3
variable {K : Type} [Field K]

/-- Finite sums, unfolded from the left. -/
def fsum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + fsum n (fun i => f i.succ)

/-- Label `k` is the element `k+1` of the ordinary Laver table `A₃` on `{1,…,8}`. -/
def lvN : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, 1 => 3
  | 0, 2 => 5
  | 0, 3 => 7
  | 0, 4 => 1
  | 0, 5 => 3
  | 0, 6 => 5
  | 0, 7 => 7
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 6
  | 1, 3 => 7
  | 1, 4 => 2
  | 1, 5 => 3
  | 1, 6 => 6
  | 1, 7 => 7
  | 2, 0 => 3
  | 2, 1 => 7
  | 2, 2 => 3
  | 2, 3 => 7
  | 2, 4 => 3
  | 2, 5 => 7
  | 2, 6 => 3
  | 2, 7 => 7
  | 3, 0 => 4
  | 3, 1 => 5
  | 3, 2 => 6
  | 3, 3 => 7
  | 3, 4 => 4
  | 3, 5 => 5
  | 3, 6 => 6
  | 3, 7 => 7
  | 4, 0 => 5
  | 4, 1 => 7
  | 4, 2 => 5
  | 4, 3 => 7
  | 4, 4 => 5
  | 4, 5 => 7
  | 4, 6 => 5
  | 4, 7 => 7
  | 5, 0 => 6
  | 5, 1 => 7
  | 5, 2 => 6
  | 5, 3 => 7
  | 5, 4 => 6
  | 5, 5 => 7
  | 5, 6 => 6
  | 5, 7 => 7
  | 6, 0 => 7
  | 6, 1 => 7
  | 6, 2 => 7
  | 6, 3 => 7
  | 6, 4 => 7
  | 6, 5 => 7
  | 6, 6 => 7
  | 6, 7 => 7
  | 7, 0 => 0
  | 7, 1 => 1
  | 7, 2 => 2
  | 7, 3 => 3
  | 7, 4 => 4
  | 7, 5 => 5
  | 7, 6 => 6
  | 7, 7 => 7
  | _, _ => 0

def lv (p q : Fin 8) : Fin 8 := ⟨lvN p.val q.val % 8, Nat.mod_lt _ (by decide)⟩

/-- `a ⋆ 1 = a + 1` (with `8 ⋆ 1 = 1`) and `a ⋆ (b+1) = (a ⋆ b) ⋆ (a+1)`: Laver's recursion,
    which determines the table uniquely. -/
theorem lv_recursion : (∀ p : Fin 8, lv p 0 = p + 1) ∧
    ∀ p q : Fin 8, q ≠ 7 → lv p (q + 1) = lv (lv p q) (p + 1) := by decide

theorem lv_left_distributive : ∀ a b c : Fin 8, lv a (lv b c) = lv (lv a b) (lv a c) := by decide

theorem lv_identity_row : ∀ q : Fin 8, lv 7 q = q := by decide

/-- Every row other than the identity row has period dividing 4. -/
theorem lv_period : ∀ p q : Fin 8, p ≠ 7 → lv p (q + 4) = lv p q := by decide

/-- Outputs `2, 3, 5` occur only at `(1,1), (2,1), (4,1)`. -/
theorem lv_column_one_only : ∀ p q : Fin 8, p ≠ 7 →
    (lv p q = 1 → p = 0 ∧ (q = 0 ∨ q = 4)) ∧ (lv p q = 2 → p = 1 ∧ (q = 0 ∨ q = 4)) ∧
    (lv p q = 4 → p = 3 ∧ (q = 0 ∨ q = 4)) := by decide

/-- The trilinear form of `μ(b_p, b_q) = b_{p ⋆ q}`. -/
def LT (x y w : Vec K 8) : K := fsum 8 fun p => fsum 8 fun q => x p * y q * w (lv p q)

theorem LT_expand (x y w : Vec K 8) : LT x y w =
  ((x 0 * y 0 * w 1 + (x 0 * y 1 * w 3 + (x 0 * y 2 * w 5 + (x 0 * y 3 * w 7 + (x 0 * y 4 * w 1 + (x 0 * y 5 * w 3 + (x 0 * y 6 * w 5 + (x 0 * y 7 * w 7 + 0)))))))) + ((x 1 * y 0 * w 2 + (x 1 * y 1 * w 3 + (x 1 * y 2 * w 6 + (x 1 * y 3 * w 7 + (x 1 * y 4 * w 2 + (x 1 * y 5 * w 3 + (x 1 * y 6 * w 6 + (x 1 * y 7 * w 7 + 0)))))))) + ((x 2 * y 0 * w 3 + (x 2 * y 1 * w 7 + (x 2 * y 2 * w 3 + (x 2 * y 3 * w 7 + (x 2 * y 4 * w 3 + (x 2 * y 5 * w 7 + (x 2 * y 6 * w 3 + (x 2 * y 7 * w 7 + 0)))))))) + ((x 3 * y 0 * w 4 + (x 3 * y 1 * w 5 + (x 3 * y 2 * w 6 + (x 3 * y 3 * w 7 + (x 3 * y 4 * w 4 + (x 3 * y 5 * w 5 + (x 3 * y 6 * w 6 + (x 3 * y 7 * w 7 + 0)))))))) + ((x 4 * y 0 * w 5 + (x 4 * y 1 * w 7 + (x 4 * y 2 * w 5 + (x 4 * y 3 * w 7 + (x 4 * y 4 * w 5 + (x 4 * y 5 * w 7 + (x 4 * y 6 * w 5 + (x 4 * y 7 * w 7 + 0)))))))) + ((x 5 * y 0 * w 6 + (x 5 * y 1 * w 7 + (x 5 * y 2 * w 6 + (x 5 * y 3 * w 7 + (x 5 * y 4 * w 6 + (x 5 * y 5 * w 7 + (x 5 * y 6 * w 6 + (x 5 * y 7 * w 7 + 0)))))))) + ((x 6 * y 0 * w 7 + (x 6 * y 1 * w 7 + (x 6 * y 2 * w 7 + (x 6 * y 3 * w 7 + (x 6 * y 4 * w 7 + (x 6 * y 5 * w 7 + (x 6 * y 6 * w 7 + (x 6 * y 7 * w 7 + 0)))))))) + ((x 7 * y 0 * w 0 + (x 7 * y 1 * w 1 + (x 7 * y 2 * w 2 + (x 7 * y 3 * w 3 + (x 7 * y 4 * w 4 + (x 7 * y 5 * w 5 + (x 7 * y 6 * w 6 + (x 7 * y 7 * w 7 + 0)))))))) + 0)))))))) := rfl

/-- **Upper bound.** Thirteen products with coefficients `0, ±1`. -/
theorem laver3_upper : CP 13 (LT (K := K)) := by
  refine ((CP.term (fun x : Vec K 8 => (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7)) (fun y : Vec K 8 => (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7)) (fun w : Vec K 8 => w 7)
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 3) (fun w : Vec K 8 => (w 3 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 2) (fun w : Vec K 8 => (w 2 - w 6))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 1) (fun w : Vec K 8 => (w 1 - w 5))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 0) (fun w : Vec K 8 => (w 0 - w 4))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 0 + x 1)) (fun y : Vec K 8 => (y 1 + y 5)) (fun w : Vec K 8 => (w 3 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 3 + x 7)) (fun y : Vec K 8 => (y 1 + y 5)) (fun w : Vec K 8 => (w 5 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 0 + x 4)) (fun y : Vec K 8 => (y 0 + y 2 + y 4 + y 6)) (fun w : Vec K 8 => (w 5 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 1 + x 3 + x 5 + x 7)) (fun y : Vec K 8 => (y 0 + y 2 + y 4 + y 6)) (fun w : Vec K 8 => (w 6 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 2) (fun y : Vec K 8 => (y 0 + y 2 + y 4 + y 6)) (fun w : Vec K 8 => (w 3 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 0) (fun y : Vec K 8 => (y 0 + y 4)) (fun w : Vec K 8 => (w 1 - w 5))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 1) (fun y : Vec K 8 => (y 0 + y 4)) (fun w : Vec K 8 => (w 2 - w 6))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 3 + x 7)) (fun y : Vec K 8 => (y 0 + y 4)) (fun w : Vec K 8 => (w 4 - w 6))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      CP.zero)))))))))))))).congr ?_
  funext x y w
  rw [LT_expand]
  grind

/-- Coordinates `(d₀,…,d₃,s₀,…,s₃)` on the second input: `y_j = s_j - d_j`, `y_{j+4} = d_j`. -/
def Φ (v : Vec K 8) : Vec K 8 := fun i =>
  if h : i.val < 4 then v ⟨i.val + 4, by omega⟩ - v i
  else v ⟨i.val - 4, by omega⟩

theorem Φ_lin : IsLinMap (Φ (K := K)) := by
  intro u v t
  funext i
  dsimp [Φ]
  grind

/-- Rows `1,…,7` on columns `1,…,4`: independent of the coordinates `d`. -/
def T0 (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) : K :=
  fsum 7 fun p => fsum 4 fun j =>
    x p * v j * w (lv ⟨p.val, by omega⟩ ⟨j.val, by omega⟩)

/-- Drop the identity row. -/
def ι (x : Vec K 7) : Vec K 8 := fun i =>
  if h : i.val < 7 then x ⟨i.val, by omega⟩ else 0

theorem ι_lin : IsLinMap (ι (K := K)) := by
  intro u v t
  funext i
  dsimp [ι]
  grind

/-- Output coordinates reordered: first the outputs `2, 3, 5`, then `1, 4, 6, 7, 8`. -/
def Ψ (u : Vec K 8) : Vec K 8 := fun i =>
  if h : i.val = 0 then u 3
  else if h : i.val = 1 then u 0
  else if h : i.val = 2 then u 1
  else if h : i.val = 3 then u 4
  else if h : i.val = 4 then u 2
  else if h : i.val = 5 then u 5
  else if h : i.val = 6 then u 6
  else u 7

theorem Ψ_lin : IsLinMap (Ψ (K := K)) := by
  intro u v t
  funext i
  dsimp [Ψ]
  by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> by_cases h2 : i.val = 2 <;>
    by_cases h3 : i.val = 3 <;> by_cases h4 : i.val = 4 <;> by_cases h5 : i.val = 5 <;>
    by_cases h6 : i.val = 6 <;>
    simp [h0, h1, h2, h3, h4, h5, h6] <;> grind

/-- Rows `7, 3, 5, 6, 1, 4` (row `2` omitted). -/
def κ (z : Vec K 6) : Vec K 7 := fun i =>
  if h : i.val = 0 then z 4
  else if h : i.val = 1 then 0
  else if h : i.val = 2 then z 1
  else if h : i.val = 3 then z 5
  else if h : i.val = 4 then z 2
  else if h : i.val = 5 then z 3
  else z 0

theorem κ_lin : IsLinMap (κ (K := K)) := by
  intro u v t
  funext i
  dsimp [κ]
  by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> by_cases h2 : i.val = 2 <;>
    by_cases h3 : i.val = 3 <;> by_cases h4 : i.val = 4 <;> by_cases h5 : i.val = 5 <;>
    simp [h0, h1, h2, h3, h4, h5] <;> grind

def ev (n : Nat) (j : Fin n) : Vec K n := fun i => if i = j then 1 else 0

theorem lift_cover {n k : Nat} (i : Fin (n+k)) (h : k ≤ i.val) :
    i = lift k ⟨i.val - k, by omega⟩ := by
  apply Fin.ext
  rw [lift_val]
  show i.val = i.val - k + k
  omega

/-! ### Helper lemmas for finite sums -/

theorem fsum_zero {n : Nat} : fsum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum, ih, Semiring.add_zero]

theorem fsum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => rw [fsum, fsum, Semiring.mul_zero]
  | succ n ih => rw [fsum, fsum, ih, Semiring.left_distrib]

theorem fsum_sub {n : Nat} (f g : Fin n → K) :
    fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero => simp [fsum]; grind
  | succ n ih =>
    rw [fsum, fsum, fsum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem fsum_ev_mul {n : Nat} (j : Fin n) (g : Fin n → K) :
    fsum n (fun i => (ev (K := K) n j) i * g i) = g j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [fsum]
    refine Fin.cases ?_ (fun k => ?_) j
    · have hhead : (ev (K := K) (n+1) (0 : Fin (n+1))) 0 = (1 : K) := by simp [ev]
      have htail : ∀ i : Fin n, (ev (K := K) (n+1) (0 : Fin (n+1))) i.succ = (0 : K) := by
        intro i; dsimp [ev]; rw [ite_eq_right (α := K) (Fin.succ_ne_zero i)]
      rw [hhead]
      have hzero : (fun i : Fin n => (ev (K := K) (n+1) (0 : Fin (n+1))) i.succ * g i.succ) = (fun _ => (0 : K)) := by
        funext i; rw [htail i, Semiring.zero_mul]
      rw [hzero, fsum_zero]
      grind
    · have hhead : (ev (K := K) (n+1) k.succ) 0 = (0 : K) := by
        dsimp [ev]; exact ite_eq_right (α := K) (Fin.succ_ne_zero k).symm
      have htail : ∀ i : Fin n, (ev (K := K) (n+1) k.succ) i.succ = (ev (K := K) n k) i := by
        intro i
        dsimp [ev]
        by_cases h : i = k
        · subst h; simp
        · have hne : i.succ ≠ k.succ := by
            intro hEq; apply h; exact Fin.succ_inj.mp hEq
          rw [ite_eq_right (α := K) hne, ite_eq_right (α := K) h]
      rw [hhead]
      have hzero : (fun i : Fin n => (ev (K := K) (n+1) k.succ) i.succ * g i.succ) =
                  (fun i : Fin n => (ev (K := K) n k) i * g i.succ) := by
        funext i; rw [htail i]
      rw [hzero]
      rw [Semiring.zero_mul]
      rw [ih k (fun i => g i.succ)]
      grind

/-! ### Evaluation of LT and T0 at basis vectors -/

theorem LT_ev_ev (p q : Fin 8) (w : Vec K 8) : LT (ev (K := K) 8 p) (ev (K := K) 8 q) w = w (lv p q) := by
  rw [LT]
  have hinner : ∀ p' : Fin 8, (fsum 8 fun q' => (ev (K := K) 8 p) p' * (ev (K := K) 8 q) q' * w (lv p' q')) =
      (ev (K := K) 8 p) p' * (fsum 8 fun q' => (ev (K := K) 8 q) q' * w (lv p' q')) := by
    intro p'
    calc
      fsum 8 (fun q' => (ev (K := K) 8 p) p' * (ev (K := K) 8 q) q' * w (lv p' q'))
          = fsum 8 (fun q' => (ev (K := K) 8 p) p' * ((ev (K := K) 8 q) q' * w (lv p' q'))) := by
            refine congrArg (fsum 8) (funext fun q' => ?_)
            rw [Semiring.mul_assoc]
      _ = (ev (K := K) 8 p) p' * (fsum 8 fun q' => (ev (K := K) 8 q) q' * w (lv p' q')) := by
            rw [fsum_mul_left]
  have houter : (fun p' : Fin 8 => fsum 8 fun q' => (ev (K := K) 8 p) p' * (ev (K := K) 8 q) q' * w (lv p' q')) =
      (fun p' : Fin 8 => (ev (K := K) 8 p) p' * (fsum 8 fun q' => (ev (K := K) 8 q) q' * w (lv p' q'))) := by
    funext p'; rw [hinner p']
  rw [houter]
  rw [fsum_ev_mul p (fun p' => fsum 8 fun q' => (ev (K := K) 8 q) q' * w (lv p' q'))]
  rw [fsum_ev_mul q (fun q' => w (lv p q'))]

theorem LT_ev7_ev (y : Vec K 8) (r : Fin 8) : LT (ev (K := K) 8 7) y (ev (K := K) 8 r) = y r := by
  rw [LT]
  have hinner : ∀ p' : Fin 8, (fsum 8 fun q => (ev (K := K) 8 7) p' * y q * (ev (K := K) 8 r) (lv p' q)) =
      (ev (K := K) 8 7) p' * (fsum 8 fun q => y q * (ev (K := K) 8 r) (lv p' q)) := by
    intro p'
    calc
      fsum 8 (fun q => (ev (K := K) 8 7) p' * y q * (ev (K := K) 8 r) (lv p' q))
          = fsum 8 (fun q => (ev (K := K) 8 7) p' * (y q * (ev (K := K) 8 r) (lv p' q))) := by
            refine congrArg (fsum 8) (funext fun q => ?_)
            rw [Semiring.mul_assoc]
      _ = (ev (K := K) 8 7) p' * (fsum 8 fun q => y q * (ev (K := K) 8 r) (lv p' q)) := by
            rw [fsum_mul_left]
  have houter : (fun p' : Fin 8 => fsum 8 fun q => (ev (K := K) 8 7) p' * y q * (ev (K := K) 8 r) (lv p' q)) =
      (fun p' : Fin 8 => (ev (K := K) 8 7) p' * (fsum 8 fun q => y q * (ev (K := K) 8 r) (lv p' q))) := by
    funext p'; rw [hinner p']
  rw [houter]
  rw [fsum_ev_mul 7 (fun p' => fsum 8 fun q => y q * (ev (K := K) 8 r) (lv p' q))]
  have hlv : (fun q : Fin 8 => y q * (ev (K := K) 8 r) (lv 7 q)) =
            (fun q : Fin 8 => y q * (ev (K := K) 8 r) q) := by
    funext q; rw [lv_identity_row q]
  rw [hlv]
  have hcomm : (fun q : Fin 8 => y q * (ev (K := K) 8 r) q) =
              (fun q : Fin 8 => (ev (K := K) 8 r) q * y q) := by
    funext q; rw [CommSemiring.mul_comm]
  rw [hcomm]
  rw [fsum_ev_mul r y]

theorem T0_ev_ev (p : Fin 7) (j : Fin 4) (w : Vec K 8) :
    T0 (ev (K := K) 7 p) (ev (K := K) 4 j) w = w (lv ⟨p.val, by omega⟩ ⟨j.val, by omega⟩) := by
  rw [T0]
  have hinner : ∀ p' : Fin 7, (fsum 4 fun j' => (ev (K := K) 7 p) p' * (ev (K := K) 4 j) j' * w (lv ⟨p'.val, by omega⟩ ⟨j'.val, by omega⟩)) =
      (ev (K := K) 7 p) p' * (fsum 4 fun j' => (ev (K := K) 4 j) j' * w (lv ⟨p'.val, by omega⟩ ⟨j'.val, by omega⟩)) := by
    intro p'
    calc
      fsum 4 (fun j' => (ev (K := K) 7 p) p' * (ev (K := K) 4 j) j' * w (lv ⟨p'.val, by omega⟩ ⟨j'.val, by omega⟩))
          = fsum 4 (fun j' => (ev (K := K) 7 p) p' * ((ev (K := K) 4 j) j' * w (lv ⟨p'.val, by omega⟩ ⟨j'.val, by omega⟩))) := by
            refine congrArg (fsum 4) (funext fun j' => ?_)
            rw [Semiring.mul_assoc]
      _ = (ev (K := K) 7 p) p' * (fsum 4 fun j' => (ev (K := K) 4 j) j' * w (lv ⟨p'.val, by omega⟩ ⟨j'.val, by omega⟩)) := by
            rw [fsum_mul_left]
  have houter : (fun p' : Fin 7 => fsum 4 fun j' => (ev (K := K) 7 p) p' * (ev (K := K) 4 j) j' * w (lv ⟨p'.val, by omega⟩ ⟨j'.val, by omega⟩)) =
      (fun p' : Fin 7 => (ev (K := K) 7 p) p' * (fsum 4 fun j' => (ev (K := K) 4 j) j' * w (lv ⟨p'.val, by omega⟩ ⟨j'.val, by omega⟩))) := by
    funext p'; rw [hinner p']
  rw [houter]
  rw [fsum_ev_mul p (fun p' => fsum 4 fun j' => (ev (K := K) 4 j) j' * w (lv ⟨p'.val, by omega⟩ ⟨j'.val, by omega⟩))]
  rw [fsum_ev_mul j (fun j' => w (lv ⟨p.val, by omega⟩ ⟨j'.val, by omega⟩))]

/-! ### Computation lemmas for the coordinate maps -/

theorem phi_lift4 (v : Vec K 8) (i : Fin 4) : (Φ v) (lift 4 i) = v ⟨i.val, by
  have h := i.isLt; omega⟩ := by
  have hval : (lift 4 i).val = i.val + 4 := lift_val 4 i
  simp [Φ, hval]
  have hlt : ¬ (i.val + 4 < 4) := by omega
  have hsub : (i.val + 4) - 4 = i.val := by omega
  simp [hlt, hsub]

theorem phi_low (v : Vec K 8) (i : Fin 4) : (Φ v) ⟨i.val, by
  have h := i.isLt; omega⟩ = v (lift 4 i) - v ⟨i.val, by
  have h := i.isLt; omega⟩ := by
  have hval : (lift 4 i).val = i.val + 4 := lift_val 4 i
  dsimp [Φ]
  have hlt : i.val < 4 := i.isLt
  simp [hlt, hval]
  have heq : (⟨i.val + 4, by omega⟩ : Fin 8) = lift 4 i := by
    apply Fin.ext; rw [hval]
  simp [heq]

/-! ### Stage lemmas for the lower bound -/

theorem fsum_split8 (f : Fin 8 → K) : fsum 8 f = fsum 4 (fun i => f ⟨i.val, by omega⟩) + fsum 4 (fun i => f ⟨i.val + 4, by omega⟩) := by
  simp [fsum]
  grind

theorem stage1_sep (v : Vec K (4+4)) (hv : ∀ i : Fin 4, v (lift 4 i) = 0)
    (nz : ∃ i, v i ≠ 0) : ¬ ∀ w x, LT x (Φ v) w = 0 := by
  intro all
  obtain ⟨i, hi⟩ := nz
  have small : i.val < 4 := by
    apply Classical.byContradiction
    intro big
    exact hi ((congrArg v (lift_cover i (by omega))).trans (hv _))
  have hzero : ∀ j : Fin 4, v ⟨j.val, by have h := j.isLt; omega⟩ = 0 := by
    intro j
    have h := all (ev (K := K) 8 (lift 4 j)) (ev (K := K) 8 7)
    rw [LT_ev7_ev (Φ v) (lift 4 j)] at h
    rw [phi_lift4 v j] at h
    exact h
  have hi0 : v i = 0 := by
    let j : Fin 4 := ⟨i.val, by omega⟩
    have hj := hzero j
    have heq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
    rw [heq]
    exact hj
  exact hi hi0

theorem stage3_sep (u : Vec K (5+3)) (hu : ∀ i : Fin 5, u (lift 3 i) = 0)
    (nz : ∃ i, u i ≠ 0) : ¬ ∀ (x : Vec K 7) (v : Vec K 4), T0 x v (Ψ u) = 0 := by
  intro all
  obtain ⟨i, hi⟩ := nz
  have small : i.val < 3 := by
    apply Classical.byContradiction
    intro big
    exact hi ((congrArg u (lift_cover i (by omega))).trans (hu _))
  have hval_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hval_cases with (h0|h1|h2)
  · have hi_eq : i = (0 : Fin 8) := Fin.ext h0
    have h := all (ev (K := K) 7 0) (ev (K := K) 4 0)
    rw [T0_ev_ev (0 : Fin 7) (0 : Fin 4) (Ψ u)] at h
    have hlv : lv (0 : Fin 8) (0 : Fin 8) = (1 : Fin 8) := by decide
    have hzero : (Ψ u) (1 : Fin 8) = 0 := by
      rw [← hlv]
      exact h
    have hpsi : (Ψ u) (1 : Fin 8) = u (0 : Fin 8) := by simp [Ψ]
    rw [hpsi] at hzero
    apply hi
    rw [hi_eq]
    exact hzero
  · have hi_eq : i = (1 : Fin 8) := Fin.ext h1
    have h := all (ev (K := K) 7 1) (ev (K := K) 4 0)
    rw [T0_ev_ev (1 : Fin 7) (0 : Fin 4) (Ψ u)] at h
    have hlv : lv (1 : Fin 8) (0 : Fin 8) = (2 : Fin 8) := by decide
    have hzero : (Ψ u) (2 : Fin 8) = 0 := by
      rw [← hlv]
      exact h
    have hpsi : (Ψ u) (2 : Fin 8) = u (1 : Fin 8) := by simp [Ψ]
    rw [hpsi] at hzero
    apply hi
    rw [hi_eq]
    exact hzero
  · have hi_eq : i = (2 : Fin 8) := Fin.ext h2
    have h := all (ev (K := K) 7 3) (ev (K := K) 4 0)
    rw [T0_ev_ev (3 : Fin 7) (0 : Fin 4) (Ψ u)] at h
    have hlv : lv (3 : Fin 8) (0 : Fin 8) = (4 : Fin 8) := by decide
    have hzero : (Ψ u) (4 : Fin 8) = 0 := by
      rw [← hlv]
      exact h
    have hpsi : (Ψ u) (4 : Fin 8) = u (2 : Fin 8) := by
      simp [Ψ, show ((4 : Fin 8).val : Nat) = 4 by decide]
    rw [hpsi] at hzero
    apply hi
    rw [hi_eq]
    exact hzero

theorem phi_sum_eq (p : Fin 8) (hp : p ≠ 7) (u : Vec K 8) (w : Vec K 8) :
    (fsum 8 fun q => (Φ u) q * w (lv p q)) = (fsum 4 fun j => u (lift 4 j) * w (lv p ⟨j.val, by omega⟩)) := by
  rw [fsum_split8 (fun q => (Φ u) q * w (lv p q))]
  have hlow : (fun i : Fin 4 => (Φ u) ⟨i.val, by omega⟩ * w (lv p ⟨i.val, by omega⟩)) =
             (fun i : Fin 4 => (u (lift 4 i) - u ⟨i.val, by omega⟩) * w (lv p ⟨i.val, by omega⟩)) := by
    funext i; rw [phi_low u i]
  rw [hlow]
  have hhigh : (fun i : Fin 4 => (Φ u) ⟨i.val + 4, by omega⟩ * w (lv p ⟨i.val + 4, by omega⟩)) =
              (fun i : Fin 4 => u ⟨i.val, by omega⟩ * w (lv p ⟨i.val, by omega⟩)) := by
    funext i
    have hphi : (Φ u) ⟨i.val + 4, by omega⟩ = u ⟨i.val, by omega⟩ := by
      have heq : (⟨i.val + 4, by omega⟩ : Fin 8) = lift 4 i := by
        apply Fin.ext; rw [lift_val 4 i]
      rw [heq, phi_lift4 u i]
    have hlv : lv p ⟨i.val + 4, by omega⟩ = lv p ⟨i.val, by omega⟩ := by
      have hadd : (⟨i.val, by omega⟩ : Fin 8) + 4 = ⟨i.val + 4, by omega⟩ := by
        apply Fin.ext
        rw [Fin.val_add]
        have h4 : ((4 : Fin 8).val : Nat) = 4 := by decide
        have hlt : i.val + 4 < 8 := by omega
        simp [h4, Nat.mod_eq_of_lt hlt]
      rw [← hadd]
      exact lv_period p ⟨i.val, by omega⟩ hp
    rw [hphi, hlv]
  rw [hhigh]
  -- goal: fsum 4 (fun i => (u (lift 4 i) - u ⟨i.val, _⟩) * w (lv p ⟨i.val, _⟩))
  --       + fsum 4 (fun i => u ⟨i.val, _⟩ * w (lv p ⟨i.val, _⟩))
  --       = fsum 4 (fun i => u (lift 4 i) * w (lv p ⟨i.val, _⟩))
  have hsub : (fun i : Fin 4 => (u (lift 4 i) - u ⟨i.val, by omega⟩) * w (lv p ⟨i.val, by omega⟩)) =
             (fun i : Fin 4 => u (lift 4 i) * w (lv p ⟨i.val, by omega⟩) - u ⟨i.val, by omega⟩ * w (lv p ⟨i.val, by omega⟩)) := by
    funext i; grind
  rw [hsub]
  rw [fsum_sub (fun i : Fin 4 => u (lift 4 i) * w (lv p ⟨i.val, by omega⟩))
             (fun i : Fin 4 => u ⟨i.val, by omega⟩ * w (lv p ⟨i.val, by omega⟩))]
  have hA : (fun i : Fin 4 => u (lift 4 i) * w (lv p ⟨i.val, by omega⟩)) =
            (fun j : Fin 4 => u (lift 4 j) * w (lv p ⟨j.val, by omega⟩)) := by
    funext i; rfl
  rw [hA]
  grind

/-! ### Stage 2: deleting the identity row leaves `T0` -/

theorem T0_ev_right (x : Vec K 7) (j : Fin 4) (w : Vec K 8) :
    T0 x (ev (K := K) 4 j) w = fsum 7 (fun p : Fin 7 => x p * w (lv ⟨p.val, by omega⟩ ⟨j.val, by omega⟩)) := by
  rw [T0]
  refine congrArg (fsum 7) (funext fun p => ?_)
  calc
    fsum 4 (fun j' => x p * (ev (K := K) 4 j) j' * w (lv ⟨p.val, by omega⟩ ⟨j'.val, by omega⟩))
        = fsum 4 (fun j' => x p * ((ev (K := K) 4 j) j' * w (lv ⟨p.val, by omega⟩ ⟨j'.val, by omega⟩))) := by
          refine congrArg (fsum 4) (funext fun j' => ?_)
          rw [Semiring.mul_assoc]
    _ = x p * fsum 4 (fun j' => (ev (K := K) 4 j) j' * w (lv ⟨p.val, by omega⟩ ⟨j'.val, by omega⟩)) := by
      rw [fsum_mul_left]
    _ = x p * w (lv ⟨p.val, by omega⟩ ⟨j.val, by omega⟩) := by
      rw [fsum_ev_mul j (fun j' => w (lv ⟨p.val, by omega⟩ ⟨j'.val, by omega⟩))]

theorem fsum8_expand (g : Fin 8 → K) : fsum 8 g =
    g ⟨0, by omega⟩ + (g ⟨1, by omega⟩ + (g ⟨2, by omega⟩ + (g ⟨3, by omega⟩ + (g ⟨4, by omega⟩ +
    (g ⟨5, by omega⟩ + (g ⟨6, by omega⟩ + (g ⟨7, by omega⟩ + 0))))))) := by
  rfl

theorem fsum8_expand' (g : Fin 8 → K) (h7 : g ⟨7, by omega⟩ = 0) : fsum 8 g =
    g ⟨0, by omega⟩ + (g ⟨1, by omega⟩ + (g ⟨2, by omega⟩ + (g ⟨3, by omega⟩ + (g ⟨4, by omega⟩ +
    (g ⟨5, by omega⟩ + (g ⟨6, by omega⟩ + 0)))))) := by
  rw [fsum8_expand g, h7]
  grind

theorem fsum7_expand (g : Fin 7 → K) : fsum 7 g =
    g ⟨0, by omega⟩ + (g ⟨1, by omega⟩ + (g ⟨2, by omega⟩ + (g ⟨3, by omega⟩ + (g ⟨4, by omega⟩ +
    (g ⟨5, by omega⟩ + (g ⟨6, by omega⟩ + 0)))))) := by
  rfl

/-- Stage 2: deleting the identity row leaves `T0`, whatever the killed coordinates were. -/
theorem stage2_eq (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) (u : Vec K 8)
    (hu : ∀ j : Fin 4, u (lift 4 j) = v j) : LT (ι x) (Φ u) w = T0 x v w := by
  rw [LT, T0]
  have hfactor : (fun p : Fin 8 => fsum 8 (fun q => (ι x) p * (Φ u) q * w (lv p q))) =
      (fun p : Fin 8 => (ι x) p * fsum 8 (fun q => (Φ u) q * w (lv p q))) := by
    funext p
    calc
      fsum 8 (fun q => (ι x) p * (Φ u) q * w (lv p q))
          = fsum 8 (fun q => (ι x) p * ((Φ u) q * w (lv p q))) :=
        congrArg (fsum 8) (funext fun q => by rw [Semiring.mul_assoc])
      _ = (ι x) p * fsum 8 (fun q => (Φ u) q * w (lv p q)) := by rw [fsum_mul_left]
  rw [hfactor]
  have hι7 : (ι x) (7 : Fin 8) = 0 := by
    have h7 : ¬ ((7 : Fin 8).val < 7) := by
      have hval : (7 : Fin 8).val = 7 := by decide
      rw [hval]
      omega
    simp [ι, h7]
  have hG7 : (fun p : Fin 8 => (ι x) p * fsum 8 (fun q => (Φ u) q * w (lv p q))) (⟨7, by omega⟩ : Fin 8) = 0 := by
    dsimp
    rw [hι7]
    grind
  rw [fsum8_expand' (fun p : Fin 8 => (ι x) p * fsum 8 (fun q => (Φ u) q * w (lv p q))) hG7]
  have hterm (p : Nat) (hp : p < 7) : (ι x) (⟨p, by omega⟩ : Fin 8) *
      fsum 8 (fun q => (Φ u) q * w (lv (⟨p, by omega⟩ : Fin 8) q)) =
      fsum 4 (fun j => x (⟨p, by omega⟩ : Fin 7) * v j * w (lv (⟨p, by omega⟩ : Fin 8) ⟨j.val, by omega⟩)) := by
    have hιp : (ι x) (⟨p, by omega⟩ : Fin 8) = x (⟨p, by omega⟩ : Fin 7) := by
      dsimp [ι]
      simp [hp]
    rw [hιp]
    have hp7 : (⟨p, by omega⟩ : Fin 8) ≠ (7 : Fin 8) := by
      intro heq
      have hv := congrArg Fin.val heq
      simp at hv
      omega
    rw [phi_sum_eq (⟨p, by omega⟩ : Fin 8) hp7 u w]
    calc
      x (⟨p, by omega⟩ : Fin 7) * fsum 4 (fun j => u (lift 4 j) * w (lv (⟨p, by omega⟩ : Fin 8) ⟨j.val, by omega⟩))
          = x (⟨p, by omega⟩ : Fin 7) * fsum 4 (fun j => v j * w (lv (⟨p, by omega⟩ : Fin 8) ⟨j.val, by omega⟩)) := by
            congr 1
            refine congrArg (fsum 4) (funext fun j => ?_)
            rw [hu j]
      _ = fsum 4 (fun j => x (⟨p, by omega⟩ : Fin 7) * (v j * w (lv (⟨p, by omega⟩ : Fin 8) ⟨j.val, by omega⟩))) := by
        rw [fsum_mul_left]
      _ = fsum 4 (fun j => x (⟨p, by omega⟩ : Fin 7) * v j * w (lv (⟨p, by omega⟩ : Fin 8) ⟨j.val, by omega⟩)) := by
        refine congrArg (fsum 4) (funext fun j => ?_)
        rw [Semiring.mul_assoc]
  rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
    hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega)]
  rw [fsum7_expand (fun p : Fin 7 => fsum 4 (fun j => x p * v j * w (lv ⟨p.val, by omega⟩ ⟨j.val, by omega⟩)))]

/-! ### Stage 4: six independent rows remain -/

theorem stage4_sep (s : Vec K 5 → Vec K (5+3)) (hs : ∀ x (i : Fin 5), s x (lift 3 i) = x i)
    (z : Vec K 6) (zero : ∀ (ω : Vec K 5) (v : Vec K 4), T0 (κ z) v (Ψ (s ω)) = 0) :
    ∀ i, z i = 0 := by
  have hs4 : ∀ ω : Vec K 5, s ω 4 = ω 1 := by
    intro ω
    have heq : (4 : Fin (5+3)) = lift 3 (1 : Fin 5) := by
      apply Fin.ext
      rw [lift_val]
      have h1 : ((4 : Fin (5+3)).val : Nat) = 4 := by decide
      have h2 : ((1 : Fin 5).val : Nat) = 1 := by decide
      rw [h1, h2]
    rw [heq]
    exact hs ω (1 : Fin 5)
  have hs5 : ∀ ω : Vec K 5, s ω 5 = ω 2 := by
    intro ω
    have heq : (5 : Fin (5+3)) = lift 3 (2 : Fin 5) := by
      apply Fin.ext
      rw [lift_val]
      have h1 : ((5 : Fin (5+3)).val : Nat) = 5 := by decide
      have h2 : ((2 : Fin 5).val : Nat) = 2 := by decide
      rw [h1, h2]
    rw [heq]
    exact hs ω (2 : Fin 5)
  have hs6 : ∀ ω : Vec K 5, s ω 6 = ω 3 := by
    intro ω
    have heq : (6 : Fin (5+3)) = lift 3 (3 : Fin 5) := by
      apply Fin.ext
      rw [lift_val]
      have h1 : ((6 : Fin (5+3)).val : Nat) = 6 := by decide
      have h2 : ((3 : Fin 5).val : Nat) = 3 := by decide
      rw [h1, h2]
    rw [heq]
    exact hs ω (3 : Fin 5)
  have hs7 : ∀ ω : Vec K 5, s ω 7 = ω 4 := by
    intro ω
    have heq : (7 : Fin (5+3)) = lift 3 (4 : Fin 5) := by
      apply Fin.ext
      rw [lift_val]
      have h1 : ((7 : Fin (5+3)).val : Nat) = 7 := by decide
      have h2 : ((4 : Fin 5).val : Nat) = 4 := by decide
      rw [h1, h2]
    rw [heq]
    exact hs ω (4 : Fin 5)
  have e_z4 : z 4 = 0 := by
    have h := zero (ev (K := K) 5 1) (ev (K := K) 4 1)
    rw [T0_ev_right (κ z) (1 : Fin 4) (Ψ (s (ev (K := K) 5 1)))] at h
    have hE : z 4 * s (ev (K := K) 5 1) 4 + (0 * s (ev (K := K) 5 1) 4 + (z 1 * s (ev (K := K) 5 1) 7 + (z 5 * s (ev (K := K) 5 1) 5 + (z 2 * s (ev (K := K) 5 1) 7 + (z 3 * s (ev (K := K) 5 1) 7 + (z 0 * s (ev (K := K) 5 1) 7 + (0))))))) = 0 := by
      exact h
    rw [hs4, hs7, hs5] at hE
    simp [ev] at hE
    grind
  have e_z5 : z 5 = 0 := by
    have h := zero (ev (K := K) 5 2) (ev (K := K) 4 1)
    rw [T0_ev_right (κ z) (1 : Fin 4) (Ψ (s (ev (K := K) 5 2)))] at h
    have hE : z 4 * s (ev (K := K) 5 2) 4 + (0 * s (ev (K := K) 5 2) 4 + (z 1 * s (ev (K := K) 5 2) 7 + (z 5 * s (ev (K := K) 5 2) 5 + (z 2 * s (ev (K := K) 5 2) 7 + (z 3 * s (ev (K := K) 5 2) 7 + (z 0 * s (ev (K := K) 5 2) 7 + (0))))))) = 0 := by
      exact h
    rw [hs4, hs7, hs5] at hE
    simp [ev] at hE
    grind
  have e_z1 : z 1 = 0 := by
    have h := zero (ev (K := K) 5 1) (ev (K := K) 4 0)
    rw [T0_ev_right (κ z) (0 : Fin 4) (Ψ (s (ev (K := K) 5 1)))] at h
    have hE : z 4 * s (ev (K := K) 5 1) 0 + (0 * s (ev (K := K) 5 1) 1 + (z 1 * s (ev (K := K) 5 1) 4 + (z 5 * s (ev (K := K) 5 1) 2 + (z 2 * s (ev (K := K) 5 1) 5 + (z 3 * s (ev (K := K) 5 1) 6 + (z 0 * s (ev (K := K) 5 1) 7 + (0))))))) = 0 := by
      exact h
    rw [hs4, hs5, hs6, hs7] at hE
    simp [ev] at hE
    rw [e_z4, e_z5] at hE
    grind
  have e_z2 : z 2 = 0 := by
    have h := zero (ev (K := K) 5 2) (ev (K := K) 4 0)
    rw [T0_ev_right (κ z) (0 : Fin 4) (Ψ (s (ev (K := K) 5 2)))] at h
    have hE : z 4 * s (ev (K := K) 5 2) 0 + (0 * s (ev (K := K) 5 2) 1 + (z 1 * s (ev (K := K) 5 2) 4 + (z 5 * s (ev (K := K) 5 2) 2 + (z 2 * s (ev (K := K) 5 2) 5 + (z 3 * s (ev (K := K) 5 2) 6 + (z 0 * s (ev (K := K) 5 2) 7 + (0))))))) = 0 := by
      exact h
    rw [hs4, hs5, hs6, hs7] at hE
    simp [ev] at hE
    rw [e_z4, e_z5, e_z1] at hE
    grind
  have e_z3 : z 3 = 0 := by
    have h := zero (ev (K := K) 5 3) (ev (K := K) 4 0)
    rw [T0_ev_right (κ z) (0 : Fin 4) (Ψ (s (ev (K := K) 5 3)))] at h
    have hE : z 4 * s (ev (K := K) 5 3) 0 + (0 * s (ev (K := K) 5 3) 1 + (z 1 * s (ev (K := K) 5 3) 4 + (z 5 * s (ev (K := K) 5 3) 2 + (z 2 * s (ev (K := K) 5 3) 5 + (z 3 * s (ev (K := K) 5 3) 6 + (z 0 * s (ev (K := K) 5 3) 7 + (0))))))) = 0 := by
      exact h
    rw [hs4, hs5, hs6, hs7] at hE
    simp [ev] at hE
    rw [e_z4, e_z5, e_z1, e_z2] at hE
    grind
  have e_z0 : z 0 = 0 := by
    have h := zero (ev (K := K) 5 4) (ev (K := K) 4 0)
    rw [T0_ev_right (κ z) (0 : Fin 4) (Ψ (s (ev (K := K) 5 4)))] at h
    have hE : z 4 * s (ev (K := K) 5 4) 0 + (0 * s (ev (K := K) 5 4) 1 + (z 1 * s (ev (K := K) 5 4) 4 + (z 5 * s (ev (K := K) 5 4) 2 + (z 2 * s (ev (K := K) 5 4) 5 + (z 3 * s (ev (K := K) 5 4) 6 + (z 0 * s (ev (K := K) 5 4) 7 + (0))))))) = 0 := by
      exact h
    rw [hs4, hs5, hs6, hs7] at hE
    simp [ev] at hE
    rw [e_z4, e_z5, e_z1, e_z2, e_z3] at hE
    grind
  intro i
  rcases i with ⟨_|_|_|_|_|_|n, h⟩
  · exact e_z0
  · exact e_z1
  · exact e_z2
  · exact e_z3
  · exact e_z4
  · exact e_z5
  · omega

/-! **Lower bound.** Any decomposition of the width-3 Laver tensor has at least 13 terms. -/
theorem laver3_lower {r : Nat} (h : CP r (LT (K := K))) : 13 ≤ r := by
  have c1 : CP r (fun (v : Vec K (4+4)) (w : Vec K 8) (x : Vec K 8) => LT x (Φ v) w) :=
    h.rot.pre Φ Φ_lin
  obtain ⟨s4, l4, t4, r1, e1, cp1⟩ := kill 4 c1 stage1_sep
  have c2 : CP r1 (fun (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) => T0 x v w) := by
    refine (cp1.rot.rot.pre ι ι_lin).congr ?_
    funext x v w
    exact stage2_eq x v w (s4 v) (t4 v)
  have c3 : CP r1 (fun (u : Vec K (5+3)) (x : Vec K 7) (v : Vec K 4) => T0 x v (Ψ u)) :=
    c2.rot.rot.pre Ψ Ψ_lin
  obtain ⟨s3, l3, t3, r2, e2, cp2⟩ := kill 3 c3 stage3_sep
  have six : 6 ≤ r2 := flat_lower (cp2.rot.pre κ κ_lin)
    (fun z e => stage4_sep s3 t3 z (fun ω v => e v ω))
  omega

/-! **Exact rank.** Over every field the width-3 Laver tensor has rank exactly 13. -/
theorem laver3_rank : CP 13 (LT (K := K)) ∧ ∀ r, CP r (LT (K := K)) → 13 ≤ r :=
  ⟨laver3_upper, fun _ h => laver3_lower h⟩

end Laver3

end LaverRank
