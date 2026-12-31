import AbelianWalsh.Quad
import AbelianWalsh.Missing

/-
The fixed marker: orthogonality of the two integer matrices, the repeated-column lemma, and the
normalisation of projective lifts to a genuine representation fixing the marker.
-/

namespace AbelianWalsh

/-! ## Character sums -/

theorem marker_isum_congr {k : Nat} {f g : V k → Int} (h : ∀ x, f x = g x) : isum f = isum g :=
  congrArg isum (funext h)

theorem marker_isum_translate {k : Nat} (f : V k → Int) (a : V k) : isum (fun x => f (x + a)) = isum f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← cons_head_tail a]
    generalize head a = b
    generalize tail a = a
    simp only [isum, add_mk]
    cases b
    · simp only [Bool.xor_false]
      rw [ih (fun x => f (cons false x)), ih (fun x => f (cons true x))]
    · simp only [Bool.xor_true, Bool.not_false, Bool.not_true]
      rw [ih (fun x => f (cons false x)), ih (fun x => f (cons true x)), Int.add_comm]

theorem isum_neg {k : Nat} (f : V k → Int) : isum (fun x => -f x) = -isum f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [isum, ih, Int.neg_add]

theorem marker_isum_one (k : Nat) : isum (fun _ : V k => (1 : Int)) = ((2 ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [isum, ih, Nat.pow_succ]; omega

theorem chi_mul {k : Nat} (y s t : V k) : chi y s * chi y t = chi y (s + t) := by
  unfold chi
  rw [dot_add_right]
  cases dot y s <;> cases dot y t <;> rfl

theorem chi_sum {k : Nat} (s : V k) (hs : s ≠ 0) : isum (fun y => chi y s) = 0 := by
  obtain ⟨z, hz⟩ := exists_dot_true hs
  have hzs : dot z s = true := by rw [dot_comm]; exact hz
  have h : isum (fun y => chi (y + z) s) = isum (fun y => -chi y s) := marker_isum_congr (fun y => by
    unfold chi
    rw [dot_add_left, hzs]
    cases dot y s <;> rfl)
  rw [marker_isum_translate (fun y => chi y s) z, isum_neg] at h
  omega

/-! ## The two matrices -/

/-- Entry of the matrix with row `s`. Columns are the characters `some y` and the marker `none`,
whose entry is `c` in row `0` and zero elsewhere. -/
def row {m : Nat} (c : Int) (s : V m) : Option (V m) → Int
  | none => if s = 0 then c else 0
  | some y => chi y s

/-- Inner product of two rows over all columns. -/
def pairing {m : Nat} (u v : Option (V m) → Int) : Int :=
  u none * v none + isum (fun y => u (some y) * v (some y))

/-- The two row spaces are orthogonal. -/
theorem marker_orthogonal {m : Nat} {Q R : Subset m} (dj : ∀ x, Q x = true → R x = false)
    {s t : V m} (hs : s = 0 ∨ Q s = true) (ht : t = 0 ∨ R t = true) :
    pairing (row 1 s) (row (-((2 ^ m : Nat) : Int)) t) = 0 := by
  unfold pairing
  show (if s = 0 then (1 : Int) else 0) * (if t = 0 then -((2 ^ m : Nat) : Int) else 0) +
    isum (fun y => chi y s * chi y t) = 0
  rw [marker_isum_congr (g := fun y => chi y (s + t)) (fun y => chi_mul y s t)]
  by_cases h : s = t
  · have s0 : s = 0 := by
      rcases hs with hs | hs
      · exact hs
      rcases ht with ht | ht
      · rw [h, ht]
      · rw [h] at hs
        rw [dj t hs] at ht; exact Bool.noConfusion ht
    have t0 : t = 0 := by rw [← h, s0]
    have one : ∀ y : V m, chi y (s + t) = 1 := fun y => by
      unfold chi
      rw [s0, t0, AbelianWalsh.add_zero, (lin_dot y).zero]; rfl
    rw [ite_eq_left s0, ite_eq_left t0, marker_isum_congr one, marker_isum_one]; omega
  · rw [chi_sum _ (add_ne_zero h)]
    by_cases s0 : s = 0
    · have t0 : t ≠ 0 := fun e => h (by rw [s0, e])
      rw [ite_eq_right t0, Int.mul_zero]; rfl
    · rw [ite_eq_right s0, Int.zero_mul]; rfl

/-- Some nontrivial character column equals the trivial one on the rows `{0} ∪ Q`. -/
def Repeated {m : Nat} (Q : Subset m) (c : Int) : Prop :=
  ∃ y : V m, y ≠ 0 ∧ ∀ s, (s = 0 ∨ Q s = true) → row c s (some y) = row c s (some 0)

theorem duplicate_of_deficient {m : Nat} (Q : Subset m) (c : Int) (h : Deficient Q) :
    Repeated Q c := by
  obtain ⟨y, y0, hy⟩ := h
  refine ⟨y, y0, fun s hs => ?_⟩
  show chi y s = chi 0 s
  unfold chi
  rw [dot_zero_left]
  rcases hs with hs | hs
  · rw [hs, (lin_dot y).zero]
  · rw [hy s hs]

/-- **Repeated-column lemma.** For `m ≥ 1` and a partition `Q, R` of the nonzero rows with both parts
in `U m`, one of the two matrices has a repeated column. -/
theorem marker_pair {m : Nat} (hm : 1 ≤ m) (Q R : Subset m) (q0 : Q 0 = false) (r0 : R 0 = false)
    (dj : ∀ x, Q x = true → R x = false) (cov : ∀ x, x ≠ 0 → Q x = true ∨ R x = true)
    (hQ : U m Q) (hR : U m R) : Repeated Q 1 ∨ Repeated R (-((2 ^ m : Nat) : Int)) := by
  obtain ⟨s, s0, h | h⟩ := missing_point_U hm Q R q0 r0 dj cov hQ hR
  · exact .inl (duplicate_of_deficient _ _ ⟨s, s0, h⟩)
  · exact .inr (duplicate_of_deficient _ _ ⟨s, s0, h⟩)

/-! ## Normalising projective lifts -/

/-- A field with decidable equality. -/
class Fld (K : Type) extends CRing K where
  inv : K → K
  mul_inv : ∀ a : K, a ≠ 0 → a * inv a = 1
  one_ne_zero : (1 : K) ≠ 0
  decEq : DecidableEq K

/-- A linear automorphism of a module. -/
structure LinEquiv (K : Type) [CRing K] (E : Type) [CMod K E] where
  to : E → E
  inv : E → E
  map_add : ∀ x y, to (x + y) = to x + to y
  map_smul : ∀ (c : K) x, to (sm c x) = sm c (to x)
  inv_to : ∀ x, inv (to x) = x
  to_inv : ∀ x, to (inv x) = x

namespace LinEquiv
variable {K E : Type} [CRing K] [CMod K E]

theorem injective (T : LinEquiv K E) {x y : E} (h : T.to x = T.to y) : x = y := by
  rw [← T.inv_to x, h, T.inv_to]

/-- The identity. -/
def refl : LinEquiv K E :=
  ⟨fun x => x, fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- First `P`, then `Q`. -/
def trans (P Q : LinEquiv K E) : LinEquiv K E :=
  ⟨fun x => Q.to (P.to x), fun x => P.inv (Q.inv x),
    fun x y => by rw [P.map_add, Q.map_add], fun c x => by rw [P.map_smul, Q.map_smul],
    fun x => by rw [Q.inv_to, P.inv_to], fun x => by rw [P.to_inv, Q.to_inv]⟩

/-- The inverse. -/
def symm (T : LinEquiv K E) : LinEquiv K E :=
  ⟨T.inv, T.to, fun x y => T.injective (by rw [T.to_inv, T.map_add, T.to_inv, T.to_inv]),
    fun c x => T.injective (by rw [T.to_inv, T.map_smul, T.to_inv]), T.to_inv, T.inv_to⟩

end LinEquiv

theorem sm_one {K E : Type} [CRing K] [CMod K E] (x : E) : sm (1 : K) x = x := CMod.one_smul x

/-- `T` sends the line of `v x` to the line of `v (x + a)`. -/
def Lifts (K : Type) [CRing K] {E G : Type} [CMod K E] [Add G] (v : G → E) (a : G)
    (T : LinEquiv K E) : Prop :=
  ∀ x, ∃ c : K, c ≠ 0 ∧ T.to (v x) = sm c (v (x + a))

/-- **Fixed-marker normalisation.** If every `a` has a projective lift preserving the line of the
marker `e`, and a lift of `0` fixing `e` is a scalar, then the lifts can be chosen to fix `e`, and they
then form a genuine action. -/
theorem normalize {K E G : Type} [Fld K] [CMod K E] [Add G] [Zero G] [DecidableEq G]
    (gadd_zero : ∀ a : G, a + 0 = a) (gadd_assoc : ∀ a b c : G, a + b + c = a + (b + c))
    (elems : List G) (complete : ∀ a : G, a ∈ elems) (v : G → E) (e : E) (he : e ≠ 0)
    (existsLift : ∀ a, ∃ T : LinEquiv K E, Lifts K v a T ∧ ∃ c : K, c ≠ 0 ∧ T.to e = sm c e)
    (rigid : ∀ T : LinEquiv K E, Lifts K v 0 T → T.to e = e → ∃ c : K, ∀ w, T.to w = sm c w) :
    ∃ T : G → LinEquiv K E, (∀ a, Lifts K v a (T a) ∧ (T a).to e = e) ∧
      (∀ a b w, (T (a + b)).to w = (T b).to ((T a).to w)) ∧ (∀ w, (T 0).to w = w) := by
  have inv_mul : ∀ c : K, c ≠ 0 → Fld.inv c * c = 1 := fun c hc => by
    rw [CRing.mul_comm]; exact Fld.mul_inv c hc
  have unscale : ∀ (c : K), c ≠ 0 → ∀ x : E, sm (Fld.inv c) (sm c x) = x := fun c hc x => by
    rw [← mul_sm, inv_mul c hc, sm_one]
  have scale : ∀ (c : K), c ≠ 0 → ∀ x : E, sm c (sm (Fld.inv c) x) = x := fun c hc x => by
    rw [← mul_sm, Fld.mul_inv c hc, sm_one]
  have invne : ∀ c : K, c ≠ 0 → Fld.inv c ≠ 0 := fun c hc h => by
    have k := Fld.mul_inv c hc
    rw [h, CRing.mul_zero] at k
    exact Fld.one_ne_zero k.symm
  have mulne : ∀ c d : K, c ≠ 0 → d ≠ 0 → c * d ≠ 0 := fun c d hc hd h => by
    have k : Fld.inv c * (c * d) = d := by rw [← CRing.mul_assoc, inv_mul c hc, CRing.one_mul]
    rw [h, CRing.mul_zero] at k
    exact hd k.symm
  have one : ∀ a, ∃ T : LinEquiv K E, Lifts K v a T ∧ T.to e = e := by
    intro a
    obtain ⟨T, h, c, hc, hce⟩ := existsLift a
    let S : LinEquiv K E :=
      { to := fun w => sm (Fld.inv c) w
        inv := fun w => sm c w
        map_add := fun x y => sm_add _ _ _
        map_smul := fun d x => by rw [← mul_sm, ← mul_sm, CRing.mul_comm]
        inv_to := fun w => scale c hc w
        to_inv := fun w => unscale c hc w }
    refine ⟨T.trans S, fun x => ?_, ?_⟩
    · obtain ⟨d, hd, hx⟩ := h x
      refine ⟨Fld.inv c * d, mulne _ _ (invne c hc) hd, ?_⟩
      show sm (Fld.inv c) (T.to (v x)) = _
      rw [hx, mul_sm]
    · show sm (Fld.inv c) (T.to e) = e
      rw [hce, unscale c hc]
  have uniq : ∀ (a : G) (P Q : LinEquiv K E), Lifts K v a P → Lifts K v a Q → P.to e = e →
      Q.to e = e → ∀ w, P.to w = Q.to w := by
    intro a P Q p q pe qe
    have qie : Q.inv e = e := Q.injective (by rw [Q.to_inv, qe])
    have lift : Lifts K v 0 (P.trans Q.symm) := by
      intro x
      obtain ⟨c, hc, h⟩ := p x
      obtain ⟨d, hd, j⟩ := q x
      refine ⟨c * Fld.inv d, mulne _ _ hc (invne d hd), Q.injective ?_⟩
      show Q.to (Q.inv (P.to (v x))) = Q.to (sm (c * Fld.inv d) (v (x + 0)))
      rw [Q.to_inv, h, gadd_zero, Q.map_smul, j, ← mul_sm, CRing.mul_assoc, inv_mul d hd,
        CRing.mul_comm c 1, CRing.one_mul]
    obtain ⟨c, hc⟩ := rigid _ lift (by
      show Q.inv (P.to e) = e
      rw [pe, qie])
    have ce : sm c e = e := by
      have k := hc e
      change Q.inv (P.to e) = sm c e at k
      rw [pe, qie] at k; exact k.symm
    have c1 : c = 1 := by
      have d0 : c + -1 = 0 := by
        have := Fld.decEq (K := K)
        by_cases d : c + -1 = 0
        · exact d
        · refine absurd ?_ he
          have z : sm (c + -1) e = 0 := by
            have k : sm (c + -1) e + e = 0 + e := by
              rw [CMod.zero_add (R := K)]
              conv => lhs; arg 2; rw [← sm_one (K := K) e]
              rw [← add_sm, CRing.add_assoc, CRing.add_comm (-1), CRing.add_neg, CRing.add_zero, ce]
            refine CMod.add_left_cancel K (x := e) ?_
            rw [CMod.add_comm (R := K) e, CMod.add_comm (R := K) e]; exact k
          rw [← unscale _ d e, z, sm_zero_right]
      have k := congrArg (· + 1) d0
      simp only [CRing.zero_add] at k
      rw [CRing.add_assoc, CRing.add_comm (-1), CRing.add_neg, CRing.add_zero] at k
      exact k
    intro w
    have hw := hc w
    change Q.inv (P.to w) = sm c w at hw
    rw [c1, sm_one] at hw
    have k := congrArg Q.to hw
    rw [Q.to_inv] at k; exact k
  have all : ∀ l : List G, ∃ T : G → LinEquiv K E,
      ∀ a, a ∈ l → Lifts K v a (T a) ∧ (T a).to e = e := by
    intro l
    induction l with
    | nil => exact ⟨fun _ => LinEquiv.refl, fun a h => absurd h List.not_mem_nil⟩
    | cons b t ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨S, hS⟩ := one b
      refine ⟨fun a => if a = b then S else T a, fun a ha => ?_⟩
      by_cases h : a = b
      · simp only [ite_eq_left h]; rw [h]; exact hS
      · simp only [ite_eq_right h]
        exact hT a ((List.mem_cons.1 ha).resolve_left h)
  obtain ⟨T, hT⟩ := all elems
  have h : ∀ a, Lifts K v a (T a) ∧ (T a).to e = e := fun a => hT a (complete a)
  refine ⟨T, h, fun a b => ?_, ?_⟩
  · refine uniq (a + b) (T (a + b)) ((T a).trans (T b)) (h _).1 (fun x => ?_) (h _).2 ?_
    · obtain ⟨c, hc, p⟩ := (h a).1 x
      obtain ⟨d, hd, q⟩ := (h b).1 (x + a)
      refine ⟨c * d, mulne _ _ hc hd, ?_⟩
      show (T b).to ((T a).to (v x)) = _
      rw [p, (T b).map_smul, q, ← mul_sm, gadd_assoc]
    · show (T b).to ((T a).to e) = e
      rw [(h a).2, (h b).2]
  · refine uniq 0 (T 0) LinEquiv.refl (h _).1 (fun x => ⟨1, Fld.one_ne_zero, ?_⟩) (h _).2 rfl
    show v x = sm (1 : K) (v (x + 0))
    rw [sm_one, gadd_zero]

/-- The field with three elements satisfies the hypotheses, so they are not vacuous. -/
instance : Fld (Fin 3) :=
  { add_assoc := by decide, add_comm := by decide, zero_add := by decide, add_neg := by decide,
    mul_assoc := by decide, mul_comm := by decide, one_mul := by decide, left_distrib := by decide,
    inv := fun a => a, mul_inv := by decide, one_ne_zero := by decide, decEq := inferInstance }

end AbelianWalsh
