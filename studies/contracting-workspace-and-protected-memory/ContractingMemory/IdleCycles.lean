import ContractingMemory.FeedbackWindow
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Disjoint cycles in the de Bruijn graph and the identity letter

Vertices of the de Bruijn graph of order `l` are words `x : ZMod l → C`. There is an edge from `x`
to `y` when `y i = x (i + 1)` for every `i` other than the last position.

* `card_le_necklaceNumber`: a family of pairwise disjoint directed cycles over `K` symbols has at
  most `N_K(l) = (1 / l) * ∑ j < l, K ^ gcd (l, j)` members. The proof builds a set with one vertex
  per rotation class that meets every cycle. This is the theorem of Mykkeltveit.
* `idle_card_le`: if some letter acts as the identity then `K` core values allow at most
  `N_K(H + 1)` states.
* `idle_sharp`: the bound is attained by rotations together with constant letters.
* `idle_binary_eight`: a separate finite certificate for `K = 2`, `H = 8` with an explicit set of
  `60` words and a rank that drops along every edge of the complement.
-/

namespace ContractingMemory

open Finset

/-! ## Words, rotation and necklaces -/

/-- Words of length `l` with cyclic positions. -/
def Word (l : ℕ) (C : Type*) := ZMod l → C

namespace Word

variable {l : ℕ} {C : Type*}

instance [NeZero l] [Fintype C] [DecidableEq C] : Fintype (Word l C) :=
  inferInstanceAs (Fintype (ZMod l → C))

instance [NeZero l] [Finite C] : Finite (Word l C) := inferInstanceAs (Finite (ZMod l → C))

instance [NeZero l] [DecidableEq C] : DecidableEq (Word l C) :=
  inferInstanceAs (DecidableEq (ZMod l → C))

/-- Rotation by `k` positions. -/
instance : AddAction (ZMod l) (Word l C) where
  vadd k x := fun i => x (i + k)
  zero_vadd x := funext fun i => congrArg x (add_zero i)
  add_vadd k m x := funext fun i => congrArg x (by ring)

theorem vadd_apply (k : ZMod l) (x : Word l C) (i : ZMod l) : (k +ᵥ x) i = x (i + k) := rfl

/-- Edges of the de Bruijn graph. -/
def Adj (x y : Word l C) : Prop := ∀ i : ZMod l, i + 1 ≠ 0 → y i = x (i + 1)

end Word

/-- Rotation classes of words. -/
abbrev Necklace (l : ℕ) (C : Type*) := Quotient (AddAction.orbitRel (ZMod l) (Word l C))

/-- The number `(1 / l) * ∑ j < l, K ^ gcd (l, j)`. -/
def necklaceNumber (K l : ℕ) : ℕ := (∑ j ∈ range l, K ^ Nat.gcd l j) / l

/-- A rotation by `k` fixes `K ^ gcd (l, k)` words. -/
theorem card_fixedBy (l : ℕ) [NeZero l] (C : Type*) [Finite C] (k : ZMod l) :
    Nat.card (AddAction.fixedBy (Word l C) k) = Nat.card C ^ Nat.gcd l k.val := by
  have hfix : ∀ x : Word l C, x ∈ AddAction.fixedBy (Word l C) k ↔ ∀ i, x (i + k) = x i :=
    fun x => ⟨fun h i => congrFun h i, fun h => funext h⟩
  have hz : ∀ x ∈ AddAction.fixedBy (Word l C) k, ∀ (n : ℤ) (i : ZMod l), x (i + n • k) = x i := by
    intro x hx n
    rw [hfix] at hx
    induction n using Int.induction_on with
    | zero => intro i; simp
    | succ n ih => intro i; rw [add_smul, one_smul, ← add_assoc, hx, ih]
    | pred n ih =>
      intro i
      rw [← hx (i + (-(n : ℤ) - 1) • k), sub_smul, one_smul, add_assoc, sub_add_cancel, ih]
  let e : AddAction.fixedBy (Word l C) k ≃ (ZMod l ⧸ AddSubgroup.zmultiples k → C) :=
    { toFun := fun x => Quotient.lift x.1 fun a b h => by
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 h)
        rw [← hz x.1 x.2 n a, hn, add_neg_cancel_left]
      invFun := fun f => ⟨fun i => f (QuotientAddGroup.mk i), (hfix _).2 fun i =>
        congrArg f (QuotientAddGroup.eq.2 (by simp))⟩
      left_inv := fun x => rfl
      right_inv := fun f => funext fun i => by
        induction i using Quotient.inductionOn with
        | h i => rfl }
  have hidx : (AddSubgroup.zmultiples k).index = Nat.gcd l k.val := by
    have h1 := (AddSubgroup.zmultiples k).index_mul_card
    have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
    have h2 : addOrderOf k = l / l.gcd k.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val k]
      exact ZMod.addOrderOf_coe _ hl.ne'
    rw [Nat.card_zmultiples, h2, Nat.card_zmod] at h1
    have h3 : Nat.gcd l k.val * (l / l.gcd k.val) = l := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h4 : 0 < l / l.gcd k.val := Nat.pos_of_ne_zero fun h => by rw [h] at h3; omega
    exact Nat.eq_of_mul_eq_mul_right h4 (h1.trans h3.symm)
  rw [Nat.card_congr e, Nat.card_fun, ← hidx]
  rfl

/-- **Orbit count.** There are `N_K(l)` rotation classes. -/
theorem card_necklace (l K : ℕ) [NeZero l] :
    Nat.card (Necklace l (Fin K)) = necklaceNumber K l := by
  classical
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod l) (Word l (Fin K))
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  rw [ZMod.card] at h
  have h2 : ∑ k : ZMod l, Fintype.card (AddAction.fixedBy (Word l (Fin K)) k) =
      ∑ j ∈ range l, K ^ Nat.gcd l j := by
    calc _ = ∑ k : ZMod l, K ^ Nat.gcd l k.val := by
          refine sum_congr rfl fun k _ => ?_
          rw [← Nat.card_eq_fintype_card, card_fixedBy, Nat.card_fin]
      _ = _ := by
          refine sum_bij (fun k _ => k.val) (fun k _ => mem_range.2 k.val_lt)
            (fun a _ b _ hab => ZMod.val_injective l hab)
            (fun j hj => ⟨(j : ZMod l), mem_univ _, ZMod.val_cast_of_lt (mem_range.1 hj)⟩)
            fun _ _ => rfl
  rw [necklaceNumber, ← h2, h, Nat.mul_div_cancel _ hl, Nat.card_eq_fintype_card]

/-! ## A set with one vertex per rotation class that meets every cycle -/

section Weight

variable {l K : ℕ} [NeZero l]

/-- The weight `∑ x i * ζ ^ i` with `ζ = exp (2 π i / l)`. -/
noncomputable def weight (x : Word l (Fin K)) : ℂ :=
  ∑ i : ZMod l, ((x i : ℕ) : ℂ) * ZMod.stdAddChar i

theorem stdAddChar_one_mul_neg_one :
    (ZMod.stdAddChar (1 : ZMod l) : ℂ) * ZMod.stdAddChar (-1 : ZMod l) = 1 := by
  rw [← AddChar.map_add_eq_mul]; simp

/-- Along an edge the rotated weight changes by a real number. -/
theorem weight_adj {x y : Word l (Fin K)} (h : x.Adj y) :
    ZMod.stdAddChar (1 : ZMod l) * weight y =
      weight x + (((y (-1) : ℕ) : ℂ) - ((x 0 : ℕ) : ℂ)) := by
  have h1 : ZMod.stdAddChar (1 : ZMod l) * weight y =
      ∑ i : ZMod l, ((y (i - 1) : ℕ) : ℂ) * ZMod.stdAddChar i := by
    rw [weight, mul_sum, ← Equiv.sum_comp (Equiv.subRight (1 : ZMod l))]
    refine sum_congr rfl fun i _ => ?_
    simp only [Equiv.subRight_apply]
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 3; ring
  rw [h1, weight, ← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single (0 : ZMod l)]
  · simp
  · intro i _ hi
    have := h (i - 1) (by simpa using hi)
    rw [sub_add_cancel] at this
    rw [this]; ring
  · simp

theorem weight_vadd (k : ZMod l) (x : Word l (Fin K)) :
    ZMod.stdAddChar k * weight (k +ᵥ x) = weight x := by
  rw [weight, weight, mul_sum, ← Equiv.sum_comp (Equiv.subRight k)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.subRight_apply, Word.vadd_apply, sub_add_cancel]
  rw [mul_left_comm, ← AddChar.map_add_eq_mul]
  congr 3; ring

/-- A closed walk in the de Bruijn graph. -/
def ClosedWalk {C : Type*} (v : ℕ → Word l C) (p : ℕ) : Prop :=
  0 < p ∧ (∀ n, (v n).Adj (v (n + 1))) ∧ ∀ n, v (n + p) = v n

theorem sum_range_shift {M : Type*} [AddCommMonoid M] {f : ℕ → M} {p : ℕ}
    (hf : ∀ n, f (n + p) = f n) : ∑ n ∈ range p, f (n + 1) = ∑ n ∈ range p, f n := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [sum_range_succ, sum_range_succ']
    have := hf 0
    rw [zero_add] at this
    rw [this]

/-- The weights along a closed walk sum to zero. -/
theorem ClosedWalk.sum_weight {v : ℕ → Word l (Fin K)} {p : ℕ} (h : ClosedWalk v p) (hl : 2 ≤ l) :
    ∑ n ∈ range p, weight (v n) = 0 := by
  let c : ZMod l → ℂ := fun j => ∑ n ∈ range p, ((v n j : ℕ) : ℂ)
  have hstep : ∀ j : ZMod l, j + 1 ≠ 0 → c (j + 1) = c j := by
    intro j hj
    have h1 := sum_range_shift (f := fun n => ((v n j : ℕ) : ℂ)) (p := p)
      fun n => by simp only [h.2.2]
    simp only [c]
    rw [← h1]
    exact sum_congr rfl fun n _ => by rw [h.2.1 n j hj]
  have hconst : ∀ n : ℕ, n < l → c (n : ZMod l) = c 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hne : ((n : ZMod l) + 1) ≠ 0 := by
        intro h0
        have h1 : ((n + 1 : ℕ) : ZMod l) = 0 := by exact_mod_cast h0
        exact absurd (Nat.le_of_dvd (Nat.succ_pos n) ((ZMod.natCast_eq_zero_iff _ _).1 h1))
          (by omega)
      rw [Nat.cast_succ, hstep _ hne, ih (by omega)]
  have hne : (ZMod.stdAddChar : AddChar (ZMod l) ℂ) ≠ 1 := by
    intro h1
    have h2 : (ZMod.stdAddChar (1 : ZMod l) : ℂ) = ZMod.stdAddChar (0 : ZMod l) := by
      rw [h1]; simp
    have h3 := ZMod.injective_stdAddChar h2
    have : Fact (1 < l) := ⟨hl⟩
    exact one_ne_zero h3
  calc ∑ n ∈ range p, weight (v n)
      = ∑ j : ZMod l, c j * ZMod.stdAddChar j := by
        simp only [weight, c, sum_mul]; exact sum_comm
    _ = ∑ j : ZMod l, c 0 * ZMod.stdAddChar j := by
        refine sum_congr rfl fun j _ => ?_
        rw [← hconst j.val j.val_lt, ZMod.natCast_zmod_val]
    _ = 0 := by rw [← mul_sum, AddChar.sum_eq_zero_of_ne_one hne, mul_zero]

/-- The angle `2 π / l`. -/
theorem stdAddChar_eq_exp (k : ZMod l) :
    (ZMod.stdAddChar k : ℂ) = Complex.exp (((k.val : ℝ) * (2 * Real.pi / l) : ℝ) * Complex.I) := by
  have h := ZMod.stdAddChar_coe (N := l) (k.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [h]
  congr 1
  push_cast
  ring

theorem im_stdAddChar_one_pos (hl : 3 ≤ l) : 0 < (ZMod.stdAddChar (1 : ZMod l) : ℂ).im := by
  have : Fact (1 < l) := ⟨by omega⟩
  have h3 : (3 : ℝ) ≤ l := by exact_mod_cast hl
  rw [stdAddChar_eq_exp, ZMod.val_one, Complex.exp_ofReal_mul_I_im]
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos; positivity
  · rw [Nat.cast_one, one_mul, div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]

/-- The half-open sector of weights whose rotation leaves the closed upper half-plane. -/
def InSector (l : ℕ) [NeZero l] (z : ℂ) : Prop :=
  0 ≤ z.im ∧ (ZMod.stdAddChar (1 : ZMod l) * z).im < 0

theorem InSector.ne_zero {z : ℂ} (h : InSector l z) : z ≠ 0 := by
  rintro rfl
  simpa using h.2

theorem InSector.arg_mem (hl : 2 ≤ l) {z : ℂ} (h : InSector l z) :
    Real.pi - 2 * Real.pi / l < z.arg ∧ z.arg ≤ Real.pi := by
  refine ⟨?_, Complex.arg_le_pi z⟩
  by_contra hcon
  push Not at hcon
  have : Fact (1 < l) := ⟨by omega⟩
  have h0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 h.1
  have h1 : (ZMod.stdAddChar (1 : ZMod l) * z).im = ‖z‖ * Real.sin (2 * Real.pi / l + z.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [stdAddChar_eq_exp, ZMod.val_one, mul_left_comm, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Nat.cast_one, one_mul]
  have h2 : 0 ≤ Real.sin (2 * Real.pi / l + z.arg) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · have := Real.pi_pos; positivity
    · linarith
  have h3 := h.2
  rw [h1] at h3
  exact absurd (mul_nonneg (norm_nonneg z) h2) (not_le.2 h3)

/-- The sector contains at most one rotation of a complex number. -/
theorem InSector.rotation_unique (hl : 2 ≤ l) {z z' : ℂ} (h : InSector l z) (h' : InSector l z')
    {k : ZMod l} (hk : ZMod.stdAddChar k * z' = z) : k = 0 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hz := h.ne_zero
  have hz' := h'.ne_zero
  obtain ⟨a1, a2⟩ := h.arg_mem hl
  obtain ⟨b1, b2⟩ := h'.arg_mem hl
  have hnorm : ‖z'‖ = ‖z‖ := by
    rw [← hk, norm_mul, stdAddChar_eq_exp, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hexp : Complex.exp (((k.val : ℝ) * (2 * Real.pi / l) + z'.arg : ℝ) * Complex.I) =
      Complex.exp ((z.arg : ℝ) * Complex.I) := by
    have h1 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz
    apply mul_left_cancel₀ h1
    rw [Complex.norm_mul_exp_arg_mul_I z, Complex.ofReal_add, add_mul, Complex.exp_add,
      ← stdAddChar_eq_exp, mul_left_comm, ← hnorm, Complex.norm_mul_exp_arg_mul_I z', hk]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hreal : (k.val : ℝ) * (2 * Real.pi / l) + z'.arg = z.arg + n * (2 * Real.pi) := by
    have h1 : ((((k.val : ℝ) * (2 * Real.pi / l) + z'.arg : ℝ) : ℂ)) * Complex.I =
        ((z.arg + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hn]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h1
  have hθ : 0 < 2 * Real.pi / l := by have := Real.pi_pos; positivity
  have h2 : (2 * Real.pi / l) * ((k.val : ℝ) - n * l) = z.arg - z'.arg := by
    have : (2 * Real.pi / l) * (n * l) = n * (2 * Real.pi) := by field_simp
    rw [mul_sub, this]; linarith
  have h3 : |(k.val : ℝ) - n * l| < 1 := by
    have h4 : |(2 * Real.pi / l) * ((k.val : ℝ) - n * l)| < 2 * Real.pi / l := by
      rw [h2, abs_lt]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hθ] at h4
    exact (mul_lt_iff_lt_one_right hθ).1 h4
  have h5 : (k.val : ℤ) - n * l = 0 := by
    have h6 : |((k.val : ℤ) - n * l : ℤ)| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 h6
  have h7 : ((k.val : ℤ) : ZMod l) = ((n * l : ℤ) : ZMod l) := by
    congr 1; omega
  simpa using h7

/-- The cut. It contains the words whose weight lies in the sector, and one word from every rotation
class of weight zero. -/
def cutSet (l K : ℕ) [NeZero l] : Set (Word l (Fin K)) :=
  {x | InSector l (weight x) ∨
    weight x = 0 ∧ (Quotient.mk (AddAction.orbitRel (ZMod l) (Word l (Fin K))) x).out = x}

theorem cutSet_injOn (hl : 2 ≤ l) :
    Set.InjOn (Quotient.mk (AddAction.orbitRel (ZMod l) (Word l (Fin K)))) (cutSet l K) := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := Quotient.exact hxy
  have hw : ZMod.stdAddChar k * weight x = weight y := by
    rw [← weight_vadd k y]
    exact congrArg (fun z => _ * weight z) hk.symm
  have hk' : k +ᵥ y = x := hk
  rcases hx with hx | ⟨hx0, hx⟩ <;> rcases hy with hy | ⟨hy0, hy⟩
  · have := InSector.rotation_unique hl hy hx hw
    rw [this, zero_vadd] at hk'
    exact hk'.symm
  · rw [hy0] at hw
    rcases mul_eq_zero.1 hw with h | h
    · rw [stdAddChar_eq_exp] at h; exact absurd h (Complex.exp_ne_zero _)
    · exact absurd h hx.ne_zero
  · rw [hx0, mul_zero] at hw
    exact absurd hw.symm hy.ne_zero
  · rw [← hx, ← hy, hxy]

/-- Every closed walk meets the cut. -/
theorem ClosedWalk.exists_mem_cutSet (hl : 3 ≤ l) {v : ℕ → Word l (Fin K)} {p : ℕ}
    (h : ClosedWalk v p) : ∃ n, v n ∈ cutSet l K := by
  by_contra hcon
  push Not at hcon
  have him : ∀ n, (ZMod.stdAddChar (1 : ZMod l) * weight (v (n + 1))).im = (weight (v n)).im := by
    intro n
    rw [weight_adj (h.2.1 n)]
    simp
  have hneg : ∀ n, (weight (v n)).im < 0 → (weight (v (n + 1))).im < 0 := by
    intro n hn
    by_contra hge
    exact hcon (n + 1) (Or.inl ⟨not_lt.1 hge, by rw [him]; exact hn⟩)
  have hneg' : ∀ n k, (weight (v n)).im < 0 → (weight (v (n + k))).im < 0 := by
    intro n k hn
    induction k with
    | zero => exact hn
    | succ k ih => exact hneg _ ih
  have hperiod : ∀ n k, v (n + k * p) = v n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, h.2.2, ih]
  have hsum : ∑ n ∈ range p, (weight (v n)).im = 0 := by
    have := congrArg Complex.im (h.sum_weight (by omega))
    simpa using this
  have hnonneg : ∀ n, 0 ≤ (weight (v n)).im := by
    intro n
    by_contra hlt
    push Not at hlt
    have hall : ∀ m, (weight (v m)).im < 0 := by
      intro m
      have h1 := hneg' n (m + n * p - n) hlt
      have h2 : n ≤ n * p := Nat.le_mul_of_pos_right n h.1
      rwa [show n + (m + n * p - n) = m + n * p by omega, hperiod] at h1
    have h3 : ∑ n ∈ range p, (weight (v n)).im < 0 :=
      sum_neg (fun m _ => hall m) ⟨0, mem_range.2 h.1⟩
    linarith
  have hzero : ∀ n, (weight (v n)).im = 0 := by
    intro n
    have h1 := (sum_eq_zero_iff_of_nonneg fun m _ => hnonneg m).1 hsum (n % p)
      (mem_range.2 (Nat.mod_lt _ h.1))
    have h2 := hperiod (n % p) (n / p)
    rw [mul_comm, Nat.mod_add_div] at h2
    rwa [h2]
  have hw1 : ∀ n, weight (v (n + 1)) = 0 := by
    intro n
    have h1 := hzero (n + 1)
    have h2 := (him n).trans (hzero n)
    rw [Complex.mul_im, h1, mul_zero, zero_add] at h2
    exact Complex.ext ((mul_eq_zero.1 h2).resolve_left (im_stdAddChar_one_pos hl).ne') h1
  have hw : ∀ n, weight (v n) = 0 := by
    intro n
    have h1 := hw1 (n + p - 1)
    rwa [show n + p - 1 + 1 = n + p by have := h.1; omega, h.2.2] at h1
  have hrot : ∀ n, v (n + 1) = (1 : ZMod l) +ᵥ v n := by
    intro n
    have h1 := weight_adj (h.2.1 n)
    rw [hw, hw, mul_zero, zero_add, eq_comm, sub_eq_zero] at h1
    have h2 : v (n + 1) (-1) = v n 0 := Fin.ext (by exact_mod_cast h1)
    funext i
    rw [Word.vadd_apply]
    by_cases hi : i + 1 = 0
    · rw [hi, eq_neg_of_add_eq_zero_left hi, h2]
    · exact h.2.1 n i hi
  have hrot' : ∀ n : ℕ, v n = (n : ZMod l) +ᵥ v 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hrot, ih, vadd_vadd]; congr 1; push_cast; ring
  obtain ⟨k, hk⟩ := Quotient.mk_out (s := AddAction.orbitRel (ZMod l) (Word l (Fin K))) (v 0)
  have hk' : v k.val = (Quotient.mk (AddAction.orbitRel (ZMod l) (Word l (Fin K))) (v 0)).out := by
    rw [hrot', ZMod.natCast_zmod_val]; exact hk
  refine hcon k.val (Or.inr ⟨hw _, ?_⟩)
  have : Quotient.mk (AddAction.orbitRel (ZMod l) (Word l (Fin K))) (v k.val) =
      Quotient.mk _ (v 0) := by
    rw [hk']; exact Quotient.out_eq _
  rw [this, hk']

end Weight

/-- **Decycling set.** For `l ≥ 2` some set of words meets every closed walk and has at most one
word in every rotation class. -/
theorem exists_decycling (l K : ℕ) [NeZero l] (hl : 2 ≤ l) :
    ∃ A : Set (Word l (Fin K)),
      Set.InjOn (Quotient.mk (AddAction.orbitRel (ZMod l) (Word l (Fin K)))) A ∧
      ∀ v p, ClosedWalk v p → ∃ n, v n ∈ A := by
  rcases hl.eq_or_lt with rfl | hl
  · refine ⟨{x | x 0 ≤ x 1}, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨k, hk⟩ := Quotient.exact hxy
      have hk' : k +ᵥ y = x := hk
      have h0 := congrFun hk' 0
      have h1 := congrFun hk' 1
      rw [Word.vadd_apply] at h0 h1
      change x 0 ≤ x 1 at hx
      change y 0 ≤ y 1 at hy
      have hk2 : k = 0 ∨ k = 1 := (by decide : ∀ m : ZMod 2, m = 0 ∨ m = 1) k
      rcases hk2 with rfl | rfl
      · rw [← hk', zero_vadd]
      · rw [show (0 : ZMod 2) + 1 = 1 from rfl] at h0
        rw [show (1 : ZMod 2) + 1 = 0 from rfl] at h1
        have h01 : x 0 = x 1 := le_antisymm hx (by rw [← h0, ← h1]; exact hy)
        funext i
        have hi : i = 0 ∨ i = 1 := (by decide : ∀ m : ZMod 2, m = 0 ∨ m = 1) i
        rcases hi with rfl | rfl
        · rw [h01]; exact h1.symm
        · rw [← h01]; exact h0.symm
    · intro v p h
      by_contra hcon
      push Not at hcon
      have hlt : ∀ n, v (n + 1) 0 < v n 0 := by
        intro n
        have h1 := h.2.1 n 0 (by decide)
        rw [zero_add] at h1
        rw [h1]
        exact not_le.1 (hcon n)
      have hanti : StrictAnti fun n => v n 0 := strictAnti_nat_of_succ_lt hlt
      have := hanti h.1
      simp only at this
      rw [show p = 0 + p by simp, h.2.2] at this
      exact lt_irrefl _ this
  · exact ⟨cutSet l K, cutSet_injOn (by omega), fun v p h => h.exists_mem_cutSet hl⟩

/-- **Disjoint cycles.** A family of pairwise disjoint closed walks over `K` symbols has at most
`N_K(l)` members. -/
theorem card_le_necklaceNumber {l K : ℕ} [NeZero l] (hl : 2 ≤ l) {ι : Type*}
    (v : ι → ℕ → Word l (Fin K)) (p : ι → ℕ) (h : ∀ s, ClosedWalk (v s) (p s))
    (hdisj : ∀ s t m n, v s m = v t n → s = t) : Nat.card ι ≤ necklaceNumber K l := by
  obtain ⟨A, hA, hmeet⟩ := exists_decycling l K hl
  choose n hn using fun s => hmeet _ _ (h s)
  rw [← card_necklace]
  exact Nat.card_le_card_of_injective
    (fun s => Quotient.mk (AddAction.orbitRel (ZMod l) (Word l (Fin K))) (v s (n s)))
    fun s t hst => hdisj s t _ _ (hA (hn s) (hn t) hst)

/-! ## Automata with an identity letter -/

section Idle

variable {S Q C : Type*} {T : S → Q → Q} {q₀ : Q} {H : ℕ}

/-- Every state is the label of some chosen window. -/
theorem WindowLabeling.exists_label (W : WindowLabeling T q₀ H C) (hT : Reachable T q₀) (s : Q) :
    ∃ v ∈ W.V, W.D v = s := by
  obtain ⟨u, rfl⟩ := hT s
  have : ∀ (u : List S) (v : Window S C), v ∈ W.V → ∃ v' ∈ W.V, W.D v' = run T u (W.D v) := by
    intro u
    induction u with
    | nil => intro v hv; exact ⟨v, hv, rfl⟩
    | cons a u ih =>
      intro v hv
      obtain ⟨b, h1, h2⟩ := W.closed v hv a
      obtain ⟨v', h3, h4⟩ := ih _ h1
      exact ⟨v', h3, by rw [h4, h2]; rfl⟩
  obtain ⟨v, hv, h⟩ := this u _ W.start_mem
  exact ⟨v, hv, by rw [h, W.start_label]⟩

/-- **Disjoint cycles from states.** If a letter acts as the identity then every state carries a
directed cycle in the de Bruijn graph of order `H + 1`, the vertices of one cycle are distinct, and
cycles of different states are disjoint. -/
theorem WindowLabeling.exists_disjoint_cycles [Finite C] (W : WindowLabeling T q₀ H C)
    (hT : Reachable T q₀) (e : S) (he : ∀ s, T e s = s) :
    ∃ (v : Q → ℕ → Word (H + 1) C) (p : Q → ℕ), (∀ s, ClosedWalk (v s) (p s)) ∧
      (∀ s, Set.InjOn (v s) (Set.Iio (p s))) ∧ ∀ s t m n, v s m = v t n → s = t := by
  classical
  choose nxt h1 h2 using W.closed
  let f : W.V → W.V := fun v => ⟨v.1.shift H e (nxt v.1 v.2 e), h1 v.1 v.2 e⟩
  have hf : ∀ v, W.D (f v).1 = W.D v.1 := fun v => (h2 v.1 v.2 e).trans (he _)
  have hfn : ∀ (n : ℕ) v, W.D (f^[n] v).1 = W.D v.1 := by
    intro n v
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hf, ih]
  -- the pairs of a window after `n` identity letters
  have hpairs : ∀ (v : W.V) (n i : ℕ), i < H → i < n →
      (f^[n] v).1.1[i]? = some ((f^[n - 1 - i] v).1.2, e) := by
    intro v n
    induction n with
    | zero => intro i _ hi; omega
    | succ n ih =>
      intro i hiH hi
      rw [Function.iterate_succ_apply']
      change (((_, e) :: (f^[n] v).1.1).take H)[i]? = _
      rw [List.getElem?_take_of_lt hiH]
      cases i with
      | zero => simp
      | succ i =>
        rw [List.getElem?_cons_succ, ih i (by omega) (by omega),
          show n + 1 - 1 - (i + 1) = n - 1 - i by omega]
  let w : W.V → ℕ → Word (H + 1) C := fun v n i => (f^[n + ZMod.val i] v).1.2
  have hadj : ∀ v n, (w v n).Adj (w v (n + 1)) := by
    intro v n i hi
    have hlt : i.val + 1 < H + 1 := by
      have h3 : i.val < H + 1 := ZMod.val_lt i
      have h4 : i.val ≠ H := by
        intro h5
        apply hi
        rw [← ZMod.natCast_zmod_val i, h5]
        exact_mod_cast ZMod.natCast_self (H + 1)
      omega
    have h3 : (i + 1).val = i.val + 1 := by
      have : i + 1 = ((i.val + 1 : ℕ) : ZMod (H + 1)) := by
        push_cast [ZMod.natCast_zmod_val]; ring
      rw [this, ZMod.val_cast_of_lt hlt]
    simp only [w, h3]
    rw [show n + 1 + i.val = n + (i.val + 1) by omega]
  -- the word determines the window
  have hinj : ∀ (v v' : W.V) (n n' : ℕ), w v n = w v' n' → f^[n + H] v = f^[n' + H] v' := by
    intro v v' n n' h
    have hval : ∀ i ≤ H, (f^[n + i] v).1.2 = (f^[n' + i] v').1.2 := by
      intro i hi
      have := congrFun h ((i : ℕ) : ZMod (H + 1))
      simpa only [w, ZMod.val_cast_of_lt (Nat.lt_succ_of_le hi)] using this
    refine Subtype.ext (Prod.ext (List.ext_getElem? fun i => ?_) (hval H le_rfl))
    rcases lt_or_ge i H with hi | hi
    · rw [hpairs v _ i hi (by omega), hpairs v' _ i hi (by omega),
        show n + H - 1 - i = n + (H - 1 - i) by omega,
        show n' + H - 1 - i = n' + (H - 1 - i) by omega, hval _ (by omega)]
    · rw [List.getElem?_eq_none ((W.length_le _ (f^[n + H] v).2).trans hi),
        List.getElem?_eq_none ((W.length_le _ (f^[n' + H] v').2).trans hi)]
  choose v₀ hv₀ hD using W.exists_label hT
  let V₀ : Q → W.V := fun s => ⟨v₀ s, hv₀ s⟩
  have hrep : ∀ s, ∃ i j, i < j ∧ w (V₀ s) i = w (V₀ s) j := by
    intro s
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (w (V₀ s))
    rcases lt_or_gt_of_ne hij with h3 | h3
    · exact ⟨i, j, h3, h⟩
    · exact ⟨j, i, h3, h.symm⟩
  choose i j hij hw using hrep
  let y : Q → W.V := fun s => f^[i s + H] (V₀ s)
  have hper : ∀ s, Function.IsPeriodicPt f (j s - i s) (y s) := by
    intro s
    change f^[j s - i s] (f^[i s + H] (V₀ s)) = f^[i s + H] (V₀ s)
    rw [← Function.iterate_add_apply, show j s - i s + (i s + H) = j s + H by
      have := hij s; omega]
    exact (hinj _ _ _ _ (hw s)).symm
  have hpos : ∀ s, 0 < Function.minimalPeriod f (y s) := fun s =>
    (hper s).minimalPeriod_pos (by have := hij s; omega)
  have hDy : ∀ s, W.D (y s).1 = s := fun s => (hfn _ _).trans (hD s)
  refine ⟨fun s => w (y s), fun s => Function.minimalPeriod f (y s), fun s => ⟨hpos s,
    hadj _, fun n => ?_⟩, fun s a ha b hb hab => ?_, fun s t m n h => ?_⟩
  · funext k
    simp only [w]
    rw [show n + Function.minimalPeriod f (y s) + k.val =
      n + k.val + Function.minimalPeriod f (y s) by omega, Function.iterate_add_apply,
      (Function.isPeriodicPt_minimalPeriod f (y s)).eq]
  · have h3 := hinj _ _ _ _ hab
    refine Function.iterate_injOn_Iio_minimalPeriod ha hb ?_
    -- move back from `a + H` to `a` with a multiple of the period
    have h4 : ∀ c : ℕ, f^[c] (y s) =
        f^[H * Function.minimalPeriod f (y s) - H] (f^[c + H] (y s)) := by
      intro c
      have h5 : H ≤ H * Function.minimalPeriod f (y s) := Nat.le_mul_of_pos_right _ (hpos s)
      have h6 := ((Function.isPeriodicPt_minimalPeriod f (y s)).const_mul H).eq
      generalize y s = z at *
      rw [← Function.iterate_add_apply,
        show H * Function.minimalPeriod f z - H + (c + H) =
          c + H * Function.minimalPeriod f z by omega, Function.iterate_add_apply, h6]
    simp only
    rw [h4 a, h4 b, h3]
  · have h3 := congrArg (fun z : W.V => W.D z.1) (hinj _ _ _ _ h)
    simp only [hfn, hDy] at h3
    exact h3

/-- **Capacity with an identity letter.** `K` core values allow at most `N_K(H + 1)` states. -/
theorem idle_card_le [Fintype S] {G : Grid} {K : ℕ} (h : Feasible T q₀ G K)
    (hT : Reachable T q₀) (e : S) (he : ∀ s, T e s = s) :
    Nat.card Q ≤ necklaceNumber K (G.H + 1) := by
  obtain ⟨W⟩ := feasible_iff_windowLabeling.1 h
  obtain ⟨v, p, h1, _, h3⟩ := W.exists_disjoint_cycles hT e he
  exact card_le_necklaceNumber (by have := G.H_pos; omega) v p h1 h3

/-! ### Attainment by rotation and constant letters -/

/-- The automaton on rotation classes. The letter `none` is the identity and the letter `some r` is
constant with value `r`. -/
def resetStep (Q : Type*) : Option Q → Q → Q
  | none, s => s
  | some r, _ => r

theorem resetStep_reachable (Q : Type*) (q₀ : Q) : Reachable (resetStep Q) q₀ :=
  fun s => ⟨[some s], rfl⟩

/-- Rotate on `none`, and install the chosen word of a class on `some r`. -/
noncomputable def resetWord (l : ℕ) (C : Type*) :
    Option (Necklace l C) → Word l C → Word l C
  | none, x => (1 : ZMod l) +ᵥ x
  | some r, _ => r.out

theorem resetWord_run (l : ℕ) (C : Type*) (u : List (Option (Necklace l C))) :
    (∀ x y, run (resetWord l C) u x = run (resetWord l C) u y) ∨
      u = List.replicate u.length none ∧ ∀ i ≤ u.length, ∀ x : Word l C,
        run (resetWord l C) (u.take i) x = (i : ZMod l) +ᵥ x := by
  induction u with
  | nil => right; simp
  | cons a u ih =>
    rcases ih with h | ⟨h, hrun⟩
    · left; intro x y; exact h _ _
    · cases a with
      | some r => left; intro x y; rfl
      | none =>
        right
        refine ⟨by rw [List.length_cons, List.replicate_succ, ← h], fun i hi x => ?_⟩
        cases i with
        | zero => simp
        | succ i =>
          rw [List.take_succ_cons, run_cons, hrun i (by simpa using hi)]
          change _ +ᵥ ((1 : ZMod l) +ᵥ x) = _
          rw [vadd_vadd]; congr 1; push_cast; ring

/-- **Sharpness.** For every `K ≥ 1` the reset automaton on the rotation classes has `N_K(H + 1)`
states, an identity letter, and a realization with `K` core values. -/
theorem idle_sharp (G : Grid) {K : ℕ} (hK : 0 < K) :
    ∃ q₀ : Necklace (G.H + 1) (Fin K),
      Feasible (resetStep (Necklace (G.H + 1) (Fin K))) q₀ G K ∧
      Nat.card (Necklace (G.H + 1) (Fin K)) = necklaceNumber K (G.H + 1) := by
  classical
  let x₀ : Word (G.H + 1) (Fin K) := fun _ => ⟨0, hK⟩
  refine ⟨Quotient.mk _ x₀, ?_, card_necklace _ _⟩
  have := feasible_of_determined (G := G) (T := resetStep (Necklace (G.H + 1) (Fin K)))
    (q₀ := Quotient.mk _ x₀) (resetWord (G.H + 1) (Fin K)) x₀ (Quotient.mk _)
    (fun x => x 0) rfl (fun x a => by
      cases a with
      | none => exact Quotient.sound ⟨1, rfl⟩
      | some r => exact Quotient.out_eq r) fun u hu x y h => by
        rcases resetWord_run _ _ u with h1 | ⟨_, h1⟩
        · rw [h1 x y]
        · rw [trace_eq_iff] at h
          have hxy : x = y := by
            funext i
            have hi : i.val ≤ u.length := by
              rw [hu]; exact Nat.lt_succ_iff.1 (ZMod.val_lt i)
            have h2 := h i.val hi
            rw [h1 _ hi, h1 _ hi, Word.vadd_apply, Word.vadd_apply, zero_add,
              ZMod.natCast_zmod_val] at h2
            exact h2
          rw [hxy]
  simpa using this

end Idle

/-! ## The certificate for two symbols and horizon `8` -/

/-- `N_2(9) = 60`. -/
theorem necklaceNumber_two_nine : necklaceNumber 2 9 = 60 := by decide

/-- The `60` words of the cut, read as binary numbers with the oldest symbol first. -/
def cutWords : List ℕ :=
  [0, 16, 24, 36, 40, 50, 52, 56, 57, 60, 68, 73, 82, 84, 88, 89, 90, 92, 102, 106, 108, 109, 116,
    117, 118, 122, 123, 124, 125, 126, 148, 152, 153, 170, 172, 182, 186, 188, 189, 214, 219, 220,
    221, 238, 254, 255, 280, 308, 312, 313, 316, 346, 348, 374, 380, 381, 382, 444, 445, 511]

/-- The elimination ranks, packed with six binary digits per word. Words of the cut have rank
zero. -/
def rankTable : ℕ :=
  0x37dadd71b23d31c26ae789e133c2dbe996326a9a33e165d0c1cadbebb2326ea263e489e1083692a589f24e4e03d865c0810001b1b2316eaa6ae789e1081ed2a796324e3e33e165d0c21c118ca232483643e155e10834c29245f24e4d73d865b040000d71b23140c26ae789e101b2d2a996326a9a33e165d0c11c0180b232482e63e489e10834128e89f24e4e03d865c0810401810001412c02a789e1081c128c42324e3e03d465d0c21c118c2c02483513d055e10834c29245624e4d73d865a000dadd71b23d31c26ae789e100c2dbe996326a9a33e165d0c100002bb23240a263e489e1083692a589f24e4e03d865c081000180b23140aa6ae789e1081c028096324e3e33e165d0c21c118c0002483403e155e10834c29245f24e4d73d865b040000000b23140000ae789e1010002809632409a33e165d0c11c01800002482c03c089e10834128e01f24e4c03d865c0810401810001412c028089e1081c128c40024e3c03d465d0c21c118c2c02483513d054010834c29245624e4d73d8640

/-- The rank of a word. -/
def wordRank (w : ℕ) : ℕ := (rankTable >>> (6 * w)) % 64

theorem cutWords_length : cutWords.length = 60 := by decide

/-- **Decreasing rank.** On the complement of the cut every edge lowers the rank. -/
theorem wordRank_lt : ∀ w < 512, ∀ b < 2, w ∉ cutWords → 2 * w % 512 + b ∉ cutWords →
    wordRank (2 * w % 512 + b) < wordRank w := by
  have h : ∀ w < 512, ∀ b : Fin 2, w ∈ cutWords ∨ 2 * w % 512 + b ∈ cutWords ∨
      wordRank (2 * w % 512 + b) < wordRank w := by decide +kernel
  intro w hw b hb h1 h2
  exact ((h w hw ⟨b, hb⟩).resolve_left h1).resolve_left h2

/-- The elimination takes `55` rounds. Every rank between `1` and `55` is used, a word outside the
cut has a rank in this range, and a rank above one is witnessed by a successor one rank below. -/
theorem wordRank_rounds :
    (∀ w < 512, w ∉ cutWords → 1 ≤ wordRank w ∧ wordRank w ≤ 55) ∧
      (∀ r < 55, ∃ w < 512, w ∉ cutWords ∧ wordRank w = r + 1) ∧
      ∀ w < 512, w ∉ cutWords → wordRank w ≠ 1 →
        ∃ b < 2, 2 * w % 512 + b ∉ cutWords ∧ wordRank (2 * w % 512 + b) + 1 = wordRank w := by
  have h : ∀ w < 512, w ∈ cutWords ∨ wordRank w = 1 ∨
      ∃ b < 2, ¬2 * w % 512 + b ∈ cutWords ∧ wordRank (2 * w % 512 + b) + 1 = wordRank w := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun w hw h1 h2 => ?_⟩
  exact ((h w hw).resolve_left h1).resolve_left h2

/-- The number of a binary word of length nine. -/
def wordNumber (x : Word 9 (Fin 2)) : ℕ :=
  256 * (x 0 : ℕ) + 128 * (x 1 : ℕ) + 64 * (x 2 : ℕ) + 32 * (x 3 : ℕ) + 16 * (x 4 : ℕ) +
    8 * (x 5 : ℕ) + 4 * (x 6 : ℕ) + 2 * (x 7 : ℕ) + (x 8 : ℕ)

theorem wordNumber_lt (x : Word 9 (Fin 2)) : wordNumber x < 512 := by
  unfold wordNumber
  have := (x 0).2; have := (x 1).2; have := (x 2).2; have := (x 3).2; have := (x 4).2
  have := (x 5).2; have := (x 6).2; have := (x 7).2; have := (x 8).2
  omega

theorem wordNumber_injective : Function.Injective wordNumber := by
  intro x y h
  unfold wordNumber at h
  have hx := fun i => (x i).2
  have hy := fun i => (y i).2
  have := hx 0; have := hx 1; have := hx 2; have := hx 3; have := hx 4
  have := hx 5; have := hx 6; have := hx 7; have := hx 8
  have := hy 0; have := hy 1; have := hy 2; have := hy 3; have := hy 4
  have := hy 5; have := hy 6; have := hy 7; have := hy 8
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
    revert i; decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Fin.ext (by omega)

theorem wordNumber_adj {x y : Word 9 (Fin 2)} (h : x.Adj y) :
    wordNumber y = 2 * wordNumber x % 512 + (y 8 : ℕ) := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  have hx := fun i => (x i).2
  have := hx 0; have := hx 1; have := hx 2; have := hx 3; have := hx 4
  have := hx 5; have := hx 6; have := hx 7; have := hx 8
  unfold wordNumber
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [show (0 : ZMod 9) + 1 = 1 from rfl, show (1 : ZMod 9) + 1 = 2 from rfl,
    show (2 : ZMod 9) + 1 = 3 from rfl, show (3 : ZMod 9) + 1 = 4 from rfl,
    show (4 : ZMod 9) + 1 = 5 from rfl, show (5 : ZMod 9) + 1 = 6 from rfl,
    show (6 : ZMod 9) + 1 = 7 from rfl, show (7 : ZMod 9) + 1 = 8 from rfl]
  omega

/-- Every infinite walk on binary words of length nine meets the cut. -/
theorem exists_mem_cutWords (v : ℕ → Word 9 (Fin 2)) (h : ∀ n, (v n).Adj (v (n + 1))) :
    ∃ n, wordNumber (v n) ∈ cutWords := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ n, wordRank (wordNumber (v (n + 1))) < wordRank (wordNumber (v n)) := by
    intro n
    have h1 := wordNumber_adj (h n)
    have h2 := hcon (n + 1)
    rw [h1] at h2 ⊢
    exact wordRank_lt _ (wordNumber_lt _) _ (v (n + 1) 8).2 (hcon n) h2
  have hanti : StrictAnti fun n => wordRank (wordNumber (v n)) := strictAnti_nat_of_succ_lt hlt
  exact (not_strictAnti_of_wellFoundedLT _) hanti

/-- **Binary capacity at horizon `8`.** With an identity letter two core values allow at most
`60 < 512` states. The proof uses the explicit cut and its ranks. -/
theorem idle_binary_eight {S Q : Type*} [Fintype S] {T : S → Q → Q} {q₀ : Q} {G : Grid}
    (hG : G.H = 8) (h : Feasible T q₀ G 2) (hT : Reachable T q₀) (e : S) (he : ∀ s, T e s = s) :
    Nat.card Q ≤ 60 := by
  classical
  obtain ⟨W⟩ := feasible_iff_windowLabeling.1 h
  rw [hG] at W
  obtain ⟨v, p, h1, _, h3⟩ := W.exists_disjoint_cycles hT e he
  choose n hn using fun s => exists_mem_cutWords (v s) (h1 s).2.1
  have hinj : Function.Injective fun s : Q =>
      (⟨wordNumber (v s (n s)), List.mem_toFinset.2 (hn s)⟩ : cutWords.toFinset) := by
    intro s t hst
    exact h3 s t _ _ (wordNumber_injective (congrArg Subtype.val hst))
  calc Nat.card Q ≤ Nat.card cutWords.toFinset := Nat.card_le_card_of_injective _ hinj
    _ = cutWords.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ 60 := (List.toFinset_card_le _).trans cutWords_length.le

/-- The necklace count is far below the naive count of windows. -/
theorem sixty_lt : necklaceNumber 2 (8 + 1) = 60 ∧ 60 < 2 ^ (8 + 1) := by decide

/-- The cut is optimal, since the reset automaton attains `60` states at horizon `8`. -/
theorem idle_binary_eight_sharp {G : Grid} (hG : G.H = 8) :
    ∃ q₀ : Necklace 9 (Fin 2), Feasible (resetStep (Necklace 9 (Fin 2))) q₀ G 2 ∧
      Nat.card (Necklace 9 (Fin 2)) = 60 := by
  have h := idle_sharp G (K := 2) (by norm_num)
  rw [hG] at h
  obtain ⟨q₀, h1, h2⟩ := h
  exact ⟨q₀, h1, h2.trans necklaceNumber_two_nine⟩

end ContractingMemory
