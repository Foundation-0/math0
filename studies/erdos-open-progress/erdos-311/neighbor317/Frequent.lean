import Gap311
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! High-rate cutoffs for unsigned and signed reciprocal sums. -/
namespace Frequent
open Finset Gap311 Real Filter

/-- Dual certificate for the cost of the last group of cutoffs. -/
theorem charge {d a v t z : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hc : (2*d+2)*a ≤ 1)
    (hw : (1-a)*z ≤ t) (hp : (1-a)*(d*v+z) ≤ (d+1/2)*t) :
    2*d*a*v + z - t ≤ 2*d*a*z := by
  have hb : 0 < 1-a := by nlinarith [mul_nonneg hd.le ha]
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left hp ha,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hc)]

/-- Group equal exponents, charge the last group and recurse on its predecessors.
    No regularity, monotonicity or prescribed choice of the attaining values. -/
theorem pack {d a : ℝ} (hd0 : 1 ≤ d) (ha : 0 ≤ a) (hc : (2*d+2)*a ≤ 1)
    (H : ℕ → ℝ) (S : Finset ℕ) (X : ℕ) (hX : ∀ n ∈ S, n ≤ X)
    (low : ∀ n ∈ S, (1-a)*n ≤ H n)
    (high : ∀ n ∈ S, H n ≤ n-1)
    (pair : ∀ v ∈ S, ∀ w ∈ S, v < w → H v ≠ H w →
       d * min (H v) (H w) + max (H v) (H w) ≤ (d+1/2)*(w-1 : ℝ)) :
    (S.card : ℝ) ≤ 2*d*a*X := by
  classical
  have hd : 0 < d := by linarith
  induction X using Nat.strong_induction_on generalizing S with
  | h X ih =>
    by_cases he : S.Nonempty
    · let z := S.max' he
      have hz : z ∈ S := max'_mem S he
      let E := S.filter (fun n => H n = H z)
      have hE : E.Nonempty := ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩
      let w := E.min' hE
      obtain ⟨hw, hEq⟩ := mem_filter.mp (show w ∈ E from min'_mem E hE)
      have hwz : w ≤ z := le_max' S w hw
      have hzX := hX z hz
      have hlin : (1-a)*z ≤ (w:ℝ) - 1 := by
        exact (low z hz).trans (by rw [← hEq]; exact high w hw)
      let T := S.filter (fun n => n < w)
      have hT : T ⊆ S := filter_subset _ _
      have hb : 0 < 1-a := by nlinarith [mul_nonneg hd.le ha]
      have hl : (0:ℝ) ≤ (1-a)*z := by positivity
      have hw1 : 1 ≤ w := by
        have h : (1:ℝ) ≤ w := by linarith
        exact_mod_cast h
      obtain ⟨v,hv,hvc⟩ : ∃ v : ℕ, (1-a)*(d*v+z) ≤ (d+1/2)*(w-1 : ℝ) ∧
          (T.card : ℝ) ≤ 2*d*a*v := by
        by_cases ht : T.Nonempty
        · let v := T.max' ht
          have hvm : v ∈ T := max'_mem T ht
          obtain ⟨hvS,hvw⟩ := mem_filter.mp hvm
          have hne : H v ≠ H w := by
            intro h
            exact hvw.not_ge (min'_le E v (mem_filter.mpr ⟨hvS, h.trans hEq⟩))
          have hp := pair v hvS w hw hvw hne
          have hvz : (v:ℝ) ≤ z := by exact_mod_cast (hvw.le.trans hwz)
          have hmin : (1-a)*v ≤ min (H v) (H w) := le_min (low v hvS)
            ((mul_le_mul_of_nonneg_left hvz hb.le).trans (by rw [hEq]; exact low z hz))
          have hmax : (1-a)*z ≤ max (H v) (H w) :=
            (low z hz).trans (by rw [← hEq]; exact le_max_right _ _)
          refine ⟨v, ?_, ih v (by omega) T (fun n hn => le_max' T n hn)
            (fun n hn => low n (hT hn)) (fun n hn => high n (hT hn))
            (fun i hi j hj => pair i (hT hi) j (hT hj))⟩
          linarith only [mul_le_mul_of_nonneg_left hmin hd.le,hmax,hp]
        · refine ⟨0, ?_, by simp [not_nonempty_iff_eq_empty.mp ht]⟩
          simp only [Nat.cast_zero, mul_zero, zero_add]
          have hd' : 1 ≤ d+1/2 := by
            linarith
          exact hlin.trans (le_mul_of_one_le_left (hl.trans hlin) hd')
      have hsub : S ⊆ T ∪ Icc w z := by
        intro n hn
        by_cases h : n < w
        · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
        · exact mem_union_right _ (mem_Icc.mpr ⟨le_of_not_gt h,le_max' S n hn⟩)
      have hcnt : S.card + w ≤ T.card + z + 1 := by
        have hh := (card_le_card hsub).trans (card_union_le T (Icc w z))
        rw [Nat.card_Icc] at hh
        omega
      have hcnt' : (S.card:ℝ) + w ≤ T.card + (z:ℝ) + 1 := by exact_mod_cast hcnt
      have hzX' : (z:ℝ) ≤ X := by exact_mod_cast hzX
      apply le_trans _ (mul_le_mul_of_nonneg_left hzX' (show 0 ≤ 2*d*a by positivity))
      linarith only [hcnt', hvc, charge hd ha hc hlin hv]
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
      positivity

def U (n : ℕ) := (Icc 1 n).filter (fun p => Nat.Prime p ∧ n < 2*p)
def P (n : ℕ) : ℝ := ∏ p ∈ U n, (p : ℝ)
def L (n : ℕ) : ℝ := D n

theorem upper {n p : ℕ} (h : p ∈ U n) : p.Prime ∧ p ≤ n ∧ n < 2*p :=
  ⟨(mem_filter.mp h).2.1, (mem_Icc.mp (mem_filter.mp h).1).2, (mem_filter.mp h).2.2⟩

theorem Lpos (n : ℕ) : 0 < L n := by
  unfold L
  exact_mod_cast Nat.pos_of_ne_zero (D_ne n)

theorem Ppos (n : ℕ) : 0 < P n := by
  exact prod_pos (fun p hp => by exact_mod_cast (upper hp).1.pos)

def Signed (n : ℕ) (x : ℝ) : Prop :=
  ∃ A ⊆ Icc 1 n, ∃ B ⊆ Icc 1 n, x = (err A : ℝ) - (err B : ℝ) ∧ 0 < x

def Unsigned (n : ℕ) (x : ℝ) : Prop :=
  ∃ A ⊆ Icc 1 n, x = |(err A : ℝ)| ∧ 0 < x

theorem clear {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    (M n A : ℝ) = (err A : ℝ) * L n := by
  unfold L
  exact_mod_cast (congrArg (fun x : ℚ => (x : ℝ)) (clear_error hA)).symm

theorem signed_clear {n : ℕ} {x : ℝ} (hx : Signed n x) :
    0 < x ∧ ∃ u : ℤ, (u : ℝ) = x * L n ∧
       ∀ p ∈ U n, ∃ a : ℤ, (a=0 ∨ a=1 ∨ a= -1) ∧
        u ≡ a * ((D n / p : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
  obtain ⟨A, hA, B, hB, rfl, hx⟩ := hx
  refine ⟨hx, M n A - M n B, by rw [Int.cast_sub, clear hA, clear hB, sub_mul], ?_⟩
  intro p hp
  obtain ⟨hpr,hle,ht⟩ := upper hp
  have hm (C : Finset ℕ) (hC : C ⊆ Icc 1 n) :
     M n C ≡ (if p ∈ C then ((D n / p : ℕ) : ℤ) else 0) [ZMOD (p:ℤ)] := by
    have hh : n < p^(1+1) := by
      rw [pow_succ,pow_one,mul_comm]
      exact ht.trans_le (Nat.mul_le_mul_right _ hpr.two_le)
    have h := residue hC hpr Nat.one_pos (by simpa only [pow_one] using hle) hh
    rw [pow_one, binary_block hC ht] at h
    exact h
  have h := (hm A hA).sub (hm B hB)
  by_cases ha : p ∈ A <;> by_cases hb : p ∈ B
  · exact ⟨0, by simp, by simpa [ha,hb] using h⟩
  · exact ⟨1, by simp, by simpa [ha,hb] using h⟩
  · exact ⟨-1, by simp, by simpa [ha,hb] using h⟩
  · exact ⟨0, by simp, by simpa [ha,hb] using h⟩

theorem grid {u : ℤ} (hu : 0 < (u:ℝ)) : 1 ≤ (u:ℝ) := by
  have h : 0 < u := by exact_mod_cast hu
  exact_mod_cast (show 1 ≤ u by omega)

theorem signed_floor {n : ℕ} {x : ℝ} (hx : Signed n x) : 0 < x ∧ 1 ≤ x * L n := by
  obtain ⟨h,u,hu,_⟩ := signed_clear hx
  exact ⟨h,by rw [← hu]; apply grid; rw [hu]; exact mul_pos h (Lpos n)⟩

theorem unsigned_floor {n : ℕ} {x : ℝ} (hx : Unsigned n x) : 0 < x ∧ 1 ≤ x * L n := by
  obtain ⟨A,hA,rfl,h⟩ := hx
  refine ⟨h,?_⟩
  have hh : (↑|M n A| : ℝ) = |(err A:ℝ)| * L n := by
    rw [Int.cast_abs, clear hA, abs_mul, abs_of_pos (Lpos n)]
  rw [← hh]
  apply grid
  rw [hh]
  exact mul_pos h (Lpos n)

/-- Ternary upper-half labels give four factors at the common cutoff. -/
theorem signed_product {n : ℕ} {x y : ℝ} (hx : Signed n x) (hy : Signed n y) (ho : y < x) :
    P n ≤ 1 * L n ^ 4 * x ^ 3 * y := by
  obtain ⟨h,u,hu,hu'⟩ := signed_clear hx
  obtain ⟨k,v,hv,hv'⟩ := signed_clear hy
  let z := u*v*(u^2-v^2)
  have hz : (z:ℝ) = L n ^ 4 * x * y * (x^2-y^2) := by
    unfold z
    push_cast
    rw [hu,hv]
    ring
  have hzpos : 0 < (z:ℝ) := by
    rw [hz]
    exact mul_pos (mul_pos (mul_pos (pow_pos (Lpos n) _) h) k)
      (by nlinarith)
  have hd : (∏ p ∈ U n, p) ∣ z.natAbs := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (upper hp).1 (upper hq).1).mpr hne)
    intro p hp
    obtain ⟨a,ha,ha'⟩ := hu' p hp
    obtain ⟨b,hb,hb'⟩ := hv' p hp
    have hc := (ha'.mul hb').mul ((ha'.pow 2).sub (hb'.pow 2))
    have hh : z ≡ 0 [ZMOD (p:ℤ)] := by
      apply hc.trans
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> simp
    apply Int.natCast_dvd.mp
    simpa using Int.modEq_iff_dvd.mp hh.symm
  have hp : P n ≤ (z:ℝ) := by
    have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (show z ≠ 0 by
      intro h0; simp [h0] at hzpos)) hd
    have ht : P n ≤ (z.natAbs:ℝ) := by unfold P; rw [← Nat.cast_prod (fun p => p)]; exact Nat.cast_le.mpr hh
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, abs_of_pos hzpos] at ht
    exact ht
  refine hp.trans ?_
  rw [hz]
  calc
    _ ≤ L n ^ 4 * x * y * x^2 := mul_le_mul_of_nonneg_left (by nlinarith)
        (mul_nonneg (mul_nonneg (by positivity) h.le) k.le)
    _ = _ := by ring

theorem unsigned_product {n : ℕ} {x y : ℝ} (hx : Unsigned n x) (hy : Unsigned n y) (ho : y < x) :
    P n ≤ 2 * L n ^ 3 * x ^ 2 * y := by
  obtain ⟨A,hA,rfl,h⟩ := hx
  obtain ⟨B,hB,rfl,k⟩ := hy
  have hh := three_factor hA hB (by intro hu; simp [hu] at h)
    (by intro hv; simp [hv] at k) (by intro h'; simp [h'] at ho) (U n) (fun _ hp => upper hp)
  have hp : P n ≤ L n ^ 3 * |(err A:ℝ) * (err B:ℝ) * ((err A:ℝ) - err B)| := by
    unfold P L
    rw [← Nat.cast_prod (fun p => p)] at *
    exact_mod_cast hh
  rw [abs_mul,abs_mul] at hp
  refine hp.trans ?_
  have hd : |(err A:ℝ) - err B| ≤ 2*|(err A:ℝ)| :=
    (abs_sub _ _).trans (by linarith)
  have ht := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ L n ^ 3 * (|(err A:ℝ)| * |(err B:ℝ)|) by have := Lpos n; positivity)
  linarith only [ht]

/-- Standard prime number theorem inputs at integral cutoffs. -/
def PrimeLimits : Prop :=
  Tendsto (fun n : ℕ => log (L n) / n) atTop (nhds 1) ∧
  Tendsto (fun n : ℕ => log (P n) / n) atTop (nhds (1/2))

structure Model (V : ℕ → ℝ → Prop) (d : ℕ) (C : ℝ) : Prop where
  degree : 1 ≤ d
  pos : 0 < C
  mono : ∀ {n m x}, n ≤ m → V n x → V m x
  grid : ∀ {n x}, V n x → 0 < x ∧ 1 ≤ x * L n
  prod : ∀ {n x y}, V n x → V n y → y < x → P n ≤ C * L n ^ (d+1) * x ^ d * y

variable {V : ℕ → ℝ → Prop} {d : ℕ} {C : ℝ}

theorem costs (pnt : PrimeLimits) (s : ℝ) (hs : 1 < s) (d : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, log (L n) ≤ s*(n-1 : ℝ) ∧
      log C + (d+1 : ℝ)*log (L n) - log (P n) ≤ (d+1/2 : ℝ)*s*(n-1 : ℝ) := by
  have h0 (x:ℝ) : Tendsto (fun n : ℕ => x / (n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha := (pnt.1.add (h0 s)).eventually_lt_const (show (1:ℝ) + 0 < s by linarith)
  have hb := (((tendsto_const_nhds (x := (d+1 : ℝ))).mul pnt.1).sub pnt.2).add
    (h0 (log C + (d+1/2 : ℝ)*s))
  have hc := hb.eventually_lt_const
    (show (d+1:ℝ)*1 - 1/2 + 0 < (d+1/2:ℝ)*s by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  filter_upwards [ha, hc, eventually_ge_atTop 1] with n hn hm hp
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  simp only [← mul_div_assoc, ← sub_div, ← add_div, div_lt_iff₀ hp'] at hn hm
  constructor <;> linarith

theorem log_pair (M : Model V d C) {n : ℕ} {x y : ℝ}
    (hx : V n x) (hy : V n y) (ho : y < x) :
    (d:ℝ) * (-log x) + (-log y) ≤ log C + (d+1:ℝ)*log (L n) - log (P n) := by
  have h := Real.log_le_log (Ppos n) (M.prod hx hy ho)
  have hh := M.pos
  have hL := Lpos n
  have hx' := (M.grid hx).1
  have hy' := (M.grid hy).1
  rw [log_mul (by positivity) hy'.ne', log_mul (by positivity) (by positivity),
    log_mul hh.ne' (by positivity), log_pow, log_pow, Nat.cast_add, Nat.cast_one] at h
  linarith

theorem norm_pair (M : Model V d C) {n : ℕ} {x y s : ℝ} (hs : 0 < s)
    (hx : V n x) (hy : V n y) (ho : y < x)
    (hc : log C + (d+1:ℝ)*log (L n) - log (P n) ≤ (d+1/2:ℝ)*s*(n-1:ℝ)) :
    (d:ℝ) * min (-log x/s) (-log y/s) + max (-log x/s) (-log y/s) ≤
      (d+1/2:ℝ)*(n-1:ℝ) := by
  have hxy := div_le_div_of_nonneg_right (neg_le_neg (log_le_log (M.grid hy).1 ho.le)) hs.le
  rw [min_eq_left hxy, max_eq_right hxy, ← mul_div_assoc, ← add_div, div_le_iff₀ hs]
  linarith only [(log_pair M hx hy ho).trans hc]

theorem late (M : Model V d C) {s b : ℝ} (hs : 0 < s)
    (hb : 0 ≤ b) (hc : (2*(d:ℝ)+2)*b ≤ 1)
    (S : Finset ℕ) (X : ℕ) (hX : ∀ n ∈ S, n ≤ X)
    (allowed : ∀ n ∈ S, ∃ x, V n x ∧ s*(1-b)*n ≤ -log x)
    (cost : ∀ n ∈ S, log (L n) ≤ s*(n-1:ℝ) ∧
      log C + (d+1:ℝ)*log (L n) - log (P n) ≤ (d+1/2:ℝ)*s*(n-1:ℝ)) :
    (S.card:ℝ) ≤ 2*d*b*X := by
  classical
  choose! x hx hx' using allowed
  apply pack (by exact_mod_cast M.degree) hb hc (fun n => -log (x n) / s) S X hX
  · intro n hn
    rw [le_div_iff₀ hs]
    linarith only [hx' n hn]
  · intro n hn
    have h := log_nonneg (M.grid (hx n hn)).2
    rw [log_mul (M.grid (hx n hn)).1.ne' (Lpos n).ne'] at h
    rw [div_le_iff₀ hs]
    linarith only [h, (cost n hn).1]
  · intro v hv w hw hvw hne
    have hv' := M.mono hvw.le (hx v hv)
    rcases lt_trichotomy (x w) (x v) with h|h|h
    · exact norm_pair M hs hv' (hx w hw) h (cost w hw).2
    · exact (hne (by rw [h])).elim
    · rw [min_comm,max_comm]
      exact norm_pair M hs (hx w hw) hv' h (cost w hw).2

/-- Upper natural density in eventual epsilon form. -/
def UpperDensity (E : ℕ → Prop) (r : ℝ) : Prop :=
  ∀ t > r, ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ n ∈ S, n ≤ X ∧ E n) → (S.card:ℝ) ≤ t*X

theorem density (pnt : PrimeLimits) (M : Model V d C) {α : ℝ} (ha : 0 ≤ α)
    (hc : (2*(d:ℝ)+2)*α < 1) {E : ℕ → Prop}
    (lower : ∀ b : ℝ, α < b → ∃ s : ℝ, 1 < s ∧
      ∀ᶠ n : ℕ in atTop, E n → ∃ x, V n x ∧ s*(1-b)*n ≤ -log x) :
    UpperDensity E (2*d*α) := by
  intro t ht
  have hd : 0 < (d : ℝ) := by exact_mod_cast M.degree
  obtain ⟨b, hab, hbt⟩ := exists_between (show α < min (1/(2*(d:ℝ)+2)) (t/(2*d)) by
    rw [lt_min_iff, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
    constructor <;> linarith)
  rw [lt_min_iff, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at hbt
  obtain ⟨s,hs,h⟩ := lower b hab
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.and (costs pnt s hs d C))
  have hpos : 0 < t-2*(d:ℝ)*b := by linarith
  have hsmall := (tendsto_const_nhds (x := (K:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hsmall.eventually_lt_const hpos, eventually_ge_atTop 1] with X hX hXp
  intro S hS
  let T := S.filter (fun n => K ≤ n)
  have hsub : S ⊆ T ∪ range K := by
    intro n hn
    by_cases h' : K ≤ n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h'⟩)
    · exact mem_union_right _ (mem_range.mpr (lt_of_not_ge h'))
  have hcnt : (S.card:ℝ) ≤ T.card + (K:ℝ) := by
    have h' := (card_le_card hsub).trans (card_union_le T (range K))
    rw [card_range] at h'
    exact_mod_cast h'
  have hT := late M (show 0 < s by linarith) (ha.trans hab.le) (by linarith) T X
    (fun n hn => (hS n (mem_filter.mp hn).1).1)
    (fun n hn => (hK n (mem_filter.mp hn).2).1 (hS n (mem_filter.mp hn).1).2)
    (fun n hn => (hK n (mem_filter.mp hn).2).2)
  rw [div_lt_iff₀ (show (0:ℝ) < X by exact_mod_cast hXp)] at hX
  linarith only [hcnt, hX, hT]

theorem signed_model : Model Signed 3 1 where
  degree := by decide
  pos := by norm_num
  mono := by
    rintro n m x h ⟨A,hA,B,hB,e,hp⟩
    exact ⟨A,hA.trans (Icc_subset_Icc le_rfl h), B,hB.trans (Icc_subset_Icc le_rfl h),e,hp⟩
  grid := signed_floor
  prod := signed_product

theorem unsigned_model : Model Unsigned 2 2 where
  degree := by decide
  pos := by norm_num
  mono := by
    rintro n m x h ⟨A,hA,e,hp⟩
    exact ⟨A,hA.trans (Icc_subset_Icc le_rfl h),e,hp⟩
  grid := unsigned_floor
  prod := unsigned_product

/-- Density at most 6α for signed sums with a small scaled numerator. -/
theorem signed_density (pnt : PrimeLimits) {α : ℝ} (ha : 0 ≤ α) (hc : α < 1/8) :
    UpperDensity (fun n => ∃ x, Signed n x ∧ x * L n ≤ exp (α*n)) (6*α) := by
  rw [show 6*α = 2*(↑(3:ℕ):ℝ)*α by norm_num]
  refine density pnt signed_model ha (by norm_num; linarith) ?_
  intro b hb
  let s := 1 + (b-α)/2
  have h : s*(1-b)+α < 1 := by
    unfold s
    nlinarith [mul_pos (sub_pos.mpr hb) (ha.trans_lt hb)]
  refine ⟨s, by unfold s; linarith, ?_⟩
  filter_upwards [pnt.1.eventually_const_lt h, eventually_ge_atTop 1] with n hn hp
  rintro ⟨x,hx,hx'⟩
  refine ⟨x,hx,?_⟩
  have hy := log_le_log (mul_pos (signed_floor hx).1 (Lpos n)) hx'
  rw [log_mul (signed_floor hx).1.ne' (Lpos n).ne',log_exp] at hy
  rw [lt_div_iff₀ (show (0:ℝ) < n by exact_mod_cast hp)] at hn
  linarith only [hy,hn]

/-- Density at most 4α for nonzero unsigned errors of rate at least 1−α. -/
theorem unsigned_density (pnt : PrimeLimits) {α : ℝ} (ha : 0 ≤ α) (hc : α < 1/6) :
    UpperDensity (fun n => ∃ x, Unsigned n x ∧ x ≤ exp (-(1-α)*n)) (4*α) := by
  rw [show 4*α = 2*(↑(2:ℕ):ℝ)*α by norm_num]
  refine density pnt unsigned_model ha (by norm_num; linarith) ?_
  intro b hb
  let s := 1 + (b-α)/2
  have h : s*(1-b) ≤ 1-α := by
    unfold s
    nlinarith [mul_pos (sub_pos.mpr hb) (ha.trans_lt hb)]
  refine ⟨s, by unfold s; linarith, Eventually.of_forall ?_⟩
  rintro n ⟨x,hx,hx'⟩
  refine ⟨x,hx,?_⟩
  have hy := log_le_log (unsigned_floor hx).1 hx'
  rw [log_exp] at hy
  linarith only [hy, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

end Frequent
