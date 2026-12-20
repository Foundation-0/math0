import Erdos811Blowup
import Erdos811TrigFree
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Even-$m$ Two-Layer Sum Colouring & Trig-Free Fourier Obstruction (Lemma 3)

For any even $m \ge 2$ and odd shift $s_1 \in \mathbb{N}$, defines the balanced
$2$-regular $m$-colouring `twoLayerLab m s1` of $K_{2m+1}$ on `Option (ZMod m × Bool)`:
- Layer 0–0: `C((x, false), (y, false)) = x + y`
- Layer 1–1: `C((x, true), (y, true)) = x + y + s1`
- Cross-layer: `C((x, false), (y, true)) = x + y`
- Apex $\infty$: `C((x, false), none) = 2 * x`, `C((y, true), none) = 2 * y + s1`.

Proves:
1. `twoLayerLab_isBalancedDeg`: exact 2-balancedness for every even $m \ge 2$ and odd $s_1$.
2. Exact convolution identity `(1_A * 1_A)(c) + 2(1_A * 1_B)(c) + (1_B * 1_B)(c - s1) = 2 + σ D(c)`.
3. Antipodal-pair bound `∑ c, (D c) ^ 2 ≤ s + 4 * (1 - ε)`.
4. Self-contained DFT + weighted Parseval identity on `ZMod m`.
5. Unified trig-free Fourier obstruction combining `Erdos811TrigFree` (`dagger_complex`,
   `weight_majorant`, `mu_sq_bound`, `final_3a_eps0/1`, `final_3b_eps0/1`):
   - `twoLayer_noRainbow_3a`: all $q \ge 10$ with $m = \binom{q}{2} \equiv 2 \pmod 4$ ($s_1 = m/2$,
     covering $q = 12, 13$),
   - `twoLayer_noRainbow_3b`: all $q \ge 16$ with $m = \binom{q}{2}$ even ($s_1 = 1$),
   - `not_hasRainbowProperty_even_m_ge_12`: `¬ HasRainbowProperty K_q` for all $q \ge 12$
     with $q \equiv 0, 1 \pmod 4$.
-/

open SimpleGraph BigOperators

namespace Erdos811

section TwoLayerColoring

/-- The two-layer sum colouring $C_{m, s_1}$ on `Option (ZMod m × Bool)`. -/
def twoLayerFun (m s1 : ℕ) :
    Option (ZMod m × Bool) → Option (ZMod m × Bool) → ZMod m
  | some (x, false), some (y, false) => x + y
  | some (x, true),  some (y, true)  => x + y + (s1 : ZMod m)
  | some (x, false), some (y, true)  => x + y
  | some (x, true),  some (y, false) => x + y
  | some (x, false), none            => 2 * x
  | none,            some (y, false) => 2 * y
  | some (x, true),  none            => 2 * x + (s1 : ZMod m)
  | none,            some (y, true)  => 2 * y + (s1 : ZMod m)
  | none,            none            => 0

theorem twoLayerFun_comm (m s1 : ℕ) (u v : Option (ZMod m × Bool)) :
    twoLayerFun m s1 u v = twoLayerFun m s1 v u := by
  rcases u with _ | ⟨x, b1⟩ <;> rcases v with _ | ⟨y, b2⟩
  · rfl
  · cases b2 <;> rfl
  · cases b1 <;> rfl
  · cases b1 <;> cases b2 <;> simp [twoLayerFun, add_comm]

/-- `twoLayerFun m s1` packaged as a `TopEdgeLabeling`. -/
def twoLayerLab (m s1 : ℕ) : TopEdgeLabeling (Option (ZMod m × Bool)) (ZMod m) :=
  EdgeLabeling.mk (fun u v _ => twoLayerFun m s1 u v) (fun u v _ => twoLayerFun_comm m s1 v u)

lemma twoLayerLab_get (m s1 : ℕ) (u v : Option (ZMod m × Bool)) (h : u ≠ v) :
    (twoLayerLab m s1).get u v h = twoLayerFun m s1 u v := rfl

/-- Half-period element `h = (m / 2 : ZMod m)` for even `m`. -/
lemma two_mul_half_even {m : ℕ} (heven : Even m) :
    (2 : ZMod m) * ((m / 2 : ℕ) : ZMod m) = 0 := by
  obtain ⟨k, rfl⟩ := heven
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  have h1 : (2 : ZMod (k + k)) * (k : ZMod (k + k)) = ((k + k : ℕ) : ZMod (k + k)) := by
    push_cast; ring
  rw [h1, ZMod.natCast_self]

/-- For even `m ≥ 2`, `((m / 2 : ℕ) : ZMod m) ≠ 0`. -/
lemma half_even_ne_zero {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    ((m / 2 : ℕ) : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  obtain ⟨k, rfl⟩ := heven
  omega

/-- For even `m ≥ 2`, `(2 * x).val % 2 = 0` in `ZMod m`. -/
lemma val_two_mul_mod_two {m : ℕ} [NeZero m] (heven : Even m) (x : ZMod m) :
    (2 * x).val % 2 = 0 := by
  have h2x : (2 * x).val = (2 * x.val) % m := by
    rw [← ZMod.val_natCast (n := m) (2 * x.val)]
    congr 1
    simp
  rw [h2x]
  obtain ⟨k, rfl⟩ := heven
  have hmod : (2 * x.val) % (k + k) % 2 = (2 * x.val) % 2 := by
    have hdvd : 2 ∣ k + k := ⟨k, by omega⟩
    exact Nat.mod_mod_of_dvd (2 * x.val) hdvd
  rw [hmod]
  omega

/-- Parity of `(a + b).val` in `ZMod m` for even `m`. -/
lemma val_add_mod_two {m : ℕ} [NeZero m] (heven : Even m) (a b : ZMod m) :
    (a + b).val % 2 = (a.val + b.val) % 2 := by
  rw [ZMod.val_add]
  obtain ⟨k, rfl⟩ := heven
  exact Nat.mod_mod_of_dvd (a.val + b.val) ⟨k, by omega⟩

/-- Parity of `(s1 : ZMod m).val` for even `m` and odd `s1`. -/
lemma val_odd_natCast_mod_two {m s1 : ℕ} [NeZero m] (heven : Even m) (hs1 : Odd s1) :
    (s1 : ZMod m).val % 2 = 1 := by
  rw [ZMod.val_natCast]
  obtain ⟨k, rfl⟩ := heven
  rw [Nat.mod_mod_of_dvd s1 ⟨k, by omega⟩]
  obtain ⟨t, rfl⟩ := hs1
  omega

/-- Parity of `(2 * y + s1).val` in `ZMod m` for even `m` and odd `s1`. -/
lemma val_two_mul_add_odd_mod_two {m s1 : ℕ} [NeZero m] (heven : Even m) (hs1 : Odd s1)
    (y : ZMod m) : (2 * y + (s1 : ZMod m)).val % 2 = 1 := by
  rw [val_add_mod_two heven, Nat.add_mod, val_two_mul_mod_two heven,
      val_odd_natCast_mod_two heven hs1]

/-- Parity of `(c - s1).val` when `c.val % 2 = 1` for even `m` and odd `s1`. -/
lemma val_sub_odd_mod_two {m s1 : ℕ} [NeZero m] (heven : Even m) (hs1 : Odd s1)
    {c : ZMod m} (hc : c.val % 2 = 1) : (c - (s1 : ZMod m)).val % 2 = 0 := by
  have h1 : (c - (s1 : ZMod m) + (s1 : ZMod m)).val % 2 = c.val % 2 := by rw [sub_add_cancel]
  rw [val_add_mod_two heven, Nat.add_mod, val_odd_natCast_mod_two heven hs1, hc] at h1
  omega

/-- Solutions of `2 * x = c` in `ZMod m` for even `m ≥ 2` and even `c.val`. -/
lemma two_mul_eq_iff_even {m : ℕ} [NeZero m] (hm : 2 ≤ m) (heven : Even m)
    {c : ZMod m} (hc : c.val % 2 = 0) (x : ZMod m) :
    2 * x = c ↔ x = ((c.val / 2 : ℕ) : ZMod m) ∨
      x = ((c.val / 2 : ℕ) : ZMod m) + ((m / 2 : ℕ) : ZMod m) := by
  let r : ZMod m := ((c.val / 2 : ℕ) : ZMod m)
  let h : ZMod m := ((m / 2 : ℕ) : ZMod m)
  have h2r : 2 * r = c := by
    have : 2 * (c.val / 2) = c.val := by omega
    calc (2 : ZMod m) * r = ((2 * (c.val / 2) : ℕ) : ZMod m) := by
          dsimp only [r]; push_cast; ring
      _ = (c.val : ZMod m) := by rw [this]
      _ = c := ZMod.natCast_zmod_val c
  have h2h : 2 * h = 0 := two_mul_half_even heven
  constructor
  · intro hx
    have hdiff : 2 * (x - r) = 0 := by
      rw [mul_sub, hx, h2r, sub_self]
    set z := x - r
    have hz_dvd : m ∣ 2 * z.val := by
      have hcast : ((2 * z.val : ℕ) : ZMod m) = 0 := by
        simpa [ZMod.natCast_zmod_val] using hdiff
      exact (ZMod.natCast_eq_zero_iff (2 * z.val) m).mp hcast
    have hz_lt : z.val < m := ZMod.val_lt z
    obtain ⟨k, rfl⟩ := heven
    have hkdvd : k ∣ z.val := by
      obtain ⟨t, ht⟩ := hz_dvd
      exact ⟨t, by nlinarith⟩
    obtain ⟨t, ht⟩ := hkdvd
    have ht_lt : t < 2 := by
      have : k * t < k + k := by omega
      have hkpos : 0 < k := by omega
      nlinarith
    have ht_cases : t = 0 ∨ t = 1 := by omega
    rcases ht_cases with rfl | rfl
    · left
      have hz0 : z = 0 := by
        rw [← ZMod.natCast_zmod_val z]
        simp [ht]
      exact sub_eq_zero.mp hz0
    · right
      have hzh : z = h := by
        rw [← ZMod.natCast_zmod_val z]
        have : z.val = (k + k) / 2 := by omega
        rw [this]
      exact eq_add_of_sub_eq' (by simpa [z, r, h] using hzh)
  · rintro (rfl | rfl)
    · exact h2r
    · rw [mul_add, h2r, h2h, add_zero]

/-- For every even `m ≥ 2` and odd `s1`, `twoLayerLab m s1` is 2-balanced on
`Option (ZMod m × Bool)`. -/
theorem twoLayerLab_isBalancedDeg {m s1 : ℕ} [NeZero m] (hm : 2 ≤ m) (heven : Even m)
    (hs1 : Odd s1) :
    IsBalancedDeg (twoLayerLab m s1) 2 := by
  let h : ZMod m := ((m / 2 : ℕ) : ZMod m)
  have hh0 : h ≠ 0 := half_even_ne_zero hm heven
  intro c v
  rcases v with _ | ⟨x, b⟩
  · -- Apex vertex `none`
    by_cases hc : c.val % 2 = 0
    · let r : ZMod m := ((c.val / 2 : ℕ) : ZMod m)
      have hne : (some (r, false) : Option (ZMod m × Bool)) ≠ some (r + h, false) := by
        intro heq
        have hr : r = r + h := congrArg Prod.fst (Option.some.inj heq)
        exact hh0 (by linear_combination -hr)
      have hset : ((twoLayerLab m s1).labelGraph c).neighborSet none
          = {some (r, false), some (r + h, false)} := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
          Set.mem_insert_iff, Set.mem_singleton_iff, twoLayerLab, EdgeLabeling.get_mk]
        rcases u with _ | ⟨y, b⟩
        · simp
        · cases b
          · simp only [twoLayerFun, ne_eq, reduceCtorEq, not_false_eq_true, exists_true_left,
              Option.some.injEq, Prod.mk.injEq, and_true]
            exact two_mul_eq_iff_even hm heven hc y
          · simp only [twoLayerFun, ne_eq, reduceCtorEq, not_false_eq_true, exists_true_left,
              Option.some.injEq, Prod.mk.injEq, and_false, or_self, iff_false]
            intro heq
            have hp1 := val_two_mul_add_odd_mod_two heven hs1 y
            rw [heq] at hp1
            omega
      rw [hset, Set.ncard_pair hne]
    · have hc1 : c.val % 2 = 1 := by omega
      have hcs_even := val_sub_odd_mod_two heven hs1 hc1
      let r : ZMod m := (((c - (s1 : ZMod m)).val / 2 : ℕ) : ZMod m)
      have hne : (some (r, true) : Option (ZMod m × Bool)) ≠ some (r + h, true) := by
        intro heq
        have hr : r = r + h := congrArg Prod.fst (Option.some.inj heq)
        exact hh0 (by linear_combination -hr)
      have hset : ((twoLayerLab m s1).labelGraph c).neighborSet none
          = {some (r, true), some (r + h, true)} := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
          Set.mem_insert_iff, Set.mem_singleton_iff, twoLayerLab, EdgeLabeling.get_mk]
        rcases u with _ | ⟨y, b⟩
        · simp
        · cases b
          · simp only [twoLayerFun, ne_eq, reduceCtorEq, not_false_eq_true, exists_true_left,
              Option.some.injEq, Prod.mk.injEq, and_false, or_self, iff_false]
            intro heq
            have hp0 := val_two_mul_mod_two heven y
            rw [heq] at hp0
            omega
          · simp only [twoLayerFun, ne_eq, reduceCtorEq, not_false_eq_true, exists_true_left,
              Option.some.injEq, Prod.mk.injEq, and_true]
            have hiff : 2 * y + (s1 : ZMod m) = c ↔ 2 * y = c - (s1 : ZMod m) := eq_sub_iff_add_eq.symm
            rw [hiff]
            exact two_mul_eq_iff_even hm heven hcs_even y
      rw [hset, Set.ncard_pair hne]
  · cases b
    · -- Layer 0 vertex `some (x, false)`
      by_cases hcx : c = 2 * x
      · have hne : (some (c - x, true) : Option (ZMod m × Bool)) ≠ none := Option.some_ne_none _
        have hset : ((twoLayerLab m s1).labelGraph c).neighborSet (some (x, false))
            = {some (c - x, true), none} := by
          ext u
          simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
            Set.mem_insert_iff, Set.mem_singleton_iff, twoLayerLab, EdgeLabeling.get_mk]
          rcases u with _ | ⟨y, b⟩
          · simp [twoLayerFun, hcx]
          · cases b
            · simp only [twoLayerFun, ne_eq, Option.some.injEq, Prod.mk.injEq, and_true,
                and_false, reduceCtorEq, or_self, iff_false, not_exists]
              intro hxy hsum
              apply hxy
              have : x + y = x + x := by rw [hsum, hcx, two_mul]
              exact (add_left_cancel this).symm
            · simp only [twoLayerFun, ne_eq, Option.some.injEq, Prod.mk.injEq, and_false,
                not_false_eq_true, exists_true_left, and_true, reduceCtorEq, or_false]
              exact ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
        rw [hset, Set.ncard_pair hne]
      · have hne_x : x ≠ c - x := by
          intro h
          apply hcx
          have : x + x = c := by calc x + x = x + (c - x) := by nth_rw 2 [h]
            _ = c := add_sub_cancel x c
          rw [two_mul, this]
        have hne : (some (c - x, true) : Option (ZMod m × Bool)) ≠ some (c - x, false) := by
          simp
        have hset : ((twoLayerLab m s1).labelGraph c).neighborSet (some (x, false))
            = {some (c - x, true), some (c - x, false)} := by
          ext u
          simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
            Set.mem_insert_iff, Set.mem_singleton_iff, twoLayerLab, EdgeLabeling.get_mk]
          rcases u with _ | ⟨y, b⟩
          · simp only [twoLayerFun, ne_eq, reduceCtorEq, not_false_eq_true, exists_true_left,
              or_self, iff_false]
            exact fun h => hcx h.symm
          · cases b
            · simp only [twoLayerFun, ne_eq, Option.some.injEq, Prod.mk.injEq, and_true,
                Bool.false_eq_true, and_false, false_or]
              exact ⟨fun ⟨_, h⟩ => eq_sub_of_add_eq' h, fun h => ⟨by rw [h]; exact hne_x, by rw [h, add_sub_cancel]⟩⟩
            · simp only [twoLayerFun, ne_eq, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true,
                Bool.true_eq_false, and_false, not_false_eq_true, exists_true_left, and_true, or_false]
              exact ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
        rw [hset, Set.ncard_pair hne]
    · -- Layer 1 vertex `some (x, true)`
      by_cases hcx : c = 2 * x + (s1 : ZMod m)
      · have hne : (some (c - x, false) : Option (ZMod m × Bool)) ≠ none := Option.some_ne_none _
        have hset : ((twoLayerLab m s1).labelGraph c).neighborSet (some (x, true))
            = {some (c - x, false), none} := by
          ext u
          simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
            Set.mem_insert_iff, Set.mem_singleton_iff, twoLayerLab, EdgeLabeling.get_mk]
          rcases u with _ | ⟨y, b⟩
          · simp [twoLayerFun, hcx]
          · cases b
            · simp only [twoLayerFun, ne_eq, Option.some.injEq, Prod.mk.injEq, Bool.true_eq_false,
                and_false, not_false_eq_true, exists_true_left, and_true, reduceCtorEq, or_false]
              exact ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
            · simp only [twoLayerFun, ne_eq, Option.some.injEq, Prod.mk.injEq, and_true,
                Bool.true_eq_false, and_false, reduceCtorEq, or_self, iff_false, not_exists]
              intro hxy hsum
              apply hxy
              have : x + y = x + x := by linear_combination hsum + hcx
              exact (add_left_cancel this).symm
        rw [hset, Set.ncard_pair hne]
      · have hne_x : x ≠ c - x - (s1 : ZMod m) := by
          intro h
          apply hcx
          linear_combination -h
        have hne : (some (c - x, false) : Option (ZMod m × Bool))
            ≠ some (c - x - (s1 : ZMod m), true) := by simp
        have hset : ((twoLayerLab m s1).labelGraph c).neighborSet (some (x, true))
            = {some (c - x, false), some (c - x - (s1 : ZMod m), true)} := by
          ext u
          simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
            Set.mem_insert_iff, Set.mem_singleton_iff, twoLayerLab, EdgeLabeling.get_mk]
          rcases u with _ | ⟨y, b⟩
          · simp only [twoLayerFun, ne_eq, reduceCtorEq, not_false_eq_true, exists_true_left,
              or_self, iff_false]
            exact fun h => hcx h.symm
          · cases b
            · simp only [twoLayerFun, ne_eq, Option.some.injEq, Prod.mk.injEq, Bool.true_eq_false,
                Bool.false_eq_true, and_false, not_false_eq_true, exists_true_left, and_true, or_false]
              exact ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
            · simp only [twoLayerFun, ne_eq, Option.some.injEq, Prod.mk.injEq, and_true,
                Bool.true_eq_false, and_false, false_or]
              constructor
              · rintro ⟨_, hsum⟩; linear_combination hsum
              · intro hy; exact ⟨by rw [hy]; exact hne_x, by linear_combination hy⟩
        rw [hset, Set.ncard_pair hne]

end TwoLayerColoring

section DiscreteFourier

/-- Additive character `e_m(t) = exp(2πi · val(t) / m)` on `ZMod m`. -/
noncomputable def eZ (m : ℕ) (t : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (m : ℂ))

lemma eZ_zero (m : ℕ) : eZ m 0 = 1 := by
  simp [eZ]

lemma eZ_add {m : ℕ} [NeZero m] (x y : ZMod m) :
    eZ m (x + y) = eZ m x * eZ m y := by
  unfold eZ
  rw [← Complex.exp_add]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [ZMod.val_add]
  have hdiv : (x.val + y.val) % m + m * ((x.val + y.val) / m) = x.val + y.val :=
    Nat.mod_add_div (x.val + y.val) m
  have hcast : (((x.val + y.val) % m : ℕ) : ℂ)
      = (x.val : ℂ) + (y.val : ℂ) - (m : ℂ) * (((x.val + y.val) / m : ℕ) : ℂ) := by
    have h1 : (((x.val + y.val) % m : ℕ) : ℂ) + (m : ℂ) * (((x.val + y.val) / m : ℕ) : ℂ)
        = (x.val : ℂ) + (y.val : ℂ) := by exact_mod_cast hdiv
    linear_combination h1
  rw [hcast]
  have harg : 2 * ↑Real.pi * Complex.I * (↑x.val + ↑y.val - ↑m * ↑((x.val + y.val) / m)) / ↑m
      = 2 * ↑Real.pi * Complex.I * ↑x.val / ↑m + 2 * ↑Real.pi * Complex.I * ↑y.val / ↑m
        - (((x.val + y.val) / m : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hm0]
  rw [harg, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]

lemma eZ_mul_neg {m : ℕ} [NeZero m] (x : ZMod m) : eZ m x * eZ m (-x) = 1 := by
  rw [← eZ_add, add_neg_cancel, eZ_zero]

lemma eZ_normSq {m : ℕ} (x : ZMod m) : Complex.normSq (eZ m x) = 1 := by
  unfold eZ
  have harg : 2 * ↑Real.pi * Complex.I * (x.val : ℂ) / (m : ℂ)
      = ((2 * Real.pi * (x.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

lemma eZ_unit {m : ℕ} (x : ZMod m) : (eZ m x).re ^ 2 + (eZ m x).im ^ 2 = 1 := by
  have := eZ_normSq x
  rw [Complex.normSq_apply] at this
  nlinarith

lemma star_eZ {m : ℕ} [NeZero m] (x : ZMod m) : star (eZ m x) = eZ m (-x) := by
  have h1 : eZ m x * star (eZ m x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, eZ_normSq, Complex.ofReal_one]
  have h2 := eZ_mul_neg x
  have hne : eZ m x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma eZ_eq_one_iff {m : ℕ} [NeZero m] (x : ZMod m) : eZ m x = 1 ↔ x = 0 := by
  constructor
  · intro h
    set θ : ℝ := 2 * Real.pi * (x.val : ℝ) / (m : ℝ)
    have hre : Real.cos θ = 1 := by
      have harg : eZ m x = Complex.exp ((θ : ℂ) * Complex.I) := by
        unfold eZ
        congr 1
        dsimp only [θ]; push_cast; ring
      rw [harg, Complex.exp_mul_I] at h
      have h1 := congrArg Complex.re h
      simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_im] using h1
    have hval0 : x.val = 0 := by
      by_contra hne
      have hxpos : (0 : ℝ) < (x.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
      have hlt_m : (x.val : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt x)
      have hθ0 : 0 < θ := by
        dsimp only [θ]; positivity
      have hθ2pi : θ < 2 * Real.pi := by
        dsimp only [θ]
        rw [div_lt_iff₀ hmpos]
        have hpi := Real.pi_pos
        nlinarith
      by_cases hle : θ ≤ Real.pi
      · have hlt : Real.cos θ < Real.cos 0 :=
          Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
            ⟨le_of_lt hθ0, hle⟩ hθ0
        rw [Real.cos_zero] at hlt; linarith
      · have hgt : Real.pi < θ := not_le.mp hle
        have hlt : Real.cos (2 * Real.pi - θ) < Real.cos 0 :=
          Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
            ⟨by linarith, by linarith⟩ (by linarith)
        rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt; linarith
    rw [← ZMod.natCast_zmod_val x, hval0, Nat.cast_zero]
  · rintro rfl; exact eZ_zero m

/-- Character orthogonality on `ZMod m`. -/
lemma sum_eZ {m : ℕ} [NeZero m] (r : ZMod m) :
    ∑ x : ZMod m, eZ m (r * x) = if r = 0 then (m : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr
    simp [eZ_zero, ZMod.card]
  · rw [ite_eq_right hr]
    have hshift : eZ m r * (∑ x : ZMod m, eZ m (r * x)) = ∑ x : ZMod m, eZ m (r * x) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod m, eZ m r * eZ m (r * x)
          = ∑ x : ZMod m, eZ m (r * (x + 1)) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [← eZ_add, mul_add, mul_one, add_comm]
        _ = ∑ x : ZMod m, eZ m (r * x) := by
            exact Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) (fun y => eZ m (r * y))
    have hne : eZ m r - 1 ≠ 0 := sub_ne_zero.mpr (mt (eZ_eq_one_iff r).mp hr)
    have hmul : (eZ m r - 1) * (∑ x : ZMod m, eZ m (r * x)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Discrete Fourier transform of a real-valued function on `ZMod m`. -/
noncomputable def dft {m : ℕ} [NeZero m] (φ : ZMod m → ℝ) (r : ZMod m) : ℂ :=
  ∑ x : ZMod m, (φ x : ℂ) * eZ m (-(r * x))

lemma dft_zero {m : ℕ} [NeZero m] (φ : ZMod m → ℝ) :
    dft φ 0 = ((∑ x : ZMod m, φ x : ℝ) : ℂ) := by
  simp [dft, eZ_zero]

lemma dft_const {m : ℕ} [NeZero m] (c : ℝ) (r : ZMod m) (hr : r ≠ 0) :
    dft (fun _ => c) r = 0 := by
  unfold dft
  rw [← Finset.mul_sum]
  have hsum : ∑ x : ZMod m, eZ m (-(r * x)) = 0 := by
    have : ∑ x : ZMod m, eZ m (-(r * x)) = ∑ x : ZMod m, eZ m ((-r) * x) := by
      apply Finset.sum_congr rfl; intro x _; rw [neg_mul]
    rw [this, sum_eZ, ite_eq_right (neg_ne_zero.mpr hr)]
  rw [hsum, mul_zero]

lemma dft_add {m : ℕ} [NeZero m] (φ ψ : ZMod m → ℝ) (r : ZMod m) :
    dft (fun x => φ x + ψ x) r = dft φ r + dft ψ r := by
  simp only [dft, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

lemma dft_smul {m : ℕ} [NeZero m] (c : ℝ) (φ : ZMod m → ℝ) (r : ZMod m) :
    dft (fun x => c * φ x) r = (c : ℂ) * dft φ r := by
  simp only [dft, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]

lemma dft_shift_sub {m : ℕ} [NeZero m] (φ : ZMod m → ℝ) (t r : ZMod m) :
    dft (fun x => φ (x - t)) r = star (eZ m (r * t)) * dft φ r := by
  rw [star_eZ]
  unfold dft
  rw [Finset.mul_sum]
  calc ∑ x : ZMod m, (φ (x - t) : ℂ) * eZ m (-(r * x))
      = ∑ y : ZMod m, (φ y : ℂ) * eZ m (-(r * (y + t))) := by
        exact (Equiv.sum_comp (Equiv.addRight t) (fun x => (φ (x - t) : ℂ) * eZ m (-(r * x)))).symm.trans
          (Finset.sum_congr rfl (fun y _ => by simp))
    _ = ∑ y : ZMod m, eZ m (-(r * t)) * ((φ y : ℂ) * eZ m (-(r * y))) := by
        apply Finset.sum_congr rfl
        intro y _
        have : -(r * (y + t)) = -(r * t) + -(r * y) := by ring
        rw [this, eZ_add]; ring

lemma dft_shift_add {m : ℕ} [NeZero m] (φ : ZMod m → ℝ) (t r : ZMod m) :
    dft (fun x => φ (x + t)) r = eZ m (r * t) * dft φ r := by
  have h := dft_shift_sub φ (-t) r
  have h1 : (fun x => φ (x - -t)) = (fun x => φ (x + t)) := by ext x; rw [sub_neg_eq_add]
  rw [h1, mul_neg, star_eZ, neg_neg] at h
  exact h

lemma dft_conv {m : ℕ} [NeZero m] (φ ψ : ZMod m → ℝ) (r : ZMod m) :
    dft (fun c => ∑ x : ZMod m, φ x * ψ (c - x)) r = dft φ r * dft ψ r := by
  unfold dft
  calc ∑ c : ZMod m, ((∑ x : ZMod m, φ x * ψ (c - x) : ℝ) : ℂ) * eZ m (-(r * c))
      = ∑ c : ZMod m, ∑ x : ZMod m, (φ x : ℂ) * (ψ (c - x) : ℂ) * eZ m (-(r * c)) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Complex.ofReal_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _; rw [Complex.ofReal_mul]
    _ = ∑ x : ZMod m, ∑ c : ZMod m, (φ x : ℂ) * (ψ (c - x) : ℂ) * eZ m (-(r * c)) :=
        Finset.sum_comm
    _ = ∑ x : ZMod m, ((φ x : ℂ) * eZ m (-(r * x))) *
          (∑ y : ZMod m, (ψ y : ℂ) * eZ m (-(r * y))) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        calc ∑ c : ZMod m, (φ x : ℂ) * (ψ (c - x) : ℂ) * eZ m (-(r * c))
            = ∑ y : ZMod m, (φ x : ℂ) * (ψ y : ℂ) * eZ m (-(r * (y + x))) := by
              exact (Equiv.sum_comp (Equiv.addRight x)
                (fun c => (φ x : ℂ) * (ψ (c - x) : ℂ) * eZ m (-(r * c)))).symm.trans
                (Finset.sum_congr rfl (fun y _ => by simp))
          _ = ∑ y : ZMod m, (φ x : ℂ) * eZ m (-(r * x)) * ((ψ y : ℂ) * eZ m (-(r * y))) := by
              apply Finset.sum_congr rfl
              intro y _
              have : -(r * (y + x)) = -(r * x) + -(r * y) := by ring
              rw [this, eZ_add]; ring
    _ = (∑ x : ZMod m, (φ x : ℂ) * eZ m (-(r * x))) *
          (∑ y : ZMod m, (ψ y : ℂ) * eZ m (-(r * y))) := (Finset.sum_mul _ _ _).symm

/-- Weighted Parseval identity on `ZMod m`:
`∑ r, Re(e_m(r * t)) * |dft φ r|² = m * ∑ y, φ(y + t) * φ(y)`. -/
lemma weighted_parseval_re {m : ℕ} [NeZero m] (φ : ZMod m → ℝ) (t : ZMod m) :
    ∑ r : ZMod m, (eZ m (r * t)).re * Complex.normSq (dft φ r)
      = (m : ℝ) * ∑ y : ZMod m, φ (y + t) * φ y := by
  have hC : ∑ r : ZMod m, eZ m (r * t) * (Complex.normSq (dft φ r) : ℂ)
      = ((m : ℝ) * ∑ y : ZMod m, φ (y + t) * φ y : ℂ) := by
    have hnorm : ∀ r : ZMod m, (Complex.normSq (dft φ r) : ℂ) = dft φ r * star (dft φ r) := by
      intro r; rw [Complex.star_def, Complex.mul_conj]
    have hconj : ∀ r : ZMod m, star (dft φ r) = ∑ y : ZMod m, (φ y : ℂ) * eZ m (r * y) := by
      intro r
      simp only [dft, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Complex.star_def, star_eZ, neg_neg]
    calc ∑ r : ZMod m, eZ m (r * t) * (Complex.normSq (dft φ r) : ℂ)
        = ∑ r : ZMod m, eZ m (r * t) *
            ((∑ x : ZMod m, (φ x : ℂ) * eZ m (-(r * x))) *
             (∑ y : ZMod m, (φ y : ℂ) * eZ m (r * y))) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [hnorm, hconj, dft]
      _ = ∑ r : ZMod m, ∑ x : ZMod m, ∑ y : ZMod m,
            (φ x : ℂ) * (φ y : ℂ) * eZ m (r * (t - x + y)) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          have : r * (t - x + y) = r * t + (-(r * x) + r * y) := by ring
          rw [this, eZ_add, eZ_add]; ring
      _ = ∑ x : ZMod m, ∑ y : ZMod m, (φ x : ℂ) * (φ y : ℂ) *
            (∑ r : ZMod m, eZ m ((t - x + y) * r)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          rw [mul_comm (t - x + y) r]
      _ = ∑ x : ZMod m, ∑ y : ZMod m,
            (if x = y + t then (φ x : ℂ) * (φ y : ℂ) * (m : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          rw [sum_eZ]
          have hiff : t - x + y = 0 ↔ x = y + t := by
            constructor <;> intro h <;> linear_combination -h
          by_cases hx : x = y + t
          · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
          · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx, mul_zero]
      _ = ∑ y : ZMod m, (φ (y + t) : ℂ) * (φ y : ℂ) * (m : ℂ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          simp
      _ = ((m : ℝ) * ∑ y : ZMod m, φ (y + t) * φ y : ℂ) := by
          rw [Complex.ofReal_natCast, Complex.ofReal_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          rw [Complex.ofReal_mul]; ring
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hre
  exact hre

/-- Standard Parseval identity on `ZMod m` (`t = 0` specialisation). -/
lemma parseval {m : ℕ} [NeZero m] (φ : ZMod m → ℝ) :
    ∑ r : ZMod m, Complex.normSq (dft φ r) = (m : ℝ) * ∑ y : ZMod m, (φ y) ^ 2 := by
  have h := weighted_parseval_re φ 0
  simp only [mul_zero, eZ_zero, Complex.one_re, one_mul, add_zero] at h
  simpa [sq] using h

end DiscreteFourier

section FourierObstruction

/-- Exact combinatorial convolution identity and antipodal-pair $L^2$ bound for any rainbow
$K_q$ in `twoLayerLab m s1` (`m = q.choose 2` even, `s1` odd). -/
theorem twoLayer_conv_and_antipodal {q m s1 : ℕ} [NeZero m] (hq : 4 ≤ q) (hm : m = q.choose 2)
    (heven : Even m) (hs1 : Odd s1)
    (f : (⊤ : SimpleGraph (Fin q)).Copy ⊤)
    (hf : IsRainbow f.toHom (twoLayerLab m s1)) :
    ∃ (A B : Finset (ZMod m)) (ε : ℕ) (D : ZMod m → ℝ),
      (ε = 0 ∨ ε = 1) ∧ A.card + B.card + ε = q ∧
      (∑ c : ZMod m, D c = ((q - ε : ℕ) : ℝ)) ∧
      (∑ c : ZMod m, (D c) ^ 2 ≤ ((q - ε : ℕ) : ℝ) + 4 * (1 - (ε : ℝ))) ∧
      (∀ c : ZMod m,
        let indA : ZMod m → ℝ := fun x => if x ∈ A then 1 else 0
        let indB : ZMod m → ℝ := fun x => if x ∈ B then 1 else 0
        (∑ x : ZMod m, indA x * indA (c - x))
        + 2 * (∑ x : ZMod m, indA x * indB (c - x))
        + (∑ x : ZMod m, indB x * indB (c - (s1 : ZMod m) - x))
        = 2 + (1 - 2 * (ε : ℝ)) * D c) := by
  classical
  have hm_ge : 6 ≤ m := by
    have : m = q * (q - 1) / 2 := hm.trans (Nat.choose_two_right q)
    have : 4 * 3 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
    omega
  let Sset : Finset (Option (ZMod m × Bool)) := Finset.univ.image f
  have hf_inj : Function.Injective (⇑f) := f.injective'
  have hScard : Sset.card = q := by
    dsimp only [Sset]
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have mem_S_iff : ∀ v, v ∈ Sset ↔ ∃ i : Fin q, f i = v := by
    intro v; simp [Sset]
  let A : Finset (ZMod m) := Finset.univ.filter (fun x => some (x, false) ∈ Sset)
  let B : Finset (ZMod m) := Finset.univ.filter (fun x => some (x, true) ∈ Sset)
  let ε : ℕ := if none ∈ Sset then 1 else 0
  have hε : ε = 0 ∨ ε = 1 := by dsimp only [ε]; split_ifs <;> simp
  have habε : A.card + B.card + ε = q := by
    have hpart : Sset = A.image (fun x => some (x, false)) ∪ B.image (fun x => some (x, true))
        ∪ (if none ∈ Sset then {none} else ∅) := by
      ext v
      rcases v with _ | ⟨x, b⟩
      · by_cases hn : none ∈ Sset <;> simp [hn]
      · cases b <;> by_cases hn : none ∈ Sset <;> simp [A, B, hn]
    have hd1 : Disjoint (A.image (fun x => some (x, false))) (B.image (fun x => some (x, true))) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨y, _, h⟩ := Finset.mem_image.mp hv2
      simp at h
    have hd2 : Disjoint (A.image (fun x => some (x, false)) ∪ B.image (fun x => some (x, true)))
        (if none ∈ Sset then {none} else ∅) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      by_cases hn : none ∈ Sset
      · rw [ite_eq_left hn, Finset.mem_singleton] at hv2
        subst hv2
        rcases Finset.mem_union.mp hv1 with h1 | h2
        · obtain ⟨x, _, h⟩ := Finset.mem_image.mp h1; simp at h
        · obtain ⟨x, _, h⟩ := Finset.mem_image.mp h2; simp at h
      · rw [ite_eq_right hn] at hv2; exact absurd hv2 (Finset.notMem_empty _)
    have hc := congrArg Finset.card hpart
    rw [hScard, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
    have hAinj : Function.Injective (fun x : ZMod m => (some (x, false) : Option (ZMod m × Bool))) :=
      fun _ _ h => congrArg Prod.fst (Option.some.inj h)
    have hBinj : Function.Injective (fun x : ZMod m => (some (x, true) : Option (ZMod m × Bool))) :=
      fun _ _ h => congrArg Prod.fst (Option.some.inj h)
    rw [Finset.card_image_of_injective _ hAinj, Finset.card_image_of_injective _ hBinj] at hc
    have hεcard : (if none ∈ Sset then ({none} : Finset (Option (ZMod m × Bool))) else ∅).card = ε := by
      dsimp only [ε]; split_ifs <;> simp
    rw [hεcard] at hc
    exact hc.symm
  -- Bijectivity of edge colours: every colour c ∈ ZMod m occurs on a unique unordered edge of Sset
  let edgeCol : (⊤ : SimpleGraph (Fin q)).edgeSet → ZMod m :=
    EdgeLabeling.pullback (twoLayerLab m s1) f.toHom
  have hedgeBij : Function.Bijective edgeCol := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf, ?_⟩
    have hcard_e : Fintype.card ↑(⊤ : SimpleGraph (Fin q)).edgeSet
        = ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard := by
      rw [Set.ncard_def, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast, Set.toFinset_card]
    rw [hcard_e, top_fin_edgeSet_ncard, ZMod.card, hm]
  have hf_iff := (isRainbow_top_iff (twoLayerLab m s1) f).mp hf
  -- Exactly 2 ordered pairs in Sset.offDiag have colour c
  have hoffDiag_count : ∀ c : ZMod m,
      ((Sset.offDiag).filter (fun p => twoLayerFun m s1 p.1 p.2 = c)).card = 2 := by
    intro c
    obtain ⟨⟨e, he⟩, hec⟩ := hedgeBij.2 c
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij : i ≠ j := he
      have hne_f : f i ≠ f j := hf_inj.ne hij
      have hcol_ij : twoLayerFun m s1 (f i) (f j) = c := hec
      have hcol_ji : twoLayerFun m s1 (f j) (f i) = c :=
        (twoLayerFun_comm m s1 (f j) (f i)).trans hcol_ij
      have hset_eq : (Sset.offDiag).filter (fun p => twoLayerFun m s1 p.1 p.2 = c)
          = {(f i, f j), (f j, f i)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, hv, huv⟩, hcol⟩
          obtain ⟨a, rfl⟩ := (mem_S_iff u).mp hu
          obtain ⟨b, rfl⟩ := (mem_S_iff v).mp hv
          have hab : a ≠ b := fun h => huv (congrArg f h)
          have hsym := hf_iff a b i j hab hij (hcol.trans hcol_ij.symm)
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨(mem_S_iff _).mpr ⟨i, rfl⟩, (mem_S_iff _).mpr ⟨j, rfl⟩, hne_f⟩, hcol_ij⟩
          · exact ⟨⟨(mem_S_iff _).mpr ⟨j, rfl⟩, (mem_S_iff _).mpr ⟨i, rfl⟩, hne_f.symm⟩, hcol_ji⟩
      rw [hset_eq, Finset.card_pair (fun h => hne_f (congrArg Prod.fst h))]
  -- Indicator functions and diagonal counts
  let indA : ZMod m → ℝ := fun x => if x ∈ A then 1 else 0
  let indB : ZMod m → ℝ := fun x => if x ∈ B then 1 else 0
  let diagA : ZMod m → ℝ := fun c => ∑ x : ZMod m, if 2 * x = c then indA x else 0
  let diagB : ZMod m → ℝ := fun c => ∑ y : ZMod m, if 2 * y + (s1 : ZMod m) = c then indB y else 0
  let D : ZMod m → ℝ := fun c => diagA c + diagB c
  let σ : ℝ := 1 - 2 * (ε : ℝ)
  have hσ2 : σ ^ 2 = 1 := by
    rcases hε with h | h <;> norm_num [σ, h]
  have hsumA : ∑ x : ZMod m, indA x = (A.card : ℝ) := by simp [indA]
  have hsumB : ∑ x : ZMod m, indB x = (B.card : ℝ) := by simp [indB]
  have hsumD : ∑ c : ZMod m, D c = ((q - ε : ℕ) : ℝ) := by
    have hDA : ∑ c : ZMod m, diagA c = (A.card : ℝ) := by
      simp only [diagA]; rw [Finset.sum_comm]; simp [hsumA]
    have hDB : ∑ c : ZMod m, diagB c = (B.card : ℝ) := by
      simp only [diagB]; rw [Finset.sum_comm]; simp [hsumB]
    have h1 : ∑ c : ZMod m, D c = (A.card : ℝ) + (B.card : ℝ) := by
      simp only [D, Finset.sum_add_distrib, hDA, hDB]
    rw [h1]
    have : A.card + B.card = q - ε := by omega
    exact_mod_cast this
  -- Exact pointwise convolution identity for every c ∈ ZMod m
  have hconv : ∀ c : ZMod m,
      (∑ x : ZMod m, indA x * indA (c - x))
      + 2 * (∑ x : ZMod m, indA x * indB (c - x))
      + (∑ x : ZMod m, indB x * indB (c - (s1 : ZMod m) - x))
      = 2 + σ * D c := by
    intro c
    let indS : Option (ZMod m × Bool) → ℝ := fun u => if u ∈ Sset then 1 else 0
    have htot : (∑ u : Option (ZMod m × Bool), ∑ v : Option (ZMod m × Bool),
        if u ≠ v ∧ twoLayerFun m s1 u v = c then indS u * indS v else 0) = 2 := by
      have hcard := hoffDiag_count c
      have hfilt : (Sset.offDiag).filter (fun p => twoLayerFun m s1 p.1 p.2 = c)
          = Finset.univ.filter (fun p : Option (ZMod m × Bool) × Option (ZMod m × Bool) =>
              p ∈ Sset.offDiag ∧ twoLayerFun m s1 p.1 p.2 = c) := by
        ext p; simp
      have hsum_prod : (∑ p : Option (ZMod m × Bool) × Option (ZMod m × Bool),
          if p.1 ≠ p.2 ∧ twoLayerFun m s1 p.1 p.2 = c then indS p.1 * indS p.2 else 0)
          = (((Sset.offDiag).filter (fun p => twoLayerFun m s1 p.1 p.2 = c)).card : ℝ) := by
        rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
        apply Finset.sum_congr rfl
        rintro ⟨u, v⟩ _
        by_cases h : (u, v) ∈ Sset.offDiag ∧ twoLayerFun m s1 u v = c
        · rw [ite_eq_left h]
          simp only [Finset.mem_offDiag] at h
          rw [ite_eq_left ⟨h.1.2.2, h.2⟩]
          simp [indS, h.1.1, h.1.2.1]
        · rw [ite_eq_right h]
          by_cases hcond : u ≠ v ∧ twoLayerFun m s1 u v = c
          · rw [ite_eq_left hcond]
            by_cases hu : u ∈ Sset
            · have hv : v ∉ Sset := fun hv => h ⟨Finset.mem_offDiag.mpr ⟨hu, hv, hcond.1⟩, hcond.2⟩
              simp [indS, hu, hv]
            · simp [indS, hu]
          · rw [ite_eq_right hcond]
      rw [← Fintype.sum_prod_type', hsum_prod, hcard]
      norm_num
    have hsplit : ∀ g : Option (ZMod m × Bool) → ℝ,
        ∑ u : Option (ZMod m × Bool), g u
          = g none + (∑ x : ZMod m, g (some (x, false))) + (∑ x : ZMod m, g (some (x, true))) := by
      intro g
      rw [Fintype.sum_option, Fintype.sum_prod_type_right, Fintype.sum_bool]
      linarith
    have hA_eq : ∀ x : ZMod m, indS (some (x, false)) = indA x := fun x => by simp [indS, indA, A]
    have hB_eq : ∀ x : ZMod m, indS (some (x, true)) = indB x := fun x => by simp [indS, indB, B]
    have hN_eq : indS none = (ε : ℝ) := by dsimp only [indS, ε]; split_ifs <;> simp
    have hAA : (∑ x : ZMod m, ∑ y : ZMod m,
        if (some (x, false) : Option (ZMod m × Bool)) ≠ some (y, false) ∧ x + y = c
        then indA x * indA y else 0)
        = (∑ x : ZMod m, indA x * indA (c - x)) - diagA c := by
      have h1 : ∀ x : ZMod m, (∑ y : ZMod m, if x + y = c then indA x * indA y else 0)
          = indA x * indA (c - x) := by
        intro x
        have : ∀ y : ZMod m, (x + y = c) ↔ (y = c - x) := fun y =>
          ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
        simp_rw [this]; simp
      have h2 : ∀ x : ZMod m, (∑ y : ZMod m, if x = y ∧ x + y = c then indA x * indA y else 0)
          = if 2 * x = c then indA x else 0 := by
        intro x
        have hstep : (∑ y : ZMod m, if x = y ∧ x + y = c then indA x * indA y else 0)
            = if x + x = c then indA x * indA x else 0 := by
          have : ∀ y : ZMod m, (if x = y ∧ x + y = c then indA x * indA y else 0)
              = if y = x then (if x + x = c then indA x * indA x else 0) else 0 := by
            intro y
            by_cases hy : y = x
            · subst hy; simp
            · have hxy : ¬ (x = y) := fun h => hy h.symm
              simp [hy, hxy]
          simp_rw [this]; simp
        rw [hstep, ← two_mul]
        have hsq : indA x * indA x = indA x := by dsimp only [indA]; split_ifs <;> norm_num
        rw [hsq]
      have hdiff : ∀ x y : ZMod m,
          (if (some (x, false) : Option (ZMod m × Bool)) ≠ some (y, false) ∧ x + y = c
            then indA x * indA y else 0)
          = (if x + y = c then indA x * indA y else 0)
            - (if x = y ∧ x + y = c then indA x * indA y else 0) := by
        intro x y; by_cases hxy : x = y <;> by_cases hs : x + y = c <;> simp [hxy, hs]
      simp_rw [hdiff, Finset.sum_sub_distrib, h1, h2]; rfl
    have hBB : (∑ x : ZMod m, ∑ y : ZMod m,
        if (some (x, true) : Option (ZMod m × Bool)) ≠ some (y, true) ∧ x + y + (s1 : ZMod m) = c
        then indB x * indB y else 0)
        = (∑ x : ZMod m, indB x * indB (c - (s1 : ZMod m) - x)) - diagB c := by
      have h1 : ∀ x : ZMod m, (∑ y : ZMod m, if x + y + (s1 : ZMod m) = c then indB x * indB y else 0)
          = indB x * indB (c - (s1 : ZMod m) - x) := by
        intro x
        have : ∀ y : ZMod m, (x + y + (s1 : ZMod m) = c) ↔ (y = c - (s1 : ZMod m) - x) := fun y =>
          ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
        simp_rw [this]; simp
      have h2 : ∀ x : ZMod m, (∑ y : ZMod m, if x = y ∧ x + y + (s1 : ZMod m) = c then indB x * indB y else 0)
          = if 2 * x + (s1 : ZMod m) = c then indB x else 0 := by
        intro x
        have hstep : (∑ y : ZMod m, if x = y ∧ x + y + (s1 : ZMod m) = c then indB x * indB y else 0)
            = if x + x + (s1 : ZMod m) = c then indB x * indB x else 0 := by
          have : ∀ y : ZMod m, (if x = y ∧ x + y + (s1 : ZMod m) = c then indB x * indB y else 0)
              = if y = x then (if x + x + (s1 : ZMod m) = c then indB x * indB x else 0) else 0 := by
            intro y
            by_cases hy : y = x
            · subst hy; simp
            · have hxy : ¬ (x = y) := fun h => hy h.symm
              simp [hy, hxy]
          simp_rw [this]; simp
        rw [hstep, ← two_mul]
        have hsq : indB x * indB x = indB x := by dsimp only [indB]; split_ifs <;> norm_num
        rw [hsq]
      have hdiff : ∀ x y : ZMod m,
          (if (some (x, true) : Option (ZMod m × Bool)) ≠ some (y, true) ∧ x + y + (s1 : ZMod m) = c
            then indB x * indB y else 0)
          = (if x + y + (s1 : ZMod m) = c then indB x * indB y else 0)
            - (if x = y ∧ x + y + (s1 : ZMod m) = c then indB x * indB y else 0) := by
        intro x y; by_cases hxy : x = y <;> by_cases hs : x + y + (s1 : ZMod m) = c <;> simp [hxy, hs]
      simp_rw [hdiff, Finset.sum_sub_distrib, h1, h2]; rfl
    have hAB : (∑ x : ZMod m, ∑ y : ZMod m,
        if (some (x, false) : Option (ZMod m × Bool)) ≠ some (y, true) ∧ x + y = c
        then indA x * indB y else 0)
        = ∑ x : ZMod m, indA x * indB (c - x) := by
      apply Finset.sum_congr rfl
      intro x _
      have : ∀ y : ZMod m,
          ((some (x, false) : Option (ZMod m × Bool)) ≠ some (y, true) ∧ x + y = c) ↔ y = c - x := by
        intro y
        constructor
        · rintro ⟨_, h⟩; exact eq_sub_of_add_eq' h
        · intro h; exact ⟨by simp, by rw [h, add_sub_cancel]⟩
      simp_rw [this]; simp
    have hBA : (∑ x : ZMod m, ∑ y : ZMod m,
        if (some (x, true) : Option (ZMod m × Bool)) ≠ some (y, false) ∧ x + y = c
        then indB x * indA y else 0)
        = ∑ x : ZMod m, indA x * indB (c - x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      have : ∀ x : ZMod m,
          ((some (x, true) : Option (ZMod m × Bool)) ≠ some (y, false) ∧ x + y = c) ↔ x = c - y := by
        intro x
        constructor
        · rintro ⟨_, h⟩; exact eq_sub_of_add_eq h
        · intro h; exact ⟨by simp, by rw [h, sub_add_cancel]⟩
      simp_rw [this]; simp [mul_comm]
    have hNA : (∑ y : ZMod m, if (none : Option (ZMod m × Bool)) ≠ some (y, false) ∧ 2 * y = c
        then (ε : ℝ) * indA y else 0) = (ε : ℝ) * diagA c := by
      simp only [diagA, Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; simp
    have hAN : (∑ x : ZMod m, if (some (x, false) : Option (ZMod m × Bool)) ≠ none ∧ 2 * x = c
        then indA x * (ε : ℝ) else 0) = (ε : ℝ) * diagA c := by
      simp only [diagA, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; simp; split_ifs <;> ring
    have hNB : (∑ y : ZMod m, if (none : Option (ZMod m × Bool)) ≠ some (y, true) ∧ 2 * y + (s1 : ZMod m) = c
        then (ε : ℝ) * indB y else 0) = (ε : ℝ) * diagB c := by
      simp only [diagB, Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; simp
    have hBN : (∑ x : ZMod m, if (some (x, true) : Option (ZMod m × Bool)) ≠ none ∧ 2 * x + (s1 : ZMod m) = c
        then indB x * (ε : ℝ) else 0) = (ε : ℝ) * diagB c := by
      simp only [diagB, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; simp; split_ifs <;> ring
    rw [hsplit] at htot
    simp_rw [hsplit] at htot
    simp only [twoLayerFun, hA_eq, hB_eq, hN_eq, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
      zero_add, Finset.sum_add_distrib] at htot
    rw [hNA, hNB, hAN, hAA, hAB, hBN, hBA, hBB] at htot
    dsimp only [D, σ]
    linarith
  -- Antipodal-pair bound: ∑ c, (D c)^2 ≤ (q - ε) + 4 * (1 - ε)
  have hD_sq_bound : ∑ c : ZMod m, (D c) ^ 2 ≤ ((q - ε : ℕ) : ℝ) + 4 * (1 - (ε : ℝ)) := by
    let h : ZMod m := ((m / 2 : ℕ) : ZMod m)
    have hh0 : h ≠ 0 := half_even_ne_zero (by omega) heven
    have h2h : 2 * h = 0 := two_mul_half_even heven
    have hD_even : ∀ c : ZMod m, c.val % 2 = 0 →
        let r : ZMod m := ((c.val / 2 : ℕ) : ZMod m)
        D c = indA r + indA (r + h) := by
      intro c hc
      dsimp only [D, diagA, diagB]
      have hB0 : (∑ y : ZMod m, if 2 * y + (s1 : ZMod m) = c then indB y else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro y _
        rw [ite_eq_right]
        intro heq
        have hp1 := val_two_mul_add_odd_mod_two heven hs1 y
        rw [heq] at hp1; omega
      rw [hB0, add_zero]
      let r : ZMod m := ((c.val / 2 : ℕ) : ZMod m)
      have hne_rh : r ≠ r + h := fun heq => hh0 (by linear_combination -heq)
      have hiff := two_mul_eq_iff_even (by omega : 2 ≤ m) heven hc
      calc ∑ x : ZMod m, (if 2 * x = c then indA x else 0)
          = ∑ x : ZMod m, (if x ∈ ({r, r + h} : Finset (ZMod m)) then indA x else 0) := by
            apply Finset.sum_congr rfl
            intro x _
            have : (2 * x = c) ↔ (x ∈ ({r, r + h} : Finset (ZMod m))) := by
              rw [Finset.mem_insert, Finset.mem_singleton]; exact hiff x
            simp only [this]
        _ = indA r + indA (r + h) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_pair hne_rh]
    have hD_odd : ∀ c : ZMod m, c.val % 2 = 1 →
        let r : ZMod m := (((c - (s1 : ZMod m)).val / 2 : ℕ) : ZMod m)
        D c = indB r + indB (r + h) := by
      intro c hc
      dsimp only [D, diagA, diagB]
      have hA0 : (∑ x : ZMod m, if 2 * x = c then indA x else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [ite_eq_right]
        intro heq
        have hp0 := val_two_mul_mod_two heven x
        rw [heq] at hp0; omega
      rw [hA0, zero_add]
      have hcs_even := val_sub_odd_mod_two heven hs1 hc
      let r : ZMod m := (((c - (s1 : ZMod m)).val / 2 : ℕ) : ZMod m)
      have hne_rh : r ≠ r + h := fun heq => hh0 (by linear_combination -heq)
      have hiff : ∀ y : ZMod m, 2 * y + (s1 : ZMod m) = c ↔ y = r ∨ y = r + h := fun y => by
        rw [← eq_sub_iff_add_eq]; exact two_mul_eq_iff_even (by omega : 2 ≤ m) heven hcs_even y
      calc ∑ y : ZMod m, (if 2 * y + (s1 : ZMod m) = c then indB y else 0)
          = ∑ y : ZMod m, (if y ∈ ({r, r + h} : Finset (ZMod m)) then indB y else 0) := by
            apply Finset.sum_congr rfl
            intro y _
            have : (2 * y + (s1 : ZMod m) = c) ↔ (y ∈ ({r, r + h} : Finset (ZMod m))) := by
              rw [Finset.mem_insert, Finset.mem_singleton]; exact hiff y
            simp only [this]
        _ = indB r + indB (r + h) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_pair hne_rh]
    have hD_vals : ∀ c : ZMod m, D c = 0 ∨ D c = 1 ∨ D c = 2 := by
      intro c
      by_cases hc : c.val % 2 = 0
      · rw [hD_even c hc]; dsimp only [indA]; split_ifs <;> norm_num
      · rw [hD_odd c (by omega)]; dsimp only [indB]; split_ifs <;> norm_num
    have hD_sq_eq : ∀ c : ZMod m, (D c) ^ 2 = D c + (if D c = 2 then 2 else 0) := by
      intro c; rcases hD_vals c with h | h | h
      · simp [h]
      · simp [h]
      · rw [h]; norm_num
    simp_rw [hD_sq_eq, Finset.sum_add_distrib, hsumD]
    have h2_bound : (∑ c : ZMod m, if D c = 2 then (2 : ℝ) else 0) ≤ 4 * (1 - (ε : ℝ)) := by
      by_cases hn : none ∈ Sset
      · have hε1 : (ε : ℝ) = 1 := by simp [ε, hn]
        rw [hε1]
        have hzero : ∀ c : ZMod m, D c ≠ 2 := by
          intro c hD2
          obtain ⟨iInf, hiInf⟩ := (mem_S_iff none).mp hn
          by_cases hc : c.val % 2 = 0
          · rw [hD_even c hc] at hD2
            set r : ZMod m := ((c.val / 2 : ℕ) : ZMod m)
            have hrA : r ∈ A := by
              by_contra hnot; dsimp only [indA] at hD2; rw [ite_eq_right hnot] at hD2
              split_ifs at hD2 <;> norm_num at hD2
            have hrhA : r + h ∈ A := by
              by_contra hnot; dsimp only [indA] at hD2; rw [ite_eq_right hnot] at hD2
              split_ifs at hD2; norm_num at hD2
            obtain ⟨i1, hi1⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hrA).2
            obtain ⟨i2, hi2⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hrhA).2
            have hne1 : i1 ≠ iInf := fun heq => Option.some_ne_none _ (hi1.symm.trans ((congrArg f heq).trans hiInf))
            have hne2 : i2 ≠ iInf := fun heq => Option.some_ne_none _ (hi2.symm.trans ((congrArg f heq).trans hiInf))
            have hcol : (twoLayerLab m s1).get (f i1) (f iInf) (hf_inj.ne hne1)
                = (twoLayerLab m s1).get (f i2) (f iInf) (hf_inj.ne hne2) := by
              rw [twoLayerLab_get, twoLayerLab_get, hi1, hi2, hiInf]
              simp only [twoLayerFun]
              rw [mul_add, h2h, add_zero]
            have hsym := hf_iff i1 iInf i2 iInf hne1 hne2 hcol
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨hi12, _⟩ | ⟨hi1Inf, _⟩
            · have : r = r + h := congrArg Prod.fst (Option.some.inj (hi1.symm.trans ((congrArg f hi12).trans hi2)))
              exact hh0 (by linear_combination -this)
            · exact hne1 hi1Inf
          · rw [hD_odd c (by omega)] at hD2
            set r : ZMod m := (((c - (s1 : ZMod m)).val / 2 : ℕ) : ZMod m)
            have hrB : r ∈ B := by
              by_contra hnot; dsimp only [indB] at hD2; rw [ite_eq_right hnot] at hD2
              split_ifs at hD2 <;> norm_num at hD2
            have hrhB : r + h ∈ B := by
              by_contra hnot; dsimp only [indB] at hD2; rw [ite_eq_right hnot] at hD2
              split_ifs at hD2; norm_num at hD2
            obtain ⟨i1, hi1⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hrB).2
            obtain ⟨i2, hi2⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hrhB).2
            have hne1 : i1 ≠ iInf := fun heq => Option.some_ne_none _ (hi1.symm.trans ((congrArg f heq).trans hiInf))
            have hne2 : i2 ≠ iInf := fun heq => Option.some_ne_none _ (hi2.symm.trans ((congrArg f heq).trans hiInf))
            have hcol : (twoLayerLab m s1).get (f i1) (f iInf) (hf_inj.ne hne1)
                = (twoLayerLab m s1).get (f i2) (f iInf) (hf_inj.ne hne2) := by
              rw [twoLayerLab_get, twoLayerLab_get, hi1, hi2, hiInf]
              simp only [twoLayerFun]
              rw [mul_add, h2h, add_zero]
            have hsym := hf_iff i1 iInf i2 iInf hne1 hne2 hcol
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨hi12, _⟩ | ⟨hi1Inf, _⟩
            · have : r = r + h := congrArg Prod.fst (Option.some.inj (hi1.symm.trans ((congrArg f hi12).trans hi2)))
              exact hh0 (by linear_combination -this)
            · exact hne1 hi1Inf
        have : (∑ c : ZMod m, if D c = 2 then (2 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro c _; rw [ite_eq_right (hzero c)]
        rw [this]; norm_num
      · have hε0 : (ε : ℝ) = 0 := by simp [ε, hn]
        rw [hε0]
        let E2 : Finset (ZMod m) := Finset.univ.filter (fun c => D c = 2 ∧ c.val % 2 = 0)
        let O2 : Finset (ZMod m) := Finset.univ.filter (fun c => D c = 2 ∧ c.val % 2 = 1)
        have hE2_le : E2.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro c1 hc1 c2 hc2
          by_contra hne_c
          have hc1' := (Finset.mem_filter.mp hc1).2
          have hc2' := (Finset.mem_filter.mp hc2).2
          have h1 := hc1'.1; rw [hD_even c1 hc1'.2] at h1
          have h2 := hc2'.1; rw [hD_even c2 hc2'.2] at h2
          set r1 : ZMod m := ((c1.val / 2 : ℕ) : ZMod m)
          set r2 : ZMod m := ((c2.val / 2 : ℕ) : ZMod m)
          have h2r1 : 2 * r1 = c1 := (two_mul_eq_iff_even (by omega) heven hc1'.2 r1).mpr (Or.inl rfl)
          have h2r2 : 2 * r2 = c2 := (two_mul_eq_iff_even (by omega) heven hc2'.2 r2).mpr (Or.inl rfl)
          have hr1A : r1 ∈ A := by
            by_contra hnot; dsimp only [indA] at h1; rw [ite_eq_right hnot] at h1
            split_ifs at h1 <;> norm_num at h1
          have hr1hA : r1 + h ∈ A := by
            by_contra hnot; dsimp only [indA] at h1; rw [ite_eq_right hnot] at h1
            split_ifs at h1; norm_num at h1
          have hr2A : r2 ∈ A := by
            by_contra hnot; dsimp only [indA] at h2; rw [ite_eq_right hnot] at h2
            split_ifs at h2 <;> norm_num at h2
          have hr2hA : r2 + h ∈ A := by
            by_contra hnot; dsimp only [indA] at h2; rw [ite_eq_right hnot] at h2
            split_ifs at h2; norm_num at h2
          obtain ⟨i1, hi1⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hr1A).2
          obtain ⟨j1, hj1⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hr1hA).2
          obtain ⟨i2, hi2⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hr2A).2
          obtain ⟨j2, hj2⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hr2hA).2
          have hr1_ne_r2 : r1 ≠ r2 := fun heq => hne_c (by rw [← h2r1, ← h2r2, heq])
          have hr1_ne_r2h : r1 ≠ r2 + h := fun heq => hne_c (by rw [← h2r1, ← h2r2, heq, mul_add, h2h, add_zero])
          have hi1i2 : i1 ≠ i2 := fun heq => hr1_ne_r2 (congrArg Prod.fst (Option.some.inj (hi1.symm.trans ((congrArg f heq).trans hi2))))
          have hj1j2 : j1 ≠ j2 := fun heq => hr1_ne_r2 (by
            have : r1 + h = r2 + h := congrArg Prod.fst (Option.some.inj (hj1.symm.trans ((congrArg f heq).trans hj2)))
            exact add_right_cancel this)
          have hcol : (twoLayerLab m s1).get (f i1) (f i2) (hf_inj.ne hi1i2)
              = (twoLayerLab m s1).get (f j1) (f j2) (hf_inj.ne hj1j2) := by
            rw [twoLayerLab_get, twoLayerLab_get, hi1, hi2, hj1, hj2]
            simp only [twoLayerFun]
            linear_combination -h2h
          have hsym := hf_iff i1 i2 j1 j2 hi1i2 hj1j2 hcol
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h11, _⟩ | ⟨h12, _⟩
          · have : r1 = r1 + h := congrArg Prod.fst (Option.some.inj (hi1.symm.trans ((congrArg f h11).trans hj1)))
            exact hh0 (by linear_combination -this)
          · exact hr1_ne_r2h (congrArg Prod.fst (Option.some.inj (hi1.symm.trans ((congrArg f h12).trans hj2))))
        have hO2_le : O2.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro c1 hc1 c2 hc2
          by_contra hne_c
          have hc1' := (Finset.mem_filter.mp hc1).2
          have hc2' := (Finset.mem_filter.mp hc2).2
          have h1 := hc1'.1; rw [hD_odd c1 hc1'.2] at h1
          have h2 := hc2'.1; rw [hD_odd c2 hc2'.2] at h2
          have hcs1 := val_sub_odd_mod_two heven hs1 hc1'.2
          have hcs2 := val_sub_odd_mod_two heven hs1 hc2'.2
          set r1 : ZMod m := (((c1 - (s1 : ZMod m)).val / 2 : ℕ) : ZMod m)
          set r2 : ZMod m := (((c2 - (s1 : ZMod m)).val / 2 : ℕ) : ZMod m)
          have h2r1 : 2 * r1 = c1 - (s1 : ZMod m) := (two_mul_eq_iff_even (by omega) heven hcs1 r1).mpr (Or.inl rfl)
          have h2r2 : 2 * r2 = c2 - (s1 : ZMod m) := (two_mul_eq_iff_even (by omega) heven hcs2 r2).mpr (Or.inl rfl)
          have hr1B : r1 ∈ B := by
            by_contra hnot; dsimp only [indB] at h1; rw [ite_eq_right hnot] at h1
            split_ifs at h1 <;> norm_num at h1
          have hr1hB : r1 + h ∈ B := by
            by_contra hnot; dsimp only [indB] at h1; rw [ite_eq_right hnot] at h1
            split_ifs at h1; norm_num at h1
          have hr2B : r2 ∈ B := by
            by_contra hnot; dsimp only [indB] at h2; rw [ite_eq_right hnot] at h2
            split_ifs at h2 <;> norm_num at h2
          have hr2hB : r2 + h ∈ B := by
            by_contra hnot; dsimp only [indB] at h2; rw [ite_eq_right hnot] at h2
            split_ifs at h2; norm_num at h2
          obtain ⟨i1, hi1⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hr1B).2
          obtain ⟨j1, hj1⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hr1hB).2
          obtain ⟨i2, hi2⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hr2B).2
          obtain ⟨j2, hj2⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hr2hB).2
          have hr1_ne_r2 : r1 ≠ r2 := fun heq => hne_c (by linear_combination -h2r1 + h2r2 + 2 * heq)
          have hr1_ne_r2h : r1 ≠ r2 + h := fun heq => hne_c (by linear_combination -h2r1 + h2r2 + 2 * heq + h2h)
          have hi1i2 : i1 ≠ i2 := fun heq => hr1_ne_r2 (congrArg Prod.fst (Option.some.inj (hi1.symm.trans ((congrArg f heq).trans hi2))))
          have hj1j2 : j1 ≠ j2 := fun heq => hr1_ne_r2 (by
            have : r1 + h = r2 + h := congrArg Prod.fst (Option.some.inj (hj1.symm.trans ((congrArg f heq).trans hj2)))
            exact add_right_cancel this)
          have hcol : (twoLayerLab m s1).get (f i1) (f i2) (hf_inj.ne hi1i2)
              = (twoLayerLab m s1).get (f j1) (f j2) (hf_inj.ne hj1j2) := by
            rw [twoLayerLab_get, twoLayerLab_get, hi1, hi2, hj1, hj2]
            simp only [twoLayerFun]
            linear_combination -h2h
          have hsym := hf_iff i1 i2 j1 j2 hi1i2 hj1j2 hcol
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h11, _⟩ | ⟨h12, _⟩
          · have : r1 = r1 + h := congrArg Prod.fst (Option.some.inj (hi1.symm.trans ((congrArg f h11).trans hj1)))
            exact hh0 (by linear_combination -this)
          · exact hr1_ne_r2h (congrArg Prod.fst (Option.some.inj (hi1.symm.trans ((congrArg f h12).trans hj2))))
        have hsum2 : (∑ c : ZMod m, if D c = 2 then (2 : ℝ) else 0)
            = 2 * ((Finset.univ.filter (fun c : ZMod m => D c = 2)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hsub : Finset.univ.filter (fun c : ZMod m => D c = 2) ⊆ E2 ∪ O2 := by
          intro c hc
          have hD2 := (Finset.mem_filter.mp hc).2
          by_cases he : c.val % 2 = 0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD2, he⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD2, by omega⟩)
        have hcard_le : (Finset.univ.filter (fun c : ZMod m => D c = 2)).card ≤ 2 := by
          calc (Finset.univ.filter (fun c : ZMod m => D c = 2)).card
              ≤ (E2 ∪ O2).card := Finset.card_le_card hsub
            _ ≤ E2.card + O2.card := Finset.card_union_le E2 O2
            _ ≤ 2 := by omega
        rw [hsum2]
        have hcard_leR : ((Finset.univ.filter (fun c : ZMod m => D c = 2)).card : ℝ) ≤ 2 := by
          exact_mod_cast hcard_le
        linarith
    linarith
  exact ⟨A, B, ε, D, hε, habε, hsumD, hD_sq_bound, hconv⟩

/-- Unified trig-free Fourier inequality for any rainbow $K_q$ in `twoLayerLab m s1`
with `m = q.choose 2` even, `s1` odd with `(s1 : ZMod m) ≠ 0`, and any valid cosine majorant
parameters `(α, β, γ)`. -/
theorem twoLayer_fourier_ineq {q m s1 : ℕ} (hq : 4 ≤ q) (hm : m = q.choose 2)
    (heven : Even m) (hs1 : Odd s1)
    (hs1_ne : (s1 : ZMod m) ≠ 0)
    {α β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hW0 : 0 ≤ α - β - γ)
    (hmaj : ∀ (r : ZMod m) (S : ℝ), r ≠ 0 → 0 ≤ S → S ≤ 1 →
      1 - 2 * S ^ 2 = (eZ m (r * (s1 : ZMod m))).re →
      2 * S ≤ α - β * (eZ m (r * (s1 : ZMod m))).re
                - γ * (eZ m (r * (2 * (s1 : ZMod m)))).re)
    (f : (⊤ : SimpleGraph (Fin q)).Copy ⊤)
    (hf : IsRainbow f.toHom (twoLayerLab m s1)) :
    ∃ ε : ℕ, (ε = 0 ∨ ε = 1) ∧
      let s : ℝ := ((q - ε : ℕ) : ℝ)
      (2 - α) * s - 2 * s ^ 2 / (m : ℝ)
        ≤ Real.sqrt (2 - 4 / (m : ℝ)) * Real.sqrt (s + 4 * (1 - (ε : ℝ)) - s ^ 2 / (m : ℝ)) := by
  classical
  have hm_ge : 6 ≤ m := by
    have : m = q * (q - 1) / 2 := hm.trans (Nat.choose_two_right q)
    have : 4 * 3 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨A, B, ε, D, hε, habε, hsumD, hD_sq_bound, hconv⟩ :=
    twoLayer_conv_and_antipodal hq hm heven hs1 f hf
  let indA : ZMod m → ℝ := fun x => if x ∈ A then 1 else 0
  let indB : ZMod m → ℝ := fun x => if x ∈ B then 1 else 0
  let σ : ℝ := 1 - 2 * (ε : ℝ)
  have hσ2 : σ ^ 2 = 1 := by rcases hε with h | h <;> norm_num [σ, h]
  have hsumA : ∑ x : ZMod m, indA x = (A.card : ℝ) := by simp [indA]
  have hsumB : ∑ x : ZMod m, indB x = (B.card : ℝ) := by simp [indB]
  refine ⟨ε, hε, ?_⟩
  let sR : ℝ := ((q - ε : ℕ) : ℝ)
  have hs_ab : sR = (A.card : ℝ) + (B.card : ℝ) := by
    dsimp only [sR]
    have : q - ε = A.card + B.card := by omega
    exact_mod_cast this
  let u : ZMod m → ℂ := dft indA
  let v : ZMod m → ℂ := dft indB
  let z : ZMod m → ℂ := fun r => eZ m (r * (s1 : ZMod m))
  let Rnz : Finset (ZMod m) := Finset.univ.erase 0
  have hexS : ∀ r : ZMod m, ∃ S : ℝ, 0 ≤ S ∧ S ≤ 1 ∧ 1 - 2 * S ^ 2 = (z r).re ∧
      Complex.normSq (u r + v r) + Complex.normSq (v r + z r * u r)
        ≤ 2 * S * (Complex.normSq (u r) + Complex.normSq (v r))
          + 2 * Real.sqrt (1 - S) *
              Real.sqrt (Complex.normSq ((u r) ^ 2 + 2 * u r * v r + star (z r) * (v r) ^ 2)) :=
    fun r => Erdos811TrigFree.dagger_complex (u r) (v r) (z r) (eZ_unit _)
  let Sfun : ZMod m → ℝ := fun r => (hexS r).choose
  have hS0 : ∀ r, 0 ≤ Sfun r := fun r => (hexS r).choose_spec.1
  have hS1 : ∀ r, Sfun r ≤ 1 := fun r => (hexS r).choose_spec.2.1
  have hSre : ∀ r, 1 - 2 * (Sfun r) ^ 2 = (z r).re := fun r => (hexS r).choose_spec.2.2.1
  have hdag : ∀ r, Complex.normSq (u r + v r) + Complex.normSq (v r + z r * u r)
      ≤ 2 * Sfun r * (Complex.normSq (u r) + Complex.normSq (v r))
        + 2 * Real.sqrt (1 - Sfun r) *
            Real.sqrt (Complex.normSq ((u r) ^ 2 + 2 * u r * v r + star (z r) * (v r) ^ 2)) :=
    fun r => (hexS r).choose_spec.2.2.2
  have hQ_eq : ∀ r ∈ Rnz, Complex.normSq ((u r) ^ 2 + 2 * u r * v r + star (z r) * (v r) ^ 2)
      = Complex.normSq (dft D r) := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    have hfun : (fun c => (∑ x : ZMod m, indA x * indA (c - x))
        + 2 * (∑ x : ZMod m, indA x * indB (c - x))
        + (∑ x : ZMod m, indB x * indB (c - (s1 : ZMod m) - x)))
        = (fun c => 2 + σ * D c) := funext hconv
    have hdft_eq := congrArg (fun φ => dft φ r) hfun
    have hBB_shift : dft (fun c => ∑ x : ZMod m, indB x * indB (c - (s1 : ZMod m) - x)) r
        = star (z r) * (v r) ^ 2 := by
      have hsh := dft_shift_sub (fun y => ∑ x : ZMod m, indB x * indB (y - x)) (s1 : ZMod m) r
      rw [dft_conv, ← sq] at hsh
      exact hsh
    rw [dft_add, dft_add, dft_smul, dft_conv, dft_conv, hBB_shift,
        dft_add, dft_const 2 r hr0, zero_add, dft_smul] at hdft_eq
    have hQr : (u r) ^ 2 + 2 * u r * v r + star (z r) * (v r) ^ 2 = (σ : ℂ) * dft D r := by
      simpa [u, v, sq, mul_assoc] using hdft_eq
    rw [hQr, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hσ2, one_mul]
  -- 1. Lower bound on LHS
  have hLHS : (m : ℝ) * (2 * sR) - 2 * sR ^ 2
      ≤ ∑ r ∈ Rnz, (Complex.normSq (u r + v r) + Complex.normSq (v r + z r * u r)) := by
    have h1 : ∑ r : ZMod m, Complex.normSq (u r + v r)
        = (m : ℝ) * ∑ x : ZMod m, (indA x + indB x) ^ 2 := by
      have : ∀ r, u r + v r = dft (fun x => indA x + indB x) r := fun r => (dft_add indA indB r).symm
      simp_rw [this]; exact parseval _
    have h2 : ∑ r : ZMod m, Complex.normSq (v r + z r * u r)
        = (m : ℝ) * ∑ y : ZMod m, (indB y + indA (y + (s1 : ZMod m))) ^ 2 := by
      have : ∀ r, v r + z r * u r = dft (fun y => indB y + indA (y + (s1 : ZMod m))) r := by
        intro r; rw [dft_add, dft_shift_add]
      simp_rw [this]; exact parseval _
    have hge1 : sR ≤ ∑ x : ZMod m, (indA x + indB x) ^ 2 := by
      rw [hs_ab, ← hsumA, ← hsumB, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      have ha : indA x ^ 2 = indA x := by dsimp only [indA]; split_ifs <;> norm_num
      have hb : indB x ^ 2 = indB x := by dsimp only [indB]; split_ifs <;> norm_num
      have hab0 : 0 ≤ indA x * indB x := by dsimp only [indA, indB]; split_ifs <;> norm_num
      nlinarith
    have hge2 : sR ≤ ∑ y : ZMod m, (indB y + indA (y + (s1 : ZMod m))) ^ 2 := by
      have hshiftA : ∑ y : ZMod m, indA (y + (s1 : ZMod m)) = (A.card : ℝ) :=
        (Equiv.sum_comp (Equiv.addRight (s1 : ZMod m)) indA).trans hsumA
      rw [hs_ab, ← hshiftA, ← hsumB, add_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro y _
      have ha : indA (y + (s1 : ZMod m)) ^ 2 = indA (y + (s1 : ZMod m)) := by dsimp only [indA]; split_ifs <;> norm_num
      have hb : indB y ^ 2 = indB y := by dsimp only [indB]; split_ifs <;> norm_num
      have hab0 : 0 ≤ indB y * indA (y + (s1 : ZMod m)) := by dsimp only [indA, indB]; split_ifs <;> norm_num
      nlinarith
    have h0term : Complex.normSq (u 0 + v 0) + Complex.normSq (v 0 + z 0 * u 0) = 2 * sR ^ 2 := by
      simp only [u, v, z, dft_zero, zero_mul, eZ_zero, one_mul, hsumA, hsumB]
      rw [← Complex.ofReal_add, ← Complex.ofReal_add, add_comm (B.card : ℝ), ← hs_ab,
          Complex.normSq_ofReal]
      ring
    have hsplit0 := Finset.add_sum_erase Finset.univ
      (fun r : ZMod m => Complex.normSq (u r + v r) + Complex.normSq (v r + z r * u r))
      (Finset.mem_univ (0 : ZMod m))
    have htot_uv : ∑ r : ZMod m, (Complex.normSq (u r + v r) + Complex.normSq (v r + z r * u r))
        = (m : ℝ) * ∑ x : ZMod m, (indA x + indB x) ^ 2
          + (m : ℝ) * ∑ y : ZMod m, (indB y + indA (y + (s1 : ZMod m))) ^ 2 := by
      rw [Finset.sum_add_distrib, h1, h2]
    rw [htot_uv] at hsplit0
    nlinarith
  -- 2. Upper bound on RHS1
  have hRHS1 : ∑ r ∈ Rnz, 2 * Sfun r * (Complex.normSq (u r) + Complex.normSq (v r))
      ≤ (m : ℝ) * (α * sR) := by
    let W : ZMod m → ℝ := fun r =>
      α - β * (eZ m (r * (s1 : ZMod m))).re - γ * (eZ m (r * (2 * (s1 : ZMod m)))).re
    have hstep1 : ∑ r ∈ Rnz, 2 * Sfun r * (Complex.normSq (u r) + Complex.normSq (v r))
        ≤ ∑ r ∈ Rnz, W r * (Complex.normSq (u r) + Complex.normSq (v r)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      apply mul_le_mul_of_nonneg_right (hmaj r (Sfun r) hr0 (hS0 r) (hS1 r) (hSre r))
      exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have hW0_term : 0 ≤ W 0 * (Complex.normSq (u 0) + Complex.normSq (v 0)) := by
      apply mul_nonneg
      · dsimp only [W]; simp only [zero_mul, eZ_zero, Complex.one_re, mul_one]; exact hW0
      · exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have hstep2 : ∑ r ∈ Rnz, W r * (Complex.normSq (u r) + Complex.normSq (v r))
        ≤ ∑ r : ZMod m, W r * (Complex.normSq (u r) + Complex.normSq (v r)) := by
      have := Finset.add_sum_erase Finset.univ
        (fun r : ZMod m => W r * (Complex.normSq (u r) + Complex.normSq (v r)))
        (Finset.mem_univ (0 : ZMod m))
      linarith
    have hpos_wp : ∀ (φ : ZMod m → ℝ), (∀ x, 0 ≤ φ x) → ∀ t : ZMod m,
        0 ≤ ∑ r : ZMod m, (eZ m (r * t)).re * Complex.normSq (dft φ r) := by
      intro φ hφ t
      rw [weighted_parseval_re]
      apply mul_nonneg (le_of_lt hm_pos)
      apply Finset.sum_nonneg
      intro y _; exact mul_nonneg (hφ _) (hφ _)
    have hindA_nn : ∀ x, 0 ≤ indA x := fun x => by dsimp only [indA]; split_ifs <;> norm_num
    have hindB_nn : ∀ x, 0 ≤ indB x := fun x => by dsimp only [indB]; split_ifs <;> norm_num
    have hparA : ∑ r : ZMod m, Complex.normSq (u r) = (m : ℝ) * (A.card : ℝ) := by
      rw [parseval]; congr 1
      have : ∀ x, indA x ^ 2 = indA x := fun x => by dsimp only [indA]; split_ifs <;> norm_num
      simp_rw [this]; exact hsumA
    have hparB : ∑ r : ZMod m, Complex.normSq (v r) = (m : ℝ) * (B.card : ℝ) := by
      rw [parseval]; congr 1
      have : ∀ x, indB x ^ 2 = indB x := fun x => by dsimp only [indB]; split_ifs <;> norm_num
      simp_rw [this]; exact hsumB
    have hstep3 : ∑ r : ZMod m, W r * (Complex.normSq (u r) + Complex.normSq (v r))
        ≤ (m : ℝ) * (α * sR) := by
      have hexp : ∑ r : ZMod m, W r * (Complex.normSq (u r) + Complex.normSq (v r))
          = α * (∑ r : ZMod m, Complex.normSq (u r) + ∑ r : ZMod m, Complex.normSq (v r))
            - β * (∑ r : ZMod m, (eZ m (r * (s1 : ZMod m))).re * Complex.normSq (u r)
                 + ∑ r : ZMod m, (eZ m (r * (s1 : ZMod m))).re * Complex.normSq (v r))
            - γ * (∑ r : ZMod m, (eZ m (r * (2 * (s1 : ZMod m)))).re * Complex.normSq (u r)
                 + ∑ r : ZMod m, (eZ m (r * (2 * (s1 : ZMod m)))).re * Complex.normSq (v r)) := by
        simp only [W, sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, mul_assoc]; ring
      rw [hexp, hparA, hparB]
      have h1 := hpos_wp indA hindA_nn (s1 : ZMod m)
      have h2 := hpos_wp indB hindB_nn (s1 : ZMod m)
      have h3 := hpos_wp indA hindA_nn (2 * (s1 : ZMod m))
      have h4 := hpos_wp indB hindB_nn (2 * (s1 : ZMod m))
      have hmul1 : 0 ≤ β * ((∑ r : ZMod m, (eZ m (r * (s1 : ZMod m))).re * Complex.normSq (u r))
          + (∑ r : ZMod m, (eZ m (r * (s1 : ZMod m))).re * Complex.normSq (v r))) :=
        mul_nonneg hβ (add_nonneg h1 h2)
      have hmul2 : 0 ≤ γ * ((∑ r : ZMod m, (eZ m (r * (2 * (s1 : ZMod m)))).re * Complex.normSq (u r))
          + (∑ r : ZMod m, (eZ m (r * (2 * (s1 : ZMod m)))).re * Complex.normSq (v r))) :=
        mul_nonneg hγ (add_nonneg h3 h4)
      rw [hs_ab]
      nlinarith
    exact (hstep1.trans hstep2).trans hstep3
  -- 3. Upper bound on RHS2
  have hmu_sum : ∑ r ∈ Rnz, (2 * Real.sqrt (1 - Sfun r)) ^ 2 ≤ (m : ℝ) * (2 - 4 / (m : ℝ)) := by
    have hpt : ∀ r ∈ Rnz, (2 * Real.sqrt (1 - Sfun r)) ^ 2 ≤ 2 * (1 + (z r).re) := by
      intro r _
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (hS1 r))]
      have hmb := Erdos811TrigFree.mu_sq_bound (Sfun r) (hS0 r) (hS1 r)
      rw [hSre r] at hmb
      linarith
    have h1 := Finset.sum_le_sum hpt
    have hsum_z : ∑ r : ZMod m, (z r).re = 0 := by
      have hC : ∑ r : ZMod m, z r = 0 := by
        have : ∑ r : ZMod m, z r = ∑ r : ZMod m, eZ m ((s1 : ZMod m) * r) := by
          apply Finset.sum_congr rfl; intro r _; simp only [z, mul_comm]
        rw [this, sum_eZ, ite_eq_right hs1_ne]
      have := congrArg Complex.re hC
      simpa [Complex.re_sum] using this
    have hsplit_z := Finset.add_sum_erase Finset.univ (fun r : ZMod m => 2 * (1 + (z r).re))
      (Finset.mem_univ (0 : ZMod m))
    have hall : ∑ r : ZMod m, 2 * (1 + (z r).re) = 2 * (m : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one, hsum_z, add_zero]
    have h0z : 2 * (1 + (z 0).re) = 4 := by simp [z, eZ_zero]; norm_num
    rw [hall, h0z] at hsplit_z
    have hRnz_val : ∑ r ∈ Rnz, 2 * (1 + (z r).re) = 2 * (m : ℝ) - 4 := by
      dsimp only [Rnz]; linarith only [hsplit_z]
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have htarget : (m : ℝ) * (2 - 4 / (m : ℝ)) = 2 * (m : ℝ) - 4 := by field_simp [hm_ne]
    linarith only [h1, hRnz_val, htarget]
  have hQ_sum : ∑ r ∈ Rnz, Complex.normSq (dft D r)
      ≤ (m : ℝ) * (sR + 4 * (1 - (ε : ℝ)) - sR ^ 2 / (m : ℝ)) := by
    have hsplit_D := Finset.add_sum_erase Finset.univ (fun r : ZMod m => Complex.normSq (dft D r))
      (Finset.mem_univ (0 : ZMod m))
    rw [parseval D] at hsplit_D
    have h0D : Complex.normSq (dft D 0) = sR ^ 2 := by
      rw [dft_zero, hsumD, Complex.normSq_ofReal, sq]
    rw [h0D] at hsplit_D
    have h1 : ∑ r ∈ Rnz, Complex.normSq (dft D r) = (m : ℝ) * (∑ c : ZMod m, (D c) ^ 2) - sR ^ 2 := by
      dsimp only [Rnz]; linarith only [hsplit_D]
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have h2 : (m : ℝ) * (sR + 4 * (1 - (ε : ℝ)) - sR ^ 2 / (m : ℝ))
        = (m : ℝ) * (sR + 4 * (1 - (ε : ℝ))) - sR ^ 2 := by field_simp [hm_ne]
    rw [h1, h2]
    nlinarith only [hm_pos, hD_sq_bound]
  have hRHS2 : ∑ r ∈ Rnz, (2 * Real.sqrt (1 - Sfun r)) * Real.sqrt (Complex.normSq (dft D r))
      ≤ (m : ℝ) * (Real.sqrt (2 - 4 / (m : ℝ)) * Real.sqrt (sR + 4 * (1 - (ε : ℝ)) - sR ^ 2 / (m : ℝ))) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Rnz
      (fun r => 2 * Real.sqrt (1 - Sfun r))
      (fun r => Real.sqrt (Complex.normSq (dft D r)))
    have hsq_D : ∀ r ∈ Rnz, (Real.sqrt (Complex.normSq (dft D r))) ^ 2 = Complex.normSq (dft D r) :=
      fun r _ => Real.sq_sqrt (Complex.normSq_nonneg _)
    rw [Finset.sum_congr rfl hsq_D] at hCS
    have hA_nn : 0 ≤ 2 - 4 / (m : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
      have : 4 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr this
      linarith only [this]
    have hB_nn : 0 ≤ sR + 4 * (1 - (ε : ℝ)) - sR ^ 2 / (m : ℝ) := by
      have hQnn : 0 ≤ ∑ r ∈ Rnz, Complex.normSq (dft D r) :=
        Finset.sum_nonneg (fun r _ => Complex.normSq_nonneg _)
      exact nonneg_of_mul_nonneg_right (hQnn.trans hQ_sum) hm_pos
    have hprod_le : (∑ r ∈ Rnz, (2 * Real.sqrt (1 - Sfun r)) ^ 2) * (∑ r ∈ Rnz, Complex.normSq (dft D r))
        ≤ ((m : ℝ) * (Real.sqrt (2 - 4 / (m : ℝ)) *
            Real.sqrt (sR + 4 * (1 - (ε : ℝ)) - sR ^ 2 / (m : ℝ)))) ^ 2 := by
      have hsq_rhs : ((m : ℝ) * (Real.sqrt (2 - 4 / (m : ℝ)) *
          Real.sqrt (sR + 4 * (1 - (ε : ℝ)) - sR ^ 2 / (m : ℝ)))) ^ 2
          = ((m : ℝ) * (2 - 4 / (m : ℝ))) * ((m : ℝ) * (sR + 4 * (1 - (ε : ℝ)) - sR ^ 2 / (m : ℝ))) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]; ring
      rw [hsq_rhs]
      exact mul_le_mul hmu_sum hQ_sum
        (Finset.sum_nonneg (fun r _ => Complex.normSq_nonneg _))
        (mul_nonneg (le_of_lt hm_pos) hA_nn)
    have hsum_sq_le := hCS.trans hprod_le
    have hR_nn : 0 ≤ (m : ℝ) * (Real.sqrt (2 - 4 / (m : ℝ)) *
        Real.sqrt (sR + 4 * (1 - (ε : ℝ)) - sR ^ 2 / (m : ℝ))) := by positivity
    exact le_of_not_gt fun hlt =>
      not_le_of_gt (mul_self_lt_mul_self hR_nn hlt) (by simpa [sq] using hsum_sq_le)
  have hsum_dag : ∑ r ∈ Rnz, (Complex.normSq (u r + v r) + Complex.normSq (v r + z r * u r))
      ≤ (∑ r ∈ Rnz, 2 * Sfun r * (Complex.normSq (u r) + Complex.normSq (v r)))
        + ∑ r ∈ Rnz, (2 * Real.sqrt (1 - Sfun r)) * Real.sqrt (Complex.normSq (dft D r)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r hr
    have h := hdag r
    rw [hQ_eq r hr] at h
    exact h
  have hcomb : (m : ℝ) * ((2 - α) * sR - 2 * sR ^ 2 / (m : ℝ))
      ≤ (m : ℝ) * (Real.sqrt (2 - 4 / (m : ℝ)) *
          Real.sqrt (sR + 4 * (1 - (ε : ℝ)) - sR ^ 2 / (m : ℝ))) := by
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hl : (m : ℝ) * ((2 - α) * sR - 2 * sR ^ 2 / (m : ℝ))
        = (m : ℝ) * (2 * sR) - 2 * sR ^ 2 - (m : ℝ) * (α * sR) := by
      field_simp [hm_ne]; ring
    linarith only [hLHS, hRHS1, hRHS2, hsum_dag, hl]
  exact le_of_mul_le_mul_left hcomb hm_pos

/-- Subcase 3a: for every `q ≥ 10` with `m = q.choose 2 ≡ 2 (mod 4)`, `twoLayerLab m (m / 2)`
contains no rainbow `K_q`. (Covers `q = 12, 13`!) -/
theorem twoLayer_noRainbow_3a {q : ℕ} (hq : 10 ≤ q) (hm4 : q.choose 2 % 4 = 2) :
    ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤,
      ¬ IsRainbow f.toHom (twoLayerLab (q.choose 2) (q.choose 2 / 2)) := by
  set m := q.choose 2 with hm_def
  intro f hf
  have hm_eq : m = q * (q - 1) / 2 := hm_def.trans (Nat.choose_two_right q)
  have hm_ge : 45 ≤ m := by
    have : 10 * 9 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have heven : Even m := ⟨m / 2, by omega⟩
  have hs1_odd : Odd (m / 2) := ⟨m / 4, by omega⟩
  have hs1_ne : ((m / 2 : ℕ) : ZMod m) ≠ 0 := half_even_ne_zero (by omega) heven
  have hmaj : ∀ (r : ZMod m) (S : ℝ), r ≠ 0 → 0 ≤ S → S ≤ 1 →
      1 - 2 * S ^ 2 = (eZ m (r * ((m / 2 : ℕ) : ZMod m))).re →
      2 * S ≤ 1 - 1 * (eZ m (r * ((m / 2 : ℕ) : ZMod m))).re
                - 0 * (eZ m (r * (2 * ((m / 2 : ℕ) : ZMod m)))).re := by
    intro r S _ hS0 hS1 hre
    have : NeZero m := ⟨by omega⟩
    have h2 : eZ m (r * ((m / 2 : ℕ) : ZMod m)) * eZ m (r * ((m / 2 : ℕ) : ZMod m)) = 1 := by
      rw [← eZ_add]
      have : r * ((m / 2 : ℕ) : ZMod m) + r * ((m / 2 : ℕ) : ZMod m)
          = r * ((2 : ZMod m) * ((m / 2 : ℕ) : ZMod m)) := by ring
      rw [this, two_mul_half_even heven, mul_zero, eZ_zero]
    have hz_pm : eZ m (r * ((m / 2 : ℕ) : ZMod m)) = 1 ∨
        eZ m (r * ((m / 2 : ℕ) : ZMod m)) = -1 := by
      have : (eZ m (r * ((m / 2 : ℕ) : ZMod m)) - 1) * (eZ m (r * ((m / 2 : ℕ) : ZMod m)) + 1) = 0 := by
        linear_combination h2
      rcases mul_eq_zero.mp this with h1 | h1
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h1
    rcases hz_pm with h1 | h1
    · rw [h1, Complex.one_re] at hre ⊢
      have : S = 0 := by nlinarith
      linarith
    · rw [h1, Complex.neg_re, Complex.one_re] at hre ⊢
      have : S = 1 := by nlinarith
      linarith
  obtain ⟨ε, hε, hineq⟩ := twoLayer_fourier_ineq (by omega) hm_def heven hs1_odd hs1_ne
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 - 1 - 0)
    hmaj f hf
  dsimp only at hineq
  have hm_real : (m : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
    have h2m : 2 * m = q * (q - 1) := by
      obtain ⟨t, ht⟩ := Nat.even_mul_pred_self q
      rw [hm_eq]; omega
    have h2mR : (2 : ℝ) * (m : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
      have h1 : 1 ≤ q := by omega
      have : ((2 * m : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) := by exact_mod_cast h2m
      push_cast [h1] at this
      exact this
    linarith
  have hqR : (10 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  rcases hε with rfl | rfl
  · simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, mul_one] at hineq
    have hL_nn : 0 ≤ (2 - 1) * (q : ℝ) - 2 * (q : ℝ) ^ 2 / (m : ℝ) := by
      rw [hm_real]; field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; nlinarith
    have hsq := mul_self_le_mul_self hL_nn hineq
    have hA_nn : 0 ≤ 2 - 4 / (m : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by nlinarith
      have : 4 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr this
      linarith
    have hB_nn : 0 ≤ (q : ℝ) + 4 - (q : ℝ) ^ 2 / (m : ℝ) := by
      rw [hm_real]; field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; nlinarith
    have hR_sq : (Real.sqrt (2 - 4 / (m : ℝ)) * Real.sqrt ((q : ℝ) + 4 - (q : ℝ) ^ 2 / (m : ℝ))) *
        (Real.sqrt (2 - 4 / (m : ℝ)) * Real.sqrt ((q : ℝ) + 4 - (q : ℝ) ^ 2 / (m : ℝ)))
        = (2 - 4 / (m : ℝ)) * ((q : ℝ) + 4 - (q : ℝ) ^ 2 / (m : ℝ)) := by
      calc _ = (Real.sqrt (2 - 4 / (m : ℝ))) ^ 2 * (Real.sqrt ((q : ℝ) + 4 - (q : ℝ) ^ 2 / (m : ℝ))) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    rw [hR_sq, hm_real] at hsq
    have hcleared : (q : ℝ) ^ 3 * ((q : ℝ) - 5) ^ 2
        ≤ 2 * ((q : ℝ) ^ 2 - (q : ℝ) - 4) * ((q : ℝ) ^ 2 + (q : ℝ) - 4) := by
      have hden : 0 < (q : ℝ) * ((q : ℝ) - 1) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hden)
      have hL_id : (q : ℝ) * ((q : ℝ) - 1) ^ 2 *
          (((2 - 1) * (q : ℝ) - 2 * (q : ℝ) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)) *
           ((2 - 1) * (q : ℝ) - 2 * (q : ℝ) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)))
          = (q : ℝ) ^ 3 * ((q : ℝ) - 5) ^ 2 := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; ring
      have hR_id : (q : ℝ) * ((q : ℝ) - 1) ^ 2 *
          ((2 - 4 / ((q : ℝ) * ((q : ℝ) - 1) / 2)) *
           ((q : ℝ) + 4 - (q : ℝ) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)))
          = 2 * ((q : ℝ) ^ 2 - (q : ℝ) - 4) * ((q : ℝ) ^ 2 + (q : ℝ) - 4) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; ring
      linarith
    exact not_lt_of_ge hcleared (Erdos811TrigFree.final_3a_eps0 (q : ℝ) hqR)
  · have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have : 1 ≤ q := by omega
      push_cast [this]; rfl
    simp only [hq1, Nat.cast_one, sub_self, mul_zero, add_zero] at hineq
    have hL_nn : 0 ≤ (2 - 1) * ((q : ℝ) - 1) - 2 * ((q : ℝ) - 1) ^ 2 / (m : ℝ) := by
      rw [hm_real]; field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; nlinarith
    have hsq := mul_self_le_mul_self hL_nn hineq
    have hA_nn : 0 ≤ 2 - 4 / (m : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by nlinarith
      have : 4 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr this
      linarith
    have hB_nn : 0 ≤ ((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / (m : ℝ) := by
      rw [hm_real]; field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; nlinarith
    have hR_sq : (Real.sqrt (2 - 4 / (m : ℝ)) * Real.sqrt (((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / (m : ℝ))) *
        (Real.sqrt (2 - 4 / (m : ℝ)) * Real.sqrt (((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / (m : ℝ)))
        = (2 - 4 / (m : ℝ)) * (((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / (m : ℝ)) := by
      calc _ = (Real.sqrt (2 - 4 / (m : ℝ))) ^ 2 *
                 (Real.sqrt (((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / (m : ℝ))) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    rw [hR_sq, hm_real] at hsq
    have hcleared : ((q : ℝ) - 1) ^ 2 * ((q : ℝ) - 4) ^ 2
        ≤ 2 * ((q : ℝ) ^ 2 - (q : ℝ) - 4) * ((q : ℝ) - 2) := by
      have hden : 0 < (q : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hden)
      have hL_id : (q : ℝ) ^ 2 *
          (((2 - 1) * ((q : ℝ) - 1) - 2 * ((q : ℝ) - 1) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)) *
           ((2 - 1) * ((q : ℝ) - 1) - 2 * ((q : ℝ) - 1) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)))
          = ((q : ℝ) - 1) ^ 2 * ((q : ℝ) - 4) ^ 2 := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; ring
      have hR_id : (q : ℝ) ^ 2 *
          ((2 - 4 / ((q : ℝ) * ((q : ℝ) - 1) / 2)) *
           (((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)))
          = 2 * ((q : ℝ) ^ 2 - (q : ℝ) - 4) * ((q : ℝ) - 2) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]
      linarith
    exact not_lt_of_ge hcleared (Erdos811TrigFree.final_3a_eps1 (q : ℝ) hqR)

/-- Subcase 3b: for every `q ≥ 16` with `m = q.choose 2` even, `twoLayerLab m 1`
contains no rainbow `K_q`. -/
theorem twoLayer_noRainbow_3b {q : ℕ} (hq : 16 ≤ q) (heven : Even (q.choose 2)) :
    ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤,
      ¬ IsRainbow f.toHom (twoLayerLab (q.choose 2) 1) := by
  set m := q.choose 2 with hm_def
  intro f hf
  have hm_eq : m = q * (q - 1) / 2 := hm_def.trans (Nat.choose_two_right q)
  have hm_ge : 120 ≤ m := by
    have : 16 * 15 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have : NeZero m := ⟨by omega⟩
  have hs1_odd : Odd (1 : ℕ) := ⟨0, rfl⟩
  have hs1_ne : ((1 : ℕ) : ZMod m) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hmaj : ∀ (r : ZMod m) (S : ℝ), r ≠ 0 → 0 ≤ S → S ≤ 1 →
      1 - 2 * S ^ 2 = (eZ m (r * ((1 : ℕ) : ZMod m))).re →
      2 * S ≤ 4 / 3 - 7 / 9 * (eZ m (r * ((1 : ℕ) : ZMod m))).re
                - 1 / 9 * (eZ m (r * (2 * ((1 : ℕ) : ZMod m)))).re := by
    intro r S _ hS0 hS1 hre
    have hz2_eq : eZ m (r * (2 * ((1 : ℕ) : ZMod m)))
        = eZ m (r * ((1 : ℕ) : ZMod m)) * eZ m (r * ((1 : ℕ) : ZMod m)) := by
      rw [← eZ_add]; congr 1; ring
    have hz2_re : (eZ m (r * (2 * ((1 : ℕ) : ZMod m)))).re
        = 2 * ((eZ m (r * ((1 : ℕ) : ZMod m))).re) ^ 2 - 1 := by
      rw [hz2_eq, Complex.mul_re]
      have hu := eZ_unit (r * ((1 : ℕ) : ZMod m))
      nlinarith
    rw [hz2_re, ← hre]
    exact Erdos811TrigFree.weight_majorant S hS0 hS1
  obtain ⟨ε, hε, hineq⟩ := twoLayer_fourier_ineq (by omega) hm_def heven hs1_odd hs1_ne
    (by norm_num : (0 : ℝ) ≤ 7 / 9) (by norm_num : (0 : ℝ) ≤ 1 / 9)
    (by norm_num : (0 : ℝ) ≤ 4 / 3 - 7 / 9 - 1 / 9)
    hmaj f hf
  dsimp only at hineq
  have hm_real : (m : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
    have h2m : 2 * m = q * (q - 1) := by
      obtain ⟨t, ht⟩ := Nat.even_mul_pred_self q
      rw [hm_eq]; omega
    have h2mR : (2 : ℝ) * (m : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
      have h1 : 1 ≤ q := by omega
      have : ((2 * m : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) := by exact_mod_cast h2m
      push_cast [h1] at this
      exact this
    linarith
  have hqR : (16 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  rcases hε with rfl | rfl
  · simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, mul_one] at hineq
    have hL_nn : 0 ≤ (2 - 4 / 3) * (q : ℝ) - 2 * (q : ℝ) ^ 2 / (m : ℝ) := by
      rw [hm_real]; field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; nlinarith
    have hsq := mul_self_le_mul_self hL_nn hineq
    have hA_nn : 0 ≤ 2 - 4 / (m : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by nlinarith
      have : 4 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr this
      linarith
    have hB_nn : 0 ≤ (q : ℝ) + 4 - (q : ℝ) ^ 2 / (m : ℝ) := by
      rw [hm_real]; field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; nlinarith
    have hR_sq : (Real.sqrt (2 - 4 / (m : ℝ)) * Real.sqrt ((q : ℝ) + 4 - (q : ℝ) ^ 2 / (m : ℝ))) *
        (Real.sqrt (2 - 4 / (m : ℝ)) * Real.sqrt ((q : ℝ) + 4 - (q : ℝ) ^ 2 / (m : ℝ)))
        = (2 - 4 / (m : ℝ)) * ((q : ℝ) + 4 - (q : ℝ) ^ 2 / (m : ℝ)) := by
      calc _ = (Real.sqrt (2 - 4 / (m : ℝ))) ^ 2 * (Real.sqrt ((q : ℝ) + 4 - (q : ℝ) ^ 2 / (m : ℝ))) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    rw [hR_sq, hm_real] at hsq
    have hcleared : 2 * (q : ℝ) ^ 3 * ((q : ℝ) - 7) ^ 2
        ≤ 9 * ((q : ℝ) ^ 2 - (q : ℝ) - 4) * ((q : ℝ) ^ 2 + (q : ℝ) - 4) := by
      have hden : 0 < (9 / 2 : ℝ) * (q : ℝ) * ((q : ℝ) - 1) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hden)
      have hL_id : (9 / 2 : ℝ) * (q : ℝ) * ((q : ℝ) - 1) ^ 2 *
          (((2 - 4 / 3) * (q : ℝ) - 2 * (q : ℝ) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)) *
           ((2 - 4 / 3) * (q : ℝ) - 2 * (q : ℝ) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)))
          = 2 * (q : ℝ) ^ 3 * ((q : ℝ) - 7) ^ 2 := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; ring
      have hR_id : (9 / 2 : ℝ) * (q : ℝ) * ((q : ℝ) - 1) ^ 2 *
          ((2 - 4 / ((q : ℝ) * ((q : ℝ) - 1) / 2)) *
           ((q : ℝ) + 4 - (q : ℝ) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)))
          = 9 * ((q : ℝ) ^ 2 - (q : ℝ) - 4) * ((q : ℝ) ^ 2 + (q : ℝ) - 4) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; ring
      linarith
    exact not_lt_of_ge hcleared (Erdos811TrigFree.final_3b_eps0 (q : ℝ) hqR)
  · have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have : 1 ≤ q := by omega
      push_cast [this]; rfl
    simp only [hq1, Nat.cast_one, sub_self, mul_zero, add_zero] at hineq
    have hL_nn : 0 ≤ (2 - 4 / 3) * ((q : ℝ) - 1) - 2 * ((q : ℝ) - 1) ^ 2 / (m : ℝ) := by
      rw [hm_real]; field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; nlinarith
    have hsq := mul_self_le_mul_self hL_nn hineq
    have hA_nn : 0 ≤ 2 - 4 / (m : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by nlinarith
      have : 4 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr this
      linarith
    have hB_nn : 0 ≤ ((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / (m : ℝ) := by
      rw [hm_real]; field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; nlinarith
    have hR_sq : (Real.sqrt (2 - 4 / (m : ℝ)) * Real.sqrt (((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / (m : ℝ))) *
        (Real.sqrt (2 - 4 / (m : ℝ)) * Real.sqrt (((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / (m : ℝ)))
        = (2 - 4 / (m : ℝ)) * (((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / (m : ℝ)) := by
      calc _ = (Real.sqrt (2 - 4 / (m : ℝ))) ^ 2 *
                 (Real.sqrt (((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / (m : ℝ))) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    rw [hR_sq, hm_real] at hsq
    have hcleared : 2 * ((q : ℝ) - 1) ^ 2 * ((q : ℝ) - 6) ^ 2
        ≤ 9 * ((q : ℝ) ^ 2 - (q : ℝ) - 4) * ((q : ℝ) - 2) := by
      have hden : 0 < (9 / 2 : ℝ) * (q : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hden)
      have hL_id : (9 / 2 : ℝ) * (q : ℝ) ^ 2 *
          (((2 - 4 / 3) * ((q : ℝ) - 1) - 2 * ((q : ℝ) - 1) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)) *
           ((2 - 4 / 3) * ((q : ℝ) - 1) - 2 * ((q : ℝ) - 1) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)))
          = 2 * ((q : ℝ) - 1) ^ 2 * ((q : ℝ) - 6) ^ 2 := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; ring
      have hR_id : (9 / 2 : ℝ) * (q : ℝ) ^ 2 *
          ((2 - 4 / ((q : ℝ) * ((q : ℝ) - 1) / 2)) *
           (((q : ℝ) - 1) - ((q : ℝ) - 1) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) / 2)))
          = 9 * ((q : ℝ) ^ 2 - (q : ℝ) - 4) * ((q : ℝ) - 2) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]
      linarith
    exact not_lt_of_ge hcleared (Erdos811TrigFree.final_3b_eps1 (q : ℝ) hqR)

/-- Transport `twoLayerLab m s1` onto `Fin (2 * m + 1)` with labels in `Fin m`. -/
theorem twoLayer_base_exists {m s1 q : ℕ} (hm : 2 ≤ m) (heven : Even m) (hs1 : Odd s1)
    (hno : ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom (twoLayerLab m s1)) :
    ∃ C : TopEdgeLabeling (Fin (2 * m + 1)) (Fin m),
      IsBalancedDeg C 2 ∧ ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  have : NeZero m := ⟨by omega⟩
  let eZ : Fin m ≃ ZMod m := (ZMod.finEquiv m).toEquiv
  let eLayer : Fin (2 * m) ≃ ZMod m × Bool :=
    { toFun := fun i =>
        if h : i.val < m then (eZ ⟨i.val, h⟩, false)
        else (eZ ⟨i.val - m, by omega⟩, true)
      invFun := fun p =>
        match p.2 with
        | false => ⟨(eZ.symm p.1).val, by have := (eZ.symm p.1).isLt; omega⟩
        | true  => ⟨(eZ.symm p.1).val + m, by have := (eZ.symm p.1).isLt; omega⟩
      left_inv := fun i => by
        by_cases h : i.val < m
        · simp only [dite_eq_left h, Equiv.symm_apply_apply]
        · simp only [dite_eq_right h, Equiv.symm_apply_apply]; ext; dsimp; omega
      right_inv := fun ⟨x, b⟩ => by
        cases b
        · have hlt : (eZ.symm x).val < m := (eZ.symm x).isLt
          simp only [dite_eq_left hlt, Fin.eta, Equiv.apply_symm_apply]
        · have hge : ¬ ((eZ.symm x).val + m < m) := by omega
          simp only [dite_eq_right hge]
          have hsub : (⟨(eZ.symm x).val + m - m, by omega⟩ : Fin m) = eZ.symm x := by
            ext; dsimp; omega
          rw [hsub, Equiv.apply_symm_apply] }
  let eV : Fin (2 * m + 1) ≃ Option (ZMod m × Bool) :=
    finSuccEquivLast.trans (Equiv.optionCongr eLayer)
  let eK : ZMod m ≃ Fin m := eZ.symm
  let C0 : TopEdgeLabeling (Option (ZMod m × Bool)) (Fin m) := (twoLayerLab m s1).compRight eK
  have hbal0 : IsBalancedDeg C0 2 := by
    intro k v
    have heq : (C0.labelGraph k).neighborSet v
        = ((twoLayerLab m s1).labelGraph (eK.symm k)).neighborSet v := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj, C0,
        EdgeLabeling.compRight_get]
      constructor
      · rintro ⟨hne, hc⟩; exact ⟨hne, by rw [← hc, Equiv.symm_apply_apply]⟩
      · rintro ⟨hne, hc⟩; exact ⟨hne, by rw [hc, Equiv.apply_symm_apply]⟩
    rw [heq]
    exact twoLayerLab_isBalancedDeg hm heven hs1 (eK.symm k) v
  have hno0 : ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C0 := by
    intro f hf
    apply hno f
    intro e1 e2 heq
    apply hf
    exact congrArg eK heq
  exact ⟨C0.pullback eV.toEmbedding,
    transport_isBalancedDeg eV C0 2 hbal0,
    transport_noRainbow eV C0 hno0⟩

/-- Helper: `q.choose 2` is even whenever `q % 4 = 0 ∨ q % 4 = 1`. -/
lemma choose_two_even_of_mod_four {q : ℕ} (hq4 : q % 4 = 0 ∨ q % 4 = 1) :
    Even (q.choose 2) := by
  rw [Nat.choose_two_right]
  rcases hq4 with h0 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k := ⟨q / 4, by omega⟩
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k =>
      refine ⟨(k + 1) * (4 * (k + 1) - 1), ?_⟩
      have h1 : 4 * (k + 1) * (4 * (k + 1) - 1) = 2 * (2 * ((k + 1) * (4 * (k + 1) - 1))) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 1 := ⟨q / 4, by omega⟩
    refine ⟨k * (4 * k + 1), ?_⟩
    have h1 : (4 * k + 1) * (4 * k + 1 - 1) = 2 * (2 * (k * (4 * k + 1))) := by
      have : 4 * k + 1 - 1 = 4 * k := by omega
      rw [this]; ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega)]; ring

/-- Complete analytic even-$m$ resolution for ALL `q ≥ 12` with `q ≡ 0, 1 (mod 4)`. -/
theorem not_hasRainbowProperty_even_m_ge_12 {q : ℕ} (hq : 12 ≤ q)
    (hq4 : q % 4 = 0 ∨ q % 4 = 1) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  have heven := choose_two_even_of_mod_four hq4
  have hm2 : 2 ≤ q.choose 2 := by
    rw [Nat.choose_two_right]
    have : 12 * 11 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
    omega
  by_cases h16 : 16 ≤ q
  · obtain ⟨C0, hbal0, hno0⟩ := twoLayer_base_exists hm2 heven ⟨0, rfl⟩ (twoLayer_noRainbow_3b h16 heven)
    exact not_hasRainbowProperty_of_base (by omega) (by omega) rfl C0 hbal0 hno0
  · -- Remaining values: q ∈ {12, 13}
    have hq_cases : q = 12 ∨ q = 13 := by omega
    have hm4 : q.choose 2 % 4 = 2 := by
      rcases hq_cases with rfl | rfl <;> decide
    have hs1_odd : Odd (q.choose 2 / 2) := ⟨q.choose 2 / 4, by omega⟩
    obtain ⟨C0, hbal0, hno0⟩ :=
      twoLayer_base_exists hm2 heven hs1_odd (twoLayer_noRainbow_3a (by omega) hm4)
    exact not_hasRainbowProperty_of_base (by omega) (by omega) rfl C0 hbal0 hno0

end FourierObstruction

end Erdos811
