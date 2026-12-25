import Init
import RigiditySemiring

/-!
# Regime II: Ultrametric Curvature-Dominance, Exact Hensel Hypothesis Table, and Arithmetic Specialisations

Formalises the ultrametric / non-Archimedean half of the Universal Curvature–Rigidity
Master Theorem via the exact typed gauge `padicTropGauge p : RingGauge ℤ TropTarget`:

1. Prime arithmetic & exact `p`-adic valuation `valP p n`, proved multiplicative and
   ultrametric, inducing the typed homomorphism `padicTropGauge p` into `TropTarget`.
2. Exact Hensel Hypothesis Table (`ValSlopeMap`, `UnitSecantMap`, `CurvatureDominant`, `CosetLinear`):
   - `valSlope_iff_padicTropGauge`: `ValSlopeMap` is literally a shifted `padicTropGauge`-isometry
   - `curvature_dominant_implies_unit_secant`, `unit_secant_implies_val_slope`
   - `p2_curvature_dominant_iff_unit_secant` (exact `iff` at `p = 2`)
   - `p3_cubic_unit_secant_not_curvature_dominant` (`x + x^3` at `p = 3`)
   - Constructive finite pigeonhole `fin_injective_surjective`
   - Theorem H1 (`val_slope_hensel_bijection_unique`): constructive unique lifting from `ValSlopeMap` alone
   - Theorem H2 (`val_slope_digit_bijection`, `digit_bijection_linear_p2`, `digit_bijection_linear_p3`,
     `val_slope_coset_linear_p2`, `val_slope_coset_linear_p3`)
   - Theorem H3 (`coset_linear_newton_hensel`, `curvature_dominant_implies_coset_linear`)
   - Counterexample H3 (`p5_nonlinear_val_slope_refutes_linear_update`): explicit `p = 5`
     non-polynomial `ValSlopeMap` with non-linear digit bijection `[0, 1, 2, 4, 3]`.
3. Pure-`Init` integer polynomials `IPoly`, exact Taylor curvature (`IPoly.taylor_curvature`),
   automatic polynomial coset linearity for `k ≥ W + 1` (`IPoly.val_slope_coset_linear_ge_W_succ`),
   and exact division-free Ruffini/Newton divided differences `IPoly.divDiffPoly`.
4. Exact typed specialisations:
   - Global arbitrary-degree nonlinear `p`-adic isometries `x + p^s x^d` (`d ≥ 2, s ≥ 1`)
   - Iteration curvature-collision threshold (`s ≥ 1` exact `iff` + `s = 0` odd-prime counterexample)
   - Binary displacement tree-fork closure & coset `CurvatureDominant` lift
   - Reversed Laguerre mixed-difference 2-adic parity dichotomy (exact `iff` + even/odd `S` controls)
   - Power-of-two Bessel divided-difference 2-adic dichotomy (exact `popcount`/Legendre proof +
     dyadic `CurvatureDominant` lift + non-dyadic `n = 2b - d` gap obstruction).
-/

namespace UnivCurvRigidity

/-! ## Section 1: Prime arithmetic, `valP`, and the typed gauge `padicTropGauge` -/

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_2 : IsPrime 2 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega⟩

theorem isPrime_3 : IsPrime 3 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  rcases hd with ⟨q, hq⟩
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega⟩

theorem isPrime_5 : IsPrime 5 := ⟨by omega, fun d hd => by
  have hle := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  rcases hd with ⟨q, hq⟩
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega⟩

theorem gcd_eq_one_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  cases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with
  | inl h1 => exact h1
  | inr hp_eq =>
    have hd : p ∣ a := by rw [← hp_eq]; exact Nat.gcd_dvd_right p a
    exact False.elim (hnd hd)

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := gcd_eq_one_of_not_dvd hp ha
    have hd : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) h
    rw [Nat.gcd_mul_right p b a, hcop, Nat.one_mul] at hd
    exact hd

theorem nat_dvd_natAbs_iff_int_dvd {p : Nat} {a : Int} :
    p ∣ a.natAbs ↔ (p : Int) ∣ a := by
  constructor
  · intro ⟨q, hq⟩
    have hqi : (a.natAbs : Int) = (p : Int) * (q : Int) := by
      have := congrArg Int.ofNat hq
      simpa [Int.natCast_mul] using this
    cases Int.natAbs_eq a with
    | inl hx => exact ⟨(q : Int), by rw [hx, hqi]⟩
    | inr hx => exact ⟨-(q : Int), by rw [Int.mul_neg, ← hqi, ← hx]⟩
  · intro ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    have hna := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
    exact hna

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    have := nat_dvd_natAbs_iff_int_dvd.2 h
    rw [Int.natAbs_mul] at this
    exact this
  cases prime_dvd_mul hp hnat with
  | inl ha => exact Or.inl (nat_dvd_natAbs_iff_int_dvd.1 ha)
  | inr hb => exact Or.inr (nat_dvd_natAbs_iff_int_dvd.1 hb)

theorem prime_not_dvd_mul_int {p : Nat} (hp : IsPrime p) {a b : Int}
    (ha : ¬ ((p : Int) ∣ a)) (hb : ¬ ((p : Int) ∣ b)) : ¬ ((p : Int) ∣ a * b) := by
  intro h
  cases prime_dvd_mul_int hp h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem prime_not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ ((p : Int) ∣ 1) := by
  intro h
  have hnat : p ∣ (1 : Int).natAbs := nat_dvd_natAbs_iff_int_dvd.2 h
  have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hnat
  have hp2 := hp.1
  omega

def valPAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % p = 0 then 1 + valPAux p fuel (n / p) else 0

def valP (p n : Nat) : Nat := valPAux p n n

private theorem valPAux_eq_of_ge {p fuel1 fuel2 n : Nat} (hp : 2 ≤ p)
    (h1 : n ≤ fuel1) (h2 : n ≤ fuel2) (hn : 0 < n) :
    valPAux p fuel1 n = valPAux p fuel2 n := by
  induction fuel1 generalizing fuel2 n with
  | zero => omega
  | succ f1 ih =>
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      simp only [valPAux]
      split
      · have hlt_n : n / p < n := Nat.div_lt_self hn (by omega)
        have hpos : 0 < n / p := by
          have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
          cases hq : n / p with
          | zero => rw [hq, Nat.mul_zero] at hdm; omega
          | succ _ => omega
        rw [ih (fuel2 := f2) (n := n / p) (by omega) (by omega) hpos]
      · rfl

theorem valP_zero (p : Nat) : valP p 0 = 0 := rfl

theorem valP_of_not_dvd {p n : Nat} (h : n % p ≠ 0) : valP p n = 0 := by
  cases n with
  | zero => exact False.elim (h (Nat.zero_mod p))
  | succ n => simp [valP, valPAux, h]

theorem valP_p_mul {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) : valP p (p * n) = valP p n + 1 := by
  unfold valP
  cases hm : p * n with
  | zero =>
    have := Nat.mul_pos (by omega : 0 < p) hn
    omega
  | succ f =>
    simp only [valPAux]
    have hdiv : (f + 1) % p = 0 := by rw [← hm, Nat.mul_mod_right]
    have hq : (f + 1) / p = n := by rw [← hm, Nat.mul_div_cancel_left n (by omega)]
    simp only [hdiv, ↓reduceIte, hq]
    have hle : n ≤ f := by
      have h2n : 2 * n ≤ p * n := Nat.mul_le_mul_right n hp
      omega
    rw [valPAux_eq_of_ge hp hle (Nat.le_refl n) hn]
    omega

theorem valP_pow_mul_coprime {p : Nat} (hp : 2 ≤ p) :
    ∀ n : Nat, 0 < n → ∃ m : Nat, ¬ (p ∣ m) ∧ n = p ^ valP p n * m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hmod : n % p = 0
    · have hd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hd with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        cases k with
        | zero => simp at hk; omega
        | succ _ => omega
      have hk_lt : k < n := by
        have h2k : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp
        omega
      rcases ih k hk_lt hk_pos with ⟨m, hm_nd, hm_eq⟩
      have hv : valP p n = valP p k + 1 := by rw [hk, valP_p_mul hp hk_pos]
      refine ⟨m, hm_nd, ?_⟩
      rw [hv, Nat.pow_succ, Nat.mul_comm (p ^ valP p k) p, Nat.mul_assoc, ← hm_eq, ← hk]
    · refine ⟨n, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd), ?_⟩
      rw [valP_of_not_dvd hmod, Nat.pow_zero, Nat.one_mul]

theorem valP_of_pow_mul_not_dvd {p k m : Nat} (hp : 2 ≤ p) (hm : ¬ p ∣ m) :
    valP p (p ^ k * m) = k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact valP_of_not_dvd (fun h => hm (Nat.dvd_of_mod_eq_zero h))
  | succ k ih =>
    have hm_pos : 0 < m := by
      cases m with
      | zero => exact False.elim (hm (Nat.dvd_zero p))
      | succ _ => omega
    have hpos : 0 < p ^ k * m := Nat.mul_pos (Nat.pow_pos (by omega)) hm_pos
    have heq : p ^ (k + 1) * m = p * (p ^ k * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    rw [heq, valP_p_mul hp hpos, ih]

theorem valP_pow {p k : Nat} (hp : 2 ≤ p) : valP p (p ^ k) = k := by
  have h1 : p ^ k = p ^ k * 1 := (Nat.mul_one _).symm
  rw [h1]
  exact valP_of_pow_mul_not_dvd hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)

theorem valP_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    valP p (a * b) = valP p a + valP p b := by
  rcases valP_pow_mul_coprime hp.1 a ha with ⟨ma, hma, ha_eq⟩
  rcases valP_pow_mul_coprime hp.1 b hb with ⟨mb, hmb, hb_eq⟩
  have hnd : ¬ p ∣ ma * mb := fun h => by
    cases prime_dvd_mul hp h with
    | inl h1 => exact hma h1
    | inr h2 => exact hmb h2
  have hprod : a * b = p ^ (valP p a + valP p b) * (ma * mb) := by
    conv => lhs; rw [ha_eq, hb_eq]
    rw [Nat.pow_add]
    calc p ^ valP p a * ma * (p ^ valP p b * mb)
        = p ^ valP p a * (ma * (p ^ valP p b * mb)) := Nat.mul_assoc ..
      _ = p ^ valP p a * (p ^ valP p b * (ma * mb)) := by
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm ma (p ^ valP p b), Nat.mul_assoc]
      _ = (p ^ valP p a * p ^ valP p b) * (ma * mb) := (Nat.mul_assoc ..).symm
  rw [hprod, valP_of_pow_mul_not_dvd hp.1 hnd]

theorem powP_dvd_iff_le_valP {p n k : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ k ∣ n ↔ k ≤ valP p n := by
  rcases valP_pow_mul_coprime hp n hn with ⟨m, hm, hEq⟩
  constructor
  · intro ⟨q, hq⟩
    by_cases hle : k ≤ valP p n
    · exact hle
    · have hdiff : k = valP p n + (k - valP p n) := by omega
      rw [hdiff, Nat.pow_add, Nat.mul_assoc] at hq
      have h1 : p ^ valP p n * m = p ^ valP p n * (p ^ (k - valP p n) * q) := hEq.symm.trans hq
      have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a := p) (n := valP p n) (by omega)) h1
      have hpd : p ∣ p ^ (k - valP p n) := by
        cases hsub : k - valP p n with
        | zero => omega
        | succ d => exact ⟨p ^ d, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      rcases hpd with ⟨t, ht⟩
      exact False.elim (hm ⟨t * q, by rw [h2, ht, Nat.mul_assoc]⟩)
  · intro hle
    have hdiff : k + (valP p n - k) = valP p n := by omega
    refine ⟨p ^ (valP p n - k) * m, ?_⟩
    rw [← Nat.mul_assoc, ← Nat.pow_add, hdiff]
    exact hEq

theorem powP_dvd_int_iff {p k : Nat} (hp : 2 ≤ p) {a : Int} (ha : a ≠ 0) :
    ((p ^ k : Nat) : Int) ∣ a ↔ k ≤ valP p a.natAbs := by
  rw [← nat_dvd_natAbs_iff_int_dvd]
  exact powP_dvd_iff_le_valP hp (Int.natAbs_pos.2 ha)

theorem valP_int_add_ge_min {p : Nat} (hp : 2 ≤ p) {a b : Int}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    min (valP p a.natAbs) (valP p b.natAbs) ≤ valP p (a + b).natAbs := by
  let k := min (valP p a.natAbs) (valP p b.natAbs)
  have hda : ((p ^ k : Nat) : Int) ∣ a := (powP_dvd_int_iff hp ha).2 (Nat.min_le_left ..)
  have hdb : ((p ^ k : Nat) : Int) ∣ b := (powP_dvd_int_iff hp hb).2 (Nat.min_le_right ..)
  rcases hda with ⟨qa, hqa⟩
  rcases hdb with ⟨qb, hqb⟩
  have hdab : ((p ^ k : Nat) : Int) ∣ a + b := ⟨qa + qb, by rw [Int.mul_add, ← hqa, ← hqb]⟩
  exact (powP_dvd_int_iff hp hab).1 hdab

/-! ### Exact typed homomorphism: `padicTropGauge p : RingGauge ℤ TropTarget` -/

def padicTropGauge (p : Nat) (hp : IsPrime p) :
    RingGauge intOrderedDomain.toCommRing TropTarget.rigiditySemiring where
  eval := fun x => if x = 0 then none else some (-(valP p x.natAbs : Int))
  map_zero := rfl
  map_one := by
    have h1 : (1 : Int) ≠ 0 := by omega
    simp only [intOrderedDomain, h1, ↓reduceIte]
    have hv : valP p 1 = 0 := valP_of_not_dvd (by
      have hp2 := hp.1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have h1n : (1 : Int).natAbs = 1 := rfl
    rw [h1n, hv]
    rfl
  map_neg := fun x => by
    change (if -x = 0 then none else some (-(valP p (-x).natAbs : Int))) =
           (if x = 0 then none else some (-(valP p x.natAbs : Int)))
    by_cases hx : x = 0
    · rw [hx]; rfl
    · have hnx : -x ≠ 0 := by omega
      simp only [hx, hnx, ↓reduceIte, Int.natAbs_neg]
  map_mul := fun x y => by
    change (if x * y = 0 then none else some (-(valP p (x * y).natAbs : Int))) =
           TropTarget.tmul (if x = 0 then none else some (-(valP p x.natAbs : Int)))
                           (if y = 0 then none else some (-(valP p y.natAbs : Int)))
    by_cases hx : x = 0
    · rw [hx, Int.zero_mul]; rfl
    · by_cases hy : y = 0
      · subst hy
        simp only [hx, Int.mul_zero, ↓reduceIte, TropTarget.tmul]
      · have hxy : x * y ≠ 0 := Int.mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceIte, TropTarget.tmul]
        rw [Int.natAbs_mul, valP_mul hp (Int.natAbs_pos.2 hx) (Int.natAbs_pos.2 hy)]
        congr 1; omega
  map_add_le := fun x y => by
    change TropTarget.tle
      (if x + y = 0 then none else some (-(valP p (x + y).natAbs : Int)))
      (TropTarget.tadd (if x = 0 then none else some (-(valP p x.natAbs : Int)))
                       (if y = 0 then none else some (-(valP p y.natAbs : Int))))
    by_cases hxy : x + y = 0
    · simp [hxy, TropTarget.tle]
    · by_cases hx : x = 0
      · subst hx
        simp only [Int.zero_add, ↓reduceIte, TropTarget.tadd]
        cases hval : (if y = 0 then none else some (-(valP p y.natAbs : Int))) <;> simp [TropTarget.tle]
      · by_cases hy : y = 0
        · subst hy
          simp only [Int.add_zero, ↓reduceIte, TropTarget.tadd]
          cases hval : (if x = 0 then none else some (-(valP p x.natAbs : Int))) <;> simp [TropTarget.tle]
        · simp only [hxy, hx, hy, ↓reduceIte, TropTarget.tadd, TropTarget.tle]
          have hmin := valP_int_add_ge_min hp.1 hx hy hxy
          omega

theorem valP_int_add_of_lt {p : Nat} (hp : IsPrime p) {a b : Int}
    (ha : a ≠ 0) (hb : b ≠ 0) (hlt : valP p a.natAbs < valP p b.natAbs) :
    a + b ≠ 0 ∧ valP p (a + b).natAbs = valP p a.natAbs := by
  let N := padicTropGauge p hp
  have hst := N.idempotent_target_strong_triangle TropTarget.trop_is_idempotent
  have hltG : TropTarget.rigiditySemiring.lt (N.eval b) (N.eval a) := by
    dsimp [N, padicTropGauge, RigiditySemiring.lt, TropTarget.rigiditySemiring, TropTarget.tle]
    simp only [ha, hb, ↓reduceIte]
    exact ⟨by omega, fun h => by injection h with h'; omega⟩
  have heq := N.strong_triangle_sharp_dominance hst hltG
  dsimp [N, padicTropGauge, intOrderedDomain] at heq
  simp only [ha, ↓reduceIte] at heq
  by_cases hab : a + b = 0
  · simp [hab] at heq
  · simp only [hab, ↓reduceIte] at heq
    injection heq with h'
    exact ⟨hab, by omega⟩

theorem valP_int_add_of_dvd {p : Nat} (hp : IsPrime p) {a b : Int}
    (ha : a ≠ 0) (hdvd : ((p ^ (valP p a.natAbs + 1) : Nat) : Int) ∣ b) :
    a + b ≠ 0 ∧ valP p (a + b).natAbs = valP p a.natAbs := by
  by_cases hb : b = 0
  · subst hb; simp [ha]
  · have hlt : valP p a.natAbs < valP p b.natAbs := by
      have hge := (powP_dvd_int_iff hp.1 hb).1 hdvd
      omega
    exact valP_int_add_of_lt hp ha hb hlt

/-! ## Section 2: Exact Hensel Hypothesis Table (`ValSlopeMap`, `UnitSecantMap`, `CurvatureDominant`, `CosetLinear`) -/

/-- Exact shifted `p`-adic valuation isometry. -/
def ValSlopeMap (p W : Nat) (H : Int → Int) : Prop :=
  ∀ x y : Int, x ≠ y → H x ≠ H y ∧ valP p (H x - H y).natAbs = W + valP p (x - y).natAbs

/-- Exact integer unit-secant divisibility (`p^W (x - y) q` with `p ∤ q`). -/
def UnitSecantMap (p W : Nat) (H : Int → Int) : Prop :=
  ∀ x y : Int, x ≠ y → ∃ q : Int, H x - H y = ((p ^ W : Nat) : Int) * (x - y) * q ∧ ¬ ((p : Int) ∣ q)

/-- Uniform curvature-dominance: at each `x`, there is a scale-independent unit slope `u`
    (`p ∤ u`) such that all higher curvature `κ` is `p`-divisible across every step `d`. -/
def CurvatureDominant (p W : Nat) (H : Int → Int) : Prop :=
  ∀ x : Int, ∃ u : Int, ¬ ((p : Int) ∣ u) ∧
    ∀ d : Int, ∃ κ : Int, H (x + d) - H x = ((p ^ W : Nat) : Int) * d * (u + κ) ∧ ((p : Int) ∣ κ)

/-- Coset linearity mod `p`: at every basepoint `z` and level `k`, the digit map is linear. -/
def CosetLinear (p W : Nat) (H : Int → Int) : Prop :=
  ∀ (z : Int) (k : Nat), ∃ c : Int, ¬ ((p : Int) ∣ c) ∧
    ∀ t : Int, ((p ^ (W + k + 1) : Nat) : Int) ∣
      (H (z + ((p ^ k : Nat) : Int) * t) - H z - ((p ^ (W + k) : Nat) : Int) * c * t)

/-- `ValSlopeMap` is literally a shifted `padicTropGauge`-isometry. -/
theorem valSlope_iff_padicTropGauge {p W : Nat} (hp : IsPrime p) (H : Int → Int) :
    ValSlopeMap p W H ↔
      ∀ x y : Int, (padicTropGauge p hp).eval (H x - H y) =
        TropTarget.tmul (some (-(W : Int))) ((padicTropGauge p hp).eval (x - y)) := by
  constructor
  · intro hvs x y
    dsimp [padicTropGauge]
    by_cases hxy : x = y
    · subst hxy
      have h0 : x - x = 0 := Int.sub_self x
      have hH0 : H x - H x = 0 := Int.sub_self (H x)
      simp only [h0, hH0, ↓reduceIte, TropTarget.tmul]
    · have ⟨hHne, hveq⟩ := hvs x y hxy
      have hxy0 : x - y ≠ 0 := by omega
      have hH0 : H x - H y ≠ 0 := by omega
      simp only [hxy0, hH0, ↓reduceIte, TropTarget.tmul]
      congr 1; omega
  · intro hG x y hxy
    have h := hG x y
    dsimp [padicTropGauge] at h
    have hxy0 : x - y ≠ 0 := by omega
    simp only [hxy0, ↓reduceIte, TropTarget.tmul] at h
    by_cases hH0 : H x - H y = 0
    · simp only [hH0, ↓reduceIte] at h
      cases h
    · simp only [hH0, ↓reduceIte] at h
      injection h with h'
      exact ⟨by omega, by omega⟩

theorem curvature_dominant_implies_unit_secant {p W : Nat} (hp : IsPrime p) {H : Int → Int}
    (hcd : CurvatureDominant p W H) : UnitSecantMap p W H := by
  intro x y hxy
  rcases hcd y with ⟨u, hu_nd, hstep⟩
  rcases hstep (x - y) with ⟨κ, hκ_eq, hκ_dvd⟩
  have hadd : y + (x - y) = x := by omega
  rw [hadd] at hκ_eq
  refine ⟨u + κ, hκ_eq, ?_⟩
  -- Derived directly via `valP_int_add_of_dvd` (i.e. `strong_triangle_sharp_dominance` in `TropTarget`)
  have hu0 : u ≠ 0 := fun e => hu_nd (by rw [e]; exact Int.dvd_zero _)
  have hvu : valP p u.natAbs = 0 := by
    apply valP_of_not_dvd
    intro hm
    exact hu_nd (nat_dvd_natAbs_iff_int_dvd.1 (Nat.dvd_of_mod_eq_zero hm))
  have hκp : ((p ^ (valP p u.natAbs + 1) : Nat) : Int) ∣ κ := by
    rw [hvu, Nat.zero_add, Nat.pow_one]
    exact hκ_dvd
  have ⟨hsum0, hvsum⟩ := valP_int_add_of_dvd hp hu0 hκp
  intro hdvd
  have hge : 1 ≤ valP p (u + κ).natAbs := by
    have h1 : ((p ^ 1 : Nat) : Int) ∣ u + κ := by simpa [Nat.pow_one] using hdvd
    exact (powP_dvd_int_iff hp.1 hsum0).1 h1
  omega

theorem unit_secant_implies_val_slope {p W : Nat} (hp : IsPrime p) {H : Int → Int}
    (hus : UnitSecantMap p W H) : ValSlopeMap p W H := by
  intro x y hxy
  rcases hus x y hxy with ⟨q, hq, hqnd⟩
  have hpW : ((p ^ W : Nat) : Int) ≠ 0 := by
    have : 0 < p ^ W := Nat.pow_pos (by have := hp.1; omega)
    omega
  have hxy0 : x - y ≠ 0 := by omega
  have hq0 : q ≠ 0 := fun e => hqnd (by rw [e]; exact Int.dvd_zero _)
  have hdiff0 : H x - H y ≠ 0 := by
    rw [hq]
    exact Int.mul_ne_zero (Int.mul_ne_zero hpW hxy0) hq0
  refine ⟨by omega, ?_⟩
  have hna := congrArg Int.natAbs hq
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at hna
  have hvq : valP p q.natAbs = 0 := valP_of_not_dvd (fun hm =>
    hqnd (nat_dvd_natAbs_iff_int_dvd.1 (Nat.dvd_of_mod_eq_zero hm)))
  rw [hna,
      valP_mul hp (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) (Int.natAbs_pos.2 hxy0))
                  (Int.natAbs_pos.2 hq0),
      valP_mul hp (Nat.pow_pos (by have := hp.1; omega)) (Int.natAbs_pos.2 hxy0),
      valP_pow hp.1, hvq, Nat.add_zero]

theorem curvature_dominant_implies_val_slope {p W : Nat} (hp : IsPrime p) {H : Int → Int}
    (hcd : CurvatureDominant p W H) : ValSlopeMap p W H :=
  unit_secant_implies_val_slope hp (curvature_dominant_implies_unit_secant hp hcd)

theorem curvature_dominant_implies_coset_linear {p W : Nat} {H : Int → Int}
    (hcd : CurvatureDominant p W H) : CosetLinear p W H := by
  intro z k
  rcases hcd z with ⟨u, hu_nd, hstep⟩
  refine ⟨u, hu_nd, fun t => ?_⟩
  rcases hstep (((p ^ k : Nat) : Int) * t) with ⟨κ, hκ_eq, ⟨r, hr⟩⟩
  refine ⟨t * r, ?_⟩
  have hpow1 : ((p ^ (W + k) : Nat) : Int) = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) := by
    rw [Nat.pow_add, Int.natCast_mul]
  have hpow2 : ((p ^ (W + k + 1) : Nat) : Int) =
      ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * (p : Int) := by
    rw [Nat.pow_succ, Nat.pow_add, Int.natCast_mul, Int.natCast_mul]
  rw [hκ_eq, hr, hpow1, hpow2]
  have h1 : ((p ^ W : Nat) : Int) * (((p ^ k : Nat) : Int) * t) * u =
      ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * u * t := by
    calc ((p ^ W : Nat) : Int) * (((p ^ k : Nat) : Int) * t) * u
        = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * t * u := by rw [← Int.mul_assoc]
      _ = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * (t * u) := Int.mul_assoc ..
      _ = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * (u * t) := by rw [Int.mul_comm t u]
      _ = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * u * t := (Int.mul_assoc ..).symm
  have h2 : ((p ^ W : Nat) : Int) * (((p ^ k : Nat) : Int) * t) * ((p : Int) * r) =
      ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * (p : Int) * (t * r) := by
    calc ((p ^ W : Nat) : Int) * (((p ^ k : Nat) : Int) * t) * ((p : Int) * r)
        = (((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * t) * ((p : Int) * r) := by
            rw [← Int.mul_assoc ((p ^ W : Nat) : Int) ((p ^ k : Nat) : Int) t]
      _ = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * (t * ((p : Int) * r)) := Int.mul_assoc ..
      _ = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * ((p : Int) * (t * r)) := by
            congr 1; rw [← Int.mul_assoc, Int.mul_comm t (p : Int), Int.mul_assoc]
      _ = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * (p : Int) * (t * r) :=
            (Int.mul_assoc ..).symm
  rw [Int.mul_add, h1, h2]
  omega

/-- Exact `iff` at `p = 2`: because `𝔽₂ˣ = {1}`, `CurvatureDominant 2 W` and `UnitSecantMap 2 W`
    coincide identically. -/
theorem p2_curvature_dominant_iff_unit_secant {W : Nat} (H : Int → Int) :
    CurvatureDominant 2 W H ↔ UnitSecantMap 2 W H := by
  constructor
  · exact curvature_dominant_implies_unit_secant isPrime_2
  · intro hus x
    refine ⟨1, by omega, fun d => ?_⟩
    by_cases hd : d = 0
    · subst hd
      refine ⟨0, by simp, Int.dvd_zero 2⟩
    · have hne : x + d ≠ x := by omega
      rcases hus (x + d) x hne with ⟨q, hq, hqnd⟩
      have hsub : x + d - x = d := by omega
      rw [hsub] at hq
      have heven : (2 : Int) ∣ q - 1 := by omega
      refine ⟨q - 1, ?_, heven⟩
      have h1 : 1 + (q - 1) = q := by omega
      rw [h1]; exact hq

/-- Strict separation at `p = 3`: `H(x) = x + x^3` is a global `UnitSecantMap 3 0` (and
    `ValSlopeMap 3 0`), yet NOT `CurvatureDominant 3 0`. -/
theorem p3_cubic_unit_secant_not_curvature_dominant :
    UnitSecantMap 3 0 (fun x => x + x ^ 3) ∧ ¬ CurvatureDominant 3 0 (fun x => x + x ^ 3) := by
  constructor
  · intro x y _
    refine ⟨1 + x * x + x * y + y * y, ?_, ?_⟩
    · dsimp only
      have hpow : ∀ z : Int, z ^ 3 = z * z * z := fun z => by
        simp [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hpow x, hpow y, Nat.pow_zero]
      have h1 : (1 : Int) * (x - y) * (1 + x * x + x * y + y * y) =
          (x + x * x * x) - (y + y * y * y) := by
        rw [Int.one_mul]
        calc (x - y) * (1 + x * x + x * y + y * y)
            = x * (1 + x * x + x * y + y * y) - y * (1 + x * x + x * y + y * y) := Int.sub_mul ..
          _ = (x + x * x * x) - (y + y * y * y) := by
              have hx : x * (1 + x * x + x * y + y * y) = x + x * x * x + x * x * y + x * y * y := by
                simp only [Int.mul_add, Int.mul_one, Int.mul_assoc]
              have hy : y * (1 + x * x + x * y + y * y) = y + x * x * y + x * y * y + y * y * y := by
                simp only [Int.mul_add, Int.mul_one]
                have h1' : y * (x * x) = x * x * y := Int.mul_comm ..
                have h2' : y * (x * y) = x * y * y := by
                  rw [← Int.mul_assoc, Int.mul_comm y x]
                have h3' : y * (y * y) = y * y * y := (Int.mul_assoc ..).symm
                rw [h1', h2', h3']
              rw [hx, hy]; omega
      exact h1.symm
    · intro ⟨k, hk⟩
      have h4 : 4 * (1 + x * x + x * y + y * y) = 4 + (2 * x + y) * (2 * x + y) + 3 * (y * y) := by
        have hsq : (2 * x + y) * (2 * x + y) = 4 * (x * x) + 4 * (x * y) + y * y := by
          simp only [Int.add_mul, Int.mul_add]
          have a1 : 2 * x * (2 * x) = 4 * (x * x) := by
            calc 2 * x * (2 * x) = 2 * (x * (2 * x)) := Int.mul_assoc ..
              _ = 2 * (2 * (x * x)) := by congr 1; rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
              _ = (2 * 2) * (x * x) := (Int.mul_assoc ..).symm
              _ = 4 * (x * x) := rfl
          have a2 : 2 * x * y = 2 * (x * y) := Int.mul_assoc ..
          have a3 : y * (2 * x) = 2 * (x * y) := by
            rw [Int.mul_comm y (2 * x), Int.mul_assoc]
          rw [a1, a2, a3]; omega
        rw [hsq]
        simp only [Int.mul_add, Int.mul_one]
        omega
      rw [hk] at h4
      let t := (2 * x + y) % 3
      let q := (2 * x + y) / 3
      have hrem : 2 * x + y = 3 * q + t := (Int.mul_ediv_add_emod (2 * x + y) 3).symm
      have ht_lo : 0 ≤ t := Int.emod_nonneg _ (by omega)
      have ht_hi : t < 3 := Int.emod_lt_of_pos _ (by omega)
      have htsq : (2 * x + y) * (2 * x + y) = 3 * (3 * q * q + 2 * q * t) + t * t := by
        rw [hrem]
        simp only [Int.add_mul, Int.mul_add]
        have b1 : 3 * q * (3 * q) = 3 * (3 * q * q) := by
          calc 3 * q * (3 * q) = 3 * (q * (3 * q)) := Int.mul_assoc ..
            _ = 3 * (3 * q * q) := by congr 1; rw [← Int.mul_assoc, Int.mul_comm q 3]
        have b2 : 3 * q * t = 3 * (q * t) := Int.mul_assoc ..
        have b3 : t * (3 * q) = 3 * (q * t) := by
          rw [Int.mul_comm t (3 * q), Int.mul_assoc]
        have b4 : 3 * (2 * q * t) = 3 * (q * t) + 3 * (q * t) := by
          have : 2 * q * t = q * t + q * t := by
            rw [Int.mul_assoc 2 q t]; omega
          rw [this, Int.mul_add]
        rw [b1, b2, b3, b4]; omega
      rw [htsq] at h4
      have hdiv3 : (4 + t * t) % 3 = 0 := by omega
      have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hcases with h | h | h <;> rw [h] at hdiv3 <;> omega
  · intro hcd
    rcases hcd 0 with ⟨u, hu_nd, hstep⟩
    rcases hstep 1 with ⟨κ1, h1, ⟨r1, hr1⟩⟩
    rcases hstep 3 with ⟨κ3, h3, ⟨r3, hr3⟩⟩
    simp only [Nat.pow_zero, Int.zero_add] at h1 h3
    have hpow1 : (1 : Int) ^ 3 = 1 := rfl
    have hpow3 : (3 : Int) ^ 3 = 27 := rfl
    have hpow0 : (0 : Int) ^ 3 = 0 := rfl
    rw [hpow1, hpow0, hr1] at h1
    rw [hpow3, hpow0, hr3] at h3
    omega

/-! ### Constructive finite pigeonhole on `Fin N` -/

theorem fin_injective_surjective :
    ∀ {n : Nat} (f : Fin n → Fin n), (∀ i j, f i = f j → i = j) → ∀ y : Fin n, ∃ x : Fin n, f x = y
  | 0, _, _, y => False.elim (Nat.not_lt_zero y.1 y.2)
  | n + 1, f, hinj, y => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hfl : f last = last
    · let g : Fin n → Fin n := fun i =>
        let fi := f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        have hne : fi ≠ last := fun heq => by
          have := hinj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ last (heq.trans hfl.symm)
          have hval := congrArg Fin.val this
          dsimp [last] at hval
          omega
        have hlt : fi.1 < n := by
          have hle := fi.2
          have hne_val : fi.1 ≠ n := fun hv => hne (Fin.ext hv)
          omega
        ⟨fi.1, hlt⟩
      have hginj : ∀ i j : Fin n, g i = g j → i = j := fun i j hij => by
        have hval := congrArg (fun x : Fin n => x.1) hij
        have hf : f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = f ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := Fin.ext hval
        have heq := hinj _ _ hf
        have hveq : i.1 = j.1 := congrArg (fun x : Fin (n + 1) => x.1) heq
        exact Fin.ext hveq
      by_cases hy : y = last
      · exact ⟨last, hfl.trans hy.symm⟩
      · have hylt : y.1 < n := by
          have hne_val : y.1 ≠ n := fun hv => hy (Fin.ext hv)
          have := y.2; omega
        rcases fin_injective_surjective g hginj ⟨y.1, hylt⟩ with ⟨i, hi⟩
        refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
        have hveq : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 = y.1 :=
          congrArg (fun x : Fin n => x.1) hi
        exact Fin.ext hveq
    · have hfl_lt : (f last).1 < n := by
        have hne_val : (f last).1 ≠ n := fun hv => hfl (Fin.ext hv)
        have := (f last).2; omega
      let g : Fin n → Fin n := fun i =>
        let fi := f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        if h : fi = last then
          ⟨(f last).1, hfl_lt⟩
        else
          have hlt : fi.1 < n := by
            have hne_val : fi.1 ≠ n := fun hv => h (Fin.ext hv)
            have := fi.2; omega
          ⟨fi.1, hlt⟩
      have hginj : ∀ i j : Fin n, g i = g j → i = j := fun i j hij => by
        dsimp [g] at hij
        split at hij
        · rename_i hi
          split at hij
          · rename_i hj
            have heq := hinj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ (hi.trans hj.symm)
            have hveq : i.1 = j.1 := congrArg (fun x : Fin (n + 1) => x.1) heq
            exact Fin.ext hveq
          · rename_i hj
            have hval := congrArg (fun x : Fin n => x.1) hij
            have hfeq : f last = f ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := Fin.ext hval
            have heq := hinj last ⟨j.1, Nat.lt_succ_of_lt j.2⟩ hfeq
            have hv := congrArg (fun x : Fin (n + 1) => x.1) heq
            dsimp [last] at hv
            omega
        · rename_i hi
          split at hij
          · rename_i hj
            have hval := congrArg (fun x : Fin n => x.1) hij
            have hfeq : f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = f last := Fin.ext hval
            have heq := hinj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ last hfeq
            have hv := congrArg (fun x : Fin (n + 1) => x.1) heq
            dsimp [last] at hv
            omega
          · rename_i hj
            have hval := congrArg (fun x : Fin n => x.1) hij
            have hfeq : f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = f ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := Fin.ext hval
            have heq := hinj _ _ hfeq
            have hveq : i.1 = j.1 := congrArg (fun x : Fin (n + 1) => x.1) heq
            exact Fin.ext hveq
      by_cases hy1 : y = f last
      · exact ⟨last, hy1.symm⟩
      · by_cases hy2 : y = last
        · rcases fin_injective_surjective g hginj ⟨(f last).1, hfl_lt⟩ with ⟨i, hi⟩
          dsimp [g] at hi
          split at hi
          · rename_i hfi
            exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hfi.trans hy2.symm⟩
          · rename_i hfi
            have hveq : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 = (f last).1 :=
              congrArg (fun x : Fin n => x.1) hi
            have hfeq : f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = f last := Fin.ext hveq
            have heq := hinj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ last hfeq
            have hv := congrArg (fun x : Fin (n + 1) => x.1) heq
            dsimp [last] at hv
            omega
        · have hylt : y.1 < n := by
            have hne_val : y.1 ≠ n := fun hv => hy2 (Fin.ext hv)
            have := y.2; omega
          rcases fin_injective_surjective g hginj ⟨y.1, hylt⟩ with ⟨i, hi⟩
          dsimp [g] at hi
          split at hi
          · have hveq : (f last).1 = y.1 := congrArg (fun x : Fin n => x.1) hi
            have hyeq : f last = y := Fin.ext hveq
            exact False.elim (hy1 hyeq.symm)
          · have hveq : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 = y.1 :=
              congrArg (fun x : Fin n => x.1) hi
            exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, Fin.ext hveq⟩

/-! ### Theorem H1, Theorem H2, Theorem H3, and Counterexample H3 -/

private theorem val_slope_dvd_pow {p W k : Nat} (hp : IsPrime p) {H : Int → Int}
    (hvs : ValSlopeMap p W H) {x y : Int} (h : ((p ^ k : Nat) : Int) ∣ (x - y)) :
    ((p ^ (W + k) : Nat) : Int) ∣ (H x - H y) := by
  by_cases hxy : x = y
  · subst hxy; rw [Int.sub_self]; exact Int.dvd_zero _
  · have ⟨hHne, hveq⟩ := hvs x y hxy
    have hxy0 : x - y ≠ 0 := by omega
    have hH0 : H x - H y ≠ 0 := by omega
    have hk : k ≤ valP p (x - y).natAbs := (powP_dvd_int_iff hp.1 hxy0).1 h
    exact (powP_dvd_int_iff hp.1 hH0).2 (by omega)

private theorem val_slope_of_dvd_pow {p W k : Nat} (hp : IsPrime p) {H : Int → Int}
    (hvs : ValSlopeMap p W H) {x y : Int} (h : ((p ^ (W + k) : Nat) : Int) ∣ (H x - H y)) :
    ((p ^ k : Nat) : Int) ∣ (x - y) := by
  by_cases hxy : x = y
  · subst hxy; rw [Int.sub_self]; exact Int.dvd_zero _
  · have ⟨hHne, hveq⟩ := hvs x y hxy
    have hxy0 : x - y ≠ 0 := by omega
    have hH0 : H x - H y ≠ 0 := by omega
    have hwk : W + k ≤ valP p (H x - H y).natAbs := (powP_dvd_int_iff hp.1 hH0).1 h
    exact (powP_dvd_int_iff hp.1 hxy0).2 (by omega)

/-- **Theorem H1 (`val_slope_hensel_bijection_unique`)**: `ValSlopeMap p W H` ALONE
    implies constructive existence and uniqueness modulo `p^k` of a lift solving
    `H z ≡ y (mod p^{W+k})` for every target `y ≡ H 0 (mod p^W)` and every depth `k`. -/
theorem val_slope_hensel_bijection_unique {p W : Nat} (hp : IsPrime p) {H : Int → Int}
    (hvs : ValSlopeMap p W H) (k : Nat) (y : Int)
    (hy : ((p ^ W : Nat) : Int) ∣ (y - H 0)) :
    (∃ z : Fin (p ^ k), ((p ^ (W + k) : Nat) : Int) ∣ (H (z.1 : Int) - y)) ∧
    (∀ z1 z2 : Int, ((p ^ (W + k) : Nat) : Int) ∣ (H z1 - y) →
      ((p ^ (W + k) : Nat) : Int) ∣ (H z2 - y) → ((p ^ k : Nat) : Int) ∣ (z1 - z2)) := by
  have hpW_pos : (0 : Int) < ((p ^ W : Nat) : Int) := by
    have : 0 < p ^ W := Nat.pow_pos (by have := hp.1; omega)
    omega
  have hpk_pos : (0 : Int) < ((p ^ k : Nat) : Int) := by
    have : 0 < p ^ k := Nat.pow_pos (by have := hp.1; omega)
    omega
  have hpow_mul : ((p ^ (W + k) : Nat) : Int) = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) := by
    rw [Nat.pow_add, Int.natCast_mul]
  let F : Fin (p ^ k) → Fin (p ^ k) := fun i =>
    let q := (H (i.1 : Int) - H 0) / ((p ^ W : Nat) : Int)
    let r := q % ((p ^ k : Nat) : Int)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrlt : r < ((p ^ k : Nat) : Int) := Int.emod_lt_of_pos _ hpk_pos
    ⟨r.toNat, by omega⟩
  have hF_inj : ∀ i j : Fin (p ^ k), F i = F j → i = j := fun i j hij => by
    have hval := Fin.val_eq_of_eq hij
    dsimp [F] at hval
    let qi := (H (i.1 : Int) - H 0) / ((p ^ W : Nat) : Int)
    let qj := (H (j.1 : Int) - H 0) / ((p ^ W : Nat) : Int)
    have hri0 : 0 ≤ qi % ((p ^ k : Nat) : Int) := Int.emod_nonneg _ (by omega)
    have hrj0 : 0 ≤ qj % ((p ^ k : Nat) : Int) := Int.emod_nonneg _ (by omega)
    have hrem_eq : qi % ((p ^ k : Nat) : Int) = qj % ((p ^ k : Nat) : Int) := by
      change ((qi % ((p ^ k : Nat) : Int)).toNat = (qj % ((p ^ k : Nat) : Int)).toNat) at hval
      omega
    have hqi_dvd : ((p ^ W : Nat) : Int) ∣ (H (i.1 : Int) - H 0) := by
      have h0 : ((p ^ 0 : Nat) : Int) ∣ ((i.1 : Int) - 0) := by
        rw [Nat.pow_zero]; exact Int.one_dvd _
      simpa [Nat.add_zero] using val_slope_dvd_pow hp hvs h0
    have hqj_dvd : ((p ^ W : Nat) : Int) ∣ (H (j.1 : Int) - H 0) := by
      have h0 : ((p ^ 0 : Nat) : Int) ∣ ((j.1 : Int) - 0) := by
        rw [Nat.pow_zero]; exact Int.one_dvd _
      simpa [Nat.add_zero] using val_slope_dvd_pow hp hvs h0
    have hqi_mul : ((p ^ W : Nat) : Int) * qi = H (i.1 : Int) - H 0 := Int.mul_ediv_cancel' hqi_dvd
    have hqj_mul : ((p ^ W : Nat) : Int) * qj = H (j.1 : Int) - H 0 := Int.mul_ediv_cancel' hqj_dvd
    have hqk : ((p ^ k : Nat) : Int) ∣ (qi - qj) := by
      have hi_div := Int.mul_ediv_add_emod qi ((p ^ k : Nat) : Int)
      have hj_div := Int.mul_ediv_add_emod qj ((p ^ k : Nat) : Int)
      refine ⟨qi / ((p ^ k : Nat) : Int) - qj / ((p ^ k : Nat) : Int), ?_⟩
      rw [Int.mul_sub]
      omega
    rcases hqk with ⟨m, hm⟩
    have hH_dvd : ((p ^ (W + k) : Nat) : Int) ∣ (H (i.1 : Int) - H (j.1 : Int)) := by
      refine ⟨m, ?_⟩
      rw [hpow_mul, Int.mul_assoc, ← hm, Int.mul_sub, hqi_mul, hqj_mul]
      omega
    have hij_dvd : ((p ^ k : Nat) : Int) ∣ ((i.1 : Int) - (j.1 : Int)) :=
      val_slope_of_dvd_pow hp hvs hH_dvd
    rcases hij_dvd with ⟨t, ht⟩
    have hi_lt := i.2
    have hj_lt := j.2
    have ht0 : t = 0 := by
      by_cases htp : 1 ≤ t
      · have hmul : ((p ^ k : Nat) : Int) * 1 ≤ ((p ^ k : Nat) : Int) * t :=
          Int.mul_le_mul_of_nonneg_left htp (by omega)
        omega
      · by_cases htn : t ≤ -1
        · have hmul : ((p ^ k : Nat) : Int) * t ≤ ((p ^ k : Nat) : Int) * (-1) :=
            Int.mul_le_mul_of_nonneg_left htn (by omega)
          omega
        · omega
    subst ht0
    have hival : i.1 = j.1 := by omega
    exact Fin.ext hival
  constructor
  · let qy := (y - H 0) / ((p ^ W : Nat) : Int)
    let ry := qy % ((p ^ k : Nat) : Int)
    have hry0 : 0 ≤ ry := Int.emod_nonneg _ (by omega)
    have hry_lt : ry < ((p ^ k : Nat) : Int) := Int.emod_lt_of_pos _ hpk_pos
    rcases fin_injective_surjective F hF_inj ⟨ry.toNat, by omega⟩ with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hval := Fin.val_eq_of_eq hz
    dsimp [F] at hval
    let qz := (H (z.1 : Int) - H 0) / ((p ^ W : Nat) : Int)
    have hrz0 : 0 ≤ qz % ((p ^ k : Nat) : Int) := Int.emod_nonneg _ (by omega)
    have hrem_eq : qz % ((p ^ k : Nat) : Int) = ry := by
      change ((qz % ((p ^ k : Nat) : Int)).toNat = ry.toNat) at hval
      omega
    have hqz_dvd : ((p ^ W : Nat) : Int) ∣ (H (z.1 : Int) - H 0) := by
      have h0 : ((p ^ 0 : Nat) : Int) ∣ ((z.1 : Int) - 0) := by
        rw [Nat.pow_zero]; exact Int.one_dvd _
      simpa [Nat.add_zero] using val_slope_dvd_pow hp hvs h0
    have hqz_mul : ((p ^ W : Nat) : Int) * qz = H (z.1 : Int) - H 0 := Int.mul_ediv_cancel' hqz_dvd
    have hqy_mul : ((p ^ W : Nat) : Int) * qy = y - H 0 := Int.mul_ediv_cancel' hy
    have hqk : ((p ^ k : Nat) : Int) ∣ (qz - qy) := by
      have hz_div := Int.mul_ediv_add_emod qz ((p ^ k : Nat) : Int)
      have hy_div := Int.mul_ediv_add_emod qy ((p ^ k : Nat) : Int)
      refine ⟨qz / ((p ^ k : Nat) : Int) - qy / ((p ^ k : Nat) : Int), ?_⟩
      rw [Int.mul_sub]
      omega
    rcases hqk with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hpow_mul, Int.mul_assoc, ← hm, Int.mul_sub, hqz_mul, hqy_mul]
    omega
  · intro z1 z2 h1 h2
    rcases h1 with ⟨m1, hm1⟩
    rcases h2 with ⟨m2, hm2⟩
    have hdiff : ((p ^ (W + k) : Nat) : Int) ∣ (H z1 - H z2) := by
      refine ⟨m1 - m2, ?_⟩
      rw [Int.mul_sub, ← hm1, ← hm2]
      omega
    exact val_slope_of_dvd_pow hp hvs hdiff

/-- Digit map on `Fin p` at basepoint `z` and level `k`. -/
def digitMap (p W : Nat) (hp : 2 ≤ p) (H : Int → Int) (z : Int) (k : Nat) (t : Fin p) : Fin p :=
  let q := (H (z + ((p ^ k : Nat) : Int) * (t.1 : Int)) - H z) / ((p ^ (W + k) : Nat) : Int)
  let r := q % (p : Int)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrlt : r < (p : Int) := Int.emod_lt_of_pos _ (by omega)
  ⟨r.toNat, by omega⟩

/-- **Theorem H2 (`val_slope_digit_bijection`)**: for ANY `ValSlopeMap p W H`, at every
    `(z, k)` the digit map `Fin p → Fin p` fixes `0` and is a bijection (injective + surjective). -/
theorem val_slope_digit_bijection {p W : Nat} (hp : IsPrime p) {H : Int → Int}
    (hvs : ValSlopeMap p W H) (z : Int) (k : Nat) :
    digitMap p W hp.1 H z k ⟨0, by have := hp.1; omega⟩ = ⟨0, by have := hp.1; omega⟩ ∧
    (∀ t1 t2 : Fin p, digitMap p W hp.1 H z k t1 = digitMap p W hp.1 H z k t2 → t1 = t2) ∧
    (∀ s : Fin p, ∃ t : Fin p, digitMap p W hp.1 H z k t = s) := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hpow_succ : ((p ^ (W + k + 1) : Nat) : Int) = ((p ^ (W + k) : Nat) : Int) * (p : Int) := by
    rw [Nat.pow_succ, Int.natCast_mul]
  have h0 : digitMap p W hp.1 H z k ⟨0, by have := hp.1; omega⟩ = ⟨0, by have := hp.1; omega⟩ := by
    apply Fin.ext
    dsimp [digitMap]
    rw [Int.mul_zero, Int.add_zero, Int.sub_self, Int.zero_ediv, Int.zero_emod]
    rfl
  have hinj : ∀ t1 t2 : Fin p,
      digitMap p W hp.1 H z k t1 = digitMap p W hp.1 H z k t2 → t1 = t2 := fun t1 t2 heq => by
    have hval := Fin.val_eq_of_eq heq
    dsimp [digitMap] at hval
    let x1 := z + ((p ^ k : Nat) : Int) * (t1.1 : Int)
    let x2 := z + ((p ^ k : Nat) : Int) * (t2.1 : Int)
    let q1 := (H x1 - H z) / ((p ^ (W + k) : Nat) : Int)
    let q2 := (H x2 - H z) / ((p ^ (W + k) : Nat) : Int)
    have hr10 : 0 ≤ q1 % (p : Int) := Int.emod_nonneg _ (by omega)
    have hr20 : 0 ≤ q2 % (p : Int) := Int.emod_nonneg _ (by omega)
    have hrem : q1 % (p : Int) = q2 % (p : Int) := by
      change ((q1 % (p : Int)).toNat = (q2 % (p : Int)).toNat) at hval
      omega
    have hq1_dvd : ((p ^ (W + k) : Nat) : Int) ∣ (H x1 - H z) :=
      val_slope_dvd_pow hp hvs ⟨(t1.1 : Int), by dsimp [x1]; omega⟩
    have hq2_dvd : ((p ^ (W + k) : Nat) : Int) ∣ (H x2 - H z) :=
      val_slope_dvd_pow hp hvs ⟨(t2.1 : Int), by dsimp [x2]; omega⟩
    have hq1_mul : ((p ^ (W + k) : Nat) : Int) * q1 = H x1 - H z := Int.mul_ediv_cancel' hq1_dvd
    have hq2_mul : ((p ^ (W + k) : Nat) : Int) * q2 = H x2 - H z := Int.mul_ediv_cancel' hq2_dvd
    have hqp : (p : Int) ∣ (q1 - q2) := by
      have hd1 := Int.mul_ediv_add_emod q1 (p : Int)
      have hd2 := Int.mul_ediv_add_emod q2 (p : Int)
      refine ⟨q1 / (p : Int) - q2 / (p : Int), ?_⟩
      rw [Int.mul_sub]; omega
    rcases hqp with ⟨m, hm⟩
    have hH_dvd : ((p ^ (W + (k + 1)) : Nat) : Int) ∣ (H x1 - H x2) := by
      have hWka : W + (k + 1) = W + k + 1 := by omega
      rw [hWka, hpow_succ]
      refine ⟨m, ?_⟩
      rw [Int.mul_assoc, ← hm, Int.mul_sub, hq1_mul, hq2_mul]
      omega
    have hx_dvd : ((p ^ (k + 1) : Nat) : Int) ∣ (x1 - x2) :=
      val_slope_of_dvd_pow hp hvs hH_dvd
    have hxdiff : x1 - x2 = ((p ^ k : Nat) : Int) * ((t1.1 : Int) - (t2.1 : Int)) := by
      dsimp [x1, x2]; rw [Int.mul_sub]; omega
    rw [hxdiff, Nat.pow_succ, Int.natCast_mul] at hx_dvd
    rcases hx_dvd with ⟨m', hm'⟩
    have hpk_pos : (0 : Int) < ((p ^ k : Nat) : Int) := by
      have : 0 < p ^ k := Nat.pow_pos (by have := hp.1; omega)
      omega
    have hm'_eq : ((t1.1 : Int) - (t2.1 : Int)) = (p : Int) * m' := by
      have h1 : ((p ^ k : Nat) : Int) * ((t1.1 : Int) - (t2.1 : Int)) =
          ((p ^ k : Nat) : Int) * ((p : Int) * m') := by
        rw [hm', Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_left (by omega) h1
    have ht1 := t1.2
    have ht2 := t2.2
    have hm'0 : m' = 0 := by
      by_cases hmp : 1 ≤ m'
      · have := Int.mul_le_mul_of_nonneg_left hmp (by omega : (0 : Int) ≤ p)
        omega
      · by_cases hmn : m' ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hmn (by omega : (0 : Int) ≤ p)
          omega
        · omega
    subst hm'0
    exact Fin.ext (by omega)
  exact ⟨h0, hinj, fin_injective_surjective _ hinj⟩

/-- Any injective self-map on `Fin 2` fixing `0` is the identity (`c = 1`). -/
theorem digit_bijection_linear_p2 (f : Fin 2 → Fin 2)
    (h0 : f ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hinj : ∀ i j, f i = f j → i = j) :
    ∀ t : Fin 2, f t = t := by
  intro ⟨t, ht⟩
  have hcases : t = 0 ∨ t = 1 := by omega
  rcases hcases with rfl | rfl
  · exact h0
  · apply Fin.ext
    have hne : f ⟨1, by omega⟩ ≠ ⟨0, by omega⟩ := fun heq => by
      have hv := Fin.val_eq_of_eq (hinj ⟨1, by omega⟩ ⟨0, by omega⟩ (heq.trans h0.symm))
      dsimp only at hv; omega
    have hlt := (f ⟨1, by omega⟩).2
    have hne_val : (f ⟨1, by omega⟩).1 ≠ 0 := fun hv => hne (Fin.ext hv)
    dsimp only; omega

/-- Any injective self-map on `Fin 3` fixing `0` is linear (`c = 1` or `c = 2`). -/
theorem digit_bijection_linear_p3 (f : Fin 3 → Fin 3)
    (h0 : f ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hinj : ∀ i j, f i = f j → i = j) :
    (∀ t : Fin 3, (f t).1 = t.1 % 3) ∨ (∀ t : Fin 3, (f t).1 = (2 * t.1) % 3) := by
  have h1ne0 : (f ⟨1, by omega⟩).1 ≠ 0 := fun hv => by
    have h := Fin.val_eq_of_eq (hinj ⟨1, by omega⟩ ⟨0, by omega⟩ ((Fin.ext hv).trans h0.symm))
    dsimp only at h; omega
  have h2ne0 : (f ⟨2, by omega⟩).1 ≠ 0 := fun hv => by
    have h := Fin.val_eq_of_eq (hinj ⟨2, by omega⟩ ⟨0, by omega⟩ ((Fin.ext hv).trans h0.symm))
    dsimp only at h; omega
  have h1ne2 : (f ⟨1, by omega⟩).1 ≠ (f ⟨2, by omega⟩).1 := fun hv => by
    have h := Fin.val_eq_of_eq (hinj ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext hv))
    dsimp only at h; omega
  have h1lt := (f ⟨1, by omega⟩).2
  have h2lt := (f ⟨2, by omega⟩).2
  have h1cases : (f ⟨1, by omega⟩).1 = 1 ∨ (f ⟨1, by omega⟩).1 = 2 := by omega
  rcases h1cases with h11 | h12
  · left
    intro ⟨t, ht⟩
    have htc : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases htc with rfl | rfl | rfl
    · rw [h0]; rfl
    · exact h11
    · dsimp only; omega
  · right
    intro ⟨t, ht⟩
    have htc : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases htc with rfl | rfl | rfl
    · rw [h0]; rfl
    · exact h12
    · dsimp only; omega

private theorem coset_linear_from_digitMap {p W : Nat} (hp : IsPrime p) {H : Int → Int}
    (hvs : ValSlopeMap p W H) (z : Int) (k : Nat) (c : Int)
    (hdig : ∀ t : Fin p, ((digitMap p W hp.1 H z k t).1 : Int) = (c * (t.1 : Int)) % (p : Int)) :
    ∀ t : Int, ((p ^ (W + k + 1) : Nat) : Int) ∣
      (H (z + ((p ^ k : Nat) : Int) * t) - H z - ((p ^ (W + k) : Nat) : Int) * c * t) := by
  intro t
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  let q := t / (p : Int)
  let r := t % (p : Int)
  have hr0 : 0 ≤ r := Int.emod_nonneg t (by omega)
  have hrlt : r < (p : Int) := Int.emod_lt_of_pos t hp_pos
  have ht_eq : t = (p : Int) * q + r := (Int.mul_ediv_add_emod t (p : Int)).symm
  let rFin : Fin p := ⟨r.toNat, by omega⟩
  have hr_cast : (rFin.1 : Int) = r := by dsimp [rFin]; omega
  -- Step 1: `H (z + p^k * t) ≡ H (z + p^k * r) (mod p^{W+k+1})`
  have hstep1 : ((p ^ (W + k + 1) : Nat) : Int) ∣
      (H (z + ((p ^ k : Nat) : Int) * t) - H (z + ((p ^ k : Nat) : Int) * r)) := by
    have hWka : W + k + 1 = W + (k + 1) := by omega
    rw [hWka]
    apply val_slope_dvd_pow hp hvs
    refine ⟨q, ?_⟩
    rw [Nat.pow_succ, Int.natCast_mul, ht_eq, Int.mul_add]
    have : ((p ^ k : Nat) : Int) * ((p : Int) * q) = ((p ^ k : Nat) : Int) * (p : Int) * q :=
      (Int.mul_assoc ..).symm
    omega
  -- Step 2: `H (z + p^k * r) - H z ≡ p^{W+k} * c * r (mod p^{W+k+1})`
  have hstep2 : ((p ^ (W + k + 1) : Nat) : Int) ∣
      (H (z + ((p ^ k : Nat) : Int) * r) - H z - ((p ^ (W + k) : Nat) : Int) * c * r) := by
    have hdiv_r := hdig rFin
    dsimp [digitMap] at hdiv_r
    rw [hr_cast] at hdiv_r
    let qr := (H (z + ((p ^ k : Nat) : Int) * r) - H z) / ((p ^ (W + k) : Nat) : Int)
    have hqr_dvd : ((p ^ (W + k) : Nat) : Int) ∣ (H (z + ((p ^ k : Nat) : Int) * r) - H z) :=
      val_slope_dvd_pow hp hvs ⟨r, by omega⟩
    have hqr_mul : ((p ^ (W + k) : Nat) : Int) * qr = H (z + ((p ^ k : Nat) : Int) * r) - H z :=
      Int.mul_ediv_cancel' hqr_dvd
    have hqr_mod0 : 0 ≤ qr % (p : Int) := Int.emod_nonneg _ (by omega)
    have hrem_eq : qr % (p : Int) = (c * r) % (p : Int) := by
      change (((qr % (p : Int)).toNat : Int) = (c * r) % (p : Int)) at hdiv_r
      omega
    have hqp : (p : Int) ∣ (qr - c * r) := by
      have hd1 := Int.mul_ediv_add_emod qr (p : Int)
      have hd2 := Int.mul_ediv_add_emod (c * r) (p : Int)
      refine ⟨qr / (p : Int) - (c * r) / (p : Int), ?_⟩
      rw [Int.mul_sub]; omega
    rcases hqp with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [Nat.pow_succ, Int.natCast_mul]
    calc H (z + ((p ^ k : Nat) : Int) * r) - H z - ((p ^ (W + k) : Nat) : Int) * c * r
        = ((p ^ (W + k) : Nat) : Int) * qr - ((p ^ (W + k) : Nat) : Int) * (c * r) := by
            rw [hqr_mul, Int.mul_assoc]
      _ = ((p ^ (W + k) : Nat) : Int) * (qr - c * r) := (Int.mul_sub ..).symm
      _ = ((p ^ (W + k) : Nat) : Int) * ((p : Int) * m) := by rw [hm]
      _ = ((p ^ (W + k) : Nat) : Int) * (p : Int) * m := (Int.mul_assoc ..).symm
  -- Combine Step 1, Step 2, and `p^{W+k} * c * (t - r) = p^{W+k+1} * (c * q)`
  rcases hstep1 with ⟨m1, hm1⟩
  rcases hstep2 with ⟨m2, hm2⟩
  refine ⟨m1 + m2 - c * q, ?_⟩
  have hpow : ((p ^ (W + k + 1) : Nat) : Int) = ((p ^ (W + k) : Nat) : Int) * (p : Int) := by
    rw [Nat.pow_succ, Int.natCast_mul]
  have htail : ((p ^ (W + k) : Nat) : Int) * c * t - ((p ^ (W + k) : Nat) : Int) * c * r =
      ((p ^ (W + k + 1) : Nat) : Int) * (c * q) := by
    rw [ht_eq, Int.mul_add, hpow]
    have h1 : ((p ^ (W + k) : Nat) : Int) * c * ((p : Int) * q) =
        ((p ^ (W + k) : Nat) : Int) * (p : Int) * (c * q) := by
      calc ((p ^ (W + k) : Nat) : Int) * c * ((p : Int) * q)
          = ((p ^ (W + k) : Nat) : Int) * (c * ((p : Int) * q)) := Int.mul_assoc ..
        _ = ((p ^ (W + k) : Nat) : Int) * ((p : Int) * (c * q)) := by
              congr 1; rw [← Int.mul_assoc, Int.mul_comm c (p : Int), Int.mul_assoc]
        _ = ((p ^ (W + k) : Nat) : Int) * (p : Int) * (c * q) := (Int.mul_assoc ..).symm
    omega
  rw [Int.mul_sub, Int.mul_add, ← hm1, ← hm2, ← htail]
  omega

/-- Automatic coset linearity for EVERY `ValSlopeMap` at `p = 2` and `p = 3`. -/
theorem val_slope_coset_linear_p2 {W : Nat} {H : Int → Int}
    (hvs : ValSlopeMap 2 W H) : CosetLinear 2 W H := by
  intro z k
  have ⟨h0, hinj, _⟩ := val_slope_digit_bijection isPrime_2 hvs z k
  have hlin := digit_bijection_linear_p2 _ h0 hinj
  refine ⟨1, by omega, coset_linear_from_digitMap isPrime_2 hvs z k 1 ?_⟩
  intro t
  rw [hlin t, Int.one_mul]
  have ht := t.2
  have hmod : (t.1 : Int) % 2 = (t.1 : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  exact hmod.symm

theorem val_slope_coset_linear_p3 {W : Nat} {H : Int → Int}
    (hvs : ValSlopeMap 3 W H) : CosetLinear 3 W H := by
  intro z k
  have ⟨h0, hinj, _⟩ := val_slope_digit_bijection isPrime_3 hvs z k
  cases digit_bijection_linear_p3 _ h0 hinj with
  | inl h1 =>
    refine ⟨1, by omega, coset_linear_from_digitMap isPrime_3 hvs z k 1 ?_⟩
    intro t
    rw [h1 t, Int.one_mul]
    have ht := t.2
    have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 := by omega
    rcases hcases with h | h | h <;> rw [h] <;> decide
  | inr h2 =>
    refine ⟨2, by omega, coset_linear_from_digitMap isPrime_3 hvs z k 2 ?_⟩
    intro t
    rw [h2 t]
    have ht := t.2
    have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 := by omega
    rcases hcases with h | h | h <;> rw [h] <;> decide

/-- Constructive modular inverse mod prime `p` via `fin_injective_surjective`. -/
theorem exists_mod_inv_prime {p : Nat} (hp : IsPrime p) {c : Int} (hc : ¬ ((p : Int) ∣ c)) :
    ∃ cInv : Int, (p : Int) ∣ (c * cInv - 1) := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  let mulC : Fin p → Fin p := fun t =>
    let r := (c * (t.1 : Int)) % (p : Int)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrlt : r < (p : Int) := Int.emod_lt_of_pos _ hp_pos
    ⟨r.toNat, by omega⟩
  have hinj : ∀ i j : Fin p, mulC i = mulC j → i = j := fun i j hij => by
    have hval := Fin.val_eq_of_eq hij
    dsimp [mulC] at hval
    have hri0 : 0 ≤ (c * (i.1 : Int)) % (p : Int) := Int.emod_nonneg _ (by omega)
    have hrj0 : 0 ≤ (c * (j.1 : Int)) % (p : Int) := Int.emod_nonneg _ (by omega)
    have hrem : (c * (i.1 : Int)) % (p : Int) = (c * (j.1 : Int)) % (p : Int) := by omega
    have hdvd : (p : Int) ∣ (c * ((i.1 : Int) - (j.1 : Int))) := by
      rw [Int.mul_sub]
      have hd1 := Int.mul_ediv_add_emod (c * (i.1 : Int)) (p : Int)
      have hd2 := Int.mul_ediv_add_emod (c * (j.1 : Int)) (p : Int)
      refine ⟨(c * (i.1 : Int)) / (p : Int) - (c * (j.1 : Int)) / (p : Int), ?_⟩
      rw [Int.mul_sub]; omega
    cases prime_dvd_mul_int hp hdvd with
    | inl hpc => exact False.elim (hc hpc)
    | inr hdiff =>
      rcases hdiff with ⟨m, hm⟩
      have hi := i.2
      have hj := j.2
      have hm0 : m = 0 := by
        by_cases hmp : 1 ≤ m
        · have := Int.mul_le_mul_of_nonneg_left hmp (by omega : (0 : Int) ≤ p)
          omega
        · by_cases hmn : m ≤ -1
          · have := Int.mul_le_mul_of_nonneg_left hmn (by omega : (0 : Int) ≤ p)
            omega
          · omega
      subst hm0
      exact Fin.ext (by omega)
  rcases fin_injective_surjective mulC hinj ⟨1, by have := hp.1; omega⟩ with ⟨u, hu⟩
  refine ⟨(u.1 : Int), ?_⟩
  have hval := Fin.val_eq_of_eq hu
  dsimp [mulC] at hval
  have hr0 : 0 ≤ (c * (u.1 : Int)) % (p : Int) := Int.emod_nonneg _ (by omega)
  have hrem1 : (c * (u.1 : Int)) % (p : Int) = 1 := by omega
  have hd := Int.mul_ediv_add_emod (c * (u.1 : Int)) (p : Int)
  refine ⟨(c * (u.1 : Int)) / (p : Int), ?_⟩
  omega

/-- **Theorem H3 (`coset_linear_newton_hensel`)**: under `CosetLinear p W H`, each Hensel lift
    step has the explicit closed-form linear update `t = -R * c⁻¹ (mod p)`. -/
theorem coset_linear_newton_hensel {p W : Nat} (hp : IsPrime p) {H : Int → Int}
    (hcl : CosetLinear p W H) (z : Int) (k : Nat) (y : Int)
    (hsolve : ((p ^ (W + k) : Nat) : Int) ∣ (H z - y)) :
    ∃ (c cInv R : Int), ¬ ((p : Int) ∣ c) ∧ (p : Int) ∣ (c * cInv - 1) ∧
      H z - y = ((p ^ (W + k) : Nat) : Int) * R ∧
      ((p ^ (W + k + 1) : Nat) : Int) ∣
        (H (z + ((p ^ k : Nat) : Int) * (-R * cInv)) - y) := by
  rcases hsolve with ⟨R, hR⟩
  rcases hcl z k with ⟨c, hc_nd, hlin⟩
  rcases exists_mod_inv_prime hp hc_nd with ⟨cInv, ⟨q, hq⟩⟩
  refine ⟨c, cInv, R, hc_nd, ⟨q, hq⟩, hR, ?_⟩
  rcases hlin (-R * cInv) with ⟨m, hm⟩
  refine ⟨m - R * q, ?_⟩
  have hpow : ((p ^ (W + k + 1) : Nat) : Int) = ((p ^ (W + k) : Nat) : Int) * (p : Int) := by
    rw [Nat.pow_succ, Int.natCast_mul]
  have hcalc : H (z + ((p ^ k : Nat) : Int) * (-R * cInv)) - y =
      (H (z + ((p ^ k : Nat) : Int) * (-R * cInv)) - H z -
        ((p ^ (W + k) : Nat) : Int) * c * (-R * cInv)) +
      (H z - y) + ((p ^ (W + k) : Nat) : Int) * c * (-R * cInv) := by omega
  rw [hcalc, hm, hR]
  have htail : ((p ^ (W + k) : Nat) : Int) * R +
      ((p ^ (W + k) : Nat) : Int) * c * (-R * cInv) =
      -((p ^ (W + k + 1) : Nat) : Int) * (R * q) := by
    rw [hpow]
    have h1 : ((p ^ (W + k) : Nat) : Int) * c * (-R * cInv) =
        -((p ^ (W + k) : Nat) : Int) * (R * (c * cInv)) := by
      calc ((p ^ (W + k) : Nat) : Int) * c * (-R * cInv)
          = ((p ^ (W + k) : Nat) : Int) * (c * (-(R * cInv))) := by
              rw [Int.mul_assoc, Int.neg_mul]
        _ = ((p ^ (W + k) : Nat) : Int) * (-(c * (R * cInv))) := by rw [Int.mul_neg]
        _ = -(((p ^ (W + k) : Nat) : Int) * (c * (R * cInv))) := Int.mul_neg ..
        _ = -(((p ^ (W + k) : Nat) : Int) * (R * (c * cInv))) := by
              congr 2; rw [← Int.mul_assoc, Int.mul_comm c R, Int.mul_assoc]
        _ = -((p ^ (W + k) : Nat) : Int) * (R * (c * cInv)) := (Int.neg_mul ..).symm
    have h2 : c * cInv = 1 + (p : Int) * q := by omega
    rw [h1, h2, Int.mul_add, Int.mul_one, Int.neg_mul, Int.mul_add, Int.neg_add]
    have h3 : ((p ^ (W + k) : Nat) : Int) * (R * ((p : Int) * q)) =
        ((p ^ (W + k) : Nat) : Int) * (p : Int) * (R * q) := by
      calc ((p ^ (W + k) : Nat) : Int) * (R * ((p : Int) * q))
          = ((p ^ (W + k) : Nat) : Int) * ((p : Int) * (R * q)) := by
              congr 1; rw [← Int.mul_assoc, Int.mul_comm R (p : Int), Int.mul_assoc]
        _ = ((p ^ (W + k) : Nat) : Int) * (p : Int) * (R * q) := (Int.mul_assoc ..).symm
    rw [h3, Int.neg_mul]; omega
  rw [Int.add_assoc, htail, Int.mul_sub, Int.neg_mul]; omega

/-- **Counterexample H3 (`p5_nonlinear_val_slope_refutes_linear_update`)**:
    At `p = 5`, `H5(5q + r) = 5 * ψ(q) + r` where `ψ` swaps residues `3 ↔ 4` mod 5 is a global
    `ValSlopeMap 5 0` (so Theorem H1 gives constructive unique Hensel lifting everywhere and
    Theorem H2 gives a digit bijection `[0, 1, 2, 4, 3]` at `(0, 1)`), yet `¬ CosetLinear 5 0 H5`,
    refuting closed-form linear updates without an extra coset-linearity hypothesis. -/
def sigma5 (r : Int) : Int := if r = 3 then 4 else if r = 4 then 3 else r
def psi5 (n : Int) : Int := 5 * (n / 5) + sigma5 (n % 5)
def H5 (x : Int) : Int := 5 * psi5 (x / 5) + x % 5

private theorem psi5_val5_eq (a b : Int) (hab : a ≠ b) :
    psi5 a ≠ psi5 b ∧ valP 5 (psi5 a - psi5 b).natAbs = valP 5 (a - b).natAbs := by
  have ha_eq : a = 5 * (a / 5) + a % 5 := (Int.mul_ediv_add_emod a 5).symm
  have hb_eq : b = 5 * (b / 5) + b % 5 := (Int.mul_ediv_add_emod b 5).symm
  have ha0 : 0 ≤ a % 5 := Int.emod_nonneg a (by omega)
  have ha5 : a % 5 < 5 := Int.emod_lt_of_pos a (by omega)
  have hb0 : 0 ≤ b % 5 := Int.emod_nonneg b (by omega)
  have hb5 : b % 5 < 5 := Int.emod_lt_of_pos b (by omega)
  by_cases hrem : a % 5 = b % 5
  · have hdiff : psi5 a - psi5 b = a - b := by
      dsimp [psi5]; rw [hrem]; omega
    rw [hdiff]
    exact ⟨by omega, rfl⟩
  · have hsig_ne : sigma5 (a % 5) ≠ sigma5 (b % 5) := by
      dsimp [sigma5]; omega
    have hsig_a : 0 ≤ sigma5 (a % 5) ∧ sigma5 (a % 5) < 5 := by
      dsimp [sigma5]; omega
    have hsig_b : 0 ≤ sigma5 (b % 5) ∧ sigma5 (b % 5) < 5 := by
      dsimp [sigma5]; omega
    have hnd_ab : ¬ ((5 : Int) ∣ (a - b)) := by
      intro ⟨k, hk⟩; omega
    have hnd_psi : ¬ ((5 : Int) ∣ (psi5 a - psi5 b)) := by
      intro ⟨k, hk⟩; dsimp [psi5] at hk; omega
    have hne_psi : psi5 a ≠ psi5 b := fun e => hnd_psi (by rw [e, Int.sub_self]; exact Int.dvd_zero 5)
    have hv1 : valP 5 (psi5 a - psi5 b).natAbs = 0 := valP_of_not_dvd (fun hm =>
      hnd_psi (nat_dvd_natAbs_iff_int_dvd.1 (Nat.dvd_of_mod_eq_zero hm)))
    have hv2 : valP 5 (a - b).natAbs = 0 := valP_of_not_dvd (fun hm =>
      hnd_ab (nat_dvd_natAbs_iff_int_dvd.1 (Nat.dvd_of_mod_eq_zero hm)))
    exact ⟨hne_psi, hv1.trans hv2.symm⟩

theorem p5_nonlinear_val_slope_refutes_linear_update :
    ValSlopeMap 5 0 H5 ∧ ¬ CosetLinear 5 0 H5 ∧
    (digitMap 5 0 isPrime_5.1 H5 0 1 ⟨0, by omega⟩).1 = 0 ∧
    (digitMap 5 0 isPrime_5.1 H5 0 1 ⟨1, by omega⟩).1 = 1 ∧
    (digitMap 5 0 isPrime_5.1 H5 0 1 ⟨2, by omega⟩).1 = 2 ∧
    (digitMap 5 0 isPrime_5.1 H5 0 1 ⟨3, by omega⟩).1 = 4 ∧
    (digitMap 5 0 isPrime_5.1 H5 0 1 ⟨4, by omega⟩).1 = 3 := by
  have hvs : ValSlopeMap 5 0 H5 := by
    intro x y hxy
    have hx_eq : x = 5 * (x / 5) + x % 5 := (Int.mul_ediv_add_emod x 5).symm
    have hy_eq : y = 5 * (y / 5) + y % 5 := (Int.mul_ediv_add_emod y 5).symm
    have hx0 : 0 ≤ x % 5 := Int.emod_nonneg x (by omega)
    have hx5 : x % 5 < 5 := Int.emod_lt_of_pos x (by omega)
    have hy0 : 0 ≤ y % 5 := Int.emod_nonneg y (by omega)
    have hy5 : y % 5 < 5 := Int.emod_lt_of_pos y (by omega)
    by_cases hrem : x % 5 = y % 5
    · have hqne : x / 5 ≠ y / 5 := by omega
      have ⟨hpne, hpv⟩ := psi5_val5_eq (x / 5) (y / 5) hqne
      have hdiff_x : x - y = 5 * (x / 5 - y / 5) := by omega
      have hdiff_H : H5 x - H5 y = 5 * (psi5 (x / 5) - psi5 (y / 5)) := by
        dsimp [H5]; rw [hrem]; omega
      refine ⟨by omega, ?_⟩
      rw [hdiff_H, hdiff_x, Int.natAbs_mul, Int.natAbs_mul]
      have h5abs : (5 : Int).natAbs = 5 := rfl
      rw [h5abs,
          valP_p_mul (by omega) (Int.natAbs_pos.2 (by omega)),
          valP_p_mul (by omega) (Int.natAbs_pos.2 (by omega)),
          hpv, Nat.zero_add]
    · have hnd_xy : ¬ ((5 : Int) ∣ (x - y)) := by intro ⟨k, hk⟩; omega
      have hnd_H : ¬ ((5 : Int) ∣ (H5 x - H5 y)) := by
        intro ⟨k, hk⟩; dsimp [H5] at hk; omega
      have hHne : H5 x ≠ H5 y := fun e => hnd_H (by rw [e, Int.sub_self]; exact Int.dvd_zero 5)
      have hvH : valP 5 (H5 x - H5 y).natAbs = 0 := valP_of_not_dvd (fun hm =>
        hnd_H (nat_dvd_natAbs_iff_int_dvd.1 (Nat.dvd_of_mod_eq_zero hm)))
      have hvx : valP 5 (x - y).natAbs = 0 := valP_of_not_dvd (fun hm =>
        hnd_xy (nat_dvd_natAbs_iff_int_dvd.1 (Nat.dvd_of_mod_eq_zero hm)))
      exact ⟨hHne, by rw [hvH, hvx]⟩
  have hnotlin : ¬ CosetLinear 5 0 H5 := by
    intro hcl
    rcases hcl 0 1 with ⟨c, _, hlin⟩
    have h1 := hlin 1
    have h3 := hlin 3
    have hH0 : H5 0 = 0 := by decide
    have hH5 : H5 5 = 5 := by decide
    have hH15 : H5 15 = 20 := by decide
    have h01 : (0 : Int) + ((5 ^ 1 : Nat) : Int) * 1 = 5 := by decide
    have h03 : (0 : Int) + ((5 ^ 1 : Nat) : Int) * 3 = 15 := by decide
    have h52 : ((5 ^ (0 + 1 + 1) : Nat) : Int) = 25 := by decide
    have h51 : ((5 ^ (0 + 1) : Nat) : Int) = 5 := by decide
    rw [h01, hH5, hH0, h52, h51] at h1
    rw [h03, hH15, hH0, h52, h51] at h3
    rcases h1 with ⟨m1, hm1⟩
    rcases h3 with ⟨m3, hm3⟩
    omega
  exact ⟨hvs, hnotlin, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 3: Pure-`Init` Integer Polynomials (`IPoly`), Taylor Curvature, and Divided Differences -/

/-- Little-endian integer polynomials `a_0 + a_1 x + a_2 x^2 + ...`. -/
abbrev IPoly := List Int

def IPoly.eval : IPoly → Int → Int
  | [], _ => 0
  | a :: cs, x => a + x * IPoly.eval cs x

def IPoly.add : IPoly → IPoly → IPoly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: IPoly.add ps qs

def IPoly.scale (c : Int) : IPoly → IPoly
  | [] => []
  | a :: ps => (c * a) :: IPoly.scale c ps

def IPoly.mulX (p : IPoly) : IPoly := 0 :: p

def IPoly.mul : IPoly → IPoly → IPoly
  | [], _ => []
  | a :: ps, q => IPoly.add (IPoly.scale a q) (IPoly.mulX (IPoly.mul ps q))

def IPoly.comp : IPoly → IPoly → IPoly
  | [], _ => []
  | a :: ps, q => IPoly.add [a] (IPoly.mul q (IPoly.comp ps q))

def IPoly.derivAux (k : Nat) : IPoly → IPoly
  | [] => []
  | a :: cs => (k : Int) * a :: IPoly.derivAux (k + 1) cs

def IPoly.deriv : IPoly → IPoly
  | [] => []
  | _ :: cs => IPoly.derivAux 1 cs

def IPoly.monomial : Nat → IPoly
  | 0 => [1]
  | k + 1 => 0 :: IPoly.monomial k

theorem IPoly.eval_add (p q : IPoly) (x : Int) :
    (IPoly.add p q).eval x = p.eval x + q.eval x := by
  induction p generalizing q with
  | nil => simp [IPoly.add, IPoly.eval]
  | cons a ps ih =>
    cases q with
    | nil => simp [IPoly.add, IPoly.eval]
    | cons b qs =>
      simp only [IPoly.add, IPoly.eval, ih qs, Int.mul_add]
      omega

theorem IPoly.eval_scale (c : Int) (p : IPoly) (x : Int) :
    (IPoly.scale c p).eval x = c * p.eval x := by
  induction p with
  | nil => simp [IPoly.scale, IPoly.eval]
  | cons a ps ih =>
    simp only [IPoly.scale, IPoly.eval, ih, Int.mul_add]
    have : x * (c * IPoly.eval ps x) = c * (x * IPoly.eval ps x) := by
      rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]
    rw [this]

theorem IPoly.eval_mul (p q : IPoly) (x : Int) :
    (IPoly.mul p q).eval x = p.eval x * q.eval x := by
  induction p with
  | nil => simp [IPoly.mul, IPoly.eval]
  | cons a ps ih =>
    simp only [IPoly.mul, IPoly.eval_add, IPoly.eval_scale, IPoly.mulX, IPoly.eval, ih,
      Int.zero_add, Int.add_mul, Int.mul_assoc]

theorem IPoly.eval_comp (p q : IPoly) (x : Int) :
    (IPoly.comp p q).eval x = p.eval (q.eval x) := by
  induction p with
  | nil => simp [IPoly.comp, IPoly.eval]
  | cons a ps ih =>
    simp only [IPoly.comp, IPoly.eval_add, IPoly.eval_mul, IPoly.eval, ih,
      Int.mul_zero, Int.add_zero]

theorem IPoly.eval_monomial (k : Nat) (x : Int) :
    (IPoly.monomial k).eval x = x ^ k := by
  induction k with
  | zero => simp [IPoly.monomial, IPoly.eval]
  | succ k ih =>
    simp only [IPoly.monomial, IPoly.eval, ih, Int.zero_add, Int.pow_succ, Int.mul_comm]

theorem IPoly.eval_derivAux_succ (k : Nat) (p : IPoly) (x : Int) :
    (IPoly.derivAux (k + 1) p).eval x = p.eval x + (IPoly.derivAux k p).eval x := by
  induction p generalizing k with
  | nil => simp [IPoly.derivAux, IPoly.eval]
  | cons a cs ih =>
    simp only [IPoly.derivAux, IPoly.eval, ih (k + 1), Int.mul_add]
    have h1 : ((k + 1 : Nat) : Int) * a = a + (k : Int) * a := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]; omega
    omega

theorem IPoly.eval_derivAux_zero (p : IPoly) (x : Int) :
    (IPoly.derivAux 0 p).eval x = x * p.deriv.eval x := by
  cases p with
  | nil => simp [IPoly.derivAux, IPoly.deriv, IPoly.eval]
  | cons a cs =>
    simp [IPoly.derivAux, IPoly.deriv, IPoly.eval]

theorem IPoly.eval_deriv_cons (a : Int) (cs : IPoly) (x : Int) :
    (IPoly.deriv (a :: cs)).eval x = cs.eval x + x * cs.deriv.eval x := by
  change (IPoly.derivAux 1 cs).eval x = cs.eval x + x * cs.deriv.eval x
  rw [IPoly.eval_derivAux_succ 0 cs x, IPoly.eval_derivAux_zero]

/-- Exact integer Taylor curvature identity for EVERY polynomial `P : IPoly`:
    `P(x + d) - P(x) = d * P'(x) + d^2 * Q`. -/
theorem IPoly.taylor_curvature (P : IPoly) (x d : Int) :
    ∃ Q : Int, P.eval (x + d) - P.eval x = d * P.deriv.eval x + d * d * Q := by
  induction P with
  | nil => exact ⟨0, by simp [IPoly.eval, IPoly.deriv]⟩
  | cons a cs ih =>
    rcases ih with ⟨Q', hQ'⟩
    refine ⟨IPoly.eval (IPoly.deriv cs) x + (x + d) * Q', ?_⟩
    simp only [IPoly.eval, IPoly.eval_deriv_cons]
    have hstep : (x + d) * IPoly.eval cs (x + d) - x * IPoly.eval cs x =
        d * IPoly.eval cs x + (x + d) * (IPoly.eval cs (x + d) - IPoly.eval cs x) := by
      have hm1 : (x + d) * IPoly.eval cs x = x * IPoly.eval cs x + d * IPoly.eval cs x := Int.add_mul ..
      rw [Int.mul_sub, hm1]; omega
    have h1 : a + (x + d) * IPoly.eval cs (x + d) - (a + x * IPoly.eval cs x) =
        d * IPoly.eval cs x + (x + d) * (d * IPoly.eval (IPoly.deriv cs) x + d * d * Q') := by
      rw [← hQ']; omega
    rw [h1, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : d * (x * IPoly.eval (IPoly.deriv cs) x) = x * (d * IPoly.eval (IPoly.deriv cs) x) := by
      rw [← Int.mul_assoc, Int.mul_comm d x, Int.mul_assoc]
    have c2 : d * (d * IPoly.eval (IPoly.deriv cs) x) = d * d * IPoly.eval (IPoly.deriv cs) x :=
      (Int.mul_assoc ..).symm
    have c3 : (x + d) * (d * d * Q') = d * d * ((x + d) * Q') := by
      rw [← Int.mul_assoc, Int.mul_comm (x + d) (d * d), Int.mul_assoc]
    rw [c1, c2, c3]; omega

/-- Corollary: `d ∣ P(x + d) - P(x)` for EVERY integer polynomial `P`. -/
theorem IPoly.sub_dvd_eval_sub (P : IPoly) (x d : Int) :
    ∃ q : Int, P.eval (x + d) - P.eval x = d * q := by
  rcases P.taylor_curvature x d with ⟨Q, hQ⟩
  exact ⟨P.deriv.eval x + d * Q, by rw [hQ, Int.mul_add, Int.mul_assoc]⟩

/-- Second half of Theorem H2: for EVERY integer polynomial `P : IPoly` with `ValSlopeMap p W P.eval`,
    at every level `k ≥ W + 1` the digit map is automatically linear mod `p` (with slope
    `P'(z) / p^W`, so for `W = 0` automatic at every `k ≥ 1`). -/
theorem IPoly.val_slope_coset_linear_ge_W_succ {p W : Nat} (hp : IsPrime p) (P : IPoly)
    (hvs : ValSlopeMap p W P.eval) (z : Int) (k : Nat) (hk : W + 1 ≤ k) :
    ∃ c : Int, ¬ ((p : Int) ∣ c) ∧
      ∀ t : Int, ((p ^ (W + k + 1) : Nat) : Int) ∣
        (P.eval (z + ((p ^ k : Nat) : Int) * t) - P.eval z -
          ((p ^ (W + k) : Nat) : Int) * c * t) := by
  have hpW_pos : (0 : Int) < ((p ^ W : Nat) : Int) := by
    have : 0 < p ^ W := Nat.pow_pos (by have := hp.1; omega)
    omega
  have hpk_pos : (0 : Int) < ((p ^ k : Nat) : Int) := by
    have : 0 < p ^ k := Nat.pow_pos (by have := hp.1; omega)
    omega
  -- First show `p^W ∣ P'(z)` and `¬ p^{W+1} ∣ P'(z)` by testing `d = p^k`
  rcases P.taylor_curvature z ((p ^ k : Nat) : Int) with ⟨Q1, hQ1⟩
  have h2k_ge : W + k + 1 ≤ 2 * k := by omega
  have hdvd_sq : ((p ^ (W + k + 1) : Nat) : Int) ∣ (((p ^ k : Nat) : Int) * ((p ^ k : Nat) : Int)) := by
    have hmul : ((p ^ k : Nat) : Int) * ((p ^ k : Nat) : Int) = ((p ^ (2 * k) : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Nat.pow_add, Nat.two_mul]
    rw [hmul]
    refine ⟨((p ^ (2 * k - (W + k + 1)) : Nat) : Int), ?_⟩
    rw [← Int.natCast_mul, ← Nat.pow_add]
    congr 2; omega
  have hWk_dvd_diff : ((p ^ (W + k) : Nat) : Int) ∣ (P.eval (z + ((p ^ k : Nat) : Int)) - P.eval z) :=
    val_slope_dvd_pow hp hvs ⟨1, by omega⟩
  have hWk_dvd_sq : ((p ^ (W + k) : Nat) : Int) ∣
      (((p ^ k : Nat) : Int) * ((p ^ k : Nat) : Int) * Q1) := by
    rcases hdvd_sq with ⟨r, hr⟩
    refine ⟨(p : Int) * r * Q1, ?_⟩
    rw [hr, Nat.pow_succ, Int.natCast_mul]
    simp only [Int.mul_assoc]
  have hWk_dvd_lin : ((p ^ (W + k) : Nat) : Int) ∣ (((p ^ k : Nat) : Int) * P.deriv.eval z) := by
    rcases hWk_dvd_diff with ⟨m1, hm1⟩
    rcases hWk_dvd_sq with ⟨m2, hm2⟩
    refine ⟨m1 - m2, ?_⟩
    rw [Int.mul_sub, ← hm1, ← hm2, hQ1]; omega
  have hW_dvd_der : ((p ^ W : Nat) : Int) ∣ P.deriv.eval z := by
    rcases hWk_dvd_lin with ⟨c, hc⟩
    rw [Nat.pow_add, Int.natCast_mul] at hc
    refine ⟨c, ?_⟩
    have h1 : ((p ^ k : Nat) : Int) * P.deriv.eval z =
        ((p ^ k : Nat) : Int) * (((p ^ W : Nat) : Int) * c) := by
      rw [hc]
      calc ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * c
          = ((p ^ k : Nat) : Int) * ((p ^ W : Nat) : Int) * c := by
              rw [Int.mul_comm ((p ^ W : Nat) : Int) ((p ^ k : Nat) : Int)]
        _ = ((p ^ k : Nat) : Int) * (((p ^ W : Nat) : Int) * c) := Int.mul_assoc ..
    exact Int.eq_of_mul_eq_mul_left (by omega) h1
  rcases hW_dvd_der with ⟨c, hc⟩
  have hc_nd : ¬ ((p : Int) ∣ c) := by
    intro ⟨r, hr⟩
    have hWk1_lin : ((p ^ (W + k + 1) : Nat) : Int) ∣ (((p ^ k : Nat) : Int) * P.deriv.eval z) := by
      refine ⟨r, ?_⟩
      rw [hc, hr, Nat.pow_succ, Nat.pow_add, Int.natCast_mul, Int.natCast_mul]
      calc ((p ^ k : Nat) : Int) * (((p ^ W : Nat) : Int) * ((p : Int) * r))
          = ((p ^ k : Nat) : Int) * ((p ^ W : Nat) : Int) * (p : Int) * r := by
              simp only [Int.mul_assoc]
        _ = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * (p : Int) * r := by
              rw [Int.mul_comm ((p ^ k : Nat) : Int) ((p ^ W : Nat) : Int)]
    rcases hWk1_lin with ⟨m1, hm1⟩
    rcases hdvd_sq with ⟨m2, hm2⟩
    have hdiff_Wk1 : ((p ^ (W + (k + 1)) : Nat) : Int) ∣
        (P.eval (z + ((p ^ k : Nat) : Int)) - P.eval z) := by
      have hWka : W + (k + 1) = W + k + 1 := by omega
      rw [hWka]
      refine ⟨m1 + m2 * Q1, ?_⟩
      rw [hQ1, hm1, hm2, Int.mul_add, Int.mul_assoc]
    have hstep_k1 : ((p ^ (k + 1) : Nat) : Int) ∣ ((z + ((p ^ k : Nat) : Int)) - z) :=
      val_slope_of_dvd_pow hp hvs hdiff_Wk1
    have hsub : z + ((p ^ k : Nat) : Int) - z = ((p ^ k : Nat) : Int) := by omega
    rw [hsub, Nat.pow_succ, Int.natCast_mul] at hstep_k1
    rcases hstep_k1 with ⟨m, hm⟩
    have h1 : ((p ^ k : Nat) : Int) * 1 = ((p ^ k : Nat) : Int) * ((p : Int) * m) := by
      rw [Int.mul_one]
      calc ((p ^ k : Nat) : Int) = ((p ^ k : Nat) : Int) * (p : Int) * m := hm
        _ = ((p ^ k : Nat) : Int) * ((p : Int) * m) := Int.mul_assoc ..
    have h2 : 1 = (p : Int) * m := Int.eq_of_mul_eq_mul_left (by omega) h1
    exact prime_not_dvd_one hp ⟨m, h2⟩
  refine ⟨c, hc_nd, fun t => ?_⟩
  rcases P.taylor_curvature z (((p ^ k : Nat) : Int) * t) with ⟨Qt, hQt⟩
  rcases hdvd_sq with ⟨r, hr⟩
  refine ⟨r * (t * t) * Qt, ?_⟩
  rw [hQt, hc, Nat.pow_add, Int.natCast_mul]
  have hlin_eq : ((p ^ k : Nat) : Int) * t * (((p ^ W : Nat) : Int) * c) =
      ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * c * t := by
    calc ((p ^ k : Nat) : Int) * t * (((p ^ W : Nat) : Int) * c)
        = ((p ^ k : Nat) : Int) * (t * (((p ^ W : Nat) : Int) * c)) := Int.mul_assoc ..
      _ = ((p ^ k : Nat) : Int) * ((((p ^ W : Nat) : Int) * c) * t) := by
            congr 1; exact Int.mul_comm ..
      _ = ((p ^ k : Nat) : Int) * ((p ^ W : Nat) : Int) * c * t := by
            simp only [Int.mul_assoc]
      _ = ((p ^ W : Nat) : Int) * ((p ^ k : Nat) : Int) * c * t := by
            rw [Int.mul_comm ((p ^ k : Nat) : Int) ((p ^ W : Nat) : Int)]
  have hsq_eq : ((p ^ k : Nat) : Int) * t * (((p ^ k : Nat) : Int) * t) * Qt =
      ((p ^ (W + k + 1) : Nat) : Int) * (r * (t * t) * Qt) := by
    have h1 : ((p ^ k : Nat) : Int) * t * (((p ^ k : Nat) : Int) * t) =
        (((p ^ k : Nat) : Int) * ((p ^ k : Nat) : Int)) * (t * t) := by
      calc ((p ^ k : Nat) : Int) * t * (((p ^ k : Nat) : Int) * t)
          = ((p ^ k : Nat) : Int) * (t * (((p ^ k : Nat) : Int) * t)) := Int.mul_assoc ..
        _ = ((p ^ k : Nat) : Int) * (((p ^ k : Nat) : Int) * (t * t)) := by
              congr 1; rw [← Int.mul_assoc, Int.mul_comm t ((p ^ k : Nat) : Int), Int.mul_assoc]
        _ = (((p ^ k : Nat) : Int) * ((p ^ k : Nat) : Int)) * (t * t) := (Int.mul_assoc ..).symm
    rw [h1, hr]
    simp only [Int.mul_assoc]
  rw [hlin_eq, hsq_eq]; omega

/-! ### Exact division-free Ruffini / Newton divided differences on `IPoly` -/

/-- Exact polynomial quotient `quoSub a P` satisfying `P(t) - P(a) = (t - a) * (quoSub a P)(t)`. -/
def IPoly.quoSub (a : Int) : IPoly → IPoly
  | [] => []
  | _ :: cs => IPoly.add cs (IPoly.scale a (IPoly.quoSub a cs))

theorem IPoly.eval_quoSub (a : Int) (P : IPoly) (t : Int) :
    P.eval t - P.eval a = (t - a) * (P.quoSub a).eval t := by
  induction P with
  | nil => simp [IPoly.quoSub, IPoly.eval]
  | cons c cs ih =>
    simp only [IPoly.quoSub, IPoly.eval, IPoly.eval_add, IPoly.eval_scale]
    have h1 : (t - a) * (IPoly.eval cs t + a * IPoly.eval (IPoly.quoSub a cs) t) =
        (t - a) * IPoly.eval cs t + a * ((t - a) * IPoly.eval (IPoly.quoSub a cs) t) := by
      rw [Int.mul_add]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm (t - a) a, Int.mul_assoc]
    rw [h1, ← ih, Int.sub_mul, Int.mul_sub]
    omega

theorem IPoly.quoSub_add (a : Int) (p q : IPoly) (t : Int) :
    ((IPoly.add p q).quoSub a).eval t = (p.quoSub a).eval t + (q.quoSub a).eval t := by
  induction p generalizing q with
  | nil => simp [IPoly.add, IPoly.quoSub, IPoly.eval]
  | cons x ps ih =>
    cases q with
    | nil => simp [IPoly.add, IPoly.quoSub, IPoly.eval]
    | cons y qs =>
      simp only [IPoly.add, IPoly.quoSub, IPoly.eval_add, IPoly.eval_scale, ih qs, Int.mul_add]
      omega

theorem IPoly.quoSub_scale (a c : Int) (p : IPoly) (t : Int) :
    ((IPoly.scale c p).quoSub a).eval t = c * (p.quoSub a).eval t := by
  induction p with
  | nil => simp [IPoly.scale, IPoly.quoSub, IPoly.eval]
  | cons x ps ih =>
    simp only [IPoly.scale, IPoly.quoSub, IPoly.eval_add, IPoly.eval_scale, ih, Int.mul_add]
    have : a * (c * IPoly.eval (IPoly.quoSub a ps) t) = c * (a * IPoly.eval (IPoly.quoSub a ps) t) := by
      rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
    rw [this]

theorem IPoly.add_nil (p : IPoly) : IPoly.add p [] = p := by
  cases p <;> rfl

theorem IPoly.add_comm (p q : IPoly) : IPoly.add p q = IPoly.add q p := by
  induction p generalizing q with
  | nil => rw [IPoly.add_nil]; rfl
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs => simp only [IPoly.add, ih qs, Int.add_comm]

theorem IPoly.add_assoc (p q r : IPoly) : IPoly.add (IPoly.add p q) r = IPoly.add p (IPoly.add q r) := by
  induction p generalizing q r with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs =>
      cases r with
      | nil => simp only [IPoly.add, IPoly.add_nil]
      | cons c rs => simp only [IPoly.add, ih qs rs, Int.add_assoc]

theorem IPoly.scale_add (c : Int) (p q : IPoly) :
    IPoly.scale c (IPoly.add p q) = IPoly.add (IPoly.scale c p) (IPoly.scale c q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => simp only [IPoly.add, IPoly.scale, IPoly.add_nil]
    | cons b qs => simp only [IPoly.add, IPoly.scale, ih qs, Int.mul_add]

theorem IPoly.scale_scale (c d : Int) (p : IPoly) :
    IPoly.scale c (IPoly.scale d p) = IPoly.scale (c * d) p := by
  induction p with
  | nil => rfl
  | cons a ps ih => simp only [IPoly.scale, ih, Int.mul_assoc]

theorem IPoly.quoSub_add_eq (a : Int) (p q : IPoly) :
    (IPoly.add p q).quoSub a = IPoly.add (p.quoSub a) (q.quoSub a) := by
  induction p generalizing q with
  | nil => rfl
  | cons x ps ih =>
    cases q with
    | nil => simp only [IPoly.add, IPoly.quoSub, IPoly.add_nil]
    | cons y qs =>
      simp only [IPoly.add, IPoly.quoSub, ih qs, IPoly.scale_add]
      rw [IPoly.add_assoc, ← IPoly.add_assoc qs, IPoly.add_comm qs (IPoly.scale a (IPoly.quoSub a ps)),
          IPoly.add_assoc, ← IPoly.add_assoc]

theorem IPoly.quoSub_scale_eq (a c : Int) (p : IPoly) :
    (IPoly.scale c p).quoSub a = IPoly.scale c (p.quoSub a) := by
  induction p with
  | nil => rfl
  | cons x ps ih =>
    simp only [IPoly.scale, IPoly.quoSub, ih, IPoly.scale_add, IPoly.scale_scale, Int.mul_comm a c]

/-- Iterated Newton divided-difference polynomial along nodes `us`. -/
def IPoly.divDiffPoly : List Int → IPoly → IPoly
  | [], P => P
  | u :: us, P => IPoly.divDiffPoly us (P.quoSub u)

theorem IPoly.divDiffPoly_nil_poly (us : List Int) : IPoly.divDiffPoly us [] = [] := by
  induction us with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem IPoly.divDiffPoly_add (us : List Int) (p q : IPoly) :
    IPoly.divDiffPoly us (IPoly.add p q) =
      IPoly.add (IPoly.divDiffPoly us p) (IPoly.divDiffPoly us q) := by
  induction us generalizing p q with
  | nil => rfl
  | cons u us ih =>
    simp only [IPoly.divDiffPoly, IPoly.quoSub_add_eq, ih]

theorem IPoly.divDiffPoly_scale (us : List Int) (c : Int) (p : IPoly) :
    IPoly.divDiffPoly us (IPoly.scale c p) = IPoly.scale c (IPoly.divDiffPoly us p) := by
  induction us generalizing p with
  | nil => rfl
  | cons u us ih =>
    simp only [IPoly.divDiffPoly, IPoly.quoSub_scale_eq, ih]

theorem IPoly.divDiffPoly_append_singleton (us : List Int) (a : Int) (P : IPoly) :
    IPoly.divDiffPoly (us ++ [a]) P = (IPoly.divDiffPoly us P).quoSub a := by
  induction us generalizing P with
  | nil => rfl
  | cons u us ih =>
    simp only [List.cons_append, IPoly.divDiffPoly, ih]

theorem IPoly.divDiffPoly_monomial_succ_cons (k : Nat) (u : Int) (us : List Int) :
    IPoly.divDiffPoly (u :: us) (IPoly.monomial (k + 1)) =
      IPoly.add (IPoly.divDiffPoly us (IPoly.monomial k))
                (IPoly.scale u (IPoly.divDiffPoly (u :: us) (IPoly.monomial k))) := by
  simp only [IPoly.divDiffPoly, IPoly.monomial, IPoly.quoSub,
    IPoly.divDiffPoly_add, IPoly.divDiffPoly_scale]

theorem IPoly.divDiffPoly_monomial_lt (k : Nat) :
    ∀ (us : List Int) (x : Int), k < us.length →
      (IPoly.divDiffPoly us (IPoly.monomial k)).eval x = 0 := by
  induction k with
  | zero =>
    intro us x hlt
    cases us with
    | nil => simp at hlt
    | cons u us' =>
      simp [IPoly.divDiffPoly, IPoly.monomial, IPoly.quoSub, IPoly.add, IPoly.scale,
        IPoly.divDiffPoly_nil_poly, IPoly.eval]
  | succ k ih =>
    intro us x hlt
    cases us with
    | nil => simp at hlt
    | cons u us' =>
      rw [IPoly.divDiffPoly_monomial_succ_cons, IPoly.eval_add, IPoly.eval_scale]
      have h1 : k < us'.length := by simp at hlt; omega
      have h2 : k < (u :: us').length := by simp at hlt; simp; omega
      rw [ih us' x h1, ih (u :: us') x h2, Int.mul_zero, Int.add_zero]

theorem IPoly.divDiffPoly_monomial_eq (k : Nat) :
    ∀ (us : List Int) (x : Int), k = us.length →
      (IPoly.divDiffPoly us (IPoly.monomial k)).eval x = 1 := by
  induction k with
  | zero =>
    intro us x heq
    cases us with
    | nil => simp [IPoly.divDiffPoly, IPoly.monomial, IPoly.eval]
    | cons _ _ => simp at heq
  | succ k ih =>
    intro us x heq
    cases us with
    | nil => simp at heq
    | cons u us' =>
      rw [IPoly.divDiffPoly_monomial_succ_cons, IPoly.eval_add, IPoly.eval_scale]
      have h1 : k = us'.length := by simp at heq; omega
      have h2 : k < (u :: us').length := by simp at heq; simp; omega
      rw [ih us' x h1, IPoly.divDiffPoly_monomial_lt k (u :: us') x h2, Int.mul_zero, Int.add_zero]

/-- Exact homogeneity of divided differences of monomials under node scaling `u ↦ m * u`. -/
theorem IPoly.divDiffPoly_monomial_scaled (k : Nat) :
    ∀ (m : Int) (us : List Int) (x : Int), us.length ≤ k →
      (IPoly.divDiffPoly (us.map (m * ·)) (IPoly.monomial k)).eval (m * x) =
        m ^ (k - us.length) * (IPoly.divDiffPoly us (IPoly.monomial k)).eval x := by
  induction k with
  | zero =>
    intro m us x hle
    cases us with
    | nil => simp [IPoly.divDiffPoly, IPoly.monomial, IPoly.eval]
    | cons _ _ => simp at hle
  | succ k ih =>
    intro m us x hle
    cases us with
    | nil =>
      simp only [List.map_nil, IPoly.divDiffPoly, IPoly.eval_monomial, List.length_nil, Nat.sub_zero]
      -- `(m * x)^(k + 1) = m^(k + 1) * x^(k + 1)`
      have hpow : ∀ n : Nat, (m * x) ^ n = m ^ n * x ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ihn]
          calc m ^ n * x ^ n * (m * x)
              = m ^ n * (x ^ n * (m * x)) := Int.mul_assoc ..
            _ = m ^ n * (m * (x ^ n * x)) := by
                  congr 1; rw [← Int.mul_assoc, Int.mul_comm (x ^ n) m, Int.mul_assoc]
            _ = (m ^ n * m) * (x ^ n * x) := (Int.mul_assoc ..).symm
      exact hpow (k + 1)
    | cons u us' =>
      simp only [List.map_cons]
      rw [IPoly.divDiffPoly_monomial_succ_cons, IPoly.divDiffPoly_monomial_succ_cons,
          IPoly.eval_add, IPoly.eval_scale, IPoly.eval_add, IPoly.eval_scale]
      have hle' : us'.length ≤ k := by simp at hle; omega
      have h1 := ih m us' x hle'
      have hsub1 : k + 1 - (u :: us').length = k - us'.length := by simp
      rw [h1, hsub1]
      by_cases hkeq : k = us'.length
      · have hlt1 : k < ((m * u) :: us'.map (m * ·)).length := by simp; omega
        have hlt2 : k < (u :: us').length := by simp; omega
        rw [IPoly.divDiffPoly_monomial_lt k _ _ hlt1,
            IPoly.divDiffPoly_monomial_lt k _ _ hlt2,
            Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero]
      · have hle2 : (u :: us').length ≤ k := by simp; omega
        have h2 := ih m (u :: us') x hle2
        simp only [List.map_cons] at h2
        rw [h2]
        have hsub2 : k - us'.length = (k - (u :: us').length) + 1 := by simp; omega
        rw [Int.mul_add]
        congr 1
        rw [hsub2, Int.pow_succ]
        calc m * u * (m ^ (k - (u :: us').length) * (IPoly.divDiffPoly (u :: us') (IPoly.monomial k)).eval x)
            = m * (u * (m ^ (k - (u :: us').length) * (IPoly.divDiffPoly (u :: us') (IPoly.monomial k)).eval x)) :=
                Int.mul_assoc ..
          _ = m * (m ^ (k - (u :: us').length) * (u * (IPoly.divDiffPoly (u :: us') (IPoly.monomial k)).eval x)) := by
                congr 1; rw [← Int.mul_assoc, Int.mul_comm u _, Int.mul_assoc]
          _ = (m ^ (k - (u :: us').length) * m) * (u * (IPoly.divDiffPoly (u :: us') (IPoly.monomial k)).eval x) := by
                rw [← Int.mul_assoc, Int.mul_comm m (m ^ (k - (u :: us').length))]

/-- Exact Vandermonde determinant product `∏_{i < j} (u_j - u_i)` on a list of integer nodes. -/
def vandermonde : List Int → Int
  | [] => 1
  | u :: us => (us.foldl (fun acc v => acc * (v - u)) 1) * vandermonde us

/-- Exact divided-difference value of a polynomial at `us ++ [x]`. -/
def IPoly.divDiffTop (us : List Int) (P : IPoly) (x : Int) : Int :=
  (IPoly.divDiffPoly us P).eval x

/-- For any polynomial `P` of exact length `d + 1` with top coefficient `lead` and `us.length = d`,
    the `d`-th divided difference is identically `lead`, yielding the exact Vandermonde valuation law. -/
theorem IPoly.divDiffPoly_top_coeff (P : IPoly) (lead : Int) :
    ∀ (us : List Int) (x : Int), us.length = P.length →
      (IPoly.divDiffPoly us (P ++ [lead])).eval x = lead := by
  induction P with
  | nil =>
    intro us x hlen
    cases us with
    | nil => simp [IPoly.divDiffPoly, IPoly.eval]
    | cons _ _ => simp at hlen
  | cons a cs ih =>
    intro us x hlen
    cases us with
    | nil => simp at hlen
    | cons u us' =>
      have hlen' : us'.length = cs.length := by simp at hlen; omega
      have hquo : IPoly.quoSub u ((a :: cs) ++ [lead]) =
          IPoly.add (cs ++ [lead]) (IPoly.scale u (IPoly.quoSub u (cs ++ [lead]))) := rfl
      simp only [IPoly.divDiffPoly]
      rw [hquo, IPoly.divDiffPoly_add, IPoly.divDiffPoly_scale, IPoly.eval_add, IPoly.eval_scale,
          ih us' x hlen']
      -- Show `divDiffPoly us' ((cs ++ [lead]).quoSub u)` evaluates to 0 because its length ≤ cs.length - 1 < us'.length
      have hzero : ∀ (Q : IPoly) (vs : List Int) (t : Int), Q.length ≤ vs.length →
          (IPoly.divDiffPoly vs Q).eval t = 0 := by
        intro Q
        induction Q with
        | nil =>
          intro vs t _
          rw [IPoly.divDiffPoly_nil_poly]; rfl
        | cons b bs ihQ =>
          intro vs t hle
          cases vs with
          | nil => simp at hle
          | cons v vs' =>
            have hle' : bs.length ≤ vs'.length := by simp at hle; omega
            simp only [IPoly.divDiffPoly, IPoly.quoSub, IPoly.divDiffPoly_add, IPoly.divDiffPoly_scale,
              IPoly.eval_add, IPoly.eval_scale]
            have h1 := ihQ vs' t hle'
            have h2 : (IPoly.divDiffPoly (v :: vs') bs).eval t = 0 :=
              ihQ (v :: vs') t (by simp; omega)
            simp only [IPoly.divDiffPoly] at h2
            rw [h1, h2, Int.mul_zero, Int.add_zero]
      have h2 : (IPoly.divDiffPoly (u :: us') (cs ++ [lead])).eval x = 0 :=
        hzero (cs ++ [lead]) (u :: us') x (by simp; omega)
      simp only [IPoly.divDiffPoly] at h2
      rw [h2, Int.mul_zero, Int.add_zero]

theorem vandermonde_divDiff_valP_exact {p W : Nat} (hp : IsPrime p)
    (P : IPoly) (lead : Int) (us : List Int) (x : Int)
    (hlen : us.length = P.length)
    (hlead_ne : lead ≠ 0) (hlead_v : valP p lead.natAbs = W)
    (hv_ne : vandermonde (us ++ [x]) ≠ 0) :
    valP p (vandermonde (us ++ [x]) * IPoly.divDiffTop us (P ++ [lead]) x).natAbs =
      W + valP p (vandermonde (us ++ [x])).natAbs := by
  dsimp [IPoly.divDiffTop]
  rw [IPoly.divDiffPoly_top_coeff P lead us x hlen, Int.natAbs_mul,
      valP_mul hp (Int.natAbs_pos.2 hv_ne) (Int.natAbs_pos.2 hlead_ne), hlead_v, Nat.add_comm]

/-! ## Section 4: Exact Typed Specialisations of Regime II -/

/-! ### Specialisation 1: Global arbitrary-degree nonlinear `p`-adic isometries `x + p^s x^d` -/

theorem int_sub_dvd_pow_sub_pow (d : Nat) (x h : Int) :
    ∃ q : Int, (x + h) ^ d - x ^ d = h * q := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨x ^ d + (x + h) * q, ?_⟩
    rw [Int.pow_succ, Int.pow_succ]
    have h1 : (x + h) ^ d * (x + h) - x ^ d * x =
        h * x ^ d + (x + h) * ((x + h) ^ d - x ^ d) := by
      have c1 : (x + h) * (x + h) ^ d = (x + h) ^ d * (x + h) := Int.mul_comm ..
      have c2 : (x + h) * x ^ d = x * x ^ d + h * x ^ d := Int.add_mul ..
      have c3 : x ^ d * x = x * x ^ d := Int.mul_comm ..
      rw [Int.mul_sub, c1, c2, c3]
      omega
    rw [h1, hq, Int.mul_add]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm (x + h) h, Int.mul_assoc]

/-- For EVERY prime `p`, EVERY `s ≥ 1`, and EVERY degree `d ≥ 2`, the nonlinear polynomial
    `G(x) = x + p^s * x^d` is globally `CurvatureDominant p 0` — hence a global `p`-adic
    isometry (`ValSlopeMap p 0`), `CosetLinear p 0`, and admits constructive unique Hensel lifting.
    Contrast directly with Regime I's `archimedean_isometry_forces_affine`. -/
theorem nonlinear_power_isometry {p s d : Nat} (hp : IsPrime p) (hs : 1 ≤ s) :
    CurvatureDominant p 0 (fun x => x + ((p ^ s : Nat) : Int) * x ^ d) ∧
    ValSlopeMap p 0 (fun x => x + ((p ^ s : Nat) : Int) * x ^ d) ∧
    CosetLinear p 0 (fun x => x + ((p ^ s : Nat) : Int) * x ^ d) := by
  have hcd : CurvatureDominant p 0 (fun x => x + ((p ^ s : Nat) : Int) * x ^ d) := by
    intro x
    refine ⟨1, prime_not_dvd_one hp, fun h => ?_⟩
    rcases int_sub_dvd_pow_sub_pow d x h with ⟨q, hq⟩
    refine ⟨((p ^ s : Nat) : Int) * q, ?_, ?_⟩
    · dsimp only
      have hp0 : ((p ^ 0 : Nat) : Int) = 1 := by simp
      rw [hp0, Int.one_mul, Int.mul_add, Int.mul_one]
      have h1 : x + h + ((p ^ s : Nat) : Int) * (x + h) ^ d - (x + ((p ^ s : Nat) : Int) * x ^ d) =
          h + ((p ^ s : Nat) : Int) * ((x + h) ^ d - x ^ d) := by
        rw [Int.mul_sub]; omega
      rw [h1, hq]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm ((p ^ s : Nat) : Int) h, Int.mul_assoc]
    · have hs' : s = (s - 1) + 1 := by omega
      refine ⟨((p ^ (s - 1) : Nat) : Int) * q, ?_⟩
      rw [hs', Nat.pow_succ, Int.natCast_mul]
      calc ((p ^ (s - 1) : Nat) : Int) * (p : Int) * q
          = (p : Int) * ((p ^ (s - 1) : Nat) : Int) * q := by
              rw [Int.mul_comm ((p ^ (s - 1) : Nat) : Int) (p : Int)]
        _ = (p : Int) * (((p ^ (s - 1) : Nat) : Int) * q) := Int.mul_assoc ..
  exact ⟨hcd, curvature_dominant_implies_val_slope hp hcd, curvature_dominant_implies_coset_linear hcd⟩

/-! ### Specialisation 2: Iteration Curvature-Collision Threshold (`s ≥ 1` exact iff + `s = 0` control) -/

/-- Exact iteration curvature-collision threshold (requires `s ≥ 1`):
    `v_p(C(p, 2) * p^(2*s)) > s + 1 ↔ (p > 2 ∨ s ≥ 2)`. -/
theorem iteration_collision_threshold_iff {p s : Nat} (hp : IsPrime p) (hs : 1 ≤ s) :
    valP p ((p * (p - 1) / 2) * p ^ (2 * s)) > s + 1 ↔ (p > 2 ∨ s ≥ 2) := by
  have hp2 := hp.1
  by_cases hpeq2 : p = 2
  · subst hpeq2
    have hbin : 2 * (2 - 1) / 2 = 1 := rfl
    rw [hbin, Nat.one_mul, valP_pow (by omega)]
    omega
  · have hpgt2 : p > 2 := by omega
    have hp_odd : p % 2 = 1 := by
      by_cases he : p % 2 = 0
      · have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
        cases hp.2 2 h2dvd with
        | inl h => omega
        | inr h => omega
      · omega
    let m := (p - 1) / 2
    have hm_eq : p - 1 = 2 * m := by omega
    have hbin : p * (p - 1) / 2 = p * m := by
      rw [hm_eq]
      have h1 : p * (2 * m) = 2 * (p * m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]
    have hm_pos : 0 < m := by omega
    have hm_lt : m < p := by omega
    have hm_nd : ¬ p ∣ m := fun hd => by
      have := Nat.le_of_dvd hm_pos hd; omega
    have hprod : p * m * p ^ (2 * s) = p ^ (2 * s + 1) * m := by
      rw [Nat.pow_succ]
      calc p * m * p ^ (2 * s)
          = p * (m * p ^ (2 * s)) := Nat.mul_assoc ..
        _ = p * (p ^ (2 * s) * m) := by rw [Nat.mul_comm m (p ^ (2 * s))]
        _ = (p * p ^ (2 * s)) * m := (Nat.mul_assoc ..).symm
        _ = (p ^ (2 * s) * p) * m := by rw [Nat.mul_comm p (p ^ (2 * s))]
    rw [hbin, hprod, valP_of_pow_mul_not_dvd hp2 hm_nd]
    constructor
    · intro _; exact Or.inl hpgt2
    · intro _; omega

/-- Formal boundary negative control at `s = 0`: for EVERY odd prime `p`,
    `v_p(C(p, 2) * p^0) = 1`, so `> 0 + 1` is FALSE even though `p > 2 ∨ 0 ≥ 2` is TRUE. -/
theorem iteration_collision_s0_counterexample {p : Nat} (hp : IsPrime p) (hodd : p > 2) :
    valP p ((p * (p - 1) / 2) * p ^ (2 * 0)) = 1 ∧
    ¬ (valP p ((p * (p - 1) / 2) * p ^ (2 * 0)) > 0 + 1) ∧
    (p > 2 ∨ 0 ≥ 2) := by
  have hp2 := hp.1
  have hp_odd : p % 2 = 1 := by
    by_cases he : p % 2 = 0
    · cases hp.2 2 (Nat.dvd_of_mod_eq_zero he) with
      | inl h => omega
      | inr h => omega
    · omega
  let m := (p - 1) / 2
  have hm_eq : p - 1 = 2 * m := by omega
  have hbin : p * (p - 1) / 2 = p * m := by
    rw [hm_eq]
    have h1 : p * (2 * m) = 2 * (p * m) := by
      rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
    rw [h1, Nat.mul_div_cancel_left _ (by omega)]
  have hm_nd : ¬ p ∣ m := fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega
  have hv : valP p ((p * (p - 1) / 2) * p ^ (2 * 0)) = 1 := by
    rw [hbin, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    have h1 : p * m = p ^ 1 * m := by rw [Nat.pow_one]
    rw [h1]
    exact valP_of_pow_mul_not_dvd hp2 hm_nd
  exact ⟨hv, by omega, Or.inl hodd⟩

/-! ### Specialisation 3: Binary Displacement Tree-Fork Closure & Coset `CurvatureDominant` (`#231`/`#245`/`#262`) -/

inductive DispTree where
  | leaf : DispTree
  | fork : DispTree → DispTree → DispTree

/-- Polynomial displacement tree generated from a base polynomial `D_leaf = p^s * H_leaf`. -/
def DispTree.evalPoly (base : IPoly) : DispTree → IPoly
  | .leaf => base
  | .fork L R =>
      let pL := DispTree.evalPoly base L
      let pR := DispTree.evalPoly base R
      IPoly.add (IPoly.comp pL (IPoly.add [0, 1] pR)) (IPoly.scale (-1) pL)

/-- Pre-Lie leading symbol tree `(G_L, G_R) ↦ G_L' * G_R`. -/
def DispTree.leadSymbol (G0 : IPoly) : DispTree → IPoly
  | .leaf => G0
  | .fork L R => IPoly.mul (DispTree.leadSymbol G0 L).deriv (DispTree.leadSymbol G0 R)

/-- Additive tree weight `W(leaf) = s`, `W(fork L R) = W(L) + W(R)`. -/
def DispTree.weight (s : Nat) : DispTree → Nat
  | .leaf => s
  | .fork L R => DispTree.weight s L + DispTree.weight s R

theorem DispTree.weight_pos {s : Nat} (hs : 1 ≤ s) (T : DispTree) : 1 ≤ T.weight s := by
  induction T with
  | leaf => exact hs
  | fork L R ihL ihR => simp only [DispTree.weight]; omega

/-- Coefficient-wise congruence modulo `p` on `IPoly`. -/
def IPoly.ModEq (p : Nat) : IPoly → IPoly → Prop
  | [], [] => True
  | a :: ps, [] => ((p : Int) ∣ a) ∧ IPoly.ModEq p ps []
  | [], b :: qs => ((p : Int) ∣ b) ∧ IPoly.ModEq p [] qs
  | a :: ps, b :: qs => ((p : Int) ∣ (a - b)) ∧ IPoly.ModEq p ps qs

theorem IPoly.modEq_eval {p : Nat} {P Q : IPoly} (h : IPoly.ModEq p P Q) (x : Int) :
    (p : Int) ∣ (P.eval x - Q.eval x) := by
  induction P generalizing Q with
  | nil =>
    induction Q with
    | nil => exact Int.dvd_zero _
    | cons b qs ihq =>
      simp only [IPoly.ModEq] at h
      rcases h with ⟨hb, hqs⟩
      rcases hb with ⟨r1, hr1⟩
      rcases ihq hqs with ⟨r2, hr2⟩
      refine ⟨-r1 + x * r2, ?_⟩
      simp only [IPoly.eval] at hr2 ⊢
      rw [Int.mul_add, Int.mul_neg, ← hr1]
      have h1 : (p : Int) * (x * r2) = x * ((p : Int) * r2) := by
        rw [← Int.mul_assoc, Int.mul_comm (p : Int) x, Int.mul_assoc]
      have h2 : x * (0 - IPoly.eval qs x) = -(x * IPoly.eval qs x) := by
        rw [Int.zero_sub, Int.mul_neg]
      rw [h1, ← hr2, h2]; omega
  | cons a ps ihp =>
    cases Q with
    | nil =>
      simp only [IPoly.ModEq] at h
      rcases h with ⟨ha, hps⟩
      rcases ha with ⟨r1, hr1⟩
      rcases ihp hps with ⟨r2, hr2⟩
      refine ⟨r1 + x * r2, ?_⟩
      simp only [IPoly.eval] at hr2 ⊢
      rw [Int.mul_add, ← hr1]
      have h1 : (p : Int) * (x * r2) = x * ((p : Int) * r2) := by
        rw [← Int.mul_assoc, Int.mul_comm (p : Int) x, Int.mul_assoc]
      have h2 : x * (IPoly.eval ps x - 0) = x * IPoly.eval ps x := by
        rw [Int.sub_zero]
      rw [h1, ← hr2, h2]; omega
    | cons b qs =>
      simp only [IPoly.ModEq] at h
      rcases h with ⟨hab, hrest⟩
      rcases hab with ⟨r1, hr1⟩
      rcases ihp hrest with ⟨r2, hr2⟩
      refine ⟨r1 + x * r2, ?_⟩
      simp only [IPoly.eval]
      rw [Int.mul_add, ← hr1]
      have : (p : Int) * (x * r2) = x * ((p : Int) * r2) := by
        rw [← Int.mul_assoc, Int.mul_comm (p : Int) x, Int.mul_assoc]
      rw [this, ← hr2, Int.mul_sub]; omega

theorem IPoly.modEq_derivAux {p : Nat} (k : Nat) {P Q : IPoly} (h : IPoly.ModEq p P Q) :
    IPoly.ModEq p (IPoly.derivAux k P) (IPoly.derivAux k Q) := by
  induction P generalizing Q k with
  | nil =>
    induction Q generalizing k with
    | nil => trivial
    | cons b qs ihq =>
      simp only [IPoly.ModEq, IPoly.derivAux] at h ⊢
      rcases h with ⟨⟨r, hr⟩, hqs⟩
      refine ⟨⟨(k : Int) * r, ?_⟩, ihq (k + 1) hqs⟩
      rw [hr, ← Int.mul_assoc, Int.mul_comm (k : Int) (p : Int), Int.mul_assoc]
  | cons a ps ihp =>
    cases Q with
    | nil =>
      simp only [IPoly.ModEq, IPoly.derivAux] at h ⊢
      rcases h with ⟨⟨r, hr⟩, hps⟩
      refine ⟨⟨(k : Int) * r, ?_⟩, ihp (k + 1) hps⟩
      rw [hr, ← Int.mul_assoc, Int.mul_comm (k : Int) (p : Int), Int.mul_assoc]
    | cons b qs =>
      simp only [IPoly.ModEq, IPoly.derivAux] at h ⊢
      rcases h with ⟨⟨r, hr⟩, hrest⟩
      refine ⟨⟨(k : Int) * r, ?_⟩, ihp (k + 1) hrest⟩
      rw [← Int.mul_sub, hr, ← Int.mul_assoc, Int.mul_comm (k : Int) (p : Int), Int.mul_assoc]

theorem IPoly.modEq_deriv {p : Nat} {P Q : IPoly} (h : IPoly.ModEq p P Q) :
    IPoly.ModEq p P.deriv Q.deriv := by
  cases P with
  | nil =>
    cases Q with
    | nil => trivial
    | cons b qs => simp only [IPoly.ModEq] at h; exact IPoly.modEq_derivAux 1 h.2
  | cons a ps =>
    cases Q with
    | nil => simp only [IPoly.ModEq] at h; exact IPoly.modEq_derivAux 1 h.2
    | cons b qs => simp only [IPoly.ModEq] at h; exact IPoly.modEq_derivAux 1 h.2

/-- Exact tree-fork closure: for ANY `DispTree T` and base polynomial `D_leaf = p^s * H_0` (`s ≥ 1`)
    with `H_0 ≡ G_0 (mod p)`, the tree displacement `D_T` factors as `D_T = p^{W_T} * H_T` with
    `H_T ≡ G_T (mod p)` coefficient-wise. -/
theorem IPoly.comp_scale_shift (P Q : IPoly) (c : Int) :
    ∃ R : IPoly, ∀ x : Int,
      P.eval (x + c * Q.eval x) - P.eval x =
        c * (P.deriv.eval x * Q.eval x + c * R.eval x) := by
  induction P with
  | nil =>
    exact ⟨[], fun _ => by simp [IPoly.eval, IPoly.deriv]⟩
  | cons a cs ih =>
    rcases ih with ⟨R', hR'⟩
    let xPlusCQ : IPoly := IPoly.add [0, 1] (IPoly.scale c Q)
    let R : IPoly := IPoly.add (IPoly.mul (IPoly.mul Q Q) (IPoly.deriv cs)) (IPoly.mul xPlusCQ R')
    refine ⟨R, fun x => ?_⟩
    have hstep := hR' x
    simp only [IPoly.eval, IPoly.eval_deriv_cons, R, xPlusCQ, IPoly.eval_add, IPoly.eval_mul,
      IPoly.eval_scale, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add]
    have hdiff : (a + (x + c * Q.eval x) * IPoly.eval cs (x + c * Q.eval x)) - (a + x * IPoly.eval cs x) =
        c * Q.eval x * IPoly.eval cs x +
          (x + c * Q.eval x) * (IPoly.eval cs (x + c * Q.eval x) - IPoly.eval cs x) := by
      have hm1 : (x + c * Q.eval x) * IPoly.eval cs x =
          x * IPoly.eval cs x + c * Q.eval x * IPoly.eval cs x := Int.add_mul ..
      rw [Int.mul_sub, hm1]; omega
    rw [hdiff, hstep]
    have hA : (x + c * Q.eval x) * (c * (IPoly.eval (IPoly.deriv cs) x * Q.eval x + c * R'.eval x)) =
        c * (x * (IPoly.eval (IPoly.deriv cs) x * Q.eval x) +
             c * (Q.eval x * Q.eval x * IPoly.eval (IPoly.deriv cs) x + (x + c * Q.eval x) * R'.eval x)) := by
      have t1 : (x + c * Q.eval x) * (c * (IPoly.eval (IPoly.deriv cs) x * Q.eval x + c * R'.eval x)) =
          c * ((x + c * Q.eval x) * (IPoly.eval (IPoly.deriv cs) x * Q.eval x + c * R'.eval x)) := by
        rw [← Int.mul_assoc, Int.mul_comm (x + c * Q.eval x) c, Int.mul_assoc]
      rw [t1]; congr 1
      rw [Int.mul_add, Int.add_mul x (c * Q.eval x) (IPoly.eval (IPoly.deriv cs) x * Q.eval x)]
      have t2 : c * Q.eval x * (IPoly.eval (IPoly.deriv cs) x * Q.eval x) =
          c * (Q.eval x * Q.eval x * IPoly.eval (IPoly.deriv cs) x) := by
        calc c * Q.eval x * (IPoly.eval (IPoly.deriv cs) x * Q.eval x)
            = c * (Q.eval x * (IPoly.eval (IPoly.deriv cs) x * Q.eval x)) := Int.mul_assoc ..
          _ = c * (Q.eval x * (Q.eval x * IPoly.eval (IPoly.deriv cs) x)) := by
                congr 2; exact Int.mul_comm ..
          _ = c * (Q.eval x * Q.eval x * IPoly.eval (IPoly.deriv cs) x) := by
                congr 1; exact (Int.mul_assoc ..).symm
      have t3 : (x + c * Q.eval x) * (c * R'.eval x) =
          c * ((x + c * Q.eval x) * R'.eval x) := by
        rw [← Int.mul_assoc, Int.mul_comm (x + c * Q.eval x) c, Int.mul_assoc]
      rw [t2, t3, Int.add_assoc, ← Int.mul_add]
    rw [hA]
    have hB : c * Q.eval x * IPoly.eval cs x = c * (IPoly.eval cs x * Q.eval x) := by
      rw [Int.mul_assoc, Int.mul_comm (Q.eval x) (IPoly.eval cs x)]
    rw [hB, ← Int.mul_add, Int.add_mul (IPoly.eval cs x) (x * IPoly.eval (IPoly.deriv cs) x) (Q.eval x),
        Int.mul_assoc x (IPoly.eval (IPoly.deriv cs) x) (Q.eval x), Int.add_assoc]

theorem IPoly.modEq_add {p : Nat} {P1 Q1 P2 Q2 : IPoly}
    (h1 : IPoly.ModEq p P1 Q1) (h2 : IPoly.ModEq p P2 Q2) :
    IPoly.ModEq p (IPoly.add P1 P2) (IPoly.add Q1 Q2) := by
  have hdvd_add : ∀ a b : Int, (p : Int) ∣ a → (p : Int) ∣ b → (p : Int) ∣ (a + b) :=
    fun a b ⟨r1, h1⟩ ⟨r2, h2⟩ => ⟨r1 + r2, by rw [Int.mul_add, ← h1, ← h2]⟩
  induction P1 generalizing Q1 P2 Q2 with
  | nil =>
    induction Q1 generalizing P2 Q2 with
    | nil => exact h2
    | cons b qs ihq =>
      simp only [IPoly.ModEq] at h1
      cases P2 with
      | nil =>
        cases Q2 with
        | nil =>
          simp only [IPoly.add, IPoly.ModEq]
          exact h1
        | cons d qs2 =>
          simp only [IPoly.ModEq] at h2
          simp only [IPoly.add, IPoly.ModEq]
          exact ⟨hdvd_add b d h1.1 h2.1, ihq (P2 := []) (Q2 := qs2) h1.2 h2.2⟩
      | cons c ps2 =>
        cases Q2 with
        | nil =>
          simp only [IPoly.ModEq] at h2
          simp only [IPoly.add, IPoly.ModEq]
          rcases h1.1 with ⟨r1, hr1⟩; rcases h2.1 with ⟨r2, hr2⟩
          exact ⟨⟨r2 - r1, by rw [Int.mul_sub, ← hr1, ← hr2]⟩,
                 by simpa [IPoly.add, IPoly.add_nil] using ihq (P2 := ps2) (Q2 := []) h1.2 h2.2⟩
        | cons d qs2 =>
          simp only [IPoly.ModEq] at h2
          simp only [IPoly.add, IPoly.ModEq]
          rcases h1.1 with ⟨r1, hr1⟩; rcases h2.1 with ⟨r2, hr2⟩
          exact ⟨⟨r2 - r1, by rw [Int.mul_sub, ← hr1, ← hr2]; omega⟩, ihq (P2 := ps2) (Q2 := qs2) h1.2 h2.2⟩
  | cons a ps ihp =>
    cases Q1 with
    | nil =>
      simp only [IPoly.ModEq] at h1
      cases P2 with
      | nil =>
        cases Q2 with
        | nil =>
          simp only [IPoly.add, IPoly.ModEq]
          exact h1
        | cons d qs2 =>
          simp only [IPoly.ModEq] at h2
          simp only [IPoly.add, IPoly.ModEq]
          rcases h1.1 with ⟨r1, hr1⟩; rcases h2.1 with ⟨r2, hr2⟩
          exact ⟨⟨r1 - r2, by rw [Int.mul_sub, ← hr1, ← hr2]⟩,
                 by simpa [IPoly.add, IPoly.add_nil] using ihp (Q1 := []) (P2 := []) (Q2 := qs2) h1.2 h2.2⟩
      | cons c ps2 =>
        cases Q2 with
        | nil =>
          simp only [IPoly.ModEq] at h2
          simp only [IPoly.add, IPoly.ModEq]
          exact ⟨hdvd_add a c h1.1 h2.1, ihp (Q1 := []) (P2 := ps2) (Q2 := []) h1.2 h2.2⟩
        | cons d qs2 =>
          simp only [IPoly.ModEq] at h2
          simp only [IPoly.add, IPoly.ModEq]
          rcases h1.1 with ⟨r1, hr1⟩; rcases h2.1 with ⟨r2, hr2⟩
          exact ⟨⟨r1 + r2, by rw [Int.mul_add, ← hr1, ← hr2]; omega⟩, ihp (Q1 := []) (P2 := ps2) (Q2 := qs2) h1.2 h2.2⟩
    | cons b qs =>
      simp only [IPoly.ModEq] at h1
      cases P2 with
      | nil =>
        cases Q2 with
        | nil =>
          simp only [IPoly.add, IPoly.ModEq]
          exact h1
        | cons d qs2 =>
          simp only [IPoly.ModEq] at h2
          simp only [IPoly.add, IPoly.ModEq]
          rcases h1.1 with ⟨r1, hr1⟩; rcases h2.1 with ⟨r2, hr2⟩
          exact ⟨⟨r1 - r2, by rw [Int.mul_sub, ← hr1, ← hr2]; omega⟩,
                 by simpa [IPoly.add, IPoly.add_nil] using ihp (Q1 := qs) (P2 := []) (Q2 := qs2) h1.2 h2.2⟩
      | cons c ps2 =>
        cases Q2 with
        | nil =>
          simp only [IPoly.ModEq] at h2
          simp only [IPoly.add, IPoly.ModEq]
          rcases h1.1 with ⟨r1, hr1⟩; rcases h2.1 with ⟨r2, hr2⟩
          exact ⟨⟨r1 + r2, by rw [Int.mul_add, ← hr1, ← hr2]; omega⟩,
                 by simpa [IPoly.add, IPoly.add_nil] using ihp (Q1 := qs) (P2 := ps2) (Q2 := []) h1.2 h2.2⟩
        | cons d qs2 =>
          simp only [IPoly.ModEq] at h2
          simp only [IPoly.add, IPoly.ModEq]
          rcases h1.1 with ⟨r1, hr1⟩; rcases h2.1 with ⟨r2, hr2⟩
          exact ⟨⟨r1 + r2, by rw [Int.mul_add, ← hr1, ← hr2]; omega⟩, ihp (Q1 := qs) (P2 := ps2) (Q2 := qs2) h1.2 h2.2⟩

theorem IPoly.modEq_scale_zero {p : Nat} {c : Int} (hc : (p : Int) ∣ c) (P : IPoly) :
    IPoly.ModEq p (IPoly.scale c P) [] := by
  induction P with
  | nil => simp [IPoly.scale, IPoly.ModEq]
  | cons a ps ih =>
    simp only [IPoly.scale, IPoly.ModEq]
    rcases hc with ⟨r, hr⟩
    refine ⟨⟨r * a, ?_⟩, ih⟩
    rw [hr, Int.mul_assoc]

theorem IPoly.modEq_scale {p : Nat} {c d : Int} (hcd : (p : Int) ∣ (c - d))
    {P Q : IPoly} (h : IPoly.ModEq p P Q) :
    IPoly.ModEq p (IPoly.scale c P) (IPoly.scale d Q) := by
  induction P generalizing Q with
  | nil =>
    induction Q with
    | nil => simp [IPoly.scale, IPoly.ModEq]
    | cons b qs ihq =>
      simp only [IPoly.scale, IPoly.ModEq] at h ⊢
      rcases h.1 with ⟨r, hr⟩
      exact ⟨⟨d * r, by rw [hr, ← Int.mul_assoc, Int.mul_comm d (p : Int), Int.mul_assoc]⟩, ihq h.2⟩
  | cons a ps ihp =>
    cases Q with
    | nil =>
      simp only [IPoly.scale, IPoly.ModEq] at h ⊢
      rcases h.1 with ⟨r, hr⟩
      exact ⟨⟨c * r, by rw [hr, ← Int.mul_assoc, Int.mul_comm c (p : Int), Int.mul_assoc]⟩, ihp h.2⟩
    | cons b qs =>
      simp only [IPoly.scale, IPoly.ModEq] at h ⊢
      rcases hcd with ⟨rc, hrc⟩
      rcases h.1 with ⟨ra, hra⟩
      refine ⟨⟨rc * a + d * ra, ?_⟩, ihp h.2⟩
      have h1 : c * a - d * b = (c - d) * a + d * (a - b) := by
        rw [Int.sub_mul, Int.mul_sub]; omega
      rw [h1, hrc, hra, Int.mul_add, Int.mul_assoc]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm d (p : Int), Int.mul_assoc]

theorem IPoly.modEq_mul {p : Nat} {P1 Q1 P2 Q2 : IPoly}
    (h1 : IPoly.ModEq p P1 Q1) (h2 : IPoly.ModEq p P2 Q2) :
    IPoly.ModEq p (IPoly.mul P1 P2) (IPoly.mul Q1 Q2) := by
  induction P1 generalizing Q1 with
  | nil =>
    induction Q1 with
    | nil => simp [IPoly.mul, IPoly.ModEq]
    | cons b qs ihq =>
      simp only [IPoly.ModEq] at h1
      simp only [IPoly.mul]
      have hsc : IPoly.ModEq p [] (IPoly.scale b Q2) := by
        clear ihq h2
        induction Q2 with
        | nil => simp [IPoly.scale, IPoly.ModEq]
        | cons d ds ihd =>
          simp only [IPoly.scale, IPoly.ModEq]
          rcases h1.1 with ⟨r, hr⟩
          exact ⟨⟨r * d, by rw [hr, Int.mul_assoc]⟩, ihd⟩
      have hmul : IPoly.ModEq p [] (IPoly.mulX (IPoly.mul qs Q2)) := by
        simp only [IPoly.mulX, IPoly.ModEq]
        exact ⟨Int.dvd_zero _, ihq h1.2⟩
      exact IPoly.modEq_add hsc hmul
  | cons a ps ihp =>
    cases Q1 with
    | nil =>
      simp only [IPoly.ModEq] at h1
      simp only [IPoly.mul]
      have hsc : IPoly.ModEq p (IPoly.scale a P2) [] := IPoly.modEq_scale_zero h1.1 P2
      have hmul : IPoly.ModEq p (IPoly.mulX (IPoly.mul ps P2)) [] := by
        simp only [IPoly.mulX, IPoly.ModEq]
        exact ⟨Int.dvd_zero _, ihp h1.2⟩
      have := IPoly.modEq_add hsc hmul
      simpa [IPoly.add] using this
    | cons b qs =>
      simp only [IPoly.ModEq] at h1
      simp only [IPoly.mul]
      have hsc : IPoly.ModEq p (IPoly.scale a P2) (IPoly.scale b Q2) :=
        IPoly.modEq_scale h1.1 h2
      have hmul : IPoly.ModEq p (IPoly.mulX (IPoly.mul ps P2)) (IPoly.mulX (IPoly.mul qs Q2)) := by
        simp only [IPoly.mulX, IPoly.ModEq]
        exact ⟨Int.dvd_zero _, ihp h1.2⟩
      exact IPoly.modEq_add hsc hmul

/-- **Tree-Fork Curvature Closure**: for EVERY binary tree `T` and base displacement
    `D_leaf(x) = p^s * H_0(x)` (`s ≥ 1`, `H_0 ≡ G_0 mod p`), `D_T` factors as `p^{W_T} * H_T`
    for an exact integer polynomial `H_T ≡ G_T (mod p)`. -/
theorem tree_fork_curvature_closure {p s : Nat} (hs : 1 ≤ s) (H0 G0 : IPoly)
    (h0 : IPoly.ModEq p H0 G0) (T : DispTree) :
    ∃ HT : IPoly, IPoly.ModEq p HT (T.leadSymbol G0) ∧
      ∀ x : Int, (T.evalPoly (IPoly.scale ((p ^ s : Nat) : Int) H0)).eval x =
        ((p ^ (T.weight s) : Nat) : Int) * HT.eval x := by
  induction T with
  | leaf =>
    exact ⟨H0, h0, fun x => by simp [DispTree.evalPoly, DispTree.weight, IPoly.eval_scale]⟩
  | fork L R ihL ihR =>
    rcases ihL with ⟨HL, hHL_mod, hHL_eval⟩
    rcases ihR with ⟨HR, hHR_mod, hHR_eval⟩
    rcases IPoly.comp_scale_shift HL HR ((p ^ (R.weight s) : Nat) : Int) with ⟨Rrem, hRrem⟩
    let Hfork := IPoly.add (IPoly.mul HL.deriv HR)
                           (IPoly.scale ((p ^ (R.weight s) : Nat) : Int) Rrem)
    refine ⟨Hfork, ?_, fun x => ?_⟩
    · have hWR_pos : 1 ≤ R.weight s := DispTree.weight_pos hs R
      have hp_dvd : (p : Int) ∣ ((p ^ (R.weight s) : Nat) : Int) := by
        have hw : R.weight s = (R.weight s - 1) + 1 := by omega
        refine ⟨((p ^ (R.weight s - 1) : Nat) : Int), ?_⟩
        conv => lhs; rw [hw, Nat.pow_succ, Int.natCast_mul, Int.mul_comm]
      have h1 : IPoly.ModEq p (IPoly.mul HL.deriv HR)
                              (IPoly.mul (L.leadSymbol G0).deriv (R.leadSymbol G0)) :=
        IPoly.modEq_mul (IPoly.modEq_deriv hHL_mod) hHR_mod
      have h2 : IPoly.ModEq p (IPoly.scale ((p ^ (R.weight s) : Nat) : Int) Rrem) [] :=
        IPoly.modEq_scale_zero hp_dvd Rrem
      have hadd := IPoly.modEq_add h1 h2
      simpa [Hfork, DispTree.leadSymbol, IPoly.add_nil] using hadd
    · simp only [DispTree.evalPoly, DispTree.weight, IPoly.eval_add, IPoly.eval_comp,
        IPoly.eval_scale, IPoly.eval, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add]
      rw [hHR_eval x, hHL_eval (x + ((p ^ (R.weight s) : Nat) : Int) * HR.eval x), hHL_eval x]
      have hsub : ((p ^ (L.weight s) : Nat) : Int) * HL.eval (x + ((p ^ (R.weight s) : Nat) : Int) * HR.eval x) +
          (-1) * (((p ^ (L.weight s) : Nat) : Int) * HL.eval x) =
          ((p ^ (L.weight s) : Nat) : Int) *
            (HL.eval (x + ((p ^ (R.weight s) : Nat) : Int) * HR.eval x) - HL.eval x) := by
        rw [Int.mul_sub, Int.neg_mul, Int.one_mul]; omega
      rw [hsub, hRrem x, ← Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add]
      simp only [Hfork, IPoly.eval_add, IPoly.eval_mul, IPoly.eval_scale]

/-- **Coset Tree Rigidity**: on any coset `x = u + p * z` where `p ∤ G_T'(u)`, the rescaled
    tree displacement `z ↦ D_T(u + p * z)` is a typed instance of `CurvatureDominant p (W_T + 1)`
    (hence automatically a shifted `p`-adic isometry `ValSlopeMap` with constructive unique
    Hensel lifting and linear Newton–Hensel step). -/
theorem tree_coset_curvature_dominant {p s : Nat} (hp : IsPrime p) (hs : 1 ≤ s)
    (H0 G0 : IPoly) (h0 : IPoly.ModEq p H0 G0) (T : DispTree) (u : Int)
    (hunit : ¬ ((p : Int) ∣ (T.leadSymbol G0).deriv.eval u)) :
    CurvatureDominant p (T.weight s + 1)
      (fun z => (T.evalPoly (IPoly.scale ((p ^ s : Nat) : Int) H0)).eval (u + (p : Int) * z)) ∧
    ValSlopeMap p (T.weight s + 1)
      (fun z => (T.evalPoly (IPoly.scale ((p ^ s : Nat) : Int) H0)).eval (u + (p : Int) * z)) := by
  rcases tree_fork_curvature_closure hs H0 G0 h0 T with ⟨HT, hHT_mod, hHT_eval⟩
  have hcd : CurvatureDominant p (T.weight s + 1)
      (fun z => (T.evalPoly (IPoly.scale ((p ^ s : Nat) : Int) H0)).eval (u + (p : Int) * z)) := by
    intro z
    refine ⟨(T.leadSymbol G0).deriv.eval u, hunit, fun d => ?_⟩
    rcases HT.taylor_curvature (u + (p : Int) * z) ((p : Int) * d) with ⟨Q1, hQ1⟩
    rcases HT.deriv.sub_dvd_eval_sub u ((p : Int) * z) with ⟨Q2, hQ2⟩
    rcases IPoly.modEq_eval (IPoly.modEq_deriv hHT_mod) u with ⟨Q3, hQ3⟩
    refine ⟨(p : Int) * (z * Q2 + Q3 + d * Q1), ?_, ⟨z * Q2 + Q3 + d * Q1, rfl⟩⟩
    dsimp only
    rw [hHT_eval (u + (p : Int) * (z + d)), hHT_eval (u + (p : Int) * z)]
    have harg : u + (p : Int) * (z + d) = (u + (p : Int) * z) + (p : Int) * d := by
      rw [Int.mul_add, Int.add_assoc]
    rw [harg, ← Int.mul_sub, hQ1]
    have hder : HT.deriv.eval (u + (p : Int) * z) =
        (T.leadSymbol G0).deriv.eval u + (p : Int) * (z * Q2 + Q3) := by
      have h2 : HT.deriv.eval (u + (p : Int) * z) - HT.deriv.eval u = (p : Int) * (z * Q2) := by
        rw [hQ2, Int.mul_assoc]
      rw [Int.mul_add]; omega
    rw [hder, Nat.pow_succ, Int.natCast_mul]
    have hinner : (p : Int) * d * ((T.leadSymbol G0).deriv.eval u + (p : Int) * (z * Q2 + Q3)) +
        (p : Int) * d * ((p : Int) * d) * Q1 =
        (p : Int) * d * ((T.leadSymbol G0).deriv.eval u + (p : Int) * (z * Q2 + Q3 + d * Q1)) := by
      have hsq : (p : Int) * d * ((p : Int) * d) * Q1 = (p : Int) * d * ((p : Int) * (d * Q1)) := by
        rw [Int.mul_assoc ((p : Int) * d) ((p : Int) * d) Q1, Int.mul_assoc (p : Int) d Q1]
      rw [hsq, ← Int.mul_add, Int.add_assoc, ← Int.mul_add]
    rw [hinner]
    simp only [Int.mul_assoc]
  exact ⟨hcd, curvature_dominant_implies_val_slope hp hcd⟩

/-! ### Specialisation 4: Reversed Laguerre Mixed-Difference 2-Adic Parity Dichotomy (`#260`) -/

/-- Exact step form for mixed-difference reversed Laguerre polynomials `B(x) = Δ_{h_1}⋯Δ_{h_r} R_{a,b}(2x)`:
    `B(x + d) - B(x) = 2^n * d * (1 + U * (d + S) + 2 * r)`. -/
def HasLaguerreStep (n : Nat) (U S : Int) (B : Int → Int) : Prop :=
  ∀ x d : Int, ∃ r : Int, B (x + d) - B x = ((2 ^ n : Nat) : Int) * d * (1 + U * (d + S) + 2 * r)

/-- Every normal-form polynomial `c0 + 2^n * (x + U*(x^2 + S*x)) + 2^{n+1} * P(x)` satisfies
    `HasLaguerreStep n U S`. -/
theorem laguerre_poly_normal_form (n : Nat) (c0 U S : Int) (P : IPoly) :
    HasLaguerreStep n U S (fun x =>
      c0 + ((2 ^ n : Nat) : Int) * (x + U * (x * x + S * x)) + ((2 ^ (n + 1) : Nat) : Int) * P.eval x) := by
  intro x d
  rcases P.sub_dvd_eval_sub x d with ⟨qP, hqP⟩
  refine ⟨U * x + qP, ?_⟩
  have hpow : ((2 ^ (n + 1) : Nat) : Int) = ((2 ^ n : Nat) : Int) * 2 := by
    rw [Nat.pow_succ, Int.natCast_mul]; rfl
  dsimp only
  rw [hpow]
  have h1 : (c0 + ((2 ^ n : Nat) : Int) * ((x + d) + U * ((x + d) * (x + d) + S * (x + d))) +
        ((2 ^ n : Nat) : Int) * 2 * P.eval (x + d)) -
      (c0 + ((2 ^ n : Nat) : Int) * (x + U * (x * x + S * x)) +
        ((2 ^ n : Nat) : Int) * 2 * P.eval x) =
      ((2 ^ n : Nat) : Int) * (d + U * (d * (d + 2 * x + S)) + 2 * (P.eval (x + d) - P.eval x)) := by
    have hsq : ((x + d) * (x + d) + S * (x + d)) - (x * x + S * x) = d * (d + 2 * x + S) := by
      simp only [Int.add_mul, Int.mul_add]
      have c1 : d * x = x * d := Int.mul_comm ..
      have c2 : d * (2 * x) = x * d + x * d := by
        rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc, c1]; omega
      have c3 : d * S = S * d := Int.mul_comm ..
      rw [c1, c2, c3]; omega
    have hU : U * ((x + d) * (x + d) + S * (x + d)) - U * (x * x + S * x) =
        U * (d * (d + 2 * x + S)) := by rw [← Int.mul_sub, hsq]
    have hinner : ((x + d) + U * ((x + d) * (x + d) + S * (x + d))) - (x + U * (x * x + S * x)) =
        d + U * (d * (d + 2 * x + S)) := by omega
    have hL : ((2 ^ n : Nat) : Int) * ((x + d) + U * ((x + d) * (x + d) + S * (x + d))) -
        ((2 ^ n : Nat) : Int) * (x + U * (x * x + S * x)) =
        ((2 ^ n : Nat) : Int) * (d + U * (d * (d + 2 * x + S))) := by
      rw [← Int.mul_sub, hinner]
    have hR : ((2 ^ n : Nat) : Int) * 2 * P.eval (x + d) - ((2 ^ n : Nat) : Int) * 2 * P.eval x =
        ((2 ^ n : Nat) : Int) * (2 * (P.eval (x + d) - P.eval x)) := by
      rw [Int.mul_assoc ((2 ^ n : Nat) : Int) 2, Int.mul_assoc ((2 ^ n : Nat) : Int) 2,
          ← Int.mul_sub, ← Int.mul_sub]
    rw [Int.mul_add ((2 ^ n : Nat) : Int) (d + U * (d * (d + 2 * x + S)))]; omega
  rw [h1, hqP, Int.mul_assoc]
  congr 1
  have h2 : U * (d * (d + 2 * x + S)) = d * (U * (d + S) + 2 * (U * x)) := by
    rw [← Int.mul_assoc, Int.mul_comm U d, Int.mul_assoc]
    congr 1
    simp only [Int.mul_add]
    have : U * (2 * x) = 2 * (U * x) := by
      rw [← Int.mul_assoc, Int.mul_comm U 2, Int.mul_assoc]
    rw [this]; omega
  have h3 : 2 * (d * qP) = d * (2 * qP) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 d, Int.mul_assoc]
  rw [h2, h3, Int.mul_add d (1 + U * (d + S)) (2 * (U * x + qP)),
      Int.mul_add d 1 (U * (d + S)), Int.mul_one, Int.mul_add 2 (U * x) qP,
      Int.mul_add d (U * (d + S)) (2 * (U * x)), Int.mul_add d (2 * (U * x)) (2 * qP)]
  omega

/-- Exact Laguerre step congruence modulo `2^{n+k+1}`. -/
theorem laguerre_step_congruence {n : Nat} {U S : Int} {B : Int → Int}
    (hB : HasLaguerreStep n U S B) (x : Int) (k : Nat) (t : Int) :
    ((2 ^ (n + k + 1) : Nat) : Int) ∣
      (B (x + ((2 ^ k : Nat) : Int) * t) - B x -
        ((2 ^ (n + k) : Nat) : Int) * t * (1 + U * (((2 ^ k : Nat) : Int) * t + S))) := by
  rcases hB x (((2 ^ k : Nat) : Int) * t) with ⟨r, hr⟩
  refine ⟨t * r, ?_⟩
  rw [hr, Nat.pow_succ, Nat.pow_add, Int.natCast_mul, Int.natCast_mul]
  have hL : ((2 ^ n : Nat) : Int) * (((2 ^ k : Nat) : Int) * t) *
      (1 + U * (((2 ^ k : Nat) : Int) * t + S) + 2 * r) -
      ((2 ^ n : Nat) : Int) * ((2 ^ k : Nat) : Int) * t *
      (1 + U * (((2 ^ k : Nat) : Int) * t + S)) =
      ((2 ^ n : Nat) : Int) * ((2 ^ k : Nat) : Int) * t * (2 * r) := by
    rw [← Int.mul_assoc ((2 ^ n : Nat) : Int) ((2 ^ k : Nat) : Int) t, Int.mul_add]; omega
  rw [hL]
  calc ((2 ^ n : Nat) : Int) * ((2 ^ k : Nat) : Int) * t * (2 * r)
      = ((2 ^ n : Nat) : Int) * ((2 ^ k : Nat) : Int) * (t * (2 * r)) := Int.mul_assoc ..
    _ = ((2 ^ n : Nat) : Int) * ((2 ^ k : Nat) : Int) * (2 * (t * r)) := by
          congr 1; rw [← Int.mul_assoc, Int.mul_comm t 2, Int.mul_assoc]
    _ = ((2 ^ n : Nat) : Int) * ((2 ^ k : Nat) : Int) * 2 * (t * r) := (Int.mul_assoc ..).symm

/-- **Reversed Laguerre 2-Adic Parity Dichotomy (`#260`)**:
    `CurvatureDominant 2 n B ↔ ValSlopeMap 2 n B ↔ (2 : Int) ∣ U`, with explicit odd-`U`
    obstruction witnesses at `d = 1` (even `S`) and `d = 2` (odd `S`). -/
theorem laguerre_curvature_dominant_iff_even_U {n : Nat} {U S : Int} {B : Int → Int}
    (hB : HasLaguerreStep n U S B) :
    (CurvatureDominant 2 n B ↔ (2 : Int) ∣ U) ∧ (ValSlopeMap 2 n B ↔ (2 : Int) ∣ U) := by
  have h_imp_cd : (2 : Int) ∣ U → CurvatureDominant 2 n B := by
    intro ⟨u0, hu0⟩ x
    refine ⟨1, by omega, fun d => ?_⟩
    rcases hB x d with ⟨r, hr⟩
    refine ⟨2 * (u0 * (d + S) + r), ?_, ⟨u0 * (d + S) + r, rfl⟩⟩
    rw [hr, hu0]
    congr 1
    rw [Int.mul_add 2 (u0 * (d + S)) r, Int.mul_assoc 2 u0 (d + S), Int.add_assoc]
  have h_vs_imp : ValSlopeMap 2 n B → (2 : Int) ∣ U := by
    intro hvs
    by_cases hU : (2 : Int) ∣ U
    · exact hU
    · exfalso
      by_cases hS : (2 : Int) ∣ S
      · -- Even `S`: obstruction witness at `x = 0, d = 1`
        rcases hB 0 1 with ⟨r, hr⟩
        rw [Int.zero_add, Int.mul_one] at hr
        have heven : (2 : Int) ∣ (1 + U * (1 + S) + 2 * r) := by
          rcases hS with ⟨s0, hs0⟩
          have hUodd : ∃ u0 : Int, U = 2 * u0 + 1 := ⟨U / 2, by omega⟩
          rcases hUodd with ⟨u0, hu0⟩
          refine ⟨1 + u0 + (2 * u0 + 1) * s0 + r, ?_⟩
          rw [hs0, hu0, Int.mul_add, Int.mul_one]
          have : (2 * u0 + 1) * (2 * s0) = 2 * ((2 * u0 + 1) * s0) := by
            rw [← Int.mul_assoc, Int.mul_comm (2 * u0 + 1) 2, Int.mul_assoc]
          omega
        rcases heven with ⟨q, hq⟩
        have h10 : (1 : Int) ≠ 0 := by omega
        have ⟨hBne, hvB⟩ := hvs 1 0 h10
        have hB0 : B 1 - B 0 ≠ 0 := by omega
        have hdvd : ((2 ^ (n + 1) : Nat) : Int) ∣ (B 1 - B 0) := by
          refine ⟨q, ?_⟩
          rw [hr, hq, Nat.pow_succ, Int.natCast_mul, Int.mul_assoc]; rfl
        have hge : n + 1 ≤ valP 2 (B 1 - B 0).natAbs := (powP_dvd_int_iff (by omega) hB0).1 hdvd
        have hv1 : valP 2 ((1 : Int) - 0).natAbs = 0 := rfl
        omega
      · -- Odd `S`: obstruction witness at `x = 0, d = 2`
        rcases hB 0 2 with ⟨r, hr⟩
        rw [Int.zero_add] at hr
        have heven : (2 : Int) ∣ (1 + U * (2 + S) + 2 * r) := by
          have hUodd : ∃ u0 : Int, U = 2 * u0 + 1 := ⟨U / 2, by omega⟩
          have hSodd : ∃ s0 : Int, S = 2 * s0 + 1 := ⟨S / 2, by omega⟩
          rcases hUodd with ⟨u0, hu0⟩
          rcases hSodd with ⟨s0, hs0⟩
          refine ⟨1 + u0 + (2 * u0 + 1) * (s0 + 1) + r, ?_⟩
          rw [hs0, hu0]
          have h1 : 2 + (2 * s0 + 1) = 2 * (s0 + 1) + 1 := by omega
          rw [h1, Int.mul_add, Int.mul_one]
          have h2 : (2 * u0 + 1) * (2 * (s0 + 1)) = 2 * ((2 * u0 + 1) * (s0 + 1)) := by
            rw [← Int.mul_assoc, Int.mul_comm (2 * u0 + 1) 2, Int.mul_assoc]
          omega
        rcases heven with ⟨q, hq⟩
        have h20 : (2 : Int) ≠ 0 := by omega
        have ⟨hBne, hvB⟩ := hvs 2 0 h20
        have hB0 : B 2 - B 0 ≠ 0 := by omega
        have hdvd : ((2 ^ (n + 2) : Nat) : Int) ∣ (B 2 - B 0) := by
          refine ⟨q, ?_⟩
          have hpow : ((2 ^ (n + 2) : Nat) : Int) = ((2 ^ n : Nat) : Int) * 2 * 2 := by
            rw [Nat.pow_succ, Nat.pow_succ, Int.natCast_mul, Int.natCast_mul]; rfl
          rw [hr, hq, hpow]
          simp only [Int.mul_assoc]
        have hge : n + 2 ≤ valP 2 (B 2 - B 0).natAbs := (powP_dvd_int_iff (by omega) hB0).1 hdvd
        have hv2 : valP 2 ((2 : Int) - 0).natAbs = 1 := rfl
        omega
  exact ⟨⟨fun hcd => h_vs_imp (curvature_dominant_implies_val_slope isPrime_2 hcd), h_imp_cd⟩,
         ⟨h_vs_imp, fun hU => curvature_dominant_implies_val_slope isPrime_2 (h_imp_cd hU)⟩⟩

/-! ### Specialisation 5: Power-of-Two Bessel Divided-Difference 2-Adic Dichotomy (`#252`) -/

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + popcountAux fuel (n / 2)

def popcount (n : Nat) : Nat := popcountAux n n

private theorem popcountAux_eq_of_ge :
    ∀ {f1 f2 n : Nat}, n ≤ f1 → n ≤ f2 → popcountAux f1 n = popcountAux f2 n
  | 0, _, n, h1, _ => by
      have hn : n = 0 := by omega
      subst hn
      cases ‹Nat› <;> rfl
  | f1 + 1, 0, n, _, h2 => by
      have hn : n = 0 := by omega
      subst hn; rfl
  | f1 + 1, f2 + 1, n, h1, h2 => by
      simp only [popcountAux]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        rw [popcountAux_eq_of_ge (f1 := f1) (f2 := f2) (n := n / 2) (by omega) (by omega)]

theorem popcount_zero : popcount 0 = 0 := rfl

theorem popcount_succ_eq (n : Nat) :
    popcount (n + 1) = (n + 1) % 2 + popcount ((n + 1) / 2) := by
  dsimp [popcount, popcountAux]
  rw [popcountAux_eq_of_ge (f1 := n) (f2 := (n + 1) / 2) (n := (n + 1) / 2) (by omega) (Nat.le_refl _)]

theorem popcount_even (k : Nat) : popcount (2 * k) = popcount k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, popcount_succ_eq]
    have hm : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hd : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hm, hd, Nat.zero_add]

theorem popcount_odd (k : Nat) : popcount (2 * k + 1) = 1 + popcount k := by
  rw [popcount_succ_eq]
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  rw [hm, hd]

theorem popcount_pow2 (r : Nat) : popcount (2 ^ r) = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm, popcount_even, ih]

theorem popcount_pos_of_pos {n : Nat} (hn : 0 < n) : 1 ≤ popcount n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      by_cases hmod : (m + 1) % 2 = 1
      · rw [popcount_succ_eq, hmod]; omega
      · have h2 : m + 1 = 2 * ((m + 1) / 2) := by omega
        have hpos : 0 < (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 < m + 1 := by omega
        rw [h2, popcount_even]
        exact ih _ hlt hpos

theorem popcount_pow2_mul_add (r : Nat) :
    ∀ a b : Nat, b < 2 ^ r → popcount (2 ^ r * a + b) = popcount a + popcount b := by
  induction r with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0; simp [popcount_zero]
  | succ r ih =>
    intro a b hb
    have hdiv : b / 2 < 2 ^ r := by rw [Nat.pow_succ] at hb; omega
    have hsplit : 2 ^ (r + 1) * a + b = 2 * (2 ^ r * a + b / 2) + b % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
      omega
    by_cases hbm : b % 2 = 0
    · have hb2 : b = 2 * (b / 2) := by omega
      rw [hsplit, hbm, Nat.add_zero, popcount_even, ih a (b / 2) hdiv]
      conv => rhs; rw [hb2, popcount_even]
    · have hbm1 : b % 2 = 1 := by omega
      have hb2 : b = 2 * (b / 2) + 1 := by omega
      rw [hsplit, hbm1, popcount_odd, ih a (b / 2) hdiv]
      conv => rhs; rw [hb2, popcount_odd]
      omega

theorem popcount_add_le : ∀ a b : Nat, popcount (a + b) ≤ popcount a + popcount b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero => simp [popcount_zero]
    | succ a' =>
      have hx_half : (a' + 1) / 2 < a' + 1 := by omega
      by_cases hxm : (a' + 1) % 2 = 0
      · by_cases hbm : b % 2 = 0
        · have hx2 : a' + 1 = 2 * ((a' + 1) / 2) := by omega
          have hb2 : b = 2 * (b / 2) := by omega
          have hsum : (a' + 1) + b = 2 * ((a' + 1) / 2 + b / 2) := by omega
          rw [hsum, popcount_even]
          conv => rhs; rw [hx2, hb2, popcount_even, popcount_even]
          exact ih ((a' + 1) / 2) hx_half (b / 2)
        · have hx2 : a' + 1 = 2 * ((a' + 1) / 2) := by omega
          have hb2 : b = 2 * (b / 2) + 1 := by omega
          have hsum : (a' + 1) + b = 2 * ((a' + 1) / 2 + b / 2) + 1 := by omega
          rw [hsum, popcount_odd]
          conv => rhs; rw [hx2, hb2, popcount_even, popcount_odd]
          have := ih ((a' + 1) / 2) hx_half (b / 2); omega
      · by_cases hbm : b % 2 = 0
        · have hx2 : a' + 1 = 2 * ((a' + 1) / 2) + 1 := by omega
          have hb2 : b = 2 * (b / 2) := by omega
          have hsum : (a' + 1) + b = 2 * ((a' + 1) / 2 + b / 2) + 1 := by omega
          rw [hsum, popcount_odd]
          conv => rhs; rw [hx2, hb2, popcount_odd, popcount_even]
          have := ih ((a' + 1) / 2) hx_half (b / 2); omega
        · have hx2 : a' + 1 = 2 * ((a' + 1) / 2) + 1 := by omega
          have hb2 : b = 2 * (b / 2) + 1 := by omega
          have hsum : (a' + 1) + b = 2 * ((a' + 1) / 2 + (b / 2 + 1)) := by omega
          rw [hsum, popcount_even]
          conv => rhs; rw [hx2, hb2, popcount_odd, popcount_odd]
          have h1 := ih ((a' + 1) / 2) hx_half (b / 2 + 1)
          have h2 : popcount (b / 2 + 1) ≤ popcount (b / 2) + 1 := by
            have hstep : ∀ m : Nat, popcount (m + 1) ≤ popcount m + 1 := fun m => by
              induction m using Nat.strongRecOn with
              | ind m ihm =>
                by_cases hm : m % 2 = 0
                · have hme : m = 2 * (m / 2) := by omega
                  rw [hme, popcount_odd, popcount_even]; omega
                · have hmo : m = 2 * (m / 2) + 1 := by omega
                  have hm1 : m + 1 = 2 * (m / 2 + 1) := by omega
                  rw [hm1, popcount_even]
                  conv => rhs; rw [hmo, popcount_odd]
                  have := ihm (m / 2) (by omega); omega
            exact hstep (b / 2)
          omega

theorem valP2_succ_add_popcount (n : Nat) :
    valP 2 (n + 1) + popcount (n + 1) = popcount n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hmod : n % 2 = 0
    · have hne : n = 2 * (n / 2) := by omega
      have hv0 : valP 2 (n + 1) = 0 := valP_of_not_dvd (by omega)
      rw [hv0, Nat.zero_add, hne, popcount_odd, popcount_even]; omega
    · have hno : n = 2 * (n / 2) + 1 := by omega
      have hns : n + 1 = 2 * (n / 2 + 1) := by omega
      rw [hns, valP_p_mul (by omega) (by omega), popcount_even]
      conv => rhs; rw [hno, popcount_odd]
      have := ih (n / 2) (by omega); omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Legendre's 2-adic factorial theorem: `valP 2 (n!) + popcount n = n`. -/
theorem legendre_valP2_fact (n : Nat) : valP 2 (fact n) + popcount n = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change valP 2 ((n + 1) * fact n) + popcount (n + 1) = n + 1
    rw [valP_mul isPrime_2 (by omega : 0 < n + 1) (fact_pos n)]
    have hstep := valP2_succ_add_popcount n
    omega

def doubleFactOdd : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 1) * doubleFactOdd k

theorem doubleFactOdd_pos (k : Nat) : 0 < doubleFactOdd k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (by omega) ih

theorem fact_two_mul (k : Nat) : fact (2 * k) = 2 ^ k * fact k * doubleFactOdd k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, fact, fact, ih, Nat.pow_succ, fact, doubleFactOdd]
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h2]
    have a1 : 2 * (k + 1) * ((2 * k + 1) * (2 ^ k * fact k * doubleFactOdd k)) =
        2 * (2 ^ k * ((k + 1) * (fact k * ((2 * k + 1) * doubleFactOdd k)))) := by
      calc 2 * (k + 1) * ((2 * k + 1) * (2 ^ k * fact k * doubleFactOdd k))
          = 2 * ((k + 1) * ((2 * k + 1) * (2 ^ k * (fact k * doubleFactOdd k)))) := by
              simp only [Nat.mul_assoc]
        _ = 2 * ((k + 1) * (2 ^ k * ((2 * k + 1) * (fact k * doubleFactOdd k)))) := by
              congr 2; rw [← Nat.mul_assoc, Nat.mul_comm (2 * k + 1) (2 ^ k), Nat.mul_assoc]
        _ = 2 * (2 ^ k * ((k + 1) * ((2 * k + 1) * (fact k * doubleFactOdd k)))) := by
              congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) (2 ^ k), Nat.mul_assoc]
        _ = 2 * (2 ^ k * ((k + 1) * (fact k * ((2 * k + 1) * doubleFactOdd k)))) := by
              congr 3; rw [← Nat.mul_assoc, Nat.mul_comm (2 * k + 1) (fact k), Nat.mul_assoc]
    rw [a1, ← Nat.mul_assoc 2 (2 ^ k), Nat.mul_comm 2 (2 ^ k)]
    simp only [Nat.mul_assoc]

theorem choose_mul_fact (n k : Nat) (h : k ≤ n) :
    CommRing.binom n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp [CommRing.binom, fact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have hk_eq : k = n := by omega
        subst hk_eq
        simp [CommRing.binom_self, fact]
      · have hle1 : k ≤ n := by omega
        have hle2 : k + 1 ≤ n := by omega
        simp only [CommRing.binom]
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub' : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, Nat.add_mul, Nat.add_mul]
        have hL : CommRing.binom n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          rw [fact]
          calc CommRing.binom n k * ((k + 1) * fact k) * fact (n - k)
              = (k + 1) * (CommRing.binom n k * fact k * fact (n - k)) := by
                  rw [← Nat.mul_assoc (CommRing.binom n k), Nat.mul_comm (CommRing.binom n k) (k + 1),
                      Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (CommRing.binom n k) (fact k)]
            _ = (k + 1) * fact n := by rw [ih k hle1]
        have hR : CommRing.binom n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          conv => lhs; rw [hsub', fact]
          calc CommRing.binom n (k + 1) * fact (k + 1) * ((n - (k + 1) + 1) * fact (n - (k + 1)))
              = (n - (k + 1) + 1) * (CommRing.binom n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm _ (n - (k + 1) + 1), Nat.mul_assoc]
            _ = (n - k) * fact n := by rw [ih (k + 1) hle2, ← hsub']
        rw [hL, hR, ← Nat.add_mul, fact]
        congr 1; omega

/-- Integer coefficient `a_{n,k} = C(n+k, 2k) * (2k - 1)!!` of the Bessel polynomial `y_n(x)`. -/
def besselCoeff (n k : Nat) : Nat := CommRing.binom (n + k) (2 * k) * doubleFactOdd k

theorem besselCoeff_pos {n k : Nat} (hk : k ≤ n) : 0 < besselCoeff n k := by
  have hcm := choose_mul_fact (n + k) (2 * k) (by omega)
  have hch_pos : 0 < CommRing.binom (n + k) (2 * k) := by
    by_cases h0 : CommRing.binom (n + k) (2 * k) = 0
    · rw [h0, Nat.zero_mul, Nat.zero_mul] at hcm
      have := fact_pos (n + k); omega
    · omega
  exact Nat.mul_pos hch_pos (doubleFactOdd_pos k)

/-- Exact 2-adic valuation of `besselCoeff n k` via Legendre + `popcount`:
    `valP 2 (besselCoeff n k) + popcount (n + k) = popcount (n - k) + popcount k`. -/
theorem valP2_besselCoeff {n k : Nat} (hk : k ≤ n) :
    valP 2 (besselCoeff n k) + popcount (n + k) = popcount (n - k) + popcount k := by
  have hcm := choose_mul_fact (n + k) (2 * k) (by omega)
  have hsub : n + k - 2 * k = n - k := by omega
  rw [hsub, fact_two_mul k] at hcm
  have hprod : besselCoeff n k * (2 ^ k * fact k * fact (n - k)) = fact (n + k) := by
    dsimp [besselCoeff]
    calc CommRing.binom (n + k) (2 * k) * doubleFactOdd k * (2 ^ k * fact k * fact (n - k))
        = CommRing.binom (n + k) (2 * k) * (2 ^ k * fact k * doubleFactOdd k) * fact (n - k) := by
            have a1 : doubleFactOdd k * (2 ^ k * fact k * fact (n - k)) =
                (2 ^ k * fact k * doubleFactOdd k) * fact (n - k) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (doubleFactOdd k) (2 ^ k * fact k), Nat.mul_assoc]
            rw [Nat.mul_assoc, a1, ← Nat.mul_assoc]
      _ = fact (n + k) := hcm
  have hv := congrArg (valP 2) hprod
  have hp1 : 0 < 2 ^ k * fact k := Nat.mul_pos (Nat.pow_pos (by omega)) (fact_pos k)
  have hp2 : 0 < 2 ^ k * fact k * fact (n - k) := Nat.mul_pos hp1 (fact_pos (n - k))
  rw [valP_mul isPrime_2 (besselCoeff_pos hk) hp2,
      valP_mul isPrime_2 hp1 (fact_pos (n - k)),
      valP_mul isPrime_2 (Nat.pow_pos (by omega)) (fact_pos k),
      valP_pow (by omega)] at hv
  have hL1 := legendre_valP2_fact (n + k)
  have hL2 := legendre_valP2_fact k
  have hL3 := legendre_valP2_fact (n - k)
  omega

/-- Exact dyadic Bessel coefficient valuation: for `d = 2^m`, `n ≥ d`, `n + d = 2*d*q + s` (`s < 2*d`),
    `valP 2 (besselCoeff n d) = valP 2 q`. -/
theorem valP2_besselCoeff_dyadic {m n q s : Nat} (hn : 2 ^ m ≤ n)
    (hs : s < 2 ^ (m + 1)) (hdiv : n + 2 ^ m = 2 ^ (m + 1) * q + s) :
    valP 2 (besselCoeff n (2 ^ m)) = valP 2 q := by
  have hv := valP2_besselCoeff hn
  have hq_pos : 1 ≤ q := by
    cases q with
    | zero =>
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      simp at hdiv; omega
    | succ _ => omega
  have hsub : n - 2 ^ m = 2 ^ (m + 1) * (q - 1) + s := by
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hmul : 2 ^ (m + 1) * q = 2 ^ (m + 1) * (q - 1) + 2 ^ (m + 1) := by
      have : q = (q - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.mul_add, Nat.mul_one]
    omega
  rw [hdiv, hsub, popcount_pow2_mul_add (m + 1) q s hs,
      popcount_pow2_mul_add (m + 1) (q - 1) s hs, popcount_pow2 m] at hv
  have hqstep := valP2_succ_add_popcount (q - 1)
  have hq1 : (q - 1) + 1 = q := by omega
  rw [hq1] at hqstep
  omega

private theorem two_mul_popcount_lt_of_ge4 : ∀ t : Nat, 4 ≤ t → 2 * popcount t < t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro h4
    by_cases hlt8 : t < 8
    · have hcases : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    · have hhalf : 4 ≤ t / 2 := by omega
      have hrec := ih (t / 2) (by omega) hhalf
      by_cases hm : t % 2 = 0
      · have ht2 : t = 2 * (t / 2) := by omega
        rw [ht2, popcount_even]; omega
      · have ht2 : t = 2 * (t / 2) + 1 := by omega
        rw [ht2, popcount_odd]; omega

private theorem popcount_add1_same_parity_gap {x y : Nat} (hpar : x % 2 = y % 2) (hy : 1 ≤ y) :
    popcount (x + 1) + popcount y ≤ popcount x + popcount (y - 1) + 1 := by
  by_cases hx : x % 2 = 0
  · have hy0 : y % 2 = 0 := by omega
    have hxe : x = 2 * (x / 2) := by omega
    have hye : y = 2 * (y / 2) := by omega
    have hy1 : y - 1 = 2 * (y / 2 - 1) + 1 := by omega
    have hstep : popcount (y / 2) ≤ popcount (y / 2 - 1) + 1 := by
      have h1 := valP2_succ_add_popcount (y / 2 - 1)
      have h2 : (y / 2 - 1) + 1 = y / 2 := by omega
      rw [h2] at h1; omega
    rw [hy1, popcount_odd]
    conv => lhs; rw [hxe, popcount_odd, hye, popcount_even]
    conv => rhs; rw [hxe, popcount_even]
    omega
  · have hy1 : y % 2 = 1 := by omega
    have hxo : x = 2 * (x / 2) + 1 := by omega
    have hx1 : x + 1 = 2 * (x / 2 + 1) := by omega
    have hyo : y = 2 * (y / 2) + 1 := by omega
    have hym : y - 1 = 2 * (y / 2) := by omega
    have hstep : popcount (x / 2 + 1) ≤ popcount (x / 2) + 1 := by
      have := valP2_succ_add_popcount (x / 2); omega
    rw [hx1, popcount_even, hym, popcount_even]
    conv => lhs; rw [hyo, popcount_odd]
    conv => rhs; rw [hxo, popcount_odd]
    omega

private theorem popcount_add2_mod4_gap {x y : Nat} (hmod4 : x % 4 = y % 4) (hy : 2 ≤ y) :
    popcount (x + 2) + popcount y ≤ popcount x + popcount (y - 2) + 1 := by
  have h1 := popcount_add1_same_parity_gap (x := x / 2) (y := y / 2) (by omega) (by omega)
  have hx2 : x + 2 = 2 * (x / 2 + 1) + x % 2 := by omega
  have hy2 : y - 2 = 2 * (y / 2 - 1) + y % 2 := by omega
  have hxr : x = 2 * (x / 2) + x % 2 := by omega
  have hyr : y = 2 * (y / 2) + y % 2 := by omega
  by_cases hxm : x % 2 = 0
  · have hym : y % 2 = 0 := by omega
    have hx2' : x + 2 = 2 * (x / 2 + 1) := by omega
    have hy2' : y - 2 = 2 * (y / 2 - 1) := by omega
    have hxr' : x = 2 * (x / 2) := by omega
    have hyr' : y = 2 * (y / 2) := by omega
    rw [hx2', popcount_even, hy2', popcount_even]
    conv => lhs; rw [hyr', popcount_even]
    conv => rhs; rw [hxr', popcount_even]
    omega
  · have hx1 : x % 2 = 1 := by omega
    have hy1 : y % 2 = 1 := by omega
    have hx2' : x + 2 = 2 * (x / 2 + 1) + 1 := by omega
    have hy2' : y - 2 = 2 * (y / 2 - 1) + 1 := by omega
    have hxr' : x = 2 * (x / 2) + 1 := by omega
    have hyr' : y = 2 * (y / 2) + 1 := by omega
    rw [hx2', popcount_odd, hy2', popcount_odd]
    conv => lhs; rw [hyr', popcount_odd]
    conv => rhs; rw [hxr', popcount_odd]
    omega

private theorem popcount_add3_mod4_gap {x y : Nat} (hmod4 : x % 4 = y % 4) (hy : 3 ≤ y) :
    popcount (x + 3) + popcount y ≤ popcount x + popcount (y - 3) + 3 := by
  have hsucc : ∀ z : Nat, popcount (z + 1) ≤ popcount z + 1 := fun z => by
    have := valP2_succ_add_popcount z; omega
  have hx_dec : x = 4 * (x / 4) + x % 4 := by omega
  have hy_dec : y = 4 * (y / 4) + y % 4 := by omega
  have hcases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hcases with hr | hr | hr | hr
  · -- `x % 4 = 0, y % 4 = 0`: `y - 3 = 4*(y/4 - 1) + 1`, so `popcount (y - 3) = popcount(y/4 - 1) + 1`
    have hy4 : 1 ≤ y / 4 := by omega
    have hx3 : x + 3 = 2 ^ 2 * (x / 4) + 3 := by omega
    have hy3 : y - 3 = 2 ^ 2 * (y / 4 - 1) + 1 := by omega
    have hx0 : x = 2 ^ 2 * (x / 4) + 0 := by omega
    have hy0 : y = 2 ^ 2 * (y / 4) + 0 := by omega
    rw [hx3, popcount_pow2_mul_add 2 _ 3 (by decide)]
    conv => lhs; rw [hy0, popcount_pow2_mul_add 2 _ 0 (by decide)]
    conv => rhs; rw [hx0, popcount_pow2_mul_add 2 _ 0 (by decide)]
    rw [hy3, popcount_pow2_mul_add 2 _ 1 (by decide)]
    have hstep := hsucc (y / 4 - 1)
    have hq : (y / 4 - 1) + 1 = y / 4 := by omega
    rw [hq] at hstep
    have p0 : popcount 0 = 0 := rfl
    have p1 : popcount 1 = 1 := rfl
    have p3 : popcount 3 = 2 := rfl
    omega
  · -- `x % 4 = 1, y % 4 = 1`: `x + 3 = 4*(x/4 + 1)`!
    have hx3 : x + 3 = 2 ^ 2 * (x / 4 + 1) + 0 := by omega
    have hy3 : y - 3 = 2 ^ 2 * (y / 4 - 1) + 2 := by omega
    have hx1 : x = 2 ^ 2 * (x / 4) + 1 := by omega
    have hy1 : y = 2 ^ 2 * (y / 4) + 1 := by omega
    rw [hx3, popcount_pow2_mul_add 2 _ 0 (by decide)]
    conv => lhs; rw [hy1, popcount_pow2_mul_add 2 _ 1 (by decide)]
    conv => rhs; rw [hx1, popcount_pow2_mul_add 2 _ 1 (by decide)]
    rw [hy3, popcount_pow2_mul_add 2 _ 2 (by decide)]
    have hs1 := hsucc (x / 4)
    have hs2 := hsucc (y / 4 - 1)
    have hq : (y / 4 - 1) + 1 = y / 4 := by omega
    rw [hq] at hs2
    have p0 : popcount 0 = 0 := rfl
    have p1 : popcount 1 = 1 := rfl
    have p2 : popcount 2 = 1 := rfl
    omega
  · -- `x % 4 = 2, y % 4 = 2`: `x + 3 = 4*(x/4 + 1) + 1`!
    have hx3 : x + 3 = 2 ^ 2 * (x / 4 + 1) + 1 := by omega
    have hy3 : y - 3 = 2 ^ 2 * (y / 4 - 1) + 3 := by omega
    have hx2 : x = 2 ^ 2 * (x / 4) + 2 := by omega
    have hy2 : y = 2 ^ 2 * (y / 4) + 2 := by omega
    rw [hx3, popcount_pow2_mul_add 2 _ 1 (by decide)]
    conv => lhs; rw [hy2, popcount_pow2_mul_add 2 _ 2 (by decide)]
    conv => rhs; rw [hx2, popcount_pow2_mul_add 2 _ 2 (by decide)]
    rw [hy3, popcount_pow2_mul_add 2 _ 3 (by decide)]
    have hs1 := hsucc (x / 4)
    have hs2 := hsucc (y / 4 - 1)
    have hq : (y / 4 - 1) + 1 = y / 4 := by omega
    rw [hq] at hs2
    have p1 : popcount 1 = 1 := rfl
    have p2 : popcount 2 = 1 := rfl
    have p3 : popcount 3 = 2 := rfl
    omega
  · -- `x % 4 = 3, y % 4 = 3`: `x + 3 = 4*(x/4 + 1) + 2`, `y - 3 = 4*(y/4)`!
    have hx3 : x + 3 = 2 ^ 2 * (x / 4 + 1) + 2 := by omega
    have hy3 : y - 3 = 2 ^ 2 * (y / 4) + 0 := by omega
    have hx3' : x = 2 ^ 2 * (x / 4) + 3 := by omega
    have hy3' : y = 2 ^ 2 * (y / 4) + 3 := by omega
    rw [hx3, popcount_pow2_mul_add 2 _ 2 (by decide)]
    conv => lhs; rw [hy3', popcount_pow2_mul_add 2 _ 3 (by decide)]
    conv => rhs; rw [hx3', popcount_pow2_mul_add 2 _ 3 (by decide)]
    rw [hy3, popcount_pow2_mul_add 2 _ 0 (by decide)]
    have hs1 := hsucc (x / 4)
    have p0 : popcount 0 = 0 := rfl
    have p2 : popcount 2 = 1 := rfl
    have p3 : popcount 3 = 2 := rfl
    omega

/-- Strict higher-term dominance for dyadic Bessel divided differences (`d = 2^m ≥ 2`, `k > d`):
    `(k - d) + valP 2 (besselCoeff n k) > valP 2 (besselCoeff n d)`. -/
theorem valP2_besselCoeff_higher_gt {m n k : Nat} (hm : 1 ≤ m)
    (hk_gt : 2 ^ m < k) (hk_le : k ≤ n) :
    valP 2 (besselCoeff n (2 ^ m)) < (k - 2 ^ m) + valP 2 (besselCoeff n k) := by
  let d := 2 ^ m
  let t := k - d
  change valP 2 (besselCoeff n d) < t + valP 2 (besselCoeff n k)
  have hd_ge2 : 2 ≤ d := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa using this
  have hvd := valP2_besselCoeff (n := n) (k := d) (by omega)
  have hvk := valP2_besselCoeff (n := n) (k := k) hk_le
  have hpd : popcount d = 1 := popcount_pow2 m
  have ht_pos : 1 ≤ t := by omega
  have hk_eq : k = d + t := by omega
  have hnk1 : n + k = (n + d) + t := by omega
  have hnk2 : (n - k) + t = n - d := by omega
  have hsub1 : popcount (n + k) ≤ popcount (n + d) + popcount t := by
    rw [hnk1]; exact popcount_add_le (n + d) t
  have hsub2 : popcount (n - d) ≤ popcount (n - k) + popcount t := by
    rw [← hnk2]; exact popcount_add_le (n - k) t
  have hpk_pos : 1 ≤ popcount k := popcount_pos_of_pos (by omega)
  by_cases ht4 : 4 ≤ t
  · have hlt := two_mul_popcount_lt_of_ge4 t ht4
    omega
  · have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht_cases with ht1 | ht2 | ht3
    · -- `t = 1`: `popcount (d + 1) = 2` since `d = 2^m ≥ 2` is even
      have hp_d1 : popcount k = 2 := by
        have h1 : k = 2 ^ m * 1 + 1 := by omega
        rw [h1, popcount_pow2_mul_add m 1 1 (by omega)]
        rfl
      have hpar : (n + d) % 2 = (n - d) % 2 := by
        have heven : d % 2 = 0 := by
          have hm' : m = (m - 1) + 1 := by omega
          dsimp [d]; rw [hm', Nat.pow_succ]; omega
        omega
      have hgap := popcount_add1_same_parity_gap hpar (by omega : 1 ≤ n - d)
      have hn1 : n + k = (n + d) + 1 := by omega
      have hn2 : n - k = (n - d) - 1 := by omega
      rw [hn1, hn2] at hvk
      omega
    · -- `t = 2`: if `m ≥ 2`, `popcount (2^m + 2) = 2`; if `m = 1`, `d = 2` and `mod 4` gap!
      by_cases hm2 : 2 ≤ m
      · have hp_d2 : popcount k = 2 := by
          have h4 : 2 < 2 ^ m := by
            have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
            omega
          have h1 : k = 2 ^ m * 1 + 2 := by omega
          rw [h1, popcount_pow2_mul_add m 1 2 h4]
          rfl
        have hp2 : popcount 2 = 1 := rfl
        rw [ht2] at hsub1 hsub2
        omega
      · have hm1 : m = 1 := by omega
        have hd2 : d = 2 := by dsimp [d]; rw [hm1]
        have hmod4 : (n + d) % 4 = (n - d) % 4 := by omega
        have hgap := popcount_add2_mod4_gap hmod4 (by omega : 2 ≤ n - d)
        have hn1 : n + k = (n + d) + 2 := by omega
        have hn2 : n - k = (n - d) - 2 := by omega
        rw [hn1, hn2] at hvk
        omega
    · -- `t = 3`: if `m ≥ 2`, `popcount (2^m + 3) = 3`; if `m = 1`, `d = 2` and `mod 4` gap!
      by_cases hm2 : 2 ≤ m
      · have hp_d3 : popcount k = 3 := by
          have h4 : 3 < 2 ^ m := by
            have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
            omega
          have h1 : k = 2 ^ m * 1 + 3 := by omega
          rw [h1, popcount_pow2_mul_add m 1 3 h4]
          rfl
        have hp3 : popcount 3 = 2 := rfl
        rw [ht3] at hsub1 hsub2
        omega
      · have hm1 : m = 1 := by omega
        have hd2 : d = 2 := by dsimp [d]; rw [hm1]
        have hp_k : popcount k = 2 := by
          have hk5 : k = 5 := by omega
          rw [hk5]; rfl
        have hmod4 : (n + d) % 4 = (n - d) % 4 := by omega
        have hgap := popcount_add3_mod4_gap hmod4 (by omega : 3 ≤ n - d)
        have hn1 : n + k = (n + d) + 3 := by omega
        have hn2 : n - k = (n - d) - 3 := by omega
        rw [hn1, hn2] at hvk
        omega

/-- Exact Bessel polynomial `y_n(x) = ∑_{k=0}^n besselCoeff(n, k) * x^k` as an `IPoly`. -/
def besselPolyAux (n : Nat) : Nat → IPoly
  | 0 => [(besselCoeff n 0 : Int)]
  | k + 1 => IPoly.add (besselPolyAux n k)
                       (IPoly.scale (besselCoeff n (k + 1) : Int) (IPoly.monomial (k + 1)))

def besselPoly (n : Nat) : IPoly := besselPolyAux n n

/-- Exact expansion of the `d`-th divided difference of `besselPoly n` on even nodes `2*u_0, ..., 2*u_d`:
    equals `besselCoeff n d + ∑_{k=d+1}^n 2^{k-d} * besselCoeff n k * M_k`. -/
private theorem besselPolyAux_divDiff_even (n : Nat) (us : List Int) (x : Int) (K : Nat) :
    (K < us.length → (IPoly.divDiffPoly (us.map (2 * ·)) (besselPolyAux n K)).eval (2 * x) = 0) ∧
    (us.length ≤ K → ∃ rem : Int,
      (IPoly.divDiffPoly (us.map (2 * ·)) (besselPolyAux n K)).eval (2 * x) =
        (besselCoeff n us.length : Int) + rem ∧
      (∀ v : Nat, (∀ k : Nat, us.length < k → k ≤ K →
          v ≤ (k - us.length) + valP 2 (besselCoeff n k)) →
        ((2 ^ v : Nat) : Int) ∣ rem)) := by
  induction K with
  | zero =>
    constructor
    · intro hlt
      simp only [besselPolyAux]
      have h0 : [(besselCoeff n 0 : Int)] = IPoly.scale (besselCoeff n 0 : Int) (IPoly.monomial 0) := by
        simp [IPoly.scale, IPoly.monomial]
      rw [h0, IPoly.divDiffPoly_scale, IPoly.eval_scale,
          IPoly.divDiffPoly_monomial_lt 0 (us.map (2 * ·)) (2 * x) (by simp; exact hlt), Int.mul_zero]
    · intro hle
      have hlen0 : us.length = 0 := by omega
      cases us with
      | nil =>
        refine ⟨0, ?_, fun _ _ => Int.dvd_zero _⟩
        simp [besselPolyAux, IPoly.divDiffPoly, IPoly.eval]
      | cons _ _ => simp at hlen0
  | succ K ih =>
    constructor
    · intro hlt
      simp only [besselPolyAux, IPoly.divDiffPoly_add, IPoly.divDiffPoly_scale,
        IPoly.eval_add, IPoly.eval_scale]
      rw [ih.1 (by omega),
          IPoly.divDiffPoly_monomial_lt (K + 1) (us.map (2 * ·)) (2 * x) (by simp; omega),
          Int.mul_zero, Int.add_zero]
    · intro hle
      simp only [besselPolyAux, IPoly.divDiffPoly_add, IPoly.divDiffPoly_scale,
        IPoly.eval_add, IPoly.eval_scale]
      by_cases heq : us.length = K + 1
      · rw [ih.1 (by omega), Int.zero_add,
            IPoly.divDiffPoly_monomial_eq (K + 1) (us.map (2 * ·)) (2 * x) (by simp; omega),
            Int.mul_one, heq]
        exact ⟨0, by omega, fun _ _ => Int.dvd_zero _⟩
      · have hleK : us.length ≤ K := by omega
        rcases ih.2 hleK with ⟨remK, hremK_eq, hremK_dvd⟩
        let term := (besselCoeff n (K + 1) : Int) *
          (IPoly.divDiffPoly (us.map (2 * ·)) (IPoly.monomial (K + 1))).eval (2 * x)
        refine ⟨remK + term, ?_, fun v hv => ?_⟩
        · rw [hremK_eq]; omega
        · have hd1 : ((2 ^ v : Nat) : Int) ∣ remK :=
            hremK_dvd v (fun k hk1 hk2 => hv k hk1 (by omega))
          have hhom := IPoly.divDiffPoly_monomial_scaled (K + 1) 2 us x hle
          have hv_term : v ≤ (K + 1 - us.length) + valP 2 (besselCoeff n (K + 1)) :=
            hv (K + 1) (by omega) (Nat.le_refl _)
          have hpow_nat : 2 ^ v ∣ 2 ^ (K + 1 - us.length) * besselCoeff n (K + 1) := by
            by_cases hb0 : besselCoeff n (K + 1) = 0
            · rw [hb0, Nat.mul_zero]; exact Nat.dvd_zero _
            · have hpos : 0 < 2 ^ (K + 1 - us.length) * besselCoeff n (K + 1) :=
                Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
              apply (powP_dvd_iff_le_valP (by omega) hpos).2
              rw [valP_mul isPrime_2 (Nat.pow_pos (by omega)) (by omega), valP_pow (by omega)]
              exact hv_term
          have hpow_int : ((2 ^ v : Nat) : Int) ∣ term := by
            rcases hpow_nat with ⟨q0, hq0⟩
            dsimp [term]
            rw [hhom]
            refine ⟨(q0 : Int) * (IPoly.divDiffPoly us (IPoly.monomial (K + 1))).eval x, ?_⟩
            have hcast : ((2 ^ (K + 1 - us.length) : Nat) : Int) * (besselCoeff n (K + 1) : Int) =
                ((2 ^ v : Nat) : Int) * (q0 : Int) := by
              have := congrArg Int.ofNat hq0
              simpa [Int.natCast_mul] using this
            have hpow2 : (2 : Int) ^ (K + 1 - us.length) = ((2 ^ (K + 1 - us.length) : Nat) : Int) := by
              clear hcast hq0 hhom hd1
              induction (K + 1 - us.length) with
              | zero => rfl
              | succ r ihr => rw [Int.pow_succ, Nat.pow_succ, Int.natCast_mul, ihr]; rfl
            rw [hpow2]
            calc (besselCoeff n (K + 1) : Int) *
                    (((2 ^ (K + 1 - us.length) : Nat) : Int) *
                      (IPoly.divDiffPoly us (IPoly.monomial (K + 1))).eval x)
                = (((2 ^ (K + 1 - us.length) : Nat) : Int) * (besselCoeff n (K + 1) : Int)) *
                    (IPoly.divDiffPoly us (IPoly.monomial (K + 1))).eval x := by
                    rw [← Int.mul_assoc, Int.mul_comm (besselCoeff n (K + 1) : Int) _]
              _ = ((2 ^ v : Nat) : Int) * (q0 : Int) *
                    (IPoly.divDiffPoly us (IPoly.monomial (K + 1))).eval x := by rw [hcast]
              _ = ((2 ^ v : Nat) : Int) * ((q0 : Int) *
                    (IPoly.divDiffPoly us (IPoly.monomial (K + 1))).eval x) := Int.mul_assoc ..
          rcases hd1 with ⟨r1, hr1⟩
          rcases hpow_int with ⟨r2, hr2⟩
          exact ⟨r1 + r2, by rw [Int.mul_add, ← hr1, ← hr2]⟩

/-- **Bessel Dyadic Dichotomy (Positive Side, `#252`)**:
    For ANY power of two `d = 2^m ≥ 2`, ANY `n ≥ d` with `n + d = 2*d*q + s` (`s < 2*d`),
    and ANY `d - 1` integer nodes `us`:
    1. Every order-`d` divided difference `y_n[2u_0, ..., 2u_d]` has exact valuation `valP 2 q`.
    2. The 1-variable map `F(x) = y_n[2u_1, ..., 2u_{d-1}, 2x]` is a typed instance of
       `CurvatureDominant 2 (valP 2 q + 1)` — hence automatically `ValSlopeMap`, `CosetLinear`,
       and admits constructive unique Hensel lifting! -/
theorem bessel_dyadic_curvature_dominant {m n q s : Nat} (hm : 1 ≤ m) (hn : 2 ^ m ≤ n)
    (hs : s < 2 ^ (m + 1)) (hdiv : n + 2 ^ m = 2 ^ (m + 1) * q + s)
    (us : List Int) (hus : us.length + 1 = 2 ^ m) :
    (∀ x0 x1 : Int,
      valP 2 ((IPoly.divDiffPoly ((us ++ [x0]).map (2 * ·)) (besselPoly n)).eval (2 * x1)).natAbs =
        valP 2 q) ∧
    CurvatureDominant 2 (valP 2 q + 1)
      (fun x => (IPoly.divDiffPoly (us.map (2 * ·)) (besselPoly n)).eval (2 * x)) ∧
    ValSlopeMap 2 (valP 2 q + 1)
      (fun x => (IPoly.divDiffPoly (us.map (2 * ·)) (besselPoly n)).eval (2 * x)) := by
  have hv_lead : valP 2 (besselCoeff n (2 ^ m)) = valP 2 q :=
    valP2_besselCoeff_dyadic hn hs hdiv
  rcases valP_pow_mul_coprime (p := 2) (by omega) (besselCoeff n (2 ^ m)) (besselCoeff_pos hn) with
    ⟨uNat, huOdd, huEq⟩
  rw [hv_lead] at huEq
  have hu_nd : ¬ ((2 : Int) ∣ (uNat : Int)) := fun h => huOdd (nat_dvd_natAbs_iff_int_dvd.2 h)
  have hcast_lead : (besselCoeff n (2 ^ m) : Int) = ((2 ^ (valP 2 q) : Nat) : Int) * (uNat : Int) := by
    have := congrArg Int.ofNat huEq
    simpa [Int.natCast_mul] using this
  have hdd_form : ∀ x0 x1 : Int, ∃ κ : Int, ((2 : Int) ∣ κ) ∧
      (IPoly.divDiffPoly ((us ++ [x0]).map (2 * ·)) (besselPoly n)).eval (2 * x1) =
        ((2 ^ (valP 2 q) : Nat) : Int) * ((uNat : Int) + κ) := by
    intro x0 x1
    have hlen : (us ++ [x0]).length = 2 ^ m := by simp [hus]
    rcases (besselPolyAux_divDiff_even n (us ++ [x0]) x1 n).2 (by rw [hlen]; exact hn) with
      ⟨rem, hrem_eq, hrem_dvd⟩
    rw [hlen] at hrem_eq
    have hdvd : ((2 ^ (valP 2 q + 1) : Nat) : Int) ∣ rem := by
      apply hrem_dvd (valP 2 q + 1)
      intro k hk1 hk2
      rw [hlen] at hk1 ⊢
      have hgt := valP2_besselCoeff_higher_gt hm hk1 hk2
      omega
    rcases hdvd with ⟨r, hr⟩
    refine ⟨2 * r, ⟨r, rfl⟩, ?_⟩
    dsimp [besselPoly]
    rw [hrem_eq, hcast_lead, hr, Nat.pow_succ, Int.natCast_mul, Int.mul_add, Int.mul_assoc]; rfl
  have hval_dd : ∀ x0 x1 : Int,
      valP 2 ((IPoly.divDiffPoly ((us ++ [x0]).map (2 * ·)) (besselPoly n)).eval (2 * x1)).natAbs =
        valP 2 q := by
    intro x0 x1
    rcases hdd_form x0 x1 with ⟨κ, ⟨r, hr⟩, heq⟩
    have hodd_sum : ¬ ((2 : Int) ∣ ((uNat : Int) + κ)) := by
      intro ⟨t, ht⟩
      exact hu_nd ⟨t - r, by rw [Int.mul_sub, ← ht, ← hr]; omega⟩
    have hsum0 : (uNat : Int) + κ ≠ 0 := fun e => hodd_sum (by rw [e]; exact Int.dvd_zero 2)
    have hvs : valP 2 ((uNat : Int) + κ).natAbs = 0 := valP_of_not_dvd (fun hmod =>
      hodd_sum (nat_dvd_natAbs_iff_int_dvd.1 (Nat.dvd_of_mod_eq_zero hmod)))
    rw [heq, Int.natAbs_mul, Int.natAbs_natCast,
        valP_mul isPrime_2 (Nat.pow_pos (by omega)) (Int.natAbs_pos.2 hsum0),
        valP_pow (by omega), hvs, Nat.add_zero]
  have hcd : CurvatureDominant 2 (valP 2 q + 1)
      (fun x => (IPoly.divDiffPoly (us.map (2 * ·)) (besselPoly n)).eval (2 * x)) := by
    intro x
    refine ⟨(uNat : Int), hu_nd, fun d => ?_⟩
    rcases hdd_form x (x + d) with ⟨κ, hκ_dvd, heq⟩
    refine ⟨κ, ?_, hκ_dvd⟩
    have hstep := IPoly.eval_quoSub (2 * x) (IPoly.divDiffPoly (us.map (2 * ·)) (besselPoly n)) (2 * (x + d))
    have h2sub : 2 * (x + d) - 2 * x = 2 * d := by rw [Int.mul_add]; omega
    have hmap_app : (us ++ [x]).map (2 * ·) = us.map (2 * ·) ++ [2 * x] := by simp
    rw [hstep, h2sub, ← IPoly.divDiffPoly_append_singleton, ← hmap_app, heq,
        Nat.pow_succ, Int.natCast_mul]
    calc 2 * d * (((2 ^ (valP 2 q) : Nat) : Int) * ((uNat : Int) + κ))
        = (2 * ((2 ^ (valP 2 q) : Nat) : Int)) * d * ((uNat : Int) + κ) := by
            rw [← Int.mul_assoc, Int.mul_assoc 2 d _, Int.mul_comm d ((2 ^ (valP 2 q) : Nat) : Int),
                ← Int.mul_assoc]
      _ = ((2 ^ (valP 2 q) : Nat) : Int) * 2 * d * ((uNat : Int) + κ) := by
            rw [Int.mul_comm 2 ((2 ^ (valP 2 q) : Nat) : Int)]
  exact ⟨hval_dd, hcd, curvature_dominant_implies_val_slope isPrime_2 hcd⟩

/-- **Bessel Non-Dyadic Gap Obstruction (Negative Side, `#252`)**:
    For ANY non-dyadic `d ≥ 2` (`popcount d ≥ 2`) with bounding power of two `b = 2^r`
    (`d < b < 2*d`), at degree `n = 2*b - d` we have `n + d = 2*d*1 + (2*b - 2*d)` (so `q = 1`,
    `valP 2 q = 0`), yet `valP 2 (besselCoeff n d) ≥ 2` and EVERY order-`d` divided difference
    `y_n[2u_0, ..., 2u_d]` on even nodes is EVEN (`2 ∣ y_n[2u_0, ..., 2u_d]`, violating `valP 2 = 0`). -/
theorem bessel_nondyadic_gap_obstruction {d r : Nat} (hd_nondyadic : 2 ≤ popcount d)
    (hlt1 : d < 2 ^ r) (hlt2 : 2 ^ r < 2 * d) :
    let n := 2 * 2 ^ r - d
    d ≤ n ∧ n + d = 2 * d * 1 + (2 * 2 ^ r - 2 * d) ∧ (2 * 2 ^ r - 2 * d) < 2 * d ∧
    2 ≤ valP 2 (besselCoeff n d) ∧
    (∀ (us : List Int) (x : Int), us.length = d →
      (2 : Int) ∣ (IPoly.divDiffPoly (us.map (2 * ·)) (besselPoly n)).eval (2 * x)) := by
  intro n
  have hn_ge : d ≤ n := by dsimp [n]; omega
  have hdiv : n + d = 2 * d * 1 + (2 * 2 ^ r - 2 * d) := by dsimp [n]; omega
  have hs_lt : 2 * 2 ^ r - 2 * d < 2 * d := by omega
  have hnd_pos : 0 < n - d := by dsimp [n]; omega
  have hadd_eq : n + d = 2 ^ (r + 1) := by dsimp [n]; rw [Nat.pow_succ]; omega
  have hv_ge2 : 2 ≤ valP 2 (besselCoeff n d) := by
    have hv := valP2_besselCoeff hn_ge
    rw [hadd_eq, popcount_pow2 (r + 1)] at hv
    have hp_sub : 1 ≤ popcount (n - d) := popcount_pos_of_pos hnd_pos
    omega
  refine ⟨hn_ge, hdiv, hs_lt, hv_ge2, fun us x hlen => ?_⟩
  rcases (besselPolyAux_divDiff_even n us x n).2 (by rw [hlen]; exact hn_ge) with
    ⟨rem, hrem_eq, hrem_dvd⟩
  rw [hlen] at hrem_eq
  have hlead_even : (2 : Int) ∣ (besselCoeff n d : Int) := by
    have hnat : 2 ^ 1 ∣ besselCoeff n d :=
      (powP_dvd_iff_le_valP (by omega) (besselCoeff_pos hn_ge)).2 (by omega)
    rw [Nat.pow_one] at hnat
    exact nat_dvd_natAbs_iff_int_dvd.1 (by simpa using hnat)
  have hrem_even : (2 : Int) ∣ rem := by
    have h1 := hrem_dvd 1 (fun k hk1 _ => by rw [hlen] at hk1; omega)
    simpa [Nat.pow_one] using h1
  rcases hlead_even with ⟨r1, hr1⟩
  rcases hrem_even with ⟨r2, hr2⟩
  dsimp [besselPoly]
  rw [hrem_eq]
  exact ⟨r1 + r2, by rw [Int.mul_add, ← hr1, ← hr2]⟩

end UnivCurvRigidity

