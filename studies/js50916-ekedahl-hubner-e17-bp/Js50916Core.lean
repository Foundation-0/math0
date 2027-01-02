/-!
# Exact algebraic cores for modular operators, enumeration, and degree bounds

Standalone Lean 4.37.1 proof file using only the `Init` prelude. All universal
statements are proved by induction, `omega`, `grind`, and `simp`; concrete
computations are retained as explicit witnesses. Names in identifiers are legacy labels; no source statement, geometric interpretation, or erratum is established.
-/

namespace Js50916Core

/-! ## Modular two-by-two matrices (not a model of the Raynaud ring) -/

structure Mat2 where
  a00 : Nat
  a01 : Nat
  a10 : Nat
  a11 : Nat
  deriving DecidableEq, Repr

def Mat2.mul (A B : Mat2) : Mat2 :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10
    a01 := A.a00 * B.a01 + A.a01 * B.a11
    a10 := A.a10 * B.a00 + A.a11 * B.a10
    a11 := A.a10 * B.a01 + A.a11 * B.a11 }

def Mat2.smul (s : Nat) (A : Mat2) : Mat2 :=
  { a00 := s * A.a00
    a01 := s * A.a01
    a10 := s * A.a10
    a11 := s * A.a11 }

def Mat2.ModEq (m : Nat) (A B : Mat2) : Prop :=
  A.a00 % m = B.a00 % m ∧
  A.a01 % m = B.a01 % m ∧
  A.a10 % m = B.a10 % m ∧
  A.a11 % m = B.a11 % m

def eye : Mat2 := ⟨1, 0, 0, 1⟩
def zero : Mat2 := ⟨0, 0, 0, 0⟩
def ekF : Mat2 := eye
def ekV (p : Nat) : Mat2 := Mat2.smul p eye
def ekD (p : Nat) : Mat2 := Mat2.smul p eye
def ekEta (p : Nat) : Mat2 := Mat2.smul (p * (p - 1)) eye

def shearA : Mat2 := ⟨1, 1, 0, 1⟩
def shearB : Mat2 := ⟨1, 0, 1, 1⟩

theorem ek_FV (p : Nat) :
    Mat2.ModEq (p ^ 2) (Mat2.mul ekF (ekV p)) (ekV p) := by
  simp [Mat2.ModEq, ekF, ekV, eye, Mat2.mul, Mat2.smul]

theorem ek_VF (p : Nat) :
    Mat2.ModEq (p ^ 2) (Mat2.mul (ekV p) ekF) (ekV p) := by
  simp [Mat2.ModEq, ekF, ekV, eye, Mat2.mul, Mat2.smul]

theorem ek_dd (p : Nat) :
    Mat2.ModEq (p ^ 2) (Mat2.mul (ekD p) (ekD p)) zero := by
  simp [Mat2.ModEq, ekD, zero, eye, Mat2.mul, Mat2.smul, Nat.pow_two]

theorem ek_dF_comm (p : Nat) :
    Mat2.ModEq (p ^ 2) (Mat2.mul (ekD p) ekF) (Mat2.mul ekF (ekD p)) := by
  simp [Mat2.ModEq, ekD, ekF, eye, Mat2.mul, Mat2.smul, Nat.mul_comm]

theorem ek_Vd (p : Nat) :
    Mat2.ModEq (p ^ 2) (Mat2.mul (ekV p) (ekD p))
      (Mat2.mul (Mat2.smul p (ekD p)) (ekV p)) := by
  simp [Mat2.ModEq, ekV, ekD, eye, Mat2.mul, Mat2.smul, Nat.pow_two,
    Nat.mul_assoc]

theorem ek_p_lt_sq {p : Nat} (hp : 2 ≤ p) : p < p ^ 2 := by
  rw [Nat.pow_two]
  have h := Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) (show 0 < p by omega)
  simpa using h

theorem ek_eta_factor (p : Nat) : p ^ 2 - p = p * (p - 1) := by
  rw [Nat.pow_two, Nat.mul_sub_left_distrib, Nat.mul_one]

theorem ekEta_eq_sub (p : Nat) :
    ekEta p = Mat2.smul (p ^ 2 - p) eye := by
  congr 1 <;> simp [ekEta, eye, Mat2.smul, ek_eta_factor]

theorem ek_eta_torsion {p : Nat} (hp : 2 ≤ p) :
    Mat2.ModEq (p ^ 2) (Mat2.smul p (ekEta p)) zero ∧
    ¬ Mat2.ModEq (p ^ 2) (ekEta p) zero := by
  have hplt : p < p ^ 2 := ek_p_lt_sq hp
  have hfactor : p ^ 2 - p = p * (p - 1) := ek_eta_factor p
  have hsubpos : 0 < p ^ 2 - p := by omega
  have hsublt : p ^ 2 - p < p ^ 2 := by omega
  have hassoc : p * (p * (p - 1)) = (p * p) * (p - 1) := by grind
  constructor
  · simp [Mat2.ModEq, ekEta, zero, eye, Mat2.smul, Nat.pow_two, hassoc]
  · intro h
    rcases h with ⟨h00, _⟩
    simp [ekEta, zero, eye, Mat2.smul] at h00
    rw [← hfactor, Nat.mod_eq_of_lt hsublt] at h00
    omega

theorem ek_dF_ne_pFd {p : Nat} (hp : 2 ≤ p) :
    ¬ Mat2.ModEq (p ^ 2) (Mat2.mul (ekD p) ekF)
      (Mat2.mul (Mat2.smul p ekF) (ekD p)) := by
  have hplt : p < p ^ 2 := ek_p_lt_sq hp
  intro h
  rcases h with ⟨h00, _⟩
  simp [ekD, ekF, eye, Mat2.mul, Mat2.smul] at h00
  rw [Nat.mod_eq_of_lt hplt] at h00
  rw [show p * p = p ^ 2 from (Nat.pow_two p).symm, Nat.mod_self] at h00
  omega

theorem ek_shear_noncomm {p : Nat} (hp : 2 ≤ p) :
    ¬ Mat2.ModEq (p ^ 2) (Mat2.mul shearA shearB) (Mat2.mul shearB shearA) := by
  have hplt : p < p ^ 2 := ek_p_lt_sq hp
  have hm1 : 1 < p ^ 2 := by omega
  have hm2 : 2 < p ^ 2 := by
    have h4 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
    omega
  intro h
  rcases h with ⟨h00, _⟩
  simp [shearA, shearB, Mat2.mul, Nat.mod_eq_of_lt hm1,
    Nat.mod_eq_of_lt hm2] at h00

/-! ## Universal compositeness and exact factorization -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def pSeq (d : Nat) : Nat := 3 * 2 ^ (2 * d - 1) * d * fact d

theorem fact_pos (d : Nat) : 0 < fact d := by
  induction d with
  | zero => decide
  | succ d ih => exact Nat.mul_pos (by omega) ih

theorem pSeq_factor {d : Nat} (hd : 1 ≤ d) :
    pSeq d = (3 * 2 ^ (d - 1) * d * fact d) * 2 ^ d := by
  cases d with
  | zero => omega
  | succ k =>
    simp only [pSeq, Nat.add_sub_cancel]
    rw [show 2 * (k + 1) - 1 = k + (k + 1) by omega, Nat.pow_add]
    grind

theorem pSeq_pos {d : Nat} (hd : 1 ≤ d) : 0 < pSeq d := by
  unfold pSeq
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
    (by omega)) (fact_pos d)

theorem pSeq_two_dvd {d : Nat} (hd : 1 ≤ d) : 2 ∣ pSeq d := by
  rw [pSeq_factor hd]
  cases d with
  | zero => omega
  | succ k =>
    refine ⟨(3 * 2 ^ k * (k + 1) * fact (k + 1)) * 2 ^ k, ?_⟩
    rw [Nat.pow_succ]
    grind

theorem pSeq_three_dvd (d : Nat) : 3 ∣ pSeq d := by
  refine ⟨2 ^ (2 * d - 1) * d * fact d, ?_⟩
  simp only [pSeq]
  grind

theorem pSeq_six_dvd {d : Nat} (hd : 1 ≤ d) : 6 ∣ pSeq d := by
  rw [pSeq_factor hd]
  cases d with
  | zero => omega
  | succ k =>
    refine ⟨(2 ^ k * (k + 1) * fact (k + 1)) * 2 ^ k, ?_⟩
    rw [Nat.pow_succ]
    grind

theorem pSeq_ge_six {d : Nat} (hd : 1 ≤ d) : 6 ≤ pSeq d := by
  exact Nat.le_of_dvd (pSeq_pos hd) (pSeq_six_dvd hd)

theorem pSeq_composite {d : Nat} (hd : 1 ≤ d) :
    ∃ a b : Nat, a ≥ 2 ∧ b ≥ 2 ∧ a * b = pSeq d := by
  rcases pSeq_two_dvd hd with ⟨b, hb⟩
  have hge := pSeq_ge_six hd
  exact ⟨2, b, by omega, by omega, hb.symm⟩

/-! ## Recursive integer product and literal arithmetic -/

def lagCount : Nat → Nat
  | 0 => 1
  | n + 1 => (2 ^ (n + 1) + 1) * lagCount n

theorem lagCount_one : lagCount 1 = 3 := by decide
theorem lagCount_two : lagCount 2 = 15 := by decide
theorem lagCount_three : lagCount 3 = 135 := by decide
theorem lagCount_four : lagCount 4 = 2295 := by decide
theorem lagCount_degree_product : 15 * 2295 = 34425 := by decide

theorem lagCount_three_dvd (n : Nat) (hn : 1 ≤ n) : 3 ∣ lagCount n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lagCount]
    cases n with
    | zero => exact ⟨1, by decide⟩
    | succ n => exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

theorem lagCount_odd (n : Nat) : lagCount n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [lagCount]
    simp [Nat.mul_mod, Nat.add_mod, Nat.pow_succ, ih]

theorem polarization_product_obstruction :
    1 * 1 * 2 * 4 = 8 ∧ 8 ≠ 64 ∧ 2 ^ 6 = 64 := by decide

theorem polarization_squared_product (d1 d2 d3 d4 : Nat)
    (h : d1 * d2 * d3 * d4 = 8) :
    (d1 * d2 * d3 * d4) ^ 2 = 64 := by
  rw [h]

/-! ## Floor-sum arithmetic -/


def bpFloorTerm (p n i : Nat) : Nat := (p ^ i - 1) * (n / p ^ (2 * i))

def bpFloorSum (p n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bpFloorSum p n k + bpFloorTerm p n (k + 1)

def bpDivSum (p n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bpDivSum p n k + n / p ^ (k + 1)

theorem bpFloorTerm_le (p n i : Nat) (hp : 0 < p) :
    bpFloorTerm p n i ≤ n / p ^ i := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hp)).2
  have hq : (n / p ^ (2 * i)) * p ^ (2 * i) ≤ n := Nat.div_mul_le_self _ _
  have hpow : p ^ (2 * i) = p ^ i * p ^ i := by
    rw [show 2 * i = i + i by omega, Nat.pow_add]
  calc
    ((p ^ i - 1) * (n / p ^ (2 * i))) * p ^ i =
        (n / p ^ (2 * i)) * ((p ^ i - 1) * p ^ i) := by grind
    _ ≤ (n / p ^ (2 * i)) * (p ^ i * p ^ i) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _ = (n / p ^ (2 * i)) * p ^ (2 * i) := by rw [hpow]
    _ ≤ n := hq

theorem bpFloorSum_le (p n k : Nat) (hp : 0 < p) :
    bpFloorSum p n k ≤ bpDivSum p n k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [bpFloorSum, bpDivSum]
    exact Nat.add_le_add ih (bpFloorTerm_le p n (k + 1) hp)

theorem bpDivSum_eq_zero_of_lt (p n k : Nat) (hp : 0 < p) (h : n < p) :
    bpDivSum p n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bpDivSum, ih]
    have hpow : p ≤ p ^ (k + 1) := by
      have hle : p ^ 1 ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp (by omega)
      simpa using hle
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h hpow), Nat.add_zero]

theorem bpDivSum_succ (p n k : Nat) :
    bpDivSum p n (k + 1) = n / p + bpDivSum p (n / p) k := by
  induction k with
  | zero => simp [bpDivSum]
  | succ k ih =>
    have hdiv : n / p ^ (k + 1 + 1) = (n / p) / p ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [bpDivSum.eq_2 p n (k + 1), bpDivSum.eq_2 p (n / p) k]
    rw [ih, hdiv]
    grind

theorem bpDivSum_lt (p : Nat) (hp : 2 ≤ p) :
    ∀ n k : Nat, 1 ≤ n → 1 ≤ k → bpDivSum p n k < n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hn hk
    by_cases hsmall : n < p
    · rw [bpDivSum_eq_zero_of_lt p n k (by omega) hsmall]
      omega
    · have hple : p ≤ n := by omega
      have hnpos : 0 < n := by omega
      cases k with
      | zero => omega
      | succ k =>
        rw [bpDivSum_succ]
        have hmlt : n / p < n := Nat.div_lt_self hnpos (by omega)
        have hmpos : 0 < n / p := Nat.div_pos hple (by omega)
        by_cases hk0 : k = 0
        · subst k
          simpa [bpDivSum] using hmlt
        · have ih' := ih (n / p) hmlt k (by omega) (by omega)
          have hmul : (n / p) * p ≤ n := Nat.div_mul_le_self n p
          have h2m : 2 * (n / p) ≤ n := by
            calc
              2 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right _ hp
              _ = (n / p) * p := Nat.mul_comm _ _
              _ ≤ n := hmul
          omega

/-! ## Exact floor-sum identity and universal bound -/

def bpTerm (p n i : Nat) : Nat :=
  2 * (p ^ i - 1) * (p - 1 + n / p ^ (2 * i))

def bpDegreeSum (p n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bpDegreeSum p n k + bpTerm p n (k + 1)

def bpDegree (p n : Nat) : Nat := bpDegreeSum p n (n - 1)
def bpFloor (p n : Nat) : Nat := bpFloorSum p n (n - 1)

theorem bpDegreeSum_identity (p n k : Nat) (hp : 2 ≤ p) :
    bpDegreeSum p n k + 2 * ((p - 1) * (k + 1)) + 2 =
      2 * p ^ (k + 1) + 2 * bpFloorSum p n k := by
  induction k with
  | zero =>
    simp [bpDegreeSum, bpFloorSum]
    grind
  | succ k ih =>
    have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p (by omega)
    rw [bpDegreeSum.eq_2 p n k, bpFloorSum.eq_2 p n k, bpTerm, bpFloorTerm,
      Nat.pow_succ p (k + 1)]
    generalize ha : p ^ (k + 1) = a at ih hpow ⊢
    generalize hq : n / p ^ (2 * (k + 1)) = q at ⊢
    clear ha hq
    cases p with
    | zero => omega
    | succ x =>
      cases a with
      | zero => omega
      | succ y =>
        simp only [Nat.add_sub_cancel] at *
        grind

theorem bpDegree_identity {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    bpDegree p n + 2 * ((p - 1) * n) + 2 =
      2 * p ^ n + 2 * bpFloor p n := by
  have h := bpDegreeSum_identity p n (n - 1) hp
  rw [show n - 1 + 1 = n by omega] at h
  exact h

theorem bpFloor_lt {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) : bpFloor p n < n := by
  by_cases hn1 : n = 1
  · subst n
    simp [bpFloor, bpFloorSum]
  · have hdiv := bpDivSum_lt p hp n (n - 1) (by omega) (by omega)
    exact Nat.lt_of_le_of_lt (bpFloorSum_le p n (n - 1) (by omega)) hdiv

theorem bpFloor_lt_target {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    bpFloor p n < (p - 1) * n := by
  have hlt := bpFloor_lt hp hn
  have hle : n ≤ (p - 1) * n := Nat.le_mul_of_pos_left n (by omega)
  exact Nat.lt_of_lt_of_le hlt hle

theorem bpDegree_lt {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    bpDegree p n < 2 * (p ^ n - 1) := by
  have hid := bpDegree_identity hp hn
  have hF0 := bpFloor_lt_target hp hn
  have hF : 2 * bpFloor p n < 2 * ((p - 1) * n) :=
    Nat.mul_lt_mul_of_pos_left hF0 (by decide)
  have hpow : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
  omega

theorem bpDegree_two_samples :
    bpDegree 2 1 = 0 ∧ bpDegree 2 2 = 2 ∧ bpDegree 2 3 = 8 ∧
    bpDegree 2 4 = 24 ∧ bpDegree 2 5 = 54 := by decide

/-! ## Elementary comparisons of stipulated exponents 3 and 4 -/

def rwPrintedExponent : Nat := 3
def rwPowerChainHeight : Nat := 4
def rwIndexHeight : Nat := 4
def rwRankExponent (p n j : Nat) : Nat := p ^ (n * j)

theorem rw_erratum_witness {p : Nat} (hp : 2 ≤ p) :
    rwPrintedExponent = 3 ∧ rwPowerChainHeight = 4 ∧ rwIndexHeight = 4 ∧
    rwPrintedExponent ≠ rwPowerChainHeight ∧
    p ^ rwPrintedExponent ≠ p ^ rwPowerChainHeight ∧
    rwRankExponent p 2 2 = p ^ 4 := by
  have hpow : p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨rfl, rfl, rfl, by decide, ?_, rfl⟩
  simpa [rwPrintedExponent, rwPowerChainHeight] using (Nat.ne_of_lt hpow)


/-! ## Standalone rational inequalities -/

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases (Rat.le_total (a := 0) (b := x)) with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hmul := Rat.mul_nonneg hn hn
    grind

def hubnerDenom (Y1 Y2 Y3 u1 u2 u3 : Rat) : Rat :=
  u2 * u3 * Y2 * Y3 + u1 * u3 * Y1 * Y3 + u1 * u2 * Y1 * Y2

theorem hubner_denom_cleared_pos {Y1 Y2 Y3 u1 u2 u3 : Rat}
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (hY3 : 0 < Y3)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    (hnondeg : 0 < u1 * u2 + u1 * u3 + u2 * u3) :
    0 < hubnerDenom Y1 Y2 Y3 u1 u2 u3 := by
  have hn1 : 0 ≤ u2 * u3 * Y2 * Y3 :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hu2 hu3) (by grind)) (by grind)
  have hn2 : 0 ≤ u1 * u3 * Y1 * Y3 :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hu1 hu3) (by grind)) (by grind)
  have hn3 : 0 ≤ u1 * u2 * Y1 * Y2 :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hu1 hu2) (by grind)) (by grind)
  by_cases h12 : 0 < u1 * u2
  · have hp : 0 < u1 * u2 * Y1 * Y2 := Rat.mul_pos (Rat.mul_pos h12 hY1) hY2
    unfold hubnerDenom
    grind
  · by_cases h13 : 0 < u1 * u3
    · have hp : 0 < u1 * u3 * Y1 * Y3 := Rat.mul_pos (Rat.mul_pos h13 hY1) hY3
      unfold hubnerDenom
      grind
    · by_cases h23 : 0 < u2 * u3
      · have hp : 0 < u2 * u3 * Y2 * Y3 := Rat.mul_pos (Rat.mul_pos h23 hY2) hY3
        unfold hubnerDenom
        grind
      · have h12z : u1 * u2 = 0 := by
          have hn : 0 ≤ u1 * u2 := Rat.mul_nonneg hu1 hu2
          grind
        have h13z : u1 * u3 = 0 := by
          have hn : 0 ≤ u1 * u3 := Rat.mul_nonneg hu1 hu3
          grind
        have h23z : u2 * u3 = 0 := by
          have hn : 0 ≤ u2 * u3 := Rat.mul_nonneg hu2 hu3
          grind
        rw [h12z, h13z, h23z] at hnondeg
        grind

theorem hubner_subst_identity_cleared (Y1 Y2 Y3 s t : Rat) :
    (1 - s) * t * (1 - t) * Y2 * Y3 + s * t * (1 - t) * Y1 * Y3 +
        s * (1 - s) * t * t * Y1 * Y2 =
      t * ((1 - t) * ((1 - s) * Y2 + s * Y1) * Y3 +
        t * (s * (1 - s)) * Y1 * Y2) := by
  grind

theorem hubner_denom_antitone_cleared (a1 a2 a3 Y1 Y1' Y2 Y3 : Rat)
    (ha1 : 0 ≤ a1) (hY2 : 0 < Y2) (hY3 : 0 < Y3) (h : Y1 ≤ Y1') :
    (a1 * Y2 * Y3 + a2 * Y1' * Y3 + a3 * Y1' * Y2) * Y1 ≤
      (a1 * Y2 * Y3 + a2 * Y1 * Y3 + a3 * Y1 * Y2) * Y1' := by
  have hsub : 0 ≤ Y1' - Y1 := by grind
  have hn : 0 ≤ Y2 * Y3 * a1 * (Y1' - Y1) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) ha1) hsub
  grind

theorem hubner_A_bound_cleared {Y1 Y2 s : Rat}
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Y1 * Y2 ≤ ((1 - s) * Y2 + s * Y1) * max Y1 Y2 := by
  rcases (Rat.le_total (a := Y1) (b := Y2)) with h | h
  · have hmax : max Y1 Y2 = Y2 := by grind
    rw [hmax]
    have hn : 0 ≤ Y2 * (Y2 - Y1) * (1 - s) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
    grind
  · have hmax : max Y1 Y2 = Y1 := by grind
    rw [hmax]
    have hn : 0 ≤ Y1 * s * (Y1 - Y2) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) hs0) (by grind)
    grind

theorem hubner_B_bound_cleared (s : Rat) : 4 * s * (1 - s) ≤ 1 := by
  have h := rat_sq_nonneg (2 * s - 1)
  grind

theorem hubner_permutation_symmetry (Y1 Y2 Y3 u1 u2 u3 : Rat) :
    hubnerDenom Y2 Y1 Y3 u2 u1 u3 = hubnerDenom Y1 Y2 Y3 u1 u2 u3 := by
  unfold hubnerDenom
  grind

theorem hubner_pointwise_collapse (a1 a2 a3 : Rat) (k : Nat)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 < a3) :
    0 < a1 + a2 + a3 * (4 ^ k : Rat) ∧
      a3 * (4 ^ k : Rat) ≤ a1 + a2 + a3 * (4 ^ k : Rat) := by
  have hpow : 0 < (4 ^ k : Rat) := Rat.pow_pos (by decide)
  have hp : 0 < a3 * (4 ^ k : Rat) := Rat.mul_pos ha3 hpow
  constructor <;> grind

end Js50916Core
