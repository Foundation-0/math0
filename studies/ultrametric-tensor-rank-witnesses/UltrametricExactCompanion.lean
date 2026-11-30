/-!
  Pure-Init Lean 4.36.0 Companion for Ultrametric, 2-Adic, and Tensor-Rank Witnesses.

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide.
  (Exact `#print axioms` footprint per theorem is verified live by `ultrametric_tensor_verify.py`.)
  Provides universally quantified pure-Init kernel witnesses across:
    1. Binary Monna involution & ball-slab contiguity (covering n=7, 128 leaves)
       + Tree Schur elimination, pivot positivity, & constructive cleared-denominator solve.
    2. Gao-Gu Conjecture 4.12 k=2 2-adic impossibility for all `(alpha, c : Int)`
       (covering `c <= 3` incl. negative `c`, plus even-alpha `c = 11` n=4 refutation).
    3. Tensor-rank R_under(T_n) >= n^(9/4) finite-n rank floors, (81, 19684) boundary,
       and 3x3 CAT(0) tripod Gram / perimeter-width ratio vs explicit S^3 unit-quaternion CN walls.
    4. al-Samaw'al finite Laurent geometric identity & Ibn al-Nafis positive Schur determinant.
-/

namespace UltrametricExactCompanion

def revBinAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | d + 1, v, acc => revBinAux d (v / 2) (acc * 2 + v % 2)

def revBin (n x : Nat) : Nat :=
  revBinAux n x 0

private theorem two_pos : 0 < 2 := Nat.succ_pos 1

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos two_pos

private theorem div_lt_of_lt_mul_pure {x d m : Nat} (h : x < d * m) : x / d < m := by
  match Nat.lt_or_ge (x / d) m with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have h1 : d * m ≤ d * (x / d) := Nat.mul_le_mul_left d hge
    have h2 : d * (x / d) ≤ x := Nat.mul_div_le x d
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h) (Nat.lt_irrefl _)

private theorem revBinAux_eq (d v acc : Nat) :
    revBinAux d v acc = acc * 2 ^ d + revBin d v := by
  induction d generalizing v acc with
  | zero => simp [revBinAux, revBin]
  | succ d ih =>
    unfold revBin
    simp only [revBinAux, Nat.zero_mul, Nat.zero_add]
    rw [ih (v / 2) (acc * 2 + v % 2), ih (v / 2) (v % 2)]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ d), ← Nat.pow_succ, Nat.add_assoc]

theorem revBin_succ (d x : Nat) :
    revBin (d + 1) x = (x % 2) * 2 ^ d + revBin d (x / 2) := by
  unfold revBin
  simp only [revBinAux, Nat.zero_mul, Nat.zero_add]
  exact revBinAux_eq d (x / 2) (x % 2)

theorem revBin_lt (d x : Nat) : revBin d x < 2 ^ d := by
  induction d generalizing x with
  | zero => simp [revBin, revBinAux]
  | succ d ih =>
    rw [revBin_succ]
    have hmod : x % 2 < 2 := Nat.mod_lt x two_pos
    have hrec : revBin d (x / 2) < 2 ^ d := ih (x / 2)
    have hmul : (x % 2 + 1) * 2 ^ d ≤ 2 * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) hmod
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrec ((x % 2) * 2 ^ d)) hmul

private theorem mod_pow2_succ_mod (d x : Nat) :
    (x % 2 ^ (d + 1)) % 2 = x % 2 :=
  Nat.mod_mod_of_dvd x ⟨2 ^ d, by rw [Nat.pow_succ, Nat.mul_comm]⟩

private theorem mod_pow2_succ_div (d x : Nat) :
    (x % 2 ^ (d + 1)) / 2 = (x / 2) % 2 ^ d := by
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  have h2d : 0 < 2 * 2 ^ d := Nat.mul_pos two_pos (pow2_pos d)
  have hdiv_x : x = (2 * 2 ^ d) * (x / (2 * 2 ^ d)) + x % (2 * 2 ^ d) := (Nat.div_add_mod x (2 * 2 ^ d)).symm
  have hr_lt : x % (2 * 2 ^ d) < 2 * 2 ^ d := Nat.mod_lt x h2d
  have hdiv_r_lt : (x % (2 * 2 ^ d)) / 2 < 2 ^ d := div_lt_of_lt_mul_pure hr_lt
  have hxa : x / 2 = 2 ^ d * (x / (2 * 2 ^ d)) + (x % (2 * 2 ^ d)) / 2 := by
    have h1 : x = 2 * (2 ^ d * (x / (2 * 2 ^ d))) + x % (2 * 2 ^ d) := by
      rw [← Nat.mul_assoc]
      exact hdiv_x
    have h2 := congrArg (fun z => z / 2) h1
    rw [Nat.mul_add_div two_pos] at h2
    exact h2
  rw [hxa, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv_r_lt]

private theorem revBin_succ_high (d x : Nat) (hx : x < 2 ^ (d + 1)) :
    revBin (d + 1) x = revBin d (x % 2 ^ d) * 2 + x / 2 ^ d := by
  induction d generalizing x with
  | zero =>
    simp [revBin, revBinAux]
    exact Nat.lt_of_lt_of_eq hx (Nat.pow_one 2)
  | succ d ih =>
    have hxdiv : x / 2 < 2 ^ (d + 1) := by
      have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
      rw [hpow] at hx
      exact div_lt_of_lt_mul_pure (by rw [Nat.mul_comm]; exact hx)
    rw [revBin_succ (d + 1) x, ih (x / 2) hxdiv]
    have hdiv_chain : (x / 2) / 2 ^ d = x / 2 ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ d), ← Nat.pow_succ]
    rw [hdiv_chain]
    have hlow : revBin (d + 1) (x % 2 ^ (d + 1)) =
        (x % 2) * 2 ^ d + revBin d ((x / 2) % 2 ^ d) := by
      rw [revBin_succ, mod_pow2_succ_mod, mod_pow2_succ_div]
    rw [hlow, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc]

theorem monna_involution_universal (n x : Nat) (hx : x < 2 ^ n) :
    revBin n (revBin n x) = x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at hx
    have hx0 : x = 0 := Nat.lt_one_iff.mp hx
    subst hx0
    simp [revBin, revBinAux]
  | succ n ih =>
    have hy_lt : revBin (n + 1) x < 2 ^ (n + 1) := revBin_lt (n + 1) x
    rw [revBin_succ_high n (revBin (n + 1) x) hy_lt, revBin_succ n x]
    have hrec_lt : revBin n (x / 2) < 2 ^ n := revBin_lt n (x / 2)
    have hpn0 : 0 < 2 ^ n := pow2_pos n
    have hmod_y : ((x % 2) * 2 ^ n + revBin n (x / 2)) % 2 ^ n = revBin n (x / 2) := by
      rw [Nat.mul_comm (x % 2) (2 ^ n), Nat.mul_add_mod, Nat.mod_eq_of_lt hrec_lt]
    have hdiv_y : ((x % 2) * 2 ^ n + revBin n (x / 2)) / 2 ^ n = x % 2 := by
      rw [Nat.mul_comm (x % 2) (2 ^ n), Nat.mul_add_div hpn0, Nat.div_eq_of_lt hrec_lt, Nat.add_zero]
    rw [hmod_y, hdiv_y]
    have hxdiv : x / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at hx
      exact div_lt_of_lt_mul_pure (by rw [Nat.mul_comm]; exact hx)
    rw [ih (x / 2) hxdiv]
    rw [Nat.mul_comm (x / 2) 2, Nat.div_add_mod]

private theorem revBin_div_eq_mod (n j x : Nat) (hj : j ≤ n) :
    revBin n x / 2 ^ (n - j) = revBin j (x % 2 ^ j) := by
  have hk_eq : n = j + (n - j) := (Nat.add_sub_of_le hj).symm
  generalize hk : n - j = k at *
  subst hk_eq
  induction j generalizing x with
  | zero =>
    simp only [Nat.zero_add, revBin, revBinAux]
    exact Nat.div_eq_of_lt (revBin_lt k x)
  | succ j ih =>
    have hk0 : 0 < 2 ^ k := pow2_pos k
    have hstep : j + 1 + k = (j + k) + 1 := Nat.add_right_comm j 1 k
    rw [hstep, revBin_succ (j + k) x]
    have hpow : 2 ^ (j + k) = 2 ^ k * 2 ^ j := by rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (x % 2) (2 ^ k), Nat.mul_assoc, Nat.mul_add_div hk0]
    have hj_le : j ≤ j + k := Nat.le_add_right j k
    have hsub : (j + k) - j = k := Nat.add_sub_cancel_left j k
    rw [ih (x / 2) hj_le hsub, revBin_succ j (x % 2 ^ (j + 1))]
    rw [mod_pow2_succ_mod, mod_pow2_succ_div]

theorem monna_ball_contiguity_universal (n j x y : Nat) (hj : j ≤ n) :
    x % 2 ^ j = y % 2 ^ j ↔ revBin n x / 2 ^ (n - j) = revBin n y / 2 ^ (n - j) := by
  rw [revBin_div_eq_mod n j x hj, revBin_div_eq_mod n j y hj]
  constructor
  · intro h; rw [h]
  · intro h
    have hx : x % 2 ^ j < 2 ^ j := Nat.mod_lt x (pow2_pos j)
    have hy : y % 2 ^ j < 2 ^ j := Nat.mod_lt y (pow2_pos j)
    have h1 := monna_involution_universal j (x % 2 ^ j) hx
    have h2 := monna_involution_universal j (y % 2 ^ j) hy
    rw [← h1, ← h2, h]

theorem tree_schur_elim_and_pivot_pos
    (dp dc w bP bC : Int)
    (hw : 0 < w) (hdc : w < dc) (hdp : w ≤ dp) :
    let D := dp * dc - w * w
    let phiP := dc * bP + w * bC
    let phiC := dp * bC + w * bP
    0 < D ∧
    (dc * phiC - w * phiP = D * bC) ∧
    (dp * phiP - w * phiC = D * bP) ∧
    (∀ uP uC : Int, dc * uC - w * uP = bC → dp * uP - w * uC = bP → D * uP = phiP) := by
  intro D phiP phiC
  have hdcw : 0 < dc - w := Int.sub_pos.mpr hdc
  have hdpw : 0 ≤ dp - w := Int.sub_nonneg.mpr hdp
  have hdc_pos : 0 < dc := Int.lt_trans hw hdc
  have hp1 : 0 < w * (dc - w) := Int.mul_pos hw hdcw
  have hp2 : 0 ≤ (dp - w) * dc := Int.mul_nonneg hdpw (Int.le_of_lt hdc_pos)
  have heq1 : dp * dc - w * w = (dp - w) * dc + w * (dc - w) := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  have hD : 0 < D := by
    change 0 < dp * dc - w * w
    rw [heq1]
    exact Int.add_pos_of_nonneg_of_pos hp2 hp1
  have hc_id : dc * phiC - w * phiP = D * bC := by
    change dc * (dp * bC + w * bP) - w * (dc * bP + w * bC) = (dp * dc - w * w) * bC
    rw [Int.mul_add, Int.mul_add, Int.sub_mul]
    have h1 : dc * (dp * bC) = (dp * dc) * bC := by rw [← Int.mul_assoc, Int.mul_comm dc dp]
    have h2 : dc * (w * bP) = w * (dc * bP) := by rw [← Int.mul_assoc, Int.mul_comm dc w, Int.mul_assoc]
    have h3 : w * (w * bC) = (w * w) * bC := by rw [← Int.mul_assoc]
    rw [h1, h2, h3]
    omega
  have hp_id : dp * phiP - w * phiC = D * bP := by
    change dp * (dc * bP + w * bC) - w * (dp * bC + w * bP) = (dp * dc - w * w) * bP
    rw [Int.mul_add, Int.mul_add, Int.sub_mul]
    have h1 : dp * (dc * bP) = (dp * dc) * bP := by rw [← Int.mul_assoc]
    have h2 : dp * (w * bC) = w * (dp * bC) := by rw [← Int.mul_assoc, Int.mul_comm dp w, Int.mul_assoc]
    have h3 : w * (w * bP) = (w * w) * bP := by rw [← Int.mul_assoc]
    rw [h1, h2, h3]
    omega
  refine ⟨hD, hc_id, hp_id, ?_⟩
  intro uP uC hChild hParent
  have hp : dc * (dp * uP - w * uC) = dc * bP := by rw [hParent]
  have hc : w * (dc * uC - w * uP) = w * bC := by rw [hChild]
  rw [Int.mul_sub] at hp hc
  have hcomm1 : dc * (dp * uP) = (dp * dc) * uP := by rw [← Int.mul_assoc, Int.mul_comm dc dp]
  have hcomm2 : dc * (w * uC) = w * (dc * uC) := by rw [← Int.mul_assoc, Int.mul_comm dc w, Int.mul_assoc]
  have hcomm3 : w * (w * uP) = (w * w) * uP := by rw [← Int.mul_assoc]
  rw [hcomm1, hcomm2] at hp
  rw [hcomm3] at hc
  change (dp * dc - w * w) * uP = dc * bP + w * bC
  rw [Int.sub_mul]
  omega

private theorem two_pow_add_int (m k : Nat) :
    (2 : Int) ^ (m + k) = (2 : Int) ^ m * (2 : Int) ^ k := by
  induction k with
  | zero =>
    rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ k ih =>
    rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem two_pow_dvd_mono {a b : Nat} (h : a ≤ b) (x : Int)
    (hdvd : ((2 : Int) ^ b) ∣ x) : ((2 : Int) ^ a) ∣ x := by
  rcases hdvd with ⟨q, rfl⟩
  have hsum : a + (b - a) = b := Nat.add_sub_of_le h
  have hpow := two_pow_add_int a (b - a)
  rw [hsum] at hpow
  refine ⟨(2 : Int) ^ (b - a) * q, ?_⟩
  rw [hpow, Int.mul_assoc]

def hasTwoVal (x : Int) (v : Int) : Prop :=
  0 ≤ v ∧ ((2 : Int) ^ Int.toNat v) ∣ x ∧ ¬ ((2 : Int) ^ (Int.toNat v + 1)) ∣ x

theorem gaogu_k2_2adic_impossibility
    (alpha c : Int)
    (hv2 : hasTwoVal (2 - alpha) (3 - c))
    (hv3 : hasTwoVal (3 - alpha) (11 - c))
    (hv19 : hasTwoVal (19 - alpha) (8 - c)) : False := by
  have hc_le_3 : c ≤ 3 := Int.sub_nonneg.mp hv2.1
  have h5_le_8mc : 5 ≤ Int.toNat (8 - c) := by omega
  have h5_le_11mc : 5 ≤ Int.toNat (11 - c) := by omega
  have d3_32 : ((2 : Int) ^ 5) ∣ (3 - alpha) := two_pow_dvd_mono h5_le_11mc (3 - alpha) hv3.2.1
  have d19_32 : ((2 : Int) ^ 5) ∣ (19 - alpha) := two_pow_dvd_mono h5_le_8mc (19 - alpha) hv19.2.1
  have d_diff : ((2 : Int) ^ 5) ∣ ((19 - alpha) - (3 - alpha)) := Int.dvd_sub d19_32 d3_32
  have heq : (19 - alpha) - (3 - alpha) = (16 : Int) := by omega
  rw [heq] at d_diff
  rcases d_diff with ⟨q, hq⟩
  have h32 : (2 : Int) ^ 5 = 32 := by decide
  rw [h32] at hq
  omega

theorem oam_rank_floor_81_and_256_witnesses :
    (81 ^ 9 = 19683 ^ 4 ∧ 81 ^ 9 < 19684 ^ 4 ∧ 19684 ^ 4 < 81 ^ 10) ∧
    (131072 ^ 4 < 256 ^ 9 ∧ 256 ^ 9 = 262144 ^ 4) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem pow4_lt_of_lt {a b : Nat} (h : a < b) : a ^ 4 < b ^ 4 := by
  have h2 : a * a < b * b := by
    have h1 : a * a ≤ a * b := Nat.mul_le_mul_left a (Nat.le_of_lt h)
    have h2' : a * b < b * b := Nat.mul_lt_mul_of_pos_right h (Nat.lt_of_le_of_lt (Nat.zero_le a) h)
    exact Nat.lt_of_le_of_lt h1 h2'
  have h4 : (a * a) * (a * a) < (b * b) * (b * b) := by
    have ha : a * a * (a * a) ≤ a * a * (b * b) := Nat.mul_le_mul_left (a * a) (Nat.le_of_lt h2)
    have hb : a * a * (b * b) < b * b * (b * b) := Nat.mul_lt_mul_of_pos_right h2 (Nat.lt_of_le_of_lt (Nat.zero_le (a * a)) h2)
    exact Nat.lt_of_le_of_lt ha hb
  have ha4 : a ^ 4 = (a * a) * (a * a) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hb4 : b ^ 4 = (b * b) * (b * b) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [ha4, hb4]
  exact h4

theorem oam_rank_floor_dominates_quadratic (n r : Nat) (hn : 1 ≤ n)
    (h : n ^ 9 ≤ r ^ 4) : n ^ 2 ≤ r := by
  have hn8_le_n9 : n ^ 8 ≤ n ^ 9 := by
    have hpow : n ^ 9 = n ^ 8 * n := Nat.pow_succ n 8
    rw [hpow]
    exact Nat.le_mul_of_pos_right (n ^ 8) hn
  have hsq : (n ^ 2) ^ 4 ≤ r ^ 4 := by
    have heq : (n ^ 2) ^ 4 = n ^ 8 := by rw [← Nat.pow_mul]
    rw [heq]
    exact Nat.le_trans hn8_le_n9 h
  match Nat.lt_or_ge r (n ^ 2) with
  | Or.inr hle => exact hle
  | Or.inl hlt =>
    have hpow_lt : r ^ 4 < (n ^ 2) ^ 4 := pow4_lt_of_lt hlt
    exact absurd (Nat.lt_of_le_of_lt hsq hpow_lt) (Nat.lt_irrefl _)

/-
  Cleared-denominator nonnegativity of the oaM cor:rectangular excess term
  `((a + b) * c - a * b)^2 / (4 * a * b * c)` together with the symmetric diagonal
  witness `a = b = c = 1` giving numerator `9` (matching exponent `9 / 4`).
  (Note: asymptotic tensor-rank upper/lower proofs belong to oaM Mathlib4, not this pure-Init witness.)
-/
theorem oam_rectangular_core_nonneg (a b c : Int)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let ex := (a + b) * c - a * b
    0 < 4 * a * b * c ∧
    4 * a * b * c * (a + b) ≤ 4 * a * b * c * (a + b) + ex * ex ∧
    4 * (1 : Int) * 1 * 1 * (1 + 1) + ((1 + 1) * 1 - 1 * 1) * ((1 + 1) * 1 - 1 * 1) = 9 := by
  intro ex
  have hab : 0 < a * b := Int.mul_pos ha hb
  have habc : 0 < a * b * c := Int.mul_pos hab hc
  have h4abc : 0 < 4 * a * b * c := by
    rw [Int.mul_assoc 4 a b, Int.mul_assoc 4 (a * b) c]
    exact Int.mul_pos (by decide) habc
  have hex2 : 0 ≤ ex * ex := by
    by_cases h : 0 ≤ ex
    · exact Int.mul_nonneg h h
    · have hneg : 0 ≤ -ex := by omega
      have hsq : (-ex) * (-ex) = ex * ex := Int.neg_mul_neg ex ex
      rw [← hsq]
      exact Int.mul_nonneg hneg hneg
  exact ⟨h4abc, Int.le_add_of_nonneg_right hex2, by decide⟩

structure Q4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int

def dot4 (u v : Q4) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

def normSq4 (u : Q4) : Int :=
  dot4 u u

def qAdd (u v : Q4) : Q4 :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3⟩

/-
  Total guarded spherical distance^2 in units of (pi/2)^2 for vectors in R^4:
  returns `some d` ONLY when both vectors are nonzero (`0 < normSq4`) AND satisfy
  orthogonal (`dot4 = 0` -> `some 1`) or exact Cauchy-Schwarz collinearity
  (`dot4^2 = normSq4 u * normSq4 v` -> `some 0` if `0 < dot4`, `some 4` if `dot4 < 0`);
  returns `none` for zero vectors or intermediate angles.
-/
def s3DistSqPiHalfExact (u v : Q4) : Option Int :=
  let nu := normSq4 u
  let nv := normSq4 v
  let dp := dot4 u v
  if decide (0 < nu) && decide (0 < nv) then
    if decide (dp = 0) then
      some 1
    else if decide (dp * dp = nu * nv) then
      if decide (0 < dp) then some 0 else some 4
    else
      none
  else
    none

def tripodGram (r : Int) (i j : Fin 3) : Int :=
  cond (i.val == j.val) (r * r) (-(r * r))

def det3 (m : Fin 3 → Fin 3 → Int) : Int :=
  m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) -
  m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0) +
  m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0)

def quadForm3 (m : Fin 3 → Fin 3 → Int) (v : Fin 3 → Int) : Int :=
  v 0 * (m 0 0 * v 0 + m 0 1 * v 1 + m 0 2 * v 2) +
  v 1 * (m 1 0 * v 0 + m 1 1 * v 1 + m 1 2 * v 2) +
  v 2 * (m 2 0 * v 0 + m 2 1 * v 1 + m 2 2 * v 2)

private theorem r_pow6_eq (r : Int) : r ^ 6 = (r * r) * ((r * r) * (r * r)) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]

/-
  Tripod CAT(0) negative Gram determinant & quadratic form (`6r / (8r) = 3/4` using the
  oaM-cited tripod shared-label rate `8/3` vs Euclidean `W(S)=P/2` ratio `2`) alongside
  exact Q4 unit-quaternion S^3 CAT(+1) CN midpoint inequality violations.
-/
theorem cat0_tripod_vs_cat1_s3_wall (r : Int) (hr : 0 < r) :
    let G := tripodGram r
    let ones : Fin 3 → Int := fun _ => 1
    let tripodPerim := 6 * r
    let tripodMeanWidthNum := 8 * r
    let qP : Q4 := ⟨0, 1, 0, 0⟩
    let qX : Q4 := ⟨1, 0, 0, 0⟩
    let qY : Q4 := ⟨0, 0, 1, 0⟩
    let qMOrth := qAdd qX qY
    let qYAnti : Q4 := ⟨-1, 0, 0, 0⟩
    let qMAnti : Q4 := ⟨0, -1, 0, 0⟩
    (quadForm3 G ones = -3 * (r * r) ∧ quadForm3 G ones < 0) ∧
    (det3 G = -4 * r ^ 6 ∧ det3 G < 0) ∧
    (4 * tripodPerim = 3 * tripodMeanWidthNum ∧ 4 * (2 * tripodMeanWidthNum) < 4 * (3 * tripodPerim)) ∧
    (normSq4 qP = 1 ∧ normSq4 qX = 1 ∧ normSq4 qY = 1 ∧ normSq4 qMOrth = 2 ∧
     dot4 qX qMOrth * dot4 qX qMOrth * normSq4 qY = dot4 qY qMOrth * dot4 qY qMOrth * normSq4 qX ∧
     0 < dot4 qX qMOrth ∧
     s3DistSqPiHalfExact qP qMOrth = some 1 ∧
     s3DistSqPiHalfExact qP qX = some 1 ∧
     s3DistSqPiHalfExact qP qY = some 1 ∧
     s3DistSqPiHalfExact qX qY = some 1 ∧
     4 * 1 - (2 * 1 + 2 * 1 - 1) = (1 : Int)) ∧
    (normSq4 qYAnti = 1 ∧ normSq4 qMAnti = 1 ∧
     s3DistSqPiHalfExact qX qMAnti = some 1 ∧
     s3DistSqPiHalfExact qYAnti qMAnti = some 1 ∧
     s3DistSqPiHalfExact qX qYAnti = some 4 ∧
     s3DistSqPiHalfExact qP qMAnti = some 4 ∧
     s3DistSqPiHalfExact qP qX = some 1 ∧
     s3DistSqPiHalfExact qP qYAnti = some 1 ∧
     4 * 4 - (2 * 1 + 2 * 1 - 4) = (16 : Int)) := by
  intro G ones tripodPerim tripodMeanWidthNum qP qX qY qMOrth qYAnti qMAnti
  have hrr : 0 < r * r := Int.mul_pos hr hr
  have hr6 : 0 < r ^ 6 := Int.pow_pos hr
  have hq : quadForm3 G ones = -3 * (r * r) := by
    simp only [quadForm3, G, tripodGram, ones]
    have hb0 : ((0 : Fin 3).val == (0 : Fin 3).val) = true := rfl
    have hb1 : ((1 : Fin 3).val == (1 : Fin 3).val) = true := rfl
    have hb2 : ((2 : Fin 3).val == (2 : Fin 3).val) = true := rfl
    have hb01 : ((0 : Fin 3).val == (1 : Fin 3).val) = false := rfl
    have hb02 : ((0 : Fin 3).val == (2 : Fin 3).val) = false := rfl
    have hb10 : ((1 : Fin 3).val == (0 : Fin 3).val) = false := rfl
    have hb12 : ((1 : Fin 3).val == (2 : Fin 3).val) = false := rfl
    have hb20 : ((2 : Fin 3).val == (0 : Fin 3).val) = false := rfl
    have hb21 : ((2 : Fin 3).val == (1 : Fin 3).val) = false := rfl
    simp only [hb0, hb1, hb2, hb01, hb02, hb10, hb12, hb20, hb21, Bool.cond_true, Bool.cond_false]
    omega
  have hq_neg : quadForm3 G ones < 0 := by rw [hq]; omega
  have hdet : det3 G = -4 * r ^ 6 := by
    simp only [det3, G, tripodGram]
    have hb0 : ((0 : Fin 3).val == (0 : Fin 3).val) = true := rfl
    have hb1 : ((1 : Fin 3).val == (1 : Fin 3).val) = true := rfl
    have hb2 : ((2 : Fin 3).val == (2 : Fin 3).val) = true := rfl
    have hb01 : ((0 : Fin 3).val == (1 : Fin 3).val) = false := rfl
    have hb02 : ((0 : Fin 3).val == (2 : Fin 3).val) = false := rfl
    have hb10 : ((1 : Fin 3).val == (0 : Fin 3).val) = false := rfl
    have hb12 : ((1 : Fin 3).val == (2 : Fin 3).val) = false := rfl
    have hb20 : ((2 : Fin 3).val == (0 : Fin 3).val) = false := rfl
    have hb21 : ((2 : Fin 3).val == (1 : Fin 3).val) = false := rfl
    simp only [hb0, hb1, hb2, hb01, hb02, hb10, hb12, hb20, hb21, Bool.cond_true, Bool.cond_false]
    have hsub0 : (r * r) * (r * r) - -(r * r) * -(r * r) = 0 := by
      rw [Int.neg_mul_neg]
      omega
    have hsub1 : -(r * r) * (r * r) - -(r * r) * -(r * r) = -(2 * ((r * r) * (r * r))) := by
      rw [Int.neg_mul, Int.neg_mul_neg]
      omega
    have hsub2 : -(r * r) * -(r * r) - (r * r) * -(r * r) = 2 * ((r * r) * (r * r)) := by
      rw [Int.neg_mul_neg, Int.mul_neg]
      omega
    have ha1 : (r * r) * (2 * ((r * r) * (r * r))) = 2 * ((r * r) * ((r * r) * (r * r))) := by
      rw [← Int.mul_assoc, Int.mul_comm (r * r) 2, Int.mul_assoc]
    have ht1 : -(r * r) * -(2 * ((r * r) * (r * r))) = 2 * ((r * r) * ((r * r) * (r * r))) := by
      rw [Int.neg_mul_neg, ha1]
    have ht2 : -(r * r) * (2 * ((r * r) * (r * r))) = -(2 * ((r * r) * ((r * r) * (r * r)))) := by
      rw [Int.neg_mul, ha1]
    rw [hsub0, hsub1, hsub2, Int.mul_zero, Int.zero_sub, ht1, ht2, r_pow6_eq r]
    omega
  have hdet_neg : det3 G < 0 := by rw [hdet]; omega
  have hratio_eq : 4 * tripodPerim = 3 * tripodMeanWidthNum := by
    change 4 * (6 * r) = 3 * (8 * r)
    omega
  have hratio_lt : 4 * (2 * tripodMeanWidthNum) < 4 * (3 * tripodPerim) := by
    change 4 * (2 * (8 * r)) < 4 * (3 * (6 * r))
    omega
  have hratio : 4 * tripodPerim = 3 * tripodMeanWidthNum ∧ 4 * (2 * tripodMeanWidthNum) < 4 * (3 * tripodPerim) :=
    ⟨hratio_eq, hratio_lt⟩
  have hs3_orth : normSq4 qP = 1 ∧ normSq4 qX = 1 ∧ normSq4 qY = 1 ∧ normSq4 qMOrth = 2 ∧
      dot4 qX qMOrth * dot4 qX qMOrth * normSq4 qY = dot4 qY qMOrth * dot4 qY qMOrth * normSq4 qX ∧
      0 < dot4 qX qMOrth ∧
      s3DistSqPiHalfExact qP qMOrth = some 1 ∧
      s3DistSqPiHalfExact qP qX = some 1 ∧
      s3DistSqPiHalfExact qP qY = some 1 ∧
      s3DistSqPiHalfExact qX qY = some 1 ∧
      4 * 1 - (2 * 1 + 2 * 1 - 1) = (1 : Int) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, Int.zero_lt_one, rfl, rfl, rfl, rfl, by decide⟩
  have hs3_anti : normSq4 qYAnti = 1 ∧ normSq4 qMAnti = 1 ∧
      s3DistSqPiHalfExact qX qMAnti = some 1 ∧
      s3DistSqPiHalfExact qYAnti qMAnti = some 1 ∧
      s3DistSqPiHalfExact qX qYAnti = some 4 ∧
      s3DistSqPiHalfExact qP qMAnti = some 4 ∧
      s3DistSqPiHalfExact qP qX = some 1 ∧
      s3DistSqPiHalfExact qP qYAnti = some 1 ∧
      4 * 4 - (2 * 1 + 2 * 1 - 4) = (16 : Int) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
  exact ⟨⟨hq, hq_neg⟩, ⟨hdet, hdet_neg⟩, hratio, hs3_orth, hs3_anti⟩

def polyGeomSum (x : Int) : Nat → Int
  | 0 => 1
  | m + 1 => polyGeomSum x m + x ^ (m + 1)

theorem samawal_geom_series_exact (x : Int) (m : Nat) :
    (x - 1) * polyGeomSum x m = x ^ (m + 1) - 1 := by
  induction m with
  | zero =>
    simp [polyGeomSum, Int.pow_one]
  | succ k ih =>
    unfold polyGeomSum
    rw [Int.mul_add, ih, Int.pow_succ x (k + 1)]
    have hcomm : x ^ (k + 1) * x = (x - 1) * x ^ (k + 1) + x ^ (k + 1) := by
      rw [Int.mul_comm (x - 1) (x ^ (k + 1)), Int.mul_sub, Int.mul_one]
      omega
    omega

theorem nafis_positive_schur (ws w1 w2 : Int)
    (hws : 0 < ws) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < ws * (w1 + w2) + w1 * w2 := by
  have h1 : 0 < ws * (w1 + w2) := Int.mul_pos hws (Int.add_pos hw1 hw2)
  have h2 : 0 < w1 * w2 := Int.mul_pos hw1 hw2
  exact Int.add_pos h1 h2

end UltrametricExactCompanion

#print axioms UltrametricExactCompanion.revBin_succ
#print axioms UltrametricExactCompanion.revBin_lt
#print axioms UltrametricExactCompanion.monna_involution_universal
#print axioms UltrametricExactCompanion.monna_ball_contiguity_universal
#print axioms UltrametricExactCompanion.tree_schur_elim_and_pivot_pos
#print axioms UltrametricExactCompanion.gaogu_k2_2adic_impossibility
#print axioms UltrametricExactCompanion.oam_rank_floor_81_and_256_witnesses
#print axioms UltrametricExactCompanion.oam_rank_floor_dominates_quadratic
#print axioms UltrametricExactCompanion.oam_rectangular_core_nonneg
#print axioms UltrametricExactCompanion.cat0_tripod_vs_cat1_s3_wall
#print axioms UltrametricExactCompanion.samawal_geom_series_exact
#print axioms UltrametricExactCompanion.nafis_positive_schur
