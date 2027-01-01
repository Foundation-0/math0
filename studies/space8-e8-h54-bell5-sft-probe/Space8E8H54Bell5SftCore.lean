/-
Space8E8H54Bell5SftCore.lean
Pure-`Init` Lean 4.37.1 formalization (0 Mathlib, 0 `Std`, 0 `sorry`, 0 `native_decide`,
0 `set_option` overrides) across three exact algebraic & combinatorial pillars:
  - Section 0: Pure-`Init` structural quantifiers, Farkas chromatic bound, GCD/binomial, `sqrt 5`
  - Pillar 1 (`U-1`): 3-way Hadwiger-Nelson x `E_8` (`space8` 37/3 Farkas `chi = 13`,
      `sphere3D` 138-node `Ref3` `chi = 5`, `G449` universal `49x` `/7` scaling + `F_43`
      completeness across all `100,576` pairs + geometric `0` `K_4`)
  - Pillar 2 (`U-2`): `H_54` Bunkbed Bell-5 `52`-state edge-by-edge transfer operator
      (universal `(num + q)^130` mass conservation, kernel-checked exact `p = 1/2` gap
      `-44048346544912417043202761606423595644343`, `52x52` kernel `Q` `691` stay vs `329` cross,
      narrow `< 5.5%` violation window `(0.495, 0.550)`) + universal `LonelyRunner` `k = 7, v_i <= 10`
  - Pillar 3 (`U-3`): Diophantine probe law `(y+1)^k - y^k = 2^(k-1)` (`k = 2` unique `1/2`,
      `k = 3` irrationality & golden bracket, `k = 4` `d`-cancellation mod-`5` `5 -> 1` drop &
      `5`-adic descent & cubic real collision bracket, universal RRT divisibility + universal
      infinite-domain `k = 3..40` rational non-collision theorem + universal IVT endpoints)
-/

namespace Space8E8H54Bell5Sft

-- =============================================================================
-- SECTION 0: PURE-`Init` CORE HELPERS, FARKAS CHROMATIC ENGINE, & NUMBER THEORY
-- =============================================================================

/-- Pure structural linear range quantifier (reduces cleanly inside kernel `decide`). -/
def allRangeLin (start : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, P => P start && allRangeLin (start + 1) n P

/-- Two-level structural block quantifier (blocks of 32; max recursion depth <= n/32 + 32). -/
def allRangeBlocks (base : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | b + 1, P => allRangeLin base 32 P && allRangeBlocks (base + 32) b P

def allRange (n : Nat) (P : Nat → Bool) : Bool :=
  allRangeBlocks 0 (n / 32) P && allRangeLin ((n / 32) * 32) (n % 32) P

private theorem allRangeLin_sound (start n : Nat) (P : Nat → Bool) :
    allRangeLin start n P = true → ∀ i, start ≤ i → i < start + n → P i = true := by
  induction n generalizing start with
  | zero => intro _ i hlo hhi; omega
  | succ m ih =>
    intro h i hlo hhi
    simp only [allRangeLin, Bool.and_eq_true] at h
    by_cases heq : i = start
    · subst heq; exact h.1
    · exact ih (start + 1) h.2 i (by omega) (by omega)

private theorem allRangeBlocks_sound (base b : Nat) (P : Nat → Bool) :
    allRangeBlocks base b P = true → ∀ i, base ≤ i → i < base + b * 32 → P i = true := by
  induction b generalizing base with
  | zero => intro _ i hlo hhi; omega
  | succ m ih =>
    intro h i hlo hhi
    simp only [allRangeBlocks, Bool.and_eq_true] at h
    by_cases hlt : i < base + 32
    · exact allRangeLin_sound base 32 P h.1 i hlo hlt
    · exact ih (base + 32) h.2 i (by omega) (by omega)

theorem allRange_sound {n : Nat} {P : Nat → Bool}
    (h : allRange n P = true) : ∀ i, i < n → P i = true := by
  unfold allRange at h
  simp only [Bool.and_eq_true] at h
  intro i hi
  by_cases hlt : i < (n / 32) * 32
  · exact allRangeBlocks_sound 0 (n / 32) P h.1 i (Nat.zero_le i) (by omega)
  · exact allRangeLin_sound ((n / 32) * 32) (n % 32) P h.2 i (by omega) (by omega)

private theorem allRangeLin_complete (start n : Nat) (P : Nat → Bool) :
    (∀ i, start ≤ i → i < start + n → P i = true) → allRangeLin start n P = true := by
  induction n generalizing start with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    simp only [allRangeLin, Bool.and_eq_true]
    exact ⟨h start (Nat.le_refl start) (by omega), ih (start + 1) (fun i hlo hhi => h i (by omega) (by omega))⟩

private theorem allRangeBlocks_complete (base b : Nat) (P : Nat → Bool) :
    (∀ i, base ≤ i → i < base + b * 32 → P i = true) → allRangeBlocks base b P = true := by
  induction b generalizing base with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    simp only [allRangeBlocks, Bool.and_eq_true]
    exact ⟨allRangeLin_complete base 32 P (fun i hlo hhi => h i hlo (by omega)),
           ih (base + 32) (fun i hlo hhi => h i (by omega) (by omega))⟩

theorem allRange_complete {n : Nat} {P : Nat → Bool}
    (h : ∀ i, i < n → P i = true) : allRange n P = true := by
  unfold allRange
  simp only [Bool.and_eq_true]
  exact ⟨allRangeBlocks_complete 0 (n / 32) P (fun i _ hhi => h i (by omega)),
         allRangeLin_complete ((n / 32) * 32) (n % 32) P (fun i _ hhi => h i (by omega))⟩

/-- Pure-`Init` strong induction on `Nat` (zero external dependencies). -/
theorem nat_strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have hall : ∀ k, ∀ m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k' ih =>
      intro m hm
      by_cases hlt : m < k'
      · exact ih m hlt
      · have heq : m = k' := by omega
        subst heq
        exact step m ih
  intro n
  exact hall (n + 1) n (by omega)

def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => sumRange m f + f m

private theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih, Nat.add_zero]

theorem sumRange_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumRange_le_const (k : Nat) (f : Nat → Nat) (M : Nat)
    (h : ∀ j, j < k → f j ≤ M) : sumRange k f ≤ k * M := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h m (by omega)
    have hmul : (m + 1) * M = m * M + M := (Nat.add_mul m 1 M).trans (by simp)
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_indicator (k c w : Nat) (hc : c < k) :
    sumRange k (fun j => if c == j then w else 0) = w := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases hcm : c = m
    · subst hcm
      have hz : sumRange c (fun j => if c == j then w else 0) = 0 := by
        rw [sumRange_congr c (fun j => if c == j then w else 0) (fun _ => 0) (by
          intro j hj
          have hne : (c == j) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte])]
        exact sumRange_zero c
      rw [hz]
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]
    · have hne : (c == m) = false := beq_false_of_ne hcm
      rw [ih (by omega)]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

theorem sumRange_partition_by_color (n k : Nat) (c w : Nat → Nat)
    (hc : ∀ v, v < n → c v < k) :
    sumRange n w = sumRange k (fun j => sumRange n (fun v => if c v == j then w v else 0)) := by
  induction n with
  | zero =>
    simpa [sumRange] using (sumRange_zero k).symm
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun v hv => hc v (by omega)), sumRange_add, sumRange_indicator k (c m) (w m) (hc m (by omega))]

/-- Universal fractional-chromatic (Farkas) lower bound for any graph coloring. -/
theorem fractional_chromatic_lower_bound (n k W : Nat) (c w : Nat → Nat)
    (hc : ∀ v, v < n → c v < k)
    (hclass : ∀ j, j < k → sumRange n (fun v => if c v == j then w v else 0) ≤ W) :
    sumRange n w ≤ k * W := by
  rw [sumRange_partition_by_color n k c w hc]
  exact sumRange_le_const k (fun j => sumRange n (fun v => if c v == j then w v else 0)) W hclass

/-- Pure-`Init` Euclid's lemma from `Nat.dvd_gcd_mul_iff_dvd_mul`. -/
theorem nat_gcd_coprime_dvd_mul_left {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  have h1 := (Nat.dvd_gcd_mul_iff_dvd_mul (k := a) (n := b) (m := c)).mpr hdvd
  rw [hcop, Nat.one_mul] at h1
  exact h1

theorem nat_coprime_pow_right {a b : Nat} (hcop : Nat.gcd a b = 1) (m : Nat) :
    Nat.gcd a (b ^ m) = 1 :=
  Nat.gcd_pow_right_of_gcd_eq_one hcop

/-- Exact binomial expansion modulo `d^2` for all `k, n, d : Nat`. -/
theorem binomial_mod_d_sq (k n d : Nat) :
    ∃ q, (n + d) ^ (k + 1) = n ^ (k + 1) + (k + 1) * n ^ k * d + d * d * q := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨(m + 1) * n ^ m + q * (n + d), ?_⟩
    calc (n + d) ^ (m + 1 + 1)
        = (n + d) ^ (m + 1) * (n + d) := by rw [Nat.pow_succ]
      _ = (n ^ (m + 1) + (m + 1) * n ^ m * d + d * d * q) * (n + d) := by rw [hq]
      _ = n ^ (m + 1) * n + ((m + 1) * n ^ m * n + n ^ (m + 1)) * d +
            d * d * ((m + 1) * n ^ m + q * (n + d)) := by grind
      _ = n ^ (m + 2) + (m + 2) * n ^ (m + 1) * d +
            d * d * ((m + 1) * n ^ m + q * (n + d)) := by
            have hp : n ^ (m + 1) = n ^ m * n := Nat.pow_succ n m
            have hp2 : n ^ (m + 2) = n ^ (m + 1) * n := Nat.pow_succ n (m + 1)
            grind

/-- Exact binomial expansion modulo `n` for all `k, n, d : Nat`. -/
theorem binomial_mod_n (k n d : Nat) :
    ∃ q, (n + d) ^ k = d ^ k + n * q := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨d ^ m + q * (n + d), ?_⟩
    calc (n + d) ^ (m + 1)
        = (n + d) ^ m * (n + d) := by rw [Nat.pow_succ]
      _ = (d ^ m + n * q) * (n + d) := by rw [hq]
      _ = d ^ m * d + n * (d ^ m + q * (n + d)) := by grind
      _ = d ^ (m + 1) + n * (d ^ m + q * (n + d)) := by rw [Nat.pow_succ]

private theorem sq_mod5_zero : ∀ r, r < 5 → (r * r) % 5 = 0 → r = 0 := by
  have hall : allRange 5 (fun r => ((r * r) % 5 != 0) || (r == 0)) = true := by decide
  intro r hr hsq
  have h := allRange_sound hall r hr
  simp [hsq] at h
  exact h

/-- Universal irrationality of `sqrt 5` by strong descent on `a`. -/
theorem five_not_square_nat (a : Nat) : ∀ b, 0 < b → a * a ≠ 5 * (b * b) := by
  refine nat_strong_ind (P := fun x => ∀ b, 0 < b → x * x ≠ 5 * (b * b)) ?_ a
  intro x ih b hb heq
  have hmod : (x % 5) * (x % 5) % 5 = 0 := by
    have h1 : (x * x) % 5 = (5 * (b * b)) % 5 := congrArg (· % 5) heq
    rw [Nat.mul_mod_right, Nat.mul_mod] at h1
    exact h1
  have hx5 : x % 5 = 0 := sq_mod5_zero (x % 5) (Nat.mod_lt x (by decide)) hmod
  have hx_eq : x = 5 * (x / 5) := by omega
  have hbb : b * b = 5 * ((x / 5) * (x / 5)) := by
    have h2 : (5 * (x / 5)) * (5 * (x / 5)) = 5 * (b * b) := by rw [← hx_eq]; exact heq
    grind
  have hmodb : (b % 5) * (b % 5) % 5 = 0 := by
    have h1 : (b * b) % 5 = (5 * ((x / 5) * (x / 5))) % 5 := congrArg (· % 5) hbb
    rw [Nat.mul_mod_right, Nat.mul_mod] at h1
    exact h1
  have hb5 : b % 5 = 0 := sq_mod5_zero (b % 5) (Nat.mod_lt b (by decide)) hmodb
  have hb_eq : b = 5 * (b / 5) := by omega
  have hrec : (x / 5) * (x / 5) = 5 * ((b / 5) * (b / 5)) := by
    have h3 : (5 * (b / 5)) * (5 * (b / 5)) = 5 * ((x / 5) * (x / 5)) := by rw [← hb_eq]; exact hbb
    grind
  have hx_pos : 0 < x := by
    by_cases hx0 : x = 0
    · subst hx0
      have hbz : b * b = 0 := by omega
      have hb0 : b = 0 := by rcases Nat.mul_eq_zero.mp hbz with h | h <;> exact h
      omega
    · omega
  exact ih (x / 5) (by omega) (b / 5) (by omega) hrec

-- =============================================================================
-- PILLAR 1 (U-1): 3-WAY HADWIGER-NELSON x E_8 (space8, sphere3D, G449)
-- =============================================================================

-- -----------------------------------------------------------------------------
-- 1A. space8 (26v, 226e in (1/2)Z^8) x GU-2 E_8 Lattice & 37/3 Farkas Proof
-- -----------------------------------------------------------------------------

structure Vec8 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
deriving DecidableEq

def normSq8 (v : Vec8) : Int :=
  v.x0 * v.x0 + v.x1 * v.x1 + v.x2 * v.x2 + v.x3 * v.x3 +
  v.x4 * v.x4 + v.x5 * v.x5 + v.x6 * v.x6 + v.x7 * v.x7

def dot8 (u v : Vec8) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 +
  u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7

def sub8 (u v : Vec8) : Vec8 :=
  ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3,
   u.x4 - v.x4, u.x5 - v.x5, u.x6 - v.x6, u.x7 - v.x7⟩

/-- Walsh-Hadamard matrix `W_8` (`W_8[i][j] = (-1)^popcount(i & j)`). -/
def applyW8 (v : Vec8) : Vec8 :=
  ⟨ v.x0 + v.x1 + v.x2 + v.x3 + v.x4 + v.x5 + v.x6 + v.x7,
    v.x0 - v.x1 + v.x2 - v.x3 + v.x4 - v.x5 + v.x6 - v.x7,
    v.x0 + v.x1 - v.x2 - v.x3 + v.x4 + v.x5 - v.x6 - v.x7,
    v.x0 - v.x1 - v.x2 + v.x3 + v.x4 - v.x5 - v.x6 + v.x7,
    v.x0 + v.x1 + v.x2 + v.x3 - v.x4 - v.x5 - v.x6 - v.x7,
    v.x0 - v.x1 + v.x2 - v.x3 - v.x4 + v.x5 - v.x6 + v.x7,
    v.x0 + v.x1 - v.x2 - v.x3 - v.x4 - v.x5 + v.x6 + v.x7,
    v.x0 - v.x1 - v.x2 + v.x3 - v.x4 + v.x5 + v.x6 - v.x7 ⟩

/-- Universal orthogonal scaling law: `||W_8 x||^2 = 8 * ||x||^2` for all `x ∈ Z^8`. -/
theorem space8_W8_isometry_universal (v : Vec8) :
    normSq8 (applyW8 v) = 8 * normSq8 v := by
  unfold normSq8 applyW8
  grind

def vec8AllEven (v : Vec8) : Bool :=
  (v.x0 % 2 == 0) && (v.x1 % 2 == 0) && (v.x2 % 2 == 0) && (v.x3 % 2 == 0) &&
  (v.x4 % 2 == 0) && (v.x5 % 2 == 0) && (v.x6 % 2 == 0) && (v.x7 % 2 == 0)

def vec8AllOdd (v : Vec8) : Bool :=
  (v.x0 % 2 != 0) && (v.x1 % 2 != 0) && (v.x2 % 2 != 0) && (v.x3 % 2 != 0) &&
  (v.x4 % 2 != 0) && (v.x5 % 2 != 0) && (v.x6 % 2 != 0) && (v.x7 % 2 != 0)

def div2Vec8 (v : Vec8) : Vec8 :=
  ⟨v.x0 / 2, v.x1 / 2, v.x2 / 2, v.x3 / 2, v.x4 / 2, v.x5 / 2, v.x6 / 2, v.x7 / 2⟩

def vec8NonzeroCount (v : Vec8) : Nat :=
  (if v.x0 != 0 then 1 else 0) + (if v.x1 != 0 then 1 else 0) +
  (if v.x2 != 0 then 1 else 0) + (if v.x3 != 0 then 1 else 0) +
  (if v.x4 != 0 then 1 else 0) + (if v.x5 != 0 then 1 else 0) +
  (if v.x6 != 0 then 1 else 0) + (if v.x7 != 0 then 1 else 0)

/-- The 26 scaled vertices `2 * v_i ∈ Z^8` of Glazer's `space8` unit-distance graph. -/
def space8Pts : Array Vec8 := #[
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨-1, -1, 0, 0, 0, 0, -1, -1⟩,
  ⟨-1, 0, -1, 0, 0, -1, 0, -1⟩,
  ⟨0, -1, -1, 0, -1, 0, 0, -1⟩,
  ⟨0, -1, -1, 0, 1, 0, 0, -1⟩,
  ⟨-1, 0, -1, 0, 0, 1, 0, -1⟩,
  ⟨0, 0, -1, -1, 0, 0, 1, -1⟩,
  ⟨-1, -1, 0, 0, 0, 0, 1, -1⟩,
  ⟨-1, 0, -1, 0, -1, 0, -1, 0⟩,
  ⟨0, -1, -1, 0, 0, 1, -1, 0⟩,
  ⟨-1, -1, 0, 0, -1, -1, 0, 0⟩,
  ⟨-1, -1, -1, -1, 0, 0, 0, 0⟩,
  ⟨0, 0, -2, 0, 0, 0, 0, 0⟩,
  ⟨0, -2, 0, 0, 0, 0, 0, 0⟩,
  ⟨-2, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨-1, -1, -1, 1, 0, 0, 0, 0⟩,
  ⟨-1, -1, 0, 0, -1, 1, 0, 0⟩,
  ⟨-1, -1, 0, 0, 1, 1, 0, 0⟩,
  ⟨0, -1, -1, 0, 0, -1, 1, 0⟩,
  ⟨-1, 0, -1, 0, -1, 0, 1, 0⟩,
  ⟨-1, 0, -1, 0, 1, 0, 1, 0⟩,
  ⟨-1, 0, 0, -1, 0, 1, 1, 0⟩,
  ⟨0, -1, -1, 0, 0, 1, 1, 0⟩,
  ⟨0, -1, -1, 0, -1, 0, 0, 1⟩,
  ⟨-1, 0, -1, 0, 0, 1, 0, 1⟩,
  ⟨-1, -1, 0, 0, 0, 0, 1, 1⟩
]

def zeroVec8 : Vec8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def space8Vec (i : Nat) : Vec8 := space8Pts.getD i zeroVec8

/-- Exact unit-distance relation in `(1/2)Z^8`: `||2 v_i - 2 v_j||^2 = 4`. -/
def space8Edge (i j : Nat) : Bool :=
  normSq8 (sub8 (space8Vec i) (space8Vec j)) == 4

def space8EdgeCount : Nat :=
  sumRange 26 (fun i => sumRange 26 (fun j => if i < j && space8Edge i j then 1 else 0))

def space8NonOriginInD8Plus (i : Nat) : Bool :=
  let w := applyW8 (space8Vec i)
  let w2 := div2Vec8 w
  vec8AllEven w && (normSq8 w2 == 8) && (vec8AllEven w2 || vec8AllOdd w2)

theorem space8_vertex_count_and_distinct :
    space8Pts.size = 26 ∧ space8Vec 0 = zeroVec8 ∧
    allRange 26 (fun i => allRange 26 (fun j => !(i < j) || (space8Vec i != space8Vec j))) = true := by
  decide

theorem space8_all_nonorigin_norm_sq_four :
    allRange 25 (fun k => normSq8 (space8Vec (k + 1)) == 4) = true ∧
    sumRange 25 (fun k => if vec8NonzeroCount (space8Vec (k + 1)) == 4 then 1 else 0) = 22 ∧
    sumRange 25 (fun k => if vec8NonzeroCount (space8Vec (k + 1)) == 1 then 1 else 0) = 3 := by
  decide

theorem space8_unit_edges_exact_226 :
    space8EdgeCount = 226 ∧
    sumRange 25 (fun k => if space8Edge 0 (k + 1) then 1 else 0) = 25 ∧
    sumRange 25 (fun a => sumRange 25 (fun b => if a < b && space8Edge (a + 1) (b + 1) then 1 else 0)) = 201 := by
  decide

theorem space8_W8_half_in_D8_plus_all25 :
    allRange 25 (fun k => space8NonOriginInD8Plus (k + 1)) = true := by
  decide

theorem space8_acute_root_dot_census :
    sumRange 25 (fun a => sumRange 25 (fun b => if a < b then 1 else 0)) = 300 ∧
    sumRange 25 (fun a => sumRange 25 (fun b =>
      if a < b && dot8 (space8Vec (a + 1)) (space8Vec (b + 1)) == 0 then 1 else 0)) = 99 ∧
    sumRange 25 (fun a => sumRange 25 (fun b =>
      if a < b && dot8 (space8Vec (a + 1)) (space8Vec (b + 1)) == 2 then 1 else 0)) = 201 ∧
    allRange 25 (fun a => allRange 25 (fun b =>
      !(a < b) ||
      (dot8 (space8Vec (a + 1)) (space8Vec (b + 1)) == 0) ||
      (dot8 (space8Vec (a + 1)) (space8Vec (b + 1)) == 2))) = true := by
  decide

theorem space8_universal_apexes_0_and_11 :
    (∀ v, v < 26 → v ≠ 0 → space8Edge 0 v = true) ∧
    (∀ v, v < 26 → v ≠ 11 → space8Edge 11 v = true) := by
  have h0 : allRange 26 (fun v => (v == 0) || space8Edge 0 v) = true := by decide
  have h11 : allRange 26 (fun v => (v == 11) || space8Edge 11 v) = true := by decide
  refine ⟨?_, ?_⟩
  · intro v hv hne
    have h := allRange_sound h0 v hv
    have hb : (v == 0) = false := beq_false_of_ne hne
    simp only [hb, Bool.false_or] at h
    exact h
  · intro v hv hne
    have h := allRange_sound h11 v hv
    have hb : (v == 11) = false := beq_false_of_ne hne
    simp only [hb, Bool.false_or] at h
    exact h

def space8C7 : List Nat := [3, 5, 7, 15, 16, 19, 22]
def space8R17 : List Nat := [1, 2, 4, 6, 8, 9, 10, 12, 13, 14, 17, 18, 20, 21, 23, 24, 25]
def space8Clique9 : List Nat := [0, 11, 3, 5, 7, 15, 16, 19, 22]
def space8Indep3 : List Nat := [1, 6, 23]

def isSpace8C7 (v : Nat) : Bool := space8C7.contains v
def isSpace8R17 (v : Nat) : Bool := space8R17.contains v

def space8Weight (v : Nat) : Nat :=
  if v == 0 || v == 11 then 3
  else if isSpace8C7 v then 2
  else if isSpace8R17 v then 1
  else 0

theorem space8_clique9_witness :
    space8Clique9.length = 9 ∧
    space8Clique9.all (fun u => space8Clique9.all (fun v => (u == v) || space8Edge u v)) = true := by
  decide

theorem space8_no_C7_triple_indep :
    space8C7.all (fun u =>
      space8R17.all (fun a =>
        space8R17.all (fun b =>
          !(a < b) || space8Edge u a || space8Edge u b || space8Edge a b))) = true := by
  decide

theorem space8_no_R17_quad_indep :
    space8R17.all (fun a =>
      space8R17.all (fun b =>
        !(a < b) || space8Edge a b ||
        space8R17.all (fun c =>
          !(b < c) || space8Edge a c || space8Edge b c ||
          space8R17.all (fun d =>
            !(c < d) || space8Edge a d || space8Edge b d || space8Edge c d)))) = true := by
  decide

/-- Proper `k`-coloring predicate on `space8`. -/
def ProperSpace8Coloring (k : Nat) (c : Nat → Nat) : Prop :=
  (∀ v, v < 26 → c v < k) ∧
  (∀ u v, u < 26 → v < 26 → space8Edge u v = true → c u ≠ c v)

private theorem list_all_mem {α : Type} {l : List α} {p : α → Bool}
    (h : l.all p = true) : ∀ x, x ∈ l → p x = true :=
  List.all_eq_true.mp h

private theorem mem_of_contains_true {l : List Nat} {x : Nat} (h : l.contains x = true) : x ∈ l :=
  List.contains_iff_mem.mp h

private theorem space8C7_clique :
    ∀ u v, u ∈ space8C7 → v ∈ space8C7 → u ≠ v → space8Edge u v = true := by
  have hc : space8C7.all (fun u => space8C7.all (fun v => (u == v) || space8Edge u v)) = true := by decide
  intro u v hu hv hne
  have h1 := list_all_mem (list_all_mem hc u hu) v hv
  have hb : (u == v) = false := beq_false_of_ne hne
  simp only [hb, Bool.false_or] at h1
  exact h1

/-- Count of vertices in `[0, n)` satisfying predicate `p`. -/
def countRange (n : Nat) (p : Nat → Bool) : Nat :=
  sumRange n (fun v => if p v then 1 else 0)

private theorem countRange_zero_of_all_false (n : Nat) (p : Nat → Bool)
    (h : ∀ v, v < n → p v = false) : countRange n p = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold countRange
    simp only [sumRange, h m (by omega), Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih (fun v hv => h v (by omega))

private theorem countRange_le_one_of_unique (n : Nat) (p : Nat → Bool)
    (hu : ∀ x y, x < n → y < n → p x = true → p y = true → x = y) :
    countRange n p ≤ 1 := by
  induction n with
  | zero => simp [countRange, sumRange]
  | succ m ih =>
    unfold countRange
    simp only [sumRange]
    by_cases hpm : p m = true
    · have hz : countRange m p = 0 := countRange_zero_of_all_false m p (fun v hv => by
        cases h : p v
        · rfl
        · have heq := hu v m (by omega) (by omega) h hpm
          omega)
      change countRange m p + (if p m = true then 1 else 0) ≤ 1
      rw [hz, hpm]
      decide
    · have hpf : p m = false := by cases h : p m <;> simp_all
      have hih := ih (fun x y hx hy => hu x y (by omega) (by omega))
      change countRange m p + (if p m = true then 1 else 0) ≤ 1
      rw [hpf]
      simpa using hih

private theorem countRange_exists_of_ge_one (n : Nat) (p : Nat → Bool)
    (h : 1 ≤ countRange n p) : ∃ x, x < n ∧ p x = true := by
  induction n with
  | zero => simp [countRange, sumRange] at h
  | succ m ih =>
    have h' : 1 ≤ countRange m p + (if p m = true then 1 else 0) := h
    by_cases hpm : p m = true
    · exact ⟨m, by omega, hpm⟩
    · have hpf : p m = false := by cases hp : p m <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h'
      rcases ih h' with ⟨x, hx, hpx⟩
      exact ⟨x, by omega, hpx⟩

private theorem countRange_exists_pair_of_ge_two (n : Nat) (p : Nat → Bool)
    (h : 2 ≤ countRange n p) : ∃ a b, a < b ∧ b < n ∧ p a = true ∧ p b = true := by
  induction n with
  | zero => simp [countRange, sumRange] at h
  | succ m ih =>
    have h' : 2 ≤ countRange m p + (if p m = true then 1 else 0) := h
    by_cases hpm : p m = true
    · simp only [hpm, ↓reduceIte] at h'
      rcases countRange_exists_of_ge_one m p (by omega) with ⟨a, ha, hpa⟩
      exact ⟨a, m, ha, by omega, hpa, hpm⟩
    · have hpf : p m = false := by cases hp : p m <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h'
      rcases ih h' with ⟨a, b, hab, hb, hpa, hpb⟩
      exact ⟨a, b, hab, by omega, hpa, hpb⟩

private theorem countRange_exists_triple_of_ge_three (n : Nat) (p : Nat → Bool)
    (h : 3 ≤ countRange n p) :
    ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p a = true ∧ p b = true ∧ p c = true := by
  induction n with
  | zero => simp [countRange, sumRange] at h
  | succ m ih =>
    have h' : 3 ≤ countRange m p + (if p m = true then 1 else 0) := h
    by_cases hpm : p m = true
    · simp only [hpm, ↓reduceIte] at h'
      rcases countRange_exists_pair_of_ge_two m p (by omega) with ⟨a, b, hab, hb, hpa, hpb⟩
      exact ⟨a, b, m, hab, hb, by omega, hpa, hpb, hpm⟩
    · have hpf : p m = false := by cases hp : p m <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h'
      rcases ih h' with ⟨a, b, c, hab, hbc, hc, hpa, hpb, hpc⟩
      exact ⟨a, b, c, hab, hbc, by omega, hpa, hpb, hpc⟩

private theorem countRange_exists_quad_of_ge_four (n : Nat) (p : Nat → Bool)
    (h : 4 ≤ countRange n p) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧
      p a = true ∧ p b = true ∧ p c = true ∧ p d = true := by
  induction n with
  | zero => simp [countRange, sumRange] at h
  | succ m ih =>
    have h' : 4 ≤ countRange m p + (if p m = true then 1 else 0) := h
    by_cases hpm : p m = true
    · simp only [hpm, ↓reduceIte] at h'
      rcases countRange_exists_triple_of_ge_three m p (by omega) with ⟨a, b, c, hab, hbc, hc, hpa, hpb, hpc⟩
      exact ⟨a, b, c, m, hab, hbc, hc, by omega, hpa, hpb, hpc, hpm⟩
    · have hpf : p m = false := by cases hp : p m <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h'
      rcases ih h' with ⟨a, b, c, d, hab, hbc, hcd, hd, hpa, hpb, hpc, hpd⟩
      exact ⟨a, b, c, d, hab, hbc, hcd, by omega, hpa, hpb, hpc, hpd⟩

private theorem space8_indep_C7_R17_bounds (S : Nat → Bool)
    (hInd : ∀ u v, u < 26 → v < 26 → S u = true → S v = true → space8Edge u v = false) :
    countRange 26 (fun v => isSpace8C7 v && S v) ≤ 1 ∧
    (1 ≤ countRange 26 (fun v => isSpace8C7 v && S v) → countRange 26 (fun v => isSpace8R17 v && S v) ≤ 1) ∧
    countRange 26 (fun v => isSpace8R17 v && S v) ≤ 3 := by
  have hC7_le1 : countRange 26 (fun v => isSpace8C7 v && S v) ≤ 1 := by
    apply countRange_le_one_of_unique
    intro x y hx hy hpx hpy
    simp only [Bool.and_eq_true] at hpx hpy
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have he := space8C7_clique x y (mem_of_contains_true hpx.1) (mem_of_contains_true hpy.1) hxy
      have hf := hInd x y hx hy hpx.2 hpy.2
      rw [he] at hf; cases hf
  have hC1_R1 : 1 ≤ countRange 26 (fun v => isSpace8C7 v && S v) →
      countRange 26 (fun v => isSpace8R17 v && S v) ≤ 1 := by
    intro hC1
    rcases countRange_exists_of_ge_one 26 (fun v => isSpace8C7 v && S v) hC1 with ⟨u, hu26, hpu⟩
    simp only [Bool.and_eq_true] at hpu
    by_cases hle : countRange 26 (fun v => isSpace8R17 v && S v) ≤ 1
    · exact hle
    · exfalso
      rcases countRange_exists_pair_of_ge_two 26 (fun v => isSpace8R17 v && S v) (by omega) with ⟨a, b, hab, hb26, hpa, hpb⟩
      simp only [Bool.and_eq_true] at hpa hpb
      have htr := list_all_mem (list_all_mem (list_all_mem space8_no_C7_triple_indep u
        (mem_of_contains_true hpu.1)) a (mem_of_contains_true hpa.1)) b (mem_of_contains_true hpb.1)
      have hltb : (!(a < b)) = false := by simp [hab]
      have hea := hInd u a hu26 (by omega) hpu.2 hpa.2
      have heb := hInd u b hu26 hb26 hpu.2 hpb.2
      have hab_e := hInd a b (by omega) hb26 hpa.2 hpb.2
      simp [hltb, hea, heb, hab_e] at htr
  have hR_le3 : countRange 26 (fun v => isSpace8R17 v && S v) ≤ 3 := by
    by_cases hle : countRange 26 (fun v => isSpace8R17 v && S v) ≤ 3
    · exact hle
    · exfalso
      rcases countRange_exists_quad_of_ge_four 26 (fun v => isSpace8R17 v && S v) (by omega) with ⟨a, b, c, d, hab, hbc, hcd, hd26, hpa, hpb, hpc, hpd⟩
      simp only [Bool.and_eq_true] at hpa hpb hpc hpd
      have q1 := list_all_mem space8_no_R17_quad_indep a (mem_of_contains_true hpa.1)
      have q2 := list_all_mem q1 b (mem_of_contains_true hpb.1)
      have h1 : (!(a < b)) = false := by simp [hab]
      have eab := hInd a b (by omega) (by omega) hpa.2 hpb.2
      simp only [h1, eab, Bool.false_or] at q2
      have q3 := list_all_mem q2 c (mem_of_contains_true hpc.1)
      have h2 : (!(b < c)) = false := by simp [hbc]
      have eac := hInd a c (by omega) (by omega) hpa.2 hpc.2
      have ebc := hInd b c (by omega) (by omega) hpb.2 hpc.2
      simp only [h2, eac, ebc, Bool.false_or] at q3
      have q4 := list_all_mem q3 d (mem_of_contains_true hpd.1)
      have h3 : (!(c < d)) = false := by simp [hcd]
      have ead := hInd a d (by omega) hd26 hpa.2 hpd.2
      have ebd := hInd b d (by omega) hd26 hpb.2 hpd.2
      have ecd := hInd c d (by omega) hd26 hpc.2 hpd.2
      simp only [h3, ead, ebd, ecd, Bool.false_or] at q4
      cases q4
  exact ⟨hC7_le1, hC1_R1, hR_le3⟩

/-- Independent-set witness `[1, 6, 23]` AND universal bound `alpha(space8) <= 3` on any independent predicate. -/
theorem space8_indep3_witness_and_alpha_eq_3 :
    (space8Indep3.length = 3 ∧
     space8Indep3.all (fun u => space8Indep3.all (fun v => !space8Edge u v)) = true) ∧
    (∀ S : Nat → Bool,
      (∀ u v, u < 26 → v < 26 → S u = true → S v = true → space8Edge u v = false) →
      countRange 26 S ≤ 3) := by
  refine ⟨by decide, ?_⟩
  intro S hInd
  have hdisj : allRange 26 (fun v =>
    ((if v == 0 then 1 else 0) + (if v == 11 then 1 else 0) +
     (if isSpace8C7 v then 1 else 0) + (if isSpace8R17 v then 1 else 0)) == 1) = true := by decide
  by_cases hS0 : S 0 = true
  · have hle := countRange_le_one_of_unique 26 S (fun x y hx hy hSx hSy => by
      have hx0 : x = 0 := by
        by_cases h : x = 0
        · exact h
        · exfalso
          have he := space8_universal_apexes_0_and_11.1 x hx h
          have hf := hInd 0 x (by omega) hx hS0 hSx
          rw [he] at hf; cases hf
      have hy0 : y = 0 := by
        by_cases h : y = 0
        · exact h
        · exfalso
          have he := space8_universal_apexes_0_and_11.1 y hy h
          have hf := hInd 0 y (by omega) hy hS0 hSy
          rw [he] at hf; cases hf
      omega)
    omega
  · by_cases hS11 : S 11 = true
    · have hle := countRange_le_one_of_unique 26 S (fun x y hx hy hSx hSy => by
        have hx11 : x = 11 := by
          by_cases h : x = 11
          · exact h
          · exfalso
            have he := space8_universal_apexes_0_and_11.2 x hx h
            have hf := hInd 11 x (by omega) hx hS11 hSx
            rw [he] at hf; cases hf
        have hy11 : y = 11 := by
          by_cases h : y = 11
          · exact h
          · exfalso
            have he := space8_universal_apexes_0_and_11.2 y hy h
            have hf := hInd 11 y (by omega) hy hS11 hSy
            rw [he] at hf; cases hf
        omega)
      omega
    · have hpart : ∀ v, v < 26 →
          (if S v = true then 1 else 0) =
            (if (isSpace8C7 v && S v) = true then 1 else 0) +
            (if (isSpace8R17 v && S v) = true then 1 else 0) := by
        intro v hv
        have h1 := beq_iff_eq.mp (allRange_sound hdisj v hv)
        by_cases hv0 : v = 0
        · subst hv0; cases h : S 0 <;> simp_all [isSpace8C7, isSpace8R17, space8C7, space8R17]
        · by_cases hv11 : v = 11
          · subst hv11; cases h : S 11 <;> simp_all [isSpace8C7, isSpace8R17, space8C7, space8R17]
          · have hb0 : (v == 0) = false := beq_false_of_ne hv0
            have hb11 : (v == 11) = false := beq_false_of_ne hv11
            rw [hb0, hb11] at h1
            cases hSv : S v
            · simp
            · simp only [Bool.and_true, ↓reduceIte]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] at h1
              exact h1.symm
      have hdecomp : countRange 26 S =
          countRange 26 (fun v => isSpace8C7 v && S v) + countRange 26 (fun v => isSpace8R17 v && S v) := by
        unfold countRange
        rw [sumRange_congr 26 _ _ hpart, sumRange_add]
      have ⟨hC7_le1, hC1_R1, hR_le3⟩ := space8_indep_C7_R17_bounds S hInd
      by_cases hC1 : 1 ≤ countRange 26 (fun v => isSpace8C7 v && S v)
      · have hR1 := hC1_R1 hC1
        omega
      · omega

/-- Crown jewel: `37/3` fractional-chromatic Farkas certificate proving `chi(space8) >= 13` for ALL `k`. -/
theorem space8_farkas_37_3_chromatic_lower_bound (k : Nat) (c : Nat → Nat)
    (hcol : ProperSpace8Coloring k c) :
    37 ≤ 3 * k ∧ 13 ≤ k := by
  have htot : sumRange 26 space8Weight = 37 := by decide
  have hcheck : allRange 26 (fun v =>
    (v == 0) || (v == 11) ||
    (space8Weight v == (if isSpace8C7 v then 2 else 0) + (if isSpace8R17 v then 1 else 0))) = true := by decide
  have hclass : ∀ j, j < k → sumRange 26 (fun v => if c v == j then space8Weight v else 0) ≤ 3 := by
    intro j _
    let S : Nat → Bool := fun v => c v == j
    have hInd : ∀ u v, u < 26 → v < 26 → S u = true → S v = true → space8Edge u v = false := by
      intro u v hu hv hSu hSv
      cases he : space8Edge u v
      · rfl
      · exfalso
        have hcu : c u = j := beq_iff_eq.mp hSu
        have hcv : c v = j := beq_iff_eq.mp hSv
        exact hcol.2 u v hu hv he (hcu.trans hcv.symm)
    by_cases hS0 : S 0 = true
    · have heq : sumRange 26 (fun v => if S v then space8Weight v else 0) = 3 := by
        have hcongr := sumRange_congr 26 (fun v => if S v then space8Weight v else 0)
          (fun v => if 0 == v then 3 else 0) (fun v hv => by
            by_cases hv0 : v = 0
            · subst hv0; simp [hS0, space8Weight]
            · have hSvf : S v = false := by
                cases h : S v
                · rfl
                · have he := space8_universal_apexes_0_and_11.1 v hv hv0
                  have hf := hInd 0 v (by omega) hv hS0 h
                  rw [he] at hf; cases hf
              have hne : (0 == v) = false := beq_false_of_ne (Ne.symm hv0)
              simp only [hSvf, hne, Bool.false_eq_true, ↓reduceIte])
        rw [hcongr]
        exact sumRange_indicator 26 0 3 (by omega)
      change sumRange 26 (fun v => if S v then space8Weight v else 0) ≤ 3
      omega
    · by_cases hS11 : S 11 = true
      · have heq : sumRange 26 (fun v => if S v then space8Weight v else 0) = 3 := by
          have hcongr := sumRange_congr 26 (fun v => if S v then space8Weight v else 0)
            (fun v => if 11 == v then 3 else 0) (fun v hv => by
              by_cases hv11 : v = 11
              · subst hv11; simp [hS11, space8Weight]
              · have hSvf : S v = false := by
                  cases h : S v
                  · rfl
                  · have he := space8_universal_apexes_0_and_11.2 v hv hv11
                    have hf := hInd 11 v (by omega) hv hS11 h
                    rw [he] at hf; cases hf
                have hne : (11 == v) = false := beq_false_of_ne (Ne.symm hv11)
                simp only [hSvf, hne, Bool.false_eq_true, ↓reduceIte])
          rw [hcongr]
          exact sumRange_indicator 26 11 3 (by omega)
        change sumRange 26 (fun v => if S v then space8Weight v else 0) ≤ 3
        omega
      · have hw_split : ∀ v, v < 26 →
            (if S v = true then space8Weight v else 0) =
              ((if (isSpace8C7 v && S v) = true then 1 else 0) +
               (if (isSpace8C7 v && S v) = true then 1 else 0)) +
              (if (isSpace8R17 v && S v) = true then 1 else 0) := by
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; cases h : S 0 <;> simp_all [isSpace8C7, isSpace8R17, space8C7, space8R17]
          · by_cases hv11 : v = 11
            · subst hv11; cases h : S 11 <;> simp_all [isSpace8C7, isSpace8R17, space8C7, space8R17]
            · have h1 := allRange_sound hcheck v hv
              have hb0 : (v == 0) = false := beq_false_of_ne hv0
              have hb11 : (v == 11) = false := beq_false_of_ne hv11
              rw [hb0, hb11] at h1
              simp only [Bool.false_or, beq_iff_eq] at h1
              cases hSv : S v
              · simp
              · simp only [Bool.and_true, ↓reduceIte, h1]
                cases isSpace8C7 v <;> cases isSpace8R17 v <;> simp
        have hsum_eq : sumRange 26 (fun v => if S v = true then space8Weight v else 0) =
            2 * countRange 26 (fun v => isSpace8C7 v && S v) +
            countRange 26 (fun v => isSpace8R17 v && S v) := by
          rw [sumRange_congr 26 _ _ hw_split, sumRange_add, sumRange_add]
          unfold countRange
          dsimp only
          omega
        change sumRange 26 (fun v => if S v = true then space8Weight v else 0) ≤ 3
        rw [hsum_eq]
        have ⟨hC7_le1, hC1_R1, hR_le3⟩ := space8_indep_C7_R17_bounds S hInd
        by_cases hC1 : 1 ≤ countRange 26 (fun v => isSpace8C7 v && S v)
        · have hR1 := hC1_R1 hC1
          omega
        · omega
  have hbound := fractional_chromatic_lower_bound 26 k 3 c space8Weight hcol.1 hclass
  rw [htot] at hbound
  omega

def space8Coloring13 : Array Nat :=
  #[0, 10, 8, 7, 5, 3, 11, 4, 11, 4, 9, 1, 9, 12, 6, 2, 8, 9, 10, 5, 7, 2, 6, 3, 10, 11]

theorem space8_proper_13_coloring_witness :
    ProperSpace8Coloring 13 (fun v => space8Coloring13.getD v 0) := by
  have hb : allRange 26 (fun v => decide (space8Coloring13.getD v 0 < 13)) = true := by decide
  have he : allRange 26 (fun u => allRange 26 (fun v =>
    !space8Edge u v || (space8Coloring13.getD u 0 != space8Coloring13.getD v 0))) = true := by decide
  refine ⟨fun v hv => of_decide_eq_true (allRange_sound hb v hv), ?_⟩
  intro u v hu hv hedge
  have h := allRange_sound (allRange_sound he u hu) v hv
  simp only [hedge, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at h
  exact h

-- -----------------------------------------------------------------------------
-- 1B. sphere3D (30v, 88e in (1/4)Z[sqrt 2]^3) & 138-Node Ref3 Certificate
-- -----------------------------------------------------------------------------

/-- Scaled `4 * x ∈ Z[sqrt 2]^3`: `(a0 + b0*sqrt2, a1 + b1*sqrt2, a2 + b2*sqrt2)`. -/
structure Vec3S2 where
  a0 : Int
  a1 : Int
  a2 : Int
  b0 : Int
  b1 : Int
  b2 : Int
deriving DecidableEq

/-- Squared distance in `Z[sqrt 2]` scaled by `16`: `(re, im)` where `d^2 = (re + im * sqrt 2) / 16`. -/
def distSqS2 (u v : Vec3S2) : Int × Int :=
  let da0 := u.a0 - v.a0; let da1 := u.a1 - v.a1; let da2 := u.a2 - v.a2
  let db0 := u.b0 - v.b0; let db1 := u.b1 - v.b1; let db2 := u.b2 - v.b2
  (da0 * da0 + 2 * db0 * db0 + da1 * da1 + 2 * db1 * db1 + da2 * da2 + 2 * db2 * db2,
   2 * (da0 * db0 + da1 * db1 + da2 * db2))

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- Universal `Z[sqrt 2]` squared-distance symmetry and non-negativity of the rational part. -/
theorem qsqrt2_norm_ring_identities (u v : Vec3S2) :
    distSqS2 u v = distSqS2 v u ∧ 0 ≤ (distSqS2 u v).1 := by
  unfold distSqS2
  constructor
  · apply Prod.ext <;> grind
  · have h0 := int_sq_nonneg (u.a0 - v.a0)
    have h1 := int_sq_nonneg (u.b0 - v.b0)
    have h2 := int_sq_nonneg (u.a1 - v.a1)
    have h3 := int_sq_nonneg (u.b1 - v.b1)
    have h4 := int_sq_nonneg (u.a2 - v.a2)
    have h5 := int_sq_nonneg (u.b2 - v.b2)
    grind

def sphere3DPts : Array Vec3S2 := #[
  ⟨0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, -2, -2⟩,
  ⟨1, 2, -1, 0, -1, -2⟩,
  ⟨0, 0, 0, -2, 0, -2⟩,
  ⟨0, 0, 0, 2, 0, -2⟩,
  ⟨-1, 2, 1, 0, 1, -2⟩,
  ⟨-2, 2, -2, 0, -1, -1⟩,
  ⟨2, 2, -2, 0, -1, -1⟩,
  ⟨0, 0, 0, -2, -2, 0⟩,
  ⟨-2, 0, -2, 0, -2, 0⟩,
  ⟨2, 0, -2, 0, -2, 0⟩,
  ⟨0, 0, 0, 2, -2, 0⟩,
  ⟨2, -2, -2, -1, -1, 0⟩,
  ⟨2, -2, 2, -1, -1, 0⟩,
  ⟨-1, -2, -1, 2, -1, 0⟩,
  ⟨1, 2, -1, 2, -1, 0⟩,
  ⟨0, 0, -4, 0, 0, 0⟩,
  ⟨-4, 0, 0, 0, 0, 0⟩,
  ⟨4, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 4, 0, 0, 0⟩,
  ⟨1, -2, 1, 2, 1, 0⟩,
  ⟨-2, 0, -2, 0, 2, 0⟩,
  ⟨2, 0, -2, 0, 2, 0⟩,
  ⟨-2, 0, 2, 0, 2, 0⟩,
  ⟨2, 0, 2, 0, 2, 0⟩,
  ⟨0, 0, 0, 0, -2, 2⟩,
  ⟨-1, -2, -1, 0, -1, 2⟩,
  ⟨0, 0, 0, -2, 0, 2⟩,
  ⟨0, 0, 0, 2, 0, 2⟩,
  ⟨1, -2, 1, 0, 1, 2⟩
]

def zeroVec3S2 : Vec3S2 := ⟨0, 0, 0, 0, 0, 0⟩
def sphere3DVec (i : Nat) : Vec3S2 := sphere3DPts.getD i zeroVec3S2

def sphere3DEdge (i j : Nat) : Bool :=
  let d := distSqS2 (sphere3DVec i) (sphere3DVec j)
  (d.1 == 16) && (d.2 == 0)

def sphere3DEdgeCount : Nat :=
  sumRange 30 (fun i => sumRange 30 (fun j => if i < j && sphere3DEdge i j then 1 else 0))

theorem sphere3D_unit_edges_exact_88 :
    sphere3DPts.size = 30 ∧
    sphere3DEdgeCount = 88 ∧
    sumRange 29 (fun k => if sphere3DEdge 0 (k + 1) then 1 else 0) = 29 ∧
    sumRange 29 (fun a => sumRange 29 (fun b => if a < b && sphere3DEdge (a + 1) (b + 1) then 1 else 0)) = 59 := by
  decide

theorem sphere3D_universal_apex_0 :
    ∀ v, v < 30 → v ≠ 0 → sphere3DEdge 0 v = true := by
  have h0 : allRange 30 (fun v => (v == 0) || sphere3DEdge 0 v) = true := by decide
  intro v hv hne
  have h := allRange_sound h0 v hv
  have hb : (v == 0) = false := beq_false_of_ne hne
  simp only [hb, Bool.false_or] at h
  exact h

def sphere3DClique4 : List Nat := [0, 4, 14, 20]
def sphere3DIndep11 : List Nat := [3, 4, 6, 9, 12, 15, 18, 19, 21, 25, 29]

theorem sphere3D_clique4_and_indep11_witnesses :
    (sphere3DClique4.length = 4 ∧
     sphere3DClique4.all (fun u => sphere3DClique4.all (fun v => (u == v) || sphere3DEdge u v)) = true) ∧
    (sphere3DIndep11.length = 11 ∧
     sphere3DIndep11.all (fun u => sphere3DIndep11.all (fun v => !sphere3DEdge u v)) = true) := by
  decide

/-- Compact non-mutual 3-coloring refutation tree: for each color `k ∈ {0,1,2}`, either `none`
(blocked by neighbor `u_k`) or `some t_k` (subtree refutation). -/
inductive Ref3 where
  | node (v : Nat)
      (u0 : Nat) (k0 : Option Ref3)
      (u1 : Nat) (k1 : Option Ref3)
      (u2 : Nat) (k2 : Option Ref3) : Ref3

def hasAssign (assign : List (Nat × Nat)) (u col : Nat) : Bool :=
  assign.any (fun p => p.1 == u && p.2 == col)

def checkRef3 (edge : Nat → Nat → Bool) (assign : List (Nat × Nat)) : Ref3 → Bool
  | .node v u0 k0 u1 k1 u2 k2 =>
    let b0 := match k0 with
      | none => hasAssign assign u0 0 && edge u0 v
      | some t => checkRef3 edge ((v, 0) :: assign) t
    let b1 := match k1 with
      | none => hasAssign assign u1 1 && edge u1 v
      | some t => checkRef3 edge ((v, 1) :: assign) t
    let b2 := match k2 with
      | none => hasAssign assign u2 2 && edge u2 v
      | some t => checkRef3 edge ((v, 2) :: assign) t
    decide (1 ≤ v ∧ v < 30) && b0 && b1 && b2

private theorem hasAssign_mem {assign : List (Nat × Nat)} {u col : Nat}
    (h : hasAssign assign u col = true) : (u, col) ∈ assign := by
  have hex := List.any_eq_true.mp h
  rcases hex with ⟨⟨a, b⟩, hmem, hcond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  rcases hcond with ⟨rfl, rfl⟩
  exact hmem

/-- Universal soundness of `Ref3` against any proper 3-coloring on `{1..29}`. -/
theorem ref3_sound (edge : Nat → Nat → Bool) (c : Nat → Nat)
    (hc_lt : ∀ v, 1 ≤ v → v < 30 → c v < 3)
    (hc_prop : ∀ u v, 1 ≤ u → u < 30 → 1 ≤ v → v < 30 → edge u v = true → c u ≠ c v) :
    ∀ (t : Ref3) (assign : List (Nat × Nat)),
      (∀ p, p ∈ assign → 1 ≤ p.1 ∧ p.1 < 30) →
      (∀ p, p ∈ assign → c p.1 = p.2) →
      checkRef3 edge assign t = true → False
  | .node v u0 k0 u1 k1 u2 k2, assign, hassign_range, hsat, hchk => by
    unfold checkRef3 at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hv1, hv30⟩, hb0⟩, hb1⟩, hb2⟩
    have hcv := hc_lt v hv1 hv30
    by_cases h0 : c v = 0
    · cases k0 with
      | none =>
        dsimp only at hb0
        simp only [Bool.and_eq_true] at hb0
        have hmem := hasAssign_mem hb0.1
        have hur := hassign_range (u0, 0) hmem
        have hcu := hsat (u0, 0) hmem
        exact hc_prop u0 v hur.1 hur.2 hv1 hv30 hb0.2 (hcu.trans h0.symm)
      | some t0 =>
        dsimp only at hb0
        exact ref3_sound edge c hc_lt hc_prop t0 ((v, 0) :: assign)
          (fun p hp => by cases hp with | head => exact ⟨hv1, hv30⟩ | tail _ htl => exact hassign_range p htl)
          (fun p hp => by cases hp with | head => exact h0 | tail _ htl => exact hsat p htl)
          hb0
    · by_cases h1 : c v = 1
      · cases k1 with
        | none =>
          dsimp only at hb1
          simp only [Bool.and_eq_true] at hb1
          have hmem := hasAssign_mem hb1.1
          have hur := hassign_range (u1, 1) hmem
          have hcu := hsat (u1, 1) hmem
          exact hc_prop u1 v hur.1 hur.2 hv1 hv30 hb1.2 (hcu.trans h1.symm)
        | some t1 =>
          dsimp only at hb1
          exact ref3_sound edge c hc_lt hc_prop t1 ((v, 1) :: assign)
            (fun p hp => by cases hp with | head => exact ⟨hv1, hv30⟩ | tail _ htl => exact hassign_range p htl)
            (fun p hp => by cases hp with | head => exact h1 | tail _ htl => exact hsat p htl)
            hb1
      · have h2 : c v = 2 := by omega
        cases k2 with
        | none =>
          dsimp only at hb2
          simp only [Bool.and_eq_true] at hb2
          have hmem := hasAssign_mem hb2.1
          have hur := hassign_range (u2, 2) hmem
          have hcu := hsat (u2, 2) hmem
          exact hc_prop u2 v hur.1 hur.2 hv1 hv30 hb2.2 (hcu.trans h2.symm)
        | some t2 =>
          dsimp only at hb2
          exact ref3_sound edge c hc_lt hc_prop t2 ((v, 2) :: assign)
            (fun p hp => by cases hp with | head => exact ⟨hv1, hv30⟩ | tail _ htl => exact hassign_range p htl)
            (fun p hp => by cases hp with | head => exact h2 | tail _ htl => exact hsat p htl)
            hb2

def sphere3DRef3Cert : Ref3 :=
  Ref3.node 1
    4 none
    0 (some (Ref3.node 11
      4 none
      1 none
      0 (some (Ref3.node 8
        0 (some (Ref3.node 3
          8 none
          1 none
          0 (some (Ref3.node 25
            8 none
            0 (some (Ref3.node 27
              8 none
              25 none
              0 (some (Ref3.node 26
                0 (some (Ref3.node 9
                  26 none
                  14 none
                  0 (some (Ref3.node 29
                    26 none
                    0 (some (Ref3.node 24
                      0 (some (Ref3.node 28
                        0 (some (Ref3.node 10
                          0 (some (Ref3.node 16
                            10 none
                            0 (some (Ref3.node 2
                              10 none
                              0 (some (Ref3.node 22
                                24 none
                                16 none
                                0 (some (Ref3.node 18
                                  10 none
                                  0 (some (Ref3.node 21
                                    0 (some (Ref3.node 17
                                      21 none
                                      0 (some (Ref3.node 23
                                        21 none
                                        17 none
                                        0 (some (Ref3.node 5
                                          0 (some (Ref3.node 12
                                            8 none
                                            16 none
                                            0 (some (Ref3.node 13
                                              8 none
                                              0 (some (Ref3.node 19 24 none 13 none 23 none))
                                              12 none))))
                                          2 none
                                          3 none))))
                                      9 none))
                                    16 none
                                    22 none))
                                  22 none))))
                              3 none))
                            9 none))
                          0 (some (Ref3.node 16
                            0 (some (Ref3.node 2
                              0 (some (Ref3.node 18
                                24 none
                                10 none
                                0 (some (Ref3.node 22
                                  16 none
                                  0 (some (Ref3.node 21
                                    16 none
                                    22 none
                                    0 (some (Ref3.node 23
                                      24 none
                                      0 (some (Ref3.node 5 2 none 23 none 3 none))
                                      21 none))))
                                  18 none))))
                              10 none
                              3 none))
                            10 none
                            9 none))
                          9 none))
                        25 none
                        11 none))
                      29 none
                      20 none))
                    20 none))))
                14 none
                27 none))))
            11 none))))
        1 none
        0 (some (Ref3.node 3
          0 (some (Ref3.node 24
            0 (some (Ref3.node 29
              24 none
              0 (some (Ref3.node 27
                0 (some (Ref3.node 25
                  27 none
                  0 (some (Ref3.node 26
                    27 none
                    14 none
                    0 (some (Ref3.node 9
                      0 (some (Ref3.node 28
                        0 (some (Ref3.node 10
                          9 none
                          0 (some (Ref3.node 16
                            9 none
                            10 none
                            0 (some (Ref3.node 2
                              3 none
                              10 none
                              0 (some (Ref3.node 15 28 none 10 none 2 none))))))
                          0 (some (Ref3.node 16
                            9 none
                            0 (some (Ref3.node 2
                              3 none
                              0 (some (Ref3.node 15 28 none 2 none 10 none))
                              10 none))
                            10 none))))
                        25 none
                        11 none))
                      14 none
                      26 none))))
                  8 none))
                29 none
                8 none))
              20 none))
            0 (some (Ref3.node 29
              0 (some (Ref3.node 26
                29 none
                14 none
                0 (some (Ref3.node 9
                  0 (some (Ref3.node 27
                    29 none
                    0 (some (Ref3.node 25
                      0 (some (Ref3.node 28
                        25 none
                        0 (some (Ref3.node 10
                          9 none
                          0 (some (Ref3.node 16
                            9 none
                            10 none
                            0 (some (Ref3.node 2
                              3 none
                              10 none
                              0 (some (Ref3.node 22
                                0 (some (Ref3.node 18
                                  22 none
                                  10 none
                                  0 (some (Ref3.node 21
                                    22 none
                                    0 (some (Ref3.node 17
                                      9 none
                                      21 none
                                      0 (some (Ref3.node 23
                                        0 (some (Ref3.node 5
                                          3 none
                                          0 (some (Ref3.node 6
                                            0 (some (Ref3.node 7 6 none 1 none 18 none))
                                            1 none
                                            17 none))
                                          2 none))
                                        21 none
                                        17 none))))
                                    16 none))))
                                24 none
                                16 none))))))
                          0 (some (Ref3.node 16
                            9 none
                            0 (some (Ref3.node 2
                              3 none
                              0 (some (Ref3.node 18
                                0 (some (Ref3.node 22
                                  18 none
                                  16 none
                                  0 (some (Ref3.node 21
                                    0 (some (Ref3.node 23
                                      21 none
                                      24 none
                                      0 (some (Ref3.node 5 3 none 2 none 23 none))))
                                    16 none
                                    22 none))))
                                24 none
                                10 none))
                              10 none))
                            10 none))))
                        11 none))
                      27 none
                      8 none))
                    8 none))
                  14 none
                  26 none))))
              24 none
              20 none))
            20 none))
          1 none
          8 none))))))
    0 (some (Ref3.node 11
      4 none
      0 (some (Ref3.node 8
        0 (some (Ref3.node 3
          8 none
          0 (some (Ref3.node 25
            8 none
            11 none
            0 (some (Ref3.node 27
              8 none
              0 (some (Ref3.node 29
                0 (some (Ref3.node 24
                  29 none
                  0 (some (Ref3.node 26
                    29 none
                    14 none
                    0 (some (Ref3.node 9
                      0 (some (Ref3.node 28
                        0 (some (Ref3.node 10
                          9 none
                          0 (some (Ref3.node 16
                            9 none
                            10 none
                            0 (some (Ref3.node 22
                              0 (some (Ref3.node 18
                                22 none
                                10 none
                                0 (some (Ref3.node 21
                                  22 none
                                  0 (some (Ref3.node 17
                                    9 none
                                    21 none
                                    0 (some (Ref3.node 23
                                      0 (some (Ref3.node 5
                                        23 none
                                        3 none
                                        0 (some (Ref3.node 2
                                          0 (some (Ref3.node 12
                                            8 none
                                            0 (some (Ref3.node 13
                                              8 none
                                              12 none
                                              0 (some (Ref3.node 19 23 none 24 none 13 none))))
                                            16 none))
                                          3 none
                                          5 none))))
                                      21 none
                                      17 none))))
                                  16 none))))
                              24 none
                              16 none))))
                          0 (some (Ref3.node 16
                            9 none
                            0 (some (Ref3.node 2
                              0 (some (Ref3.node 18
                                0 (some (Ref3.node 22
                                  18 none
                                  16 none
                                  0 (some (Ref3.node 21
                                    0 (some (Ref3.node 23
                                      21 none
                                      24 none
                                      0 (some (Ref3.node 5 2 none 3 none 23 none))))
                                    16 none
                                    22 none))))
                                24 none
                                10 none))
                              3 none
                              10 none))
                            10 none))))
                        11 none
                        25 none))
                      14 none
                      26 none))))
                  20 none))
                27 none
                20 none))
              25 none))))
          1 none))
        0 (some (Ref3.node 3
          0 (some (Ref3.node 24
            0 (some (Ref3.node 29
              24 none
              0 (some (Ref3.node 9
                0 (some (Ref3.node 26
                  9 none
                  14 none
                  0 (some (Ref3.node 27
                    0 (some (Ref3.node 25
                      27 none
                      8 none
                      0 (some (Ref3.node 28
                        0 (some (Ref3.node 10
                          9 none
                          0 (some (Ref3.node 16
                            9 none
                            10 none
                            0 (some (Ref3.node 2
                              3 none
                              10 none
                              0 (some (Ref3.node 15 28 none 10 none 2 none))))))
                          0 (some (Ref3.node 16
                            9 none
                            0 (some (Ref3.node 2
                              3 none
                              0 (some (Ref3.node 15 28 none 2 none 10 none))
                              10 none))
                            10 none))))
                        11 none
                        25 none))))
                    8 none
                    26 none))))
                14 none
                0 (some (Ref3.node 26
                  0 (some (Ref3.node 27
                    26 none
                    8 none
                    0 (some (Ref3.node 25
                      0 (some (Ref3.node 28
                        25 none
                        11 none
                        0 (some (Ref3.node 10
                          0 (some (Ref3.node 16
                            10 none
                            0 (some (Ref3.node 22
                              24 none
                              16 none
                              0 (some (Ref3.node 18
                                10 none
                                0 (some (Ref3.node 21
                                  0 (some (Ref3.node 17
                                    21 none
                                    0 (some (Ref3.node 23
                                      21 none
                                      17 none
                                      0 (some (Ref3.node 5
                                        3 none
                                        0 (some (Ref3.node 2
                                          3 none
                                          5 none
                                          0 (some (Ref3.node 6
                                            0 (some (Ref3.node 7 6 none 18 none 1 none))
                                            17 none
                                            1 none))))
                                        23 none))))
                                    9 none))
                                  16 none
                                  22 none))
                                22 none))))
                            9 none))
                          0 (some (Ref3.node 16
                            0 (some (Ref3.node 2
                              3 none
                              10 none
                              0 (some (Ref3.node 18
                                24 none
                                10 none
                                0 (some (Ref3.node 22
                                  16 none
                                  0 (some (Ref3.node 21
                                    16 none
                                    22 none
                                    0 (some (Ref3.node 23
                                      24 none
                                      0 (some (Ref3.node 5 3 none 23 none 2 none))
                                      21 none))))
                                  18 none))))))
                            10 none
                            9 none))
                          9 none))))
                      8 none
                      27 none))))
                  14 none
                  9 none))))
              20 none))
            0 (some (Ref3.node 29
              0 (some (Ref3.node 26
                29 none
                14 none
                0 (some (Ref3.node 27 29 none 8 none 26 none))))
              24 none
              20 none))
            20 none))
          8 none
          1 none))
        1 none))
      1 none))

private theorem sphere3D_ref3_checks :
    checkRef3 sphere3DEdge [(4, 0), (14, 1), (20, 2)] sphere3DRef3Cert = true := by
  decide

def ProperSphere3DColoring (k : Nat) (c : Nat → Nat) : Prop :=
  (∀ v, v < 30 → c v < k) ∧
  (∀ u v, u < 30 → v < 30 → sphere3DEdge u v = true → c u ≠ c v)

private theorem relabel3_inj_check :
    allRange 3 (fun a => allRange 3 (fun b => allRange 3 (fun x => allRange 3 (fun y =>
      !(decide (a ≠ b) && decide (x ≠ y)) ||
      ((if x == a then 0 else if x == b then 1 else 2) !=
       (if y == a then 0 else if y == b then 1 else 2)))))) = true := by
  decide

/-- Universal chromatic lower bound `chi(sphere3D) >= 5` (hence `chi(R^3, 1) >= 5`). -/
theorem sphere3D_no_proper_4_coloring (k : Nat) (c : Nat → Nat)
    (hcol : ProperSphere3DColoring k c) : 5 ≤ k := by
  by_cases h5 : 5 ≤ k
  · exact h5
  · exfalso
    have hk4 : k ≤ 4 := by omega
    let c3 : Nat → Nat := fun v => if c v < c 0 then c v else c v - 1
    have hc3_lt : ∀ v, 1 ≤ v → v < 30 → c3 v < 3 := by
      intro v hv1 hv30
      have hcv := hcol.1 v hv30
      have hc0 := hcol.1 0 (by omega)
      have hne : c 0 ≠ c v := hcol.2 0 v (by omega) hv30 (sphere3D_universal_apex_0 v hv30 (by omega))
      dsimp [c3]
      split <;> omega
    have hc3_prop : ∀ u v, 1 ≤ u → u < 30 → 1 ≤ v → v < 30 → sphere3DEdge u v = true → c3 u ≠ c3 v := by
      intro u v hu1 hu30 hv1 hv30 hedge
      have hne := hcol.2 u v hu30 hv30 hedge
      have hne0u : c 0 ≠ c u := hcol.2 0 u (by omega) hu30 (sphere3D_universal_apex_0 u hu30 (by omega))
      have hne0v : c 0 ≠ c v := hcol.2 0 v (by omega) hv30 (sphere3D_universal_apex_0 v hv30 (by omega))
      dsimp [c3]
      split <;> split <;> omega
    have he4_14 : sphere3DEdge 4 14 = true := by decide
    have he4_20 : sphere3DEdge 4 20 = true := by decide
    have he14_20 : sphere3DEdge 14 20 = true := by decide
    have hd1 : c3 4 ≠ c3 14 := hc3_prop 4 14 (by omega) (by omega) (by omega) (by omega) he4_14
    have hd2 : c3 4 ≠ c3 20 := hc3_prop 4 20 (by omega) (by omega) (by omega) (by omega) he4_20
    have hd3 : c3 14 ≠ c3 20 := hc3_prop 14 20 (by omega) (by omega) (by omega) (by omega) he14_20
    have hb4 := hc3_lt 4 (by omega) (by omega)
    have hb14 := hc3_lt 14 (by omega) (by omega)
    have hb20 := hc3_lt 20 (by omega) (by omega)
    let cNorm : Nat → Nat := fun v =>
      if c3 v == c3 4 then 0 else if c3 v == c3 14 then 1 else 2
    have hcn_lt : ∀ v, 1 ≤ v → v < 30 → cNorm v < 3 := by
      intro v _ _
      dsimp [cNorm]
      split
      · omega
      · split <;> omega
    have hcn_prop : ∀ u v, 1 ≤ u → u < 30 → 1 ≤ v → v < 30 → sphere3DEdge u v = true → cNorm u ≠ cNorm v := by
      intro u v hu1 hu30 hv1 hv30 hedge
      have hne := hc3_prop u v hu1 hu30 hv1 hv30 hedge
      have hbu := hc3_lt u hu1 hu30
      have hbv := hc3_lt v hv1 hv30
      have h1 := allRange_sound (allRange_sound (allRange_sound (allRange_sound relabel3_inj_check
        (c3 4) hb4) (c3 14) hb14) (c3 u) hbu) (c3 v) hbv
      have hd1_t : decide (c3 4 ≠ c3 14) = true := decide_eq_true hd1
      have hne_t : decide (c3 u ≠ c3 v) = true := decide_eq_true hne
      simp only [hd1_t, hne_t, Bool.and_true, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at h1
      exact h1
    have hsat : ∀ p, p ∈ [(4, 0), (14, 1), (20, 2)] → cNorm p.1 = p.2 := by
      intro p hp
      cases hp with
      | head => simp [cNorm]
      | tail _ hp2 =>
        cases hp2 with
        | head => simp [cNorm, Ne.symm hd1]
        | tail _ hp3 =>
          cases hp3 with
          | head => simp [cNorm, Ne.symm hd2, Ne.symm hd3]
          | tail _ hnil => cases hnil
    have hrng : ∀ p, p ∈ [(4, 0), (14, 1), (20, 2)] → 1 ≤ p.1 ∧ p.1 < 30 := by
      intro p hp
      cases hp with
      | head => omega
      | tail _ hp2 =>
        cases hp2 with
        | head => omega
        | tail _ hp3 =>
          cases hp3 with
          | head => omega
          | tail _ hnil => cases hnil
    exact ref3_sound sphere3DEdge cNorm hcn_lt hcn_prop sphere3DRef3Cert [(4, 0), (14, 1), (20, 2)] hrng hsat
      sphere3D_ref3_checks

def sphere3DColoring5 : Array Nat :=
  #[0, 1, 1, 3, 2, 2, 2, 4, 2, 1, 2, 3, 1, 3, 3, 3, 3, 3, 3, 4, 1, 2, 1, 1, 2, 1, 2, 3, 2, 4]

theorem sphere3D_proper_5_coloring_witness :
    ProperSphere3DColoring 5 (fun v => sphere3DColoring5.getD v 0) := by
  have hb : allRange 30 (fun v => decide (sphere3DColoring5.getD v 0 < 5)) = true := by decide
  have he : allRange 30 (fun u => allRange 30 (fun v =>
    !sphere3DEdge u v || (sphere3DColoring5.getD u 0 != sphere3DColoring5.getD v 0))) = true := by decide
  refine ⟨fun v hv => of_decide_eq_true (allRange_sound hb v hv), ?_⟩
  intro u v hu hv hedge
  have h := allRange_sound (allRange_sound he u hu) v hv
  simp only [hedge, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at h
  exact h

-- -----------------------------------------------------------------------------
-- 1C. G449 (449v in Z[zeta_42]/49 -> Z[zeta_42]/7): 49x Scaling & F_43 Completeness
-- -----------------------------------------------------------------------------

structure Vec12 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c10 : Int
  c11 : Int
deriving DecidableEq

def zeroVec12 : Vec12 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def scaleVec12 (s : Int) (v : Vec12) : Vec12 :=
  ⟨s * v.c0, s * v.c1, s * v.c2, s * v.c3, s * v.c4, s * v.c5,
   s * v.c6, s * v.c7, s * v.c8, s * v.c9, s * v.c10, s * v.c11⟩

def subVec12 (u v : Vec12) : Vec12 :=
  ⟨u.c0 - v.c0, u.c1 - v.c1, u.c2 - v.c2, u.c3 - v.c3, u.c4 - v.c4, u.c5 - v.c5,
   u.c6 - v.c6, u.c7 - v.c7, u.c8 - v.c8, u.c9 - v.c9, u.c10 - v.c10, u.c11 - v.c11⟩

def div7Vec12 (v : Vec12) : Vec12 :=
  ⟨v.c0 / 7, v.c1 / 7, v.c2 / 7, v.c3 / 7, v.c4 / 7, v.c5 / 7,
   v.c6 / 7, v.c7 / 7, v.c8 / 7, v.c9 / 7, v.c10 / 7, v.c11 / 7⟩

def allDiv7Vec12 (v : Vec12) : Bool :=
  (v.c0 % 7 == 0) && (v.c1 % 7 == 0) && (v.c2 % 7 == 0) && (v.c3 % 7 == 0) &&
  (v.c4 % 7 == 0) && (v.c5 % 7 == 0) && (v.c6 % 7 == 0) && (v.c7 % 7 == 0) &&
  (v.c8 % 7 == 0) && (v.c9 % 7 == 0) && (v.c10 % 7 == 0) && (v.c11 % 7 == 0)

def dot12 (a d : Vec12) : Int :=
  a.c0 * d.c0 + a.c1 * d.c1 + a.c2 * d.c2 + a.c3 * d.c3 + a.c4 * d.c4 + a.c5 * d.c5 +
  a.c6 * d.c6 + a.c7 * d.c7 + a.c8 * d.c8 + a.c9 * d.c9 + a.c10 * d.c10 + a.c11 * d.c11

/-- Autocorrelation `ac_r = sum_{k=0}^{11-r} d_k * d_{k+r}` of `d ∈ Z[zeta_42]`. -/
def z42Autocorr (d : Vec12) : Vec12 where
  c0  := d.c0*d.c0 + d.c1*d.c1 + d.c2*d.c2 + d.c3*d.c3 + d.c4*d.c4 + d.c5*d.c5 +
         d.c6*d.c6 + d.c7*d.c7 + d.c8*d.c8 + d.c9*d.c9 + d.c10*d.c10 + d.c11*d.c11
  c1  := d.c0*d.c1 + d.c1*d.c2 + d.c2*d.c3 + d.c3*d.c4 + d.c4*d.c5 + d.c5*d.c6 +
         d.c6*d.c7 + d.c7*d.c8 + d.c8*d.c9 + d.c9*d.c10 + d.c10*d.c11
  c2  := d.c0*d.c2 + d.c1*d.c3 + d.c2*d.c4 + d.c3*d.c5 + d.c4*d.c6 + d.c5*d.c7 +
         d.c6*d.c8 + d.c7*d.c9 + d.c8*d.c10 + d.c9*d.c11
  c3  := d.c0*d.c3 + d.c1*d.c4 + d.c2*d.c5 + d.c3*d.c6 + d.c4*d.c7 + d.c5*d.c8 +
         d.c6*d.c9 + d.c7*d.c10 + d.c8*d.c11
  c4  := d.c0*d.c4 + d.c1*d.c5 + d.c2*d.c6 + d.c3*d.c7 + d.c4*d.c8 + d.c5*d.c9 +
         d.c6*d.c10 + d.c7*d.c11
  c5  := d.c0*d.c5 + d.c1*d.c6 + d.c2*d.c7 + d.c3*d.c8 + d.c4*d.c9 + d.c5*d.c10 +
         d.c6*d.c11
  c6  := d.c0*d.c6 + d.c1*d.c7 + d.c2*d.c8 + d.c3*d.c9 + d.c4*d.c10 + d.c5*d.c11
  c7  := d.c0*d.c7 + d.c1*d.c8 + d.c2*d.c9 + d.c3*d.c10 + d.c4*d.c11
  c8  := d.c0*d.c8 + d.c1*d.c9 + d.c2*d.c10 + d.c3*d.c11
  c9  := d.c0*d.c9 + d.c1*d.c10 + d.c2*d.c11
  c10 := d.c0*d.c10 + d.c1*d.c11
  c11 := d.c0*d.c11

/-- Exact step-by-step polynomial reduction of `d(x) * d(x^{-1})` modulo `Phi_42(x)`. -/
def z42ReduceAc (ac : Vec12) : Vec12 :=
  let s0 := ac.c0; let s1 := ac.c1; let s2 := ac.c2; let s3 := ac.c3
  let s4 := ac.c4; let s5 := ac.c5; let s6 := ac.c6; let s7 := ac.c7
  let s8 := ac.c8; let s9 := ac.c9
  let s10 := ac.c10 - ac.c11; let s11 := ac.c11 - ac.c10
  let s12 := -ac.c9; let s13 := -ac.c8; let s14 := -ac.c7; let s15 := -ac.c6
  let s16 := -ac.c5; let s17 := -ac.c4; let s18 := -ac.c3; let s19 := -ac.c2; let s20 := -ac.c1
  let c := s20
  let s8 := s8 - c; let s9 := s9 - c; let s11 := s11 + c; let s12 := s12 + c
  let s14 := s14 - c; let s16 := s16 + c; let s17 := s17 + c; let s19 := s19 - c
  let c := s19
  let s7 := s7 - c; let s8 := s8 - c; let s10 := s10 + c; let s11 := s11 + c
  let s13 := s13 - c; let s15 := s15 + c; let s16 := s16 + c; let s18 := s18 - c
  let c := s18
  let s6 := s6 - c; let s7 := s7 - c; let s9 := s9 + c; let s10 := s10 + c
  let s12 := s12 - c; let s14 := s14 + c; let s15 := s15 + c; let s17 := s17 - c
  let c := s17
  let s5 := s5 - c; let s6 := s6 - c; let s8 := s8 + c; let s9 := s9 + c
  let s11 := s11 - c; let s13 := s13 + c; let s14 := s14 + c; let s16 := s16 - c
  let c := s16
  let s4 := s4 - c; let s5 := s5 - c; let s7 := s7 + c; let s8 := s8 + c
  let s10 := s10 - c; let s12 := s12 + c; let s13 := s13 + c; let s15 := s15 - c
  let c := s15
  let s3 := s3 - c; let s4 := s4 - c; let s6 := s6 + c; let s7 := s7 + c
  let s9 := s9 - c; let s11 := s11 + c; let s12 := s12 + c; let s14 := s14 - c
  let c := s14
  let s2 := s2 - c; let s3 := s3 - c; let s5 := s5 + c; let s6 := s6 + c
  let s8 := s8 - c; let s10 := s10 + c; let s11 := s11 + c; let s13 := s13 - c
  let c := s13
  let s1 := s1 - c; let s2 := s2 - c; let s4 := s4 + c; let s5 := s5 + c
  let s7 := s7 - c; let s9 := s9 + c; let s10 := s10 + c; let s12 := s12 - c
  let c := s12
  let s0 := s0 - c; let s1 := s1 - c; let s3 := s3 + c; let s4 := s4 + c
  let s6 := s6 - c; let s8 := s8 + c; let s9 := s9 + c; let s11 := s11 - c
  ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩

def z42NormSq (d : Vec12) : Vec12 := z42ReduceAc (z42Autocorr d)

def z42IsUnitTarget (target : Int) (d : Vec12) : Bool :=
  let r := z42NormSq d
  (r.c0 == target) && (r.c1 == 0) && (r.c2 == 0) && (r.c3 == 0) &&
  (r.c4 == 0) && (r.c5 == 0) && (r.c6 == 0) && (r.c7 == 0) &&
  (r.c8 == 0) && (r.c9 == 0) && (r.c10 == 0) && (r.c11 == 0)

def z42IsUnit49 (d : Vec12) : Bool := z42IsUnitTarget 2401 d
def z42IsUnit7 (d : Vec12) : Bool := z42IsUnitTarget 49 d

/-- Universal algebraic `49x` scaling theorem for `Z[zeta_42]` reduced norm squared. -/
theorem z42NormSq_scale7_universal (d : Vec12) :
    z42NormSq (scaleVec12 7 d) = scaleVec12 49 (z42NormSq d) := by
  have hac : z42Autocorr (scaleVec12 7 d) = scaleVec12 49 (z42Autocorr d) := by
    unfold z42Autocorr scaleVec12
    cases d
    simp only [Vec12.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  have hlin : ∀ ac : Vec12, z42ReduceAc (scaleVec12 49 ac) = scaleVec12 49 (z42ReduceAc ac) := by
    intro ac
    unfold z42ReduceAc scaleVec12
    cases ac
    simp only [Vec12.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  unfold z42NormSq
  rw [hac, hlin]

private theorem int_mul49_beq_2401 (x : Int) : ((49 * x) == 2401) = (x == 49) := by
  by_cases h : x = 49
  · subst h; decide
  · have h1 : ((49 * x) == 2401) = false := beq_false_of_ne (by omega)
    have h2 : (x == 49) = false := beq_false_of_ne h
    rw [h1, h2]

private theorem int_mul49_beq_0 (x : Int) : ((49 * x) == 0) = (x == 0) := by
  by_cases h : x = 0
  · subst h; decide
  · have h1 : ((49 * x) == 0) = false := beq_false_of_ne (by omega)
    have h2 : (x == 0) = false := beq_false_of_ne h
    rw [h1, h2]

/-- Exact `49x` norm-check equivalence: `2401 = 7^4` on `7 * d` iff `49 = 7^2` on `d`. -/
theorem z42IsUnit49_iff_z42IsUnit7 (d : Vec12) :
    z42IsUnit49 (scaleVec12 7 d) = z42IsUnit7 d := by
  unfold z42IsUnit49 z42IsUnit7 z42IsUnitTarget
  rw [z42NormSq_scale7_universal]
  unfold scaleVec12
  simp only [int_mul49_beq_2401, int_mul49_beq_0]

def f43PowA_1 : Vec12 := ⟨1, 3, 9, 27, 38, 28, 41, 37, 25, 32, 10, 30⟩
def f43PowB_1 : Vec12 := ⟨1, 29, 24, 8, 17, 20, 21, 7, 31, 39, 13, 33⟩
def f43AcComb_1 (ac : Vec12) : Int := ac.c0 + 32 * ac.c1 + 33 * ac.c2 + 35 * ac.c3 + 55 * ac.c4 + 48 * ac.c5 + 62 * ac.c6 + 44 * ac.c7 + 56 * ac.c8 + 71 * ac.c9 + 23 * ac.c10 + 63 * ac.c11

private theorem f43_quad_mod_1 (d : Vec12) :
    dot12 f43PowA_1 d * dot12 f43PowB_1 d - f43AcComb_1 (z42Autocorr d) = 43 * (2 * (d.c1 * d.c1) + 5 * (d.c2 * d.c2) + 5 * (d.c3 * d.c3) + 15 * (d.c4 * d.c4) + 13 * (d.c5 * d.c5) + 20 * (d.c6 * d.c6) + 6 * (d.c7 * d.c7) + 18 * (d.c8 * d.c8) + 29 * (d.c9 * d.c9) + 3 * (d.c10 * d.c10) + 23 * (d.c11 * d.c11) + 7 * (d.c1 * d.c2) + 18 * (d.c1 * d.c3) + 26 * (d.c1 * d.c4) + 19 * (d.c1 * d.c5) + 28 * (d.c1 * d.c6) + 24 * (d.c1 * d.c7) + 18 * (d.c1 * d.c8) + 23 * (d.c1 * d.c9) + 6 * (d.c1 * d.c10) + 22 * (d.c1 * d.c11) + 16 * (d.c2 * d.c3) + 24 * (d.c2 * d.c4) + 19 * (d.c2 * d.c5) + 26 * (d.c2 * d.c6) + 21 * (d.c2 * d.c7) + 19 * (d.c2 * d.c8) + 25 * (d.c2 * d.c9) + 7 * (d.c2 * d.c10) + 22 * (d.c2 * d.c11) + 17 * (d.c3 * d.c4) + 17 * (d.c3 * d.c5) + 20 * (d.c3 * d.c6) + 10 * (d.c3 * d.c7) + 23 * (d.c3 * d.c8) + 29 * (d.c3 * d.c9) + 9 * (d.c3 * d.c10) + 25 * (d.c3 * d.c11) + 28 * (d.c4 * d.c5) + 34 * (d.c4 * d.c6) + 20 * (d.c4 * d.c7) + 36 * (d.c4 * d.c8) + 46 * (d.c4 * d.c9) + 14 * (d.c4 * d.c10) + 40 * (d.c4 * d.c11) + 32 * (d.c5 * d.c6) + 21 * (d.c5 * d.c7) + 31 * (d.c5 * d.c8) + 39 * (d.c5 * d.c9) + 12 * (d.c5 * d.c10) + 34 * (d.c5 * d.c11) + 24 * (d.c6 * d.c7) + 41 * (d.c6 * d.c8) + 52 * (d.c6 * d.c9) + 16 * (d.c6 * d.c10) + 45 * (d.c6 * d.c11) + 30 * (d.c7 * d.c8) + 38 * (d.c7 * d.c9) + 12 * (d.c7 * d.c10) + 32 * (d.c7 * d.c11) + 45 * (d.c8 * d.c9) + 14 * (d.c8 * d.c10) + 40 * (d.c8 * d.c11) + 18 * (d.c9 * d.c10) + 51 * (d.c9 * d.c11) + 16 * (d.c10 * d.c11)) := by
  unfold dot12 f43PowA_1 f43PowB_1 f43AcComb_1 z42Autocorr
  cases d
  dsimp only
  grind

private theorem f43_lin_mod_1 (ac : Vec12) :
    dot12 f43PowA_1 (z42ReduceAc ac) - f43AcComb_1 ac = 43 * ((-1) * ac.c2 + (-1) * ac.c5 + (-1) * ac.c6 + (-1) * ac.c7 + (-1) * ac.c8 + (-2) * ac.c9 + (-1) * ac.c10 + (-1) * ac.c11) := by
  unfold dot12 f43PowA_1 f43AcComb_1 z42ReduceAc
  cases ac
  dsimp only
  omega

private theorem f43_full_mod_1 (d : Vec12) :
    ∃ K : Int, dot12 f43PowA_1 d * dot12 f43PowB_1 d - dot12 f43PowA_1 (z42NormSq d) = 43 * K := by
  have h1 := f43_quad_mod_1 d
  have h2 := f43_lin_mod_1 (z42Autocorr d)
  refine ⟨(2 * (d.c1 * d.c1) + 5 * (d.c2 * d.c2) + 5 * (d.c3 * d.c3) + 15 * (d.c4 * d.c4) + 13 * (d.c5 * d.c5) + 20 * (d.c6 * d.c6) + 6 * (d.c7 * d.c7) + 18 * (d.c8 * d.c8) + 29 * (d.c9 * d.c9) + 3 * (d.c10 * d.c10) + 23 * (d.c11 * d.c11) + 7 * (d.c1 * d.c2) + 18 * (d.c1 * d.c3) + 26 * (d.c1 * d.c4) + 19 * (d.c1 * d.c5) + 28 * (d.c1 * d.c6) + 24 * (d.c1 * d.c7) + 18 * (d.c1 * d.c8) + 23 * (d.c1 * d.c9) + 6 * (d.c1 * d.c10) + 22 * (d.c1 * d.c11) + 16 * (d.c2 * d.c3) + 24 * (d.c2 * d.c4) + 19 * (d.c2 * d.c5) + 26 * (d.c2 * d.c6) + 21 * (d.c2 * d.c7) + 19 * (d.c2 * d.c8) + 25 * (d.c2 * d.c9) + 7 * (d.c2 * d.c10) + 22 * (d.c2 * d.c11) + 17 * (d.c3 * d.c4) + 17 * (d.c3 * d.c5) + 20 * (d.c3 * d.c6) + 10 * (d.c3 * d.c7) + 23 * (d.c3 * d.c8) + 29 * (d.c3 * d.c9) + 9 * (d.c3 * d.c10) + 25 * (d.c3 * d.c11) + 28 * (d.c4 * d.c5) + 34 * (d.c4 * d.c6) + 20 * (d.c4 * d.c7) + 36 * (d.c4 * d.c8) + 46 * (d.c4 * d.c9) + 14 * (d.c4 * d.c10) + 40 * (d.c4 * d.c11) + 32 * (d.c5 * d.c6) + 21 * (d.c5 * d.c7) + 31 * (d.c5 * d.c8) + 39 * (d.c5 * d.c9) + 12 * (d.c5 * d.c10) + 34 * (d.c5 * d.c11) + 24 * (d.c6 * d.c7) + 41 * (d.c6 * d.c8) + 52 * (d.c6 * d.c9) + 16 * (d.c6 * d.c10) + 45 * (d.c6 * d.c11) + 30 * (d.c7 * d.c8) + 38 * (d.c7 * d.c9) + 12 * (d.c7 * d.c10) + 32 * (d.c7 * d.c11) + 45 * (d.c8 * d.c9) + 14 * (d.c8 * d.c10) + 40 * (d.c8 * d.c11) + 18 * (d.c9 * d.c10) + 51 * (d.c9 * d.c11) + 16 * (d.c10 * d.c11)) - (let ac := z42Autocorr d; (-1) * ac.c2 + (-1) * ac.c5 + (-1) * ac.c6 + (-1) * ac.c7 + (-1) * ac.c8 + (-2) * ac.c9 + (-1) * ac.c10 + (-1) * ac.c11), ?_⟩
  unfold z42NormSq
  rw [Int.mul_sub]
  dsimp only
  omega

def f43PowA_5 : Vec12 := ⟨1, 28, 10, 22, 14, 5, 11, 7, 24, 27, 25, 12⟩
def f43PowB_5 : Vec12 := ⟨1, 20, 13, 2, 40, 26, 4, 37, 9, 8, 31, 18⟩
def f43AcComb_5 (ac : Vec12) : Int := ac.c0 + 48 * ac.c1 + 23 * ac.c2 + 24 * ac.c3 + 54 * ac.c4 + 31 * ac.c5 + 15 * ac.c6 + 44 * ac.c7 + 33 * ac.c8 + 35 * ac.c9 + 56 * ac.c10 + 30 * ac.c11

private theorem f43_quad_mod_5 (d : Vec12) :
    dot12 f43PowA_5 d * dot12 f43PowB_5 d - f43AcComb_5 (z42Autocorr d) = 43 * (13 * (d.c1 * d.c1) + 3 * (d.c2 * d.c2) + 1 * (d.c3 * d.c3) + 13 * (d.c4 * d.c4) + 3 * (d.c5 * d.c5) + 1 * (d.c6 * d.c6) + 6 * (d.c7 * d.c7) + 5 * (d.c8 * d.c8) + 5 * (d.c9 * d.c9) + 18 * (d.c10 * d.c10) + 5 * (d.c11 * d.c11) + 12 * (d.c1 * d.c2) + 11 * (d.c1 * d.c3) + 32 * (d.c1 * d.c4) + 18 * (d.c1 * d.c5) + 7 * (d.c1 * d.c6) + 27 * (d.c1 * d.c7) + 16 * (d.c1 * d.c8) + 17 * (d.c1 * d.c9) + 31 * (d.c1 * d.c10) + 16 * (d.c1 * d.c11) + 6 * (d.c2 * d.c3) + 13 * (d.c2 * d.c4) + 7 * (d.c2 * d.c5) + 3 * (d.c2 * d.c6) + 10 * (d.c2 * d.c7) + 9 * (d.c2 * d.c8) + 9 * (d.c2 * d.c9) + 14 * (d.c2 * d.c10) + 7 * (d.c2 * d.c11) + 20 * (d.c3 * d.c4) + 13 * (d.c3 * d.c5) + 2 * (d.c3 * d.c6) + 18 * (d.c3 * d.c7) + 5 * (d.c3 * d.c8) + 5 * (d.c3 * d.c9) + 16 * (d.c3 * d.c10) + 9 * (d.c3 * d.c11) + 12 * (d.c4 * d.c5) + 11 * (d.c4 * d.c6) + 18 * (d.c4 * d.c7) + 24 * (d.c4 * d.c8) + 27 * (d.c4 * d.c9) + 33 * (d.c4 * d.c10) + 16 * (d.c4 * d.c11) + 6 * (d.c5 * d.c6) + 8 * (d.c5 * d.c7) + 15 * (d.c5 * d.c8) + 16 * (d.c5 * d.c9) + 18 * (d.c5 * d.c10) + 9 * (d.c5 * d.c11) + 9 * (d.c6 * d.c7) + 4 * (d.c6 * d.c8) + 4 * (d.c6 * d.c9) + 9 * (d.c6 * d.c10) + 5 * (d.c6 * d.c11) + 21 * (d.c7 * d.c8) + 24 * (d.c7 * d.c9) + 26 * (d.c7 * d.c10) + 12 * (d.c7 * d.c11) + 9 * (d.c8 * d.c9) + 22 * (d.c8 * d.c10) + 12 * (d.c8 * d.c11) + 23 * (d.c9 * d.c10) + 13 * (d.c9 * d.c11) + 18 * (d.c10 * d.c11)) := by
  unfold dot12 f43PowA_5 f43PowB_5 f43AcComb_5 z42Autocorr
  cases d
  dsimp only
  grind

private theorem f43_lin_mod_5 (ac : Vec12) :
    dot12 f43PowA_5 (z42ReduceAc ac) - f43AcComb_5 ac = 43 * ((-1) * ac.c2 + (-1) * ac.c4 + (-1) * ac.c5 + (-1) * ac.c7 + (-1) * ac.c9 + (-1) * ac.c10 + (-1) * ac.c11) := by
  unfold dot12 f43PowA_5 f43AcComb_5 z42ReduceAc
  cases ac
  dsimp only
  omega

private theorem f43_full_mod_5 (d : Vec12) :
    ∃ K : Int, dot12 f43PowA_5 d * dot12 f43PowB_5 d - dot12 f43PowA_5 (z42NormSq d) = 43 * K := by
  have h1 := f43_quad_mod_5 d
  have h2 := f43_lin_mod_5 (z42Autocorr d)
  refine ⟨(13 * (d.c1 * d.c1) + 3 * (d.c2 * d.c2) + 1 * (d.c3 * d.c3) + 13 * (d.c4 * d.c4) + 3 * (d.c5 * d.c5) + 1 * (d.c6 * d.c6) + 6 * (d.c7 * d.c7) + 5 * (d.c8 * d.c8) + 5 * (d.c9 * d.c9) + 18 * (d.c10 * d.c10) + 5 * (d.c11 * d.c11) + 12 * (d.c1 * d.c2) + 11 * (d.c1 * d.c3) + 32 * (d.c1 * d.c4) + 18 * (d.c1 * d.c5) + 7 * (d.c1 * d.c6) + 27 * (d.c1 * d.c7) + 16 * (d.c1 * d.c8) + 17 * (d.c1 * d.c9) + 31 * (d.c1 * d.c10) + 16 * (d.c1 * d.c11) + 6 * (d.c2 * d.c3) + 13 * (d.c2 * d.c4) + 7 * (d.c2 * d.c5) + 3 * (d.c2 * d.c6) + 10 * (d.c2 * d.c7) + 9 * (d.c2 * d.c8) + 9 * (d.c2 * d.c9) + 14 * (d.c2 * d.c10) + 7 * (d.c2 * d.c11) + 20 * (d.c3 * d.c4) + 13 * (d.c3 * d.c5) + 2 * (d.c3 * d.c6) + 18 * (d.c3 * d.c7) + 5 * (d.c3 * d.c8) + 5 * (d.c3 * d.c9) + 16 * (d.c3 * d.c10) + 9 * (d.c3 * d.c11) + 12 * (d.c4 * d.c5) + 11 * (d.c4 * d.c6) + 18 * (d.c4 * d.c7) + 24 * (d.c4 * d.c8) + 27 * (d.c4 * d.c9) + 33 * (d.c4 * d.c10) + 16 * (d.c4 * d.c11) + 6 * (d.c5 * d.c6) + 8 * (d.c5 * d.c7) + 15 * (d.c5 * d.c8) + 16 * (d.c5 * d.c9) + 18 * (d.c5 * d.c10) + 9 * (d.c5 * d.c11) + 9 * (d.c6 * d.c7) + 4 * (d.c6 * d.c8) + 4 * (d.c6 * d.c9) + 9 * (d.c6 * d.c10) + 5 * (d.c6 * d.c11) + 21 * (d.c7 * d.c8) + 24 * (d.c7 * d.c9) + 26 * (d.c7 * d.c10) + 12 * (d.c7 * d.c11) + 9 * (d.c8 * d.c9) + 22 * (d.c8 * d.c10) + 12 * (d.c8 * d.c11) + 23 * (d.c9 * d.c10) + 13 * (d.c9 * d.c11) + 18 * (d.c10 * d.c11)) - (let ac := z42Autocorr d; (-1) * ac.c2 + (-1) * ac.c4 + (-1) * ac.c5 + (-1) * ac.c7 + (-1) * ac.c9 + (-1) * ac.c10 + (-1) * ac.c11), ?_⟩
  unfold z42NormSq
  rw [Int.mul_sub]
  dsimp only
  omega

def f43PowA_11 : Vec12 := ⟨1, 30, 40, 39, 9, 12, 16, 7, 38, 22, 15, 20⟩
def f43PowB_11 : Vec12 := ⟨1, 33, 14, 32, 24, 18, 35, 37, 17, 2, 23, 28⟩
def f43AcComb_11 (ac : Vec12) : Int := ac.c0 + 63 * ac.c1 + 54 * ac.c2 + 71 * ac.c3 + 33 * ac.c4 + 30 * ac.c5 + 51 * ac.c6 + 44 * ac.c7 + 55 * ac.c8 + 24 * ac.c9 + 38 * ac.c10 + 48 * ac.c11

private theorem f43_quad_mod_11 (d : Vec12) :
    dot12 f43PowA_11 d * dot12 f43PowB_11 d - f43AcComb_11 (z42Autocorr d) = 43 * (23 * (d.c1 * d.c1) + 13 * (d.c2 * d.c2) + 29 * (d.c3 * d.c3) + 5 * (d.c4 * d.c4) + 5 * (d.c5 * d.c5) + 13 * (d.c6 * d.c6) + 6 * (d.c7 * d.c7) + 15 * (d.c8 * d.c8) + 1 * (d.c9 * d.c9) + 8 * (d.c10 * d.c10) + 13 * (d.c11 * d.c11) + 39 * (d.c1 * d.c2) + 51 * (d.c1 * d.c3) + 22 * (d.c1 * d.c4) + 21 * (d.c1 * d.c5) + 36 * (d.c1 * d.c6) + 30 * (d.c1 * d.c7) + 40 * (d.c1 * d.c8) + 17 * (d.c1 * d.c9) + 27 * (d.c1 * d.c10) + 34 * (d.c1 * d.c11) + 41 * (d.c2 * d.c3) + 24 * (d.c2 * d.c4) + 19 * (d.c2 * d.c5) + 37 * (d.c2 * d.c6) + 36 * (d.c2 * d.c7) + 27 * (d.c2 * d.c8) + 8 * (d.c2 * d.c9) + 25 * (d.c2 * d.c10) + 32 * (d.c2 * d.c11) + 27 * (d.c3 * d.c4) + 24 * (d.c3 * d.c5) + 42 * (d.c3 * d.c6) + 38 * (d.c3 * d.c7) + 43 * (d.c3 * d.c8) + 17 * (d.c3 * d.c9) + 31 * (d.c3 * d.c10) + 39 * (d.c3 * d.c11) + 9 * (d.c4 * d.c5) + 15 * (d.c4 * d.c6) + 10 * (d.c4 * d.c7) + 24 * (d.c4 * d.c8) + 12 * (d.c4 * d.c9) + 12 * (d.c4 * d.c10) + 16 * (d.c4 * d.c11) + 15 * (d.c5 * d.c6) + 12 * (d.c5 * d.c7) + 19 * (d.c5 * d.c8) + 9 * (d.c5 * d.c9) + 12 * (d.c5 * d.c10) + 15 * (d.c5 * d.c11) + 18 * (d.c6 * d.c7) + 36 * (d.c6 * d.c8) + 17 * (d.c6 * d.c9) + 20 * (d.c6 * d.c10) + 26 * (d.c6 * d.c11) + 34 * (d.c7 * d.c8) + 18 * (d.c7 * d.c9) + 15 * (d.c7 * d.c10) + 21 * (d.c7 * d.c11) + 9 * (d.c8 * d.c9) + 25 * (d.c8 * d.c10) + 31 * (d.c8 * d.c11) + 11 * (d.c9 * d.c10) + 14 * (d.c9 * d.c11) + 19 * (d.c10 * d.c11)) := by
  unfold dot12 f43PowA_11 f43PowB_11 f43AcComb_11 z42Autocorr
  cases d
  dsimp only
  grind

private theorem f43_lin_mod_11 (ac : Vec12) :
    dot12 f43PowA_11 (z42ReduceAc ac) - f43AcComb_11 ac = 43 * (1 * ac.c1 + (-1) * ac.c2 + (-1) * ac.c3 + (-1) * ac.c6 + (-1) * ac.c7 + 1 * ac.c8 + (-1) * ac.c9 + (-1) * ac.c10 + (-1) * ac.c11) := by
  unfold dot12 f43PowA_11 f43AcComb_11 z42ReduceAc
  cases ac
  dsimp only
  omega

private theorem f43_full_mod_11 (d : Vec12) :
    ∃ K : Int, dot12 f43PowA_11 d * dot12 f43PowB_11 d - dot12 f43PowA_11 (z42NormSq d) = 43 * K := by
  have h1 := f43_quad_mod_11 d
  have h2 := f43_lin_mod_11 (z42Autocorr d)
  refine ⟨(23 * (d.c1 * d.c1) + 13 * (d.c2 * d.c2) + 29 * (d.c3 * d.c3) + 5 * (d.c4 * d.c4) + 5 * (d.c5 * d.c5) + 13 * (d.c6 * d.c6) + 6 * (d.c7 * d.c7) + 15 * (d.c8 * d.c8) + 1 * (d.c9 * d.c9) + 8 * (d.c10 * d.c10) + 13 * (d.c11 * d.c11) + 39 * (d.c1 * d.c2) + 51 * (d.c1 * d.c3) + 22 * (d.c1 * d.c4) + 21 * (d.c1 * d.c5) + 36 * (d.c1 * d.c6) + 30 * (d.c1 * d.c7) + 40 * (d.c1 * d.c8) + 17 * (d.c1 * d.c9) + 27 * (d.c1 * d.c10) + 34 * (d.c1 * d.c11) + 41 * (d.c2 * d.c3) + 24 * (d.c2 * d.c4) + 19 * (d.c2 * d.c5) + 37 * (d.c2 * d.c6) + 36 * (d.c2 * d.c7) + 27 * (d.c2 * d.c8) + 8 * (d.c2 * d.c9) + 25 * (d.c2 * d.c10) + 32 * (d.c2 * d.c11) + 27 * (d.c3 * d.c4) + 24 * (d.c3 * d.c5) + 42 * (d.c3 * d.c6) + 38 * (d.c3 * d.c7) + 43 * (d.c3 * d.c8) + 17 * (d.c3 * d.c9) + 31 * (d.c3 * d.c10) + 39 * (d.c3 * d.c11) + 9 * (d.c4 * d.c5) + 15 * (d.c4 * d.c6) + 10 * (d.c4 * d.c7) + 24 * (d.c4 * d.c8) + 12 * (d.c4 * d.c9) + 12 * (d.c4 * d.c10) + 16 * (d.c4 * d.c11) + 15 * (d.c5 * d.c6) + 12 * (d.c5 * d.c7) + 19 * (d.c5 * d.c8) + 9 * (d.c5 * d.c9) + 12 * (d.c5 * d.c10) + 15 * (d.c5 * d.c11) + 18 * (d.c6 * d.c7) + 36 * (d.c6 * d.c8) + 17 * (d.c6 * d.c9) + 20 * (d.c6 * d.c10) + 26 * (d.c6 * d.c11) + 34 * (d.c7 * d.c8) + 18 * (d.c7 * d.c9) + 15 * (d.c7 * d.c10) + 21 * (d.c7 * d.c11) + 9 * (d.c8 * d.c9) + 25 * (d.c8 * d.c10) + 31 * (d.c8 * d.c11) + 11 * (d.c9 * d.c10) + 14 * (d.c9 * d.c11) + 19 * (d.c10 * d.c11)) - (let ac := z42Autocorr d; 1 * ac.c1 + (-1) * ac.c2 + (-1) * ac.c3 + (-1) * ac.c6 + (-1) * ac.c7 + 1 * ac.c8 + (-1) * ac.c9 + (-1) * ac.c10 + (-1) * ac.c11), ?_⟩
  unfold z42NormSq
  rw [Int.mul_sub]
  dsimp only
  omega


def eval43Nat (p d : Vec12) : Nat :=
  (dot12 p d % 43).toNat

def passF43Pair (a b d : Vec12) : Bool :=
  (eval43Nat a d * eval43Nat b d) % 43 == 6

private theorem int_toNat_mul_mod43 (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : (a * b) % 43 = 6) : (a.toNat * b.toNat) % 43 = 6 := by
  have h : (((a.toNat * b.toNat) % 43 : Nat) : Int) = (6 : Nat) := by
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
    exact hm
  exact Int.ofNat.inj h

/-- Universal `F_43` cyclotomic evaluation homomorphism for all 3 split conjugate pairs of `Phi_42(x)`. -/
theorem z42_eval43_homomorphism_universal (d : Vec12) (h : z42IsUnit7 d = true) :
    passF43Pair f43PowA_1 f43PowB_1 d = true ∧
    passF43Pair f43PowA_5 f43PowB_5 d = true ∧
    passF43Pair f43PowA_11 f43PowB_11 d = true := by
  unfold z42IsUnit7 z42IsUnitTarget at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩, hc9⟩, hc10⟩, hc11⟩
  have hnorm_eval : ∀ p : Vec12, p.c0 = 1 → dot12 p (z42NormSq d) = 49 := by
    intro p hp0
    unfold dot12
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hp0]
    omega
  have mk_pair : ∀ (p q : Vec12) (hp0 : p.c0 = 1),
      (∃ K : Int, dot12 p d * dot12 q d - dot12 p (z42NormSq d) = 43 * K) →
      passF43Pair p q d = true := by
    intro p q hp0 ⟨K, hdiff⟩
    have h49 := hnorm_eval p hp0
    have hmod_int : (dot12 p d * dot12 q d) % 43 = 6 := by omega
    have hmod_mul : ((dot12 p d % 43) * (dot12 q d % 43)) % 43 = 6 := by
      rw [← Int.mul_emod]
      exact hmod_int
    unfold passF43Pair eval43Nat
    simp only [beq_iff_eq]
    exact int_toNat_mul_mod43 _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_nonneg _ (by decide)) hmod_mul
  exact ⟨mk_pair f43PowA_1 f43PowB_1 rfl (f43_full_mod_1 d),
         mk_pair f43PowA_5 f43PowB_5 rfl (f43_full_mod_5 d),
         mk_pair f43PowA_11 f43PowB_11 rfl (f43_full_mod_11 d)⟩

/-- Verbatim 449 original `Z[zeta_42]/49` vertex vectors of `G449`, chunked `15 x <=32` for `O(1)` depth. -/
def g449OrigChunks : Array (Array Vec12) := #[
  #[
    ⟨-77, -28, 28, 35, 7, -56, -42, 42, 63, 21, -21, -70⟩, ⟨-77, -28, 28, 35, 56, -56, -42, 42, 63, 21, -21, -70⟩,
    ⟨-70, -49, 14, 35, 49, -28, -49, 21, 42, 49, 14, -56⟩, ⟨-70, -49, 14, 84, 49, -28, -49, 21, 42, 49, -35, -56⟩,
    ⟨-63, -21, 0, 35, 42, 0, -56, 0, 21, 28, 0, -42⟩, ⟨-63, -21, 49, 84, 42, -49, -56, 49, 70, 28, -49, -91⟩,
    ⟨-63, 28, 49, 35, -7, -49, -7, 49, 21, -21, -49, -42⟩, ⟨-56, -42, -14, 35, 35, -21, -14, 28, 49, 56, -14, -28⟩,
    ⟨-56, -42, 35, 35, -14, -21, -14, 28, 49, 7, -14, -28⟩, ⟨-56, -42, 35, 35, 35, -21, -14, 28, 49, 7, -14, -28⟩,
    ⟨-56, 7, 35, 35, -14, -21, -14, 28, 0, 7, -14, -28⟩, ⟨-56, 7, 35, 35, -14, -21, -14, 28, 49, 7, -14, -28⟩,
    ⟨-56, 7, 35, 35, 35, -21, -14, 28, 0, 7, -14, -28⟩, ⟨-49, -14, -28, -14, 28, 7, -21, 7, 28, 35, 21, -14⟩,
    ⟨-49, -14, -28, 35, 28, -42, -21, 7, 28, 35, -28, -14⟩, ⟨-49, -14, -28, 35, 28, 7, -21, 7, 28, 35, -28, -14⟩,
    ⟨-49, -14, -28, 35, 28, 7, -21, 7, 28, 35, 21, -14⟩, ⟨-49, -14, 21, 35, -21, -42, -21, 56, 28, -14, -28, -14⟩,
    ⟨-49, -14, 21, 35, -21, -42, -21, 56, 28, 35, -28, -14⟩, ⟨-49, -14, 21, 35, 28, -42, -21, 7, 28, -14, -28, -63⟩,
    ⟨-49, -14, 21, 35, 28, -42, -21, 7, 28, -14, -28, -14⟩, ⟨-49, -14, 21, 35, 28, -42, -21, 7, 28, 35, -28, -63⟩,
    ⟨-49, -14, 21, 35, 28, -42, -21, 7, 28, 35, -28, -14⟩, ⟨-49, -14, 21, 35, 28, -42, -21, 56, 28, -14, -28, -63⟩,
    ⟨-49, -14, 21, 35, 28, -42, -21, 56, 28, -14, -28, -14⟩, ⟨-49, -14, 21, 35, 28, -42, -21, 56, 28, 35, -28, -63⟩,
    ⟨-49, -14, 21, 35, 28, -42, -21, 56, 28, 35, -28, -14⟩, ⟨-49, -14, 21, 35, 28, 7, -21, 7, 28, -14, -28, -14⟩,
    ⟨-49, -14, 21, 35, 28, 7, -21, 7, 28, 35, -28, -14⟩, ⟨-49, -14, 70, 35, -21, -42, -21, 56, 28, -14, -28, -14⟩,
    ⟨-49, -14, 70, 35, 28, -42, -21, 56, 28, -14, -28, -63⟩, ⟨-42, -35, 7, 35, 21, -63, -28, 35, 56, 14, -42, -49⟩
  ],
  #[
    ⟨-42, -35, 7, 35, 21, -14, -28, -14, 7, 14, 7, -49⟩, ⟨-42, -35, 7, 35, 21, -14, -28, -14, 7, 14, 7, 0⟩,
    ⟨-42, -35, 7, 35, 21, -14, -28, -14, 56, 14, 7, -49⟩, ⟨-42, -35, 7, 35, 21, -14, -28, -14, 56, 14, 7, 0⟩,
    ⟨-42, -35, 7, 35, 21, -14, -28, 35, 7, 14, 7, -49⟩, ⟨-42, -35, 7, 35, 21, -14, -28, 35, 7, 14, 7, 0⟩,
    ⟨-42, -35, 7, 35, 21, -14, -28, 35, 56, 14, -42, -49⟩, ⟨-42, -35, 7, 35, 21, -14, -28, 35, 56, 14, 7, -49⟩,
    ⟨-42, -35, 7, 35, 21, -14, -28, 35, 56, 14, 7, 0⟩, ⟨-42, -35, 56, 35, 21, -63, -28, 35, 56, 14, -42, -49⟩,
    ⟨-42, -35, 56, 35, 21, -14, -28, 35, 56, 14, -42, -49⟩, ⟨-42, 14, 7, -14, -28, -14, -28, 35, 7, 14, 7, 0⟩,
    ⟨-42, 14, 7, -14, -28, -14, 21, 35, 7, 14, 7, 0⟩, ⟨-42, 14, 7, -14, 21, -14, -28, 35, 7, 14, 7, 0⟩,
    ⟨-42, 14, 7, 35, -28, -14, -28, 35, 7, 14, -42, 0⟩, ⟨-42, 14, 7, 35, 21, -14, -28, 35, 7, 14, -42, -49⟩,
    ⟨-42, 14, 7, 35, 21, -14, -28, 35, 7, 14, -42, 0⟩, ⟨-42, 14, 7, 35, 21, -14, -28, 35, 7, 14, 7, -49⟩,
    ⟨-42, 14, 7, 35, 21, -14, -28, 35, 7, 14, 7, 0⟩, ⟨-35, -56, -7, 35, 14, -35, -35, 14, 35, 42, -7, -35⟩,
    ⟨-35, -56, -7, 35, 14, -35, -35, 14, 84, 42, -7, -35⟩, ⟨-35, -56, -7, 35, 63, -35, -35, 14, 35, 42, -7, -35⟩,
    ⟨-35, -56, 42, 35, 14, -35, -35, 14, 35, -7, -7, -35⟩, ⟨-35, -7, -7, -14, -35, 14, 14, 14, -14, -7, -7, 14⟩,
    ⟨-35, -7, -7, -14, 14, 14, 14, 14, -14, -7, -7, 14⟩, ⟨-35, -7, -7, -14, 14, 14, 14, 14, -14, -7, 42, 14⟩,
    ⟨-35, -7, -7, 35, 14, -35, -35, 14, -14, 42, -7, -35⟩, ⟨-35, -7, -7, 35, 14, -35, -35, 14, 35, -7, -7, -35⟩,
    ⟨-35, -7, -7, 35, 14, -35, -35, 14, 35, 42, -56, -35⟩, ⟨-35, -7, -7, 35, 14, -35, -35, 14, 35, 42, -7, -35⟩,
    ⟨-35, -7, -7, 35, 14, 14, -35, 14, 35, 42, -7, -35⟩, ⟨-35, -7, -7, 35, 63, -35, -35, 14, 35, 42, -7, -35⟩
  ],
  #[
    ⟨-35, -7, 42, 35, 14, -35, -35, 14, 35, -7, -56, -35⟩, ⟨-35, -7, 42, 35, 14, -35, -35, 14, 35, -7, -7, -35⟩,
    ⟨-35, -7, 42, 35, 14, -35, -35, 14, 35, 42, -7, -35⟩, ⟨-35, -7, 42, 35, 14, -35, -35, 63, 35, -7, -56, -35⟩,
    ⟨-35, -7, 42, 35, 14, -35, -35, 63, 35, -7, -7, -35⟩, ⟨-35, -7, 42, 35, 14, -35, 14, 14, 35, -7, -56, -35⟩,
    ⟨-35, -7, 42, 35, 14, -35, 14, 14, 35, -7, -7, -35⟩, ⟨-35, -7, 42, 35, 14, 14, -35, 14, 35, -7, -7, -35⟩,
    ⟨-35, -7, 42, 84, 14, -35, -35, 14, 35, -7, -56, -35⟩, ⟨-28, -28, -21, -14, 7, -7, -42, -7, 14, 21, 28, -21⟩,
    ⟨-28, -28, -21, -14, 7, -7, 7, -7, 14, 21, 28, -21⟩, ⟨-28, -28, -21, -14, 7, -7, 7, -7, 14, 21, 28, 28⟩,
    ⟨-28, -28, -21, -14, 56, -7, -42, -7, 14, 21, 28, -21⟩, ⟨-28, -28, -21, -14, 56, -7, 7, -7, 14, 21, 28, -21⟩,
    ⟨-28, -28, -21, 35, 7, -7, -42, -7, 14, 21, -21, -21⟩, ⟨-28, -28, -21, 35, 7, -7, -42, -7, 14, 21, 28, -21⟩,
    ⟨-28, -28, -21, 35, 7, -7, 7, -7, 14, 21, -21, -21⟩, ⟨-28, -28, -21, 35, 7, -7, 7, 42, 14, 21, -21, -21⟩,
    ⟨-28, -28, -21, 35, 56, -7, -42, -7, 14, 21, 28, -21⟩, ⟨-28, -28, 28, 35, 7, -56, -42, -7, 63, 21, -21, -21⟩,
    ⟨-28, -28, 28, 35, 7, -7, -42, -7, 14, 21, -21, -21⟩, ⟨-28, -28, 28, 35, 7, -7, -42, -7, 63, 21, -21, -21⟩,
    ⟨-28, -28, 28, 35, 7, -7, -42, 42, 14, 21, -21, -21⟩, ⟨-28, -28, 28, 35, 7, -7, -42, 42, 63, 21, -21, -21⟩,
    ⟨-28, -28, 28, 35, 7, -7, 7, -7, 14, -28, -21, -21⟩, ⟨-28, -28, 28, 35, 7, -7, 7, -7, 14, 21, -21, -21⟩,
    ⟨-28, 21, -21, 35, 7, -7, 7, -7, 14, 21, -21, -21⟩, ⟨-28, 21, -21, 35, 7, -7, 7, 42, 14, 21, -21, -21⟩,
    ⟨-28, 21, 28, -14, -42, -7, 7, 42, 14, -28, -21, -21⟩, ⟨-28, 21, 28, -14, -42, -7, 7, 42, 14, -28, -21, 28⟩,
    ⟨-28, 21, 28, -14, 7, -7, 7, 42, 14, -28, -21, -21⟩, ⟨-28, 21, 28, 35, 7, -7, -42, -7, 14, 21, -21, -21⟩
  ],
  #[
    ⟨-28, 21, 28, 35, 7, -7, -42, 42, 14, 21, -21, -21⟩, ⟨-28, 21, 28, 35, 7, -7, 7, -7, 14, -28, -21, -21⟩,
    ⟨-28, 21, 28, 35, 7, -7, 7, -7, 14, 21, -21, -21⟩, ⟨-28, 21, 28, 35, 7, -7, 7, 42, 14, -28, -21, -21⟩,
    ⟨-28, 21, 28, 35, 7, -7, 7, 42, 14, 21, -21, -21⟩, ⟨-21, -49, 14, -14, 0, -28, 0, 21, 42, 0, 14, -7⟩,
    ⟨-21, -49, 14, 35, 49, -28, -49, -28, 42, 49, 14, -56⟩, ⟨-21, 0, -35, -14, 0, 21, 0, -28, -7, 0, 14, -7⟩,
    ⟨-21, 0, -35, -14, 0, 21, 0, 21, -7, 0, 14, -7⟩, ⟨-21, 0, -35, -14, 0, 21, 0, 21, -7, 49, 14, -7⟩,
    ⟨-21, 0, 14, -14, 0, -28, 0, -28, -7, 0, 14, -7⟩, ⟨-21, 0, 14, -14, 0, -28, 0, 21, -7, 0, -35, -7⟩,
    ⟨-21, 0, 14, -14, 0, -28, 0, 21, -7, 0, 14, -7⟩, ⟨-21, 0, 14, -14, 0, -28, 0, 21, 42, 0, -35, -7⟩,
    ⟨-21, 0, 14, -14, 0, -28, 0, 21, 42, 0, 14, -7⟩, ⟨-21, 0, 14, -14, 0, 21, 0, 21, -7, -49, 14, -7⟩,
    ⟨-21, 0, 14, -14, 0, 21, 0, 21, -7, 0, -35, -7⟩, ⟨-21, 0, 14, -14, 0, 21, 0, 21, -7, 0, 14, -7⟩,
    ⟨-21, 0, 14, 35, -49, -28, 0, 21, 42, 0, -35, -7⟩, ⟨-21, 0, 14, 35, 0, -28, -49, 21, -7, 0, -35, -7⟩,
    ⟨-21, 0, 14, 35, 0, -28, -49, 21, 42, 0, -35, -56⟩, ⟨-21, 0, 14, 35, 0, -28, 0, 21, -7, 0, -35, -7⟩,
    ⟨-21, 0, 14, 35, 0, -28, 0, 21, 42, 0, -35, -56⟩, ⟨-21, 0, 14, 35, 0, -28, 0, 21, 42, 0, -35, -7⟩,
    ⟨-21, 0, 14, 35, 0, -28, 0, 21, 42, 0, 14, -7⟩, ⟨-21, 0, 14, 35, 0, 21, 0, 21, -7, 0, -35, -7⟩,
    ⟨-21, 0, 14, 35, 0, 21, 0, 21, -7, 0, 14, -7⟩, ⟨-21, 0, 14, 35, 49, -28, 0, 21, 42, 0, -35, -56⟩,
    ⟨-21, 49, 14, -14, 0, -28, 0, 21, -7, 0, 14, -7⟩, ⟨-21, 49, 14, 35, 0, -28, 0, 21, -7, 0, -35, -7⟩,
    ⟨-14, -21, -49, -14, -7, 0, -7, 0, 21, 28, 0, 7⟩, ⟨-14, -21, -49, 35, -7, 0, -7, 0, 21, 28, 0, 7⟩
  ],
  #[
    ⟨-14, -21, 0, -14, -7, 0, -7, 0, -28, -21, 0, 7⟩, ⟨-14, -21, 0, -14, -7, 0, -7, 0, -28, 28, 0, 7⟩,
    ⟨-14, -21, 0, -14, -7, 0, -7, 0, 21, -21, 0, 7⟩, ⟨-14, -21, 0, -14, -7, 0, -7, 0, 21, -21, 49, 7⟩,
    ⟨-14, -21, 0, -14, -7, 0, -7, 0, 21, 28, 0, 7⟩, ⟨-14, -21, 0, -14, -7, 0, -7, 0, 21, 28, 49, 7⟩,
    ⟨-14, -21, 0, -14, -7, 0, -7, 49, 21, -21, 0, 7⟩, ⟨-14, -21, 0, -14, -7, 0, 42, 0, 21, -21, 0, 7⟩,
    ⟨-14, -21, 0, -14, 42, 0, -7, 0, 21, 28, 0, -42⟩, ⟨-14, -21, 0, -14, 42, 0, -7, 0, 21, 28, 0, 7⟩,
    ⟨-14, -21, 0, -14, 42, 0, -7, 0, 21, 28, 49, -42⟩, ⟨-14, -21, 0, 35, -7, 0, -7, 0, 21, -21, 0, 7⟩,
    ⟨-14, -21, 0, 35, -7, 0, -7, 0, 21, 28, -49, 7⟩, ⟨-14, -21, 0, 35, -7, 0, -7, 0, 21, 28, 0, -42⟩,
    ⟨-14, -21, 0, 35, -7, 0, -7, 0, 21, 28, 0, 7⟩, ⟨-14, -21, 0, 35, 42, -49, -56, 0, 21, 28, 0, -42⟩,
    ⟨-14, -21, 0, 35, 42, -49, -7, 0, 21, 28, 0, -42⟩, ⟨-14, -21, 0, 35, 42, 0, -56, 0, 21, 28, 0, -42⟩,
    ⟨-14, -21, 0, 35, 42, 0, -7, 0, 21, -21, 0, -42⟩, ⟨-14, -21, 0, 35, 42, 0, -7, 0, 21, 28, -49, -42⟩,
    ⟨-14, -21, 0, 35, 42, 0, -7, 0, 21, 28, 0, -42⟩, ⟨-14, -21, 0, 35, 42, 0, -7, 0, 21, 28, 0, 7⟩,
    ⟨-14, -21, 49, -14, -7, 0, -7, 0, 21, -21, 0, 7⟩, ⟨-14, -21, 49, 35, -7, 0, -7, 0, 21, -21, 0, 7⟩,
    ⟨-14, 28, -49, -14, -7, 0, -7, 0, -28, 28, 0, 7⟩, ⟨-14, 28, 0, -14, -7, 0, -7, 0, -28, -21, 0, 7⟩,
    ⟨-14, 28, 0, -14, -7, 0, -7, 0, -28, 28, 0, 7⟩, ⟨-14, 28, 0, -14, -7, 0, -7, 0, 21, -21, 0, 7⟩,
    ⟨-14, 28, 0, -14, -7, 0, -7, 0, 21, 28, 0, 7⟩, ⟨-14, 28, 0, -14, -7, 0, -7, 49, -28, -21, 0, 7⟩,
    ⟨-14, 28, 0, -14, -7, 0, 42, 0, -28, -21, 0, 7⟩, ⟨-14, 28, 0, 35, -7, 0, -7, 0, -28, 28, 0, 7⟩
  ],
  #[
    ⟨-14, 28, 49, 35, -7, -49, -7, 49, 21, -21, -49, -42⟩, ⟨-7, -42, -14, -14, -14, 28, -14, -21, 0, 7, 35, 21⟩,
    ⟨-7, -42, -14, -14, 35, 28, -14, -21, 0, 7, 35, -28⟩, ⟨-7, -42, -14, -14, 35, 28, -14, -21, 0, 7, 35, 21⟩,
    ⟨-7, -42, -14, 35, 35, -21, -14, -21, 49, 7, -14, -28⟩, ⟨-7, -42, -14, 35, 35, -21, -14, -21, 49, 56, -14, -28⟩,
    ⟨-7, -42, 35, 35, 35, -21, -14, -21, 49, 7, -14, -28⟩, ⟨-7, 7, -14, -14, -14, -21, -14, -21, 0, 7, -14, 21⟩,
    ⟨-7, 7, -14, -14, -14, -21, -14, -21, 0, 7, 35, 21⟩, ⟨-7, 7, -14, -14, -14, -21, -14, 28, 0, 7, -14, -28⟩,
    ⟨-7, 7, -14, -14, -14, -21, -14, 28, 0, 7, -14, 21⟩, ⟨-7, 7, -14, -14, -14, -21, 35, 28, 0, 7, -14, 21⟩,
    ⟨-7, 7, -14, -14, -14, 28, -14, -21, 0, 7, -14, 21⟩, ⟨-7, 7, -14, -14, -14, 28, -14, -21, 0, 7, 35, 21⟩,
    ⟨-7, 7, -14, -14, -14, 28, -14, 28, 0, 7, -14, 21⟩, ⟨-7, 7, -14, -14, -14, 28, 35, 28, 0, 7, -14, 21⟩,
    ⟨-7, 7, -14, -14, 35, -21, -14, -21, 0, 7, 35, -28⟩, ⟨-7, 7, -14, -14, 35, 28, -14, -21, 0, 7, 35, -28⟩,
    ⟨-7, 7, -14, 35, -14, -21, -14, -21, 0, 7, -14, 21⟩, ⟨-7, 7, -14, 35, -14, -21, -14, 28, 0, 7, -14, -28⟩,
    ⟨-7, 7, -14, 35, -14, -21, -14, 28, 0, 7, -14, 21⟩, ⟨-7, 7, -14, 35, 35, -21, -14, -21, 0, 7, -14, -28⟩,
    ⟨-7, 7, -14, 35, 35, -21, -14, 28, 0, 7, -14, -28⟩, ⟨-7, 7, 35, -14, -14, -21, -14, 28, 0, -42, -14, -28⟩,
    ⟨-7, 7, 35, -14, -14, -21, -14, 28, 0, -42, -14, 21⟩, ⟨-7, 7, 35, -14, -14, -21, -14, 28, 0, 7, -14, -28⟩,
    ⟨-7, 7, 35, -14, -14, -21, 35, 28, 0, -42, -14, 21⟩, ⟨-7, 7, 35, 35, -14, -21, -14, 28, 0, 7, -14, -28⟩,
    ⟨-7, 7, 35, 35, -14, -21, -14, 28, 49, 7, -14, -28⟩, ⟨-7, 7, 35, 35, 35, -21, -14, -21, 0, 7, -14, -28⟩,
    ⟨-7, 7, 35, 35, 35, -21, -14, 28, 0, 7, -14, -28⟩, ⟨0, -14, -28, -14, -21, 7, -21, 7, -21, -14, 21, 35⟩
  ],
  #[
    ⟨0, -14, -28, -14, -21, 7, -21, 7, -21, 35, 21, 35⟩, ⟨0, -14, -28, -14, -21, 7, 28, 7, -21, -14, 21, 35⟩,
    ⟨0, -14, -28, -14, 28, 7, -21, -42, -21, 35, 21, -14⟩, ⟨0, -14, -28, -14, 28, 7, -21, -42, 28, 35, 21, -14⟩,
    ⟨0, -14, -28, -14, 28, 7, -21, 7, -21, -14, 21, -14⟩, ⟨0, -14, -28, -14, 28, 7, -21, 7, -21, 35, 21, -14⟩,
    ⟨0, -14, -28, -14, 28, 7, -21, 7, 28, 35, 21, -14⟩, ⟨0, -14, -28, -14, 28, 7, 28, 7, -21, -14, 21, -14⟩,
    ⟨0, -14, -28, 35, 28, -42, -21, 7, 28, 35, -28, -14⟩, ⟨0, -14, -28, 35, 28, 7, -21, -42, -21, 35, 21, -14⟩,
    ⟨0, -14, -28, 35, 28, 7, -21, -42, 28, 35, -28, -14⟩, ⟨0, -14, -28, 35, 28, 7, -21, -42, 28, 35, 21, -14⟩,
    ⟨0, -14, -28, 35, 28, 7, -21, 7, 28, 35, -28, -14⟩, ⟨0, -14, 21, -14, -21, 7, -21, 7, -21, -14, 21, -14⟩,
    ⟨0, -14, 21, -14, -21, 7, -21, 7, -21, -14, 21, 35⟩, ⟨0, -14, 21, -14, -21, 7, -21, 7, 28, -14, 21, -14⟩,
    ⟨0, -14, 21, -14, -21, 7, -21, 7, 28, -14, 21, 35⟩, ⟨0, -14, 21, -14, -21, 7, 28, 7, -21, -14, 21, -14⟩,
    ⟨0, -14, 21, -14, -21, 7, 28, 7, -21, -14, 21, 35⟩, ⟨0, -14, 21, -14, -21, 7, 28, 7, 28, -14, -28, -14⟩,
    ⟨0, -14, 21, -14, -21, 7, 28, 7, 28, -14, 21, -14⟩, ⟨0, -14, 21, -14, -21, 7, 28, 7, 28, -14, 21, 35⟩,
    ⟨0, -14, 21, -14, 28, 7, -21, 7, -21, -14, 21, -14⟩, ⟨0, -14, 21, -14, 28, 7, -21, 7, 28, -14, 21, -14⟩,
    ⟨0, -14, 21, -14, 28, 7, 28, 7, -21, -14, 21, -14⟩, ⟨0, -14, 21, -14, 28, 7, 28, 7, 28, -14, 21, -14⟩,
    ⟨0, -14, 21, 35, -21, -42, -21, 7, 28, -14, -28, -14⟩, ⟨0, -14, 21, 35, -21, -42, -21, 7, 28, 35, -28, -14⟩,
    ⟨0, -14, 21, 35, -21, 7, -21, 7, 28, -14, -28, -14⟩, ⟨0, -14, 21, 35, -21, 7, 28, 7, 28, -14, -28, -14⟩,
    ⟨0, -14, 21, 35, 28, -42, -21, 7, 28, -14, -28, -63⟩, ⟨0, -14, 21, 35, 28, -42, -21, 7, 28, -14, -28, -14⟩
  ],
  #[
    ⟨0, -14, 21, 35, 28, -42, -21, 7, 28, 35, -28, -63⟩, ⟨0, -14, 21, 35, 28, -42, -21, 7, 28, 35, -28, -14⟩,
    ⟨0, -14, 21, 35, 28, 7, -21, 7, 28, -14, -28, -14⟩, ⟨0, -14, 21, 35, 28, 7, -21, 7, 28, 35, -28, -14⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 35, -28, -63, -21, 7, 28, 7, -21, -14, 21, 35⟩,
    ⟨0, 35, -28, -14, -21, 7, 28, 7, -21, -14, -28, 35⟩, ⟨0, 35, -28, -14, -21, 7, 28, 7, -21, -14, 21, 35⟩,
    ⟨0, 35, 21, -14, -21, 7, -21, 7, -21, -14, 21, -14⟩, ⟨0, 35, 21, -14, -21, 7, -21, 7, -21, -14, 21, 35⟩,
    ⟨0, 35, 21, -14, -21, 7, 28, 7, -21, -14, -28, -14⟩, ⟨0, 35, 21, -14, -21, 7, 28, 7, -21, -14, -28, 35⟩,
    ⟨0, 35, 21, -14, -21, 7, 28, 7, -21, -14, 21, -14⟩, ⟨0, 35, 21, -14, -21, 7, 28, 7, -21, -14, 21, 35⟩,
    ⟨0, 35, 21, 35, -21, 7, -21, 7, -21, -14, -28, -14⟩, ⟨0, 35, 21, 35, -21, 7, 28, 7, -21, -14, -28, -14⟩,
    ⟨7, -35, -42, -14, 21, -14, -28, -14, 7, 14, 7, 0⟩, ⟨7, -35, -42, -14, 21, -14, 21, -14, 7, 14, 7, 0⟩,
    ⟨7, -35, -42, -14, 21, 35, -28, -14, 7, 14, 7, 0⟩, ⟨7, -35, -42, -14, 21, 35, 21, -14, 7, 14, 7, 0⟩,
    ⟨7, -35, 7, -14, 21, -14, -28, -14, 7, 14, 7, 0⟩, ⟨7, -35, 7, -14, 21, -14, 21, -14, 7, 14, 7, 0⟩,
    ⟨7, -35, 7, -14, 21, 35, 21, -14, 7, 14, 7, 0⟩, ⟨7, -35, 7, 35, 21, -14, -28, -14, 7, 14, 7, -49⟩,
    ⟨7, -35, 7, 35, 21, -14, -28, -14, 7, 14, 7, 0⟩, ⟨7, -35, 7, 35, 21, -14, -28, -14, 56, 14, 7, 0⟩,
    ⟨7, 14, -42, -63, -28, 35, 21, -14, -42, 14, 56, 49⟩, ⟨7, 14, -42, -14, -28, 35, 21, -14, -42, 14, 7, 49⟩,
    ⟨7, 14, -42, -14, 21, -14, 21, -14, -42, 14, 7, 0⟩, ⟨7, 14, -42, -14, 21, -14, 21, -14, 7, 14, 7, 0⟩,
    ⟨7, 14, -42, -14, 21, 35, 21, -14, -42, 14, 7, 0⟩, ⟨7, 14, -42, -14, 21, 35, 21, -14, 7, 14, 7, 0⟩
  ],
  #[
    ⟨7, 14, 7, -14, -28, -14, -28, -14, 7, 14, 7, 0⟩, ⟨7, 14, 7, -14, -28, -14, 21, -14, -42, -35, 7, 0⟩,
    ⟨7, 14, 7, -14, -28, -14, 21, -14, -42, -35, 7, 49⟩, ⟨7, 14, 7, -14, -28, -14, 21, -14, 7, -35, 7, 0⟩,
    ⟨7, 14, 7, -14, -28, -14, 21, -14, 7, 14, 7, 0⟩, ⟨7, 14, 7, -14, -28, -14, 21, 35, 7, -35, -42, 0⟩,
    ⟨7, 14, 7, -14, -28, -14, 21, 35, 7, -35, 7, 0⟩, ⟨7, 14, 7, -14, -28, -14, 21, 35, 7, 14, 7, 0⟩,
    ⟨7, 14, 7, -14, -28, 35, 21, -14, -42, -35, 7, 0⟩, ⟨7, 14, 7, -14, -28, 35, 21, -14, -42, -35, 7, 49⟩,
    ⟨7, 14, 7, -14, -28, 35, 21, -14, 7, -35, 7, 0⟩, ⟨7, 14, 7, -14, -28, 35, 21, -14, 7, -35, 7, 49⟩,
    ⟨7, 14, 7, -14, 21, -14, -28, -14, 7, 14, 7, -49⟩, ⟨7, 14, 7, -14, 21, -14, -28, -14, 7, 14, 7, 0⟩,
    ⟨7, 14, 7, -14, 21, -14, 21, -14, -42, -35, 7, 0⟩, ⟨7, 14, 7, -14, 21, -14, 21, -14, 7, -35, 7, 0⟩,
    ⟨7, 14, 7, -14, 21, -14, 21, -14, 7, 14, 7, 0⟩, ⟨7, 14, 7, -14, 21, 35, 21, -14, -42, -35, 7, 0⟩,
    ⟨7, 14, 7, -14, 21, 35, 21, -14, -42, 14, 7, 0⟩, ⟨7, 14, 7, -14, 21, 35, 21, -14, 7, -35, 7, 0⟩,
    ⟨7, 14, 7, -14, 21, 35, 21, -14, 7, 14, 7, 0⟩, ⟨7, 14, 7, 35, -28, -14, -28, -14, 7, 14, -42, 0⟩,
    ⟨7, 14, 7, 35, -28, -14, 21, -14, 7, 14, -42, 0⟩, ⟨7, 14, 7, 35, -28, -14, 21, 35, 7, -35, -42, 0⟩,
    ⟨7, 14, 7, 35, -28, -14, 21, 35, 7, 14, -42, 0⟩, ⟨7, 14, 7, 35, 21, -14, -28, -14, 7, 14, -42, -49⟩,
    ⟨7, 14, 7, 35, 21, -14, -28, -14, 7, 14, -42, 0⟩, ⟨7, 14, 7, 35, 21, -14, -28, -14, 7, 14, 7, -49⟩,
    ⟨7, 14, 7, 35, 21, -14, -28, -14, 7, 14, 7, 0⟩, ⟨7, 14, 56, -14, -28, -14, 21, 35, 7, -35, -42, 0⟩,
    ⟨7, 14, 56, -14, -28, -14, 21, 35, 7, -35, 7, 0⟩, ⟨7, 14, 56, 35, -28, -14, 21, 35, 7, -35, -42, 0⟩
  ],
  #[
    ⟨14, -7, -56, -14, 14, 14, -35, -35, -14, 42, 42, 14⟩, ⟨14, -7, -56, -14, 14, 14, 14, -35, -14, -7, 42, 14⟩,
    ⟨14, -7, -56, -14, 14, 14, 14, -35, -14, 42, -7, 14⟩, ⟨14, -7, -56, -14, 14, 14, 14, -35, -14, 42, 42, 14⟩,
    ⟨14, -7, -7, -63, 14, 14, 14, -35, -14, -7, 42, 14⟩, ⟨14, -7, -7, -63, 14, 14, 14, 14, -14, -7, 42, 14⟩,
    ⟨14, -7, -7, -14, -35, -35, 14, 14, -14, -7, -7, 14⟩, ⟨14, -7, -7, -14, -35, 14, 14, -35, -14, -7, -7, 14⟩,
    ⟨14, -7, -7, -14, -35, 14, 14, -35, -14, -7, 42, 14⟩, ⟨14, -7, -7, -14, -35, 14, 14, 14, -14, -7, -7, 14⟩,
    ⟨14, -7, -7, -14, -35, 14, 14, 14, -14, -7, -7, 63⟩, ⟨14, -7, -7, -14, -35, 14, 14, 14, -14, -7, 42, 14⟩,
    ⟨14, -7, -7, -14, -35, 14, 14, 14, 35, -7, -7, 14⟩, ⟨14, -7, -7, -14, 14, 14, -35, -35, -14, -7, -7, 14⟩,
    ⟨14, -7, -7, -14, 14, 14, -35, -35, -14, -7, 42, 14⟩, ⟨14, -7, -7, -14, 14, 14, 14, -35, -14, -7, -7, -35⟩,
    ⟨14, -7, -7, -14, 14, 14, 14, -35, -14, -7, -7, 14⟩, ⟨14, -7, -7, -14, 14, 14, 14, -35, -14, -7, 42, 14⟩,
    ⟨14, -7, -7, -14, 14, 14, 14, -35, -14, 42, 42, 14⟩, ⟨14, -7, -7, -14, 14, 14, 14, 14, -14, -7, -7, -35⟩,
    ⟨14, -7, -7, -14, 14, 14, 14, 14, -14, -7, -7, 14⟩, ⟨14, -7, -7, -14, 14, 14, 14, 14, -14, -7, 42, 14⟩,
    ⟨14, -7, -7, -14, 14, 14, 14, 14, 35, -7, -7, 14⟩, ⟨14, -7, -7, 35, 14, 14, 14, -35, -14, -7, -7, 14⟩,
    ⟨14, -7, -7, 35, 14, 14, 14, 14, -14, -7, -7, 14⟩, ⟨14, -7, 42, -14, -35, 14, 14, 14, -14, -56, -7, 14⟩,
    ⟨14, 42, -7, -14, -35, -35, 14, 14, -14, -7, -7, 14⟩, ⟨14, 42, -7, -14, -35, 14, 14, -35, -14, -7, -7, 14⟩,
    ⟨14, 42, -7, -14, -35, 14, 14, 14, -63, -7, -7, 14⟩, ⟨14, 42, -7, -14, -35, 14, 14, 14, -14, -7, -7, 14⟩,
    ⟨14, 42, -7, -14, -35, 14, 14, 14, -14, -7, -7, 63⟩, ⟨14, 42, -7, -14, 14, 14, 14, -35, -14, -7, -7, 14⟩
  ],
  #[
    ⟨14, 42, -7, -14, 14, 14, 14, 14, -14, -7, -7, -35⟩, ⟨14, 42, -7, -14, 14, 14, 14, 14, -14, -7, -7, 14⟩,
    ⟨14, 42, 42, -14, -35, -35, 14, 14, -14, -56, -7, 14⟩, ⟨14, 42, 42, -14, -35, 14, 14, 14, -14, -56, -7, 14⟩,
    ⟨14, 42, 42, -14, -35, 14, 14, 14, -14, -7, -7, 14⟩, ⟨21, -28, -21, -14, 7, -7, 7, -56, 14, 21, 28, 28⟩,
    ⟨21, -28, -21, -14, 7, -7, 7, -7, 14, 21, -21, -21⟩, ⟨21, -28, -21, -14, 7, -7, 7, -7, 14, 21, 28, -21⟩,
    ⟨21, -28, -21, -14, 7, -7, 7, -7, 14, 21, 28, 28⟩, ⟨21, -28, -21, -14, 7, 42, 7, -56, -35, 21, 28, 28⟩,
    ⟨21, -28, -21, -14, 7, 42, 7, -7, -35, 21, 28, 28⟩, ⟨21, -28, -21, -14, 7, 42, 7, -7, 14, 21, 28, 28⟩,
    ⟨21, -28, -21, 35, 7, -7, 7, -7, 14, 21, -21, -21⟩, ⟨21, -28, 28, -14, 7, -7, 7, -7, 14, -28, -21, -21⟩,
    ⟨21, -28, 28, -14, 7, -7, 7, -7, 14, -28, 28, -21⟩, ⟨21, -28, 28, 35, 7, -7, 7, -7, 14, -28, -21, -21⟩,
    ⟨21, 21, -21, -63, -42, 42, 56, -7, -35, -28, 28, 77⟩, ⟨21, 21, -21, -63, 7, 42, 7, -7, -35, -28, 28, 28⟩,
    ⟨21, 21, -21, -63, 7, 42, 56, -7, -35, -28, 28, 28⟩, ⟨21, 21, -21, -14, -42, -7, 7, -7, -35, -28, -21, 28⟩,
    ⟨21, 21, -21, -14, -42, -7, 7, -7, -35, -28, 28, 28⟩, ⟨21, 21, -21, -14, -42, -7, 7, -7, -35, 21, -21, 28⟩,
    ⟨21, 21, -21, -14, -42, -7, 7, -7, -35, 21, 28, 28⟩, ⟨21, 21, -21, -14, -42, 42, 7, -7, -35, -28, -21, 28⟩,
    ⟨21, 21, -21, -14, -42, 42, 7, -7, -35, -28, 28, 28⟩, ⟨21, 21, -21, -14, 7, -7, 7, -7, -35, -28, 28, 28⟩,
    ⟨21, 21, -21, -14, 7, -7, 7, -7, -35, 21, -21, -21⟩, ⟨21, 21, -21, -14, 7, -7, 7, -7, -35, 21, -21, 28⟩,
    ⟨21, 21, -21, -14, 7, -7, 7, -7, -35, 21, 28, -21⟩, ⟨21, 21, -21, -14, 7, -7, 7, -7, -35, 21, 28, 28⟩,
    ⟨21, 21, -21, -14, 7, -7, 7, -7, 14, 21, 28, -21⟩, ⟨21, 21, -21, -14, 7, 42, 7, -7, -35, -28, -21, 28⟩
  ],
  #[
    ⟨21, 21, -21, -14, 7, 42, 7, -7, -35, -28, 28, 28⟩, ⟨21, 21, -21, -14, 7, 42, 7, -7, -35, 21, 28, 28⟩,
    ⟨21, 21, 28, -14, -42, -7, 7, -7, -35, -28, -21, 28⟩, ⟨21, 21, 28, -14, -42, -7, 7, -7, 14, -28, -21, 28⟩,
    ⟨21, 21, 28, -14, -42, -7, 7, 42, 14, -28, -21, 28⟩, ⟨21, 21, 28, -14, 7, -7, 7, -7, -35, -28, -21, -21⟩,
    ⟨21, 21, 28, -14, 7, -7, 7, -7, -35, -28, -21, 28⟩, ⟨21, 21, 28, -14, 7, -7, 7, -7, -35, -28, 28, 28⟩,
    ⟨21, 21, 28, -14, 7, -7, 7, -7, 14, -28, -21, -21⟩, ⟨21, 21, 28, -14, 7, -7, 7, -7, 14, -28, 28, -21⟩,
    ⟨21, 21, 28, 35, 7, -7, 7, -7, 14, -28, -21, -21⟩, ⟨28, -49, -35, -14, 0, 21, 0, -28, -7, 0, 14, 42⟩,
    ⟨28, 0, -35, -14, -49, 21, 0, -28, -7, 0, 14, 42⟩, ⟨28, 0, -35, -14, 0, 21, 0, -28, -56, 0, 14, 42⟩,
    ⟨28, 0, -35, -14, 0, 21, 0, -28, -7, 0, 14, -7⟩, ⟨28, 0, -35, -14, 0, 21, 0, -28, -7, 0, 14, 42⟩,
    ⟨28, 0, -35, -14, 0, 21, 0, -28, -7, 49, 14, 42⟩, ⟨28, 0, -35, -14, 0, 21, 0, 21, -7, 0, 14, -7⟩,
    ⟨28, 0, -35, -14, 0, 21, 49, -28, -56, 0, 14, 42⟩, ⟨28, 0, -35, -14, 0, 21, 49, -28, -7, 0, 14, -7⟩,
    ⟨28, 0, -35, -14, 0, 21, 49, -28, -7, 0, 14, 42⟩, ⟨28, 0, 14, -14, -49, 21, 0, -28, -7, 0, 14, 42⟩,
    ⟨28, 0, 14, -14, 0, -28, 0, -28, -7, 0, 14, -7⟩, ⟨28, 0, 14, -14, 0, -28, 0, 21, -7, 0, 14, -7⟩,
    ⟨28, 0, 14, -14, 0, 21, 0, -28, -7, -49, 14, -7⟩, ⟨28, 0, 14, -14, 0, 21, 0, -28, -7, -49, 14, 42⟩,
    ⟨28, 0, 14, -14, 0, 21, 0, -28, -7, 0, 14, -7⟩, ⟨28, 0, 14, -14, 0, 21, 0, -28, -7, 0, 14, 42⟩,
    ⟨28, 0, 14, -14, 0, 21, 0, 21, -7, 0, 14, -7⟩, ⟨28, 0, 14, -14, 49, 21, 0, -28, -7, 0, 14, -7⟩,
    ⟨28, 49, -35, -14, 0, 21, 0, -28, -56, 0, 14, 42⟩, ⟨28, 49, 14, -14, -49, 21, 49, 21, -56, -49, -35, 42⟩
  ],
  #[
    ⟨35, -21, 0, -14, -7, 0, -7, -49, 21, -21, 0, 7⟩, ⟨35, -21, 0, -14, -7, 0, -7, 0, -28, -21, 0, 7⟩,
    ⟨35, -21, 0, -14, -7, 0, -7, 0, 21, -21, 0, 7⟩, ⟨35, -21, 0, -14, -7, 0, -7, 0, 21, 28, 0, 7⟩,
    ⟨35, 28, -49, -63, -7, 49, 42, -49, -77, -21, 49, 56⟩, ⟨35, 28, 0, -63, -7, 0, 42, 0, -28, -21, 0, 7⟩,
    ⟨35, 28, 0, -14, -56, 0, -7, 0, -28, -21, 0, 56⟩, ⟨35, 28, 0, -14, -56, 0, 42, 0, -28, -21, 0, 7⟩,
    ⟨35, 28, 0, -14, -56, 0, 42, 0, -28, -21, 0, 56⟩, ⟨35, 28, 0, -14, -56, 49, 42, 0, -28, -21, 0, 56⟩,
    ⟨35, 28, 0, -14, -7, 0, -7, -49, -28, -21, 0, 7⟩, ⟨35, 28, 0, -14, -7, 0, -7, 0, -28, -21, 0, 7⟩,
    ⟨35, 28, 0, -14, -7, 0, 42, -49, -28, -21, 0, 7⟩, ⟨35, 28, 0, -14, -7, 0, 42, 0, -28, -21, 0, 7⟩,
    ⟨35, 28, 0, -14, -7, 0, 42, 0, -28, -21, 0, 56⟩, ⟨35, 28, 0, -14, -7, 49, -7, 0, -28, -21, 0, 7⟩,
    ⟨35, 28, 0, -14, -7, 49, 42, 0, -28, -21, 0, 7⟩, ⟨42, 7, -14, -63, -14, 28, 35, -21, -49, -42, 35, 21⟩,
    ⟨42, 7, -14, -63, -14, 28, 35, -21, -49, -42, 35, 70⟩, ⟨42, 7, -14, -63, -14, 28, 35, -21, -49, 7, 35, 21⟩,
    ⟨42, 7, -14, -14, -14, 28, -14, -21, 0, 7, -14, 21⟩, ⟨42, 7, -14, -14, -14, 28, -14, -21, 0, 7, 35, 21⟩,
    ⟨42, 7, -14, -14, -14, 28, 35, -21, -49, -42, -14, 21⟩, ⟨42, 7, -14, -14, -14, 28, 35, -21, -49, 7, -14, 21⟩,
    ⟨42, 7, -14, -14, -14, 28, 35, -21, -49, 7, 35, 21⟩, ⟨42, 7, -14, -14, -14, 28, 35, -21, 0, -42, -14, 21⟩,
    ⟨42, 7, -14, -14, -14, 28, 35, -21, 0, 7, -14, 21⟩, ⟨42, 7, -14, -14, -14, 28, 35, -21, 0, 7, 35, 21⟩,
    ⟨42, 56, -14, -63, -14, 28, 35, -21, -49, -42, 35, 21⟩, ⟨42, 56, -14, -14, -14, 28, 35, -21, -49, -42, -14, 21⟩,
    ⟨49, -14, -28, -63, -21, 7, 28, -42, -21, -14, 21, 35⟩, ⟨49, -14, -28, -63, -21, 56, 28, -42, -21, -14, 21, 35⟩
  ],
  #[
    ⟨49, -14, -28, -63, -21, 56, 28, -42, -21, -14, 70, 35⟩, ⟨49, -14, -28, -14, -21, 7, 28, -42, -21, -14, 21, 35⟩,
    ⟨49, -14, -28, -14, -21, 56, 28, -42, -21, -14, 21, 35⟩, ⟨49, 35, -28, -63, -21, 7, 28, -42, -70, -14, 21, 35⟩,
    ⟨49, 35, -28, -63, -21, 7, 28, -42, -21, -14, 21, 35⟩, ⟨49, 35, -28, -63, -21, 7, 28, 7, -21, -14, 21, 35⟩,
    ⟨49, 35, -28, -63, -21, 56, 28, -42, -70, -14, 21, 35⟩, ⟨49, 35, -28, -63, -21, 56, 28, -42, -70, -14, 70, 35⟩,
    ⟨49, 35, -28, -63, -21, 56, 28, -42, -21, -14, 21, 35⟩, ⟨49, 35, -28, -14, -21, 7, 28, -42, -70, -14, 21, 35⟩,
    ⟨49, 35, -28, -14, -21, 7, 28, -42, -21, -14, -28, 35⟩, ⟨49, 35, -28, -14, -21, 7, 28, -42, -21, -14, 21, 35⟩,
    ⟨49, 35, -28, -14, -21, 7, 28, 7, -21, -14, -28, 35⟩, ⟨49, 35, -28, -14, -21, 56, 28, -42, -70, -14, 21, 35⟩,
    ⟨49, 35, -28, -14, -21, 56, 28, -42, -21, -14, 21, 35⟩, ⟨49, 35, 21, -14, -21, 7, 28, 7, -21, -14, -28, 35⟩,
    ⟨56, 14, -42, -63, -28, 35, 21, -63, -42, 14, 56, 49⟩, ⟨56, 14, -42, -63, -28, 35, 21, -14, -42, -35, 7, 49⟩,
    ⟨56, 14, -42, -63, -28, 35, 21, -14, -42, -35, 56, 49⟩, ⟨56, 14, -42, -63, -28, 35, 21, -14, -42, 14, 56, 49⟩,
    ⟨56, 14, -42, -14, -28, 35, 21, -63, -42, 14, 7, 49⟩, ⟨56, 14, -42, -14, -28, 35, 21, -14, -42, 14, 7, 49⟩,
    ⟨56, 14, 7, -63, -28, 35, 21, -14, -42, -35, 7, 49⟩, ⟨56, 14, 7, -63, -28, 35, 21, -14, -42, -35, 56, 49⟩,
    ⟨56, 14, 7, -14, -28, 35, 21, -14, -42, -35, 7, 49⟩, ⟨63, -7, -7, -14, -35, 14, 14, -35, -14, -7, -7, 14⟩,
    ⟨63, -7, -7, -14, 14, 14, 14, -35, -14, -7, -7, 14⟩, ⟨63, 42, -56, -63, -35, 63, 63, -35, -63, -7, 42, 63⟩,
    ⟨63, 42, -7, -63, -35, 63, 63, -35, -63, -56, 42, 63⟩, ⟨70, 21, -21, -63, -42, 42, 56, -56, -35, -28, 28, 77⟩,
    ⟨70, 21, -21, -63, -42, 42, 56, -7, -35, -28, 28, 77⟩, ⟨77, 49, 14, -63, -49, 21, 49, -28, -56, -49, 14, 42⟩
  ],
  #[
    ⟨84, 28, -49, -63, -7, 49, 42, -49, -77, -21, 49, 56⟩
  ]
]

def g449OrigVec (i : Nat) : Vec12 :=
  (g449OrigChunks.getD (i / 32) #[]).getD (i % 32) zeroVec12

def g449RedVec (i : Nat) : Vec12 :=
  div7Vec12 (g449OrigVec i)

def g449GeoEdge (i j : Nat) : Bool :=
  z42IsUnit7 (subVec12 (g449RedVec i) (g449RedVec j))

/-- Sorted upper-triangle neighbor lists (`j > i`) of the 2,198 unit edges of `G449`, chunked `15 x <=32`. -/
def g449UpperAdjChunks : Array (Array (List Nat)) := #[
  #[
    [1, 8, 21, 61, 73, 74, 92],
    [2, 9, 23, 31, 63, 76, 77, 94],
    [3, 4, 9, 36, 51, 102, 108, 113, 138],
    [33, 84, 117, 121, 148],
    [27, 78, 145, 153, 177],
    [25, 47, 65, 145, 148, 160],
    [10, 19, 94, 125, 153, 158, 160],
    [9, 15, 26, 53, 75, 81, 132, 165, 171, 175],
    [9, 10, 11, 29, 54, 55, 89, 142, 161, 212],
    [12, 27, 40, 42, 56, 70, 149, 150, 163, 166, 186, 217, 228],
    [11, 12, 32, 113, 159, 187, 236],
    [34, 44, 65, 98, 114, 173, 188],
    [22, 50, 117, 189, 190],
    [15, 16, 45, 76, 104, 126, 195, 198, 229],
    [15, 20, 22, 60, 167, 200, 230, 253],
    [16, 27, 28, 48, 90, 172, 202, 204, 230, 255],
    [50, 62, 82, 127, 173, 203, 231],
    [18, 23, 24, 29, 117, 134, 180, 191, 193, 218, 262],
    [25, 26, 29, 46, 51, 192, 219, 263],
    [20, 21, 23, 32, 59, 88, 181, 222],
    [22, 24, 27, 33, 64, 223, 271],
    [22, 25, 61, 69, 89, 106, 136, 194, 224, 234],
    [26, 28, 117, 137, 225, 235, 272],
    [24, 25, 30, 31, 36, 182, 183, 196, 199, 222],
    [26, 37, 67, 184, 223],
    [26, 30, 47, 108, 185, 197, 224],
    [48, 53, 225],
    [28, 56, 97, 226, 275],
    [98, 121, 140, 227, 235, 276],
    [30, 54, 206, 210, 286],
    [41, 68, 190, 214, 216],
    [38, 41, 51, 200, 240, 241, 261]
  ],
  #[
    [33, 34, 36, 79, 88, 162, 201, 247, 257, 264],
    [35, 37, 84, 163, 248, 258, 265, 305],
    [35, 39, 65, 74, 103, 203, 259, 266],
    [40, 75, 85, 139, 249, 267],
    [37, 39, 49, 51, 205, 247],
    [40, 50, 86, 206, 248, 309],
    [39, 42, 47, 67, 118, 130, 147, 204, 242, 243, 261],
    [40, 49, 52, 68, 104, 131, 148, 207, 262],
    [50, 87, 120, 149, 208, 249],
    [42, 64, 107, 225, 244, 245, 285],
    [87, 112, 150, 227, 246, 285],
    [44, 45, 46, 73, 93, 154, 250, 256],
    [74, 108, 250, 260, 263],
    [48, 50, 76, 124, 157, 170, 269],
    [47, 48, 78, 115, 174, 251, 277, 317],
    [48, 49, 60, 121, 153, 254, 281, 320],
    [50, 125, 282, 321],
    [50, 61, 99, 122, 179, 232, 283],
    [82, 96, 180, 233, 284],
    [52, 53, 54, 58, 61, 78, 294, 297, 327],
    [61, 126, 165, 300],
    [63, 144, 244, 308],
    [65, 128, 248, 313, 334],
    [56, 128, 251, 295, 297],
    [57, 112, 158, 304, 308, 338],
    [75, 113, 193, 305, 309],
    [61, 117, 197, 316, 348],
    [61, 65, 79, 116, 139, 181, 289],
    [61, 64, 140, 167, 290],
    [62, 63, 65, 66, 119, 142, 143, 152, 168, 179, 198, 256, 288, 291, 314, 317, 350],
    [71, 96, 105, 145, 173, 317],
    [149, 182, 200, 269, 321]
  ],
  #[
    [65, 67, 69, 72, 84, 107, 282, 301, 304, 360],
    [66, 68, 70, 71, 72, 83, 108, 151, 153, 189, 215, 218, 284, 302, 305, 322, 323, 361],
    [95, 102, 154, 187, 219, 306, 324],
    [68, 86, 160, 184, 308],
    [157, 190, 309],
    [70, 89, 119, 304],
    [97, 120, 158, 217, 305],
    [85, 113, 220, 323],
    [117, 226, 311, 362],
    [74, 76, 78, 79, 130, 161, 194, 288],
    [75, 77, 80, 103, 108, 135, 291, 327],
    [77, 132, 193, 325, 328, 336],
    [77, 82, 163, 176, 196, 240, 337],
    [136, 199, 241, 292, 338],
    [79, 80, 84, 115, 242, 339, 343, 366],
    [82, 139, 201, 340, 344],
    [81, 88, 89, 90, 117, 127, 243, 295, 332, 371],
    [91, 193, 297, 332],
    [145, 302, 345, 352],
    [85, 167, 218, 325, 355],
    [85, 86, 89, 95, 129, 329, 354, 378],
    [87, 95, 132, 172, 220, 355],
    [87, 96, 187, 206, 330, 380],
    [96, 174, 188, 208, 227, 331, 356],
    [89, 97, 139, 311, 335],
    [98, 142, 246, 329],
    [91, 97, 98, 125, 181, 255, 315],
    [99, 100, 182, 231, 317],
    [93, 94, 183, 234, 317],
    [94, 130, 184, 235, 318, 336, 355, 356],
    [99, 109, 113, 261, 321, 337, 338, 360],
    [96, 98, 154, 238, 277]
  ],
  #[
    [100, 145, 233, 353],
    [98, 99, 158, 275, 362],
    [100, 189, 239, 276, 278],
    [100, 119, 122, 146, 279, 323, 352, 362],
    [148, 190, 237, 280, 324, 353],
    [108, 110, 130, 245, 328],
    [166, 194, 247, 374, 378],
    [104, 153, 366],
    [105, 111, 113, 126, 157, 196, 254, 366, 369],
    [113, 175, 197, 250],
    [108, 168, 257, 292, 374],
    [108, 109, 112, 117, 129, 170, 347, 389],
    [110, 113, 117, 124, 153, 185, 186, 210, 293, 294, 349, 374, 375],
    [110, 119, 132, 261],
    [119, 120, 124, 133, 155, 213, 229, 262, 272],
    [113, 130, 273, 352, 376],
    [113, 121, 174, 234],
    [121, 122, 132, 162, 214, 236, 274, 297, 353, 378, 380],
    [118, 119, 218, 278, 300, 364],
    [117, 365, 395],
    [118, 169, 220, 281, 366],
    [119, 121, 125, 180, 258, 308, 354, 365, 370, 383, 397],
    [119, 123, 141, 160, 221, 222, 259, 366, 371],
    [120, 123, 125, 142, 164, 171, 223, 230, 279, 310, 355, 367, 372],
    [188, 231],
    [122, 140, 239, 265, 383, 400],
    [142],
    [148, 271, 360],
    [125, 176, 237, 314],
    [159, 181, 321, 382],
    [127, 130, 132, 152, 170, 240, 290],
    [139, 142, 180, 364]
  ],
  #[
    [129, 130, 153, 191, 257, 365, 385, 401],
    [132, 154, 192, 403],
    [131, 132, 134, 135, 139, 150, 153, 155, 161, 184, 259, 304, 367, 384, 386],
    [133, 139, 207, 305],
    [133, 136, 137, 140, 142, 150, 154, 156, 172, 244, 260, 297, 368, 387],
    [138, 142, 173, 213, 250, 299, 306],
    [157, 262, 308, 386],
    [158, 186, 211, 372],
    [137, 138, 147, 148, 198, 246, 292, 307, 326, 389],
    [149, 272, 308],
    [148, 177, 217, 327],
    [142, 146, 151, 193, 220, 311],
    [142, 147, 278, 410],
    [142, 148, 187, 221, 247, 296, 391],
    [148, 149, 151, 159, 248, 251, 331, 373, 392, 393, 411],
    [144, 145, 223, 248, 395],
    [148, 181, 224, 252, 374, 397],
    [148, 197, 226, 283, 302, 395, 399],
    [148, 164, 199, 376],
    [148, 204, 304],
    [149, 165, 190, 254, 305, 332, 378, 397, 400],
    [227, 312, 379, 398],
    [151, 208, 313, 379],
    [210, 265],
    [153, 154, 230, 251],
    [154, 155, 157, 158, 167, 265, 337, 339, 382, 388, 394, 395, 412],
    [156, 159, 194, 235, 316, 341],
    [156, 173, 229, 267, 319],
    [195, 269, 317],
    [170, 196, 395],
    [231, 234, 270, 338, 388, 396, 397],
    [201, 353]
  ],
  #[
    [187, 222, 287, 322, 395, 397],
    [162, 163, 173, 206, 296, 329, 416],
    [163, 177, 214, 401],
    [305, 363, 402],
    [165, 166, 181, 223, 241, 384, 409],
    [166, 202, 225, 290, 325, 332, 410],
    [189, 245, 249, 304, 335],
    [168, 170, 172, 178, 339, 420],
    [173, 176, 178, 256, 340],
    [170, 179, 183, 185, 261, 297, 346],
    [171, 174, 180, 184, 192, 228, 240, 298, 314, 347, 421],
    [175, 186, 230, 241],
    [173, 174, 301, 315, 343, 404, 424],
    [177, 228, 233, 250, 267, 302, 344, 364, 405],
    [175, 242, 317, 404],
    [243, 308, 336, 410],
    [177, 181, 268, 271, 305, 412],
    [195, 275, 366, 412],
    [180, 181, 277, 367, 427],
    [180, 182, 187, 279, 340, 369],
    [182, 390],
    [182, 189, 201, 228, 252, 281, 311, 394, 413],
    [190, 200, 312, 345, 395],
    [184, 185, 205, 313, 357, 395, 401],
    [186, 206, 322, 358, 402],
    [187, 285, 403],
    [210, 285, 398, 402],
    [188, 190, 219, 228, 238, 247, 287, 316, 380, 408],
    [263, 317, 405, 411],
    [190, 284, 381],
    [225, 359],
    [192, 193, 196, 206, 340, 365, 434]
  ],
  #[
    [197, 206, 298, 342, 435],
    [199, 210, 231, 297, 370, 417],
    [195, 197, 201, 288, 304, 329, 419, 422],
    [198, 202, 203, 269, 366, 420, 424],
    [197, 199, 214, 240],
    [198, 214, 308, 330, 348],
    [204, 215, 310, 331, 350, 369, 421],
    [216, 241, 307, 401],
    [204, 223, 225, 428],
    [203, 311, 425, 429],
    [203, 204, 282, 290, 426],
    [284, 291, 427, 430],
    [226, 227, 367, 404, 428],
    [206, 207, 209, 214, 232, 313],
    [208, 210, 214, 233, 439],
    [208, 212, 215, 220, 232, 378, 405, 416],
    [213, 215, 233, 379],
    [210, 212, 216, 236, 264, 299, 408],
    [213, 216, 237, 265],
    [212, 221, 234, 285, 300, 333, 410, 415],
    [213, 217, 221, 236, 266, 286, 334, 411, 416],
    [217, 237, 267, 336],
    [215, 216, 244, 385],
    [217, 226, 293, 337, 361, 381, 386],
    [217, 245, 273, 309],
    [275, 338],
    [219, 220, 222, 223, 294, 339, 386, 417],
    [224, 225, 277, 341, 387],
    [221, 226, 238, 297, 343, 418],
    [239, 287, 335, 418],
    [223, 224, 247, 335],
    [225, 226, 248]
  ],
  #[
    [225, 281, 346, 374],
    [227, 282, 347, 431],
    [227, 308, 351, 362, 377],
    [379, 431],
    [401, 410],
    [230, 231, 250, 336, 420, 421],
    [231, 235, 251, 426, 428],
    [237, 289, 317, 345, 427],
    [233, 236, 238, 256, 323, 423],
    [237, 302, 390],
    [235, 236, 239, 303, 317, 357, 422],
    [237, 304, 318, 358, 383, 431],
    [237, 239, 260, 391, 423],
    [305, 324, 359, 392],
    [239, 277, 316, 399, 429],
    [278, 400, 429],
    [241, 242, 244, 363, 433],
    [243, 245, 252, 253, 326, 414],
    [243, 366, 433],
    [246, 254, 255, 308, 371, 415],
    [245, 248, 269, 301, 374, 385, 438],
    [246, 272, 304, 328],
    [274, 276, 331],
    [248, 283, 335],
    [249, 284, 365, 440],
    [284, 328, 367],
    [251, 336, 432, 435],
    [254, 265, 365, 436, 437, 443],
    [253, 254, 270, 346, 370, 419],
    [255, 271, 272, 291, 372, 420],
    [255, 273, 274, 290, 388, 422],
    [275, 276, 321, 424]
  ],
  #[
    [260, 268, 269, 277, 355, 373, 432],
    [258, 259, 264, 270, 340, 401, 425],
    [265, 270, 354, 402],
    [260, 262, 266, 271, 296, 322, 396, 427],
    [263, 272, 278, 315, 374, 391, 432],
    [262, 279, 285, 297, 428, 433],
    [263, 279, 286, 299, 397, 434],
    [280, 286, 317, 327, 375, 435],
    [265, 266, 273, 295, 344, 429],
    [267, 273, 440, 444],
    [267, 275, 323, 376, 430],
    [275, 336, 377],
    [269, 281, 283, 360, 378],
    [272, 282, 284, 379, 395],
    [271, 273, 345, 357],
    [272, 275, 305, 360],
    [276, 306, 319, 397],
    [274, 275, 304, 352, 406],
    [276, 353, 407],
    [276, 338, 409],
    [381, 400, 410],
    [278, 281, 282, 341, 404, 436],
    [280, 410, 436],
    [280, 287],
    [287, 332, 392, 437],
    [282, 283, 346, 394],
    [284, 347],
    [284, 348, 362],
    [349, 382],
    [286, 287, 333, 356, 431, 438],
    [287, 323, 334, 439],
    [335, 383, 440]
  ],
  #[
    [291, 302, 367],
    [291, 305, 345, 366],
    [291, 304, 347],
    [305, 306, 349, 372, 432, 443],
    [293, 304, 305, 401, 414],
    [308, 309, 337],
    [297, 314, 339],
    [296, 297, 303, 304, 315, 354, 364, 415, 436, 441],
    [299, 305, 416],
    [298, 299, 300, 307, 308, 313, 316, 317, 343, 385, 391, 407, 437, 441],
    [308, 318, 363, 392, 446],
    [309, 344, 408],
    [310, 317, 356, 386, 410],
    [302, 304, 394],
    [305, 377],
    [304, 307, 357, 366],
    [305, 308, 311, 319, 329, 358, 367, 396, 406, 442],
    [306, 309, 311, 325, 359, 378, 388, 417, 444],
    [408],
    [308, 320, 326, 369, 401],
    [309, 310, 312, 321, 330, 351, 397, 402, 438, 442],
    [312, 328, 352, 380, 439],
    [321, 331],
    [312, 370],
    [440],
    [323, 440],
    [317, 322, 342, 392, 421],
    [317, 319, 394, 424],
    [317, 341, 383],
    [318, 320, 321, 323, 324, 366, 393, 395, 443],
    [321, 367],
    [321, 413, 426]
  ],
  #[
    [321, 400, 412],
    [353, 428],
    [323],
    [324, 355, 376, 444],
    [378],
    [328, 417, 445],
    [327, 332, 333, 346, 414],
    [328, 332, 334, 348, 350, 366, 375],
    [331, 349, 367, 387, 446],
    [330],
    [331, 353, 408],
    [353, 411, 446],
    [335, 417, 441],
    [334, 335, 357, 360, 386, 442],
    [335, 361, 376, 401],
    [362, 406],
    [338, 402, 445, 446],
    [338, 351, 352, 412, 433],
    [],
    [340, 341, 343, 354, 433],
    [342, 344, 345, 425, 434],
    [342, 346, 347, 354],
    [348, 349, 392, 435],
    [344, 351],
    [352, 364, 429],
    [349, 352, 359, 395],
    [347, 348, 357, 407, 419],
    [349, 358],
    [349, 350, 397, 408],
    [353, 359, 382, 398],
    [361, 411],
    [352, 413]
  ],
  #[
    [353, 367, 399],
    [368, 437],
    [355, 357, 358, 390, 438, 447],
    [356, 360, 373, 384, 445],
    [386, 431, 446],
    [358, 360, 395],
    [359],
    [],
    [361, 362, 378, 389],
    [362, 412],
    [397, 413],
    [365, 367, 417],
    [366, 367, 373, 390, 436],
    [367, 370, 382, 425, 448],
    [367, 369, 371, 376, 378, 395, 409, 418],
    [368, 372, 377, 379, 382, 404, 427],
    [379, 437],
    [380, 434],
    [372, 407],
    [372, 397],
    [398, 410, 445],
    [378, 379],
    [375, 378, 394, 419, 447],
    [380, 395],
    [377, 378, 384, 401],
    [379, 402],
    [379, 380, 381, 403, 405, 422, 441, 447],
    [381, 440],
    [387, 399, 439],
    [442],
    [],
    [406]
  ],
  #[
    [386, 394, 414],
    [386, 395],
    [387, 395, 433, 442],
    [404],
    [422, 448],
    [397, 403, 421],
    [392, 395],
    [392, 397],
    [393, 397, 398, 417, 446],
    [400, 418, 440],
    [395, 396, 419],
    [397, 399, 440, 448],
    [397, 427],
    [398, 400, 408, 413, 447, 448],
    [431],
    [400, 404],
    [410, 444],
    [402, 403, 406, 412, 414, 434, 448],
    [438],
    [407, 408, 422, 435],
    [405, 410],
    [411, 435],
    [407, 409, 413],
    [408, 410, 437],
    [411, 429],
    [410, 413, 418],
    [411, 431, 442, 445],
    [430, 443],
    [413, 420, 423, 444],
    [426, 429],
    [415, 417, 419, 420],
    [416, 418, 422, 424, 438]
  ],
  #[
    [418, 423, 439],
    [418, 425, 427, 441],
    [429, 430, 440],
    [420, 422, 425],
    [421, 424, 426, 427, 432, 445],
    [428, 435, 446],
    [423, 424, 429],
    [429, 432, 444],
    [430],
    [427, 429, 448],
    [427, 428, 436],
    [430],
    [431, 437],
    [430, 436],
    [443],
    [442],
    [435, 436, 445],
    [434, 438],
    [435, 439, 448],
    [437, 439, 446],
    [437],
    [440],
    [439, 440, 447],
    [440],
    [],
    [442],
    [],
    [444, 448],
    [445],
    [446],
    [],
    []
  ],
  #[
    []
  ]
]

def g449UpperAdj (i : Nat) : List Nat :=
  (g449UpperAdjChunks.getD (i / 32) #[]).getD (i % 32) []

/-- Full undirected adjacency lists of `G449` (chunked `15 x <=32`, verified symmetric with `g449UpperAdj`). -/
def g449FullAdjChunks : Array (Array (List Nat)) := #[
  #[
    [1, 8, 21, 61, 73, 74, 92],
    [0, 2, 9, 23, 31, 63, 76, 77, 94],
    [1, 3, 4, 9, 36, 51, 102, 108, 113, 138],
    [2, 33, 84, 117, 121, 148],
    [2, 27, 78, 145, 153, 177],
    [25, 47, 65, 145, 148, 160],
    [10, 19, 94, 125, 153, 158, 160],
    [9, 15, 26, 53, 75, 81, 132, 165, 171, 175],
    [0, 9, 10, 11, 29, 54, 55, 89, 142, 161, 212],
    [1, 2, 7, 8, 12, 27, 40, 42, 56, 70, 149, 150, 163, 166, 186, 217, 228],
    [6, 8, 11, 12, 32, 113, 159, 187, 236],
    [8, 10, 34, 44, 65, 98, 114, 173, 188],
    [9, 10, 22, 50, 117, 189, 190],
    [15, 16, 45, 76, 104, 126, 195, 198, 229],
    [15, 20, 22, 60, 167, 200, 230, 253],
    [7, 13, 14, 16, 27, 28, 48, 90, 172, 202, 204, 230, 255],
    [13, 15, 50, 62, 82, 127, 173, 203, 231],
    [18, 23, 24, 29, 117, 134, 180, 191, 193, 218, 262],
    [17, 25, 26, 29, 46, 51, 192, 219, 263],
    [6, 20, 21, 23, 32, 59, 88, 181, 222],
    [14, 19, 22, 24, 27, 33, 64, 223, 271],
    [0, 19, 22, 25, 61, 69, 89, 106, 136, 194, 224, 234],
    [12, 14, 20, 21, 26, 28, 117, 137, 225, 235, 272],
    [1, 17, 19, 24, 25, 30, 31, 36, 182, 183, 196, 199, 222],
    [17, 20, 23, 26, 37, 67, 184, 223],
    [5, 18, 21, 23, 26, 30, 47, 108, 185, 197, 224],
    [7, 18, 22, 24, 25, 48, 53, 225],
    [4, 9, 15, 20, 28, 56, 97, 226, 275],
    [15, 22, 27, 98, 121, 140, 227, 235, 276],
    [8, 17, 18, 30, 54, 206, 210, 286],
    [23, 25, 29, 41, 68, 190, 214, 216],
    [1, 23, 38, 41, 51, 200, 240, 241, 261]
  ],
  #[
    [10, 19, 33, 34, 36, 79, 88, 162, 201, 247, 257, 264],
    [3, 20, 32, 35, 37, 84, 163, 248, 258, 265, 305],
    [11, 32, 35, 39, 65, 74, 103, 203, 259, 266],
    [33, 34, 40, 75, 85, 139, 249, 267],
    [2, 23, 32, 37, 39, 49, 51, 205, 247],
    [24, 33, 36, 40, 50, 86, 206, 248, 309],
    [31, 39, 42, 47, 67, 118, 130, 147, 204, 242, 243, 261],
    [34, 36, 38, 40, 49, 52, 68, 104, 131, 148, 207, 262],
    [9, 35, 37, 39, 50, 87, 120, 149, 208, 249],
    [30, 31, 42, 64, 107, 225, 244, 245, 285],
    [9, 38, 41, 87, 112, 150, 227, 246, 285],
    [44, 45, 46, 73, 93, 154, 250, 256],
    [11, 43, 74, 108, 250, 260, 263],
    [13, 43, 48, 50, 76, 124, 157, 170, 269],
    [18, 43, 47, 48, 78, 115, 174, 251, 277, 317],
    [5, 25, 38, 46, 48, 49, 60, 121, 153, 254, 281, 320],
    [15, 26, 45, 46, 47, 50, 125, 282, 321],
    [36, 39, 47, 50, 61, 99, 122, 179, 232, 283],
    [12, 16, 37, 40, 45, 48, 49, 82, 96, 180, 233, 284],
    [2, 18, 31, 36, 52, 53, 54, 58, 61, 78, 294, 297, 327],
    [39, 51, 61, 126, 165, 300],
    [7, 26, 51, 63, 144, 244, 308],
    [8, 29, 51, 65, 128, 248, 313, 334],
    [8, 56, 128, 251, 295, 297],
    [9, 27, 55, 57, 112, 158, 304, 308, 338],
    [56, 75, 113, 193, 305, 309],
    [51, 61, 117, 197, 316, 348],
    [19, 61, 65, 79, 116, 139, 181, 289],
    [14, 47, 61, 64, 140, 167, 290],
    [0, 21, 49, 51, 52, 58, 59, 60, 62, 63, 65, 66, 119, 142, 143, 152, 168, 179, 198, 256, 288, 291, 314, 317, 350],
    [16, 61, 71, 96, 105, 145, 173, 317],
    [1, 53, 61, 149, 182, 200, 269, 321]
  ],
  #[
    [20, 41, 60, 65, 67, 69, 72, 84, 107, 282, 301, 304, 360],
    [5, 11, 34, 54, 59, 61, 64, 66, 68, 70, 71, 72, 83, 108, 151, 153, 189, 215, 218, 284, 302, 305, 322, 323, 361],
    [61, 65, 95, 102, 154, 187, 219, 306, 324],
    [24, 38, 64, 68, 86, 160, 184, 308],
    [30, 39, 65, 67, 157, 190, 309],
    [21, 64, 70, 89, 119, 304],
    [9, 65, 69, 97, 120, 158, 217, 305],
    [62, 65, 85, 113, 220, 323],
    [64, 65, 117, 226, 311, 362],
    [0, 43, 74, 76, 78, 79, 130, 161, 194, 288],
    [0, 34, 44, 73, 75, 77, 80, 103, 108, 135, 291, 327],
    [7, 35, 57, 74, 77, 132, 193, 325, 328, 336],
    [1, 13, 45, 73, 77, 82, 163, 176, 196, 240, 337],
    [1, 74, 75, 76, 136, 199, 241, 292, 338],
    [4, 46, 51, 73, 79, 80, 84, 115, 242, 339, 343, 366],
    [32, 59, 73, 78, 82, 139, 201, 340, 344],
    [74, 78, 81, 88, 89, 90, 117, 127, 243, 295, 332, 371],
    [7, 80, 91, 193, 297, 332],
    [16, 50, 76, 79, 145, 302, 345, 352],
    [65, 85, 167, 218, 325, 355],
    [3, 33, 64, 78, 85, 86, 89, 95, 129, 329, 354, 378],
    [35, 71, 83, 84, 87, 95, 132, 172, 220, 355],
    [37, 67, 84, 87, 96, 187, 206, 330, 380],
    [40, 42, 85, 86, 96, 174, 188, 208, 227, 331, 356],
    [19, 32, 80, 89, 97, 139, 311, 335],
    [8, 21, 69, 80, 84, 88, 98, 142, 246, 329],
    [15, 80, 91, 97, 98, 125, 181, 255, 315],
    [81, 90, 99, 100, 182, 231, 317],
    [0, 93, 94, 183, 234, 317],
    [43, 92, 94, 130, 184, 235, 318, 336, 355, 356],
    [1, 6, 92, 93, 99, 109, 113, 261, 321, 337, 338, 360],
    [66, 84, 85, 96, 98, 154, 238, 277]
  ],
  #[
    [50, 62, 86, 87, 95, 100, 145, 233, 353],
    [27, 70, 88, 90, 98, 99, 158, 275, 362],
    [11, 28, 89, 90, 95, 97, 100, 189, 239, 276, 278],
    [49, 91, 94, 97, 100, 119, 122, 146, 279, 323, 352, 362],
    [91, 96, 98, 99, 148, 190, 237, 280, 324, 353],
    [108, 110, 130, 245, 328],
    [2, 66, 166, 194, 247, 374, 378],
    [34, 74, 104, 153, 366],
    [13, 39, 103, 105, 111, 113, 126, 157, 196, 254, 366, 369],
    [62, 104, 113, 175, 197, 250],
    [21, 108, 168, 257, 292, 374],
    [41, 64, 108, 109, 112, 117, 129, 170, 347, 389],
    [2, 25, 44, 65, 74, 101, 106, 107, 110, 113, 117, 124, 153, 185, 186, 210, 293, 294, 349, 374, 375],
    [94, 107, 110, 119, 132, 261],
    [101, 108, 109, 119, 120, 124, 133, 155, 213, 229, 262, 272],
    [104, 113, 130, 273, 352, 376],
    [42, 56, 107, 113, 121, 174, 234],
    [2, 10, 57, 71, 94, 104, 105, 108, 111, 112, 121, 122, 132, 162, 214, 236, 274, 297, 353, 378, 380],
    [11, 118, 119, 218, 278, 300, 364],
    [46, 78, 117, 365, 395],
    [59, 118, 169, 220, 281, 366],
    [3, 12, 17, 22, 58, 72, 80, 107, 108, 115, 119, 121, 125, 180, 258, 308, 354, 365, 370, 383, 397],
    [38, 114, 116, 119, 123, 141, 160, 221, 222, 259, 366, 371],
    [61, 69, 99, 109, 110, 114, 117, 118, 120, 123, 125, 142, 164, 171, 223, 230, 279, 310, 355, 367, 372],
    [40, 70, 110, 119, 188, 231],
    [3, 28, 47, 112, 113, 117, 122, 140, 239, 265, 383, 400],
    [49, 99, 113, 121, 142],
    [118, 119, 148, 271, 360],
    [45, 108, 110, 125, 176, 237, 314],
    [6, 48, 90, 117, 119, 124, 159, 181, 321, 382],
    [13, 52, 104, 127, 130, 132, 152, 170, 240, 290],
    [16, 80, 126, 139, 142, 180, 364]
  ],
  #[
    [54, 55, 129, 130, 153, 191, 257, 365, 385, 401],
    [84, 107, 128, 132, 154, 192, 403],
    [38, 73, 93, 101, 111, 126, 128, 131, 132, 134, 135, 139, 150, 153, 155, 161, 184, 259, 304, 367, 384, 386],
    [39, 130, 133, 139, 207, 305],
    [7, 75, 85, 109, 113, 126, 129, 130, 133, 136, 137, 140, 142, 150, 154, 156, 172, 244, 260, 297, 368, 387],
    [110, 131, 132, 138, 142, 173, 213, 250, 299, 306],
    [17, 130, 157, 262, 308, 386],
    [74, 130, 158, 186, 211, 372],
    [21, 77, 132, 137, 138, 147, 148, 198, 246, 292, 307, 326, 389],
    [22, 132, 136, 149, 272, 308],
    [2, 133, 136, 148, 177, 217, 327],
    [35, 59, 79, 88, 127, 130, 131, 142, 146, 151, 193, 220, 311],
    [28, 60, 121, 132, 142, 147, 278, 410],
    [118, 142, 148, 187, 221, 247, 296, 391],
    [8, 61, 89, 119, 122, 127, 132, 133, 139, 140, 141, 148, 149, 151, 159, 248, 251, 331, 373, 392, 393, 411],
    [61, 144, 145, 223, 248, 395],
    [53, 143, 148, 181, 224, 252, 374, 397],
    [4, 5, 62, 82, 96, 143, 148, 197, 226, 283, 302, 395, 399],
    [99, 139, 148, 164, 199, 376],
    [38, 136, 140, 148, 204, 304],
    [3, 5, 39, 100, 123, 136, 138, 141, 142, 144, 145, 146, 147, 149, 165, 190, 254, 305, 332, 378, 397, 400],
    [9, 40, 63, 137, 142, 148, 227, 312, 379, 398],
    [9, 42, 130, 132, 151, 208, 313, 379],
    [65, 139, 142, 150, 210, 265],
    [61, 126, 153, 154, 230, 251],
    [4, 6, 47, 65, 103, 108, 128, 130, 152, 154, 155, 157, 158, 167, 265, 337, 339, 382, 388, 394, 395, 412],
    [43, 66, 95, 129, 132, 152, 153, 156, 159, 194, 235, 316, 341],
    [110, 130, 153, 156, 173, 229, 267, 319],
    [132, 154, 155, 195, 269, 317],
    [45, 68, 104, 134, 153, 170, 196, 395],
    [6, 56, 70, 97, 135, 153, 231, 234, 270, 338, 388, 396, 397],
    [10, 125, 142, 154, 201, 353]
  ],
  #[
    [5, 6, 67, 118, 187, 222, 287, 322, 395, 397],
    [8, 73, 130, 162, 163, 173, 206, 296, 329, 416],
    [32, 113, 161, 163, 177, 214, 401],
    [9, 33, 76, 161, 162, 305, 363, 402],
    [119, 146, 165, 166, 181, 223, 241, 384, 409],
    [7, 52, 148, 164, 166, 202, 225, 290, 325, 332, 410],
    [9, 102, 164, 165, 189, 245, 249, 304, 335],
    [14, 60, 83, 153, 168, 170, 172, 178, 339, 420],
    [61, 106, 167, 173, 176, 178, 256, 340],
    [116, 170, 179, 183, 185, 261, 297, 346],
    [45, 107, 126, 157, 167, 169, 171, 174, 180, 184, 192, 228, 240, 298, 314, 347, 421],
    [7, 119, 170, 175, 186, 230, 241],
    [15, 85, 132, 167, 173, 174, 301, 315, 343, 404, 424],
    [11, 16, 62, 133, 155, 161, 168, 172, 177, 228, 233, 250, 267, 302, 344, 364, 405],
    [46, 87, 112, 170, 172, 175, 242, 317, 404],
    [7, 105, 171, 174, 243, 308, 336, 410],
    [76, 124, 168, 177, 181, 268, 271, 305, 412],
    [4, 138, 162, 173, 176, 195, 275, 366, 412],
    [167, 168, 180, 181, 277, 367, 427],
    [49, 61, 169, 180, 182, 187, 279, 340, 369],
    [17, 50, 117, 127, 170, 178, 179, 182, 390],
    [19, 59, 90, 125, 144, 164, 176, 178, 182, 189, 201, 228, 252, 281, 311, 394, 413],
    [23, 63, 91, 179, 180, 181, 190, 200, 312, 345, 395],
    [23, 92, 169, 184, 185, 205, 313, 357, 395, 401],
    [24, 67, 93, 130, 170, 183, 186, 206, 322, 358, 402],
    [25, 108, 169, 183, 187, 285, 403],
    [9, 108, 135, 171, 184, 210, 285, 398, 402],
    [10, 66, 86, 141, 160, 179, 185, 188, 190, 219, 228, 238, 247, 287, 316, 380, 408],
    [11, 87, 120, 187, 263, 317, 405, 411],
    [12, 65, 98, 166, 181, 190, 284, 381],
    [12, 30, 68, 100, 148, 182, 187, 189, 225, 359],
    [17, 128, 192, 193, 196, 206, 340, 365, 434]
  ],
  #[
    [18, 129, 170, 191, 197, 206, 298, 342, 435],
    [17, 57, 75, 81, 139, 191, 199, 210, 231, 297, 370, 417],
    [21, 73, 102, 154, 195, 197, 201, 288, 304, 329, 419, 422],
    [13, 156, 177, 194, 198, 202, 203, 269, 366, 420, 424],
    [23, 76, 104, 157, 191, 197, 199, 214, 240],
    [25, 58, 105, 145, 192, 194, 196, 198, 214, 308, 330, 348],
    [13, 61, 136, 195, 197, 204, 215, 310, 331, 350, 369, 421],
    [23, 77, 146, 193, 196, 216, 241, 307, 401],
    [14, 31, 63, 182, 204, 223, 225, 428],
    [32, 79, 159, 181, 194, 203, 311, 425, 429],
    [15, 165, 195, 203, 204, 282, 290, 426],
    [16, 34, 195, 201, 202, 284, 291, 427, 430],
    [15, 38, 147, 198, 200, 202, 226, 227, 367, 404, 428],
    [36, 183, 206, 207, 209, 214, 232, 313],
    [29, 37, 86, 161, 184, 191, 192, 205, 208, 210, 214, 233, 439],
    [39, 131, 205, 208, 212, 215, 220, 232, 378, 405, 416],
    [40, 87, 150, 206, 207, 213, 215, 233, 379],
    [205, 210, 212, 216, 236, 264, 299, 408],
    [29, 108, 151, 186, 193, 206, 209, 213, 216, 237, 265],
    [135, 212, 221, 234, 285, 300, 333, 410, 415],
    [8, 207, 209, 211, 213, 217, 221, 236, 266, 286, 334, 411, 416],
    [110, 133, 208, 210, 212, 217, 237, 267, 336],
    [30, 113, 162, 196, 197, 205, 206, 215, 216, 244, 385],
    [65, 198, 207, 208, 214, 217, 226, 293, 337, 361, 381, 386],
    [30, 199, 209, 210, 214, 217, 245, 273, 309],
    [9, 70, 138, 212, 213, 215, 216, 275, 338],
    [17, 65, 83, 114, 219, 220, 222, 223, 294, 339, 386, 417],
    [18, 66, 187, 218, 224, 225, 277, 341, 387],
    [71, 85, 116, 139, 207, 218, 221, 226, 238, 297, 343, 418],
    [118, 141, 211, 212, 220, 239, 287, 335, 418],
    [19, 23, 118, 160, 218, 223, 224, 247, 335],
    [20, 24, 119, 143, 164, 200, 218, 222, 225, 226, 248]
  ],
  #[
    [21, 25, 144, 219, 222, 225, 281, 346, 374],
    [22, 26, 41, 165, 190, 200, 219, 223, 224, 227, 282, 347, 431],
    [27, 72, 145, 204, 215, 220, 223, 227, 308, 351, 362, 377],
    [28, 42, 87, 149, 204, 225, 226, 379, 431],
    [9, 170, 173, 181, 187, 401, 410],
    [13, 110, 155, 230, 231, 250, 336, 420, 421],
    [14, 15, 119, 152, 171, 229, 231, 235, 251, 426, 428],
    [16, 91, 120, 158, 193, 229, 230, 237, 289, 317, 345, 427],
    [49, 205, 207, 233, 236, 238, 256, 323, 423],
    [50, 96, 173, 206, 208, 232, 237, 302, 390],
    [21, 92, 112, 158, 211, 235, 236, 239, 303, 317, 357, 422],
    [22, 28, 93, 154, 230, 234, 237, 304, 318, 358, 383, 431],
    [10, 113, 209, 212, 232, 234, 237, 239, 260, 391, 423],
    [100, 124, 210, 213, 231, 233, 235, 236, 305, 324, 359, 392],
    [95, 187, 220, 232, 239, 277, 316, 399, 429],
    [98, 121, 221, 234, 236, 238, 278, 400, 429],
    [31, 76, 126, 170, 196, 241, 242, 244, 363, 433],
    [31, 77, 164, 171, 199, 240, 243, 245, 252, 253, 326, 414],
    [38, 78, 174, 240, 243, 366, 433],
    [38, 80, 175, 241, 242, 246, 254, 255, 308, 371, 415],
    [41, 53, 132, 214, 240, 245, 248, 269, 301, 374, 385, 438],
    [41, 101, 166, 216, 241, 244, 246, 272, 304, 328],
    [42, 89, 136, 243, 245, 274, 276, 331],
    [32, 36, 102, 141, 187, 222, 248, 283, 335],
    [33, 37, 54, 142, 143, 223, 244, 247, 249, 284, 365, 440],
    [35, 40, 166, 248, 284, 328, 367],
    [43, 44, 105, 133, 173, 229, 251, 336, 432, 435],
    [46, 55, 142, 152, 230, 250, 254, 265, 365, 436, 437, 443],
    [144, 181, 241, 253, 254, 270, 346, 370, 419],
    [14, 241, 252, 255, 271, 272, 291, 372, 420],
    [47, 104, 148, 243, 251, 252, 255, 273, 274, 290, 388, 422],
    [15, 90, 243, 253, 254, 275, 276, 321, 424]
  ],
  #[
    [43, 61, 168, 232, 260, 268, 269, 277, 355, 373, 432],
    [32, 106, 128, 258, 259, 264, 270, 340, 401, 425],
    [33, 117, 257, 265, 270, 354, 402],
    [34, 118, 130, 257, 260, 262, 266, 271, 296, 322, 396, 427],
    [44, 132, 236, 256, 259, 263, 272, 278, 315, 374, 391, 432],
    [31, 38, 94, 109, 169, 262, 279, 285, 297, 428, 433],
    [17, 39, 110, 134, 259, 261, 263, 279, 286, 299, 397, 434],
    [18, 44, 188, 260, 262, 280, 286, 317, 327, 375, 435],
    [32, 209, 257, 265, 266, 273, 295, 344, 429],
    [33, 121, 151, 153, 210, 251, 258, 264, 267, 273, 440, 444],
    [34, 212, 259, 264, 267, 275, 323, 376, 430],
    [35, 155, 173, 213, 265, 266, 275, 336, 377],
    [176, 256, 269, 281, 283, 360, 378],
    [45, 63, 156, 195, 244, 256, 268, 272, 282, 284, 379, 395],
    [158, 252, 257, 258, 271, 273, 345, 357],
    [20, 123, 176, 253, 259, 270, 272, 275, 305, 360],
    [22, 110, 137, 245, 253, 260, 269, 271, 276, 306, 319, 397],
    [111, 216, 254, 264, 265, 270, 274, 275, 304, 352, 406],
    [113, 246, 254, 273, 276, 353, 407],
    [27, 97, 177, 217, 255, 266, 267, 271, 273, 276, 338, 409],
    [28, 98, 246, 255, 272, 274, 275, 381, 400, 410],
    [46, 95, 178, 219, 238, 256, 278, 281, 282, 341, 404, 436],
    [98, 114, 140, 239, 260, 277, 280, 410, 436],
    [99, 119, 179, 261, 262, 280, 287],
    [100, 263, 278, 279, 287, 332, 392, 437],
    [47, 116, 181, 224, 268, 277, 282, 283, 346, 394],
    [48, 64, 202, 225, 269, 277, 281, 284, 347],
    [49, 145, 247, 268, 281, 284, 348, 362],
    [50, 65, 189, 203, 248, 249, 269, 282, 283, 349, 382],
    [41, 42, 185, 186, 211, 261, 286, 287, 333, 356, 431, 438],
    [29, 212, 262, 263, 285, 287, 323, 334, 439],
    [160, 187, 221, 279, 280, 285, 286, 335, 383, 440]
  ],
  #[
    [61, 73, 194, 291, 302, 367],
    [59, 231, 291, 305, 345, 366],
    [60, 126, 165, 202, 254, 291, 304, 347],
    [61, 74, 203, 253, 288, 289, 290, 305, 306, 349, 372, 432, 443],
    [77, 106, 136, 293, 304, 305, 401, 414],
    [108, 215, 292, 308, 309, 337],
    [51, 108, 218, 297, 314, 339],
    [55, 80, 264, 296, 297, 303, 304, 315, 354, 364, 415, 436, 441],
    [141, 161, 259, 295, 299, 305, 416],
    [51, 55, 81, 113, 132, 169, 193, 220, 261, 294, 295, 298, 299, 300, 307, 308, 313, 316, 317, 343, 385, 391, 407, 437, 441],
    [170, 192, 297, 308, 318, 363, 392, 446],
    [133, 209, 262, 296, 297, 309, 344, 408],
    [52, 114, 211, 297, 310, 317, 356, 386, 410],
    [64, 172, 244, 302, 304, 394],
    [65, 82, 145, 173, 233, 288, 301, 305, 377],
    [234, 295, 304, 307, 357, 366],
    [56, 64, 69, 130, 147, 166, 194, 235, 245, 273, 290, 292, 295, 301, 303, 305, 308, 311, 319, 329, 358, 367, 396, 406, 442],
    [33, 57, 65, 70, 131, 148, 163, 176, 237, 271, 289, 291, 292, 296, 302, 304, 306, 309, 311, 325, 359, 378, 388, 417, 444],
    [66, 133, 272, 291, 305, 408],
    [136, 199, 297, 303, 308, 320, 326, 369, 401],
    [53, 56, 67, 117, 134, 137, 175, 197, 226, 243, 293, 297, 298, 304, 307, 309, 310, 312, 321, 330, 351, 397, 402, 438, 442],
    [37, 57, 68, 216, 293, 299, 305, 308, 312, 328, 352, 380, 439],
    [119, 198, 300, 308, 321, 331],
    [72, 88, 139, 181, 201, 304, 305, 312, 370],
    [149, 182, 308, 309, 311, 440],
    [54, 150, 183, 205, 297, 323, 440],
    [61, 124, 170, 294, 317, 322, 342, 392, 421],
    [90, 172, 260, 295, 317, 319, 394, 424],
    [58, 154, 187, 238, 297, 317, 341, 383],
    [46, 61, 62, 91, 92, 156, 174, 188, 231, 234, 263, 297, 300, 314, 315, 316, 318, 320, 321, 323, 324, 366, 393, 395, 443],
    [93, 235, 298, 317, 321, 367],
    [155, 272, 304, 315, 321, 413, 426]
  ],
  #[
    [47, 307, 317, 321, 400, 412],
    [48, 63, 94, 125, 255, 308, 310, 317, 318, 319, 320, 353, 428],
    [65, 160, 184, 259, 314, 323],
    [65, 71, 99, 232, 266, 286, 313, 317, 322, 324, 355, 376, 444],
    [66, 100, 237, 317, 323, 378],
    [75, 83, 165, 305, 328, 417, 445],
    [136, 241, 307, 327, 332, 333, 346, 414],
    [51, 74, 138, 263, 326, 328, 332, 334, 348, 350, 366, 375],
    [75, 101, 245, 249, 309, 325, 327, 331, 349, 367, 387, 446],
    [84, 89, 161, 194, 304, 330],
    [86, 197, 308, 329, 331, 353, 408],
    [87, 142, 198, 246, 310, 328, 330, 353, 411, 446],
    [80, 81, 148, 165, 280, 326, 327, 335, 417, 441],
    [211, 285, 326, 334, 335, 357, 360, 386, 442],
    [54, 212, 286, 327, 333, 335, 361, 376, 401],
    [88, 166, 221, 222, 247, 287, 332, 333, 334, 362, 406],
    [75, 93, 175, 213, 229, 250, 267, 338, 402, 445, 446],
    [76, 94, 153, 215, 293, 338, 351, 352, 412, 433],
    [56, 77, 94, 158, 217, 275, 336, 337],
    [78, 153, 167, 218, 294, 340, 341, 343, 354, 433],
    [79, 168, 179, 191, 257, 339, 342, 344, 345, 425, 434],
    [154, 219, 277, 316, 339, 342, 346, 347, 354],
    [192, 314, 340, 341, 348, 349, 392, 435],
    [78, 172, 220, 297, 339, 344, 351],
    [79, 173, 264, 299, 340, 343, 352, 364, 429],
    [82, 182, 231, 270, 289, 340, 349, 352, 359, 395],
    [169, 224, 252, 281, 326, 341, 347, 348, 357, 407, 419],
    [107, 170, 225, 282, 290, 341, 346, 349, 358],
    [58, 197, 283, 327, 342, 346, 349, 350, 397, 408],
    [108, 284, 291, 328, 342, 345, 347, 348, 353, 359, 382, 398],
    [61, 198, 327, 348, 361, 411],
    [226, 308, 337, 343, 352, 413]
  ],
  #[
    [82, 99, 111, 273, 309, 337, 344, 345, 351, 353, 367, 399],
    [96, 100, 113, 159, 274, 321, 330, 331, 349, 352, 368, 437],
    [84, 117, 258, 295, 339, 341, 355, 357, 358, 390, 438, 447],
    [83, 85, 93, 119, 256, 323, 354, 356, 360, 373, 384, 445],
    [87, 93, 285, 300, 355, 386, 431, 446],
    [183, 234, 270, 303, 333, 346, 354, 358, 360, 395],
    [184, 235, 304, 347, 354, 357, 359],
    [190, 237, 305, 345, 349, 358],
    [64, 94, 123, 268, 271, 333, 355, 357, 361, 362, 378, 389],
    [65, 215, 334, 350, 360, 362, 412],
    [72, 97, 99, 226, 283, 335, 360, 361, 397, 413],
    [163, 240, 298, 365, 367, 417],
    [114, 127, 173, 295, 344, 366, 367, 373, 390, 436],
    [115, 117, 128, 191, 248, 251, 363, 367, 370, 382, 425, 448],
    [78, 103, 104, 116, 118, 177, 195, 242, 289, 303, 317, 327, 364, 367, 369, 371, 376, 378, 395, 409, 418],
    [119, 130, 178, 204, 249, 288, 304, 318, 328, 352, 363, 364, 365, 366, 368, 372, 377, 379, 382, 404, 427],
    [132, 353, 367, 379, 437],
    [104, 179, 198, 307, 366, 380, 434],
    [117, 193, 252, 311, 365, 372, 407],
    [80, 118, 243, 366, 372, 397],
    [119, 135, 253, 291, 367, 370, 371, 398, 410, 445],
    [142, 256, 355, 364, 378, 379],
    [102, 106, 108, 144, 224, 244, 260, 375, 378, 394, 419, 447],
    [108, 263, 327, 374, 380, 395],
    [111, 146, 266, 323, 334, 366, 377, 378, 384, 401],
    [226, 267, 302, 367, 376, 379, 402],
    [84, 102, 113, 148, 207, 268, 305, 324, 360, 366, 373, 374, 376, 379, 380, 381, 403, 405, 422, 441, 447],
    [149, 150, 208, 227, 269, 367, 368, 373, 377, 378, 381, 440],
    [86, 113, 187, 309, 369, 375, 378, 387, 399, 439],
    [189, 215, 276, 378, 379, 442],
    [125, 153, 284, 349, 365, 367],
    [117, 121, 235, 287, 316, 406]
  ],
  #[
    [130, 164, 355, 376, 386, 394, 414],
    [128, 214, 244, 297, 386, 395],
    [130, 134, 215, 218, 300, 333, 356, 384, 385, 387, 395, 433, 442],
    [132, 219, 328, 380, 386, 404],
    [153, 158, 254, 305, 422, 448],
    [107, 136, 360, 397, 403, 421],
    [180, 233, 354, 364, 392, 395],
    [141, 236, 260, 297, 392, 397],
    [142, 237, 280, 298, 314, 342, 390, 391, 393, 397, 398, 417, 446],
    [142, 317, 392, 400, 418, 440],
    [153, 181, 281, 301, 315, 374, 384, 395, 396, 419],
    [115, 143, 145, 153, 157, 160, 182, 183, 269, 317, 345, 357, 366, 375, 385, 386, 390, 394, 397, 399, 440, 448],
    [158, 259, 304, 394, 397, 427],
    [117, 144, 148, 158, 160, 262, 272, 308, 348, 362, 371, 389, 391, 392, 395, 396, 398, 400, 408, 413, 447, 448],
    [149, 186, 349, 372, 392, 397, 431],
    [145, 238, 352, 380, 395, 400, 404],
    [121, 148, 239, 276, 320, 393, 397, 399, 410, 444],
    [128, 162, 183, 199, 228, 257, 292, 307, 334, 376, 402, 403, 406, 412, 414, 434, 448],
    [163, 184, 186, 258, 308, 336, 377, 401, 438],
    [129, 185, 378, 389, 401, 407, 408, 422, 435],
    [172, 174, 204, 277, 367, 387, 399, 405, 410],
    [173, 188, 207, 378, 404, 411, 435],
    [273, 304, 335, 383, 401, 407, 409, 413],
    [274, 297, 346, 370, 403, 406, 408, 410, 437],
    [187, 209, 299, 306, 330, 348, 397, 403, 407, 411, 429],
    [164, 275, 366, 406, 410, 413, 418],
    [140, 165, 175, 211, 228, 276, 278, 300, 372, 400, 404, 407, 409, 411, 431, 442, 445],
    [142, 188, 212, 331, 350, 405, 408, 410, 430, 443],
    [153, 176, 177, 320, 337, 361, 401, 413, 420, 423, 444],
    [181, 319, 351, 362, 397, 406, 409, 412, 426, 429],
    [241, 292, 326, 384, 401, 415, 417, 419, 420],
    [211, 243, 295, 414, 416, 418, 422, 424, 438]
  ],
  #[
    [161, 207, 212, 296, 415, 418, 423, 439],
    [193, 218, 305, 325, 332, 363, 392, 414, 418, 425, 427, 441],
    [220, 221, 366, 393, 409, 415, 416, 417, 429, 430, 440],
    [194, 252, 346, 374, 394, 414, 420, 422, 425],
    [167, 195, 229, 253, 412, 414, 419, 421, 424, 426, 427, 432, 445],
    [170, 198, 229, 314, 389, 420, 428, 435, 446],
    [194, 234, 254, 378, 388, 403, 415, 419, 423, 424, 429],
    [232, 236, 412, 416, 422, 429, 432, 444],
    [172, 195, 255, 315, 415, 420, 422, 430],
    [201, 257, 340, 365, 417, 419, 427, 429, 448],
    [202, 230, 319, 413, 420, 427, 428, 436],
    [178, 203, 231, 259, 367, 396, 417, 420, 425, 426, 430],
    [200, 204, 230, 261, 321, 421, 426, 431, 437],
    [201, 238, 239, 264, 344, 408, 413, 418, 422, 423, 425, 430, 436],
    [203, 266, 411, 418, 424, 427, 429, 443],
    [225, 227, 235, 285, 356, 398, 410, 428, 442],
    [250, 256, 260, 291, 420, 423, 435, 436, 445],
    [240, 242, 261, 337, 339, 386, 434, 438],
    [191, 262, 340, 369, 401, 433, 435, 439, 448],
    [192, 250, 263, 342, 403, 405, 421, 432, 434, 437, 439, 446],
    [251, 277, 278, 295, 364, 426, 429, 432, 437],
    [251, 280, 297, 353, 368, 407, 428, 435, 436, 440],
    [244, 285, 308, 354, 402, 415, 433, 439, 440, 447],
    [206, 286, 309, 380, 416, 434, 435, 438, 440],
    [248, 265, 287, 312, 313, 379, 393, 395, 418, 437, 438, 439],
    [295, 297, 332, 378, 417, 442],
    [304, 308, 333, 381, 386, 410, 431, 441],
    [251, 291, 317, 411, 430, 444, 448],
    [265, 305, 323, 400, 412, 423, 443, 445],
    [325, 336, 355, 372, 410, 420, 432, 444, 446],
    [298, 328, 331, 336, 356, 392, 421, 435, 445],
    [354, 374, 378, 397, 438]
  ],
  #[
    [365, 388, 395, 397, 401, 425, 434, 443]
  ]
]

def g449FullAdj (i : Nat) : List Nat :=
  (g449FullAdjChunks.getD (i / 32) #[]).getD (i % 32) []

def sumChunks449 (f : Nat → Nat) : Nat :=
  sumRange 15 (fun c =>
    let len := if c < 14 then 32 else 1
    sumRange len (fun o => f (c * 32 + o)))

/-- All 449 vertices of `G449` have all `449 * 12 = 5,388` coordinates divisible by `7`. -/
theorem g449_all_5388_coords_divisible_by_7 :
    sumRange 15 (fun c => (g449OrigChunks.getD c #[]).size) = 449 ∧
    allRange 449 (fun i => allDiv7Vec12 (g449OrigVec i)) = true ∧
    allRange 449 (fun i => scaleVec12 7 (g449RedVec i) == g449OrigVec i) = true := by
  decide

structure Ev6 where
  a1 : Nat
  b1 : Nat
  a5 : Nat
  b5 : Nat
  a11 : Nat
  b11 : Nat
deriving DecidableEq

def computeEv6 (v : Vec12) : Ev6 :=
  ⟨eval43Nat f43PowA_1 v, eval43Nat f43PowB_1 v,
   eval43Nat f43PowA_5 v, eval43Nat f43PowB_5 v,
   eval43Nat f43PowA_11 v, eval43Nat f43PowB_11 v⟩

def ev6PassAll3 (ei ej : Ev6) : Bool :=
  (((ei.a1 + 43 - ej.a1) * (ei.b1 + 43 - ej.b1)) % 43 == 6) &&
  (((ei.a5 + 43 - ej.a5) * (ei.b5 + 43 - ej.b5)) % 43 == 6) &&
  (((ei.a11 + 43 - ej.a11) * (ei.b11 + 43 - ej.b11)) % 43 == 6)

/-- Literal precomputed `F_43` 6-tuples for all 449 vertices (chunked `15 x <=32`, verified against `computeEv6`). -/
def g449Ev6Chunks : Array (Array Ev6) := #[
  #[
    ⟨15, 24, 36, 5, 31, 33⟩, ⟨23, 14, 5, 27, 8, 29⟩, ⟨39, 9, 18, 1, 16, 19⟩, ⟨29, 17, 40, 13, 12, 39⟩,
    ⟨40, 15, 35, 14, 18, 22⟩, ⟨35, 0, 10, 2, 41, 24⟩, ⟨0, 2, 16, 12, 5, 42⟩, ⟨38, 20, 3, 25, 6, 4⟩,
    ⟨41, 11, 1, 38, 26, 6⟩, ⟨6, 1, 13, 17, 3, 2⟩, ⟨16, 40, 29, 29, 13, 32⟩, ⟨19, 42, 25, 6, 21, 22⟩,
    ⟨24, 30, 41, 8, 33, 28⟩, ⟨6, 18, 41, 26, 12, 30⟩, ⟨15, 15, 28, 28, 10, 10⟩, ⟨39, 26, 20, 38, 8, 7⟩,
    ⟨23, 31, 23, 40, 27, 39⟩, ⟨19, 12, 32, 42, 36, 13⟩, ⟨28, 27, 6, 12, 18, 27⟩, ⟨31, 23, 40, 23, 39, 27⟩,
    ⟨26, 39, 38, 20, 7, 8⟩, ⟨40, 38, 14, 36, 21, 41⟩, ⟨35, 11, 12, 33, 32, 22⟩, ⟨32, 29, 3, 24, 2, 28⟩,
    ⟨27, 2, 1, 21, 13, 9⟩, ⟨41, 1, 20, 37, 27, 42⟩, ⟨36, 17, 18, 34, 38, 23⟩, ⟨7, 7, 30, 30, 5, 5⟩,
    ⟨16, 22, 4, 0, 30, 19⟩, ⟨39, 8, 16, 4, 15, 25⟩, ⟨9, 25, 30, 29, 24, 40⟩, ⟨0, 10, 17, 6, 1, 22⟩
  ],
  #[
    ⟨4, 18, 10, 40, 4, 17⟩, ⟨42, 34, 8, 37, 15, 41⟩, ⟨7, 20, 6, 17, 12, 7⟩, ⟨2, 36, 4, 14, 23, 31⟩,
    ⟨5, 24, 16, 41, 10, 18⟩, ⟨0, 40, 14, 38, 21, 42⟩, ⟨24, 21, 9, 16, 42, 19⟩, ⟨8, 26, 12, 18, 18, 8⟩,
    ⟨3, 42, 10, 15, 29, 32⟩, ⟨20, 6, 1, 11, 23, 34⟩, ⟨1, 17, 36, 21, 21, 31⟩, ⟨39, 25, 1, 13, 24, 10⟩,
    ⟨25, 0, 35, 41, 7, 40⟩, ⟨4, 15, 13, 35, 1, 6⟩, ⟨29, 33, 23, 25, 20, 30⟩, ⟨42, 7, 37, 7, 29, 2⟩,
    ⟨37, 23, 35, 4, 40, 26⟩, ⟨26, 12, 40, 9, 5, 34⟩, ⟨21, 28, 38, 6, 16, 15⟩, ⟨16, 5, 30, 23, 9, 12⟩,
    ⟨19, 7, 26, 0, 17, 2⟩, ⟨24, 38, 42, 2, 29, 8⟩, ⟨27, 29, 40, 15, 6, 10⟩, ⟨5, 18, 28, 0, 14, 27⟩,
    ⟨13, 8, 40, 22, 34, 23⟩, ⟨40, 13, 0, 24, 10, 12⟩, ⟨34, 34, 15, 14, 39, 38⟩, ⟨28, 21, 37, 21, 22, 14⟩,
    ⟨10, 31, 8, 32, 28, 39⟩, ⟨37, 36, 11, 34, 4, 28⟩, ⟨18, 4, 3, 1, 2, 25⟩, ⟨2, 26, 23, 13, 24, 24⟩
  ],
  #[
    ⟨21, 12, 18, 24, 25, 37⟩, ⟨5, 17, 21, 26, 1, 26⟩, ⟨14, 32, 38, 39, 26, 40⟩, ⟨22, 18, 24, 25, 31, 38⟩,
    ⟨6, 23, 27, 27, 7, 27⟩, ⟨7, 30, 9, 9, 8, 24⟩, ⟨34, 35, 12, 11, 27, 13⟩, ⟨29, 28, 13, 36, 42, 23⟩,
    ⟨38, 25, 0, 38, 40, 3⟩, ⟨27, 3, 25, 24, 15, 38⟩, ⟨13, 21, 16, 9, 41, 25⟩, ⟨8, 37, 14, 6, 9, 6⟩,
    ⟨35, 36, 37, 3, 35, 34⟩, ⟨21, 11, 28, 31, 18, 21⟩, ⟨17, 11, 4, 36, 11, 15⟩, ⟨1, 16, 7, 38, 30, 4⟩,
    ⟨3, 29, 38, 21, 37, 2⟩, ⟨4, 35, 1, 22, 0, 3⟩, ⟨9, 6, 19, 17, 7, 0⟩, ⟨16, 41, 35, 8, 0, 20⟩,
    ⟨37, 7, 31, 41, 33, 27⟩, ⟨40, 9, 27, 18, 41, 17⟩, ⟨38, 13, 37, 42, 39, 28⟩, ⟨41, 15, 33, 19, 4, 18⟩,
    ⟨14, 10, 5, 13, 34, 0⟩, ⟨23, 25, 22, 26, 16, 14⟩, ⟨24, 17, 19, 32, 32, 18⟩, ⟨25, 23, 25, 33, 38, 19⟩,
    ⟨11, 1, 41, 32, 0, 12⟩, ⟨6, 17, 39, 29, 11, 36⟩, ⟨19, 34, 10, 11, 20, 8⟩, ⟨15, 38, 12, 9, 28, 0⟩
  ],
  #[
    ⟨16, 1, 18, 10, 34, 1⟩, ⟨35, 41, 29, 24, 29, 16⟩, ⟨1, 13, 3, 37, 11, 30⟩, ⟨36, 4, 35, 25, 35, 17⟩,
    ⟨2, 19, 9, 38, 17, 31⟩, ⟨36, 32, 3, 27, 0, 18⟩, ⟨2, 10, 19, 7, 17, 25⟩, ⟨14, 27, 33, 22, 0, 28⟩,
    ⟨15, 33, 39, 23, 6, 29⟩, ⟨24, 5, 13, 36, 31, 0⟩, ⟨10, 12, 25, 17, 24, 0⟩, ⟨27, 13, 28, 16, 11, 12⟩,
    ⟨11, 18, 31, 18, 30, 1⟩, ⟨30, 15, 24, 36, 19, 2⟩, ⟨14, 20, 27, 38, 38, 34⟩, ⟨26, 14, 6, 15, 3, 27⟩,
    ⟨8, 24, 20, 26, 9, 9⟩, ⟨35, 29, 23, 28, 28, 41⟩, ⟨39, 38, 37, 28, 14, 15⟩, ⟨15, 8, 19, 2, 0, 34⟩,
    ⟨23, 37, 17, 25, 40, 0⟩, ⟨1, 26, 10, 30, 26, 21⟩, ⟨9, 12, 8, 10, 23, 30⟩, ⟨4, 28, 6, 7, 34, 11⟩,
    ⟨31, 33, 9, 9, 10, 0⟩, ⟨25, 37, 2, 40, 24, 18⟩, ⟨9, 42, 5, 42, 0, 7⟩, ⟨17, 2, 20, 32, 0, 26⟩,
    ⟨32, 6, 12, 29, 25, 17⟩, ⟨22, 14, 34, 41, 21, 37⟩, ⟨26, 14, 10, 5, 5, 23⟩, ⟨0, 27, 35, 19, 20, 32⟩
  ],
  #[
    ⟨34, 36, 24, 20, 37, 31⟩, ⟨0, 8, 41, 33, 19, 2⟩, ⟨37, 38, 20, 40, 2, 21⟩, ⟨21, 0, 23, 42, 21, 10⟩,
    ⟨3, 10, 37, 10, 27, 35⟩, ⟨30, 15, 40, 12, 3, 24⟩, ⟨38, 1, 26, 41, 8, 22⟩, ⟨23, 13, 11, 25, 28, 8⟩,
    ⟨16, 27, 8, 35, 36, 7⟩, ⟨11, 0, 6, 32, 4, 31⟩, ⟨0, 32, 11, 37, 12, 39⟩, ⟨11, 8, 2, 11, 17, 30⟩,
    ⟨36, 18, 16, 22, 23, 12⟩, ⟨25, 7, 21, 27, 31, 20⟩, ⟨20, 23, 19, 24, 42, 1⟩, ⟨23, 11, 7, 11, 27, 32⟩,
    ⟨9, 29, 41, 39, 10, 19⟩, ⟨4, 22, 42, 21, 25, 29⟩, ⟨24, 25, 16, 36, 26, 2⟩, ⟨6, 35, 30, 4, 32, 27⟩,
    ⟨33, 40, 33, 6, 8, 16⟩, ⟨28, 13, 31, 3, 19, 40⟩, ⟨14, 34, 4, 2, 24, 33⟩, ⟨31, 4, 29, 16, 39, 42⟩,
    ⟨1, 0, 38, 39, 35, 6⟩, ⟨12, 24, 5, 31, 32, 4⟩, ⟨21, 39, 22, 1, 14, 18⟩, ⟨15, 26, 1, 8, 40, 37⟩,
    ⟨24, 41, 18, 21, 22, 8⟩, ⟨13, 30, 11, 32, 38, 5⟩, ⟨41, 42, 39, 16, 15, 34⟩, ⟨38, 9, 4, 15, 29, 27⟩
  ],
  #[
    ⟨7, 9, 23, 19, 12, 6⟩, ⟨10, 33, 33, 14, 10, 11⟩, ⟨23, 7, 4, 39, 19, 26⟩, ⟨18, 23, 2, 36, 30, 7⟩,
    ⟨35, 6, 30, 18, 25, 39⟩, ⟨1, 21, 4, 31, 7, 10⟩, ⟨12, 2, 14, 23, 4, 8⟩, ⟨23, 5, 19, 13, 31, 41⟩,
    ⟨7, 10, 22, 15, 7, 30⟩, ⟨29, 38, 27, 17, 26, 18⟩, ⟨24, 11, 25, 14, 37, 42⟩, ⟨10, 29, 16, 42, 20, 29⟩,
    ⟨4, 16, 11, 23, 29, 38⟩, ⟨31, 21, 14, 25, 5, 27⟩, ⟨5, 22, 17, 24, 35, 39⟩, ⟨34, 40, 8, 9, 18, 26⟩,
    ⟨20, 27, 36, 40, 16, 2⟩, ⟨1, 38, 28, 7, 14, 42⟩, ⟨40, 18, 1, 27, 3, 7⟩, ⟨3, 8, 9, 31, 41, 27⟩,
    ⟨41, 24, 7, 28, 9, 8⟩, ⟨10, 35, 15, 9, 12, 22⟩, ⟨11, 41, 21, 10, 18, 23⟩, ⟨40, 19, 37, 9, 23, 16⟩,
    ⟨35, 35, 35, 6, 34, 40⟩, ⟨6, 34, 11, 22, 5, 30⟩, ⟨21, 10, 26, 34, 17, 27⟩, ⟨23, 4, 36, 36, 20, 39⟩,
    ⟨26, 6, 32, 13, 28, 29⟩, ⟨30, 31, 42, 14, 34, 34⟩, ⟨31, 37, 5, 15, 40, 35⟩, ⟨31, 34, 21, 18, 20, 18⟩
  ],
  #[
    ⟨40, 6, 38, 31, 2, 32⟩, ⟨17, 9, 12, 3, 3, 5⟩, ⟨9, 17, 3, 12, 5, 3⟩, ⟨12, 19, 42, 32, 13, 36⟩,
    ⟨1, 8, 35, 0, 29, 33⟩, ⟨10, 23, 9, 13, 11, 4⟩, ⟨13, 25, 5, 33, 19, 37⟩, ⟨30, 26, 26, 28, 12, 20⟩,
    ⟨22, 22, 35, 35, 17, 17⟩, ⟨26, 30, 28, 26, 20, 12⟩, ⟨2, 27, 21, 1, 9, 13⟩, ⟨29, 32, 24, 3, 28, 2⟩,
    ⟨3, 33, 27, 2, 15, 14⟩, ⟨13, 14, 7, 26, 31, 6⟩, ⟨8, 30, 5, 23, 42, 30⟩, ⟨16, 16, 3, 3, 39, 39⟩,
    ⟨11, 32, 1, 0, 7, 20⟩, ⟨42, 32, 41, 11, 14, 36⟩, ⟨37, 5, 39, 8, 25, 17⟩, ⟨18, 29, 34, 29, 3, 37⟩,
    ⟨2, 34, 37, 31, 22, 26⟩, ⟨40, 7, 35, 28, 33, 7⟩, ⟨21, 4, 19, 5, 8, 2⟩, ⟨24, 6, 15, 25, 16, 35⟩,
    ⟨7, 22, 10, 33, 34, 32⟩, ⟨10, 24, 6, 10, 42, 22⟩, ⟨25, 13, 33, 5, 37, 19⟩, ⟨34, 28, 7, 18, 19, 33⟩,
    ⟨6, 24, 25, 15, 35, 16⟩, ⟨35, 42, 16, 0, 18, 3⟩, ⟨38, 30, 4, 30, 3, 34⟩, ⟨33, 3, 2, 27, 14, 15⟩
  ],
  #[
    ⟨4, 2, 21, 0, 28, 5⟩, ⟨42, 18, 19, 40, 39, 29⟩, ⟨14, 14, 37, 37, 12, 12⟩, ⟨23, 29, 11, 7, 37, 26⟩,
    ⟨0, 0, 0, 0, 0, 0⟩, ⟨21, 27, 11, 0, 26, 12⟩, ⟨11, 35, 33, 12, 22, 32⟩, ⟨38, 40, 36, 14, 41, 21⟩,
    ⟨34, 2, 31, 37, 26, 22⟩, ⟨29, 18, 29, 34, 37, 3⟩, ⟨36, 15, 19, 20, 33, 20⟩, ⟨31, 31, 17, 17, 1, 1⟩,
    ⟨20, 20, 22, 22, 9, 9⟩, ⟨15, 36, 20, 19, 20, 33⟩, ⟨24, 10, 10, 6, 22, 42⟩, ⟨10, 28, 1, 34, 5, 29⟩,
    ⟨12, 32, 6, 25, 28, 27⟩, ⟨41, 7, 40, 10, 11, 14⟩, ⟨36, 0, 41, 35, 26, 24⟩, ⟨22, 18, 32, 20, 9, 11⟩,
    ⟨32, 28, 33, 30, 7, 39⟩, ⟨18, 3, 24, 15, 33, 26⟩, ⟨42, 14, 16, 25, 31, 23⟩, ⟨11, 25, 17, 4, 11, 24⟩,
    ⟨6, 41, 15, 1, 22, 5⟩, ⟨9, 0, 11, 21, 30, 38⟩, ⟨37, 22, 24, 17, 34, 2⟩, ⟨27, 30, 3, 29, 30, 22⟩,
    ⟨16, 36, 25, 1, 41, 40⟩, ⟨19, 38, 21, 21, 6, 30⟩, ⟨40, 4, 17, 11, 39, 37⟩, ⟨0, 6, 13, 31, 4, 27⟩
  ],
  #[
    ⟨2, 26, 2, 19, 25, 16⟩, ⟨19, 27, 23, 14, 18, 42⟩, ⟨14, 0, 21, 11, 29, 23⟩, ⟨22, 29, 19, 34, 26, 32⟩,
    ⟨31, 1, 36, 4, 8, 3⟩, ⟨39, 30, 22, 33, 13, 1⟩, ⟨23, 35, 25, 35, 32, 33⟩, ⟨32, 7, 42, 5, 14, 4⟩,
    ⟨0, 38, 15, 24, 16, 39⟩, ⟨38, 11, 13, 21, 27, 20⟩, ⟨3, 40, 11, 1, 24, 29⟩, ⟨41, 13, 9, 41, 35, 10⟩,
    ⟨15, 0, 16, 1, 34, 31⟩, ⟨10, 16, 14, 41, 2, 12⟩, ⟨27, 17, 35, 36, 38, 38⟩, ⟨30, 19, 31, 13, 3, 28⟩,
    ⟨39, 34, 5, 26, 28, 42⟩, ⟨8, 28, 27, 3, 36, 35⟩, ⟨17, 0, 1, 16, 18, 6⟩, ⟨11, 30, 23, 23, 1, 25⟩,
    ⟨20, 2, 40, 36, 26, 39⟩, ⟨35, 34, 24, 31, 21, 36⟩, ⟨21, 9, 15, 16, 4, 23⟩, ⟨13, 0, 4, 4, 28, 10⟩,
    ⟨22, 15, 21, 17, 10, 24⟩, ⟨5, 8, 38, 13, 30, 8⟩, ⟨0, 24, 36, 10, 41, 32⟩, ⟨32, 13, 41, 15, 6, 40⟩,
    ⟨27, 29, 39, 12, 17, 21⟩, ⟨16, 26, 6, 38, 35, 13⟩, ⟨0, 31, 9, 40, 11, 2⟩, ⟨33, 39, 31, 9, 7, 22⟩
  ],
  #[
    ⟨6, 15, 0, 10, 31, 33⟩, ⟨26, 18, 17, 25, 32, 6⟩, ⟨8, 28, 31, 36, 38, 31⟩, ⟨35, 33, 34, 38, 14, 20⟩,
    ⟨29, 1, 19, 16, 39, 9⟩, ⟨30, 7, 25, 17, 2, 10⟩, ⟨31, 14, 0, 40, 23, 37⟩, ⟨11, 19, 29, 6, 15, 33⟩,
    ⟨38, 24, 32, 8, 34, 22⟩, ⟨12, 25, 35, 7, 21, 34⟩, ⟨7, 41, 33, 4, 32, 15⟩, ⟨39, 30, 38, 9, 40, 23⟩,
    ⟨15, 27, 31, 27, 29, 24⟩, ⟨33, 34, 7, 0, 9, 42⟩, ⟨17, 39, 10, 2, 28, 31⟩, ⟨24, 36, 0, 31, 24, 5⟩,
    ⟨19, 9, 41, 28, 35, 29⟩, ⟨3, 14, 1, 30, 11, 18⟩, ⟨12, 29, 18, 0, 36, 32⟩, ⟨25, 42, 6, 32, 30, 6⟩,
    ⟨20, 15, 4, 29, 41, 30⟩, ⟨4, 20, 7, 31, 17, 19⟩, ⟨23, 17, 0, 6, 6, 20⟩, ⟨36, 22, 23, 42, 7, 38⟩,
    ⟨37, 28, 29, 0, 13, 39⟩, ⟨23, 6, 2, 42, 18, 32⟩, ⟨9, 2, 24, 8, 18, 10⟩, ⟨32, 7, 10, 17, 10, 6⟩,
    ⟨30, 11, 20, 41, 8, 17⟩, ⟨33, 13, 16, 18, 16, 7⟩, ⟨28, 29, 14, 15, 27, 31⟩, ⟨40, 40, 22, 39, 30, 2⟩
  ],
  #[
    ⟨3, 30, 30, 0, 25, 22⟩, ⟨41, 3, 28, 40, 36, 3⟩, ⟨20, 26, 34, 0, 15, 8⟩, ⟨1, 37, 26, 10, 13, 5⟩,
    ⟨10, 9, 0, 23, 38, 19⟩, ⟨14, 38, 15, 12, 10, 12⟩, ⟨36, 23, 20, 14, 29, 0⟩, ⟨20, 28, 23, 16, 5, 32⟩,
    ⟨15, 1, 21, 13, 16, 13⟩, ⟨35, 4, 11, 2, 0, 19⟩, ⟨36, 10, 17, 3, 6, 20⟩, ⟨39, 12, 13, 23, 14, 10⟩,
    ⟨10, 36, 2, 28, 1, 9⟩, ⟨4, 4, 30, 6, 26, 41⟩, ⟨31, 9, 33, 8, 2, 30⟩, ⟨21, 17, 12, 20, 41, 7⟩,
    ⟨4, 14, 19, 33, 21, 28⟩, ⟨31, 13, 42, 30, 4, 13⟩, ⟨17, 31, 33, 15, 30, 0⟩, ⟨32, 20, 17, 10, 25, 40⟩,
    ⟨16, 25, 20, 12, 1, 29⟩, ⟨41, 35, 34, 23, 7, 11⟩, ⟨25, 40, 37, 25, 26, 0⟩, ⟨13, 31, 9, 20, 23, 37⟩,
    ⟨40, 36, 12, 22, 42, 26⟩, ⟨24, 15, 32, 34, 21, 25⟩, ⟨11, 9, 5, 5, 16, 26⟩, ⟨6, 25, 3, 2, 27, 7⟩,
    ⟨38, 14, 8, 7, 35, 15⟩, ⟨33, 30, 6, 4, 3, 39⟩, ⟨41, 16, 4, 27, 0, 5⟩, ⟨21, 21, 21, 42, 0, 33⟩
  ],
  #[
    ⟨5, 26, 24, 1, 19, 22⟩, ⟨14, 41, 41, 14, 1, 36⟩, ⟨9, 16, 1, 15, 4, 9⟩, ⟨12, 18, 40, 35, 12, 42⟩,
    ⟨13, 24, 3, 36, 18, 0⟩, ⟨22, 33, 15, 40, 13, 24⟩, ⟨17, 6, 13, 37, 24, 5⟩, ⟨1, 11, 16, 39, 0, 37⟩,
    ⟨25, 35, 11, 17, 21, 14⟩, ⟨9, 40, 14, 19, 40, 3⟩, ⟨42, 5, 36, 31, 36, 23⟩, ⟨38, 19, 14, 15, 23, 0⟩,
    ⟨8, 17, 26, 4, 41, 20⟩, ⟨13, 5, 42, 6, 10, 26⟩, ⟨21, 34, 40, 29, 7, 35⟩, ⟨16, 7, 38, 26, 18, 16⟩,
    ⟨25, 22, 12, 39, 0, 30⟩, ⟨22, 40, 3, 30, 13, 36⟩, ⟨42, 23, 33, 34, 36, 13⟩, ⟨7, 9, 31, 14, 33, 22⟩,
    ⟨2, 25, 29, 11, 1, 3⟩, ⟨28, 13, 10, 9, 20, 32⟩, ⟨17, 19, 32, 24, 31, 7⟩, ⟨18, 25, 38, 25, 37, 8⟩,
    ⟨32, 15, 7, 21, 4, 33⟩, ⟨27, 31, 5, 18, 15, 14⟩, ⟨41, 30, 24, 34, 29, 4⟩, ⟨36, 3, 22, 31, 40, 28⟩,
    ⟨42, 36, 30, 35, 35, 5⟩, ⟨6, 20, 36, 13, 6, 0⟩, ⟨34, 36, 23, 17, 5, 42⟩, ⟨40, 3, 15, 14, 38, 0⟩
  ],
  #[
    ⟨0, 39, 21, 3, 3, 27⟩, ⟨41, 0, 31, 27, 1, 38⟩, ⟨1, 2, 27, 4, 9, 28⟩, ⟨10, 17, 1, 17, 34, 42⟩,
    ⟨10, 21, 28, 35, 42, 39⟩, ⟨31, 36, 21, 9, 7, 32⟩, ⟨6, 14, 41, 13, 30, 39⟩, ⟨40, 16, 34, 1, 2, 2⟩,
    ⟨35, 32, 32, 41, 13, 26⟩, ⟨16, 0, 24, 8, 11, 23⟩, ⟨18, 25, 6, 37, 33, 10⟩, ⟨19, 31, 12, 38, 39, 11⟩,
    ⟨4, 0, 40, 22, 16, 40⟩, ⟨5, 6, 3, 23, 22, 41⟩, ⟨0, 22, 1, 20, 33, 22⟩, ⟨0, 42, 4, 5, 37, 8⟩,
    ⟨29, 17, 38, 33, 20, 38⟩, ⟨38, 16, 17, 13, 33, 8⟩, ⟨33, 32, 15, 10, 1, 32⟩, ⟨4, 31, 34, 26, 15, 22⟩,
    ⟨11, 23, 18, 30, 36, 2⟩, ⟨38, 28, 21, 32, 12, 34⟩, ⟨28, 24, 39, 25, 29, 28⟩, ⟨37, 39, 13, 38, 11, 42⟩,
    ⟨21, 1, 16, 40, 30, 31⟩, ⟨31, 26, 35, 2, 37, 18⟩, ⟨40, 41, 9, 15, 19, 32⟩, ⟨24, 3, 12, 17, 38, 21⟩,
    ⟨16, 4, 41, 24, 28, 24⟩, ⟨6, 12, 20, 36, 24, 1⟩, ⟨6, 40, 31, 38, 32, 2⟩, ⟨30, 8, 23, 5, 30, 42⟩
  ],
  #[
    ⟨14, 13, 26, 7, 6, 31⟩, ⟨23, 10, 13, 9, 4, 11⟩, ⟨4, 21, 5, 19, 2, 8⟩, ⟨24, 26, 16, 29, 19, 28⟩,
    ⟨27, 28, 12, 6, 27, 18⟩, ⟨28, 34, 18, 7, 33, 19⟩, ⟨5, 37, 8, 39, 17, 25⟩, ⟨32, 42, 11, 41, 36, 14⟩,
    ⟨8, 39, 4, 16, 25, 15⟩, ⟨41, 39, 41, 0, 34, 37⟩, ⟨17, 36, 34, 18, 23, 38⟩, ⟨1, 41, 37, 20, 42, 27⟩,
    ⟨18, 42, 40, 19, 29, 39⟩, ⟨22, 7, 33, 10, 32, 34⟩, ⟨25, 9, 29, 30, 40, 24⟩, ⟨38, 38, 24, 24, 8, 8⟩,
    ⟨0, 23, 25, 23, 35, 8⟩, ⟨8, 9, 11, 9, 40, 6⟩, ⟨35, 14, 14, 11, 16, 38⟩, ⟨1, 29, 31, 24, 41, 9⟩,
    ⟨33, 31, 4, 35, 31, 28⟩, ⟨34, 37, 10, 36, 37, 29⟩, ⟨28, 5, 38, 14, 19, 18⟩, ⟨12, 10, 41, 16, 38, 7⟩,
    ⟨2, 18, 20, 28, 34, 27⟩, ⟨18, 26, 36, 13, 22, 40⟩, ⟨26, 16, 5, 35, 42, 36⟩, ⟨31, 10, 39, 22, 26, 42⟩,
    ⟨42, 34, 6, 14, 23, 40⟩, ⟨10, 15, 20, 39, 22, 34⟩, ⟨11, 21, 26, 40, 28, 35⟩, ⟨13, 39, 37, 8, 0, 29⟩
  ],
  #[
    ⟨17, 28, 35, 42, 6, 3⟩
  ]
]

def g449Ev6 (i : Nat) : Ev6 :=
  (g449Ev6Chunks.getD (i / 32) #[]).getD (i % 32) ⟨0, 0, 0, 0, 0, 0⟩

private theorem ev6_diff_mod43 (p u v : Vec12) :
    ((eval43Nat p u + 43 - eval43Nat p v) % 43) = eval43Nat p (subVec12 u v) := by
  have hsub : dot12 p (subVec12 u v) = dot12 p u - dot12 p v := by
    unfold dot12 subVec12
    cases p; cases u; cases v
    dsimp only
    grind
  unfold eval43Nat
  rw [hsub]
  have hu0 : 0 ≤ dot12 p u % 43 := Int.emod_nonneg _ (by decide)
  have hu43 : dot12 p u % 43 < 43 := Int.emod_lt_of_pos _ (by decide)
  have hv0 : 0 ≤ dot12 p v % 43 := Int.emod_nonneg _ (by decide)
  have hv43 : dot12 p v % 43 < 43 := Int.emod_lt_of_pos _ (by decide)
  have hsub_mod : (dot12 p u - dot12 p v) % 43 = ((dot12 p u % 43) - (dot12 p v % 43)) % 43 := by
    rw [Int.sub_emod]
  rw [hsub_mod]
  omega

private theorem g449GeoEdge_imp_ev6PassAll3 (i j : Nat) (h : g449GeoEdge i j = true) :
    ev6PassAll3 (computeEv6 (g449RedVec i)) (computeEv6 (g449RedVec j)) = true := by
  have ⟨h1, h5, h11⟩ := z42_eval43_homomorphism_universal (subVec12 (g449RedVec i) (g449RedVec j)) h
  unfold passF43Pair at h1 h5 h11
  unfold ev6PassAll3 computeEv6
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h5 h11 ⊢
  have mk : ∀ (p q : Vec12),
      (eval43Nat p (subVec12 (g449RedVec i) (g449RedVec j)) *
       eval43Nat q (subVec12 (g449RedVec i) (g449RedVec j))) % 43 = 6 →
      ((eval43Nat p (g449RedVec i) + 43 - eval43Nat p (g449RedVec j)) *
       (eval43Nat q (g449RedVec i) + 43 - eval43Nat q (g449RedVec j))) % 43 = 6 := by
    intro p q hmul
    rw [Nat.mul_mod, ev6_diff_mod43 p, ev6_diff_mod43 q]
    exact hmul
  exact ⟨⟨mk f43PowA_1 f43PowB_1 h1, mk f43PowA_5 f43PowB_5 h5⟩, mk f43PowA_11 f43PowB_11 h11⟩

def g449ChunkLen (ci : Nat) : Nat := if ci < 14 then 32 else 1

def checkG449Ev6Chunk (ci : Nat) : Bool :=
  allRange (g449ChunkLen ci) (fun oi =>
    let i := ci * 32 + oi
    g449Ev6 i == computeEv6 (g449RedVec i))

def checkG449ValidChunk (ci : Nat) : Bool :=
  allRange (g449ChunkLen ci) (fun oi =>
    let i := ci * 32 + oi
    (g449UpperAdj i).all (fun j => decide (i < j ∧ j < 449) && g449GeoEdge i j))

def checkRowAgainstChunk (i : Nat) (ei : Ev6) (adj : List Nat) (j : Nat) : List Ev6 → Bool
  | [] => true
  | ej :: rest =>
    (if i < j then (if ev6PassAll3 ei ej then adj.contains j else true) else true) &&
    checkRowAgainstChunk i ei adj (j + 1) rest

def checkChunkAgainstChunk (i : Nat) (cj : Nat) (cJ : List Ev6) : List Ev6 → List (List Nat) → Bool
  | [], _ => true
  | _, [] => true
  | ei :: rE, adj :: rA =>
    checkRowAgainstChunk i ei adj (cj * 32) cJ && checkChunkAgainstChunk (i + 1) cj cJ rE rA

def checkG449NoMissFromChunk (ci : Nat) : Bool :=
  let cI := (g449Ev6Chunks.getD ci #[]).toList
  let aI := (g449UpperAdjChunks.getD ci #[]).toList
  allRange (15 - ci) (fun d =>
    let cj := ci + d
    let cJ := (g449Ev6Chunks.getD cj #[]).toList
    checkChunkAgainstChunk (ci * 32) cj cJ cI aI)

private theorem checkRowAgainstChunk_sound (i : Nat) (ei : Ev6) (adj : List Nat)
    (j0 : Nat) (l : List Ev6) :
    checkRowAgainstChunk i ei adj j0 l = true →
    ∀ oj, (hoj : oj < l.length) →
      (if i < j0 + oj then (if ev6PassAll3 ei (l[oj]'hoj) then adj.contains (j0 + oj) else true) else true) = true := by
  induction l generalizing j0 with
  | nil => intro _ oj hoj; simp at hoj
  | cons ej rest ih =>
    intro h oj hoj
    simp only [checkRowAgainstChunk, Bool.and_eq_true] at h
    cases oj with
    | zero => simpa using h.1
    | succ oj' =>
      have h1 := ih (j0 + 1) h.2 oj' (by simpa using hoj)
      have heq : j0 + 1 + oj' = j0 + (oj' + 1) := by omega
      simpa [heq] using h1

private theorem checkChunkAgainstChunk_sound (i0 cj : Nat) (cJ : List Ev6)
    (lE : List Ev6) (lA : List (List Nat)) :
    checkChunkAgainstChunk i0 cj cJ lE lA = true →
    ∀ oi, (hoiE : oi < lE.length) → (hoiA : oi < lA.length) →
      checkRowAgainstChunk (i0 + oi) (lE[oi]'hoiE) (lA[oi]'hoiA) (cj * 32) cJ = true := by
  induction lE generalizing i0 lA with
  | nil => intro _ oi hoiE _; simp at hoiE
  | cons ei rE ih =>
    cases lA with
    | nil => intro _ oi _ hoiA; simp at hoiA
    | cons adj rA =>
      intro h oi hoiE hoiA
      simp only [checkChunkAgainstChunk, Bool.and_eq_true] at h
      cases oi with
      | zero => simpa using h.1
      | succ oi' =>
        have h1 := ih (i0 + 1) rA h.2 oi' (by simpa using hoiE) (by simpa using hoiA)
        have heq : i0 + 1 + oi' = i0 + (oi' + 1) := by omega
        simpa [heq] using h1

def checkG449FullAdjChunk (ci : Nat) : Bool :=
  allRange (g449ChunkLen ci) (fun oi =>
    let i := ci * 32 + oi
    let fi := g449FullAdj i
    let ui := g449UpperAdj i
    fi.all (fun j => decide (j < 449 ∧ j ≠ i) && (if i < j then ui.contains j else (g449UpperAdj j).contains i)) &&
    ui.all (fun j => fi.contains j && (g449FullAdj j).contains i))

private theorem g449_ev6_chunk_0 : checkG449Ev6Chunk 0 = true := by decide
private theorem g449_valid_chunk_0 : checkG449ValidChunk 0 = true := by decide
private theorem g449_nomiss_chunk_0 : checkG449NoMissFromChunk 0 = true := by decide
private theorem g449_fulladj_chunk_0 : checkG449FullAdjChunk 0 = true := by decide
private theorem g449_ev6_chunk_1 : checkG449Ev6Chunk 1 = true := by decide
private theorem g449_valid_chunk_1 : checkG449ValidChunk 1 = true := by decide
private theorem g449_nomiss_chunk_1 : checkG449NoMissFromChunk 1 = true := by decide
private theorem g449_fulladj_chunk_1 : checkG449FullAdjChunk 1 = true := by decide
private theorem g449_ev6_chunk_2 : checkG449Ev6Chunk 2 = true := by decide
private theorem g449_valid_chunk_2 : checkG449ValidChunk 2 = true := by decide
private theorem g449_nomiss_chunk_2 : checkG449NoMissFromChunk 2 = true := by decide
private theorem g449_fulladj_chunk_2 : checkG449FullAdjChunk 2 = true := by decide
private theorem g449_ev6_chunk_3 : checkG449Ev6Chunk 3 = true := by decide
private theorem g449_valid_chunk_3 : checkG449ValidChunk 3 = true := by decide
private theorem g449_nomiss_chunk_3 : checkG449NoMissFromChunk 3 = true := by decide
private theorem g449_fulladj_chunk_3 : checkG449FullAdjChunk 3 = true := by decide
private theorem g449_ev6_chunk_4 : checkG449Ev6Chunk 4 = true := by decide
private theorem g449_valid_chunk_4 : checkG449ValidChunk 4 = true := by decide
private theorem g449_nomiss_chunk_4 : checkG449NoMissFromChunk 4 = true := by decide
private theorem g449_fulladj_chunk_4 : checkG449FullAdjChunk 4 = true := by decide
private theorem g449_ev6_chunk_5 : checkG449Ev6Chunk 5 = true := by decide
private theorem g449_valid_chunk_5 : checkG449ValidChunk 5 = true := by decide
private theorem g449_nomiss_chunk_5 : checkG449NoMissFromChunk 5 = true := by decide
private theorem g449_fulladj_chunk_5 : checkG449FullAdjChunk 5 = true := by decide
private theorem g449_ev6_chunk_6 : checkG449Ev6Chunk 6 = true := by decide
private theorem g449_valid_chunk_6 : checkG449ValidChunk 6 = true := by decide
private theorem g449_nomiss_chunk_6 : checkG449NoMissFromChunk 6 = true := by decide
private theorem g449_fulladj_chunk_6 : checkG449FullAdjChunk 6 = true := by decide
private theorem g449_ev6_chunk_7 : checkG449Ev6Chunk 7 = true := by decide
private theorem g449_valid_chunk_7 : checkG449ValidChunk 7 = true := by decide
private theorem g449_nomiss_chunk_7 : checkG449NoMissFromChunk 7 = true := by decide
private theorem g449_fulladj_chunk_7 : checkG449FullAdjChunk 7 = true := by decide
private theorem g449_ev6_chunk_8 : checkG449Ev6Chunk 8 = true := by decide
private theorem g449_valid_chunk_8 : checkG449ValidChunk 8 = true := by decide
private theorem g449_nomiss_chunk_8 : checkG449NoMissFromChunk 8 = true := by decide
private theorem g449_fulladj_chunk_8 : checkG449FullAdjChunk 8 = true := by decide
private theorem g449_ev6_chunk_9 : checkG449Ev6Chunk 9 = true := by decide
private theorem g449_valid_chunk_9 : checkG449ValidChunk 9 = true := by decide
private theorem g449_nomiss_chunk_9 : checkG449NoMissFromChunk 9 = true := by decide
private theorem g449_fulladj_chunk_9 : checkG449FullAdjChunk 9 = true := by decide
private theorem g449_ev6_chunk_10 : checkG449Ev6Chunk 10 = true := by decide
private theorem g449_valid_chunk_10 : checkG449ValidChunk 10 = true := by decide
private theorem g449_nomiss_chunk_10 : checkG449NoMissFromChunk 10 = true := by decide
private theorem g449_fulladj_chunk_10 : checkG449FullAdjChunk 10 = true := by decide
private theorem g449_ev6_chunk_11 : checkG449Ev6Chunk 11 = true := by decide
private theorem g449_valid_chunk_11 : checkG449ValidChunk 11 = true := by decide
private theorem g449_nomiss_chunk_11 : checkG449NoMissFromChunk 11 = true := by decide
private theorem g449_fulladj_chunk_11 : checkG449FullAdjChunk 11 = true := by decide
private theorem g449_ev6_chunk_12 : checkG449Ev6Chunk 12 = true := by decide
private theorem g449_valid_chunk_12 : checkG449ValidChunk 12 = true := by decide
private theorem g449_nomiss_chunk_12 : checkG449NoMissFromChunk 12 = true := by decide
private theorem g449_fulladj_chunk_12 : checkG449FullAdjChunk 12 = true := by decide
private theorem g449_ev6_chunk_13 : checkG449Ev6Chunk 13 = true := by decide
private theorem g449_valid_chunk_13 : checkG449ValidChunk 13 = true := by decide
private theorem g449_nomiss_chunk_13 : checkG449NoMissFromChunk 13 = true := by decide
private theorem g449_fulladj_chunk_13 : checkG449FullAdjChunk 13 = true := by decide
private theorem g449_ev6_chunk_14 : checkG449Ev6Chunk 14 = true := by decide
private theorem g449_valid_chunk_14 : checkG449ValidChunk 14 = true := by decide
private theorem g449_nomiss_chunk_14 : checkG449NoMissFromChunk 14 = true := by decide
private theorem g449_fulladj_chunk_14 : checkG449FullAdjChunk 14 = true := by decide

private theorem g449Ev6_eq (i : Nat) (hi : i < 449) :
    g449Ev6 i = computeEv6 (g449RedVec i) := by
  have hci : checkG449Ev6Chunk (i / 32) = true := by
    have hlt : i / 32 < 15 := by omega
    match h : i / 32 with
    | 0 => exact g449_ev6_chunk_0
    | 1 => exact g449_ev6_chunk_1
    | 2 => exact g449_ev6_chunk_2
    | 3 => exact g449_ev6_chunk_3
    | 4 => exact g449_ev6_chunk_4
    | 5 => exact g449_ev6_chunk_5
    | 6 => exact g449_ev6_chunk_6
    | 7 => exact g449_ev6_chunk_7
    | 8 => exact g449_ev6_chunk_8
    | 9 => exact g449_ev6_chunk_9
    | 10 => exact g449_ev6_chunk_10
    | 11 => exact g449_ev6_chunk_11
    | 12 => exact g449_ev6_chunk_12
    | 13 => exact g449_ev6_chunk_13
    | 14 => exact g449_ev6_chunk_14
    | _ + 15 => omega
  have hoi : i % 32 < g449ChunkLen (i / 32) := by
    unfold g449ChunkLen; split <;> omega
  have h := allRange_sound hci (i % 32) hoi
  have hieq : i / 32 * 32 + i % 32 = i := by omega
  simp only [hieq, beq_iff_eq] at h
  exact h

private theorem g449_upper_edge_count_2198 :
    sumChunks449 (fun i => (g449UpperAdj i).length) = 2198 := by
  decide

private theorem array_toList_getElem_eq_getD {α : Type} (arr : Array α) (d : α) (k : Nat)
    (hk : k < arr.toList.length) : arr.toList[k]'hk = arr.getD k d := by
  have hsz : k < arr.size := hk
  simp [Array.getD, hsz]

/-- Exact completeness of `G449`'s 2,198 geometric `Z[zeta_42]/7` unit-distance edges across all `100,576` pairs! -/
theorem g449_unit_edges_exact_2198_complete :
    sumChunks449 (fun i => (g449UpperAdj i).length) = 2198 ∧
    (∀ i j, i < j → j < 449 → g449GeoEdge i j = (g449UpperAdj i).contains j) := by
  refine ⟨g449_upper_edge_count_2198, ?_⟩
  intro i j hij hj
  cases hmem : (g449UpperAdj i).contains j
  · cases hgeo : g449GeoEdge i j
    · rfl
    · exfalso
      have hev := g449GeoEdge_imp_ev6PassAll3 i j hgeo
      rw [← g449Ev6_eq i (by omega), ← g449Ev6_eq j hj] at hev
      have hci_lt : i / 32 < 15 := by omega
      have hcj_lt : j / 32 < 15 := by omega
      have hcicj : i / 32 ≤ j / 32 := Nat.div_le_div_right (by omega)
      have hnm : checkG449NoMissFromChunk (i / 32) = true := by
        match h : i / 32 with
        | 0 => exact g449_nomiss_chunk_0
        | 1 => exact g449_nomiss_chunk_1
        | 2 => exact g449_nomiss_chunk_2
        | 3 => exact g449_nomiss_chunk_3
        | 4 => exact g449_nomiss_chunk_4
        | 5 => exact g449_nomiss_chunk_5
        | 6 => exact g449_nomiss_chunk_6
        | 7 => exact g449_nomiss_chunk_7
        | 8 => exact g449_nomiss_chunk_8
        | 9 => exact g449_nomiss_chunk_9
        | 10 => exact g449_nomiss_chunk_10
        | 11 => exact g449_nomiss_chunk_11
        | 12 => exact g449_nomiss_chunk_12
        | 13 => exact g449_nomiss_chunk_13
        | 14 => exact g449_nomiss_chunk_14
        | _ + 15 => omega
      unfold checkG449NoMissFromChunk at hnm
      have hszE : ∀ c, c < 15 → (g449Ev6Chunks.getD c #[]).toList.length = g449ChunkLen c := by
        have hs : allRange 15 (fun c => (g449Ev6Chunks.getD c #[]).toList.length == g449ChunkLen c) = true := by decide
        intro c hc; exact beq_iff_eq.mp (allRange_sound hs c hc)
      have hszA : ∀ c, c < 15 → (g449UpperAdjChunks.getD c #[]).toList.length = g449ChunkLen c := by
        have hs : allRange 15 (fun c => (g449UpperAdjChunks.getD c #[]).toList.length == g449ChunkLen c) = true := by decide
        intro c hc; exact beq_iff_eq.mp (allRange_sound hs c hc)
      have hoi : i % 32 < g449ChunkLen (i / 32) := by unfold g449ChunkLen; split <;> omega
      have hoj : j % 32 < g449ChunkLen (j / 32) := by unfold g449ChunkLen; split <;> omega
      have hoiE : i % 32 < (g449Ev6Chunks.getD (i / 32) #[]).toList.length := by rw [hszE (i / 32) hci_lt]; exact hoi
      have hoiA : i % 32 < (g449UpperAdjChunks.getD (i / 32) #[]).toList.length := by rw [hszA (i / 32) hci_lt]; exact hoi
      have hojE : j % 32 < (g449Ev6Chunks.getD (j / 32) #[]).toList.length := by rw [hszE (j / 32) hcj_lt]; exact hoj
      have h1 := allRange_sound hnm (j / 32 - i / 32) (by omega)
      have hcj_eq : i / 32 + (j / 32 - i / 32) = j / 32 := by omega
      simp only [hcj_eq] at h1
      have hrow := checkChunkAgainstChunk_sound _ _ _ _ _ h1 (i % 32) hoiE hoiA
      have hpair := checkRowAgainstChunk_sound _ _ _ _ _ hrow (j % 32) hojE
      have hi_eq : i / 32 * 32 + i % 32 = i := by omega
      have hj_eq : j / 32 * 32 + j % 32 = j := by omega
      have hei_eq : (g449Ev6Chunks.getD (i / 32) #[]).toList[i % 32]'hoiE = g449Ev6 i :=
        array_toList_getElem_eq_getD _ _ _ hoiE
      have hej_eq : (g449Ev6Chunks.getD (j / 32) #[]).toList[j % 32]'hojE = g449Ev6 j :=
        array_toList_getElem_eq_getD _ _ _ hojE
      have hadj_eq : (g449UpperAdjChunks.getD (i / 32) #[]).toList[i % 32]'hoiA = g449UpperAdj i :=
        array_toList_getElem_eq_getD _ _ _ hoiA
      simp only [hi_eq, hj_eq, hei_eq, hej_eq, hadj_eq, hij, ↓reduceIte] at hpair
      rw [hev, hmem] at hpair
      cases hpair
  · have hval : checkG449ValidChunk (i / 32) = true := by
      have hlt : i / 32 < 15 := by omega
      match h : i / 32 with
      | 0 => exact g449_valid_chunk_0
      | 1 => exact g449_valid_chunk_1
      | 2 => exact g449_valid_chunk_2
      | 3 => exact g449_valid_chunk_3
      | 4 => exact g449_valid_chunk_4
      | 5 => exact g449_valid_chunk_5
      | 6 => exact g449_valid_chunk_6
      | 7 => exact g449_valid_chunk_7
      | 8 => exact g449_valid_chunk_8
      | 9 => exact g449_valid_chunk_9
      | 10 => exact g449_valid_chunk_10
      | 11 => exact g449_valid_chunk_11
      | 12 => exact g449_valid_chunk_12
      | 13 => exact g449_valid_chunk_13
      | 14 => exact g449_valid_chunk_14
      | _ + 15 => omega
    have hoi : i % 32 < g449ChunkLen (i / 32) := by unfold g449ChunkLen; split <;> omega
    have h1 := allRange_sound hval (i % 32) hoi
    have hi_eq : i / 32 * 32 + i % 32 = i := by omega
    simp only [hi_eq] at h1
    have hm := list_all_mem h1 j (mem_of_contains_true hmem)
    simp only [Bool.and_eq_true] at hm
    exact hm.2

def g449TriangleCount : Nat :=
  sumChunks449 (fun a =>
    let adjA := g449UpperAdj a
    adjA.foldl (fun acc2 b =>
      let adjB := g449UpperAdj b
      acc2 + (adjA.filter (fun c => b < c && adjB.contains c)).length) 0)

/-- Certifies `g449FullAdj` symmetry, exact degree range `5 <= deg(v) <= 25`, `sum deg = 4,396`, and `483` triangles. -/
theorem g449_degree_bounds_and_483_triangles :
    (∀ i, i < 449 → checkG449FullAdjChunk (i / 32) = true) ∧
    allRange 449 (fun v => decide (5 ≤ (g449FullAdj v).length ∧ (g449FullAdj v).length ≤ 25)) = true ∧
    !(allRange 449 (fun v => (g449FullAdj v).length != 5)) = true ∧
    !(allRange 449 (fun v => (g449FullAdj v).length != 25)) = true ∧
    sumChunks449 (fun v => (g449FullAdj v).length) = 4396 ∧
    g449TriangleCount = 483 := by
  refine ⟨?_, by decide⟩
  intro i hi
  have hlt : i / 32 < 15 := by omega
  match h : i / 32 with
  | 0 => exact g449_fulladj_chunk_0
  | 1 => exact g449_fulladj_chunk_1
  | 2 => exact g449_fulladj_chunk_2
  | 3 => exact g449_fulladj_chunk_3
  | 4 => exact g449_fulladj_chunk_4
  | 5 => exact g449_fulladj_chunk_5
  | 6 => exact g449_fulladj_chunk_6
  | 7 => exact g449_fulladj_chunk_7
  | 8 => exact g449_fulladj_chunk_8
  | 9 => exact g449_fulladj_chunk_9
  | 10 => exact g449_fulladj_chunk_10
  | 11 => exact g449_fulladj_chunk_11
  | 12 => exact g449_fulladj_chunk_12
  | 13 => exact g449_fulladj_chunk_13
  | 14 => exact g449_fulladj_chunk_14
  | _ + 15 => omega

private theorem g449_no_k4_table :
    allRange 449 (fun a =>
      let adjA := g449UpperAdj a
      adjA.all (fun b =>
        let adjB := g449UpperAdj b
        adjA.all (fun c =>
          !(b < c && adjB.contains c) ||
          let adjC := g449UpperAdj c
          adjA.all (fun d => !(c < d && adjB.contains d && adjC.contains d))))) = true := by
  decide

/-- Universal geometric `K_4`-freeness of `G449` in `Z[zeta_42]/7` (using full edge completeness!). -/
theorem g449_zero_K4_geometric (a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 449)
    (eab : g449GeoEdge a b = true) (eac : g449GeoEdge a c = true) (ead : g449GeoEdge a d = true)
    (ebc : g449GeoEdge b c = true) (ebd : g449GeoEdge b d = true) (ecd : g449GeoEdge c d = true) :
    False := by
  have hcomp := g449_unit_edges_exact_2198_complete.2
  have mb : (g449UpperAdj a).contains b = true := by rw [← hcomp a b hab (by omega)]; exact eab
  have mc : (g449UpperAdj a).contains c = true := by rw [← hcomp a c (by omega) (by omega)]; exact eac
  have md : (g449UpperAdj a).contains d = true := by rw [← hcomp a d (by omega) hd]; exact ead
  have mbc : (g449UpperAdj b).contains c = true := by rw [← hcomp b c hbc (by omega)]; exact ebc
  have mbd : (g449UpperAdj b).contains d = true := by rw [← hcomp b d (by omega) hd]; exact ebd
  have mcd : (g449UpperAdj c).contains d = true := by rw [← hcomp c d hcd hd]; exact ecd
  have h1 := allRange_sound g449_no_k4_table a (by omega)
  have h2 := list_all_mem h1 b (mem_of_contains_true mb)
  have h3 := list_all_mem h2 c (mem_of_contains_true mc)
  have hlt_bc : decide (b < c) = true := decide_eq_true hbc
  simp only [hlt_bc, mbc, Bool.and_true, Bool.not_true, Bool.false_or] at h3
  have h4 := list_all_mem h3 d (mem_of_contains_true md)
  have hlt_cd : decide (c < d) = true := decide_eq_true hcd
  simp only [hlt_cd, mbd, mcd, Bool.and_true, Bool.not_true] at h4
  cases h4

-- =============================================================================
-- PILLAR 2 (U-2): H_54 BUNKBED BELL-5 TRANSFER OPERATOR & LONELY RUNNER k = 7
-- =============================================================================

-- -----------------------------------------------------------------------------
-- 2A. H_54 Bell-5 52-State Exact Edge-by-Edge Transfer Operator & Phase Window
-- -----------------------------------------------------------------------------

/-- All `B_5 = 52` canonical restricted growth strings (partitions of `{A, B, C, u, cur}`). -/
def bell5States : List (Nat × Nat × Nat × Nat × Nat) := [
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 1), (0, 0, 0, 1, 0), (0, 0, 0, 1, 1),
  (0, 0, 0, 1, 2), (0, 0, 1, 0, 0), (0, 0, 1, 0, 1), (0, 0, 1, 0, 2),
  (0, 0, 1, 1, 0), (0, 0, 1, 1, 1), (0, 0, 1, 1, 2), (0, 0, 1, 2, 0),
  (0, 0, 1, 2, 1), (0, 0, 1, 2, 2), (0, 0, 1, 2, 3), (0, 1, 0, 0, 0),
  (0, 1, 0, 0, 1), (0, 1, 0, 0, 2), (0, 1, 0, 1, 0), (0, 1, 0, 1, 1),
  (0, 1, 0, 1, 2), (0, 1, 0, 2, 0), (0, 1, 0, 2, 1), (0, 1, 0, 2, 2),
  (0, 1, 0, 2, 3), (0, 1, 1, 0, 0), (0, 1, 1, 0, 1), (0, 1, 1, 0, 2),
  (0, 1, 1, 1, 0), (0, 1, 1, 1, 1), (0, 1, 1, 1, 2), (0, 1, 1, 2, 0),
  (0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 2, 0, 0),
  (0, 1, 2, 0, 1), (0, 1, 2, 0, 2), (0, 1, 2, 0, 3), (0, 1, 2, 1, 0),
  (0, 1, 2, 1, 1), (0, 1, 2, 1, 2), (0, 1, 2, 1, 3), (0, 1, 2, 2, 0),
  (0, 1, 2, 2, 1), (0, 1, 2, 2, 2), (0, 1, 2, 2, 3), (0, 1, 2, 3, 0),
  (0, 1, 2, 3, 1), (0, 1, 2, 3, 2), (0, 1, 2, 3, 3), (0, 1, 2, 3, 4)
]

def normRgs5 (a b c d e : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let a' := 0
  let b' := if b == a then 0 else 1
  let next2 := if b == a then 1 else 2
  let c' := if c == a then a' else if c == b then b' else next2
  let next3 := if c == a || c == b then next2 else next2 + 1
  let d' := if d == a then a' else if d == b then b' else if d == c then c' else next3
  let next4 := if d == a || d == b || d == c then next3 else next3 + 1
  let e' := if e == a then a' else if e == b then b' else if e == c then c' else if e == d then d' else next4
  (a', b', c', d', e')

def isCanonicalRgs5 (p : Nat × Nat × Nat × Nat × Nat) : Bool :=
  normRgs5 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 == p

def rgsIndex (p : Nat × Nat × Nat × Nat × Nat) : Nat :=
  let rec go (idx : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Nat
    | [] => 52
    | x :: xs => if x == p then idx else go (idx + 1) xs
  go 0 bell5States

def rgsForget (p : Nat × Nat × Nat × Nat × Nat) : Nat :=
  rgsIndex (normRgs5 p.1 p.2.1 p.2.2.1 p.2.2.2.1 99)

def rgsMergeHub (h : Nat) (p : Nat × Nat × Nat × Nat × Nat) : Nat :=
  let (a, b, c, d, e) := p
  let target := if h == 0 then a else if h == 1 then b else c
  let lo := if target < e then target else e
  let hi := if target < e then e else target
  let rep := fun x => if x == hi then lo else x
  rgsIndex (normRgs5 (rep a) (rep b) (rep c) (rep d) (rep e))

theorem bell5_count_52_canonical_distinct :
    bell5States.length = 52 ∧
    bell5States.all isCanonicalRgs5 = true ∧
    allRange 52 (fun i => allRange 52 (fun j =>
      !(i < j) || (bell5States.getD i (0,0,0,0,0) != bell5States.getD j (0,0,0,0,0)))) = true := by
  decide

/-- Flat `52`-coordinate vector for `O(1)` kernel projection and zero-list-overhead Bell-5 DP. -/
structure Vec52 where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat
  s8 : Nat
  s9 : Nat
  s10 : Nat
  s11 : Nat
  s12 : Nat
  s13 : Nat
  s14 : Nat
  s15 : Nat
  s16 : Nat
  s17 : Nat
  s18 : Nat
  s19 : Nat
  s20 : Nat
  s21 : Nat
  s22 : Nat
  s23 : Nat
  s24 : Nat
  s25 : Nat
  s26 : Nat
  s27 : Nat
  s28 : Nat
  s29 : Nat
  s30 : Nat
  s31 : Nat
  s32 : Nat
  s33 : Nat
  s34 : Nat
  s35 : Nat
  s36 : Nat
  s37 : Nat
  s38 : Nat
  s39 : Nat
  s40 : Nat
  s41 : Nat
  s42 : Nat
  s43 : Nat
  s44 : Nat
  s45 : Nat
  s46 : Nat
  s47 : Nat
  s48 : Nat
  s49 : Nat
  s50 : Nat
  s51 : Nat
deriving DecidableEq

def mass52 (v : Vec52) : Nat :=
  v.s0 + v.s1 + v.s2 + v.s3 + v.s4 + v.s5 + v.s6 + v.s7 +
  v.s8 + v.s9 + v.s10 + v.s11 + v.s12 + v.s13 + v.s14 + v.s15 +
  v.s16 + v.s17 + v.s18 + v.s19 + v.s20 + v.s21 + v.s22 + v.s23 +
  v.s24 + v.s25 + v.s26 + v.s27 + v.s28 + v.s29 + v.s30 + v.s31 +
  v.s32 + v.s33 + v.s34 + v.s35 + v.s36 + v.s37 + v.s38 + v.s39 +
  v.s40 + v.s41 + v.s42 + v.s43 + v.s44 + v.s45 + v.s46 + v.s47 +
  v.s48 + v.s49 + v.s50 + v.s51

def addVec52 (u w : Vec52) : Vec52 where
  s0 := u.s0 + w.s0
  s1 := u.s1 + w.s1
  s2 := u.s2 + w.s2
  s3 := u.s3 + w.s3
  s4 := u.s4 + w.s4
  s5 := u.s5 + w.s5
  s6 := u.s6 + w.s6
  s7 := u.s7 + w.s7
  s8 := u.s8 + w.s8
  s9 := u.s9 + w.s9
  s10 := u.s10 + w.s10
  s11 := u.s11 + w.s11
  s12 := u.s12 + w.s12
  s13 := u.s13 + w.s13
  s14 := u.s14 + w.s14
  s15 := u.s15 + w.s15
  s16 := u.s16 + w.s16
  s17 := u.s17 + w.s17
  s18 := u.s18 + w.s18
  s19 := u.s19 + w.s19
  s20 := u.s20 + w.s20
  s21 := u.s21 + w.s21
  s22 := u.s22 + w.s22
  s23 := u.s23 + w.s23
  s24 := u.s24 + w.s24
  s25 := u.s25 + w.s25
  s26 := u.s26 + w.s26
  s27 := u.s27 + w.s27
  s28 := u.s28 + w.s28
  s29 := u.s29 + w.s29
  s30 := u.s30 + w.s30
  s31 := u.s31 + w.s31
  s32 := u.s32 + w.s32
  s33 := u.s33 + w.s33
  s34 := u.s34 + w.s34
  s35 := u.s35 + w.s35
  s36 := u.s36 + w.s36
  s37 := u.s37 + w.s37
  s38 := u.s38 + w.s38
  s39 := u.s39 + w.s39
  s40 := u.s40 + w.s40
  s41 := u.s41 + w.s41
  s42 := u.s42 + w.s42
  s43 := u.s43 + w.s43
  s44 := u.s44 + w.s44
  s45 := u.s45 + w.s45
  s46 := u.s46 + w.s46
  s47 := u.s47 + w.s47
  s48 := u.s48 + w.s48
  s49 := u.s49 + w.s49
  s50 := u.s50 + w.s50
  s51 := u.s51 + w.s51

def scaleVec52 (c : Nat) (v : Vec52) : Vec52 where
  s0 := c * v.s0
  s1 := c * v.s1
  s2 := c * v.s2
  s3 := c * v.s3
  s4 := c * v.s4
  s5 := c * v.s5
  s6 := c * v.s6
  s7 := c * v.s7
  s8 := c * v.s8
  s9 := c * v.s9
  s10 := c * v.s10
  s11 := c * v.s11
  s12 := c * v.s12
  s13 := c * v.s13
  s14 := c * v.s14
  s15 := c * v.s15
  s16 := c * v.s16
  s17 := c * v.s17
  s18 := c * v.s18
  s19 := c * v.s19
  s20 := c * v.s20
  s21 := c * v.s21
  s22 := c * v.s22
  s23 := c * v.s23
  s24 := c * v.s24
  s25 := c * v.s25
  s26 := c * v.s26
  s27 := c * v.s27
  s28 := c * v.s28
  s29 := c * v.s29
  s30 := c * v.s30
  s31 := c * v.s31
  s32 := c * v.s32
  s33 := c * v.s33
  s34 := c * v.s34
  s35 := c * v.s35
  s36 := c * v.s36
  s37 := c * v.s37
  s38 := c * v.s38
  s39 := c * v.s39
  s40 := c * v.s40
  s41 := c * v.s41
  s42 := c * v.s42
  s43 := c * v.s43
  s44 := c * v.s44
  s45 := c * v.s45
  s46 := c * v.s46
  s47 := c * v.s47
  s48 := c * v.s48
  s49 := c * v.s49
  s50 := c * v.s50
  s51 := c * v.s51

def toList52 (v : Vec52) : List Nat :=
[
  v.s0, v.s1, v.s2, v.s3, v.s4, v.s5, v.s6, v.s7, v.s8, v.s9, v.s10, v.s11, v.s12,
  v.s13, v.s14, v.s15, v.s16, v.s17, v.s18, v.s19, v.s20, v.s21, v.s22, v.s23, v.s24, v.s25,
  v.s26, v.s27, v.s28, v.s29, v.s30, v.s31, v.s32, v.s33, v.s34, v.s35, v.s36, v.s37, v.s38,
  v.s39, v.s40, v.s41, v.s42, v.s43, v.s44, v.s45, v.s46, v.s47, v.s48, v.s49, v.s50, v.s51
]

def unitVec52 (k : Nat) : Vec52 where
  s0 := if k == 0 then 1 else 0
  s1 := if k == 1 then 1 else 0
  s2 := if k == 2 then 1 else 0
  s3 := if k == 3 then 1 else 0
  s4 := if k == 4 then 1 else 0
  s5 := if k == 5 then 1 else 0
  s6 := if k == 6 then 1 else 0
  s7 := if k == 7 then 1 else 0
  s8 := if k == 8 then 1 else 0
  s9 := if k == 9 then 1 else 0
  s10 := if k == 10 then 1 else 0
  s11 := if k == 11 then 1 else 0
  s12 := if k == 12 then 1 else 0
  s13 := if k == 13 then 1 else 0
  s14 := if k == 14 then 1 else 0
  s15 := if k == 15 then 1 else 0
  s16 := if k == 16 then 1 else 0
  s17 := if k == 17 then 1 else 0
  s18 := if k == 18 then 1 else 0
  s19 := if k == 19 then 1 else 0
  s20 := if k == 20 then 1 else 0
  s21 := if k == 21 then 1 else 0
  s22 := if k == 22 then 1 else 0
  s23 := if k == 23 then 1 else 0
  s24 := if k == 24 then 1 else 0
  s25 := if k == 25 then 1 else 0
  s26 := if k == 26 then 1 else 0
  s27 := if k == 27 then 1 else 0
  s28 := if k == 28 then 1 else 0
  s29 := if k == 29 then 1 else 0
  s30 := if k == 30 then 1 else 0
  s31 := if k == 31 then 1 else 0
  s32 := if k == 32 then 1 else 0
  s33 := if k == 33 then 1 else 0
  s34 := if k == 34 then 1 else 0
  s35 := if k == 35 then 1 else 0
  s36 := if k == 36 then 1 else 0
  s37 := if k == 37 then 1 else 0
  s38 := if k == 38 then 1 else 0
  s39 := if k == 39 then 1 else 0
  s40 := if k == 40 then 1 else 0
  s41 := if k == 41 then 1 else 0
  s42 := if k == 42 then 1 else 0
  s43 := if k == 43 then 1 else 0
  s44 := if k == 44 then 1 else 0
  s45 := if k == 45 then 1 else 0
  s46 := if k == 46 then 1 else 0
  s47 := if k == 47 then 1 else 0
  s48 := if k == 48 then 1 else 0
  s49 := if k == 49 then 1 else 0
  s50 := if k == 50 then 1 else 0
  s51 := if k == 51 then 1 else 0

def get52 (v : Vec52) : Nat → Nat
  | 0 => v.s0
  | 1 => v.s1
  | 2 => v.s2
  | 3 => v.s3
  | 4 => v.s4
  | 5 => v.s5
  | 6 => v.s6
  | 7 => v.s7
  | 8 => v.s8
  | 9 => v.s9
  | 10 => v.s10
  | 11 => v.s11
  | 12 => v.s12
  | 13 => v.s13
  | 14 => v.s14
  | 15 => v.s15
  | 16 => v.s16
  | 17 => v.s17
  | 18 => v.s18
  | 19 => v.s19
  | 20 => v.s20
  | 21 => v.s21
  | 22 => v.s22
  | 23 => v.s23
  | 24 => v.s24
  | 25 => v.s25
  | 26 => v.s26
  | 27 => v.s27
  | 28 => v.s28
  | 29 => v.s29
  | 30 => v.s30
  | 31 => v.s31
  | 32 => v.s32
  | 33 => v.s33
  | 34 => v.s34
  | 35 => v.s35
  | 36 => v.s36
  | 37 => v.s37
  | 38 => v.s38
  | 39 => v.s39
  | 40 => v.s40
  | 41 => v.s41
  | 42 => v.s42
  | 43 => v.s43
  | 44 => v.s44
  | 45 => v.s45
  | 46 => v.s46
  | 47 => v.s47
  | 48 => v.s48
  | 49 => v.s49
  | 50 => v.s50
  | 51 => v.s51
  | _ => 0

def mapForget (v : Vec52) : Vec52 where
  s0 := 0
  s1 := v.s0 + v.s1
  s2 := 0
  s3 := 0
  s4 := v.s2 + v.s3 + v.s4
  s5 := 0
  s6 := 0
  s7 := v.s5 + v.s6 + v.s7
  s8 := 0
  s9 := 0
  s10 := v.s8 + v.s9 + v.s10
  s11 := 0
  s12 := 0
  s13 := 0
  s14 := v.s11 + v.s12 + v.s13 + v.s14
  s15 := 0
  s16 := 0
  s17 := v.s15 + v.s16 + v.s17
  s18 := 0
  s19 := 0
  s20 := v.s18 + v.s19 + v.s20
  s21 := 0
  s22 := 0
  s23 := 0
  s24 := v.s21 + v.s22 + v.s23 + v.s24
  s25 := 0
  s26 := 0
  s27 := v.s25 + v.s26 + v.s27
  s28 := 0
  s29 := 0
  s30 := v.s28 + v.s29 + v.s30
  s31 := 0
  s32 := 0
  s33 := 0
  s34 := v.s31 + v.s32 + v.s33 + v.s34
  s35 := 0
  s36 := 0
  s37 := 0
  s38 := v.s35 + v.s36 + v.s37 + v.s38
  s39 := 0
  s40 := 0
  s41 := 0
  s42 := v.s39 + v.s40 + v.s41 + v.s42
  s43 := 0
  s44 := 0
  s45 := 0
  s46 := v.s43 + v.s44 + v.s45 + v.s46
  s47 := 0
  s48 := 0
  s49 := 0
  s50 := 0
  s51 := v.s47 + v.s48 + v.s49 + v.s50 + v.s51

def mapHub0 (v : Vec52) : Vec52 where
  s0 := v.s0 + v.s1 + v.s3 + v.s6 + v.s9 + v.s16 + v.s19 + v.s26 + v.s29
  s1 := 0
  s2 := v.s2 + v.s4 + v.s12 + v.s22 + v.s32
  s3 := 0
  s4 := 0
  s5 := v.s5 + v.s7 + v.s13 + v.s36 + v.s40
  s6 := 0
  s7 := 0
  s8 := v.s8 + v.s10 + v.s44
  s9 := 0
  s10 := 0
  s11 := v.s11 + v.s14 + v.s48
  s12 := 0
  s13 := 0
  s14 := 0
  s15 := v.s15 + v.s17 + v.s23 + v.s37 + v.s45
  s16 := 0
  s17 := 0
  s18 := v.s18 + v.s20 + v.s41
  s19 := 0
  s20 := 0
  s21 := v.s21 + v.s24 + v.s49
  s22 := 0
  s23 := 0
  s24 := 0
  s25 := v.s25 + v.s27 + v.s33
  s26 := 0
  s27 := 0
  s28 := v.s28 + v.s30
  s29 := 0
  s30 := 0
  s31 := v.s31 + v.s34
  s32 := 0
  s33 := 0
  s34 := 0
  s35 := v.s35 + v.s38 + v.s50
  s36 := 0
  s37 := 0
  s38 := 0
  s39 := v.s39 + v.s42
  s40 := 0
  s41 := 0
  s42 := 0
  s43 := v.s43 + v.s46
  s44 := 0
  s45 := 0
  s46 := 0
  s47 := v.s47 + v.s51
  s48 := 0
  s49 := 0
  s50 := 0
  s51 := 0

def mapHub1 (v : Vec52) : Vec52 where
  s0 := v.s0 + v.s1 + v.s3 + v.s6 + v.s9 + v.s15 + v.s18 + v.s25 + v.s28
  s1 := 0
  s2 := v.s2 + v.s4 + v.s12 + v.s21 + v.s31
  s3 := 0
  s4 := 0
  s5 := v.s5 + v.s7 + v.s13 + v.s35 + v.s39
  s6 := 0
  s7 := 0
  s8 := v.s8 + v.s10 + v.s43
  s9 := 0
  s10 := 0
  s11 := v.s11 + v.s14 + v.s47
  s12 := 0
  s13 := 0
  s14 := 0
  s15 := 0
  s16 := v.s16 + v.s17
  s17 := 0
  s18 := 0
  s19 := v.s19 + v.s20 + v.s23
  s20 := 0
  s21 := 0
  s22 := v.s22 + v.s24
  s23 := 0
  s24 := 0
  s25 := 0
  s26 := v.s26 + v.s27 + v.s37
  s27 := 0
  s28 := 0
  s29 := v.s29 + v.s30 + v.s33 + v.s41 + v.s45
  s30 := 0
  s31 := 0
  s32 := v.s32 + v.s34 + v.s49
  s33 := 0
  s34 := 0
  s35 := 0
  s36 := v.s36 + v.s38
  s37 := 0
  s38 := 0
  s39 := 0
  s40 := v.s40 + v.s42 + v.s50
  s41 := 0
  s42 := 0
  s43 := 0
  s44 := v.s44 + v.s46
  s45 := 0
  s46 := 0
  s47 := 0
  s48 := v.s48 + v.s51
  s49 := 0
  s50 := 0
  s51 := 0

def mapHub2 (v : Vec52) : Vec52 where
  s0 := v.s0 + v.s1 + v.s3 + v.s5 + v.s8 + v.s16 + v.s19 + v.s25 + v.s28
  s1 := 0
  s2 := v.s2 + v.s4 + v.s11 + v.s22 + v.s31
  s3 := 0
  s4 := 0
  s5 := 0
  s6 := v.s6 + v.s7
  s7 := 0
  s8 := 0
  s9 := v.s9 + v.s10 + v.s13
  s10 := 0
  s11 := 0
  s12 := v.s12 + v.s14
  s13 := 0
  s14 := 0
  s15 := v.s15 + v.s17 + v.s23 + v.s35 + v.s43
  s16 := 0
  s17 := 0
  s18 := v.s18 + v.s20 + v.s39
  s19 := 0
  s20 := 0
  s21 := v.s21 + v.s24 + v.s47
  s22 := 0
  s23 := 0
  s24 := 0
  s25 := 0
  s26 := v.s26 + v.s27 + v.s36
  s27 := 0
  s28 := 0
  s29 := v.s29 + v.s30 + v.s33 + v.s40 + v.s44
  s30 := 0
  s31 := 0
  s32 := v.s32 + v.s34 + v.s48
  s33 := 0
  s34 := 0
  s35 := 0
  s36 := 0
  s37 := v.s37 + v.s38
  s38 := 0
  s39 := 0
  s40 := 0
  s41 := v.s41 + v.s42
  s42 := 0
  s43 := 0
  s44 := 0
  s45 := v.s45 + v.s46 + v.s50
  s46 := 0
  s47 := 0
  s48 := 0
  s49 := v.s49 + v.s51
  s50 := 0
  s51 := 0

private theorem mass_addVec52 (u w : Vec52) : mass52 (addVec52 u w) = mass52 u + mass52 w := by
  unfold mass52 addVec52; dsimp only; omega

private theorem mass_scaleVec52 (c : Nat) (v : Vec52) : mass52 (scaleVec52 c v) = c * mass52 v := by
  unfold mass52 scaleVec52; dsimp only
  simp only [Nat.mul_add]

private theorem mass_mapForget (v : Vec52) : mass52 (mapForget v) = mass52 v := by
  unfold mass52 mapForget; dsimp only; omega

private theorem mass_mapHub0 (v : Vec52) : mass52 (mapHub0 v) = mass52 v := by
  unfold mass52 mapHub0; dsimp only; omega

private theorem mass_mapHub1 (v : Vec52) : mass52 (mapHub1 v) = mass52 v := by
  unfold mass52 mapHub1; dsimp only; omega

private theorem mass_mapHub2 (v : Vec52) : mass52 (mapHub2 v) = mass52 v := by
  unfold mass52 mapHub2; dsimp only; omega

/-- Edge-step mass conservation for any mass-preserving Bell-5 transition operator `M`. -/
theorem stepEdge_mass_conserved (M : Vec52 → Vec52) (hM : ∀ v, mass52 (M v) = mass52 v)
    (num q : Nat) (v : Vec52) :
    mass52 (addVec52 (scaleVec52 num (M v)) (scaleVec52 q v)) = (num + q) * mass52 v := by
  rw [mass_addVec52, mass_scaleVec52, mass_scaleVec52, hM, ← Nat.add_mul]

/-- Exact match between the `Vec52` transition maps and the canonical RGS union-find definitions on all 52 states. -/
theorem h54_transfer_maps_in_bounds :
    allRange 52 (fun i =>
      let p := bell5States.getD i (0, 0, 0, 0, 0)
      (toList52 (mapForget (unitVec52 i)) == toList52 (unitVec52 (rgsForget p))) &&
      (toList52 (mapHub0 (unitVec52 i)) == toList52 (unitVec52 (rgsMergeHub 0 p))) &&
      (toList52 (mapHub1 (unitVec52 i)) == toList52 (unitVec52 (rgsMergeHub 1 p))) &&
      (toList52 (mapHub2 (unitVec52 i)) == toList52 (unitVec52 (rgsMergeHub 2 p))) &&
      decide (rgsForget p < 52 ∧ rgsMergeHub 0 p < 52 ∧ rgsMergeHub 1 p < 52 ∧ rgsMergeHub 2 p < 52)) = true := by
  decide

inductive H54EdgeKind where
  | path : H54EdgeKind
  | hub0 : H54EdgeKind
  | hub1 : H54EdgeKind
  | hub2 : H54EdgeKind
deriving DecidableEq

def h54HasSpoke (h k : Nat) : Bool :=
  if h == 0 then (k <= 9) || (26 <= k && k <= 35)
  else if h == 1 then (16 <= k && k <= 45)
  else (k <= 19) || (41 <= k && k <= 50)

def h54VertexEdges (k : Nat) : List H54EdgeKind :=
  (if k > 0 then [.path] else []) ++
  (if h54HasSpoke 0 k then [.hub0] else []) ++
  (if h54HasSpoke 1 k then [.hub1] else []) ++
  (if h54HasSpoke 2 k then [.hub2] else [])

def h54BuildRange (start : Nat) : Nat → List H54EdgeKind
  | 0 => []
  | n + 1 => h54VertexEdges start ++ h54BuildRange (start + 1) n

def h54VBlock0 : List H54EdgeKind := [.hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub2, .path, .hub2, .path, .hub2]
def h54VBlock1 : List H54EdgeKind := [.path, .hub2, .path, .hub2, .path, .hub2, .path, .hub1, .hub2, .path, .hub1, .hub2, .path, .hub1, .hub2, .path, .hub1, .hub2, .path, .hub1, .path, .hub1, .path, .hub1, .path, .hub1, .path, .hub1, .path, .hub1]
def h54VBlock2 : List H54EdgeKind := [.path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub1, .path, .hub1]
def h54VBlock3 : List H54EdgeKind := [.path, .hub1, .path, .hub1, .path, .hub1, .path, .hub1, .hub2, .path, .hub1, .hub2, .path, .hub1, .hub2, .path, .hub1, .hub2, .path, .hub1, .hub2, .path, .hub2, .path, .hub2, .path, .hub2, .path, .hub2, .path, .hub2]

def h54Seg0 : List H54EdgeKind := [.hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub0]
def h54Seg1 : List H54EdgeKind := [.hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2]
def h54Seg2 : List H54EdgeKind := [.path, .hub0, .hub2, .path, .hub0, .hub2, .path, .hub0, .hub2, .path]
def h54Seg3 : List H54EdgeKind := [.hub2, .path, .hub2, .path, .hub2, .path, .hub2, .path, .hub2, .path]
def h54Seg4 : List H54EdgeKind := [.hub2, .path, .hub1, .hub2, .path, .hub1, .hub2, .path, .hub1, .hub2]
def h54Seg5 : List H54EdgeKind := [.path, .hub1, .hub2, .path, .hub1, .path, .hub1, .path, .hub1, .path]
def h54Seg6 : List H54EdgeKind := [.hub1, .path, .hub1, .path, .hub1, .path, .hub0, .hub1, .path, .hub0]
def h54Seg7 : List H54EdgeKind := [.hub1, .path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub0, .hub1]
def h54Seg8 : List H54EdgeKind := [.path, .hub0, .hub1, .path, .hub0, .hub1, .path, .hub0, .hub1, .path]
def h54Seg9 : List H54EdgeKind := [.hub0, .hub1, .path, .hub0, .hub1, .path, .hub1, .path, .hub1, .path]
def h54Seg10 : List H54EdgeKind := [.hub1, .path, .hub1, .path, .hub1, .path, .hub1, .hub2, .path, .hub1]
def h54Seg11 : List H54EdgeKind := [.hub2, .path, .hub1, .hub2, .path, .hub1, .hub2, .path, .hub1, .hub2]
def h54Seg12 : List H54EdgeKind := [.path, .hub2, .path, .hub2, .path, .hub2, .path, .hub2, .path, .hub2]

def h54EdgeSchedule : List H54EdgeKind :=
  h54Seg0 ++ h54Seg1 ++ h54Seg2 ++ h54Seg3 ++ h54Seg4 ++ h54Seg5 ++ h54Seg6 ++ h54Seg7 ++ h54Seg8 ++ h54Seg9 ++ h54Seg10 ++ h54Seg11 ++ h54Seg12

def countKind (e : H54EdgeKind) : List H54EdgeKind → Nat
  | [] => 0
  | x :: xs => (if x == e then 1 else 0) + countKind e xs

private theorem countKind_append (e : H54EdgeKind) (a b : List H54EdgeKind) :
    countKind e (a ++ b) = countKind e a + countKind e b := by
  induction a with
  | nil => simp [countKind]
  | cons x xs ih => simp [countKind, ih]; omega

theorem h54_edge_and_spoke_counts :
    h54EdgeSchedule = (h54BuildRange 0 13 ++ h54BuildRange 13 13 ++ h54BuildRange 26 12 ++ h54BuildRange 38 13) ∧
    h54EdgeSchedule.length = 130 ∧
    countKind .path h54EdgeSchedule = 50 ∧
    countKind .hub0 h54EdgeSchedule = 20 ∧
    countKind .hub1 h54EdgeSchedule = 30 ∧
    countKind .hub2 h54EdgeSchedule = 30 := by
  have hb0 : h54BuildRange 0 13 = h54VBlock0 := by decide
  have hb1 : h54BuildRange 13 13 = h54VBlock1 := by decide
  have hb2 : h54BuildRange 26 12 = h54VBlock2 := by decide
  have hb3 : h54BuildRange 38 13 = h54VBlock3 := by decide
  have hsched_eq : h54EdgeSchedule = h54VBlock0 ++ h54VBlock1 ++ h54VBlock2 ++ h54VBlock3 := rfl
  refine ⟨by rw [hb0, hb1, hb2, hb3]; exact hsched_eq, ?_, ?_, ?_, ?_, ?_⟩
  · unfold h54EdgeSchedule; simp only [List.length_append]; decide
  · unfold h54EdgeSchedule; simp only [countKind_append]; decide
  · unfold h54EdgeSchedule; simp only [countKind_append]; decide
  · unfold h54EdgeSchedule; simp only [countKind_append]; decide
  · unfold h54EdgeSchedule; simp only [countKind_append]; decide

def applyH54Edge (num q : Nat) (v : Vec52) : H54EdgeKind → Vec52
  | .path => addVec52 (scaleVec52 q (mapForget v)) (scaleVec52 num v)
  | .hub0 => addVec52 (scaleVec52 num (mapHub0 v)) (scaleVec52 q v)
  | .hub1 => addVec52 (scaleVec52 num (mapHub1 v)) (scaleVec52 q v)
  | .hub2 => addVec52 (scaleVec52 num (mapHub2 v)) (scaleVec52 q v)

def runH54Schedule (num q : Nat) (v : Vec52) : List H54EdgeKind → Vec52
  | [] => v
  | e :: es => runH54Schedule num q (applyH54Edge num q v e) es

theorem runH54Schedule_append (num q : Nat) (v : Vec52) (es1 es2 : List H54EdgeKind) :
    runH54Schedule num q v (es1 ++ es2) = runH54Schedule num q (runH54Schedule num q v es1) es2 := by
  induction es1 generalizing v with
  | nil => rfl
  | cons e tl ih => exact ih (applyH54Edge num q v e)

def h54InitVec : Vec52 := unitVec52 50

def runH54 (num q : Nat) : Vec52 :=
  runH54Schedule num q h54InitVec h54EdgeSchedule

private theorem mass_applyH54Edge (num q : Nat) (v : Vec52) (e : H54EdgeKind) :
    mass52 (applyH54Edge num q v e) = (num + q) * mass52 v := by
  cases e with
  | path =>
    unfold applyH54Edge
    rw [stepEdge_mass_conserved mapForget mass_mapForget q num v, Nat.add_comm]
  | hub0 => exact stepEdge_mass_conserved mapHub0 mass_mapHub0 num q v
  | hub1 => exact stepEdge_mass_conserved mapHub1 mass_mapHub1 num q v
  | hub2 => exact stepEdge_mass_conserved mapHub2 mass_mapHub2 num q v

private theorem mass_runH54Schedule (num q : Nat) (es : List H54EdgeKind) :
    ∀ v : Vec52, mass52 (runH54Schedule num q v es) = (num + q) ^ es.length * mass52 v := by
  induction es with
  | nil => intro v; simp [runH54Schedule]
  | cons e tl ih =>
    intro v
    simp only [runH54Schedule, List.length_cons]
    rw [ih, mass_applyH54Edge, Nat.pow_succ]
    grind

/-- Universal exact mass conservation `sum(D_50) = (num + q)^130` for ALL `num, q : Nat`. -/
theorem h54_mass_conservation_universal (num q : Nat) :
    mass52 (runH54 num q) = (num + q) ^ 130 := by
  unfold runH54
  rw [mass_runH54Schedule, h54_edge_and_spoke_counts.2.1]
  have h1 : mass52 h54InitVec = 1 := by decide
  rw [h1, Nat.mul_one]

/-- Exact 7-vertex glued-graph reachability via closed-form 3-hub (`{A, B, C}`) transitive closure (`O(1)`). -/
def glueStayCross (p1 p2 : Nat × Nat × Nat × Nat × Nat) : Bool × Bool :=
  let (a1, b1, c1, u1, v1) := p1
  let (a2, b2, c2, _u2, v2) := p2
  let eAB := (a1 == b1) || (a2 == b2)
  let eAC := (a1 == c1) || (a2 == c2)
  let eBC := (b1 == c1) || (b2 == c2)
  let rAB := eAB || (eAC && eBC)
  let rAC := eAC || (eAB && eBC)
  let rBC := eBC || (eAB && eAC)
  let uA := (u1 == a1)
  let uB := (u1 == b1)
  let uC := (u1 == c1)
  let gA := uA || (uB && rAB) || (uC && rAC)
  let gB := uB || (uA && rAB) || (uC && rBC)
  let gC := uC || (uA && rAC) || (uB && rBC)
  let gp := (u1 == v1) || (gA && (v1 == a1)) || (gB && (v1 == b1)) || (gC && (v1 == c1))
  let gm := (gA && (v2 == a2)) || (gB && (v2 == b2)) || (gC && (v2 == c2))
  (gp, gm)

/-- `Q(i, j) = +1` (stay-only), `-1` (cross-only), `0` (neutral). -/
def h54KernelQ (i j : Nat) : Int :=
  let p1 := bell5States.getD i (0, 0, 0, 0, 0)
  let p2 := bell5States.getD j (0, 0, 0, 0, 0)
  let (gp, gm) := glueStayCross p1 p2
  if gp && !gm then 1 else if gm && !gp then -1 else 0

def h54StayRow : Nat → List Nat
  | 0 => [1, 3, 4, 7, 10, 13, 14, 17, 20, 23, 24, 27, 30, 33, 34, 38, 42, 46, 50, 51]
  | 1 => []
  | 2 => []
  | 3 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
  | 4 => []
  | 5 => [1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 17, 20, 23, 24, 27, 30, 33, 34, 37, 38, 41, 42, 45, 46, 49, 50, 51]
  | 6 => [1, 3, 4, 17, 20, 23, 24, 27, 30, 33, 34]
  | 7 => []
  | 8 => [1, 3, 4, 17, 20, 23, 24, 27, 30, 33, 34]
  | 9 => [1, 3, 4, 5, 7, 8, 10, 11, 13, 14, 17, 20, 23, 24, 27, 30, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 50, 51]
  | 10 => []
  | 11 => []
  | 12 => []
  | 13 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
  | 14 => []
  | 15 => [1, 3, 4, 7, 10, 13, 14, 16, 17, 19, 20, 22, 23, 24, 27, 30, 33, 34, 36, 38, 40, 42, 44, 46, 48, 50, 51]
  | 16 => [1, 3, 4, 7, 10, 13, 14, 27, 30, 33, 34]
  | 17 => []
  | 18 => [1, 3, 4, 7, 10, 13, 14, 27, 30, 33, 34]
  | 19 => [1, 3, 4, 7, 10, 13, 14, 15, 17, 18, 20, 21, 23, 24, 27, 30, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 50, 51]
  | 20 => []
  | 21 => []
  | 22 => []
  | 23 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
  | 24 => []
  | 25 => [1, 3, 4, 7, 10, 13, 14, 17, 20, 23, 24, 26, 27, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51]
  | 26 => [1, 3, 4, 7, 10, 13, 14, 17, 20, 23, 24]
  | 27 => []
  | 28 => [1, 3, 4, 7, 10, 13, 14, 17, 20, 23, 24]
  | 29 => [1, 3, 4, 7, 10, 13, 14, 17, 20, 23, 24, 25, 27, 28, 30, 31, 33, 34, 35, 38, 39, 42, 43, 46, 47, 50, 51]
  | 30 => []
  | 31 => []
  | 32 => []
  | 33 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
  | 34 => []
  | 35 => [1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51]
  | 36 => [1, 3, 4, 6, 7, 9, 10, 12, 13, 14]
  | 37 => [1, 3, 4, 16, 17, 19, 20, 22, 23, 24]
  | 38 => []
  | 39 => [1, 3, 4, 6, 7, 9, 10, 12, 13, 14]
  | 40 => [1, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 25, 27, 28, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 50, 51]
  | 41 => [1, 3, 4, 25, 27, 28, 30, 31, 33, 34]
  | 42 => []
  | 43 => [1, 3, 4, 16, 17, 19, 20, 22, 23, 24]
  | 44 => [1, 3, 4, 25, 27, 28, 30, 31, 33, 34]
  | 45 => [1, 3, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 50, 51]
  | 46 => []
  | 47 => []
  | 48 => []
  | 49 => []
  | 50 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
  | 51 => []
  | _ => []

def h54CrossRow : Nat → List Nat
  | 0 => []
  | 1 => [0, 2, 5, 6, 8, 9, 11, 12, 15, 16, 18, 19, 21, 22, 25, 26, 28, 29, 31, 32, 35, 36, 37, 39, 40, 41, 43, 44, 45, 47, 48, 49]
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => [5, 8, 11, 35, 36, 39, 40, 43, 44, 47, 48]
  | 7 => [0, 2, 5, 8, 11, 15, 16, 18, 19, 21, 22, 25, 26, 28, 29, 31, 32, 35, 36, 39, 40, 43, 44, 47, 48]
  | 8 => [6, 9, 12, 37, 41, 45, 49]
  | 9 => []
  | 10 => [0, 2, 6, 9, 12, 15, 16, 18, 19, 21, 22, 25, 26, 28, 29, 31, 32, 37, 41, 45, 49]
  | 11 => []
  | 12 => []
  | 13 => []
  | 14 => []
  | 15 => []
  | 16 => [15, 18, 21, 35, 37, 39, 41, 43, 45, 47, 49]
  | 17 => [0, 2, 5, 6, 8, 9, 11, 12, 15, 18, 21, 25, 26, 28, 29, 31, 32, 35, 37, 39, 41, 43, 45, 47, 49]
  | 18 => [16, 19, 22, 36, 40, 44, 48]
  | 19 => []
  | 20 => [0, 2, 5, 6, 8, 9, 11, 12, 16, 19, 22, 25, 26, 28, 29, 31, 32, 36, 40, 44, 48]
  | 21 => []
  | 22 => []
  | 23 => []
  | 24 => []
  | 25 => []
  | 26 => [25, 28, 31, 35, 39, 43, 47]
  | 27 => [0, 2, 5, 6, 8, 9, 11, 12, 15, 16, 18, 19, 21, 22, 25, 28, 31, 35, 39, 43, 47]
  | 28 => [26, 29, 32, 36, 37, 40, 41, 44, 45, 48, 49]
  | 29 => []
  | 30 => [0, 2, 5, 6, 8, 9, 11, 12, 15, 16, 18, 19, 21, 22, 26, 29, 32, 36, 37, 40, 41, 44, 45, 48, 49]
  | 31 => []
  | 32 => []
  | 33 => []
  | 34 => []
  | 35 => []
  | 36 => [15, 18, 21, 25, 28, 31, 35, 39, 43, 47]
  | 37 => [5, 8, 11, 25, 28, 31, 35, 39, 43, 47]
  | 38 => [0, 2, 5, 8, 11, 15, 18, 21, 25, 28, 31, 35, 39, 43, 47]
  | 39 => [16, 19, 22, 26, 29, 32, 36, 40, 44, 48]
  | 40 => []
  | 41 => [5, 8, 11, 16, 19, 22, 36, 40, 44, 48]
  | 42 => [0, 2, 5, 8, 11, 16, 19, 22, 26, 29, 32, 36, 40, 44, 48]
  | 43 => [6, 9, 12, 26, 29, 32, 37, 41, 45, 49]
  | 44 => [6, 9, 12, 15, 18, 21, 37, 41, 45, 49]
  | 45 => []
  | 46 => [0, 2, 6, 9, 12, 15, 18, 21, 26, 29, 32, 37, 41, 45, 49]
  | 47 => []
  | 48 => []
  | 49 => []
  | 50 => []
  | 51 => []
  | _ => []

/-- Exact bilinear forms `D^T Q_+ D` and `D^T Q_- D` in `O(52)` field multiplications. -/
def h54StayVec (v : Vec52) : Nat :=
  v.s0 * (v.s1 + v.s3 + v.s4 + v.s7 + v.s10 + v.s13 + v.s14 + v.s17 + v.s20 + v.s23 + v.s24 + v.s27 + v.s30 + v.s33 + v.s34 + v.s38 + v.s42 + v.s46 + v.s50 + v.s51) +
  v.s3 * (v.s0 + v.s1 + v.s2 + v.s3 + v.s4 + v.s5 + v.s6 + v.s7 + v.s8 + v.s9 + v.s10 + v.s11 + v.s12 + v.s13 + v.s14 + v.s15 + v.s16 + v.s17 + v.s18 + v.s19 + v.s20 + v.s21 + v.s22 + v.s23 + v.s24 + v.s25 + v.s26 + v.s27 + v.s28 + v.s29 + v.s30 + v.s31 + v.s32 + v.s33 + v.s34 + v.s35 + v.s36 + v.s37 + v.s38 + v.s39 + v.s40 + v.s41 + v.s42 + v.s43 + v.s44 + v.s45 + v.s46 + v.s47 + v.s48 + v.s49 + v.s50 + v.s51) +
  v.s5 * (v.s1 + v.s3 + v.s4 + v.s6 + v.s7 + v.s9 + v.s10 + v.s12 + v.s13 + v.s14 + v.s17 + v.s20 + v.s23 + v.s24 + v.s27 + v.s30 + v.s33 + v.s34 + v.s37 + v.s38 + v.s41 + v.s42 + v.s45 + v.s46 + v.s49 + v.s50 + v.s51) +
  v.s6 * (v.s1 + v.s3 + v.s4 + v.s17 + v.s20 + v.s23 + v.s24 + v.s27 + v.s30 + v.s33 + v.s34) +
  v.s8 * (v.s1 + v.s3 + v.s4 + v.s17 + v.s20 + v.s23 + v.s24 + v.s27 + v.s30 + v.s33 + v.s34) +
  v.s9 * (v.s1 + v.s3 + v.s4 + v.s5 + v.s7 + v.s8 + v.s10 + v.s11 + v.s13 + v.s14 + v.s17 + v.s20 + v.s23 + v.s24 + v.s27 + v.s30 + v.s33 + v.s34 + v.s35 + v.s36 + v.s38 + v.s39 + v.s40 + v.s42 + v.s43 + v.s44 + v.s46 + v.s47 + v.s48 + v.s50 + v.s51) +
  v.s13 * (v.s0 + v.s1 + v.s2 + v.s3 + v.s4 + v.s5 + v.s6 + v.s7 + v.s8 + v.s9 + v.s10 + v.s11 + v.s12 + v.s13 + v.s14 + v.s15 + v.s16 + v.s17 + v.s18 + v.s19 + v.s20 + v.s21 + v.s22 + v.s23 + v.s24 + v.s25 + v.s26 + v.s27 + v.s28 + v.s29 + v.s30 + v.s31 + v.s32 + v.s33 + v.s34 + v.s35 + v.s36 + v.s37 + v.s38 + v.s39 + v.s40 + v.s41 + v.s42 + v.s43 + v.s44 + v.s45 + v.s46 + v.s47 + v.s48 + v.s49 + v.s50 + v.s51) +
  v.s15 * (v.s1 + v.s3 + v.s4 + v.s7 + v.s10 + v.s13 + v.s14 + v.s16 + v.s17 + v.s19 + v.s20 + v.s22 + v.s23 + v.s24 + v.s27 + v.s30 + v.s33 + v.s34 + v.s36 + v.s38 + v.s40 + v.s42 + v.s44 + v.s46 + v.s48 + v.s50 + v.s51) +
  v.s16 * (v.s1 + v.s3 + v.s4 + v.s7 + v.s10 + v.s13 + v.s14 + v.s27 + v.s30 + v.s33 + v.s34) +
  v.s18 * (v.s1 + v.s3 + v.s4 + v.s7 + v.s10 + v.s13 + v.s14 + v.s27 + v.s30 + v.s33 + v.s34) +
  v.s19 * (v.s1 + v.s3 + v.s4 + v.s7 + v.s10 + v.s13 + v.s14 + v.s15 + v.s17 + v.s18 + v.s20 + v.s21 + v.s23 + v.s24 + v.s27 + v.s30 + v.s33 + v.s34 + v.s35 + v.s37 + v.s38 + v.s39 + v.s41 + v.s42 + v.s43 + v.s45 + v.s46 + v.s47 + v.s49 + v.s50 + v.s51) +
  v.s23 * (v.s0 + v.s1 + v.s2 + v.s3 + v.s4 + v.s5 + v.s6 + v.s7 + v.s8 + v.s9 + v.s10 + v.s11 + v.s12 + v.s13 + v.s14 + v.s15 + v.s16 + v.s17 + v.s18 + v.s19 + v.s20 + v.s21 + v.s22 + v.s23 + v.s24 + v.s25 + v.s26 + v.s27 + v.s28 + v.s29 + v.s30 + v.s31 + v.s32 + v.s33 + v.s34 + v.s35 + v.s36 + v.s37 + v.s38 + v.s39 + v.s40 + v.s41 + v.s42 + v.s43 + v.s44 + v.s45 + v.s46 + v.s47 + v.s48 + v.s49 + v.s50 + v.s51) +
  v.s25 * (v.s1 + v.s3 + v.s4 + v.s7 + v.s10 + v.s13 + v.s14 + v.s17 + v.s20 + v.s23 + v.s24 + v.s26 + v.s27 + v.s29 + v.s30 + v.s32 + v.s33 + v.s34 + v.s36 + v.s37 + v.s38 + v.s40 + v.s41 + v.s42 + v.s44 + v.s45 + v.s46 + v.s48 + v.s49 + v.s50 + v.s51) +
  v.s26 * (v.s1 + v.s3 + v.s4 + v.s7 + v.s10 + v.s13 + v.s14 + v.s17 + v.s20 + v.s23 + v.s24) +
  v.s28 * (v.s1 + v.s3 + v.s4 + v.s7 + v.s10 + v.s13 + v.s14 + v.s17 + v.s20 + v.s23 + v.s24) +
  v.s29 * (v.s1 + v.s3 + v.s4 + v.s7 + v.s10 + v.s13 + v.s14 + v.s17 + v.s20 + v.s23 + v.s24 + v.s25 + v.s27 + v.s28 + v.s30 + v.s31 + v.s33 + v.s34 + v.s35 + v.s38 + v.s39 + v.s42 + v.s43 + v.s46 + v.s47 + v.s50 + v.s51) +
  v.s33 * (v.s0 + v.s1 + v.s2 + v.s3 + v.s4 + v.s5 + v.s6 + v.s7 + v.s8 + v.s9 + v.s10 + v.s11 + v.s12 + v.s13 + v.s14 + v.s15 + v.s16 + v.s17 + v.s18 + v.s19 + v.s20 + v.s21 + v.s22 + v.s23 + v.s24 + v.s25 + v.s26 + v.s27 + v.s28 + v.s29 + v.s30 + v.s31 + v.s32 + v.s33 + v.s34 + v.s35 + v.s36 + v.s37 + v.s38 + v.s39 + v.s40 + v.s41 + v.s42 + v.s43 + v.s44 + v.s45 + v.s46 + v.s47 + v.s48 + v.s49 + v.s50 + v.s51) +
  v.s35 * (v.s1 + v.s3 + v.s4 + v.s6 + v.s7 + v.s9 + v.s10 + v.s12 + v.s13 + v.s14 + v.s16 + v.s17 + v.s19 + v.s20 + v.s22 + v.s23 + v.s24 + v.s26 + v.s27 + v.s29 + v.s30 + v.s32 + v.s33 + v.s34 + v.s36 + v.s37 + v.s38 + v.s40 + v.s41 + v.s42 + v.s44 + v.s45 + v.s46 + v.s48 + v.s49 + v.s50 + v.s51) +
  v.s36 * (v.s1 + v.s3 + v.s4 + v.s6 + v.s7 + v.s9 + v.s10 + v.s12 + v.s13 + v.s14) +
  v.s37 * (v.s1 + v.s3 + v.s4 + v.s16 + v.s17 + v.s19 + v.s20 + v.s22 + v.s23 + v.s24) +
  v.s39 * (v.s1 + v.s3 + v.s4 + v.s6 + v.s7 + v.s9 + v.s10 + v.s12 + v.s13 + v.s14) +
  v.s40 * (v.s1 + v.s3 + v.s4 + v.s6 + v.s7 + v.s9 + v.s10 + v.s12 + v.s13 + v.s14 + v.s15 + v.s17 + v.s18 + v.s20 + v.s21 + v.s23 + v.s24 + v.s25 + v.s27 + v.s28 + v.s30 + v.s31 + v.s33 + v.s34 + v.s35 + v.s37 + v.s38 + v.s39 + v.s41 + v.s42 + v.s43 + v.s45 + v.s46 + v.s47 + v.s49 + v.s50 + v.s51) +
  v.s41 * (v.s1 + v.s3 + v.s4 + v.s25 + v.s27 + v.s28 + v.s30 + v.s31 + v.s33 + v.s34) +
  v.s43 * (v.s1 + v.s3 + v.s4 + v.s16 + v.s17 + v.s19 + v.s20 + v.s22 + v.s23 + v.s24) +
  v.s44 * (v.s1 + v.s3 + v.s4 + v.s25 + v.s27 + v.s28 + v.s30 + v.s31 + v.s33 + v.s34) +
  v.s45 * (v.s1 + v.s3 + v.s4 + v.s5 + v.s7 + v.s8 + v.s10 + v.s11 + v.s13 + v.s14 + v.s16 + v.s17 + v.s19 + v.s20 + v.s22 + v.s23 + v.s24 + v.s25 + v.s27 + v.s28 + v.s30 + v.s31 + v.s33 + v.s34 + v.s35 + v.s36 + v.s38 + v.s39 + v.s40 + v.s42 + v.s43 + v.s44 + v.s46 + v.s47 + v.s48 + v.s50 + v.s51) +
  v.s50 * (v.s0 + v.s1 + v.s2 + v.s3 + v.s4 + v.s5 + v.s6 + v.s7 + v.s8 + v.s9 + v.s10 + v.s11 + v.s12 + v.s13 + v.s14 + v.s15 + v.s16 + v.s17 + v.s18 + v.s19 + v.s20 + v.s21 + v.s22 + v.s23 + v.s24 + v.s25 + v.s26 + v.s27 + v.s28 + v.s29 + v.s30 + v.s31 + v.s32 + v.s33 + v.s34 + v.s35 + v.s36 + v.s37 + v.s38 + v.s39 + v.s40 + v.s41 + v.s42 + v.s43 + v.s44 + v.s45 + v.s46 + v.s47 + v.s48 + v.s49 + v.s50 + v.s51)

def h54CrossVec (v : Vec52) : Nat :=
  v.s1 * (v.s0 + v.s2 + v.s5 + v.s6 + v.s8 + v.s9 + v.s11 + v.s12 + v.s15 + v.s16 + v.s18 + v.s19 + v.s21 + v.s22 + v.s25 + v.s26 + v.s28 + v.s29 + v.s31 + v.s32 + v.s35 + v.s36 + v.s37 + v.s39 + v.s40 + v.s41 + v.s43 + v.s44 + v.s45 + v.s47 + v.s48 + v.s49) +
  v.s6 * (v.s5 + v.s8 + v.s11 + v.s35 + v.s36 + v.s39 + v.s40 + v.s43 + v.s44 + v.s47 + v.s48) +
  v.s7 * (v.s0 + v.s2 + v.s5 + v.s8 + v.s11 + v.s15 + v.s16 + v.s18 + v.s19 + v.s21 + v.s22 + v.s25 + v.s26 + v.s28 + v.s29 + v.s31 + v.s32 + v.s35 + v.s36 + v.s39 + v.s40 + v.s43 + v.s44 + v.s47 + v.s48) +
  v.s8 * (v.s6 + v.s9 + v.s12 + v.s37 + v.s41 + v.s45 + v.s49) +
  v.s10 * (v.s0 + v.s2 + v.s6 + v.s9 + v.s12 + v.s15 + v.s16 + v.s18 + v.s19 + v.s21 + v.s22 + v.s25 + v.s26 + v.s28 + v.s29 + v.s31 + v.s32 + v.s37 + v.s41 + v.s45 + v.s49) +
  v.s16 * (v.s15 + v.s18 + v.s21 + v.s35 + v.s37 + v.s39 + v.s41 + v.s43 + v.s45 + v.s47 + v.s49) +
  v.s17 * (v.s0 + v.s2 + v.s5 + v.s6 + v.s8 + v.s9 + v.s11 + v.s12 + v.s15 + v.s18 + v.s21 + v.s25 + v.s26 + v.s28 + v.s29 + v.s31 + v.s32 + v.s35 + v.s37 + v.s39 + v.s41 + v.s43 + v.s45 + v.s47 + v.s49) +
  v.s18 * (v.s16 + v.s19 + v.s22 + v.s36 + v.s40 + v.s44 + v.s48) +
  v.s20 * (v.s0 + v.s2 + v.s5 + v.s6 + v.s8 + v.s9 + v.s11 + v.s12 + v.s16 + v.s19 + v.s22 + v.s25 + v.s26 + v.s28 + v.s29 + v.s31 + v.s32 + v.s36 + v.s40 + v.s44 + v.s48) +
  v.s26 * (v.s25 + v.s28 + v.s31 + v.s35 + v.s39 + v.s43 + v.s47) +
  v.s27 * (v.s0 + v.s2 + v.s5 + v.s6 + v.s8 + v.s9 + v.s11 + v.s12 + v.s15 + v.s16 + v.s18 + v.s19 + v.s21 + v.s22 + v.s25 + v.s28 + v.s31 + v.s35 + v.s39 + v.s43 + v.s47) +
  v.s28 * (v.s26 + v.s29 + v.s32 + v.s36 + v.s37 + v.s40 + v.s41 + v.s44 + v.s45 + v.s48 + v.s49) +
  v.s30 * (v.s0 + v.s2 + v.s5 + v.s6 + v.s8 + v.s9 + v.s11 + v.s12 + v.s15 + v.s16 + v.s18 + v.s19 + v.s21 + v.s22 + v.s26 + v.s29 + v.s32 + v.s36 + v.s37 + v.s40 + v.s41 + v.s44 + v.s45 + v.s48 + v.s49) +
  v.s36 * (v.s15 + v.s18 + v.s21 + v.s25 + v.s28 + v.s31 + v.s35 + v.s39 + v.s43 + v.s47) +
  v.s37 * (v.s5 + v.s8 + v.s11 + v.s25 + v.s28 + v.s31 + v.s35 + v.s39 + v.s43 + v.s47) +
  v.s38 * (v.s0 + v.s2 + v.s5 + v.s8 + v.s11 + v.s15 + v.s18 + v.s21 + v.s25 + v.s28 + v.s31 + v.s35 + v.s39 + v.s43 + v.s47) +
  v.s39 * (v.s16 + v.s19 + v.s22 + v.s26 + v.s29 + v.s32 + v.s36 + v.s40 + v.s44 + v.s48) +
  v.s41 * (v.s5 + v.s8 + v.s11 + v.s16 + v.s19 + v.s22 + v.s36 + v.s40 + v.s44 + v.s48) +
  v.s42 * (v.s0 + v.s2 + v.s5 + v.s8 + v.s11 + v.s16 + v.s19 + v.s22 + v.s26 + v.s29 + v.s32 + v.s36 + v.s40 + v.s44 + v.s48) +
  v.s43 * (v.s6 + v.s9 + v.s12 + v.s26 + v.s29 + v.s32 + v.s37 + v.s41 + v.s45 + v.s49) +
  v.s44 * (v.s6 + v.s9 + v.s12 + v.s15 + v.s18 + v.s21 + v.s37 + v.s41 + v.s45 + v.s49) +
  v.s46 * (v.s0 + v.s2 + v.s6 + v.s9 + v.s12 + v.s15 + v.s18 + v.s21 + v.s26 + v.s29 + v.s32 + v.s37 + v.s41 + v.s45 + v.s49)

private theorem h54_kernelQ_rows_chunk0 :
    allRange 13 (fun i => allRange 52 (fun j =>
      ((h54StayRow i).contains j == (h54KernelQ i j == 1)) &&
      ((h54CrossRow i).contains j == (h54KernelQ i j == -1)))) = true := by decide

private theorem h54_kernelQ_rows_chunk1 :
    allRange 13 (fun k => let i := k + 13; allRange 52 (fun j =>
      ((h54StayRow i).contains j == (h54KernelQ i j == 1)) &&
      ((h54CrossRow i).contains j == (h54KernelQ i j == -1)))) = true := by decide

private theorem h54_kernelQ_rows_chunk2 :
    allRange 13 (fun k => let i := k + 26; allRange 52 (fun j =>
      ((h54StayRow i).contains j == (h54KernelQ i j == 1)) &&
      ((h54CrossRow i).contains j == (h54KernelQ i j == -1)))) = true := by decide

private theorem h54_kernelQ_rows_chunk3 :
    allRange 13 (fun k => let i := k + 39; allRange 52 (fun j =>
      ((h54StayRow i).contains j == (h54KernelQ i j == 1)) &&
      ((h54CrossRow i).contains j == (h54KernelQ i j == -1)))) = true := by decide

/-- Certifies `52x52` gluing kernel counts (`691` stay vs `329` cross, `1,684` neutral) and exact match with `h54StayRow`/`h54CrossRow`. -/
theorem h54_glue_kernel_Q_counts_and_rows :
    sumRange 52 (fun i => (h54StayRow i).length) = 691 ∧
    sumRange 52 (fun i => (h54CrossRow i).length) = 329 ∧
    691 + 329 + 1684 = 52 * 52 ∧
    (∀ i j, i < 52 → j < 52 →
      (h54StayRow i).contains j = (h54KernelQ i j == 1) ∧
      (h54CrossRow i).contains j = (h54KernelQ i j == -1)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro i j hi hj
  by_cases h0 : i < 13
  · have h := allRange_sound (allRange_sound h54_kernelQ_rows_chunk0 i h0) j hj
    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
  · by_cases h1 : i < 26
    · have h := allRange_sound (allRange_sound h54_kernelQ_rows_chunk1 (i - 13) (by omega)) j hj
      have heq : i - 13 + 13 = i := by omega
      simp only [heq, Bool.and_eq_true, beq_iff_eq] at h; exact h
    · by_cases h2 : i < 39
      · have h := allRange_sound (allRange_sound h54_kernelQ_rows_chunk2 (i - 26) (by omega)) j hj
        have heq : i - 26 + 26 = i := by omega
        simp only [heq, Bool.and_eq_true, beq_iff_eq] at h; exact h
      · have h := allRange_sound (allRange_sound h54_kernelQ_rows_chunk3 (i - 39) (by omega)) j hj
        have heq : i - 39 + 39 = i := by omega
        simp only [heq, Bool.and_eq_true, beq_iff_eq] at h; exact h

def sumRow52 (v : Vec52) : List Nat → Nat
  | [] => 0
  | [j] => get52 v j
  | j :: js => get52 v j + sumRow52 v js

def evalRows52 (v : Vec52) (rows : Nat → List Nat) : Nat :=
  sumRange 52 (fun i => get52 v i * sumRow52 v (rows i))

/-- Universal symbolic equivalence: `h54StayVec` and `h54CrossVec` equal the `h54StayRow`/`h54CrossRow` bilinear forms for ALL `v : Vec52`! -/
theorem h54_bilinear_forms_match_kernel_Q (v : Vec52) :
    h54StayVec v = evalRows52 v h54StayRow ∧
    h54CrossVec v = evalRows52 v h54CrossRow := by
  constructor
  · unfold h54StayVec evalRows52
    simp only [sumRange, h54StayRow, sumRow52, get52, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
  · unfold h54CrossVec evalRows52
    simp only [sumRange, h54CrossRow, sumRow52, get52, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_assoc]

def h54Stay (num q : Nat) : Nat := h54StayVec (runH54 num q)
def h54Cross (num q : Nat) : Nat := h54CrossVec (runH54 num q)
def h54Gap (num q : Nat) : Int := (h54Stay num q : Int) - (h54Cross num q : Int)

private def h54Chk_half_0 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
private def h54Chk_half_1 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 474, 0, 171, 0, 0, 0, 57, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 9, 39, 0, 0, 0, 0, 57, 0, 16, 39, 39, 0, 7, 1, 25⟩
private def h54Chk_half_2 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 733519, 0, 117004, 0, 0, 0, 117004, 0, 0, 17881, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9280, 0, 9153, 5695, 0, 0, 0, 0, 9153, 0, 9280, 5695, 5695, 0, 5695, 1, 3521⟩
private def h54Chk_half_3 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 389143742, 0, 517351672, 0, 0, 0, 64103965, 0, 0, 85006381, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1323520, 0, 1322497, 4281343, 0, 0, 0, 0, 1322497, 0, 1323520, 4281343, 817663, 0, 817663, 1, 2646017⟩
private def h54Chk_half_4 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 310110017809, 0, 619945869721, 0, 0, 0, 51097976778, 0, 0, 102148663692, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1323520, 0, 2060466177, 4129186303, 0, 0, 0, 0, 1322497, 0, 2060701696, 4129650175, 817663, 0, 1273510911, 1, 2552120833⟩
private def h54Chk_half_5 : Vec52 := ⟨607640052114133, 71925112512382, 100121920094862, 0, 11851230479487, 21176320, 11911680, 9264640, 21159952, 11902473, 9257479, 13082608, 7358967, 0, 5723641, 109126016874352, 99204649941385, 64483246954351, 0, 0, 0, 17980871913912, 16346102710983, 0, 10625006188473, 0, 4044063825945, 478671022599, 0, 4044520646656, 478725107200, 0, 2499510068199, 0, 295851675129, 1323520, 660325236208, 726326185464, 429204337144, 0, 16, 9, 7, 1322497, 660399759856, 726408188407, 429252783608, 817663, 408126469648, 448919610888, 1, 265277839880⟩
private def h54Chk_half_6 : Vec52 := ⟨273772392070904247, 541942126879889235, 45109954513509948, 0, 89296749620982954, 8322293760, 75440640, 16950320640, 8315861136, 75382329, 16937219079, 5141464944, 46606791, 0, 10471810041, 555549197119160, 52201686878753745, 106764458406825799, 0, 0, 0, 91538731647328, 8601354482778879, 0, 17591748673726945, 0, 1822074752185545, 3606860337562119, 0, 1822280558275584, 3607267738724352, 0, 1126167727060791, 0, 2229288180292089, 1323520, 347456499045744, 3697713790408, 710628269494264, 0, 6288, 57, 12807, 1322497, 347495719082352, 3698131214791, 710708483632120, 817663, 214752046186128, 2285441799736, 1, 439217212480520⟩
private def h54Chk_half_7 : Vec52 := ⟨649960602033733696008, 258240680262581313535, 107630020258170798755, 0, 42684486865079228038, 361556350100480000, 75440640, 90392056128862720, 361597145492054356, 75382329, 90402252682207206, 223466720187260588, 46606791, 0, 55868514033035290, 47541065734827738296, 13579323864475232305, 33955469753788337965, 228, 0, 57, 7833420853805742052, 2237486668540251775, 0, 5594897518110390586, 1622105886677105764, 463496024780580649, 1158661941918495718, 1622289106191344128, 463548377413731328, 1158792814680299008, 1002573191564969884, 286472475476440279, 0, 716132905129558042, 316416469229171612, 90384500133022480, 3697713790408, 226005160674110489, 5709412, 1630960, 57, 4078054, 316452185595965341, 90394702528319248, 3698131214791, 226030671619276825, 195567170008930403, 55863845983521008, 2285441799736, 1, 139686754574178279⟩
private def h54Chk_half_8 : Vec52 := ⟨869565738332732391506479, 142555162376206575838860, 144534180491275008015532, 0, 23676197909859192280473, 847958231856524262400, 75440640, 126508319482387235328, 848053927283211995631, 75382329, 126522596092435690728, 524096581049755788817, 46606791, 0, 78190853194882880280, 7768927502897789581120, 7877511865110163058959, 4835184704884577862865, 20064, 18297, 11799, 1280098846588418266720, 1297990430601406885240, 0, 796701251410400579608, 265103896297411238760, 268812336601538504896, 164994937988594063592, 265133840216106213888, 268842699394605776896, 165013574436700724736, 163852472018069665944, 166144543615836411712, 0, 101978238862129582872, 51708956495941969048, 52431818029629839737, 3697713790408, 32182399035227645719, 933043560, 946088071, 57, 580703976, 51714793284569088153, 52437736413208687993, 3698131214791, 32186031710751623959, 31959696379456276327, 32406474591714595463, 2285441799736, 1, 19890939048616946921⟩
private def h54Chk_half_9 : Vec52 := ⟨451379031414315512403879006, 601155601617109206600462168, 75073479470586174268802685, 0, 99979120394394700842456525, 472528011518424256601088, 75440640, 625781091431680314425856, 472581339077304664986255, 75382329, 625851714407022268644408, 292054851551437141294449, 46606791, 0, 386775808614766076201928, 1122632330918510546679296, 1123501005764438619465615, 3634320232729766194211953, 2757888, 2743353, 8901063, 184977956204651659318528, 185121088860757475668536, 0, 598832858950386176277448, 38308486414078321789128, 38338153962395336451072, 124016874372861959987256, 38312813420275052585472, 38342484319589967593472, 124030882281660482575872, 23677283834317318556472, 23695620423097545120768, 0, 76650972398951404473288, 7472102511660389726008, 7477885403929892691513, 3697713790408, 24189589596628493148103, 134827723464, 134932079559, 57, 436480548408, 7472945945485107270457, 7478729490514224069177, 3698131214791, 24192320062121930884039, 4618273965895566849223, 4621848191593633402311, 2285441799736, 1, 14950832340091023586361⟩
private def h54Chk_half_10 : Vec52 := ⟨367067735929449796537423212858, 714733604068845647718420709936, 61059618442330572406939867553, 0, 118891216471854159462215135989, 390226665708398123521891328, 75440640, 759400976313739916649611776, 390270705233812086431262607, 75382329, 759486679463310690995908152, 241186952243448001948919921, 46606791, 0, 469362099266030157414848968, 30788717393448121064299520, 713741893424518419951946639, 1527116842145156275184648305, 75440640, 1747917369, 3739987911, 5073107068660883732111872, 117604413263374743954747448, 0, 251625527185322985267485128, 1050628472650130077350856, 24355597189795904072533504, 52111054211176497412608568, 1050747142854491277369856, 24358348194333739849351168, 52116940239980852141088256, 649360778248092870219832, 15053437021337677979630080, 0, 32208221649030835158538696, 204925923461290796418104, 4750578488337910464511033, 3697713790408, 10164302360483202153803207, 3697713790408, 85720144102855, 57, 183406181961784, 204949055030368808280121, 4751114722761584841496633, 3698131214791, 10165449683663254260863431, 126658334221392251217863, 2936184684484375216320455, 2285441799736, 1, 6282238887870854867559993⟩
private def h54Chk_half_11 : Vec52 := ⟨786048014763860483294965980020879, 323486284400436569308562325700472, 130851195952450222753772731816524, 0, 53837652322181714030851427126701, 441509475572908044494126972928, 49049294941177092294910862848, 245268346764682377758159472128, 441559302681782920956602220544, 49054830461228287302042142890, 245296026833365871466481246377, 272883260313200289617964695552, 30315842037688090442268340054, 0, 151592728626998203626316887895, 96167001806738603188619426018, 864431120160094934088287495281, 480395060587155000537690287443, 3933228290959, 5814725819848, 4874212292950, 15845652504532084028298373007, 142433781495422742531298846663, 0, 79155535010909691354075772759, 1050628472650130077350856, 60186535977965317608565070050, 24222284469538380770133593257, 1050747142854491277369856, 60193333814997697164928317440, 24225020321729760936918751744, 649360778248092870219832, 37199425632278964619495888670, 0, 14971040546602825499446998871, 204925923461290796418104, 5753339838227364483942939592, 639663186862952155203709783, 3197242937083990138349237078, 3697713790408, 103814118860210744, 11542177583533738, 57691526596331177, 204949055030368808280121, 5753989262056468414753333192, 639735390579024896914839382, 3197603834546882982936403798, 126658334221392251217863, 3555960260230817704665126968, 395355903940150254669402281, 1, 1976116333513381244549859498⟩
private def h54Chk_half_12 : Vec52 := ⟨975956625307449628821376833439530318, 162603461380606694064854070703763629, 162604187822388890279652572645893517, 0, 27086847079613617866854034548731000, 56903321062895053100712577531904, 56118179317006616988623839871488, 34926780496106986784193411808768, 56909742958979617244712602144064, 56124512604928548233042650676121, 34930722201981391816110275902359, 35170171045914419249487294526144, 34684899378419472458884646980711, 0, 21587155568186657266920618474601, 109910834751496331857377548252864, 111444445051047356299870344625905, 68404944308153629708335127040815, 1570769276003488, 1459896024707208, 932951959774824, 18110207912997111955402942833824, 18362901544925689699484185188999, 0, 11271206228604113550603912100969, 1050628472650130077350856, 81030899781666642252636319363345, 13296085278658005491160192145303, 1050747142854491277369856, 81040051467979649225767554202624, 13297586961004113797284680753664, 649360778248092870219832, 50082678346095229008906018432751, 0, 8217896683829733968475004877929, 204925923461290796418104, 741693897943997703836535615112, 731479733724657943555045351528, 455251933400638423650267015272, 3697713790408, 13383234893817958264, 13198928997043461529, 8214633526653507991, 204949055030368808280121, 741777618653145699802411389576, 731562301482333414698513384551, 455303321196615916666284459112, 126658334221392251217863, 458417910379713549596891489656, 452104853429016461990679786392, 1, 281377048650874767261996139416⟩
private def h54Chk_half_13 : Vec52 := ⟨777525519716620775997617500614120124769, 388436821863259334134353891428784736372, 129544149064760105449365286415514923386, 0, 64717725452865371395191678295108408497, 56903321062895053100712577531904, 87925985213351943444672787107758592, 44112118600170813033378056489582080, 56909742958979617244712602144064, 87935908211335274273610147348460473, 44117096928964603297616444130154695, 35170171045914419249487294526144, 54344313856763031865475820107846727, 0, 27264327061875278901899106585222969, 172205605855418592598104737689970432, 111444445051047356299870344625905, 86394863566244632707352542047718799, 2371288327727180928, 1459896024707208, 1189432226962655544, 28374629081341128877617239427869824, 18362901544925689699484185188999, 0, 14235437896488338385076751989546809, 1050628472650130077350856, 64581883089486949988209348864059697, 32261867948013010865835250318832839, 1050747142854491277369856, 64589177010697996870077376963591168, 32265511625156214259022577005502976, 649360778248092870219832, 39916052844392306928826522277031631, 0, 19940056936554388245623523081002809, 204925923461290796418104, 741693897943997703836535615112, 1146069905313251068180259490555976, 574978699980338646454820819700536, 3697713790408, 13383234893817958264, 20679855652122258822585, 10375001091568090560199, 204949055030368808280121, 741777618653145699802411389576, 1146199271060322708173053153135687, 575043602259622305121271653508920, 126658334221392251217863, 458417910379713549596891489656, 708350132850150475070397307694008, 1, 355376436139606723498938166862024⟩
private theorem h54Chk_half_init : h54InitVec = h54Chk_half_0 := by decide
private theorem h54Step_half_0 : runH54Schedule 1 1 h54Chk_half_0 h54Seg0 = h54Chk_half_1 := by decide
private theorem h54Step_half_1 : runH54Schedule 1 1 h54Chk_half_1 h54Seg1 = h54Chk_half_2 := by decide
private theorem h54Step_half_2 : runH54Schedule 1 1 h54Chk_half_2 h54Seg2 = h54Chk_half_3 := by decide
private theorem h54Step_half_3 : runH54Schedule 1 1 h54Chk_half_3 h54Seg3 = h54Chk_half_4 := by decide
private theorem h54Step_half_4 : runH54Schedule 1 1 h54Chk_half_4 h54Seg4 = h54Chk_half_5 := by decide
private theorem h54Step_half_5 : runH54Schedule 1 1 h54Chk_half_5 h54Seg5 = h54Chk_half_6 := by decide
private theorem h54Step_half_6 : runH54Schedule 1 1 h54Chk_half_6 h54Seg6 = h54Chk_half_7 := by decide
private theorem h54Step_half_7 : runH54Schedule 1 1 h54Chk_half_7 h54Seg7 = h54Chk_half_8 := by decide
private theorem h54Step_half_8 : runH54Schedule 1 1 h54Chk_half_8 h54Seg8 = h54Chk_half_9 := by decide
private theorem h54Step_half_9 : runH54Schedule 1 1 h54Chk_half_9 h54Seg9 = h54Chk_half_10 := by decide
private theorem h54Step_half_10 : runH54Schedule 1 1 h54Chk_half_10 h54Seg10 = h54Chk_half_11 := by decide
private theorem h54Step_half_11 : runH54Schedule 1 1 h54Chk_half_11 h54Seg11 = h54Chk_half_12 := by decide
private theorem h54Step_half_12 : runH54Schedule 1 1 h54Chk_half_12 h54Seg12 = h54Chk_half_13 := by decide
private theorem h54Run_eq_half : runH54 1 1 = h54Chk_half_13 := by
  unfold runH54 h54EdgeSchedule
  rw [h54Chk_half_init]
  simp only [runH54Schedule_append, h54Step_half_0, h54Step_half_1, h54Step_half_2, h54Step_half_3, h54Step_half_4, h54Step_half_5, h54Step_half_6, h54Step_half_7, h54Step_half_8, h54Step_half_9, h54Step_half_10, h54Step_half_11, h54Step_half_12]

private def h54Chk_p49_0 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
private def h54Chk_p49_1 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44190129081560222782, 0, 16848798896712459411, 0, 0, 0, 5652957785822473707, 0, 0, 1880228939456964096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7195739834883941208, 0, 909136241282472903, 4119627492177486093, 0, 0, 0, 0, 5740693553822433507, 0, 1599475904892980604, 4119627492177486093, 4119627492177486093, 0, 739225276617486897, 105579468838492299, 2779152539577614307⟩
private def h54Chk_p49_2 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6800054940388729519304628805399465400647, 0, 1161974995820668897701046980475807662480, 0, 0, 0, 1161974995820668897701046980475807662480, 0, 0, 189740754460558865914760538251150330457, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98256244127514570508711692738382537536, 0, 97025259258816810626610695937864842937, 63567994101934569225649413166664440263, 0, 0, 0, 0, 97025259258816810626610695937864842937, 0, 98256244127514570508711692738382537536, 63567994101934569225649413166664440263, 63567994101934569225649413166664440263, 0, 63567994101934569225649413166664440263, 11147024240218166404103199482305401, 41408183304732562038870162179134116537⟩
private def h54Chk_p49_3 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 346646765461862178946462432682058820355774797506791770011736, 0, 485928024210304157344887107058849358032818069597356298360964, 0, 0, 0, 61314881477499325836298841790986187054635707374240783490887, 0, 0, 85698237145389451525959591524458445824308122570704759605213, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1423488714094960786483157357592620903347792076738282009088, 0, 1422539978360763044077454799768890184737723365878315847089, 4853254134636358551644673396323201071851557034851073235023, 0, 0, 0, 0, 1422539978360763044077454799768890184737723365878315847089, 0, 1423488714094960786483157357592620903347792076738282009088, 4853254134636358551644673396323201071851557034851073235023, 926619892819396536719977763943997870283650071342560978511, 0, 926619892819396536719977763943997870283650071342560978511, 1130744078866462305067204391781489931289140033838001, 3160285134377849642079195241185376890531926564145890553777⟩
private def h54Chk_p49_4 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26717666134724802742956889596745087170310762477134895309436030457939492328446649, 0, 56725547389439577063299565270989407597710214516293027611779962291292483070820651, 0, 0, 0, 4726649064550652907479889051446536855543226921433105529381566861215631278551668, 0, 0, 10035134898988643314469376085265769823627542849424797434478332097405352188152232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138734766927525667168511155784009618303662596155930836358688446218831590912, 0, 216378341965553753168395938246369665169495218915302322635518544787621027179971, 460512969801738836520329870456779800169949138014992348068471730022588920697917, 0, 0, 0, 0, 138642302105250330040010045424110283750164750935743418302207066220460265411, 0, 216398430802027018029937524259410171250524328524498562794075026167619398505472, 460554962625758953730895186815425159188657406737931745817971730022588920697917, 90309388186783996204519136441975198941086827831964069775083955918982908989, 0, 140905175371934547719989700626058854220785756735714026536802093863872783866429, 110203554607004304686083765123478280209401691331843518620001628674499, 299884945161887748024314430125421042584368192401409779414989669194390179641283⟩
private def h54Chk_p49_5 : Vec52 := ⟨5160320819688614664044579793960591891949619220446016915046879806138601988515954313237056994601987529, 648345250574770362633962430852409582047718573144477738050821866477641929668861858932771832131999414, 912904788218857619473514003575015738048129107241394872111479266845367010822225312886813067235339774, 0, 114697843972952436214475006236629188779176500733272323220969668593348259831371106203506132421478119, 221902916871520874944298595725353674653688679992108479973820467204027810050043134674878670848, 126128804539690616841643911548141048654631047063661519491806565698975890649778174545021057536, 102556246458462734045822845751252236172131335878727531779452161943868246834859993749824280064, 221755021616241261460940334864137374025880712497716554291082515302688066840953761508715088244, 126044741418716364970857184567224617818178462839485767780850544018275084288025509217795658133, 102487894124638861192825110576042150357416761154624941953722519691572866117425255636434819667, 144447690390387785191860652394072830861388120792454966532852772603463954222973234190674249356, 82103537728652563237609576559254949170344684608657316275137630124656344518663705458507625067, 0, 66758982463531403028094317309189073361054704189137512227102426098290054391573945831651017133, 998584695846999070664148407923654986833284666975091695896156038145143531140237927757303793030791388, 913509613036208850696860209832365510698755084776885319514980762479716714775269250029420013879747965, 623579529559368237399868256259005940105101713514238135779790194146118569082142690855971785926712635, 0, 0, 0, 176657999713484245941314146073842734894094376352639282136252806195617298269431140988277469704466840, 161607404003996235631062433243343141271689066200908353499157200601295806201294056111404936666842551, 0, 110316402065742448155570381332207141128731032765524663394318933541878740268591963589540375276715449, 0, 41861866879094330637792748719686688613663579486533322289063104133131216513877149939227177784629513, 5259361837079559444183507786995025197645215975951789595431668777758694467231932493471335832235603, 0, 41865705119145850893210235226866405571872516521846210666837348322713568025152020781265671173611520, 5259844186763911685806641970739751992832471067564988886074195792519902106190449928209449221696000, 0, 27260354461771972813494773349668456863231326686280281498740880742147559520371055746744929505994487, 0, 3424884754413248629638047826922302543097017901535635132435375716513865858892349493213148842964397, 14647543001640188168286637225374597827865131643192553118640392792920314844848552573630386688, 7411516581922073701326521203066965314075879939434461545145802208587828065135951629686340587193484, 8101359509543586883107270337404541161011540846328777852011159131926957924284475145073143054193484, 5059153372601083690384943259889157823613327447532677282403937918449188296233070259000911674867916, 0, 176267930227461211725574953069778204836855848784402144735399127196390910626833836417396, 100190045411379643823884409313660529350319209784671643762017563153338247334672774600597, 81465253138593079637407507198774828975973728163048793247733694679582565261886610539603, 14637780614818112483332568516290183102428101167366275929722385363733245266471150130619569889, 7412195513247826737748082515479084805555221172433561575042737821925262452733251629686340587193484, 8102101904375590538201024657120798600524098656967077348831508621007403101931253522475586065010283, 5059616879537992872166150975405825366234158958583654634275535519892848186775770259000911674867916, 9534817235889865472207104015297679278120575285400619709408982272368225748673674951894375711, 4826362887887455166941789312900922122142501503576067064752925948993425725317213694017279205062516, 5275587134906297339284448870625201140154220083048216976749060016213373947615137841065215938062516, 11635232759521295422865711864304640659024881218463675734473709950521622597556989183201, 3294509290369025459190751688714232916185780269794692799408566306646318297795689409882738118796084⟩
private def h54Chk_p49_6 : Vec52 := ⟨221066066251848590307979749651349013255155724838381720941288287246970251350031652919728428280402774170885699356451237819, 464547884712059075885257915610902440112580360363881066099912315777655348662491296629385066160004404051432015947594693481, 39108469493144199448291822384830403783802319600319562031758282017119947676622990460408888338742060711038449666014013738, 0, 82182476652020318167855230081239865334435627493360069699869612844860401620505989404477758944075734328525016454999690962, 8518801320669381256669864647106301291603599541088135341493042877181079964682714714864485819418790049336166793216, 77621307462105112285425797779170739882638324645796166877064839399313880205539452538579374707700773702459311616, 18421892478467488926012788891778418587270237814284186269034690748409990688661840281144235925097853875243583584768, 8513123656248565337516791757464195279583617759688382704592318642462706709928912915579449217116388376615536774048, 77569573923654637196192468842790625404886864708825983800233729268768481189497279669259236657849946920147686123, 18409614539406354368336200234691496082030687453196934043972942873514262581775549973728963377090443025420352748629, 5545313207296569000731814712933502380028644017684731772842177059950987783358117426819637333391811283039140525152, 50527585423651714668789244151092735964826551929655743967282231345174291117971198716344426108319590688607693077, 0, 11991729800809118123882002640058327133942797146684013652322752570448765422056580506337097757421244085681506092971, 496350686788031956732686684625519769154901687667297123751646202648001646465686591192280689840392380489154378281057224, 46774338126567319902739639207738764926908352765124991017235255914861430048614332157463965282336100244033267777088384819, 101549388341620743856711029261303445415029832937199297746060007173404243689634513431492279275557067142694612433828955557, 0, 0, 0, 87808577993281422051155280235515143966517948616911901921834824561970665712735748482338941327734046312962500428266320, 8274769537651388094492504264270394820653950027034350086576959569584325030584410701694538603336189318363525072369577069, 0, 17964931664120793822199975260823193157050429088270618718290715075436836043156738411007258315071644468869055188447124611, 0, 1793365775835101923330328048824866056804624151535321975915494019830606045752530358766165980824204508786600033255708811, 3768574882107505094197264981417880960034405620017805447568810026551867431738865409714551438235300974509682570933205589, 0, 1793530192197687436993693800222508244794117366052267148842324114931206467927806201895086820829194361039099536197353472, 3768920387088878370815819894520042246259524807991407380792094174899865938990120822358871307722729481920532394164041728, 0, 1167835793790013291407227971494281957786517705828824121627086172095430572320933543203482429846794106957303623492937589, 0, 2454087559087106451988565408495773038679101369947981039243535511222714184717042051863694283943642989659727350760388011, 1427565560774722424874490467688474145862877550289960727378539888334036478085300520142606121054638638203213312, 379483033982879901108237135544924773365020523288608013032059221636353886289619985585194367432395957282308152717385312, 4026879727055956231534883413670616991185604462845867537397468878264623973555076402460310072476759000290650199786344, 823876119827676524691769501807422486004263045886379004852343537822602073917307797329550417846529598004108181219929432, 0, 6766884807029185464482695280205074405184357288593143207992180151763053900482401359880897598327279369980832, 61658257587557793227801075753737561021036359418306573974055751093511890049301638212650149173217688374507, 14633376180144505261066828108682564571110997704837222260192757980572372942457823164538092589150176769163861, 1426614107878042369129893353974099579056159687604009984851140476883630181768621967228777386278265589691542611, 379517802057809252128956724681983011188601079337504197830495992461115545734520654851636314236008257282308152717385312, 4027248698156979094431065237576839149900114766087448354242275503189589581364632394498832821151093776663698711457045, 823951603153393596615087525702733461402448035943098564455836438560685268768945770725738616151511698004108181219929432, 929273715920371141899179379266521669919323962505124077539760068847054195059057193805132479037319152114511789, 247118497942107808737468281626894728146703019254076655890083730554815589725486100016325926208062389984537944498947488, 2622295028078360440416699923191213775836200010955114725133974904154700606924271218055574338890170026287890229756056, 1133982510051719559633541330409865268842837634529844607563512196476494036375690401165223626951488329299, 536506275664420043218605853755399682649811712644532307416889798882592673624481621478129567714990988791175211352460968⟩
private def h54Chk_p49_7 : Vec52 := ⟨52778125331714334281405372892932661355606536387174514926018158892320741270937473974081129023532904070849160433376568632054197589395516868724, 22201210065147105679606814221998632454141148046826413731231530890122478626829087793331488715871785983329275613793771994449186215820330991623, 9389326231415708144404863424660427679276590068535090747808421357721382165168603519778176997016977835520910111436801416323316479276669121665, 0, 3941359748562804696919904657966640938210230617828860516538773701406647702822110938618416605854270776377204667816598238716282692487034487044, 38167185169346886437132182482531873222854029724870757927449557192931592759210156267381738153498566740198216295838475137842289578321295360, 7873835376618028756130052005493180961084782995327519429431452430896364377618430665121638620247822644774302720351964147137353216, 10029914271848773751289446021589503463259960149329660778520965843982643496686297749803782170647321023099053955028084272379954631256317440, 38170680612532854344333949767101249773726395847972933183138951359387927780353707834099427616436796031553404115092638639688308929955438458, 7868587573166536461716261682805149186147420029986736267484847996331759625536308444041653085935423278475928804854830210184875923, 10030832587308468504657526796062596827480173901825397894278678993490031213193729470170892625193468030910129297342417959609332535890520306, 24854384647269068376365812375643096800803262964761788540962771458809342992871662882290145227988355812161191225011250276080911150741393542, 5125472664810078469096937464048242711197889700223263749265492608214822810449045832055823999922035188858667753555361469564423277, 0, 6531457404756957029289941196037005460775264147077816311718216167563321566237853823183885541000147935549353947093449631051916960500007694, 4390590983170141405826192099948381158758817001585236333001640353256757117318559058816393020559673830188269041792875247432665571751839998052, 1236166734057325300040683295118758382622333743182664933699206761528041767989956887446219526309469746606018900942420031935333969530308662715, 3282607356128102307442174044137381105896467898292345784267666955487456022759030081242080830750064421284291798078294443842609374394282414559, 23801466790365670476563259467023191970944576223061054751217081675280215915475822739267031301889874916790853275006553010286, 0, 6254558003813003526928777315995890312833586861606567327532393355971291331193434526655238271995914796784502866063047522707, 776732535134208539697410404598165137697530823493679004118533401287282031691319628427185943756181462400676983701473102175845945844251675886, 218688179660926944657500490402402933383334922117492750363118506376607751149924805427004988596178766834441856070994408996625889273109959749, 0, 580720672747577673928660324225353230551512483894673276486417364470212911435096235927746639633113495459778181063371318010171244658439358158, 164495377709996491425156435189471882772713053698943958773187551291071546939020691340970753851515197102941746841621718479375431484318632314, 46329941635327285167666136225602372509200462323278835213468923972709246913030853082108790245814391409953566790762141991845398896319404435, 122994119612507317024101060728160573803833068739473710057516350558793320197431206894463167448220150731071330421103263214078570008876499186, 164510458719916227716659261562488343540173166420327988469711724841838691281052002359358542229068605934765499781304241288438096218954017280, 46334189185017131714146692909408010799325237670624397569440186069794991849835870694277061397183338327744760443733262196433848747002353664, 123005395768446121160270517506448445588956418337011007502724971874601415346785957650272236187857355787672565331158932926849192104242296320, 107119023125547777390698735746186163560866344564699721229561802934291216450080974339550729751774547437155663942056948977184860582937303686, 30169954673031483692974324134816541201718820858837894793550721927137172382092055782900028181965036085698592306655651610219107767678752365, 0, 80093496403913918590813286191041169249719119247626997378898512003365503562402928992630043558167978503648975383358792550837161773267884814, 35619135328506764552504670499515881757840979001335892820994662966468056092808977449904002490137162397942554055825458351738058456016080518, 10029093623089513530899264958366151414156943661250788005468518934875068391262006124324589443051956212543842102392313801146931739142017536, 408483045299881854104442622892960582508867518206573753633453621901662510282103712552223677940193784713742266918020754961254736840744, 26631571919395587412031082140983945804678706440009576406092437275793017393655904519928744098068470541093042925543063531299297382244089683, 633351350193698148032660307953675561322231402194806983448961473633702416746108708053307257459235021892455490937335265364615034, 178335948709273368765922347375764188005823616670213315767235820628352424725080702534127745481950925298504410908684086269528064, 6254558003813003526928777315995890312833586861606567327532393355971291331193434526655238271995914796784502866063047522707, 473543841079057902258457972634208692728910486893544585150598092035759050229388173910921704856474691870211987229377904634202866, 35622398743199626608166787498536017912826782625984710556211213022923842030918541831025369223445258392700736393550865877937727833306097217, 10030012485678585173639402055165019888728355985286550181679336116828072574553965560481339195930021233556104743200528501146931739142017536, 408520473395377435081142129761055205048975676209315575993048098433323468219263308929606321802595544421826039790894555291877446824045, 26634011896169550844853926133780481090371604256500486338319984854314941088478080198218462766122891821620550409315138631299297382244089683, 23195100788987036584382652745753827740912471145081692628744534829219430800638563086675145679102922678770869692495098725401518005920245183, 6530923203612565159998729376628931968926799792350142918782177117313644140094196162305913690313477832521854098175463390799221461416702464, 266003241057143032817560957412729451304358703572165838808653743310291275066563539554621652106074710790898367019808199341844678941656, 115030162413463518981326765548490034695422066984310738447919677807547262846820157072558528983757502626199669377290016699, 17342419717446118295880683113025129773960637498717613392472531670376216227358499141621677659994922217089564345866153223675837628567327917⟩
private def h54Chk_p49_8 : Vec52 := ⟨7007023881597393398351500108799141915740027484779228768651844841591884874129240129456069709916798958226223230776171591011200487704692866502492911633352934001503, 1232440768204676406737093873933706230549118535315733552166437283344411298861872455902297755402777558477739953447396292177046153013200826453650625022402962821320, 1251943035313328614173372883752290054381524060084417288252282680191074329443916642089371160384075797475513762728078737596623841110668366313224740258928295107816, 0, 219994576663453635834093138139213641257624288130394144058231504445538592497121003893533525339823433104425608474521257129872001857502573979317895484233217813745, 8985275660011081061992286088455894391868761314656816292511256729110732462250046592953607862801600842403383731656469376716480853160105151665770572113662188544, 831315356785061442168894406127900772574598024425135214787314314472491725814536214349410833983961024332408620446778571519707982372142654858883584, 1430915737281327537659792367004802482928231757871137658825899309071184483208897068445993342687642295167306228113174238642087947061042086112905260543826817536, 8986098714788799475528922073478146870929168494972208905980644594985072583027662271443950764560179369145670976708584508223986086998712315610728311006059151687, 830761296484084079137845143071146142834975886469272836039583381943622276877763355337143877871218819882742044329847550564696325788918791706016977, 1431046806250199557249898091942395197288618038026550614801737227113582291385214042310323561780786985182727193942929011716847914266111484556943825372912502264, 5851191237695857288515095236246314597657885340634859797535715887035148884842778244795037554144654169414013614478576133627036529369296917801628729075360061113, 541144681496859763983768191806974139872191715094563246559761334738235880471028164267132906290256278750980774874133683260110463703568438140843823, 0, 931809098625542426075049985127602301094736821128048891745078935632322565151750583927969047545319910348653084865227551225353134072738438598642892348702780936, 75380816012588797212607332156262747634212712758692014939907759303730033121833700470024828510485084088447280973993095523629228442503527785084735932357064012384, 76325685286379820458167065649468264953026950054296918779112830546639329651662209217180336362526870378841540217952448233615928026904510765529618368808237972295, 49394949252430992076804211354554355194045376719274598555538863738069284806128856511599062524055698600738214360505694625523493023010647448072302588658530448505, 220315975361477505819132197229137325615891387311567505036111253898963271031500800432710383622031000060060750323234617762682766051612715740112, 201837064989038220111883344084526149516482483763590640954029500434401682631590686893344348892874843209658559743339352247573341351319562873505, 136798780265125868201312987330903432026144069782795609503977923393563975551406825329951367511241650874958254366514773930077397191825299840895, 13335497769551241544632076581813041924865819684497906246347957043328476181873272219513481340481381449276499055779608577210098061515868107967077452338855055312, 13502652646127991203360054309511376483598699734826682335475289733397881152675395049491018661958866793046135355411415638076065863386258087413023880022881362456, 0, 8738380125695095026336081720133894532481868979162952255879500634461849027167225300080329485790831932423167326133736753307684592096600689688370506666727591944, 2824451488524557625060761481043720993417243236886130668912874477428001487274874317180877816863627700646842833850821751190052654811651646941594382673283665896, 2859885181650182631544499412135348539002841656790069882346675867420165767874597076313525294926381601863663760818661007098943128817771908105344572515850235440, 1850794039143534753398565543443773632143324856586251759602962090367054982863675611194389359986917213661718518542319668469238801425024803195581209848615962104, 2824710435500547003373194810453834239850089127256135646939354825391439104454168667660900856444631418575968170339317803640832442278054990444455812890238733824, 2860147377202785626038749680005022190027214823314832842136901843932519894211126923193973544588629876058626273163977065908748280289553580514108627269651070976, 1850963720768929391723891537199641099706111500825850004877417096049188550988833937871756155107216271610802776809565290348102757954118612551542645019530277376, 1839276510550655068256790755089815494984488670733654040923029533776833651008467399780886326779622023822334980526580951338338619220944880656813367537945082904, 1862350852493720977039428931250094483618466795737967140464566091063988018249809959794712175654557065655893453157372684538811492293035514739579033553918775760, 0, 1205232950855906445382481965808292651883051943974653016268087744347652190155546460432974531938290711625678752097630074577505643657009337105926986029176729096, 611554339647856986909890923866397392270788177370821818679954308684518694095565374830683808447014699864511335376442821723158142541065801081685544466890420248, 619221389394843771448438963229545571453213254827710938007103274336149243711462289210295890354892448584129760468075430712933982358756840460106758900583321249, 43127422952291314375219748837980080229364887598969884238837484000224806889330790060640978628278184885292111880455441203330503085303892462427433430456, 400735056540368200890125946311038402719544451804630570850328043086858553149499066908203860018207773058091858341637971015759611763839083175693597823597383551, 10874263158803864474797178210351954500171400257505555414558929001831287499319186447780430522568266298957053343949288474707628597138569783044932072, 11010604651611361444843617671335938166462516992604317937529475582557426534182753315803117407220493171753676180739763856633597547819169109352031071, 660352911862117603701280076302932890363767216339874455751737315251106064041108068708245206131695501496477839807367427643416776136847133393, 7125614557652394573825070925429017513507871105223581968218200505483667874307466682053119615192281907684061484830276283916338544038564829085684728, 611610370076212587810179037421039490842796372345812170056892412667175507393639350603548080503104597300586814061225479773089908757513513035680885090583321249, 619278122276010809908918410145399156741720798661467369616634819338239726687648057533593160724493520344057069578103518467375732585033682760106758900583321249, 43131374590733374180929884406469291596805265386551817497288212461922033319440420586531012896087672532418923079083020274145660490149897121803740529455, 400771771768132024538461470540194353314844475370112408899121402160442916030566778160854714937729504185614459062778017648053084944514400875693597823597383551, 398242810086393168751786769685541801685961770797203393271339665990402329345222658910549692671125433516651078386956547292471810444278507097866455174268262751, 403235575632076409366316056616797537539341944964772768424626654146626028977984564089151223926583861888506296088594609171278089508839254963815493364268262751, 28084480900130588140239678900235766650286707493519246948076262606840610069771444684578151281372592683157684948840575186334666946484475265714026307144, 12144823448018979707864796424053123781431609038018105833025213301236108808413021650984685232278408547931725990170869653995340623692901001, 260957767233993847087219394284025241534823208951297951577875800177450821358155327476133990554743272132267767739552335278350904821226276476441057817680952449⟩
private def h54Chk_p49_9 : Vec52 := ⟨348960789361940273801623222760172144729208344896017881671616812932671842959960295619895510162385391351127783936149348780072676292124481686967868970077975935060595173755469354464640, 490173031020731597081700438803963896391515317146519850865711252904759828233358396168112020485837275312040322421717430772267011984980312420119774843908329334217508941113229679986460, 62397030638283588768502527916198073708781341992078739181855878904448041482406187782358224923548671194412113111821646603394382861937655399293926435522501564362137378141176278053007, 0, 87640921755951574744699390185269719020417621480432515176659095309285690872866903175354532110253110558524417034056121678848897547336222455102867455360147141437919646367586877166293, 482652066636254291701336042624738033136491697136574234287793592792552842075421316037817313567777862339941874287446272772773535803624451949352411172861139887194406489558241573888, 84327879539721109876364445045744401960279893569760270333600151903520652520664878845258649367623589083509974911544928721053649053202027528057209665899300336361984, 673590096657260720777379316781499092010091909780547919178558248679653718325384815768289061547457678791897101708436614775386998185178739276786596889774196746031307469794676515328, 482696278572556453303928422946673679689139025318701188087018711832684314807835522629703860662299615715829199065248811861791177719084364573135961716527043997272580958717305930927, 84271676162823020208595870579879121248890642589996884676933464005100191662284087906839343214217673381887056082727948943275660939061277289906901361037619915887177, 673651798821212996865397645325556374974522056627719756745108905929568239846733541670284036842183989758677201726245223132576376731792512029802004427616380949010278577874839941896, 314301937126716823598087281142357196223484123363522134836119746654146409886122937857241673403517609943806297015393509105158448760152749533247512749235455100339055351606680654673, 54893228114185563450291942046525969259402915733038913264779662273218006132472956298476929678320285866172222642512597328555706830765318669761869629315642361053623, 0, 438640351567022380910443203222212455822947333636539672430075924216072281820524780812865099433057707290740555948215778716863689818321018069428244207004209329681738008740045971704, 1105185148361446827114416054693996956773533283948664277452910410472594358459642972958702356030147215064334482954969102107175407408086067775648730385030746161040236178521659926272, 1105907696090528284588650090793855405040595255356657816302570621509447336956613614668671007532378751756508867394146090679110894916795911375169425070198500492619853972927007044783, 3770517943781560779486981061972880880250531997329573576741620104777210881338358709511859679508521322152945644991042600891555806195615870663219380777031016435189365814365308401745, 3080325350341715120377062027783809244217383486225410529240115457463974406584381908940286152138036555934761634513406165179568437574833817808582248754942336570496, 3065756414658491256728266359454675507785720642567751928921197467914706436822537715990308805985920348296111735790015331987066562785368199234394013893261916095689, 10480589488891436721019516859071518798216218068171455817715834525989129963331758713447387015142565429339332883599236970924207572359626302646734305605395914284215, 195516507265406419874648248938409435951389543396047063903778078507889288149700665738744083808331000032443082796530081020517733602701718002289150393560176227916896584772279252096, 195644331687036341500948059831360831010031447370635010177056382924233257784689581101488925768539092141247524502435592031322167991831687566322218533437875426066532031763788693640, 0, 667036196995829814774267493170046440456030219251503974863145087693056028188261221423677942213839977751031368252660323998772009751769805259061701659395792881186962599260230844664, 41410502917165360992233977344888824473103000342705299253789943552014123293045252528068697502911003639585454456142554279482751912023326312045258120163339155711592263740869491576, 41437599325384273305500864935993799647958297686725428495629774396510065801049973825389269604186430766692776814706944909973142776046070396781535454288186956230990626410577435520, 141278669884763980891515279232188412485050562098259630031773091961909418559670149507125848169489108208355370738076878877950818595398772590316589961863740200816157228293689520904, 41414299450596320730873007305576665401842183424251701247785950345301742788925832787027022630406629664955400703073251135960358015971426304814324507694924393356057289033718816256, 41441398343025887766861634589775438175914576828610680530910164061746492096013314916622843941986704490289395750701955951180812000168869737007866500960602123816655993639084228608, 141291622376414707093299264452312020062441953324366709590400215383454689011868546864920887292728389606422261461922406093180590712757220141507960556691649472837186120213526094336, 26966427150574868508378174672869170471787388667894961281450659376473163124322759630404284425690567063106703380327718866941429670751410368300519733583499492188299534356149055624, 26984072271179582169725778800291180797902998776347227526873823919580224204046630346453926345587173834967657847018266057866254859511866568226136207947563461197364087364639614080, 0, 92000354765031849394898451220191779112049709349098157726967778944894331217808276828868600549579770722692946540436540665958437856890082136752785912579236292689629555694769922296, 8966227830711813871143547698673277787969995112088410595018448610985341242522044508934847293771158840074080558587965660933798629888675602630000402857199600105424201164238832776, 8972090874389660680519564448845068106670367696098113324669542312623850922924909721410739691111829296618273907273147311911313539660769764045981319980258541464079681419475826377, 4374806862276862751459993798181337922159485904252526123451957716726642115423965338594521070751039625326501348913320854919594311223029707714358106244371637330292056056, 30589738811120833385884023168082178016238259307829557509027948793547477377637205211064926259126958952466888756768713274102594089045887966999371916214102042331533904985512401591, 159431729707002957409102843817600020426024582569656488116725361270090913921151417152150960547012300348530595033823131267667823883724119093569397655534974707150675320, 159535990956841265191031713628904681903152718085539934570624195870981977830729989105708034840518209136978090298268062671809872757778743375909024222639494451913681719, 66985603418379426693539995169315584107766155964331639529034774826192057034099382192437287150245105380846941351002848429292740293983468991695138319579525193, 543927188701772015257997443316396346157397087833848482001505519024908179831651507150393861607480739056173622965271066239211683600270044649062351878971108080163426568, 8967049313862875268089358619258041435124908389593054011811835100698996361469846009606618873051283145885589707807454907097734934206361108172776357970899871505769681419475826377, 8972912894711035430835209243105320045824411360899979389873986100897307937804563499153236028830325411447281595136497383707349339227684955208219486745129941364079681419475826377, 4375207712914117018796166151816697071503933391134540793696375773846776183117063091367160901013181687904705130497852951981130981547879895648376209244026157075055062455, 30592541433974373001883770765674149050889587440522998519651659424945833269342510545955730646819405969212706504210977958547286257084543867679615694903274828031533904985512401591, 5838787390885903126220812819769407242203347020925397374140581372760372422215877946405080971128873820923822693226677749726025850347071467353704403875118887341315331817278528823, 5842605391738068453365849653343182835935627318797824600676429110097569746715728333815059748121804489064412665964802610567243229916231273303381159651340606795005331817278528823, 2848864396587998226367438158720815380194210196429931174119212231005617015538666382203245209154331909009072951442772311483413091241510948398937948611165446991509441544, 1231959930003459074540144975486762835692079033213004535823499253137117911348216728851522757323027876323647846416595590537788348828871500345480255236993601, 19919969092140060906040961562574707217326668267326323120728709085405997759308643222735978621852326643460184822539215617070754811583163696819509715428592626466998223486792110409⟩
private def h54Chk_p49_10 : Vec52 := ⟨27489542529418847517782738611721105819779854977622810660510448997323678457762857196215844631996918746158715067301199246779909631769476083780242277163539523226040033661528482284477843342143778578801236, 56812749221477856995547349257690746624131707558599302918492478602706578400163530872508233553425893690077640420030128046473955766983159619890135344864712035878250257390362930635897276738610564817088664, 4916255587754967414783915951219693568789182255051942962539506314682850109034527021709886290298663152112273901998268692466631703693881410304572946131501663296449721896870887731395034894636903726577475, 0, 10160372185771953350927361041192203199311628048360498407809058629816640730873823868316856702802474150349950870682951423172126070102239065441274440595698907511863130503903749784064295645373650124764625, 38677592301696265479736039288542226584993172159654151081272559780534354041543613665165519883651752402663496354227055113989735252560096880545165947436538836594120077488241077467265921492864569318400, 8554143995567171460282824253614874248025190410825649779116143787552245503673898764689525253202580995323104214799495721343907568403053045778757951648079367865530055214414073680384, 79881829438659890493499359870428045183173597910826251800213557994508942408772042657385456518652038673444639077095125796961828473040905613664365221728091669839248145145826469292688854290974091055616, 38681135263994441217908634407402202458281932577762152334292069366480932980547345067417945974194267682237099962041981972225012365733330662304788832215346704303295753804189097592047686136701205220407, 8548442775737530971924762858722068829402729029268468357360150443061109044657601133678604824105219699071457063290157041455377048127817269669318507528439172304383458385702386277377, 79889146808989565342257718779844526127651847526755544607170909911131331013763890262140339920897044726371597732136541206858136493618149122844039939561752995948367764931774707548117358103632841551816, 25186760870567380531658332845801987735039655812524708979269868615809048083108849478940941905329156651124402490120362948665990396667559151987535324283350317342392239321540408424315360570647032859593, 5568319519395476472244917833416285955442421561664601502716466224975752974248369660570505201168607374704509440091399757503164797958175805039504927219862236401791246939529728743423, 0, 52018867158710415040827959529739186466435292003755912066222546428231354376772520781272645549229259951297404435357906162233975370641771095183998911273986630174703823924645777598851273311314966627384, 3076270428499221923793390037260772471682151565005010960088335245267755025966767707266703892892905055166532510813603577483018886881210271800217561970801518674844640069585503780116199022807864613888, 71357126025729742965869886301640474484331491528156879702799981006664169420037369111980665037071581895732963722727624167117571742342058464537205911028589428579109837834985461454004161188323632158775, 161931697455106534348081884844882446383006520934231471575996116941360509893460421756862521723697677823973500616613153336881632882314133814256866172431200584215614518130750885237344543781724727278537, 8554143995567171460282824253614874248025190410825649779116143787552245503673898764689525253202580995323104214799495721343907568403053045778757951648079367865530055214414073680384, 198330934804769412901913194333627636767510723744542514311868568117506662314590913384425578968381787249018748138687472997506767523370786713828463034292984543891888831981434927878145, 450090983350452147810712792052917684259950400272451470449970995657868557806796946308848499750202150933236220008533149544831262481184218930034230130652114479775754936189197920323071, 544217998267948642812711212828932581918746039161931774010771071337252271627536403112211939166373651579674402881007707611950675428425327386628648094266650624592074047043342459958762175847237046784, 12623673108411537342906164342900686321955676905608330422838330161162631165778948945535344156631823889467936160847952428820071540232003038298752042145490908842752797962005664129464235316095007396296, 0, 28647073227814770450221121834866362024813983081411622883569469475818202105699443568437776223706074844746979930132924570815070405905465723474077062079717261816037480171415800480867437825889972798520, 115265696623241638616734704848542827350498681876761877932827893918983244419380887400254498808701153199875589048711242077780312634955824957101130803987260300636242153520376088637151472654109191736, 2673701619794452697539948282789608331796509314714385547873094648313177161180993733472712082907762117139359002675539811555329787287432754769477191774055242216978010977443391719229782327073912650240, 6067467460118535013773519329652909129516597633407712752546903412705690611805222201964896309106525256519703380164449589890369053901937322237909841618312870259794063473522963904150020407807493550024, 115276264233867857987649762668327245601715859335344863353317397510738175052891771538913950964090972934322312460778483385647635344734659737957946579565730806331679378285252419035857671380387950080, 2673946745954934989256230678737405255944470254433166160614132911439235356028225656041253507707538868033791537388959383405502040164998180490086789468275217335938676627348697700595908313222685392896, 6068023728249331477537568147874454994483098463457462069801473091465353040520145144105631293422657534623711458917305734862566248666280059923065899538906541992648080898280364693321516595148743053824, 75060764588359089648829198802632569424568981580323325191326029059631142541077513084235094407378846078577827122728791873429527033926429584783836521245276417240642515566689587568105461756618104264, 1741108532219112473334292897406528665804038627549439834908264428592700296580782132298056239702042861056270472528372890957471751239020988431410234993282151691070575174208097256953690604358335464960, 0, 3951121279040236101251705265587648497590057315841332279702213065553984689528134070933691528458887753697982805298393766578013734073106712267044964232563172649986771444259838587419805183217719198776, 24957395640818540844611816320274172819612238122168924985909483355745546068490286698106479494235365054747481401281437912880773099670129893574122847235709610374859731240473692079415563826524246472, 578911407821209387971296378010821687264877555473138166367514329891221487384547977662782678053467836260983135408206598411801013754766412738293184417414956730769411168437383647843343971573289148929, 443776459896449662359678513377403936351356143576895691920838661371821323101308197720673715336015838232092908415366847979994662167168039266989376531145913031564307301293801273721241656, 1313731537275479983345526037783919205880276891135766962857689082288089465229863077327576115236547936143280337829465067604176967312230976077610076733337694587011003658168397053812744234120653190143, 443776459896449662359678513377403936351356143576895691920838661371821323101308197720673715336015838232092908415366847979994662167168039266989376531145913031564307301293801273721241656, 10293832737669016424213010530526378575991783557733675382846851979789698479756719705915387988079250152331504694902222576497696688395489595725664886775001194687617670080470842562914660351, 6794959157023162769191777007727336986600013053298541136322446369267666209409837715770557327753397352365701564626186603614224825584905950832164535993238153403171288312596993, 23359934731954935508440153959318932270957270180192660971910511893588029553110671083002337097521692663562329210882508432556076126499395916567410786112332400248961363528503812658750496200, 24959682230050956233723312970446851176844431920203042921209380859246428278148949326776722573808905564888820892494281244865728716886922035192474360194598195593595618914320327425641095851920092673, 578964447513759625354166324674031446370934911295717544173376264774879408273291494501365571617248294040895704259647082452028657089361432679356217411433173108506777824215843746143343971573289148929, 443817121823329641932718125064667574276786695477465495584380262180056841214776850647712185336973310762724947320917231224141519131297387552633606042793594710820929555068269248325395455, 1313851900971702347838474292171451033246545750139412371804265405952943027549472910654070937958410294753942828844268116990783192979306760550232048767225965642487273294525995937912744234120653190143, 16252199891444592998165786903739935660248633390957835991284616331228223262733827744340829734315953155910600996619726605731087259683218166569330967894477750692661370187825104587807965562085180927, 376985806321869750338415279086047412206456095467299287716528833687989841346938659811032221863445707992261910219805570987423942810116134074493653863119118330108680400639306778130154191506997187071, 288986233322509481227405255212049912781373058610385300587469069565784940092153179282683948390589565159304763557825726985690466704950609917772615432698584033149436540212434939398015944, 124968903469872484323055217596055989934569431080037328566524992671562968018351007654179106929775203033945842942783097290008002651626083854055492729052246225532025395846201, 855499021403325851799539332026645686912294744498130054492809253549372783877151429146740664828143483622044174632682561633838824998494551798037364132456915507116081983848582046075497163560538822657⟩
private def h54Chk_p49_11 : Vec52 := ⟨5878257321524005536611107112285644600838335264943088721132876996377255918167103860744820442272777798686606005766399991901978994984263527404316642070250914164257389457812241234538503148849470838699676372667623191413058247, 2569202097601114894251879368172014072503137192185857754906223740427708317930700097259089497772576166535512143376971430719490012099517499009380945101684904049122256587610642722669398832052072522561485944100047498401705782, 1052222923469456370620284006822479819227531151135741684088494890948032255772052834419702144789496370167544646033865076343392666918431733282639661259963087517760572579798898539948757128374616065427881186914315020037371416, 0, 459762834971761161942546801410343938655551490629650534701923900135520291007981390918621644858972074393687093232050346641085728133731346382164923695636293715759254785823419940478850271013301808776446693160736212799916011, 4453896133159545727137234202894641865422188650770532958925752477448050592788939211852787526341908242043030874173238495349717802536827862820972271630982103673279505010405986988574086805049200972966225178629826210408448, 503402178014769059435488029531716465139633641935278131364002038624670866105680811348341235926369619564725434550223188605918382187908014188982876135185661360554810903372136298022500898417632359842431677775644397399552, 2620816418503060382704849193018029250608440515242301968814083780171241693815772141450242324882183109553513977149419057877301848867008037516322373907344394132438098813266977488850976115633725973679862575254830385268224, 4454304120935114572770661915108286455540252670125473485182128352661427763450985567917742808775260093777485876084539770484904647221508746916262241991735041440390744560437278902907895480876027970083495564232289132001546, 503448290884996224218258964263117385313907768346752743599814943857181428926674513118948758898729795557704238757557221974986860118659833726146017215590391727239031176134562032697570742109367541587221586314561424804996, 2621056491694671073949762672000260301030814729481892624982611966346540380156191310806181506859339194078408967425127251453480410160429078479078397676359069862506913689229465311831498562066386443694704989307106843068681, 2900367116256913934337146532777292396112602040208440415695872554350910167561544953432032789590028028052087784993046755258146938379835500146200881828186541777728585579333097043752935027808977428753621119695514326456054, 327814362911570636096373537858706346742314379529630738007725972390707509343543294122123167057792183286941210497457827608976688533946542354150220611195272130149073106814191914445417977307683189478520557747585206337404, 0, 1706669740540149647143899406792072741733966169413100838373777530340350607625009310078001411762856880349808909214177969628803265746925397229037716301209958739976174499233934670489658878111331581863323406887730722960119, 996250615209170655490278319829426057864642406070214528751796089623502197747608656128987594426851272284939744007361765580547651323459757029411370743393153838016181411908542168922728609371943824420911474487704623637782, 8802732991406120902456686489382066190987594087559106365043455346446782598858323582215517039789588561730167709796470668664670249585342700901256896376368795949120215480520864833674326502135982204918473407054852294332309, 5181714639559586680696157023062339629454569801841676818756103180000227120894501590283461174267614039042430502010048118025027502928673894551339901008460073031116999433202020962366339724714216075546947507270796270479491, 46019992495853343043793284275755092194395507852325574543599333622448164647481552877982567447051992690851517945639383383157835148811845997154433793295705471663286960926504250438067298759263496111102325, 67718005435887657290707608209162492673851468334153461385578343297074968598189602566094966272732590505815267448312941288180666731523585855147805948801381766506240315632267696106407512460529135988362606, 59418778845645014522999082219758870074619558071476915478457200246696918767527601162645335554727796611700012821265965979121415908643809123108896343979574487422334596989702195130926167980752203855029894, 176245799316894564662991819334838185909158732609702101069053649678790017354143463648496126152261567893068583987946717267204019860141467527452061576992998425387583192875701445708906003730110470023549641790059905426805, 1557277899866273662869464762307003266067857246536946567312235385983200965627570312735266966684766554449782108669144334891411221121227692775686277197300039765337005692158720411627530137243473422310709532173703752413437, 0, 916689462062471744331285791349181344564179622176626335670382529609704803299247109682285460848620288630926558218058517184746671287055510955949804788823906595694561274430370466160981662091811698885727807982174316131063, 11692448239495132005980680335973382482209970610669499621746782617060094218005109480428358835386522381067994547348195329050867586372105934785120873843722499373153871562915775501723078113476181727930386211054345336, 663625457424900585070382213805975508229588005591428847089701558704435380935397049478239840367723828729259330231535624259525244004419668130847709052300190082156960054431247192158978080320700112800692250898061797845270, 283044703690692733372233802058465748125813440345441606934462841294800702920770824541917802014613046091495726725385087762425857454467181288829402725728945314874996884461515451735061861615152524609358410447182324762889, 11693520208379908558135772049741029278590681593543858076534584146457225912111663131434656342436537214118445029770339044567895841315362660398573489223474909740496539223195367701249692559542049765954170735477358080, 663686295699148724311268362308758115286561743151028820501057186122831189303140660272298241164970665881286801414796499094816138262038551018902676822671223336470156955487846073903954248170825129461993932972157425833984, 283070652394897722681624503660415746716464017619980503588018089764347979790296576719597741282093666526600744135666803227528322930483941183849602617759112130273257670492401740735169917739988731729915996394905866962432, 7614096218365748478067766120244352565522705688003492767886132643484915495157505533207979422461200817023685400662139999474525488386716954297402027875176720290824202097270918240600090146186901546590632721682550664, 432151416889929945603718075384740656054844729107549546023487747247275843713099545309812103372626498565010744858230902785827763046847291108509748999052398250651685404376799203820246131458773484318441217129622325495530, 0, 184318079516317113422786799690694753020835537084458703419945025613414900966039169588817673683622320819071930065999384922482208640333011257115251841011740618425271955427349779972200545892284931657788821656616921035511, 2531655690041892334643377188693709648234695013888758920570934917760087947156052488664453776194437108078551454407580364884757702971827009917972105462740610456766371330029930119142812316081849512235515401528353672, 71412996091516251035266144664808265192307983162942954846789279324188264452927567075175578756204109905493811529352517349042393866096572592387047267817222716354550390119912090119760651155169272176879039099076174259054, 8077452702818555365417281277296951793498577353311803658470427191282581989709598856954366417336566513674870678431521371262621072351814855942702951871566904476279679806442323825781595000366537832762818902561500367341, 42036027782288205943398488910579659381739533740532195758716465610706480744306940083716016371137935503704730517871088520132699186356890454633245377719900214163735618735210013851911799128614412133240990034554885824646, 45016283588740942990727906073230035838948675961836252807115890258530789267173059755832116470090168337513911124286957381857710037516654668505021472654963434446596397108372773205789661976215475576987256, 1269820264278527309133904713580465601249798089924383338172336465692614536738170041380632690322791956820656054437405172173551228609203021226174140110692117448142011284138566621529944792008409386987344605842, 143628102546174928173772177567174563984424554889878970447140574591597497050985595220259048347626342545086506202027579570131929538026617704469189244398680277968758005193053619546743463889908538917027405444, 747457785404372048279846863866894546915835414356894746645241902431237778360412694451527962858289716790119072994806557959214908551663915298264167404393927723138943091960369457657071973542414052276457800457, 2531887639590008048317657782094817535463382524167442185811800614175066066306264751157346215076916006593528481077711241268256698849867499520211194958605031360589615779899736443491867831422018126694355326473812473, 71419538929169150736469178430930426940110201454475768407465449030656688000262049388973918856968822282523455845073252217364110015756533273439754382365219612832546294974997767589534688705793879657379039099076174259054, 8078192756654355656179344978371780595030325724328430382156732981326983957292676625206958812348549397255812972562182459318840457470027155807046470803928448701195152395232566574795585673766914395948360062636554908540, 42039879110763485628079694279287862260787761548921754067058936436319565141078836704717922343658601544313518598084124866746200583498916405194262755408171360038189683067490096467308728090776622472740990034554885824646, 1648608489564517533713372599828011568819396485096036647866484763144825607233114679003912552118614232133277413335276946506452685924765485884120217346350157915048612157054614852912318514739947384185879094906821127, 46503982387811681373960339526478899611292025482247386822736783884303897951035798667637778932621295848351162704798559246668718613465966570708321123301020754612418002246004164152060668004836471217911426548230720256146, 5260019027193296023564552535343377939290954991799735776232390008797478051612971661085100778102807595981243172039890448400097500653059432346535319212297762650727967092069100286084164159013458932300788064923598973459, 12676732784984700994800379698813667895231457805825459454299132050118435087505086892466189519229818932122969600155790555903179523456800114896791480280073897259148687525514458839924945458801, 27373766717978738125575569445144461733654953009823902993961939272837996974556260244349493299261179579286672736012497388713338059626739021037941762713772138606152967175842261801922255090552115163063090811627950220154⟩
private def h54Chk_p49_12 : Vec52 := ⟨718390368937286690387441452336871987995620854833215272342737627538745535778765572982142118298281933119348303851611308017259089986800468124756670681876781910088876147354022352042228508627660029740745084088058135602317116884407360431783069370, 128730759834822540451178944504187118328810205643351729332604331667897158427686812978872147199240741936133610835416931219809758602022387279886949605250779698644912212249794995621477500874784475980055372429839108572652447296696104506699630011, 128733323279401795691137202320435485892594040320097152748425433383885920061811943357698627706742419063698812236151025059849975678013014897480581294332933855239303003075451342435331376149515815712226592846618862274233677646037408551721542235, 0, 23063044056000802582393880549263512936918046244839964713308649702419668031879789337683817844916754816491054449869638038520156563560437206207945349850082423717387533561464823839319245401633327927495957361291774619974644111871175631066353968, 60940267634767496880907675155239330731447200060529068183926891582163367637267175238219125895666038271949266634666886689432616406306957164747058436197293265417223814935005810914230734382380987842512022880727851902787024593556930035695616, 60185102800661969963044088476671232324702123028672161806271025665579973103332927638508284268011641941165388733104128850105168917542980066220496053921375017305218636023700811477850398447268298673394384005019293737659922745852133933209088, 39437866237825041552320186825133897307131190503059664671666669767370932263655369639354622012441552253556606111737293129559285586398155970846747253390062934474391420686619627592945406262833636844626050275571373660482566267589715042970112, 60945849912278354389733437904791396720513800037904762873714666994070690001041432173604484446447757161295610330878188465106831786807005227019471783461379303570456573854171149278468644449877038589850940450468610927364085080424003974114032, 60190615903227298564906344548352005601715321091528534272050506377251234478748968167534625934928502341212145687479787979795185690074862975637669530161245175909931167781640794308812096180868022116496236059199101017097817842681601754759459, 39441478842795647806144498026165999376779127788750418866188769638917120914188529189941116061215322169544343970945475687040516166977337369725973573984043580383135438028536207908195408037880398439320094199427091804030653075799724254458941, 39684164834438179435708328153707696845632606265020266996376919224322433968066909718868235704419500465227611906740119795345760923330895107092611759810649087972169362607177612711524633158335332831533563494071285112511115540503285002065168, 39192403197724832775165902818677967132788130923327105159444838423472242102935035955817322994035810170306158198766116063351339033541388263265275472571233529447244459840841694255468627501565882658929328892540574579779267094496708562066141, 0, 25681849542903499795856525453330668528163545464739229099092940500101840953436920521495339296436841209648459492322378138485285945579686388462780514701415351951420707030550014792572953356732643376884155066453705050903290408163076171755459, 118988915231577535746361712652537982413928718500659232938859478859994015473384197583526781868787563090202033777920392932562167039689551929874554690161358769848788775028888856960722529354113424105812669988403071117120074628988158621048288, 120477905631524707790436402016448795395827747439345636886053718484181088217098608349600997844034428050879594002909776420986941469122060554400747705666321092094327699518658100330996457504903478911719970592709441130923896826811926522065643, 77969321792338519100403389544108748966765678794751546635486384512278365360032406846461117028410812793225434478410833657404084601781267621158608032449225384696129792610062145003535283160938726448711634334035672408619469628953649804799957, 1916420274744250752646643118503022686753500056931000447977200866581437953823755741117215575572501908276319072964793088306317158542992198131707425904609233360044419891187169419719852583095564664194355569853054339854717200, 1787559636175595702619164764493797262015036696620504874156249413812867894899020607486995629536739142160643999278661097230178336673905009120379292829460208809158284173709156400695786379515357837400356600488064473631858744, 1201304004191962849855531001337141474548854666006182365145040746025584182265145801059654221506350847960338800761271477636599585088139994490458025558023035051949012543892495669558784827025260054048330629811012986839281256, 21050161985769030399600200923526451533579430847665118444438302510541085017524381959286713707954700775837481190292024877099910430213877455061183589554000336708628034190816372825638053230006320864936585547194280903232123084318390741045520, 21313574631498520913812760899660724162256852514430158526252750584668119629604761141748001567351086249373985179725161305971997226797654594845140087589065742229187917844261326420171142636818598085865846274032417647705394621465594301046493, 0, 13793442373058129463336086036959269136228512248448435702870293725600341433307790913618821465012144624109966644972613386660868183426541808573813725912298944152979534609107915490315610205608949214678920182686903155223368711581306032877507, 1234482474547460431053988883153353389126662041684685751952929206438942623998810502237093979944278712043459841052580096926728199664534445075983930905635409125559764459174824753819327414350921126231437415991795545728018482722567464, 88637292105602214089965538480635094210986914177217041162592258018867222656851954561571227612669167491259192019855977898273191240518649607636732983488967184815855705426577479594012685894933222152366351854203325663787094067173221489653483, 15607705395278223499397022682144209518224148952561082470748121728631305483781730713661343875692780869419630104552561699563957597095676936739873731414395656661242642362259314482901685375495364758216925212900718671168964406122122588091453, 1234595652452926530384050477101966069133325946835564859735597793707389410528436210220965457187459587673370865495626789822361760294686855489003678087474355381192844504152536756763083465571207825212573554060192740760832278945425920, 88645417551173345708303531772277250954521975134976366936530649925097567002047761786073124194819053584784659209888512166230064033434896329827843637139386813533083060394591672850762454943822511239810763240935686709427143450662883506826240, 15609136179575611731928283859161313923931087642813571874204758117378839906737125639852001428391935517952635512964360799264101866232116992514824048203476826585871282237879499583023810133605785103127047204521805731411877597912113376602624, 803892234420228596680906879154615065830320032891664377609690740051287774458300175758494982423180343986710559368143897939974571035563422992776119956288884614609037766887481621095367379788260020140917378026071006656395806441336536, 57720406670273860463181480976398302672464203836749243984234342840124304837644616124570100447130851361127472030808354990856307129888658645662365298995710142254209244912137523667528809133703273364025562168630819938002467740517036103434517, 0, 10163702902269478072517553981483106408568946493502218499978149254082020897597040801648572717418930133315730149617462599435691396972166034870212180522063949959257911554468877354298163012478045194390354776555151567448239868393087075217347, 267290863036569690224583443291220163679031648495418491773555962446015448865980207986338023186129020810897006530674671687784342768146871117976580310012279601344463787872487248460758584765170124194869876485555906083023880120371928, 977339104106645948481848121942084059730839680110124786413124266468169911605878011826164463007645088137617218216834869631620961893329594402432596342527812893932056777958367184414248980812287440709550660059821263206017975381866320644664, 965251243509990370975450739914643825969259830032697982534022974444258103262238918817539652565436324464148854376155706528199596475839922074078226688366146672119244215293982223564490144625641399203768107229466606919406995301936320644664, 632499051336758445477074359921710600372369038113586014011412349445288652557943081240525535617654965619883444128485736465031810649691149726109695296919400151007323158664810836198212132267982709493923518758999333763534871704859087045736, 4752795310382206669538745059688973872295849993807528924734918185625869574755427367869428859758207882146833165720546122800255508288160621273192546195345934619150445927481141477268365785676832345655104967186203777141544, 17378419438877857821098245715005948334781475039318818503213365599073371202175010257872365807744826624973668221731789532181440249869289545746356134602956893963766970923546541694630758671867594614043804166755519680870161276872, 17163480825773963585486368395781970555636776402386411334627543533905014048457000210301856321219199601509134271388226461696461601615062145456633742094663750870661132921901861323553413045740958311477059195795096829467821550371, 11246693970021055954151456711244214658592687814356225819539002381497722601185841697734751152177516340642518863286417616233356173298605386273683598611196844548622827940007928995865493986942453601378989550186808210009211488829, 267315352146657075586605869502006716955219651678301331904348716297598612454731291908371366980220509675620993473539674131550283901169457610610208729457083059552310378874104197858891467965430203075939052243694704849026947780645427, 977428647627293164284433347159951312463746421776895929726676219615251598220806575921349195220020359989410026107165921424643732374752109957894942623151119345663473110886923092542792255702451314297173401212680302970317975381866320644664, 965339679544412622241646161318957292691184488134437219612156625474352868515247089491005990174184933852937626941308702888647774709360257116383523435894086776059143691150966798124711312567618227320751918871597234031808229298868660371165, 632557000713412607646763621412272935501176125271971343159748475629495643726777944739536031664044093810128997947361215387828140704953441364615092938030811590257953273168092874570333344941313742632371942732857903439234871704859087045736, 174059208650850835451999759244754151207193693915481952770941800980758948662224493155189213299843229346754102591906098357085357825003358980188475490300030049507644834882316187443453916010790600014900597257637689784280073560000973, 636441025749016521082375872929320319976196311058353358596548202896602233818776229086625394890772979673786864722371980272671035497936784406952474592960810252468816235586249736388221104375632067908832600770020838292080856464584779438536, 628569438124085960970399690808479526412767048524210417053882145832043722022365161816438655596831362973951272458367815803291538455654474085753627600786265893926719294845348598900541146866756367885752133898876666335622619264514779438536, 1338402714046185935860589471756504707238417018098615502768557765279818379939710380204759980086201082338586826714134814753421534976807497146158874918177529096959902564555434776728412651898766003067660273499, 411881959216195305364803457387084605248894161319435662335845798294071330114327628034437289076264849796017012530400206829534670575412260683620248851921827978651552990560415073368355601725145918590582474495537917260044139861965952391064⟩
private def h54Chk_p49_13 : Vec52 := ⟨55359053108264667352290516361940148138186522570453461140746106059043109583778133570764814467280047267624377268903279626649409767885980440689931437409405365157542383052212493772770436589898898705515865125965448656179753514410563611748728406311330413105336065225, 29360810054026340137945890387724444371255395064710353085284102046314053879843121209220108165727388152123156540389679637718661498591297823479317643673634538793764694645232561380552516530913716242112527186639478139103197301482155789693122171852539476390018587794, 9920206846572724871637052402071628124266612759304746556279436838757570014177700969671002386207370743871630635678350401819449940626298988734299652237067043678850471023483644913370252145760991580202737221931743310868643535641877679872414413000208306994901003750, 0, 5261380464719611939268870239133330636069341673899991008201803249516918345928023083336945867922717493079482246314888249059348031782990171512891620824725155258477391499894931160019297674074649848309819951573052579127534714714066889629311391441621237599461677247, 5939305133294160738195173917286110983934138803953591543644330814963109979444087142292652561995167607088978008540548372876405645210063136388924865147863813658134883972061212941331624268263777875386908137290804370262137563692951502094208018277540159504384, 9201475673605311366914384268775425132026565656970126232554658661532450953959893620240656534144514962283380988862258118897443952232960324895155640901812453360029753219304551895572259637712652937207086299847401575660788961618756339396144761064297082280632832, 4900168788909117446200248692973398657315945528621355502951433054772505685140095223272345422886740220940047957805133701107258357036766774615517001474227416996324487714838470731712211281403947564670501513983031831015617737504284746135931178024728986935008768, 5939849188165636115934191046941855299162347706298486847624250662683146084812027383195166440066119319722376677856971033981584403947925933202350246633024717721075255181466964479204983868455424535447494407008439289774507760613905947244420217186045451285968, 9202318551274067772236579260046606566828804161792365823839661332636771456643292490047262918197361043941609886496249107744462021742504590581836827776863684595567394912761839145975037473036537348132527787565944933955345012123486949745312837783112559188847881, 4900617656350799321150705898232311497403297711441409610324433778458316029790650429127053278329968873302573561107483173474660507758401118334023366294174325650531075942112920749525881359944579472906137288458419253180543461065415029455051329246930257528715319, 3867662106839868344786770895917266661155640856902813257765861635901496280783186277481388274760837626721567659391004208010388876562050899261369093319913468577427900944625860717293720296189870241025433319321472707164082207070749136920927719987667812534832, 5991980204942510329343808456052986584011239729307511244345883821933200963060792207007649969289658610455599395395549515158087258129509528679031455029423164399051548675613204851129613815648327396442322649451850444976792544912931158886439355071313385197430519, 0, 3190978863123600915180489407385944883870454429535134955876328000575033058171941329886080615050589458531703738514601994635691902577997222593094103053594220231424419102692875878127199241150789492681338461025342602290120998500709563589833289726455298198926281, 18191510060815040731851104968255949079112248045987968999499608920919347919110019638844913754995707041213244984262548591839873457798667914082655966723074213519500514282984654740054820288519885088878661245098945231857203287109538214103467008624788032068270272, 11741908448029319252777271720758202628708090333291805791261281600459962310869683587207958119626686568114306714215760811420929113031669947846922019196865449515635710857444372772556304212712047573582174384283717334439178137375196550495843990717527860971857, 9687735620942849737721067973835367334482818661959569245934061483572497124910726676585112836382464203445352632069387298968919045211016870076429401161588347975460159372006088253151076133228746232624114107094209139221480964801971160285753762197633748523578383, 282779059019016566399784428012794162150978135481998764979564982419250879676869433204134471365204908189511224919468581860073605952305464386221260919382209003128224144521043269568103095410804966558587778309696710939893655896458819201935696800, 174217517173325489681981365016015885406269884495059466117363681323654953459237597814101587846756155715740485691570137506058941607962653229386915362696013991583763765020522285738689517266285017669921108543685926947324458751606003102441256, 150564751235952658479725593917591310653610470812020895448096121869316643813267390107984484169767976970057354615789167211888159669303514609194450048432857539425347155703707131355592715974577948174657116575960702223798704623221347988729864744, 3218234341254470291283366552588927247564162419870102326707280645875936425357077951489269594355491943753165777739138536937381542826421073648172756190709370252092979544862116411029758310444491028356816581127901662082016514360523956885407579113570376016126880, 2077244293976267033668102702887772370240294913739051674202174115588329641444925191059211878181011766426721279053461396983148059763579744066804796515360861709950384490774728788254454144629828894100797008927421491987722965789995554459532032029481717616007, 0, 1713843620013641260297778097312220454901945424859040015618643523921789280659876774426682293492727679556500809678677993856051530264135639088195571773723514763204529922759652041660589351241153669734921939618008288329545189722862550763018484997797475886363593, 120314012107462305032601313619520208894519786812791882553939836366014474988136436590945705849559055021734797680091198644727004088984884798388899962267664053655962191814730735769354818712890243658917107970926063149806081190881802182458832870732536, 6832341790807531868408689784789303262088920681488737736573048903506098426180015934615019150380604067003487948646430156219817053948776203592563940601374213554235686453284590236943648805313408627479985146115185206296829633306472235048099460438592639127810017, 3623411265043043915888692908302013943221190101965980812549199913951965233913337801030211793010727859675156644271816914555557332358417613438339134826399049545250486432450956796103621307511162607500636627835580304348629498948122128953955596980041284840814647, 120325042549910292972374268033267058801162479506913728392683390776516012537380869027455154423839820971603904128388573146859900841843882930930484387122186027032520935691739397005131679436340448335811930281852622678451073117841058931365418878574080, 6832968116486724956726630087820052606102716300585484736566051965918939459285214922954009312350091274075994747076288773844519076217341455958049700399406082619203036847907159201783612797706351245024479176346735680867900442458033968464053714771962070919971840, 3623743425769925671436162951850002625075671167096693285940674857604722215605130946075630884753077920585321931355972605892692429598828319264321396384504586154175057507214340851777777285485604367645969933125050354335896243675522738008880445757840014247108096, 78348216373493659355322535328981094383970354237470396614115559437095509866063664037489350149841050705782582412643693135390842349645022404810518569996596096962622415751644629907558303206557074732444558993987501523574375674173414398997426765363464, 4449205715839025509120708190969591082792841480514714073216349742231865595493472672869900644203083814521523610032005747129824278746232246466355913497365765590989253078306032781875889674620241603588728226645446925744615912962107752360748823973177714943997983, 0, 2359557323813297284181608931221315919262179285020863941932516971714605587158142521513453125321877255191129143650693866745511539405428230894584300935516773645349436040633791213968374874298158617637196087317488303016077004535967412581994122804407665033540553, 26050459844223190186098073966825068786968885134115374257837029926704020998974275429172601684406488986665273801030498921631080482543400913289362426767078165779372779672028810478767700815236666682583203400412629081862734496981468967630629028728072, 95252537989807352537843927173453453614103866204917977891087127663539400131895656142011209562241041193352639153600706996494751398610188611774563576643409018051667941029531065912390411360335729808184291136839133161526402218469954083624811448100237655336, 147572166463833999095948005523413076849307766783874339815436380910959955757734730041490887615193986238321864858305080944538602340778943344263681719793436453629670730969649211094574146567743702919824777199877837459618510049822085292290978315319541316212376, 78588317138441765054677559086316774415807250764138672272501529207131448103181421269495858813932783348061128031271562243635569381394412132949284504962089688443522400301879647508847603673477371943932578446318927912148957122543436308375463722635195484406824, 463212629022730290841487451874687426953066549448351697205528597695960652191296629342838801454681996990331583636041312385638923048199235450552917996576575444024166871032447121829141936205193680142077743497069562738443251093413992158456, 1693719765073363293835927274116996062249113812994730549980002790365951057778265996580428163859103307490234108366729008972070570078556973868733048596311426162453098341815511023236606794862731899127233274190143510033317166968947815091299623128, 2624033966855821645946898870373424865842952227095627584920161679012577128237774901706234632939171703894788598441785317840438755480990517365176305984247921288572514291141223190584808277410499738845598251734493724679421982936176718815476908215049, 1397407238172161473577611418895175712324008430417748482247869582352604120203201713310823152405355341744921750269615336373218785573832807888912865578678560262685139943519246460095897692293863334990973127426539344055840833832051222201270593706551, 26052846579675740658267444734460232597189862796315266010012090116098088954325574478376764149219277786620583655816911819580668191296069745999722164076222130076406347723689034322588005692642236317684346559870932872652669840977562147885752349692073, 95261264999262260547020180882665618044373928691495428796554796730126014944151109037412857408133572424176422096761826418990779739137278870205652709899731977906048215547488935491333284287599756026528350010999461491117802021464218069324811448100237655336, 147585686982228469045398669484522942020670989401319648579259459938703530900083363979694082538229990228620284323686084499952757329017680562780552909192795115190721301439204289494993148088855384934216882037510075058495861845574741780787685135064417995248375, 78595517376894055742540225858487307819242527380059777267584511966856414917463529269396553149603058340466897666985170210936558984403458509824904072806904123691444304350151627843340919275120036940458991706042285316647591462259101847765763722635195484406824, 16964000841494859316623921929572743118699646008791924019704458701923411281993522625654427538145388714403585757258351910710782122740478809457798183151822101894283096575529682034215467286943274659492784877035918701561905127455260198783584389661527, 62028238437101453898575590814151091386933290016629451439350386275244607441621535590930061048753662932091214582086926908601858513913483273311172964532819455011711244476038164779033187460473309538075687337618078060788804331677949933270631588999702261464, 96098662789203810990580026928693125994835977574577769853355836899619122198758747382096849403687594357797366239521860648999130857236386657572064216288577452296383915611078249060400724450267147672800551178032133276016515131335393347717652185696774852056424, 130442192305276328392476639723849161967505604952439321603675538586361117983796816416683224292674057306756009742067770957935773402604296634779854106066923899853668636211191647384177848589140286620353232993180255123320964001, 51176535310328810507549174397539507106614196541649950195014267599254842814606980565110667414462274267586431349518360308767025029037160307508642618166471993470093842681782509223148530503588128260866017497952453332934294169637066231384769830807516868284376⟩
private theorem h54Chk_p49_init : h54InitVec = h54Chk_p49_0 := by decide
private theorem h54Step_p49_0 : runH54Schedule 49 51 h54Chk_p49_0 h54Seg0 = h54Chk_p49_1 := by decide
private theorem h54Step_p49_1 : runH54Schedule 49 51 h54Chk_p49_1 h54Seg1 = h54Chk_p49_2 := by decide
private theorem h54Step_p49_2 : runH54Schedule 49 51 h54Chk_p49_2 h54Seg2 = h54Chk_p49_3 := by decide
private theorem h54Step_p49_3 : runH54Schedule 49 51 h54Chk_p49_3 h54Seg3 = h54Chk_p49_4 := by decide
private theorem h54Step_p49_4 : runH54Schedule 49 51 h54Chk_p49_4 h54Seg4 = h54Chk_p49_5 := by decide
private theorem h54Step_p49_5 : runH54Schedule 49 51 h54Chk_p49_5 h54Seg5 = h54Chk_p49_6 := by decide
private theorem h54Step_p49_6 : runH54Schedule 49 51 h54Chk_p49_6 h54Seg6 = h54Chk_p49_7 := by decide
private theorem h54Step_p49_7 : runH54Schedule 49 51 h54Chk_p49_7 h54Seg7 = h54Chk_p49_8 := by decide
private theorem h54Step_p49_8 : runH54Schedule 49 51 h54Chk_p49_8 h54Seg8 = h54Chk_p49_9 := by decide
private theorem h54Step_p49_9 : runH54Schedule 49 51 h54Chk_p49_9 h54Seg9 = h54Chk_p49_10 := by decide
private theorem h54Step_p49_10 : runH54Schedule 49 51 h54Chk_p49_10 h54Seg10 = h54Chk_p49_11 := by decide
private theorem h54Step_p49_11 : runH54Schedule 49 51 h54Chk_p49_11 h54Seg11 = h54Chk_p49_12 := by decide
private theorem h54Step_p49_12 : runH54Schedule 49 51 h54Chk_p49_12 h54Seg12 = h54Chk_p49_13 := by decide
private theorem h54Run_eq_p49 : runH54 49 51 = h54Chk_p49_13 := by
  unfold runH54 h54EdgeSchedule
  rw [h54Chk_p49_init]
  simp only [runH54Schedule_append, h54Step_p49_0, h54Step_p49_1, h54Step_p49_2, h54Step_p49_3, h54Step_p49_4, h54Step_p49_5, h54Step_p49_6, h54Step_p49_7, h54Step_p49_8, h54Step_p49_9, h54Step_p49_10, h54Step_p49_11, h54Step_p49_12]

private def h54Chk_p495_0 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
private def h54Chk_p495_1 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46324566468624680895582, 0, 17181320825707599833811, 0, 0, 0, 5746173396153279892407, 0, 0, 1862349452051255858196, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7286134546718271762408, 0, 915744418720559890803, 4057637660734719947193, 0, 0, 0, 0, 5790643684721279732007, 0, 1619472856958343921204, 4057637660734719947193, 4057637660734719947193, 0, 728245917845839948797, 104029186001407969599, 2668406264293320453607⟩
private def h54Chk_p495_2 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7233708164557586543349983861894752403852431047, 0, 1194398985345894456984993750813812968680745080, 0, 0, 0, 1194398985345894456984993750813812968680745080, 0, 0, 188704132002706276488886656698441219038270857, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97841134169410104795241785221974691066195136, 0, 96559931727056074391981947344381082774415937, 61652480765338492139772034435526508654710463, 0, 0, 0, 0, 96559931727056074391981947344381082774415937, 0, 97841134169410104795241785221974691066195136, 61652480765338492139772034435526508654710463, 61652480765338492139772034435526508654710463, 0, 61652480765338492139772034435526508654710463, 10822071540115535862595415206391708220801, 39126855822091823721743781489156465739523137⟩
private def h54Chk_p495_3 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 380676047045374585142539004040914592381387306044265197748154012211436, 0, 519655054444321018016202765091561432363142772948783710950018319483964, 0, 0, 0, 64987848192024738421038171679661039867155083057294012057441291977787, 0, 0, 88470802652586236470332777329596591731596417746677507811010550304413, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1423586759184686232402256102014928659738809698923934852088744498688, 0, 1422564886242009324119116140880016147591811294296164862089264849689, 4727500240592597789493348935587590553983501587714488630568066914023, 0, 0, 0, 0, 1422564886242009324119116140880016147591811294296164862089264849689, 0, 1423586759184686232402256102014928659738809698923934852088744498688, 4727500240592597789493348935587590553983501587714488630568066914023, 902806038152854649755914740453910196519869684342521516471298401511, 0, 902806038152854649755914740453910196519869684342521516471298401511, 1103518000233218279773892799948642761697772230010000520351001, 2999154713831125725127730246500652592407673974653121700940556343577⟩
private def h54Chk_p495_4 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30190645867558514571186883243999599189712008922827955141429799074826461214131645834816240449, 0, 62195419080347944345135690376025346605356793407141615737616862512598960416739810561113624151, 0, 0, 0, 5155194843793715125074999361916448426934346384803119110329788401934846855378803454427629768, 0, 0, 10619924658776558408734695669816201215858759523704944655540526416169065295706780780498288032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 142287510814953465194197507661677817468568542780223526287440735177040511966448189901312, 0, 221619297926621454459866905146954407469927598876307606890180195356107335908564770932946871, 457665793734471147932626247315098867753176791854540886340306083347357048936521401595129417, 0, 0, 0, 0, 142185374604115200606378637362224103242770926495350173076147381270921721641464219600311, 0, 221642133906098927867602988694029530483842608574911044789555723954045454698889754903247872, 457712126947392777986700173146724736640870984711439905391344896530845048936521401595129417, 90235472540535442872896422822339447086790137907267915109143265869270468756937777148489, 0, 140603786504800619586987142835023180096245382021827166616580037499575589092461426263545929, 110296635157386706570146658474701721133037413237713522005991481209675016029698999, 290360479635626382767887711966580939851528544743118490202870404394427026557960747637868983⟩
private def h54Chk_p495_5 : Vec52 := ⟨5943612053199037040121133594076024683815149851084686475843933986332553981960373471380347254919432695211320057988529, 724909335252559462933458874598066413210106887274148182035979419792170538113291763094559714367523458681289290520214, 1014886680331473068911378164308549762433404289355323733460064868259319902172952549874842907734019510802147548995374, 0, 123780125277827294133298000659869756901192567357668132993131231179306160682193565119269824680030015585366054045519, 230430761648983946837902693833934029648205540802579320743956362493819590109331569665397745981603375864219648, 130298993882434939936797204050551111171177857524303010060438814873800986722639485363581557391462382066433536, 103620298911435664434848769787990829483014897441062339748280055271341679929475518659366299671183074563121664, 230265354827818802714992344170447356854661280089470437175604647162615658547730219519146241266041797357894444, 130205463217410532782766350662267596932619310580630840944448513543160219960630419550845209306229706464839733, 103545918632828456214058232241452043203592653615450485155174901554104603568228921643729039979021620045275867, 146133898514207126024787019020829937795610446879200768910856852786748923720424152448317937846506454023660756, 82632630349607672782378106399370645408128659387887693125934086333184094978053494037828466735182782556446667, 0, 65713614522535320739333168390848747588124522718478644865904254787420357310317092620555454631205932425917733, 1108104364827000101002142739319596761814595127869073212862584858194340888127920683344171538607672541136427406105988, 1010569400315443599204346241220046342652733075596045985690890485176689116342458003638432323627821139941434123265165, 673157584061925246042949219951038499621911655856559623644835179916504618631930937938586604306199157432486002256035, 0, 0, 0, 189211447107086144891623332721463690187969389693224752020179030383036556097441354446646772496654290395874074192040, 172557017368802397271520027932313413004476290327760968263029061543707890194298479682081671272406566422596038977951, 0, 114943211737939074595766108877213703189507237891119219103044981122758731707017950737716760383863265780813693418049, 0, 43702900231849723033378695332977523485132133665133273780302070978006584744522913590875146956540897915399381673313, 5330014478446858485196860246925932164739467552663881010882670021930828824037781994373886461659444574471793719003, 0, 43707349027230576294647283691517411571546584565896738583730254241807508861294523495697705931593698709653489592320, 5330557194456920702172820514839909319801679239830103159662765291055916107236775537803063686119136735926311564800, 0, 27726779628470037699628513358923528322364620604901550255001478261579517541194976469345709602489054827555735894687, 0, 3381563649433180605617359038554861685909493773378003144188149228414769710015042576143031055438683017781401800997, 14802053928246142101576536838866241467500978034961245984014347367146384239536347430247062451421626106213888, 7431545378126114203246728023304560207534335785676798626464742397514644267105175029591993068696435280625278684884, 8148392466301962088325809524778925613364624213991274833253957086497664630456314912395629821411044779053414684884, 4950184891022086929179456890013555289832829629285000148842474170957012421702085188419672970479203196806375717916, 0, 178622406851225169017926315398699498439439100635854912745929187240737953125762458895284438421493674796, 101003528049034759393960623944589174232798053275213060778387303571345542735449036451914767324398406197, 80323074305498821683791740047016289301029459921622761254625881170630418514147549940307838545482154203, 14791428781371369254173296915328928096814476956167970071097244748196235996953026379925520675889497818945289, 7432301197380953694010797196734210025708446059463312263415862057322024163245207812492419103896435280625278684884, 8149221497225702469085899258175840685845762037668359434385364640886556282934403324696553115752820311181701953483, 4950688415934656909686843925867152232109332854713608717330369232046228662443224428930221655279203196806375717916, 9387122756844302928305389527266834680538553118877494321387725811383575763902175937724959510513709420785911, 4714854401591463313757339138802838433780418560792919349937699844731050304179974852913660587727253623773888547116, 5169649494050568487937371728921387101449729064798371375697180956089888946588478214413995030278793586132952547116, 11474069174117215280886803844880721698372695540613254707844681712432440743502740858224467871712731401, 3140585167714369173855290580990932392296654413347731019607448603477900527158369737709820105374075800330528730084⟩
private def h54Chk_p495_6 : Vec52 := ⟨264265296900128392256191412261407409061431187782303356428468921978576520075874106741898925022987855115952687569641864248603827923573594219, 538955485452932900120803371154791763952437395591792877326387794639431642255241678079019268250234179611517412019415848685928196255405278381, 45123958554647169462262551657395000338756087563821846373088344077440802330581876423748635190003852018095244434603505128430261410072352838, 0, 92027993592253071346180726182640520529135460403472961760573507649295930263696641282423346094802710898459217942435885232291320217291406562, 9058846181892465487560254399409278316149842131208002059621859951327640995872619380436156286008021526004864207639862269177262882816, 82352439016275205384527450663224572497103253217050360268792077075819063931841606893873912278058643074678336865321227137521506816, 19010675428578607961577596085251589680440407127029069704916802732124435153437586377103348070849141463897108431776650006946789549568, 9052343599773445517482566703439917531323097807488110100896691751204231637249191886722087391420724814466562156781139769649806764448, 82293325141654470548563418179733650930920002177529125666182340999795915746484989813392538827733949039592848259705536800974995823, 18997029267066398393108850969243555424090101540159526132113004332702827599345955664208869711880258521287272381064391274152614257329, 5744912264001638320718542207114025406286888363264357386873871990758922473315505776317282455767246382934993781945894784155076793952, 52226026071701163472745591351461338272637063697808237886578257373732297322121925645394329988779494452585441295463858391806162577, 0, 12056133885450302375961403439412770786666504341821739098013964285080683065759346835427320082643342135139451195910620426952935105871, 564310278003540007349141960323462649777553431014592646930978591597507138348719402051562112795238432987526647172995889547107910314348024, 53089737209593968423891378287971624608289921250596630658727067056184080755551333655038210734291902358978614999954936763660612443488682919, 111865330517040973535487310910455868224077648608943905682377061537293671719261889875867229732585423260467025190410970955573568824031844257, 0, 0, 0, 96357299576802828080138322424596755080313497972007296111931204510822160500778374682949810097981029622375238882746933881280476752415920, 9065195543546379099898028510818059300097236251871563998886575263650840022098484772875489310195495298638619679430672632718247047492427769, 0, 19101264243652016138233774320400121116042438587325891532765721316801663623695403031324490405506770406601964014077441714382671517110372311, 0, 1943143446614099525721334629441563042335457010496684774870998026124491359874436969375036208654362597658166508057449662898306903977533711, 3962939977028574781666113427520268315925967555888348561773638320733388521668426117545842524938171520492879514823577394066439862962855089, 0, 1943341234844973030765321066824116978386238719448852669702801882386779810276856933765464651298667286623665881923197127236496767980163072, 3963343356723834467013735685902897026381100128897361193899996752607300430463462794470784448750997052560894303071660106325172657138147328, 0, 1232803992738990894537961694898933410110481915528077168561720576782419556192278591651746898043810198680887504433609483476239216375439089, 0, 2514239612996610977889991055548859953801095420437686043852759891423794679414323214208167321959940680762836512282568391231324321749132111, 1479465438133939871673644089087331623225536594609863041261133383533078383571707946729197439637804146003793050262549796588186112, 390403730418243711183080884620694974138824870119336251748852494617705786858810535021981550477342481120597375220145799237451665353583712, 4149697487824010476578583613753953978436548987924183271434462247702158116923817106950914894530283992961395965911349564023850758656344, 822619076669015662593404544281235606596981880967033322273203369305793267230773638786332000847010333501481884258074972005133655916202632, 0, 7022121945547969941174705228511771404860324816518034865397545750102596579475962596266597691706494300265941277500472543881632, 63836923342568315780318732166274526307542952570669437572883587938971385660960176820608622672706112028194384309663453489007, 14736455222471077315867593598768530274660720075512012583008070790242307317098298469028716385994657032275687741267205824707761, 1478403454597565481443589838953013559061231481348019605956735684925899609900758885270470176084802515118778600982946160445504711, 390443442553825217887487374530658637675308427049832862462714394058949252650428246532333921807812691329611962307300999237451665353583712, 4150119633087343962863588720829884850197846750186305762801039261132435254569000986136864437431531429227167840980198843627486901337745, 822702754211753949265739878022978947448941396312176451136099113451083037376651733366155640737640720820510445657985372005133655916202632, 938243013408428992717059382834212121802079328751265385325886305159497360691299391600871523732610112544382869063281418874764089, 247686943732606132843971844346547339254115890504177472418603191306725700030441470138891037383257357128063710804601332160353010246441888, 2632725592611988381507168618474944212802822466008124559973568977754103445096044703545430852696270268422330599944704840977085491148456, 1146833328682233913014656274569626607773992621504081715577414096018717032451314882973046139557681923150720396363857318599, 521900763495358627879554545788467441131821489607767079647923090672331457046552024593047457532602863800445280823895888373369721970978168⟩
private def h54Chk_p495_7 : Vec52 := ⟨63660025308744716148268644039928835946188564384983615238849116133133547828050650570440975963228175051098989244401459858864865062260010287108127945089052369588324, 26026847412448481900830790663479789987246737886458762923069557545505089878066535056848879750554665507729696508209244456220125628632152262148201224427605561319623, 10927716801428086555390703402836636819990401861095830233548745237853144543891004752421854703180684682953768617576702438524783689708302866863052419347664301381165, 0, 4458915341313745010157271342398147472377455089968610095394834328881506226446820870487128157074598320368957293160866995161258095404539207271309516428681685949544, 40418545302350678265662956774209612844154886711555309974922453156359943124757669169338697476404294658248129848351444923173268103310142674616654116807812495360, 8397412499141349601670186530815658500901551546289356399905107889886735123678611195129641834452091377503488871406220687050740990270818308225290390016, 10360397350344601231251280183848129324202223527410493342709320110463190654288391851335202610308587051669040870856849534641544765091004082403077177672073904640, 40422655054226872167048425812837522710012193159184251484879609693802876855858080283236951318013444052450865071702850029878318554072358603578992505221660781358, 8391384704512040204736452226191099439189718382686980087174767482120443894408199968732796663163110829374683417272058529780295734242138811704115470423, 10361450515804156845133509745397650879673591727966899647575525753364094832376696186623347448321109792737865256648518209986158454159326962291055524523148920506, 25643058636041284778038281934942478034093419705949599984135889455712955549256746600453442179619085299312621068443134616489088300413473742148184049472136082642, 5325446208439711391113972028619881988881824308357049939975658012026031247681650504655945389540487006199309947321290027644304640959403629022945367977, 0, 6573029068207993831908749521015869269982503875597325444390176127133704330835788791983733820569782496643914808789411530770905016440447303620957673930414215494, 4967540911590093679543342620743381590418529967580953905204723264285576189843188529203005655045766615010043943037777394516005884861444592323670504663031746676652, 1408760527878557197020165477878900415366045118794732567281795825892346711930786906157568706265778060491157533518415994446166540130752206478485943922212538788015, 3630025055186039639651591525815017402036614671159323675117429560416654289710270420204369139390561118629175675842028298237757752172698163841155424033003241436259, 25395657948622092557020221217274690486534919688400142811189600075634522693941940986455074397581097938586347460478824622468724342064253532060586, 0, 6509400139049549378716600749721571879319129497496604271997213688415190863885163576130162669725231922999128861861010351620771320503478825080407, 848219597286634571579535223310436090993686463182408289231299088097989272068865591513329847434002289520360848220780308328847819519336486986871217481805772892586, 240549122319460333273475695447703675749158695789480545803293027146302168985351652487703847130893159767543738574479415915313765952559712551734437694166397711249, 0, 619835307972379980240969352027876816181276793948749703627884462427100720386979885253518479070988153554434772785060601493825425131924640797403930468579863769158, 177698116010123445969378382623560609670644411028893636586723855987733997826468700229833452376296468920081666434701770151121588063484483732323242365977710911214, 50412053511053197668866301346422415789725177774795077655274113173560888041933615297129466307375949940631460558539282475881568782875462927426326958928217565335, 129863379198041677424650283893418300505831380859708638284795396503650990786032528726031952958449049435119402496289176597963023075176717899962556396520031321786, 177716203526537539503521596329777446895875918331647458129227931979672401709952773331544677072781206459915829859273019503328398555451993332519747118386772641280, 50417184847514683981663284223568016371324015575998473574662765702624958907095997048133853730649875923028445283750835923300187296554847716696163314626482468864, 129876597717438891753326370211070722452638549533883875222375272748965323873252377953140713053769460624173109243272481448315463210523999141674578049668956305920, 112738432828937427631869757970368922921455937073071501369393249641224570868540200324037713984354354804597611604845394741608691026088234053668157620418612160786, 31983321129828050153001685963388165206792373317683866926796465207825828866926892941099866741604085252960195139905840275215647312131053054943015266238846908265, 0, 82390259285698714737630326041924461562837967945488709841973112686508177628127107384927217917252301192290142529943736862285160528418725242814802926221278886214, 36527487754640622367754099773003653336339544049807765396973404276331924695347298794976531991268226581952190588218398361840136042620905634134844201495857056018, 10359540052410237716215642322413935888906116570910765008859141865356620420369705649899060554841470761551315340168570298910682389446019439346902108937452620736, 423141341873579381536065888918011841665002238254707697215781655304828977860821594302431144470985616568718115024082915464738509434131001955182540847605144, 26693525439518931735637257742668177005367457344050638160190542291379203992253421648309116785570374307923148431484175771928651796080506107234168322537428759383, 655113648167063017064063155725589964506066557617393013493857560470128553962277572418308298893179814186784037118091353575451859003495247590938269934, 185803452655801745275302352142961952605954321002202285304844553789016707030337929740659898754951100612709465438870648068040383558843140822910016064, 6509400139049549378716600749721571879319129497496604271997213688415190863885163576130162669725231922999128861861010351620771320503478825080407, 478745786083435030877280003880712125590152371705540380893769942071081489453980645431292653080384231037225150052981825516126579087978346851075015866, 36531203361132645176335604155096889223583909134848092464894224892368311541977360861700287077145241907004918213807533334928032985920972022582279789962628124417, 10360593833437390283761229694569622891483987196385404153579775881443704504836865377221082799072509121748939180112031911420779729053453372146902108937452620736, 423184387689260315463336875933961842088469203140031895513580411669201124390928600125308345091173814047561035984280471488735190639192154519594074076536745, 26696240727163614186733073442110646987435961238890740953613722550387091509548223600463953929315626876208959717734952200185932760215669089634168322537428759383, 23174424576184165745215709699171103899887232521231728197501479609964931314103094893521922869012933740586661553872082985354631752607140638292678844924579760383, 6572485389658793120969588858462057669810124318072195416633845948910641995885636853220180480348920704296688184224576312329814671140675210024018479399915699264, 268456928080054026870187714610800348433644823096854827420247812289781120443733724955309399387114531744326986862601827511494724312644424928056672819159656, 116941679490571260953930611693326911662011259309927688386832345953129465400187672770124490757441622565419277570313990330847435588466771068399, 16935385650548122443814081077048077630708765015399459731971636696089523967074660265334998164089275473367910634192691286344223243783299450085464223666650395817⟩
private def h54Chk_p495_8 : Vec52 := ⟨8584655744872468861502220367507979193734062337335357490825966788451218673371743177052408237924951997198284618801737726944100512669059029780015424324322235719784889987495238561956910703, 1457923038303563574495534940559379453862173486777231952893961949126331212976688674299292477513610745247084596655010319663900810708585774682165494119004010260154348250476401866553821920, 1479547857337882036030643090034443579644786180516760534603107451627734493956600650257288091837936337766937005407440562218848979923424044636006627823314794191453010505203299141926620416, 0, 251055446645751195308056003246662814545617361516892073725077004502312022808271457751475546958384842294021661005126569831258898537720718076396859682306006241227630087729524811467098545, 9610543375696140824770774051530822093213156481358208179004609869544255062615642652329170725518092497976724244755411726327408063653422647895962496108856198854671164612823202095698944, 873575986803723599512227379111899252162816397339958365415125706095437165507670810847328794118881414565973794933942758257624105021559484443298530841820827488089381123584, 1481551196898737096229155700098311150969802991620124190386648124239275892319148909638795252628121032307008320551388356658817735889930682060139062887715020705903515992654798665217536, 9611520762124542297457484180673345622263538023305239127887610227889544092033306282191486638615117104822534800687234098684248720936537427715438390820488985728996973510182541317667487, 872948920235052884255473020356282615645555842494928103943194816800119774708674355532210200024663133063615508132537819829169413994561320023628719989729145643541167670377, 1481701865901316744231188563272930061289837397782855101843590907872152877641584766526472993101957867620330231690813272312618263449237717646024667627158590533906357657056289809785864, 6097293405285687314505398170033684798861840352436181536668100969707575516317452792038399119077882067336649442893654740849497318038654947167420471381641721487081368965809732122998113, 554001834158267572455107074227117498079870384760710167246842490758256742787839917529207012075048356361568385865919834986361177179414069092668432455952357873549484131223, 0, 939952297961983371125469578171878356012350025039133956550811541731365500050164012582996574697425496693539195786322916985591072433868094544576629230829806941425129512788551493100536, 84220154472721875109963475481066900562891493380466789997626416454654640799715528371717105894550896805094076128760211268397842645451487007855273706190139021683233397601005119208820384, 85335042975252699678068832747673928927156025401403812559972494776417641998841148847434071463879214990832299344740416492606566905634542869140589457129297330584155388492223630083252895, 53785281933814880500610319656453067898846663365874030893100572645178873304841327688251936951034440829806387419941898779182174416796621502138436513293063473259301739745479720830868705, 232005844108276880052901386969634115422701643250442480753900671278897337409472888651421966441459473183180637553505940867239409150130472336669862392380145708798760112, 212065356215300989483562028153969694706520268322766565199319424511413858508113407125529267792955359092887174105004047300064450982440715348186045892026207400585306905, 140200784004476578643368542522939369145252964470622668721182518305344541367990552662861525274931197210079216379480288652289981143740341648902975510118487971937561895, 14380790817893811168594499499470866535820371227559305820084541283876495329988893469935628875478691841550625163943576278380057979692459159219604640320651707251044984550940381944104112, 14571160231685803206038793254151424993700847927562775691602746332607012092243552011506895178388421350315061080854473639018847475865311916791616792071441840594308162912157842319402056, 0, 9183964107423556654900743534050414848521707739777713414907276681891654373504695418488630464673969667368708589731384448098755906303991164887879532872601165415546905435753162229066744, 3013013482715674740078126698693735688185164455509055753960815617827357074215535665111352109601821962768371134727277862023653910753329458743531213185562751683556600400129649986464696, 3052933141622667514480796982518972256566483295259793514010868299457509843765503010421037643851248641410961969323636983116970649570904903451613269494627524913168510180478555278447440, 1924202946874861622669933812927848352789602271985597405079771860367991707935574450159900124280863339706774910384475392147723690118984848228077622391689291015297440171340117694391304, 3013320171000738514074740098102963679255263913885534563673034079108388979983109793991910939288231453795760734684726576251894060577089498887413453682952055861581258212987181104679424, 3053243893245318505676778368742548951683237997495510378285108107921470204539073158660754460355043731846396197056637486104715765951382530036376957197177096757826935152106233151717376, 1924398807432750957672727918049820905139404182023550225955459235166469667701234880062124485622956007704568997727626448727065032502045092764502396797600826393361798506938626549822976, 1911570171708270767948028572542109012663478581049387779106121003875372318654100277799748782709043850241426668783392258200772309298970259430959505666568084045768602337959432751352904, 1936896719255726536537806366578597749345568923948312181153259470148150200618382409092800954081326634977529829165492290260889026828810873366366734665627851007328106278716372376054960, 0, 1220787420520867568379968026658605605833102748983910562426663139680030725953152304342550773803555799196498644063489969153163309839968776400703490537243752933258291127337489093551096, 619310680270764567311792392009734232229059792225039487083490429430729434646160327377433710247985373733802930351610732800496540625939729393662918457958338985288677921891266823935048, 627510545945194038371545738912755392832178640489982104154562777276723928642857103619354716348230070039651116740150780814274803790069919317972683533723807266781891721945185365537049, 44019049358651948113018429537023195320428539210401627103021815211405057949764388025226430638305568972557783255104741892658052737115607528529879349524419757741787734708017256, 395509202815749950085107046812780395193252378421160321213443110526389659400223899969276495586181056236738685581360610072310209897315901697390077081405692111950216794147341916192551, 11107314288763409785681112910049216775972931305794004548687805340041659107786744197965520842424023077922597416250287260265485992824003369674719550205742187142468881785272, 11254390691062730409485470245239880399489203164223958749547108208898600502147846786120962998643455698300335736593124140218122722502103751363092258212866710216870340183271, 677167597822776473038201838960407160738287856773735411331612099694595539490605611527802709921436111716711858439314434357666394302628358737551108318155451786546793, 7093446615759947050481640244415014309072939778298917467787867975203392935175507683428032238341855899786773759510910262776041065408802938533752627465241664401491144568328, 619373677068973200978759991349950325884237324215583991141872053841035900966157654691415407208849006536953207858836438150460521467525873174838078403533412650673448103791265365537049, 627574376840535956145388424845393399220062987781862606826387605471317577590683965582793819131341675580149931940499773973976836670473548580946592787653038608657091721945185365537049, 44023527379818002312392056430162568107934644194012765410783742420265359951945188082914369999197969400272513472165251323432141997495504951641044508088718187559887736166415255, 395549434341262436586345559091595185892512658303042341279172077547401269932749183378192444610601389143977241908969012585399741646927986604268358050202940969755016794147341916192551, 392914200548432480174030671998130603420999371635218361401382636696230489251602920588493297385058213637822637111865111291573538976582718758539222117899156541009568665001306859230951, 398116506545574322975074547638963942577750698967553421859395399678905815652436968295730723244057313315558395127044473832312626167456793176165146212670519021212061450815386859230951, 27927355704606542444705401126272620477663740967532986036382964460310826594679848603797657671178526894109503054176294796351017576716835427584933756841045775198482420375297944, 12165347727041673281609711177505110292912616631635369558047905972111457733208544811705002504316070836431633481937164910037474097725842323509570181899998541602001, 250926049209993372287919742390852234618086803833243249314212027943399755323741379809201467624906255155270517519360810132972817951515441672880473454100274180771018147162274218719449⟩
private def h54Chk_p495_9 : Vec52 := ⟨441691460718010492179929355194137963570675667875672934810285189092534392889290799882249359093894820636554740186339078298263796951126472071418190969791451494428131082382979111835481364767331303014618776165540, 604096390085361634216320128835030417294819048190728618682450355301601164929989320391597867659360061080801967891449151097978854148307189782668121723904489523728089781428456343784343107108138138839421002726660, 76178218419641461823081560711976531105826070381027506058063940739910297766346562528124067117336336539351955946730544649096237781124235517007653478335927317218178153831026594562380326725973764144402729117107, 0, 104181829870624918555865428642389181069340465726839230140120142184623955405124291796568559407285793383653850108165532088435409256466147610164280238075997338776848639741564511310885904116820965332262264291493, 532086842049555166033680166805168467445568363548134788004396837020544938518872763353107307646741352471764384029483599718961073262827634874368735803106240775172405162063526245651252007105742000659490239488, 89077846365735045045051731199005926732792886869737890463923218502793721469650985319560936102204280959109383253292035482456173168952716536025137454470718099027347039875324438398340026320384, 723340788025103880540258204918185379532941979146218636617906099138078738472307803361942545253952721465004150725754428555770427025811193846310796464669150100159662151527802885328281483156067427859017942528, 532140955921238675614777468526730889084493725937349311182943171889952079802343437047243441517273882731353304835305910343743970416279089343251185538117588597497147133303647741199940160200935196186554426727, 89013904888051445643215550198352809337671830648450492005692476962422308949040956646499580989115567854349249353344764713587640267246087260290988273981336906306967820746230721908696974435777, 723414352548689551961004603329568378095109476678686119804151573463366862265732209142365694675801946842100191303153996407440427852137615003471265433625964856546866551848788177255166190260783083446585057496, 337576083805859379863231526881723435164744818667759345586694683682998611852736629193053622268246517729396940438734058069066589043788487420636902589314965062127398670412965607135371439420828825842026744473, 56491125002241458008174289169802775915210916832824032710548746739642033833752304018062427746925791752085210998619580785151236508901023301923681131150521423703464846985819916844877189685823, 0, 458914844652620754930684236350174383130789574965967709297901834625118447990440863436544002325069610530938005039633392575981226315200332544130854143799256836009682602600132391044523720157850293752195409704, 1240823669170801068844494894232826832711875040472906615923548790164646584052906672495143864663523628208079495102477992020667933737987773663545824984808205459893090438603690767520593767916151314271790857472, 1241706395933054975757125863123873325124870513860932454287016902887741080663389799949474080512826001160667389113080888060672799141212070910550236767532192221173927730812915517953566951728709972046688462183, 4123521945696943799431420839207984487306538068468369719107138152354806356528460019945964610358331299398650078739896861688896784797191819540713428597016913661792463804385991653210416070709220361972693185945, 3255590813217123511164703788889042546905578859547898107872470435644209072974642203955348410827063414397487081858960941054073785337534889182698969392595487825432347436779923465745408500096, 3239335578573148050914321091235758160623453116844442693564632264695883985778138237652561722177739184677507441123974234510742880192025345794255126600505094152408157911544126976102356615489, 10788013218316895775057286187631753800629205169679710006803371124048177669411716230718865744512492351819008597642110464250029762929039914874913065075219712097480172624208139728009926865215, 211873576808724818191609790902549937548568886091576966785193805176570584586458327536426371122763368812673947346081747675512778298838302536255634648644711488620400288631488149619141179698527959870001652096, 212024304137934284743740282928294911469672149674376575707673966674984381089672710042713702607728467198580599293478237784817734650833815590367910784483111195085560622565137176139947459738938813591746218840, 0, 704101126258527210547464798317986102187103699456164676568296544892512660106634227834254333325248854579614895793934696183028656813795428856377421719672652770152846160932306042283540423928455428181313709864, 44391252800424242644567928809318735574032244154288036459770749575932850647301186013093246098272432100587244200510042251739990991382669208765676868802953792531060999999132454504337495803629843756638071976, 44422859716680125970263329244674844745367187792049398735295945830308431213859858972788931413036414256803558968854703852381417317525975125765087317269430361062448957316904900558081716925706828287692283520, 147521654272141494871003647740314782599010149116643285323653042948938013387696792287521239874547373027536620713355309059356541153798668557415903324293115848698859834646908187836594306391753182088252940504, 44395771292381170515184176663654468664579071657601760104349708026386128924838480497532256312739368883972497924441649654522921462681135688279893879366767591298191979279511166111329365684709559411608992256, 44427381425838159356975384734559961027964547894843781804186699553358831239697355419903013558701177101087733741325285644727108953552760096642775482068309453192096656365340670869134423043150406748709060608, 147536670190058539593140445580509514908313818813653646994832480594427136017018912223175151714836070314618006362797497048999224504913456286767157593004678283442536080413475223045100319287037526500685825536, 28163496520954034869268106055525279897069981749728538569993300181026893747454134241025819880023109128454833749188851220953481036965252313636210851434851389693541036836275743715697933720687877552540142424, 28183549148889761936941784029671393196497300640406731689560400864524439984068084464626965050863173481588653762760006280017955142696890753667482676171517250400367591538021004807980233955477023830795575680, 0, 93593339560336304766006090537411640719863166478919436680908086716960945293369054365223490772300161857037002577826527231668876993191193553782070235339017252525941671986792308826163291123826552344909145896, 9124375428563898710228314402705032642701205511159902259068352040894110471081219696586526855089079421131092924136460975373103691887921207003106792707921751977586132817713686592318788133825511924079596376, 9130867774084784920987753765894666485016342259568448339980635164418964035243209696085947414406943699842282856012034293484078071134404466626518702149953504594001737540726791738647912047032885087073568577, 4488587341191087213621338180313993945391942559509113646523258719706747028843355975389454481995385887844493412494008228958477215173747296691469617188358678326127740405880813059043015468945788456, 30322249495974559019450867408568459067461305112157899249237505487409535049071223116287698738604843606001923754606712206450354205068775815481300292937627069455860814366400691142626966782045533290888080191, 163645419832616754209308413818641153133651498677612568584392269528277384883396628565543358180155306848032538554169921348547767508235474653734731214817947842883568969064757318920284345029079720, 163761869409770623059897442692276456204767021301853160058623110831695779507039931193562592264330418910310258451418006575548345651342014837215454509128464259866872263480598976272911182035107519, 69050239651635562118677859360216663138521601883791405693735205737629950090400408987414431524319368399620254459574196941774035670442170082958437818779154321313914106283510356948115393, 543828718136814565731074894021583314935085037833410141479451123949421845017436440206866991737298895380597002585079781994612103214692071890278246595491662444795030428546300704715655587567114968, 9125303567631782316228952379621365127295028959202181444778711554474919659348603080926164839896184936463604399594908914294699957396205609439964922079165472378105700592711249967233528351672885087073568577, 9131796573559436426628406493090957134235177324114146553010996646471502762727463385211527272569051441663834743798416425433181393365223372294322407178587213136991219442498130557433089647032885087073568577, 4489043961436467092006765648057020939719955360231928573373140372034530475574402938411422981197941855944497513348203670105676350648934462514466246715377506353081999529960658441195642305951816255, 30325333900447312060420354170726679865985047462259332021856571165166976971690847857385954821765174156730028335679223228887783905255405530087153453075125191970632694455881648317130083582045533290888080191, 5788850073521235997041107312424566328086800002503360597759764890362672664675342087450209872571526319686736209579593522074146337197393858030655491204665514972777185522600602478571211448117253875297861823, 5792969063926670085903424982520558129174256007994995193197180001926967341887333291489914187197646614813957780967568014310185646558278019587446431064012713141256777307206352629819387496757253875297861823, 2847730178525520761706535785879593606948941129447589235275021418581746026057602524875499990722092313175773088058806021219141486949402356632941597535252930041258597723030615792090853721744566744, 1240490801241130356763859401169088734649196611510758188495692981565756054442474478951271790900132115967793753567410156653668620462421089053270513226224556129562617847373162993972201, 19237585914604194053599432753743693788678711773010285993324012907623186324610158740661676414531128431358586404888827564612411295638079262359510757257414593444174659360203037571563573365472881672521583809⟩
private def h54Chk_p495_10 : Vec52 := ⟨35773947210670575234062229941287692521144230205786896109951281406198677175153537431989722006215071626685552625731508702989489737569616296777891079346549889204922775851298564453345751506546971432487074522767482189542698409508957936, 71759672880162086963086909921395204202247593882220993663933027313916272883964950496930734086819106559343426027836812716203421340237840248153723456607611121060740083378541509578131673641563904845680951735027964593971683758088631864, 6170913659752183841753491716660258290347107565678161394097070458913609537665234966263458524380535173719485850830068236679849562948461095099836834235236093181229504980185639104658087968507346081996586560471959898723793857656796175, 0, 12378281878580052449817467354529396268742917252605634340996442496779148386394046778878546330000647103853616053872167162482714724976736216381922983895596417467313979027075346721428270820535030803420471584300407894658628091897358025, 43801233995861801858746618945687193765916698769082132641581226207976038378914992252178352775470798253950443747866502997260805593677006475473163931896871276935252813460416995924197513330146801582456611003805785748955946876032000, 9083196920499044542637661760597387920987740252073682587921961079321972092710372997679528798113717464783980468502259422580905741869926704721948162448623720839449097818515274975357444263728897424933149406877184, 87807958737393345072451684915018930367674752105550842394336337319763334532860355466491668901601190423492021236006000918291164439428612846888652909903611736146271514849639891077709916360604071476071224827208907632404561123759616, 43805688650823045956805159947521204516035988122063414480962570708711844487120724712039906817314863770935599070873924636259599653361441652120902879911849770344378362815044811093650859900773007462764940838062052571742290296011407, 9076676859037261850964393963421312369880785608299726422343521375233565743968506168540904655579095669087609622754720175246222715249032214356987758411974480444475544794160796490710619853751405534077767972281177, 87816888944791170119433430644509563087063134252294034274196715998250184809327319100384579027291576139887353133788263640086337940724027203297984112282202033889782497989577703243173481713000792295379224035691082645451923687086616, 27789164986820920892892984802960024374866723406903596240954633950518321050173184072726755109221285364933801000953172793857314996767954519690755486180798831932917288719629894422842078077364259537061649755092950965514261780788593, 5760354943350589297300413122687308535770169122979545040517228125364324182173674342336610056090732819694531133155819014195287141989912844836697893809093719950415638885575104185749176935237779145469062568160423, 0, 55708701100118756038136558852372582273556079426956395114653849053346561326376891964836788357219319416841850396828702131294190959108588859127283497844732545153421351542106888889219332525208418673560141340510121187292886340791784, 3470442713602991047552586240218657731421564231324860428731786427901978292776542837383827397924717720193169880987577186749155191375929806217576124610754281163673940694186030425275968811653221273430366985370424305944488899007488, 80463454776480648501357266334968496351280395121611750069526110272160655226377211438844232489263150917916697863352991868203334023412250772359805560221761922340628282323000439518387928130404693988057178529177316933523772236959375, 177293574627685884275428291450752468577662945942104236314808347840759130212478337496706213407156978185872720154026483212014497316345926733554216031848046742362619036333087261578154764520761273012642840403395483441221651340295537, 9083196920499044542637661760597387920987740252073682587921961079321972092710372997679528798113717464783980468502259422580905741869926704721948162448623720839449097818515274975357444263728897424933149406877184, 210492550278026985609285805670149923311325507828919864053175165688805425431817201476948364080242215236278671705223624918209764339896547370175212963100842294556861855329240330037712613087718261740834527754995545, 463818183948541731292514601711867788784587282637523211206198170466661239183813544454517793133041943217380189902453200206139846617480598403039951745481877776152810803224345490059553791464194935460436411710370471, 592586302616908735888777600079374741046625009924788379383173250307660396068103097092022380078142410761813149617327406904373560899623902573535256651728315019732602072362916309793241779541621489267125503711153126566595901085184, 13739325235932636845790622059932629098680594595165989970722536443508049329805455170930272053050465411784852843755013045874678162792655764440413110173009542411453115652544424008033136008280299371823275529502136566683624695811096, 0, 30273297248358247491420540106250120612450344169656815901302070027534054235510576123223141497836263188541448911693982172614563887422921832582623286210431867327200113554309129575274061243100263927772427758416734188194901593746920, 124157318633604161441155114887827228653927443875757160944767350434528490813286621608099501655534210754474058400918470615346098428747245181764710689088841655424267303383074977161310977679731736995776490017121971738898933749736, 2878631961313987384971597939510278482649683207614082130923609503899953815179603378907182959625832452214279068590504519484553179431179011964526455115388363909078761071939467346402882264635420682717998780918378054743847791050240, 6342791889899754836117049269402665023288494683898754202906535890064439217549706138778738556289640748266996874578739054486295523708640913977395293111474364144712342239744438040233891629533554457579226860895358270040958366784024, 124169956345095448450833340742739486715045515490004445026380418372882149017931203271943143686399508657441272746751085106738442366810005450992365223222642079453828507634857092233042599286058750973575857662982125379910931950080, 2878924971187403670016819289944615533381099845245793385160383238647616660705684225701407431829916302410574113243044916190984027763076765367725716354983073572765902921717102761496412554029486147507974772763342969171873807466496, 6343437509302909663208912438464201609476312146364773054840647711844125912854286441392631459138404822914434797324037123028407759796404288469540787754170749353371958204021069414745005063998578661119796304803583256993595803457024, 78770117777686850972462816353998854149264567871805287151738027634511327354362190062211367641949817581879836089043048548396542768480192707865739810280980156755293988608706922478780054305173783437697596445668768741488370442264, 1826313431433470950293676110053137200963472914047192469486427468696569723340179771833544455529160312748173414662931498375886252224730837810263168603715608520941983399027127776962073518744199134660298405574294460091656797340160, 0, 4024108040551173659337512675393644191469235674946529248532561100981970221009549451939047664854848352949428895253832655123715950697005607157402148158274354945685111961024973730170801672015592779148412561838599528635666717273576, 25519842062093760404242414002248144591990348192767336558305952897778900445772655606618804295096469080290121881526671897157487060907540832763783632676108537692420532691730307063267470045793933466136079239505900241250705205272, 591686666834594409228252833400409410640682703261726424265636769830663555226967484191061854839403319021625814809862418556407949832054406675144178074455453822727161155926258143570756876340435819175690684761159183714004237917529, 457697669828049048642396358645118071910491085130824611641309822678884627839434742161780241635237469135199805017572129244749850912475381905786897193387840238690025108724512549324885499392207598939846358988001799656, 1303725329956037728331946867903042328082698263369898089119673635219214911234432325877341785127020660112202393203079809642003254835620049658742056868788576652107531502304892572992787754528833455065517828297298504572188520651943, 457697669828049048642396358645118071910491085130824611641309822678884627839434742161780241635237469135199805017572129244749850912475381905786897193387840238690025108724512549324885499392207598939846358988001799656, 10611884250131671604298483133283284767332138383582463424772948162202583452893074429518416098753978422115958539662753525279432726732005757890354040379870183786984653504936022127996748173251137159726976427355418179751, 7040997843485320610644300717109537385079493304700749881859877426413270962419780750550800838992017526661642983774020805664718119608733297884842066652245236615446967301615080285835705708109144618565403993, 23382278265716474510024132558180837077802200048858683418829262861710833764554679515534546694427502349051030660671309307179205776746273506895164799693505708650604012991742716135521099749406704776575013047362563327000, 25522437961682637451760228192336167779098817137504803720881088053632915289117835804160471216038429989716975756806402064905680612189523004718012546924484020843146848015296609013384320248424037705972141356024752465975919587673, 591746853695133712346068315845350648390034778608102393486112991814702383467950468825645449734635915104135549234822097092561933570827912372565263792885894193968296303374779791152732838179475522116242670220359183714004237917529, 457744231030142361115141317610581577782193865894126183489903751509969118688366699919532945409127724327208978559312356208412968400164315751046194564442844108208669104689783304657811037881872304820994134262787417255, 1303857945982414356138473893297190744419094341235741789559819782820324010167418335099327653279350715559548468061077814240311630959459738371544555532934641649594585521970766074394487702840106109831525599535698504572188520651943, 16190756370559959887283758852621487536116667953517328698615833964098628831589809893412855492331048734250609185734459670494490476482835979813646797866677610331747885767174727886632011566095330397871626093250432900363330639527, 375388477997564193071916539514649438969879807925943878241305787567058017252704820757567772443305442845206600870983900616368850616642704604075070531875998560574897461845707428357638309751247117667012550873578574806269179554471, 290380774157839189463475413779623799268265413095146613903852113543152366425578901541205415584277613064713163300025857731612686787334399973005860056460599330399421499973339991949644490198687420729991199828503595544, 126491857239995705474574599233128133278437146174137062215162615549851927255363871541612207646011594382727969001217609985157678594256430146681024099613220288614066972986441286186302118852224725214382401, 827132830214478342472258718209972153542118157073310416309128010145692345200812847444567925184517289378214501158245869383770596612219540660052097695609817848740833843556291204950160010134584464649679403717332987594638029773657⟩
private def h54Chk_p495_11 : Vec52 := ⟨7746060491591581522455568770406446426440605886604809634696564343752638760837253824723369099094326687670473760395841884793893368650276282745310979716183609406754550093479745330320594566816766822414761245101442264015933591213353120557075888707443005021647, 3285305482829645236619972934157207179711064417986382072553281012828776121742174380644083317030912825063974488151190567656396082837676179821199218688633616887103052349750744132554377719269230486852421749883596720393892723132229496769677051366627822506482, 1337268558096029860560298315331359032027512920361837366316213524668112784668993135504218351935971964676426074297518635461870961980276066592903727572527668500839005488654223706844364178706497255622280041359907471484744810627216862560437725425508148113816, 0, 567026163021869930691085302371854360150433667132176014503455649008562575618247926476898198966967797286452438433213072550446104526560729467481882393783627175711408459037176944144722532816499920176505352457306683506467316141347009747514991118432047814311, 5059326151296232647972962588693023896272803232810476654550598176207581782627542653007576525978566832734362268623373874150136874206144582749008869143534741291527727156488509999417443074302165407790831344986578156571166335619115266609249127644224309248, 567003882026629327439926577308320997182477729458231503334623323303497120225396504824924414817549672295277866988588958924923025331347883615502956378388997406785222161480607996261256491721575108724587302182097127391618126714436740569597355537294653952, 2892780922271616261291334067801419758844693510355198924365886121659675057216770968842952442597337836054845897044730259496363488163252737980781392568239536858849962536108742891178989749787528578740529858536292908533748901111237346324294878658670375424, 5059840692753389675221293072791320866917437898513020009544528647822860615811245203848001806893211700609553008225723238596500570040218444932342606566894838622752022806597071187550163733581051194649670579825419316711881128880023942998829829524252937046, 567061547216493788947292388631710816139412063037578237074293395669027187574438629544289624048752381465471576306262074683241866759499916613010569256726034461028768203288072322901977662206348869666411791169333635545211773670294572432165148203019489296, 2893075122658232265010819896520931205764674465394105856580175720259492691380525858229758934321645858255940012038050441286958784201626426193699751957023855526880735512714769058364482016907487654927004120917005942473044390023183500300086809878858266081, 3209828498285920880237762751211088688289363752679619787342429112422416753408621419694934328271635283767938065128074141379121001492952729738942935860392849731838548992419480144627757943270383638519861669491123185673972219706631722926938104290223658154, 359728779039348768456524890610853988527752081401992872161337503235159753605399668738077511676021513629889267207661441420116806132803508683627068898056091209351879279583840413694684674000694361873598062936869935484527768954370814955059616640975595504, 0, 1835289990392475733879654427353344671865224273097741658031783580164013306789604213282270911147969258469462571504338759037013899643547107617759916827148059134700801936191097465405339734675095506503206442022239962992139997689094428146500315790349951519, 1116933114955524631839631603125154394242542232801907212952405148807433326306493608895195782626828096552270801546781467819248291169400944032250028556143075686501756034337422317170440183651871911075439760120308834859369720971112779746948714247581531582, 9952774984358954513623047971347809752080888843916903892852039245407031840957672639872241177502447890963305860503970343450663681969564524681289724722167824114133265624424233883676008880147230550526496370101234637334343099876238542232983165898098976309, 5692855429244209295156623647953607059952331509152025459924609274833459805904531701471070314916732534345536246979433315764426255908144844999551541739933703471164424940687932991310608944189639012129122886000188396639424540222293942696067212846503067291, 48668857860233538511971412559278188084253978826926789972627009062033230443385907601303914779000018985222957334117139780817373430422603295506622315024197129297156741145448887183425011965684971299505856358867098731243862341525822248225, 71784096856509666869055635678445799154568077912607997960890774917663898029478593555844863801323165252424111295753889835010369504655307263842746501926115854064082438968820889320187869991143576727633720632431220786897084661739732378706, 61564001881435891965515603452048895296575946201120893706064160111419968206520936822316470963612725536837127901090504722852489766644547453591867928585501049997207166968854462899144809768285192434815926791242458872693419820108475476294, 190719718580571578858779313131940761611176589442948016145340451201260649158395428137275454577618793066175115345427911724031108156283494421128963011422258384672449134458604048419190150123454687757709083168833006723892229825270819859718912773750255905, 1699460618598457014252713719496112124279111613782765126489363088705085227603583649466832066354242195253692624957580011994348457377545231989272506624816935436630165925493731676684530076750636828712495907266054673655144459291606536037745730212873014137, 0, 972069292993522186264653390698532385546920928317373446627377368823195687155118936786329400813389185156628149447737100005821781260432462130776097964639315027842771337713188531041582902118490251879406805146998724868331399748892731475686705202219704863, 12660222718451059467479970432494970803328977341920005523254597434049061844799740571969910799605160357558455690580852270458017141822982846532494315374764226444323740451025101467784279810563101394909699112077230945876374640135552428470942503616936, 721382160415418747781721412918278154403937383356859210439711039393079202858049630873813784646435697006058216724755403493858578887175924893644035780921992044716490492875684875321385944609422056613486805704375587443973081511928198947351757315523303870, 298889944830777649393693477204432342238849340599469480248698608469966161856986033939187138445872664989639216204729631500755854981790391950921445631212648517765350676218069081081849100854014842298229806427480470752703862099237423265255339814310213089, 12661511375808451185252795003234525258391416202555178211926178379877189079366892649787859949402960176313368977386779211853223631580129310706125676498886607961611998770580515424056796499772545202845810564111181487895629676483861973138154179566080, 721455584664110455751542616949143517281282898178808749638363255971637556787148845038884793901564322346548929237929747337749017913093382324211081557714044416942911249650253029628189027406208393173795472724060043056525744218410295985658595558093891584, 298920367119028794389458399973831447773215122177273724831647214235376001043935316482363562105069748517755213275975734500117536709760525700160978940416054401653411365162929990827318163764524278084614805054217874550183136986367518889463408594122322432, 8032126060704277248219955693081591361315262617859375577956742652361012893090783716188480029096651658654544658229207740904280319395869577987881975596519439948283197731631539064889199946727184510343449765953057556939257594371377645912643878975064, 457672235658278969081849065416837614253398929238615706962411990368538080362677367830734573337673242587811851566003775473609278832361449025963250053993292393347669316759735160955391396610301757364380994541847502448914272996252751496662005776171697730, 0, 189627130910871198914239525102573525578243868283124443273561258824002164687977536985820943844109723072218910000197819112015657023608531614704657601519275659298918385863816021314215661778825493171164667652080475583132155517424283842426715870233223711, 2602237933305015294261196012537607447764385538726670713780590408178149040623633167092598031256522369337343278860561480688086824975924155927980691312379318904501410413959745379301342818805334433419714580009587800457609795478915503946287812099672, 73184975853238226177445631716577177549866727139721045047414595751874890390018448836639740419497020585664153689857493623017397512234425584871179425003266396042574846782347817096393901458118144279059529572985386649618449825291477421049337943086659154, 8208158483661664735671472560286429158989145138885001267937089236601390139144586964267867182744435345783306954278165753856497601693132169746036349512450267272773809682132548298891663550595570344043222178144398386667313643053866475652714052972004041, 41859676497261552756987151435342797706751287079786781522350423276551852292126967427034187009825292399454937057266943820370272254679141374257335803843029154740886673026000041010994299236143823292879008920849173029110204349866979912643566154616338246, 46671066204637223399964348107141793631996331412096570894344498762277075658883239970506801681505148931948995630054018201381044626717181254149762850032231082566633213900982007637402610561102074492917398571995843856490455332788324050856, 1312570547739597115865525033798237966351251777611212798970366456147439117566945589255778287573177641411981932901253880703703712146229676680119170154379477369575137640795968752463444612512967280130964819937737233499405499125369091704576942, 147213098743155123414193636789042879168892919039421069584903444391594917016244693562957206175222921407569749579839081317748660998960514276192465484476074428596450279944943320691382381783653488417470590747198836294670262567792665724835344, 750752157359619205967662771538700637416599412521330508636876593598649056345697863938407923610589508379716215640134199468337520241301759677062652170257951029561704136152323925241522446826041054855137712080946114755702775791931220187890657, 2602502635114877221158734704531473466063047436935270486610200774035175229771649445139679750394674535604517434369782373635498957203005565567644560783348536315018748891415247866122412477757277111955112745473345914802583451780163840411165422932273, 73192420289934453227544864329586837093396564395720739191187414712413815448147917240947299730507847875459846619793078460308650743914049546667187750852567347124329359226968156729679235113037412632177555854523201066820711656439509421049337943086659154, 8208993424378824440028763646239298647305896897646874827384664268019138932165514738155029827968823894538068430246438769823367169194506965384592171829883163948806742510392449733905136281614530946049794602632822780764018140447088427316249175361171440, 41863934498417873678862121901332398936273733604893419091750826047844230295181515308542384384147992717625370075665215554047998799868499465951278707856436867540042798180269842163750904961005262495395077876074998170706171971150307912643566154616338246, 1650958508828414310080328450218413554956314590792362566498121517964790257011111406514415809258647072779217280177340623819399190298464629842588986062052891779126072888733296407540029605159869537002129504277360186227964413765537285753139456734927, 46431326304527977094232364038197630703458159161403526363394088125047280714201270259218137167008058773126893049541145467849666676519053354874937876231812115752649784424241917912439405209419741545908768538099998261115699274618223742127667625428771246, 5207567270069831513350236884771553912771566021759108499864275286826388390036616874667485255823216566975313425554188180195136138692903598094601289739151765526071874926777544546668414222011613175492803422697601887264280466830574276909942818359477559, 12898273757463590106728113111039930508331533649550783181517847146505700378928526271367820772863547154841703490684235757817359042481321723313011397922852289113061123764733531978875473436610648358249606848336464877610832601, 26557367489523235339261745365637077340075381450985647825376565351845493959118014511449581512218374989720174845366016985112908315441305334359478991008380343338836461477954771110557715237755152460211944871846716240072606393394529846940203493262471354⟩
private def h54Chk_p495_12 : Vec52 := ⟨965521497530499905989344843406869152067907511836946133849477482819236137442544121861163710802265368625176323781792775062706637358422147208852842142843859946113818687874278086687463697884355921768401163135805085007470621218506231110642069908406930894916933634445073059078174770, 166845431939155898234491929703603470300679427801657242566165586290748948325339935117728331522860959861395240078925758309968488887436132023098794779921216899158396049830611583135993626751457987284765484963200759726956635211983989494634144458609403005476311138953799423731215111, 166847360568890947950039699784218094515054262565615455455718430489365260193252702586391238508819988619241585185145806366753256075276898489455213885901332713068836711750538911611435278308241139087161093897213500829200227182459495078388997423527032998422649156452858397697136935, 0, 28826243430985904381446705074825921556393192430044458737661756763900739444415609483647999712322202265296515521005358693805216864605712925015841702996970476041474273782241957518361809296684104669968736886349222083736345357840307736948716873043368632983765005539374159946711968, 68006389833660451432500382003812228360307093659915016929110730953381494240825756428939681985895989928995349007304871929487323933010401279698361517714800754512674671298896263728139030788865188077466751202841605047778474071168715288292291282597255369662698428358165105852416, 67117008041186040173636587354192283364245651611173306656208483774377632065123230617239447926414646985003895630106429090533180261763135296381027885903985100978428812132167423938470462080352890282958540544815499505849818986714990109326350340655647441334509572740333417650688, 42863027214368710257636207369081641614242614519562889624124561787156093230503384185909966814005533440977791788882656196757589736059891097835273255115014584990534698197033084752558163921724251113919390702960762873032094382902060136358173554588137039637311438574177472947712, 68013306190869888007370801818435597958774772079744764773716135385850052903778830810545622772967053674248479395587840569063556021289775782982680182985833226289044046580854456557915398868085770720697468151148550834306883078874837241260342383811098268840926257011849444356432, 67123833946862630681254771238711260459930537259723274344614250912171992768149357014964434778483294911790513623369711263654934228576627460186842095499874665922099624112277488667094391067858041576935625338472215018481523108296322273976650132773352371633661339611267264324959, 42867386451905167373496721207793711490821971891333827419661499794932201608162998433860483434175431402181642956735648012696989747970446181125275109745542159857575666589171455416761086363735046348142286332556440930177467631808903287435696488311877610842170974852064735711841, 43145834371182408749521341155459665767412427096712296565195747973965390751487740875672275785442665298956423041889838121134495167492726497140645733130197504491462349102832071192532239632676289431858456973723554011322289972445216961757779507777292308549197638060741446241968, 42581576812374852036300718387242176512447812549350190684942604273744132249690098920656587618434992163619911784926804170427947945091143302682759703301703771427901827918482289337190361694183306419645820947124160687489069152871191803949660565156460172390389759016094463726241, 0, 27193931002102292507871617014754528271441110285373198175659592010697519419315302851599775966025388353979740560980453764455636653848010924092273952825663207440637456333003683935289375544836667138687072528986852577617453559287822003883494809594450600714206994344578492396959, 132077074925506662435345781277574109934647905989634109512210762074200723282845498897220523252157620624920199458624052849339926151241641697026753472231326606915565618029306950401735141812562960126014797295130874135819335245902253061838795606880856793468971595937469715440288, 133822551095403928934494113569076859671253711878538582584165455475882664424338585464520693124170580328732961303997141660541431041666506267954494768068918280603778090113812879882357753453000889584089488840777127185496024470100968808749760912410486350547525617254730069280343, 84347094699915992648054335756660765399777744188002428378036017337723808379085338774447498514804209823623331301074997052580336654302983726991213474619947423959227654098585851919824708355079139759397977531158515189171131209253356905803459816280954253317750264767063983810857, 2008957732171288895712169697573036560210519152840380279928291116738140410845986641446122024680171983344688797656837582494933223988621865702624446440869880345632506045753039680138332378821976038515903797013488246980744594407166052145348940372230688973377200, 1870554853470977410457763032540322173509545391433866170917710786075444435126780375702815157079638424322293289086098679688708796926825131349312788850894296064492754981159686822747226118641058895031199772906622255235969966816191914205798530073706214751303944, 1225869127792179771287939526115562467265025724476181435771353153907509201643239604694602634315597970098049692367952149837162544705266178227531486194291835210382829835486459356003515556228776690689472673486166483217221164793041927959938023268866034138976056, 22552500133756129756494617134154396829329728201641454071469057890439755540446306186726930580455058279305892504110068437496727087315876228606416303608902139669018787381975799645071523144535290771291511960213694040555472079955603977158421490856799270897636604034043254214320, 22850541983629235474173344925020188521893035514716526224639923949758356256250687689688491146254329739537839308159896428197280939331028876054459814793839860464762601495109785919153997030942289930811400186160786243590950951530701334148561443442792375641889760342356271698593, 0, 14402482356773635822607975815093651274775163946259388382366095295596815296579289198948657106403694039246499801335576763834114567180120634521369086879732832252334639013350812941481954165238058356239834889834670387425378418738115435111436070961185313231847455174056163669407, 1317032663996996105943683023496072689274451403703861659792863037888467148502299831265153127943954459344860939895156204359725761086206475558245937465480241980610659362221773863930013743541644183611302867969504454133571345356240398699800796362429616994065593429528664, 97882079932555355478581557001219164704997487130688155720502689940120251487023903893218234025930700324805199744207474175014465322753644637860821692702038607021450656166555902748896390133543874262965204286565349855288069535993825132215262547198267729100480977545563500381783, 16640030599041260797505349651358109283941762219567728847275064476564354484164176608263420528519828702547358783269802745903749122324240476175238457708799752821782423670476458596167927152444613293420597085270937185183539407357918224342629160773090685478150207954641953542753, 1317166721972920291817114431727466482221232015170039043127369545991841998285745393284137526236388993740325301764055951988242709464059265290912537741841553908131356581294672820327676098937809625321263910555147213242832792192988136271367527715047811322683827651601920, 97892042132856604012493252939129637897273395013904327557991011399975624060567063196000402351618441744140887352842487986608573998116950023690303977824419224613722816199776889807541837940585103364393423125910333825077398195424079439553609984022497113737707053402711093130240, 16641724196935717006652764028646618230910936592927913773874485906834913850938012900397030760322964749211021569566581922739094098943129339830351426838813973059079608472885770333021184997998615750176195543174853926245683007249077510158675777409661196257290671676754690778624, 835575535955761538159449190602104855383244514775412818263766636607483297595330185823461460623658611410368856964311206833145755215621019418926274197353679183035742419158364335496267618322217250511261954921414370178785189288040284385393343078851611409214325391079336, 62100108231580206623303203200735865596654398765868845437971532046984912540468044834197156678423751813522001765898351453835108867639549940323953719672495347098319009620524514762358170694163673641839363671550467418817323516782251498905066878639057420151659140614795884194217, 0, 10557067262827976558664820213607939271497733658870943762295145720806111412832529059003162353467772963003334016014927343268910155438040601677971503845492104947194617033939485018443440212576578585920867854266585932329878332143749543724067039942456120596943645633221182354847, 270708693983706902679000743699282900329499521514555266198076192297667289333743325560534051317013044518891615968925647450999042224449111389963441059420424715696526954590019318691457268851101448115178980492012138813046127280863652918551029489495966795332562533871528, 983975863696084766017594244389056590499764088447119484550940569913706335223647930657629504503828939100483213188931908027310471914682538723335498925301837886771220887291411406023561259667193440585318495107767730895311959576919029451751574681111862906976568677111280934664, 971132174443883564280173109312784192928764507218956103867766972948489341610213380751485606983402074463466902670847647081630815140135787809380562746539884527567331251054387229418229958880614635858544422262398479953616116364093261729337536996572633923347144151351280934664, 620188075676221378091538539701227094942495187175766658008101443219504834842502139950526497822834122470662222696167456439835712268565560556621959275964209521242417305830989147615136034585781689187583468743116544705805907476352523610089690761509777060158994422159176526136, 4855153027086231217967489085977522797935270752002819451837710922489076982544216373716817082559507131589704739170228155184554056702399388732939045758708631969210621537079721312121023593945900763402827791504151069781339045943617941257005671381765777926744, 17647580303404678073267735319869635679498929463245105319227220547909932234185295440141442427540436126259765696846667030641700899470408857992371423723544969305884155077480898251089413233565147848617466924917904914098899744612345560628823316422157271918560577272, 17417229086637357263183036749780214088133399479552487186816407950448923752601111199365472601525014634539424303685148903967624606544875547110219452191628900189626807774349029154589780362620139200808737929542215418073346734867674619372512148751766870933846674271, 11123056237983053513368955252106115691021073093462784564835786990754387231445740389048192165393374148607052457372107433769732507058022879070932361136948498404581642016154207302275138572915852662247539096785529244338947358283886911032497835259536277887262764129, 270736230697519938398644285102368794072424011722654452420382816395438313773635452935388862865083058071017576617927486961106948528002347378409725503366315306763502386465024509055079167497882622314341757324468678411582003098613576851374397377528101895426617819968527, 984075954540448646835985082811270643527639736580889079439208168377934008524823151434791713197477936064964192919633547762937299256294472107876274836477791556941145653095061314648961578738870562045423469175278770540130052142021341431166951911776561070176568677111280934664, 971230958817479786949352319719098719371147094824227394024796968715666328924947448477568678309797114958078571609422669972708831178009245396442470884660758576345073422704409532234969042158478830634993270468784413236209161296554932305566194312605727600012044057295994837665, 620251161723805586138353851637159040035200712393124060992842681203572068755695593526802976299088964657097843037006986458401052489176211087021664195671077361998088072785861713312615149853281004692577388401809146729577704753150812213592964524929820016958994422159176526136, 171747869795518253738048943744832746039313983635440579526586223857976478085498869609292815368282746457185889180326159110169469702813781818701294287795861268556182353146639929788708133201554903860153482439462502342387012007177991067784228240858069753312153017484273, 624271633219800034027669439245711873326173604298520467931275399412637615160868645138497279677541928633050697156688856916944481333649937577212221353678515291559659972403164328009136757236034476894088096092833559554399642882355117432542750511314603298165826776849448511736, 616123109295725716549026059678866552761240627231054225192214438946463353007884240661488381741063317458391536547924060598388684867571585701685856804540914860396231085497029143602365409859282728996543112605418356072255353858241258402405931811840423406436961382609448511736, 1341796919812259080770666964477081932897273197125180655627404905849628382238035065403743646778844415385870931558559693090088581514626887206651249446399424044084278443929233574756905938337379324446422831740562602631604486535100094055286096999, 393470853493842858744432833357896269426165265426965702715545434532884512250700052390142960118557892964719690996456422142461888073306639423672293027740963276556277253982360220607600230659464633735829323384199471550453647938367787234087297360631030685259992687054412107464⟩
private def h54Chk_p495_13 : Vec52 := ⟨76555139933524000312529567143773618340049223894027008567608342311838983929778520325210145165910618443771523466546016757433193585783226687822659857952558945152370664191478233721438558353592259682903798060102695944329350353302527114154704276487736950642699472677282849682730771902847175768772604433825, 39408251856433025527651099926360870857201365216274613409274836820189202253179316625546444630147025455432357542494180618654585086760219913718119675805651520807713827367098381771700121840960540900219942144261620831313615959239626425637093297340066971899472300988265852970070581842674994225411706416094, 13229199530413777072260309581203311026123861923232460847071514302877821583656980423911302833531311147996145461578680935951164793186218009241526938424301590387141518067323530392698526388971681877999782029904672081913351801742018611563191067275132699137664486468300564231835982900200747719000539182550, 0, 6809983138711391158007000978472974844899329372143986183895236994735220288291026991873598959120887757130288944639391773988597326099317396177322842829142961190970883523137898405980930725242233363130265370342647264864075195375309107501798761043901595963829710820719634012859476445920307296259925067947, 6797239343870257467700752348041263054317765194626741234549247735059610590839532207210590294505180060932248046118217133232127466284433216513562955986564734682212101990881644756512127418523534549429217781784602386998760747027686114556723765694811908214014987751891415248500592098204711514947584, 10512279321972991154450921715848856076056850352679758504861548442056688213918542970487287943171545235375536883952424577763786157332342149572892957272201349219107584377893433849859917650798517901912367629403613974560190561649137060677031094204580990993979764933846126643841209825255037064126367232, 5433938579732223788703140571871294765210592365523065947799072604811731313262668820725616428445312399576259135514412127262890114868401940590506186586303028565576117672801103239011432565593645022892405558896449508597180141295222530026639061910065669969663480410223911468190649508754371449836435968, 6797930633842497309442018064756815879049802579120897605280659919361844431880426281515359406841500818109298229979266800110441574390850358994324446800752553993962851228583305920840640235603219504735361383381731963376042845244457052443315857287069993473681017699858339602379896855423936377243568, 10513348437375986900025582139441748521921087664879815785343109559678993977827421250436775483661439319710004833932524828254160218076645451930935451942890513842187340125430960772195372119297771788098180250516295037766706402315374540620530715246296993978219025895262239274912985995705523040027602881, 5434491219864452983530066629898585931158779663155806153078458068121696024719831896728282612879385198062092849439943481358098117714914458764842134350662992034343645897080536448523739803259537342410653363459858685533732505713428666075881253621947643433196366351885860772161370117874705501860323519, 4312426576814881789216135859701338874211606528501081286571510773908240760513344774944937164237636018010021803649985598586079836664731411752603665404512056677912519979705121263537469997916586771263920197858175807184469671161453881910590794706780535431855706464436425672571127972449602652158032, 6669388914759842808737608425741927840892530320690974298300589522750871500347837689904155740385265120916295922321833199136759191689204638494405190819251802118445337436853709244094408914285804576133073497610491946864639167746032567399958088146491081863211817990918681829299652373094233603663353919, 0, 3447496838425908290804622680253148455230759700411664134150883058238404382142429070522821002691571709957765399110181731261819046314819910165099673921711452173358103335517488423567551849182178842010390784910622294933980503415736590738754396388666713404032873257267455467629698233050778830136399681, 20686412916643952757924439098647079498976715336647441109528843230520594556422288462903166866603140639731462247263109219801437693475545116222646516083090259364003327060821478671809192615668034019534199812328990238193266048951162325578589306084254389035817315906440418216772290282059170721045598272, 13375565320077317790940304286336916497112512695399703105808964748935452238252011534797697890008194693008627704740240243957867734921422172516458577629128459524245416541897832300557371001852796928490954257537951096011174923576922656589853202462626942608974064181225958380349582703398390947869657, 10693084284699317355967323367715437730157803866247511831626029224984919625727011731452690037403546850167998026286265374262533019073452190883341764238538922696280241966498325074438013422526960642095512642880712329650266476268403112053497322050086195482422221480307241319939494865113593408791309383, 303432759144944842720864396543128522100655144603799148867682337281414812266452427980174703641477748648514200524561204659041887690356461142052909387499208703985517104282305124414090611859785984377959797791182779047101288244876766370717830363435177219553458645471595663487215736800, 186961976308102265557428660964977309090654338779327646034213062376305500973912198370319663506450620915372857867607738297129303476083318105439439151755202946028246965093876683122550094210869247388875014653287116369108573845948219563234884067425956747101975656325167406445896056, 156819099647801443354945182294098997152377119944610527714277754954642051094641232644312721808701712732198747849424192206602611175434016458798981822719820593337755041173374246219390565042622558266968701062063340310289005104919019378320522981990070538911412987820376903833244429944, 3532258010216615447363773138463453743939284018509839443891110867345803789081135484436149316470577440894727782618433776746149163409679575725764194104264178792391776435585164566554135432540972743378066035944527723725099590879803877547561352358241581335551364691408792997228085695419920883348314080, 2283911899746312522456599970993188221233146836188784813933188819264541987217618004803045355541477025598718926059669537441550184117409961968450675769300756023994066683796658829887503562857684362757254016873515297107815105124563556007587982007108977023811456285650212738340858421702635657951407, 0, 1825871539973003529595466295167781890223708567920566433197716544793295900508030116601353258633404830246376934200072899615844918850115481820771355620764730459336988648188022742945051023112419787007952452843292416104006514064586105825651878505803270456822704995822537789611332195973287662464784193, 131637427935509433945351348715127318308419729635578949564505130695168935322946917394917025924753637949510734001564413421123611031379284114953559105813450340037602303926668049107679190829666180461607076921636883399257588457189312291526532662396697637830613712061678754942717219003671336, 7763700400819085255690944274135511246546337739377217580691109361122657478564354632950616375939317744249357653156556736731512462453803986767657419466023655110544450395210824581132609185881076674985597863231406940450039153110344901441717468459736189935138138595012047101598198747907791762797958217, 3996248589014638972767455259299628219933553502678087680008277625571028631620156209229475356413903619261290248850278174847938201861519306463000546834969602783743469884876706388735950467336943268609304008139637514221558542299735856975654546754438793622399186329410509708315896135470747463348576447, 131650827031543502031369517254529148304853967587940966625180504839234815426438322964025805484402123575591236614043382762545085642405118957102532284630733474127401172041690857416882464697613728893496042238848262042412386641579768286408335829736763796570332213968722915236296832444398080, 7764490571225093467707078199398749336699572157733356237794162465297305968974973678136941148664232835856703341648142948240616978581944214301532492513841599647555751121933814883888046687078856828662929914931906134839169853819875033325923754931151703627874393191832967922895182312406506948593699840, 3996655317420973738090504623512535510207476303489442941655229526843685343316296688310297110393816165394478204424882747973170822936967207845050228493722992319635759040219096635895261323625534385568443964932438591201803428237152592210624254984241076305358828503736674764424535526350413411324688896, 83515783173698191538637788909133983560301819143505078731658739404186055402946808466318897507039783973678392468168017816153154717021757742370869301704665860578644199455872437101422154577543940270335568749043961871178351202809828684515547423005434991069994903074138067909335892575720664, 4925586333021134520734767553585652930270976849632128981701365285414256807488676568524558233237127545263293461866786914980873280202505014827624616410456043866032967699019016730226743089939322605095682433303260144028003599548513380337600952707226380788126620334220157642668187754392865840833657783, 0, 2535371848116035032048726271735343407366499807202115254397527001316656699260841357645159554056930164366742909906900167410251792058285778963264185449158176476112799302505607341104224913889802756490182726760369407376852818565383030856153172018109118760131968125729883215225461225139183117293573953, 27057336670487749601015434711433189184421381790491248055182398340964446990894410128941690106747967619618680959826599436076809963186558788194622902364638990260784131322660809959465524163924736235447504090072543524827182033485477304058158845968648021296585057099595799614202603042528472, 98348397415198382658419329077153271980322894255871181261318894255256814835230811685888782467968002947696454910908518968520006266356397877804373074427826078927471323676806722733150740416603909570809218098625853110895408475216117838018612263815679492116807727048016217776822152592271452265336, 152103085191115000527799990010381287708005495299585939714431652250398555681169320742906400787040610725137712026616181938528740759159783566917184529492343518370850247336895063386128804688984927994797292357647029965562719068332653906051867600999038658077206760232700333790343284595674573040794376, 78624126431225128863506027547345639302463507380934103213980353564974218649069779911134016763153356606553503496145790842796507133416684911862697180528647943400515842656591955038767927545634226151698577265008290182417944568069502805911482609729518836151265916240309137884690451623476239772284024, 485272593603944170823872683884851441499367578007616427452973235017024530807283588543975438424551215782040108338319063427454755429998362943667026627507483564869561572441012722968495940561993581906233044726807256052638131801723071616044469618360642559080639706420386559273256, 1763875827783453909527853789755554534855903417323058318911543013508596841400032863809608053637536135428464342465487449344486720924939524215358967487862676254428084143054802724829758184305311106106801422495423661443045044519230285194582482076664646113947689403465050798838303022728, 2727964688303273597216313051005885136680672782726140278620517428983659172930903993206986342799567273436227642908041571775670289155900993750504964006178359484619448525805776502843244238006574965096586457649800477776344513459250639485745344458587157373036956578950570450485975901235649, 1410121565144973222695673161200917183201002477573827098620712794573043708188727854269357935399635451468305304992330529022390494086064060291405978520376806008347455982680066121790186814286305313304303556441110846171625199415456581135351122858070091787040416246586209120334052023887551, 27060088965308702123987158989325367699939962735184340561367294371131807166382999898993261112317302758671458826354421417227394949238633520353842952369675096178664258667838584812191049697910392156550094892317108989373461113224327890020598882356762154219875782504172524950765853606381473, 98358401496093360904016379807893237002900911784850495300717951049890062643987435953936615163203008559425921956593663414466108931034442349972685792028138277763570834934466819197023304069887609619836801001047613108226460637118672680079006862745469661734410816889059679613622152592271452265336, 152118557243620378027322968549093987848551201797659926117984474441348486025897381505065118004752827301264372858555578100095303747292651029970674961508876990246004419204386281125620040452285457899231539788136026982705658712881088646646997517706858241880226530381217222719513759259111322476941375, 78632124142848169720134823813302064116320556353131692075721898022605469906226904381321373608514954928968855385322964691432316562825360337327349399113240754915007442196712427865772997840980854899192930936724643921481133633241752065121122013013317440742283429179791774265157651623476239772284024, 17166201303369008133726752960164590119921198609355277514112515549333937090337023069317941916236702970886387047744345629979976566508394400577514440245715070709020345995541576636195510849637886028787776212042586125121111262330827884005979646340637650327016972128400704029584448196165727, 62395955982411105178803490052057526106268365984394944585991176337840724458131030307586506271876003542340648180103861842482288359112337106315209560008397841856717877118822401335192294834913317697501564712953397337215722836118567328479211596474373471991375579925054625458821884543840138288264, 96499970083977133770954454957611267560045519987873794725965857638777795928093693022209934242033515475832919786590987955500666356641891450916739325885677558091438708827277711295969652192931751113304934189423720008225151043234333859983820820775987770189673256268593359213971774372806047371263224, 134112615551862763414310905418525096452002259982116067515403079019999611109743686360786279987093458581261704348043410856553431926608778752398024711303199093109885717794229836815197180548873045184415838102879969703609496338986084242884408122325336563250563853001, 49882129865800141436208677890376213074508420535732632988065309187402655781431005207048019881832647602082607971318812965132645232419953028813326668064811483997334318585862595261305769983928521476474982086274616069632422212048144717927862350391568893359847605467131358141548392446167683979498376⟩
private theorem h54Chk_p495_init : h54InitVec = h54Chk_p495_0 := by decide
private theorem h54Step_p495_0 : runH54Schedule 99 101 h54Chk_p495_0 h54Seg0 = h54Chk_p495_1 := by decide
private theorem h54Step_p495_1 : runH54Schedule 99 101 h54Chk_p495_1 h54Seg1 = h54Chk_p495_2 := by decide
private theorem h54Step_p495_2 : runH54Schedule 99 101 h54Chk_p495_2 h54Seg2 = h54Chk_p495_3 := by decide
private theorem h54Step_p495_3 : runH54Schedule 99 101 h54Chk_p495_3 h54Seg3 = h54Chk_p495_4 := by decide
private theorem h54Step_p495_4 : runH54Schedule 99 101 h54Chk_p495_4 h54Seg4 = h54Chk_p495_5 := by decide
private theorem h54Step_p495_5 : runH54Schedule 99 101 h54Chk_p495_5 h54Seg5 = h54Chk_p495_6 := by decide
private theorem h54Step_p495_6 : runH54Schedule 99 101 h54Chk_p495_6 h54Seg6 = h54Chk_p495_7 := by decide
private theorem h54Step_p495_7 : runH54Schedule 99 101 h54Chk_p495_7 h54Seg7 = h54Chk_p495_8 := by decide
private theorem h54Step_p495_8 : runH54Schedule 99 101 h54Chk_p495_8 h54Seg8 = h54Chk_p495_9 := by decide
private theorem h54Step_p495_9 : runH54Schedule 99 101 h54Chk_p495_9 h54Seg9 = h54Chk_p495_10 := by decide
private theorem h54Step_p495_10 : runH54Schedule 99 101 h54Chk_p495_10 h54Seg10 = h54Chk_p495_11 := by decide
private theorem h54Step_p495_11 : runH54Schedule 99 101 h54Chk_p495_11 h54Seg11 = h54Chk_p495_12 := by decide
private theorem h54Step_p495_12 : runH54Schedule 99 101 h54Chk_p495_12 h54Seg12 = h54Chk_p495_13 := by decide
private theorem h54Run_eq_p495 : runH54 99 101 = h54Chk_p495_13 := by
  unfold runH54 h54EdgeSchedule
  rw [h54Chk_p495_init]
  simp only [runH54Schedule_append, h54Step_p495_0, h54Step_p495_1, h54Step_p495_2, h54Step_p495_3, h54Step_p495_4, h54Step_p495_5, h54Step_p495_6, h54Step_p495_7, h54Step_p495_8, h54Step_p495_9, h54Step_p495_10, h54Step_p495_11, h54Step_p495_12]

private def h54Chk_p545_0 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
private def h54Chk_p545_1 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57044618047313016932382, 0, 15973471943981814200211, 0, 0, 0, 5134779548965139007207, 0, 0, 1277773888989804802596, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6278406321401304061608, 0, 739908487868744652003, 2636263148710353828393, 0, 0, 0, 0, 4783894294320631842807, 0, 1383438942605968870804, 2636263148710353828393, 2636263148710353828393, 0, 470640335181148183597, 66922050613727781199, 1337356692627638180407⟩
private def h54Chk_p545_2 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8161720921426865145877213606076283232796072647, 0, 942682898740265330524322986239158223360221080, 0, 0, 0, 942682898740265330524322986239158223360221080, 0, 0, 105461361554927288806158298915545774091440457, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54448903617818323194079457851534163497183936, 0, 53344057426238330020068691648049611115061537, 26215614695478424057257299222171676979088863, 0, 0, 0, 0, 53344057426238330020068691648049611115061537, 0, 54448903617818323194079457851534163497183936, 26215614695478424057257299222171676979088863, 26215614695478424057257299222171676979088863, 0, 26215614695478424057257299222171676979088863, 4478560858346342896238865315447617877601, 12759060106791555267760387776684841633320737⟩
private def h54Chk_p545_3 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 464995175243171830942549132823571250774330183917436741893570345320636, 0, 488981041747313131767341083059712863195163247621712720285455549348764, 0, 0, 0, 54921863016642473734341034832818591339043736271399714993998767274187, 0, 0, 57682748174503149943757515503761659130024002022582564142408491490013, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 631712746701128055343505223470137452455754026035991151388834252288, 0, 630769090777717162647096320126951866212589963859483813227677346489, 1617474956086621442335516419810184842387036081692261516737750007623, 0, 0, 0, 0, 630769090777717162647096320126951866212589963859483813227677346489, 0, 631712746701128055343505223470137452455754026035991151388834252288, 1617474956086621442335516419810184842387036081692261516737750007623, 307094615014334111887132746459875099106838149119841417721560976711, 0, 307094615014334111887132746459875099106838149119841417721560976711, 358998658591666333783238476482987305160223492661838843094201, 786892642211153475918398577162860558127088565229610224576358305977⟩
private def h54Chk_p545_4 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38628837182705712201015927394997274835788924457859176623925253150726813652720439157408098849, 0, 59151928744204103738213028390137717013560327956715551141779446353743640585579287789416631751, 0, 0, 0, 4564294260257619306924997398006877682548226977687233499554887334628160501435396424473468568, 0, 0, 6989186140283633962450708912446802069761274638624197965055658813136571857962101711521487232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60653950358685950145971685431658325216292593298558039651254893492821257410797085440512, 0, 97831557204389040054038816655065733410081411340753811750198405468409849249062975714974471, 150179729301474479387857096527305687656586597635594536575873265103990069210010232932858617, 0, 0, 0, 0, 60563345159039213258490022278180058602229403332169754611414067461768545612767711131911, 0, 97859440960600244937763438107988415504621050819650706873720700188072901960861005089283072, 150221926092487835159210245250167232176604569067805000331783608169078069210010232932858617, 29485714245547188606876041579285434990197449458836228003285290677334723112778492464889, 0, 47601265478404118805954608724475675931417320475714960934930387997678978753818382402606329, 34469285178688467206641490968710303578305467841110171774186547288201970625691399, 73071828067342515519813894190395038874415996749926721354871854811765062104673774193003783⟩
private def h54Chk_p545_5 : Vec52 := ⟨7221794122837284065485325718501000243949678983183243866025140833348007516693208967971265306291911214460536933296529, 645205298013889789695430558301044667086807128695258616153272498221870703923720770125466818765387401068067184904214, 853306336090137770799445547889139376316705355312155038985881214913063708317826368385662238266669537182527262155374, 0, 76235602845991406320328457506150471126225912759248633075307156518672487481000508228439434228013389244953829841519, 83911036949095417188862610038744507933098439079856046325122151754958110718926964091933651840265365555611648, 44878372693161223677627201700505832224358397036068327071028229934146829861932241400322761231208255398145536, 28546195526872678671951979432777161607872466060506616224928329845956643980821038647701657535010363397681664, 83785690187501532804973700789885594124175818266531698018175879742346056460894668005866794437917769360626444, 44811333136897560870086788300522318363252144916986411159472797670967913457346325691360643029623850923367733, 28503553065341783574230302246631513145513259593803360735511361818638220884008768123287136433621874513463867, 40791685337841555783594691552800140084649487728644763077707625021931883917012654776971393329364209947200756, 21816730241152723370525081780073709859488338414312045189072710024505183561149718915996032971775952001022667, 0, 13877166435579884681889383973834394021032253139124546527452963629247267547717655383527092387637593648225733, 918036104972925894768434157935829071542838239632378643442109372436616374177725290679664369228611538302440615853988, 807382339723544208991890782958446626153486207306912081835066668308809230735049890460371612240922961662514469129165, 420341763089186737005410778369119710101027718850981136315957916819956778604504393383779677882277996580019939324035, 0, 0, 0, 108472454203524588554155433959981917051514149369672896800497994513482513630964334795660584359184156220689245416040, 95397896927119220644177143198740289439701193128460799082448437848768780082323912280752550678178204282758891237951, 0, 49666340264537565045092996092531988480986009359972670559662207745687952159755883419405085980386344247134290318049, 0, 18318009676725573412070571113983458185302144148785298322988058185167769102597592670312752145737747392202640245313, 1636506606842803417939951392821844949397305997182902886531822543274426800494040825260195905830475958135899283003, 0, 18323184586018231285778324747151911635067536534296275250569513842707141144932797752873859481913351324203310008320, 1636969009721245254347560071274131846612010487566258935492421541705463752366274838154375027551577346624783500800, 0, 8912863818572024948575023028909802149583634567266895941345698212579869593410954741061406887948838130872408202687, 0, 796263412545044180379637150977797618863893153271239148968163153448615208847955450091021201995629332758793836997, 4059086735826513464556842811384042690891050229427371107344984786358988368848486637133947003021457266533888, 2048207179202010257811241203265949604302224880260424089136844412941937760641999399327734339130625429968577840884, 2328764888669934534296156119196412028503654199376440957380964462439590552741341476693998038500282319922393840884, 1066314658483236432192069145755368893683325453869559863683328788580761137142661867847789581914029561922086869916, 0, 47686151439988367837108703477961265898434077338466285084175366370785398660600883542597652403805014796, 25504116674479915572567100049465844623927984777998452917805837734916718158366890681798415595525222197, 16222635929952523466776674943628498337803135571980302970341105589067268896426292678898611511115782203, 4053023250069887628091666327169144012648852759019675948442983469459301761091832662168457735927510834741289, 2048785325885799654458020718835639644759389259442266281653269645211813925890790723712683894330625429968577840884, 2329422482743965383773129944180539403821601173270711615124655030003437863912805823124333656789549413868825633483, 1066615694263229769720867824114389479725000969652136864750420644377234745343921903894025946714029561922086869916, 1973244461122423214296211127721423717972661078988149963527759884147879736883917366704491726894466381821911, 996581497995564820293128211571799083665443623382398018032011235504702613446063654548532870067222330921743311116, 1133090515197680266647664385344084868134897682655525353788015445282485654640326957507292399582391138043127311116, 2306755247347206449058271410264935060462309183859291901354895226829683618613936910732906053568207401, 518829098022668949548381530846916559943934774348353419326860061187444468308296481516609722577192222788841258084⟩
private def h54Chk_p545_6 : Vec52 := ⟨363466727775556051426807265677856733515012552272296580900984404694974276937990239524580837330445016106951726254905174535220699427146003819, 552227956114737048736534977054640587912826999261483853389262953180426296728036334284788832920825179280002011698899096494930629607236694781, 42946177198462650073837323574218773742119432144315066571860814682202239705346145321314120136230429084406290282911409729043804295340218038, 0, 65249657979498831341482811804386297171615756737049128683021808067550884848960399505434898652797319741783818047908995049026622466045235362, 3235304504737080921727016934015247845565019076976189596641380894534162786339057179140915388684935187201978666220516190545435017216, 27859936206360475583948751828805908199626512480950839465405071527661525842844557459802421723780598786173468171773746668694473216, 5050772144358915913311175884320977241053646175905838904448247165202829551376022713569339618056848233219128182450123853505551840768, 3230471589340207485224718257270207473365730544406826593663824575833627934605136545970996512356098444588604623964797039746953919648, 27818318882720463760956060725310431913358971267536142699107864801903230049645555078826366722003113491384789313313358960844897023, 5043227273566435327778954035903505581411816525328729457336192805722950148007595825936160421193192329875696767033139004752767776929, 1572779078029961456844423681280584809316839717271367884441743471047359833328741017040549511691456877076979147398773203777754022752, 13543555086223338294615612232703254808955207354358241411459947233390034234814831703320871859796835486818515007149509728541445377, 0, 2455332641769304171842971554653300363156587161625261152710006252492343278429036699618491043885592880643645191016108420352889618271, 448093574615915305481938966737642317781285075280830348476936122528153107211969179608112692762155835154656443897407597807893972145677624, 42488103643174815021783830917407600354417579115159344169941242119792586062448315971606393422617779715587958846089811730147070802111046519, 66675720842588609601962471368719460971391421063804126501156273184751737604022557000920494494325512884446335640042605457569120481977303057, 0, 0, 0, 52945417705986648235205917473452774364396172579460090655455994264784365275890575769213280838672384841210867094368871236756904062415920, 5020268811792196918073079814422217532062500254412309908413421679652508500397935298604254820762281144812482305736777624635620893374403369, 0, 7878206225126729399102803486846796389201335320227238121227386213779859286299940585700544780855781895692501990880718148004983344432156711, 0, 921939495525618189609537089869013354323151445732875659954027547639176257553191449805368518553405141077191749597466817387710606335262111, 1400735258864622475860699712875580382041461263931668136709959673003906585636172892651158950109720401580029335163298042409700884643414689, 0, 922199930893332791676989402957239266981699650732503353769386726122130493977993118692329771841727344459229088932795931567249112665935872, 1401130947990412517636585763487660897424005812229752088600701132920613284493933507766091509892403052895958198958745459394549637427478528, 0, 448581546015104810484491183293040395824029250142364027912389564205295175278938482068266719083624123351140165232232481932111357368238689, 0, 681545796805086182821225871024032312597723377767121213468279412490679800466057363021856124066929467198763547862025385978460338689244511, 389733540540543121377942105241710069717596554557381062883402398504420052714094782405331087608695049443758139185814621046118912, 107782685200554616793083946711996781776220816247611353669731483242920142295493289874492249780776496414107654678924784264622415005788512, 1136692719887322261003612801385462980329076833475888650164405354900488941828082302869347504567681912795184670993824402913070636257944, 169141113293570171236780015995964723522270401552498293333406422820896406147513554027671486427179989152207739388519522616871750253951432, 0, 1838604624335204032628256209359042304592676361151383329238633095169009210649008761385716740549081692274544280849201518902432, 15832638772547579529096774234647147812218055220060617339032436741223481677883466050897814797104546437941539612292150423807, 2870324263909248478707967232425640105488248934887240500161935275979562355240882516465425913320775532910983015151247215936161, 389151354466249797219873672705593587444836859572453299905791476555142051716636997612898545304642706197310464109856873812617111, 107813114284684248510734829473404169438124004809304333862950736499351049800403162652699162647150560408514201215679984264622415005788512, 1137013661192026330233783733003570556146303050217274315921329090172920483137933151676698026591412815679661739495899478870817869759745, 169188865138231990338135801138707942106285237210055179542656705302611800594513124580499344417817123201917781390029922616871750253951432, 189461226190985997367309634595904760400903860337581779721607829204052874010978270343775370253086784944760635767514424956739689, 52443050491659204693941164976712708754405390097828401783739868545534135650808909580414188905576583077738703594181761479447341356093088, 553072457021820691369689289573548945091380356231885971730504624566468038204184633742574676120436575377010376376033144617101417194856, 221483291247296822734205532048434583937545765842656837866415210521901158390888712088368881934242089924924042252766498199, 82297782165050076335838017529536104328130585562847251031005061231490276937046188577799087209506806491883791823975702921010254300237368⟩
private def h54Chk_p545_7 : Vec52 := ⟨76264206372426140890411838452376846945467540497835744024204374476507095756131094582189041328005587266166656696857925340033182389993863932984083032074960405159524, 23286181133832462886575158241957068322322958703248816357446199050850954172002321551793387983367274834017562549233789443234796336231680299907990547483462527478023, 9035634682481733302405678611813031922342479889232455420247774184850991809223374633306066166066811439203085364934117334431051011816471893101574626184367049003165, 0, 2756295743999140445303747998021641019597714811141053027482555141401910123699815193231609859412507466293315934661906810316832928982218474801777844818371873634744, 11671244039838590261952794531263362576050539968543781332522757413634757239819073891601047408307210036627180582270699891815826465046163830533379476008797583360, 2233235193822020173722666402317716159272309110972084908708718142044714707166548588379131441893970899914804882329155946132097066820824906560326498816, 2321260220738968941630975792740468634085501120956594087518073886200102326955598812189781519167954456984251092328445679605928613229192036163567567113140400640, 11674537907918502022333116621751459280992323482222452367857246015720003076617885172931125312219841108763917747521541167664214513791641218372126655609824205758, 2229899174990636888669515682200506421796718888516229505824010163189347129695823399162735491329557427917329843623743330940022313055944976873735398823, 2321915198133815596473299673539329030788905440773148179347815055130639084991294328423410826324307800082098825434547891364290231919787042806268767839901369306, 5678793484261732507270234026885474055497312707178231684159731220923301298237795409450748730455795784466614404111044620387406716522434941348274197248718898242, 1085642969315772461929090979834766987074761915028160696848986297039416543333385611222232153922301869689502294026646880395812412665706732829830783577, 0, 1129438901333600892193964592884618787983786040655772629484835794586928943704335879834679655129561663861663503176750677458748165619709861530722115478893126694, 3011076458555259402210177539654246410051273817810671425184584665390636485118107428551383887010740384971160224607772325879660319668631030852556487570206350290252, 914964963577764615036503589911235826568597830042149275358261182153389359135574186431176225499099768240135761017300388980647544330436006506301810221240683166015, 1749558790492814185291342292285732570898499957072739540622684336559041312819115002697274982444215810781317317420149129548733536452376470738644819034667316817459, 6381381738610911243242140678395966362341859603798324297935909114989799486104208214368689308148399052427795750404334496318982771342556420695386, 0, 1269134496792280032789475165901268011108913477569862229482858527816670578424250641798047844775851206906061208729965271243035120070313408900007, 355780014454745890893605562807469903565529820249958664522290655196130529781258491496982930892880732211501581569313133416343025617464969875636427695837640535386, 108109557346398440961772601690914105236324516994813008209775999005323636597849248180525496155445696544574829033779193787909118858407847106218677925871544840449, 0, 206722721399160171050503929160707574363119637917256557312975850938486787394740796948168938513233282693966880327241909058983533676023609473244130954462652715558, 64000955228237919168206528603331538984124458970868221166621870309053775345804852904137998431161835492127064863559575303813241726378459979236877057393018540414, 19455219612785616682841038403218431488401158830233697429352969163727014793388258168593641299661344841477648920427082519980327889412571593950461519978390031335, 37191032028502855882067076253225447785761267953421307372974731727425477872585535816958995774600648324966696541259322821910597549770798950867312283922900122586, 64019034637450356299642587603760655481133090748872887097443443142296476913253643247183732476828402894571746235237216451849380813631361934226587689936118945280, 19460715450626132539070693734492293202264263045414141307247740304781268688967434597840330814191000712050966219877103203411108218463949027286883637520854104064, 37201537994903041917055461963248184179248207876087745513600321583163703649202993887114290519291243109779279797374133007618443850000727105824611083196139153920, 31140489787315787680222662595108926156191269309957608436827383899534727635583361927950330330387580470062258977215054914770785108198218027802501446040532051586, 9466187895167305652584093980149235109378257172798837897553379071297186570802858234040357573391453863636663477236388858177396942955857277537343895182939018265, 0, 18095776054165614465634842415979948253290575877238162862362710401474591829624698173136715821478370799467863274752763691742151338941850514354801529291096165414, 7637864491922452963232309649794127236088039995271186790910087687530246750992964060043733548476805874905631283542948368051564382542214085280107618023621580418, 2321058008414463355574458529924605678623382991828253225102877863054184979924847789790885697860175572059698859156101904502951050137397704515720759230273113536, 91116582888445330112488458335276862299274018842123285808938926095720243089623281465695524704138555874868856865650469539974948293237246896268589867888344, 4438141126959850806862932989154441783469873929304793444523392589995066943458830128007269618201654955812218570970473572284687822060602050127876822717048399783, 129851622488835168562506821608371731767971196192868357655764825830177655525465089633798031925749200386283149549160057894047984210289367456899595134, 39462418237133096650204879182484973078601896139993486240748595324674213428223999450731484264107243085699322355878313814328757228457812144127027264, 1269134496792280032789475165901268011108913477569862229482858527816670578424250641798047844775851206906061208729965271243035120070313408900007, 75453640462562742320988672275209883048504972074591485518288428173649357357189207613829100700011691571955209864116558592063985842701200726760968666, 7640020808624241078593329762099092619341996432518161444659977891087570391195172171907523161338322895023885999155688857946757419898270875854609910258233142017, 2321713287914579338382412118823888236523952316334715797163993735378315565718096515835319797035378644670249715966056724173028970966699157315720759230273113536, 91142309344224243618698513599907442829208922084637211627058591439471060587643818526772010118194266235985523953655200784928971815736272393976355256326745, 4439394099935441229505718412100596607184103545617822347260334377970021848519056706832266391642563099016646711454690599266030163912029992527876822717048399783, 3716301115954985422783807646384052298044203858084126258076048574921347218173965548035764204760308508653758945632781544946281712422973554638097619277289110783, 1129340599844275586604286163715450583816752013320179525495498474106379152214878361834821424793597781883687997313931443686142483756921840155570867201316006464, 44333944866419388291409291168692171267053776525388522953901689434755492258812447044412074321682274243325279231238352179290444224017888172316006014044456, 17753963153155828656955348295253486215368129857279136438867402310272724864081974977443016138290903541398869601943295292974502292234611561599, 2159434595929328923268875780784556745735484640328680307458229827715560238119964821240391703634885524411101441112652568344719474504592440455394603174921187417⟩
private def h54Chk_p545_8 : Vec52 := ⟨9580395211612843026835965121404167735618705350427142516964125694394230501448718723213239546026275321220805258829240741221812230388598452357302632049653851824737968759061934836383840303, 1129025402971448838560301058869441030112886759182281065150106346469921483700191330748452975003859080712639568218934261175493003136392797309530395247247439447281434691613329345410537920, 1137069485354973708271275899275024263159461936698034305595084920099081022779705458731285290569998366921413439591320002123651165465275675548645031403183488363385300595476099706984155616, 0, 133959377928874273947837288393067863468817060461953148289057867946379592243463179444484617048147465607319627464975363326667197113434534315099995596524254559506456968986984536520938545, 2421431390725654514543891581918304048377327323419933718071852119458748384017579585356724091552609643442565491352175639249913800649248872354016899013544271138775097182818896593695744, 149452678673315405566784120835854891765145243419191775983020207986657557373315593233226542611750310891007922695662389247734668516746084414916408760234973959347780560384, 265619214758597672408588836533182483147539359516476377557067937184548309757234271974518882965291057168407192801912661135222506477617492436291858227201993902636949257147079057204736, 2422114869469603632857919350645573117227212528583600252854395015508175415255788692151377823732046389488322025583947863903867588931818688515594971111194446816736693682838934828125887, 149229425452233224359869971243029043611652735376678631267628675252291653715484297531555521233022976085973326383832556908160352527939063678969843859749741048663146128777, 265694187787547631619726883978848001547274309672188706932981915340314875447837519378867415068565534568679209520573479999848242631408113792010419115803183758854340785597918491870664, 1178178525163030181289135749724819126837676019142291391939433512595671945450986771608012275836006434601513709813376544260885842041876300365204604598896726553171852437981924892475713, 72653453740987841218304795261537974372362965232178263203983941498932716738140256329027767832488956165263328523193437837787079358232142176121735246966710093339778568823, 0, 129240438179210779391984164015168596449365429602136084079447930372927892904338445874183785080916681204318854234111202579174656960167400348432509442324678528532367130461843723399736, 34496731529919236882578459963446206343328352174366279394594669596647452326242402146290713727042990835198358540119078163748910550115749620451745492884488136308742144555209404804577184, 35275004363313846373369442376287866908030619831396284739705734727907303082692693079839973270923946762910424516570722570699771976061711678981338240565093301716597125243402463210888895, 16972318827748260347028803067484778755638590583471299295498517935792769734584778670887134252132402761823024163748171394269232899106916743817170620199809385706588398485288060719328705, 39007026626993670699195521204203475480510474671852408337779161884021196812536817625010610790480067021045744108615710849314675288560398721873671974523354127335742512, 34736641352948905825446980901996427740348828697160351244263263103206292180265821554271850001777307780530682990940758444189630248853819702717150850875709682701310905, 17860122087452619203651797768429569557858296601654950888539220996703225371426720170375681960199490278944780348803111548432178209399531770634690336841722103530085895, 4076032597165637859026279865989367999984011019886065171915529582389024281250299180762190965851403247294780564021595807797146294464246158591218059164485085721169845566285241263422512, 4167990939472719386505811912889735283560553503957179082422545992145450855019469953287137244708615190802525019581168849322092179563866320058751571827002668288061056792624294290405256, 0, 2005399378383637379699439324291756104055264396849208877233318761569599301176599577687024422914778424677921120438560457740213696470884416957121969343695790392445564784836993892991544, 733323912394251922955242440290755426494509945469872562723123309966309686427661083860960512669482789580650434136319302234956578178869949103566484436544060836133862985387490969419896, 749881335387447982537766304522435669272172187671416786957534259871237064985016056921449768733263127622554090270213115128444940095332695809935764379510463196050671731878228374975440, 360796946403531379821868163756583498771086098172106074582327774090081467305763225366749918786418745009395825847758043568126177410829872234172575986778522207204686563486166656796104, 733531066537370248316233044283371039304779893598003625318669510502498978873387481968755753237133176083718767051804942905995870584513923794308263889812762004858291259423778460916224, 750093166779740447934500635996377520191592794792253733317250872354785172934153076568831987443283914367021965790080532746903665992245921121480009608675730708261932190732587283480576, 360898866688664939875478420056782648995682090547926987734762174391513462884678915478356670970543403453576281617002838367691102089085300560101265456375999172414495035035327222130176, 356808202678480429603735927096965362245974572542818380286180548793348719961916018321734037546084672291822139506402830614811232119902882443749959288486917516508776489414650335053704, 364864430273561230020824129878019183604084512903735049311426747449211505044881641681779288830695442901533287026146061324088066625110150249334526451491879939259204930969997308070960, 0, 175550405219720686247251620354690062768791818136428861975650127267961401040787454398451814394050340121217537577749349305527521042843799136187872125595543396076431011431720239690296, 87507540673864019754099076638781682980933054667486095172667631324127188900879436129522380719337383114162830251082579645875691497910747123940946417864075906528426667986146449440648, 89482156095192891568418149414574447430496000153279300379370530376120807078616541198151559585264795245143272132177374357237912461917562520587544256128433770191323480941853232017849, 6097708571810461050614781217686957557240756780949613731554144536655505847284148404634758223741370653160814212357253814338860797068796948707678939118588123560845902594444456, 43053623684154868275349632185787936736155557489573350423024225963209389041381362761452775212795848876618277740347540982849408904325839671669116171896510956429716533059649245087751, 1487738958898881027943815749864436578580139510799605607359393777536477524852309203565712253012336759218608016545388315399500773344224158829277559825971725963712508503672, 1521313197134870960665826169695848018041748373152013334114207855598730899556726812035046695703743862812390090621758574949055789981290070932172534468424774056325725926471, 84933083029960902727774303842358513151128902750113350735181933154103744763777478602760315855449384885054898224710383638715553121415662389262714767089315365568393, 731966861527031253217135768206335776626425392233918175049542662698037798049850035988092525076226232004193345872743500568124450997641220697233601599791528450839434665928, 87532245742996161198216662596962557045604315160008367736851263018635630747606715197692646113239591720580112887158076769271995651815294158307023501781279919114020667187933232017849, 89507418636376684989409147625245845098875345386976599787601634574458878971975922196726250444856666092028335896950472535865751211010495853726439800227896551426523480941853232017849, 6099430238986209329846352624066559224178981843530530567785461985986728285116158530265500619473897344334479790757987974849328381922594679247534074179845729561644115811867255, 43065778553790007647973652785232131234053150927231268512953940388323750155998683174180659011129378431609538444694387041661569700371530469046427682460584323674516533059649245087751, 42577918396482736690837318900536253358569334304869367342934096987871413082047641180752884348143475169630485277930725182374897144188293132536020783919940698412608377084445566830151, 43538692903751444048701558188894266477292158814136580424139098146230423783390795687157099434388792858770443896990047161957553739316637788399325765942744555005481667778525566830151, 2966918502256735238873474773937239821877128071691491759287446439355144007488928260808480837610045025916671651381144824675114404990806884951704183153391534727844013026982744, 1188131620729752436647327202709794595241345992942741425004735186599067931442903128940019751113451130354297795912388986208591249897741231350393999201786782577201, 20948293847368965256498875428038604209868768733492659977388454184691181041375995036068987598078958180606181820858290732837891355020205923666445061223303617263781040375240789344249⟩
private def h54Chk_p545_9 : Vec52 := ⟨537871994141121736811066386853373013807974273088473435601852388885092320335479648562947655401898623528622184129252796200206845309133362553022542529468942723752234663028880193156893660239706993751582550447540, 566089500964870117356674298584633708318480985437894532890438165934523856780364560062164514192936817869645642096173895017786712111630171942182404791349992774070760585680740321738432779849020588180427666906660, 63853140867480913645466443168113751627140929606278560385121352527237300802133315696727502070023122172419502056439561082699071901257199341789750134010728206943107732799243713705853130499977507527616585266307, 0, 67202080504498166862517948958610205827693643557512788955653946148909986446681065968793712086241683211022272882937705374790197878105036635853782462171581986889747276580695864584929565380029995278112575248293, 142940180262722332863143471171449502526212961703266537845299651576018129547576831549464975236577833408928415131522127513786854919261578637571714903355619178058413971998512866666904030861240363617937036288, 11980033958154682245878481264302732138148104622789548049575433689257816318562475562858461761536131935195563189614801583817513093320916876225312795121589230022453544968354688707123850294784, 150017322368426864649106859161191277035602269609363743154675663666413387027859238458486437850776426882567800436307515877538652068756420669453331356309879775097018155740895006549299180285881902708282275328, 142980527328847724801484094612473964465848057719766117395169694517972650546023793795815017784048259628259009316580644260651939417461571501397099317881640419109835910556393369379884525758050842838778601927, 11962138118524545935048011064633017502338525164415768616066536917188948952382675250783473297378100339904422151909183966859562360234509601629095265382688175981641247254944880080709715906977, 150059667041328728675201752738747357854431066656715555424333000525782798047280235763986380187531734039373314756670442322044000948036038840997850293028356656940901292349997242575762632516134577688070611096, 69549379625626867216062361817823546748618056008000198195660393468241055889380399321102187835123862220459750657884524859830369191181520716353945624830607939430738979687794009817039110367270434470517321273, 5823855756354950515529096703534817309686497311691871926666041303019540563529622457553495637117588542219403851929550132792290706338524649768243561613388730584871278880707573650203892950623, 0, 72992853960000918468174937725423523714812937614461839251473572155866531958418505718685786334450426523395734173876267618997114401661788538579392582117963084002319108715720472482471183384126221352809568104, 408272404356918705200550764460700258256922856557923833274444334856224215128128667771141910552109308767025566076963929714972634829945220788018576039361035817919352431626492035315930176467726658566330172672, 408934700186991215042520191752378504016137508538766724491898726626800841371275380348144273113068012760911316619790401131263806527548251974521421908679479050780370370727605578490556353782401733324162326983, 1046995413969830803770044847497336821342546881462912587205853537481508867539472757003698491923903276858516916280693456100662432573431739167168751960396288460949254350716429407692523442411806185130419781945, 433375191089757595729261170235780233393453412404230953279225198503032191758394435483965835247537994875988695083176160475814759804164743777012997026715966877854540662272882192748570893696, 429675703609416136487992153824519396875294318279512094529143060819403557940971048669310308536513125120083027791048629251035766628521274673606902701803313956124300031658593566334436505889, 1105716163662402076379806572058871062709779234893340297609211288707097298504209479288642514199915741269308803716917407906232739623362248765828160409114926990259676698812678268743453349215, 48240269073444816197159844560892568631310202070551863797477951922762994705328971649660076677032577004462014056420387274453935711644121239219229804993354921290892648620926596298528933159541506846296333696, 48318523925884426824423944080378972456928127278608155615531993615030019315673100874073007804680318144719609158771975299509097058851939598510345613343330788357018316528146013869636807516377105307978626840, 0, 123709905220392265771478695319622886496024251402038075463983583906205915931447415971019495281350623812143982568852311409371295998372727376265161237663228089150173832977989721802355296144923886679417788264, 8679035484806185311195135199810891694189589342543721974192063400662570499889443539902540891876400825458248199346445460446955582907596666510697930587380379414465097916444542845853663856191368872300089576, 8693125551359139946917856401790293919363705558868511128364333791140079253043337311062000477273623955112455549683878427813837725381587028871214339865117999618640843692836171517522366102484880803981435520, 22256993155837017938969189477875676144105526322248639834554860052907530297988182451648682666606399005454714281840780826672485188688391180838881698114694764126584131784628768072853854461689329213545930904, 8681487195609523209552979097116016990514770543786922987303363607468995576378032884627968386832608340324649435685877402161293107824608925854136255143297385067815065384942630029637569281337178572476729856, 8695581242416661396390498223692410454441179496764392268825563248521187048354702868482485271100883995231977958096946155993259033388535191278686435306831938487780751698523850687494079190337218297097617408, 22263280457077359260280967004600388995345091553651375467768131963404965827880817245323924200502175297705879779209760484306024758104530752192144058524152516202231786333171767035195522231436654233757595136, 4222896594501641687760655768375549474651965698627428284465192590578894380826774802833757906785296280145209248362568835193600185810641217412660902664779305215653838155975329096452518091769022211919148824, 4229752298014626848492959449641512311617892683635513561999918796014576721531492679868499743558237387136741835277837304135882655796553447275940706155341957486170203521600687828000439626133423750236855680, 0, 10829426929544239877433741133389394386447745792817056926597947143800776318465562521214028637508046646495782624233962733002015595715363290354673146130112052792795823694758023617232842552281480131711899496, 1035662954451158604575692237998775572616788259233883978204862173442292204858368062609216187121571896251423009623501724595010008543370980674283272042883342116541030990843629416535229876335906656395357976, 1037343315787174667957536694804478971678542549987801373256833403602780509019027370948912866836891188328908804084932314262999261114058559422666679026193002969819126897218378437158378736593808035200511777, 488788534308574664471583570123669286660597619395270477865774427712752575490656375900146949046334216660733874220659010698782839240423723003193282199286026968368854359819532088426488068318654056, 2655909435103666050237658296797806016082039013664051233521142621073684808018842456653175755069357083418233769990801596577742534600401778521921974700878710348975720976630822025447213695046325538291965791, 17607598705880685918205817758107940614842724509962333385972583009886508899412660880717869458732761275722903837705683841419292240173621477225222467428475401341280649831761774854190299823359720, 17636169764840820364610830777050936804451510732308420125394782925350436285805256072240415574134464492663652363124992659424430295248624659823949759549060188541708349844976321956288921018205919, 6808183218273600566318831440885223770097727056752699766343899780740459598061468102979389377497725959590200041559854901803135748285784388965313261247569051893569790191373585865612193, 45153870753528271260436440266616499202513667313566981649847443334916371261768684935884273184539996044032900150554406573523780474730707648992822223761845664021103220738165830252674979788335768, 1035955342109161667315810089863042176248140880952509876485580028696629554262205988178609389370277922102937066028544176345306579953060405829126874267961351092959882709992366794776280020433808035200511777, 1037636177843620783025708224662034629775036120712434648179580149024154221400430287615203563870627522694078207720749029984675857885453169782046427980824281761675415938829565323916676336593808035200511777, 488926542080755112730280177311019056675789774070740566688566100842700236991769595473656646569311900790783283755041625325513906008853543467539430575747121129193715130242187544328586689513500255, 2656659249641524971779115495280228698678670492995213674567543318131519415710026771952427069791898228691059991266028641207263302813812267692397443726706098344897413387354344458640890495046325538291965791, 503915118872138859576821863726148509952287099793176431963064180402369854360997107594967144923834529222591033130596795587988354413365764398788455637417356971180491916421082999484443112777143769363302623, 504732720273001885673597563642983330509962454515951890151025781740685721465827013235620791674269200110275544313958587075226441441867954918076449643501494706377325732271853314920503500617143769363302623, 237826345594027930868377501366826096948069559267867858836667048169439139848277213630217254892671769672215327717609018110397276720826148235950312200538394777271015903649869858915598461682293144, 95239893252185862124392254215290014619765313050532758615955403228814389713798057054449181982698677053188278437354320954860366382968032430118517537550491482752544097901378805153801, 1292266864380740156649345843354077711873537723169341757214895061900572775978877157785645629169285623515126660527859687278041883486469684982478992668661615391499978252693469086758574938009450016551938209⟩
private def h54Chk_p545_10 : Vec52 := ⟨45346528330622370328786020750964860571821601789938586163894573740477751261761324876438945362247682017053107361256734477108467189166714827495720218585997329624671824122549867665296799047645512540726766333162001028673742305823915936, 67838333902803140878108158556491524182456956075680075939329716046317276663200927309731265855623679576290372051745497804351034690301333957877256006422720834076170622553033008232377994289976815452300763067619595056188449396029751864, 5383505760407275539320526104408350357703197348224756430222638107334644816057269059087316177164980740760873053115902538712545642201774136309301695971050961057316722510989223879202810677347116699710843684668171756512374239735810175, 0, 8053707219268740924784072040442760957036223084604688364541920822972969417433511424016494739392406128522402214085895649328304415234937053502527512474938518892681810490841110070628943286658332257207436182561102257404126815111706025, 12156161725745447132848504252468423030238820478694472784727672454553388082374228684449248220246424040311058551727046324423446976140113879871394679871871745024106943838730350462897448200756680629350239611104819091959630033024000, 960312086157107342828038739643597742181007762534497087095502055939292604754207825407353777875611783723324606671390890637086664196368281460706563952415246683526092129157096570078494356797525570469970087069184, 18181404744264602448507232136030275223009463184381859029803073306878519909299171417636025283835198557739427333244314182358136060256654171452901836761213720450341103385218407443841196164557699261119786032813570100740046311343616, 12159592995879792831760862552422787428927331631209413031373151607091578015701402255494886284882376514646128489748780560884061073305676816720754266133442644953185434477123896124970816956047445724212402654760198079713703521039407, 958877566760186002127457678760708951432506908643246464661592969620405103242775736472938382946138810772948297447461514044633391812593712471184438346598484234611402117975354273120514406886661075965150331805177, 18186536734891946998586553841033465983707945470260731464504975457331251682810654418401044313107921133221535186565563941953319248958091864699377028072681065606505468970910973324789873849753463077819467630803319453826955955846616, 5914736537496170639908238639093480759169687846451806971126590621390134449660820340182797545035423084217164769317539733480014744863763376762157663327064192587533841859098629499537244568713402416002741979939411233036996472560593, 466836662600308920214481059019843371644031676700909248945596165045295077226997594882653859121112715552537371396494677575034363929909658778254914246915548804904574916412919173413912034424747513999877417212423, 0, 8846395874728168300709418392734421465569009529703073859647079510667478827476666116616325227020485217598841201565176847847602116311203524960500452517945883044806175609326588960978585668101072710393061543570391169274914745055784, 908500492489808361437518020138045456698040845714687912176371072524583187855455537256575807746226875737240489606497871520067490161247751321045116776949266826629124850800738831169445016813178709291745013200686535298418484671488, 21330360608768198609270220045161146306911401431003166831503024234971281373595577235534779711004371617544002982757499857804826754984381586458323525286849639920168483753044275486173589868524791511598433518998276800649094424291375, 35128181488824232577809467805363039408088440736242316251531184143596621580302526589967951210188111410362953739781018883456497089755628789471162522151140403903616326029596661148480238427671756787883946941650327160017849511363537, 960312086157107342828038739643597742181007762534497087095502055939292604754207825407353777875611783723324606671390890637086664196368281460706563952415246683526092129157096570078494356797525570469970087069184, 22521660052956604709116229966829999919842136884371981474277874095969434474283160191824980300675819397971107144192397079222752192217403566187735437081988267174627214695407896093184891608451669039701095462103545, 37093409125993845895421895818592348390727585230781431723399504102498955937649995745018998335174461290999381381222402217647842587401735366083251323546737132744718789932042686707895218112623129396360975935422471, 107345751791399063323988124800951126286578326395061237418924099931696364793067322625921064680722015145109239976987069584614818673914176548286720991056273860930751500349734262766219224031035217008031557974966609275861404829184, 2520332805592620631003774358797429968988134380878411384862554968540026882277622386624267611544494238589858320340805589698221963386071004329924001569352870938795690581552498366086483591250275299633705238900602761120983676891096, 0, 4150642824668138258041605533818413357127774591885381583349003902988520483336762271219134502416722772655982686670181568317403771905022512282992268826600025011023709700892575398396642112326439491132825182799827637725849330874920, 19312870662297881665209741414143693566572068850630738892507757780533088595124220664837402836515671808559184955201569722588730693251799859179034811241792345713862509471932811522973542256151129272568795466339890344519960093736, 453440098418255612432965818197931507783303276324361033596230616365097777873072396918377251720176200537908004755773844024892886904409279290960622670328451961333803330342574318788140570487493474237198342379434503842595620810240, 746753708795712455484563516538399396055695856571953058559946374815420427251282941354340549169450018759641734066174189208328696996421230425657540516737626726020967626112174703323198253553187870553782284441147896709283920920024, 19318326288528251954685882119960865802303692863099530339252349854476353469987644405502005936859324113716801313292244543189423963381071182365490193879849426024320354917303178467888421260748658014374787774060159608786853870080, 453568189147908131824828907756308022015460545837707502226273464967128816144421421434320788566907220138462828876823519050736380908407601631371579738301025522468718454629847772546697374915204376771438023456799741329074994282496, 746964656675628846546755438472148980136179990422258947607588282390595077155315781881554732225496086459244740515935826111951051480958658775140711866459256910986181413714103296418275217625221164709851429081798543622374276417024, 9396926178334366947156919644194576829715152642642383089419400842661456556480405156148909894331809796088978738592876276808849836369144453172829714097769168973490701504738588648142442002752082682614662999445594217510037218264, 220627125073183685195515210705851916569937346899419598918647143821773093462553025646518623095992311916321229542110550829824073918024199687733876858787466509016702936585124601313854212465774444094655365212250478941395885724160, 0, 363342643237884423688040577542852293034859056067679647338871024852028610507922175437613928414793710753343445292992962302915516925177574685972927242344423355660236431322588282817488926187810583158987685804268196557376876673576, 2304589812633099239460703979527805256486793489847150796379035908796834514434916360641675553919320924794837423897683222873447784576509927537278309505694000852976132714524678780338197455032712343521169403660081274310820109272, 54108648058947124415529104600304940432568311265350689461441946837543547785475134682756673323574081722302601012880605469960097563738599454618631917665854104564039005953966582983293024248104626421595074823117088550099422785529, 39180985522335158702991821645108225148309332343074713337717929672425702651307458638442054792258073029194237133353083826532484919633837612281085923087578106942395195447366091490123011156073817079730735733106223656, 89109529786238816325644387786323239292747074056781915134321873844815271452197785394918725020947306920446527877827219393985207258727619254657086605024949008726206214802590082944795636589174941436499355381627249938251704039943, 39180985522335158702991821645108225148309332343074713337717929672425702651307458638442054792258073029194237133353083826532484919633837612281085923087578106942395195447366091490123011156073817079730735733106223656, 919916499205082413456984264903886404779416821313169409283362818217358855400340447878023452711458282631486840904043652995967003611126588383140855982563185530605411894911132229819964095740484180699257018340381791751, 545739740982102648951571256217837136596938958120113303573731617593972385871598487818426843549211135409408071656253792363856093877092761150892514076235776460329263913686203920470492335505495180244735993, 1514976431953976552689302527306668925697378546976925748899905033415880842861556113147567877908522939192330650661115961599213864226274286807196170466110904567168730832213333134748758632342096524149353086909644503000, 2305240442855081018851874620391222658874875235308640754816347587249821596224329777392979699589778733457066151346883255235262399274454022424647402143268401723385569532799830582964056509087278612383751458609903108219283399673, 54123923975513473283389084631691487184323622550282287937580737719420399285500497504330636052862422569373511953664293736972212171635131730814181949787744902558133458159489424110871544531750518872849836602317088550099422785529, 39192048139692623615747183894886892282110253486183875412948280162069046731575238432463586420605261804900920542124809449327786749057368024452141730689530558240264216923641860969517886093686424529908901824642933255, 89134687127830480139040310860097168560703845078016173431006134506675003916848864504405899296195417091520606265325064091037064912771793563783539082258142115051295808688686838029686661041275908549068621660027249938251704039943, 1121327787571541085534098424719375061860392859161207915269957765785117705823207988992655361121480315784524008224248703020426893037741054254124560923930983811310742573123882657397167637539221141010899028329191126644301419527, 26327258015214424410934420920656397214417027736426720345821636113891814336539868002828868393111067973487567926716375848794011209653052425826441870094949783951348613287607619489613023813442829744064882487079437552549692606471, 19064012245563058229159102506205074389890646481161463178334712861570799860209725740782230009603839530795867412566486831405160618417230846751400396507373550038155346366141927949841703448245253424878115852106243544, 7634370728317589487281434409098580686007089311234335054728337339718003533416555748948423589687502119925499319031258978024320985338423918299758150134382062229160103965498794385600549821833908463290401, 43357386784843548753598473461879480164781865231560282905366332482807692346959728430639452937006619655605906478097288131690150704802675055744568912526590190493932256069556641185298991182522030313703723062085940565073633201657⟩
private def h54Chk_p545_11 : Vec52 := ⟨8835092374149875765277561264808302452872319383807563847343593711157482556795945261113556405316983614579848483186177910807676434782434583359067900211795520885709816651391842815609134275086350300806663091052154546268695574757137479220798841920962202094447, 2760390902087898241330979971569709351331597511091436642432515978689875312149380436187704667599447437361717904815279118751608276123622300114775974315551221885921821853860742891644417994161130454476423789945759727547861613348777628480414363426549567549282, 1049170783628656031264450381243730040490571300349263513247344111053868560223448649289253181733014397437801679075756533698617547701770846789093753417512724786307127684884911216703459509721413507945557027373659741979576794225657971505852085796785804016216, 0, 327774407783778921169509561073733930882723872211776819392267959693559623831612955088991161680258711716179787785821769489593389784590910041909903690259815093771360627967812444745687543939658634448644386392774727462433230815809359133428604964968759722711, 1140006796185841271450452668447042363102218369977508006070151879325377956747981862973224585231504338586958372262976779332527223823050795375322830574264117182482284786256126023093841015301350418432848230711852444320923623518040908336312766670093928448, 115567473738521291505769197247196628289491821085307664874454711737089162554416157114791385023990102566768031424945181348574157621776162746139994787522121139471024395635509801643618074221138539709205752384047215168372660305256839099109159621608458752, 485609254406181349473986977785142802668755194267566885710534109690750173824330243705986752294975431976719488931989154454300779621401516691313948008842509724674306827839033155079152806363906906102807367579632130038526993407696753336764189195422401024, 1140328581243221796019115270261493956505280155511433542181647423020404530530744205140544297427596724003763636235758238175031047080254110456284638243496922022191953990059565047436979685164129967902314461103702531568291889422987386454140362339896453446, 115600094496803668886020706955364687586554780904672333310070846719515489054092182936701937345552137924656532542604577335063912934917882594618812364125891430584654513067796085973000107009564485418368701542669781965500011069226821045604002961736941696, 485746325344937776370873453237685767802629057263880217854973559371007838730732011790274472316902867205118935611429147304776548939935198598869331553037563481345697703545711440473041490897623442519354695870322009043415114291181853359678728451258444481, 554684941061259755152958837450791690870971985665066818071445255398123972967132930613318253774600447051799908920071273185790665747734623508069780018557662792777358523136892972763479822845096506817556001655681835887820312549162028799653659598686893754, 56230837898262089993429833513467544607253415313804868756501246804501195386187723181157069296913720104070970953732736010998755412944464468590276527791446207846683716803709763796915760461764246094488808294265282480583587400337467710540853834349791104, 0, 236279416544085174007231767812974125028858798616232563540254754766118058113604254343470187012621418696609396163956656103649849333532109775584917125667252632620744498769209560556730425993126509505687356043212401516064725555588878211848426698076749119, 216370242301218322777177394613919022907122657176644698003123309275942880838740987850819699807908152065087813881111103588376671355405509551166474839473755143132883029816880185937775030308982109204679936748737504938786688078116350231214591640238396382, 2130898005863489919069874341630543031948372582479261402612389435086696348832763067541592971851033393746728136673200261123477533381502747304962921850885723577118067013335677262522173932073087266947830841174181212553774848012032484491123545569659481909, 908103034065881483210325744576915930363742184533550168716647106595169453309360156937875542428401569465986385254261314519858349845936859246066742805241404749895902820756970074218891547408152086332336911794033053307666149448484464991477512226267997691, 3990433702505743222308956976553278400552902927730542207539622685947560158077753783473485877685840641300966033688268731396153712271392134994128350024298960014452459254732258053863419675771396109480048613506789580097752625823459486225, 6012009480605081930256606710027657299701042720772886637603180800305226140146582958990375014598094015987270980604329441021833780625904801102662244192153572998756758134420727202786054063807574558109186360497352400554337078698893971106, 4099601970475497839240841814783955011200438845370339832719430014456459787500051909388595456428896120222660689299973130279355671117674879168607340666289768660935291790535965935920765797241852814271201010550753778082642369693034333894, 25565728157189722116659115948134787442806297293701443569171877304521920902467441348779952432927478886426872008362686985323096115925190662215023132224163914961140158785899584715904966321699843997275203160543314895607352838101196425334451248599909905, 251780709622951762641375185011198495670149070496070916312691421589095953584143172282367149469798371197080869695664351954924341936371985209459268062883161565534801087139366963324840827768958168953479209938894541719748058543649321988882421725062608937, 0, 107298835475754418293305505378205374700836050844466999980240025435832277950234280013613964627221401048796366404891673187535553963831117395422926489709577345834320060551327483888810785397773765934103572777806020188094009701396574722139159413178400063, 1548107724917536440565893651345782285329277673672370771847643530635333396464498000406796137441848978146137840307884510618249377302094795797243851264558781162531050502962005717886921172354506763713198751663670926204100649306420266733313273551336, 99314766113582924245760886189612658506381121225445692703375357860363661627481335330592665584550922281924954753353959120414023011431259437314015419650190010117027679042365403017767939929845793583253701346788243413785802834159435112370362837982203870, 30596824971368534867833384560805593971176085709585255927382703788730035209218287488382154554079209207234099657795652405114349161676429713195108204219111864047958882858429145564885955567789157348932044973240736210395761112051738273597771435160234689, 1548545044529891472806943929255676615710977955511359601639197757010907201300248411719070089363474053096338592346721521576551479375026279644156710471696439077175903436621459304232557232695813165214471201140881291010064057720889911699350140398080, 99342820318334277234054913226915213666547205698609114864510372852365253534890153281530455949304061968524526677668836452712439309212942498204483826186503668534954182924415025602126561557796258611071803822625717168168339754993114178402957791184349184, 30605467961603781571031727494088712843691102944815781270706253480838631201469280193439481862403946080577172359849443446682574702856421846763359297913408769372034690485689210796003572581886498559249416564622609249036787577697287850683232179324191232, 753251769844782551464578304886836997553344274661334674295265831512129895550852290225134843836922511222157381925039263856977088967575721673808537438260383251409161799057438910300872090046989335575064482704040881903181185463362442712100582960664, 48322879481270321627601356404050631966126344638713567940065550885903999231552313800679520664360567393377857336965220993071732722291499960918203592098016591420480707673386903644154515248948148609452576808936323720059143949251549373660066733158813730, 0, 14887279557223808231579933621112626948100717130731018954173065446543380505692748532237700748428891009996723699377296321764144348729467743581400313010250998565341958277273938367076518299596065045085438230948835694039117907411241471957200837307170111, 184734488936874641154744781902224822344410317892491739859210903988819712642076916099174020556142276193367485151713507804953685054870950344024131271519914223788646475486417222544158946935161736497248832101188841880202304388020706312388420904472, 5405218801569783740797821351606662324407386199127650425544733526498158714728939262885074272336492254781574960684346051503041817880546893875430060400820181391974637569542569418055623057342010283815706964403154187155317491676635184415798515001454754, 548458471837895143326191296240538291730913863383289092720719168722835998822866765164267388978503329284905841972878608166106781602912643875671134748650834646733044098672483294897933886957276289284002948411368464134223897465821529129543460281192441, 2303395982624721177257434440172216059174971113597312047730503019633569204036969712287367048551691760157359421448724393318871093025152080340331408364866471292424439883991643746178618193022100848140733585980855904019540085898562511234601412695016646, 3140723480089427824009641320721203364493617659185806348977589067896611871211113236359151774275174758946691276906095888633591605677623845520985378792788449368508651737164998475992320168820773126651260555755721390330355033963133153256, 91895660511727767863531875888273586768593974476255946265743410672300142856972572816087845537744829563875598819527293429466977815950894198681580044126626133197452878627975902253559676522896213985900782913559915854873387472561706669371742, 9324498301061647929543171876724305136813567380121425305380905788300493697145974606376535211299284963834596111534974660519749570896364301477183325353735627831453481240156761507340103275243766733171263369476335082020346494843340128482944, 39160689513734646869272209548797136169200068514297353163126341041641159550754542690357167042729067949283676144317197285758773285556879568513450440966248365506320842674683363884017225260654661245617095481611814806648822914539255836043457, 184786643051626785423321520168960613925884706074482859226552624657685182288415365361538625821163054089714362412416267622399467754964808857480575319482722439162084095954376993170614339791935351747458217923646936828985489455868295406616873891473, 5406744799250334238316947562418167984867951741086473243283670131649030966775548505561587869916942902696695122794061813544094703042153427316140124816378758073097051306046612927670773078810052510847233848843425649657956074952667184415798515001454754, 548613312259093233925109287580237323964763687706508951927910517435516892725845792225595184896669046303811145145461085519570602981577534379911342923126935842681138134089606890377050202029387437664421113651343609604110701426276881540449231828205440, 2304046275805425323600134151906269835415442811734243807161928047033218762751607479956856687814812521367863997823426924646737155721440459717469089443177520666181450726794810726458829732958012553149031201778656578604057818823490511234601412695016646, 89884939450925112221091951780914810935319197166233775892466423294843057910297725462159235257579469565170592391447210788684346218526511472397139226256032263791810036416829295904012695841997276934751409140341300473411985584840285987365077647727, 2629978665565366254068981675011961131144736928822612271767364597004057913293380903101937916000965152349382445876151392176078912549374832066790399192118871652517315949514780055747233752747258487527753000428702242808708273113834112691839862226679646, 266859517224970753690600146919160283854392794049267609566516436729868620150004651749932070099380396434304389989721869854703856807516199084766297105676766655481941973103224786279346990087091942791761516206612587965017404365798459767071875942705159, 611966418978055370068367784061042309600588463212378679779035754061041627539671759712748947396159016913607988950297683916780707059975252302697307731638792539785109704144642366825023082263033112469573447589094228452987001, 1120746914240115400144139172543092267822510344239235988169162903367602223195015549819712499540266103280307372517122517311865490629508418122137361395671655596316251671310456923053777273075585053709734101527882654274422158512693195711765595763888954⟩
private def h54Chk_p545_12 : Vec52 := ⟨1061844517344286838818504713051379140068225307337118614383766976213396880550235905929858160093147894519318288424985956547925388261159720300324462686612735229974445887726581016847628634695271799779812666282392504901558395289346964518114183113764363180824453765206209670141418770, 126129780807019704476347570630317138543828112557039864155693049378121036792915266833547706146774277819380736096031089461469666220477452715238894363285011051101860103775798249104200363337871932226587498172403057287991231321765851800579752893435725788439477875568656700065017911, 126127056708838403567186158390187980883354875889224853490200687896673562354414799399372906597335377846412117190188979285011179731301280523392562070538710201107856820231547420128364856662264857363707064392422863337835404564180798989055028030963690948133612364932957244340238935, 0, 14981236437960160038216804160939887023180920585100230824098599025328874473245519633490518849256320785857983249204399820807615588434778301637296122845987576727984895503869658518746779429958046349954542590876436391808681509851274681600193727898335774691351478604339413839542368, 9791416278181566775619796682467688907918947042528576376119416550061612285860905631278560596395388171255554630472152272861056011977181916936130253871521604148604154302041380083241488644085550438359728203985945553558560886104135074647777051845721729909146726107097815433216, 9575190993459435504844555405129854313312399913595166606564541856726294518195085561544801486773804746981893964484718861183179107856023987670353668529494974759250882844340911070076755405794668092813328402845571431036350205479968487140258046269743577167351747433848414489088, 4711022030598423896957690204468741410147773396848284932122874999389631455621275607821844791639594566001551202540684234773002707583100165754995500163857910015685580366229383038791220353516769566293894764526107878674494205573681909400547711985458471612977932330180715853312, 9794180061221100644284658267961730397597246636134356702709603201898738055268909980044295786288750681812483131194697824566357629604011894527947255217973374134556284181200510418552817526960425641168047707714369682194030630565386786287047934084849297438612344795830646734032, 9577893743471813993330464754049216000774650819299466784651097935092177732170949331110557611121804545651243529363113882623201117437640326508413190922487732665953889942046452605150143091663006671704296998598055347222299544674329165780392548825831010398757124025947662550159, 4712351791525431749953524289266207557448662904591058538633152353452725760292311157210222344207622410397497471564991691925664304326272385000697924235362092650874188597302284097354202186760185875760474758437478303207825978174030787381803374139625843996929963954465111774641, 4764139283502891814027527663667942397085074696127164415639293822745282921031041708003124563978648538250575578182138602030207010522931039471714674419045818187947116924023550887115104817376824720935750118555434435574350269134098882168064272759427265742147601254278483608368, 4658932095516512996167723546957056574964835878354904313716730682365319228203203353735057275201253694630903945987354541538647882952231790211658225583724165103449417130227167975250957083454206113799595066330655081529951588849130241648398583157975674109543225805320339293041, 0, 2292208244831122830068656451480919942064803132684037199719783751662108711387745094801207971678486778729220109094882474548092596018452981074738523857720277667101139659930115651545966045625743304424434265396431978045174574051870647015531850271702549868297606291784341742159, 17904980397700592741323152991242021430067506913482229052565920082286307162939568095892800345966971922527157847489287034262863409050468406598288877650736145512239418250235467396887670403760365599208768271690643048850112969554729029917714029812845096612167043048768945846688, 18308254854852524510995589124860471148399536731266968783793347779271856756690284841479359410891762515494634193864474356916758984904860750090192262696715105815703832199058930848313504744490905759822437551147488419126653591066642893560697772898023487505671123833075258284743, 8809049590886470465569130376350178304578074322939953106346966267274965261736265256898004881735943054106935838310086133397630979653789817785575046957214544657372920908911051056054066441989858214430151865821691308059930271921363027982585932854809147904139959931543418198457, 115436686365518637616069520401355335821435955216978492027856774579277788389923257913488850346069670850813981554531340571634851300825487372832428503359011909601348901083984552477112517259077146837884177193473606526575662874373780808040359348241418936337200, 105294599649789637935257192063514014218857893633989706422812015091338844377925073990781236299464369869379846317944739307365159539245178560996053655546928052904875634158134539232725032696170111309319776159192163730138650284135945455184277418065180238771144, 53499986926289926629458005031494158812280148848865572299693782380792234550328004581607708231384847430271325135847956534078322322265922892247266856946619539637069642682891634307811930920310257440513375804595542589456593899943070510518343214992313086308856, 2115601353939909583350943656631507286864394532818250358038654414174573183502580980612450254963495964569539417730768379262710974353814590106777219176888435633988104379481000220479516682406120711398860962229990151720991041803413698427592703396465399004502425930124465046320, 2163250924666967429880570011854876385319236092355262997713591494372836120106779849005083714198756761809024313832154965645569175364640225869114556893132727369251943576178534229814782740608627306711161649454429533917483059844852304535591787584606987109864513450126320730993, 0, 1040852095872176839498322812848555707636241921458881100339582597167657973228624871260891859827308005086732047016228132299244879237996389945098920175160539030943217392354277116248895562747719447256866319698946899123207232615775259244252112182197718041163633007294025917007, 103602543522434338623044248143779055982967649243443196188439084615467631058376706611904580414725482240454165101650879717191763467557799078360974635926825097041192196903727914878199179679858197257100167260513405156418501292444681325444656125908292593236774302131864, 12554383677243066197230068145986737929164973208628897616342262752861453316255049079924565447554283794643967772802100351943032298846531214834119733307378189234442636122917812292476478512055991480500876269964122903039750062536379903516470949110936582231369655107158994410183, 1479934446902935643072506260667805647603601224855329692371581639679947565248814744481998007479663337882726317827914945637092294854335114453533016349991549721451353854417210953241771478687818086203538317078836542950446312377399467432327253605807601980713864112154233247153, 103631809847666737903796887618920795442530085223396867331266536008401145027456912317576500005755594015627406935180315074810418869427621300496127404346389863985623912885199469816783546410452503353322053630440734043317569517057520439139925402212522900722772999697920, 12557929911711436559707952563376872926040865302691041102182801508350804934223466883483903334478516148573015810226238636158727205487618958782754750991250843289677187386256180923490627133242711367628199527094649132856630267975910838554879751040441965019068352340328217482240, 1480352485436662659026345899633214602422817333234900825731528630946568399125972073514943871954116698799848764395090410035209567734453558838507908019639046874305803325178213421553342399189183733382411772343794627162149557936893450031653137347438697180761832487869837325824, 50409153066432567539298294485537820792505792505696545469992461550943170240366170360161183229256324030752590025926401642632988344641414512088967949757821394896834959685338140663013549028171736004065740637243520782070508694464995853413275489568942970162743015756136, 6108497162648181688743490541274519687961445082466413528733432974145037393723367470965480248962077050909925884196703023079815204860911644444202483620462870002775137186129321075380634805522018499228033210420204261973711798641434600805266445330734246095759597680342498325817, 0, 720081177019388634051361583650188805648407565717562170441692139383663723033014591957274186737554180221593389004808679141031261122454282415808121881028251212373978058712556068931103286409572522883872443074693627583778310077462942037213656069110323017896160997943548666447, 12362810818734659585249173921210630880149355293614128639646310402513608998464044425689364527001735087031563688814095497190209796977720472154895036077655089863522565773432132615651718508749112788056905060977788629005705601603348746179743163561079335560909296621928, 46437401414961807989489047087162665099601807551619170063205174486911859119603012140828214439509625999341887114743580979593600100712576533948603158129705006122284195566938603242367285118486348213678245907422249559847993531537861359919231393733329762211795792760329873864, 45413779458567935366193711517538638507558471242682574351081267011451666535959447727674731989513177497113397181004246482854129636783103496127109769795373513451994035841755377451116429837645084546530996769310612816336209723699715773396753950424405099509544051000329873864, 22343271068510343073361621180026517241577485450281507909185626141643838054105086718630160861404052303407307223370878495035097125151279184949997676121719020762832182490456144152541764983679710949600103219473931357280640675932729958540759433517322407510712460019903314936, 210183655698267946104650609474262234968862189032837115945344775912933275292369846207369044457074230480555512243996106061957988323368606921987473162968218966680408630117710420545573291188815347194802182794756128610144053637704703650969692514001302433944, 789495454692723254524341568814558816446000382053898022919452410177147181910568296883879806654443766945334826984934463998154097541631284333429659651342890316094091367563559612983704691422716662081996232929835297442446013329423130854871353695926174731528866872, 772092566992418393576919630275251605390842903559276849827069022111014434250463491135473168517131898252577092841305002562831814227035102263941936302697878112421775566543723182712643017284342340295559556095598374418751943750903638617130921005376592099248061071, 379864299337544025014594577077565098260105477090159739145344554099289764667343740877599572702313645795833361413663559630357313255134359349165013575406019031016297397542979726990144186309205748068123404118164956292817091356807910856587974352031624284395921329, 12366301079041816750725311364115183175262677768905926921482958499442448250335431330822171459171186241902459611156660413694799197339351184293855891987884429277858748976578751794539115729247202014647724974814335963054655708946272212533443535282108196137317015816127, 46450511590414732134846627615322463448914880761561745581635849175170322885179026628673459431688727528832652210571380571252622230711808677438162101666423501238772191903197083946522390229078885501498168058796701469008564260291614447609919467107757205411795792760329873864, 45426600645769215758302766960712088433044561877189876233105545473574975496619074617314278381276626595854470027528270221667116431317137040355803610236196537935932953227008137057337448604706949880351842853954778385960269848768152600740190237000770607280683474592610679665, 22349579005539007998648813567551530868579717686858174968332980351236516956684451899339523332956999375253444605860922030853114766544232111751388541686291574602510458652929190871736553281988438645168779441625694499287165724538228377883487270583527284310712460019903314936, 6015284467346667358738257123040812318611121548488587841627096244873885851977396808480182071256930431474723746197546811088201193730040788161536844268582295044291025993893511100153164909684064566726722393825299755687014911037267066857746184409248733467841855684673, 22594714384212474664929981116556705482153417569793425003765231969865943042827170003650655506409409555262278454672442660516920234213670394657679464751708785983133383518253242372307380410951874465485239110035099612223497603536489026341465650072500211239996839884675796536, 22096657967673272629626614234077084914560339457054217036656959754344983678616438936621512635791396666326779889401239414968126197312178365928988405786218235467601674449999433342500921411277884309077024957427919864021617235416100598082648775704270474301795461644675796536, 40954047664751162866183339607148473542481915410953540059157022736821271785864222163783093132358412616210761422297013246109700957697467940332730578466752053336709978434042274688277229917254077653595781554048074798061935428860576407719194199, 10871405651897076075350059502426760448647358213983541872237647565577089041789197789802976860353633945546491135113373218383357680471036858292286331473412315397711160581556193923770675093457701571122600719714822165190015231568050018524638717993325585269619510010618694664⟩
private def h54Chk_p545_13 : Vec52 := ⟨88180333524022684223370187509936951205212271133644175336699690483563260463608075000585682850117340888558078317753470554256717480180166444881449606133277527911935921954484287694286938599545578320018261232742322095650495262930382721982564027715134297168143209518642568405528890987707783812145026765825, 33469765771781290561061178841881444240431300690669645800886784677963308324247090025375370981970014877567102101220334760326589998407154796352563160140741629532111163376909862380103389577118670875150024356518314733696517812724002646290064371456612105482094111704832994447054221818458621384429771498894, 10474183907569859544421237431021718342729729968221927272582562026706931842944165415372609396381353108997823573929029484796060457778053273998171243295845697206958574753585633000741107384094994251848172645883451366030091226514835764676389245771321582190199022619246541818092009458941888753595804478550, 0, 3975585223573676951133593039363937828482270288519144960784795498790465640977561202972224995693699171619624924153474044983670532265125959956303849681942784535991120327013986899352077947833440149229177021916125460497664455297377594527997166568207163838491977153630758054897820977248270321192991480347, 940123624193752210171392757352521247639400526321369662510441677414599515041396197808179200513323508446450741942930125180072934840067236574827869064757276936018553760894689555663305509911878876266599545004573008569268332768186261791250982281657149301844589605216428384289857772939193630736384, 1497778718122966175212380749370098288158288587596528548566564297006334332464653633212545391393583086670583043022522195974785901537514340555774297861987246060635971633483889798905061642019116654286179379441949403518609192798888604642687783755333765572519988469444305445218126240859793923005445632, 571191675633012205477117285657617121304218197611045454427976366197993063622596894844322765549951015516797033800402348881565450893139987490191900957503096979007560848631262411244914803799563965464204406651953401467868574801857078079874355693074237991402798063961943326449927415219874528040749568, 940388989045352039528767956590368072743125656124616455131376336503859286104409468033722865295773817627902536716486117848307615717058759131642698671202242342449625936442429469271304601013067415621994066937263092635646412916421666383713729177657176229182894719072123262003914090421759080165168, 1498201489997884589620633047339796548830626476718081285815150899249378880092960980966580548149294309451489042852730088331973053459304184529537066638866556108650485523931483355011140551310272881546956279915896100081087654006202919916685454606381068366918313903772705716624222921506886670684466081, 571352903571908153974410914091366963967932711375151693360844181299589580935977065880482492137787895100402309428973737944900816210832209391143075659836833740784740319567489696160907517626948921785553194515458349752923033144619738387527713078787201307616184527914383326394875766819775474348644319, 457429217808965330794066217581424925788524514130731143518431468658994281802654949770557030152325381101615531502409075700290105438230628401957843440493550977774171849899918828429882133873453112486716114850028363250067535030630952667437155985449362038604172565673440194836658068250648330932432, 728763462432363637423004731207979620112237418614248232518302523633473191557905535909219305640960926514731930574053903626846890283868404180042391672826094207301667807500822674905917292940364644661550411165502671586443054824121783042088823954519588573796268600065819506634495591192700373395098719, 0, 277920642221785590852041481900799900704492827828552345823262711082732749303896275433501517680246395029609102006254279105728739950469496400539978433000001095047494718309472483814055678135988840744686616978967596376782282741774321247228654310842761592425329244584633368143936307452884487493070881, 2800682335051759791641030289362605088816142945998607847077005878057997383172007481197197119517426960331473016933314131717098638872122335678869914402090960885275893128619298583573076759824401350365277753648776651939240031399215889172989331000679468141701835489228353201706643086368271988087556672, 1757868567508538282531888186029982488512109006955276728592569864909589107181339594469772167124812140982921919966226686889432732556054650748960226154908982784685139626274750633509082403023514276903501910493061693583308851890710252159661120793957801670596824958064684923093569366992572976456057, 1068065785200135955317169834148961303138245665489052019140505205682190079619487318315021396083354402134381434521564819103751725761418427729616300892432637100502558903065024016722472075616396604148088107726101885277563916932494491396052811492590155854379494125947137133979080291895142220337346983, 17248950852655972123507855851385759323590223559062589244888394787649314530123179247623989043976606981200597037276918282083100372200690780685368918822766272714290842680231484177546326088047548286830695095675413686096604356129780150796486116382671547888751870174456529987959896800, 10109869483475229103169071923865577267686064493962016046726480449669204712891532111806393297614209641003230143712997353904478356157325070722489834624306946769998201332951256680458164860046056272460519243783016214453602927617743559825876481767434263428948220379241746633075256, 6576108195918963533844025130000273772071110465231110796052396669321004296816767287388897923063962963958606075506954874090915756092161224732790562665241655742286233672316075097938577895893443908597787241078553129074830069573127529099773207168214476605954597958680651917076850744, 330920615134949152736267190612527711238504275954387469524126628466648218237645216975409507844853183506529269619231464752167459817475636631183208432608289832650036045827197882729237561209378398975053210499349404162379683775583464005112048828624205874625051849958541079134935575409658826114874080, 207704712123228429469247889029260915697514252061526978287877755553592365331447064456975706804511384298739596779892696835682365801947176168253730623564910862181219097379143612759765915504833652277614076004292105635941273990634526985871278978420390234532271950836610069155325217653323888009807, 0, 126199598626260969903068192292615403774390367394194351930580141326898179441254843652956395952063468621080168699597000368115771473168015802352055678457001030768747164895639160287934846011067892517402011836943298248124242416617512271770729121041954477645179561794833912243540700349762282718965793, 9947406577844999164182264504085949508784241217582295527035368172540775892687106116106782113211245112583457347664815243540814934985114068295260988249099934501087377725416992474976690744744834070328121988430005020900412466739755333990274697051164536846317732507797016592875672456946536, 1043086989527114592067391105117705638957888134638982136744139865763279555942946991928395317485724062981065240696246884173402502507564512752276880823490258599466059705796910958244776364086196839699543612490342428688781751804473002074782238334454974330493777603664386975977387206939713530815264617, 395903574486065706187291689507366906394589769130550208285085892035606845724224450872646385117969015247578329426062135675621658736663271051124637042587429359941688208518976338521703317782354206382334287419372062521295691408176783256478137580696015411842435372655071319385445757911142050007930847, 9950216586424210146538206957384333302793182366075095124405297348723769175974317034601159128785286408432903224121752094617233774927586354254753323460184048011898984674746843740017255457717710356655022361011157993665825245842658625748450014972595734470508132385419818764558920847854080, 1043381630040676792746745145636142895952065899475902974584700570059418300665113565281219568271089817750383456392073799410987447742079658305051294706344445185492108699610427690078978028981173941851980926340513485422916473311557285431656290796884882631459004512614075991372996867803454969295907840, 396015405268558335876535918317723320789505248102987666200530019848654016503274203294010548317358584952631978767808219252226197080090588781176174642146903150942015429494414616144574060769721908680165964888779710603427782193190805138726368329345566130644650680798953613369457406311241103700036096, 4840038900087850264433000680440737029799285042411951657135741530096206766983744656852530814935919168414596607641121868948673558912281034136535194196150072442653804684918908985585873947322131107947195904671029015560998911249455840078535510244168537524056850185678071745227353277965464, 507527416676992829841821305158796527059833617661833531180083008477278869939545320484502245156387285270326365288426839719818182645676255446608336380415124688436024197675703613918444074490666234317341112529612683624522687619026970941519196806280638564417595940867604796674096604361122145817311383, 0, 192631986047123392321622851179799919773854891729389874476566228360885715552854275483536681387013161100956431547995098507702382120386254155610849048815789520340206148322213962333203211767213259817729342000761636530132863897793332126260766514525543941459714420587186959962016167902794469617643553, 1187016278536680397631166951844846114358378917969976182484015637066130102605497315821930155940760164263322736860623190350010637799142362155004345260548919926152073128460145409550517502412470643454641727151086839071067137687135437808078621111178772467378496244462677020723386359454872, 4458690844720351678962109251190762954453898151618046405898811697344470278934623894197335123980204255722267411998385358732162722762640929683087584254675913633235361790267921965826136019866799175988177156620351777320136580900993500874331404489724511795829233016055447465799371355612704404536, 7103635774935611905526889074547732584776613801091696190278524827978519809130131983523528661930562309072867280523163790071160521123797137590341439693395280964151629143876779398637944640089447912174494636636004854910147802425880445245667747871234807768710099456348945662323841627562693669461576, 2709036490396589541976174629643341570155020367547974223004677569368022395612212453009653793753922605907625315512577080026327542050244534340166160718165447571064582335304943257331160441532511520137672266219806005461190443143404542426035661953860114361988173464065643115952113615419993642720824, 20180800665339999033605753827219093146358375104012455453994818904163873714679957854781923039248292386435351678437545834691277378479976689791066734240787345428112207595192275215559817305890895744569028319874063150343549106543369086470285999674067043541997828316751609092456, 75803469800801976499007751601459703480181021603427596660178191478124059318041914079097696992297471960891812641843010215983473306025614332253311389657798550258586774561136126038470686648099485104996738584658454270028704756168761768318469448766612106226039816858489165813840336328, 120770930009345554920662776661477689794176685138109900007057754230518549392071339248514706616096292193938563983016540816864580568862732489610643162609794505850113390817919925889788944291280366956002938418918914943925183806229725375290400273262464454465296950391080647092747679020449, 46057099032138323569292938514949745139863842787887114822468746675570454221046949140379877285499765133744969512439415159365622156276486567961154808127336330133391710569129300824576563301067024376784985583743508821754520876723687127121597057979981199726003710093951599900946307894751, 1187351396161763495642102066262076541457041320050771448474584188050721733975948511029894831357407460951946406314284438502740421287772725070503727563244879059431011481705696354180979069225544848839063756468781816758028295092025482463587063506133290696754716179205197398851764570515073, 4459949619274558255078775367696886347852476621393730927494548027675331505141338016087889301954520843082655098261194916283601865220278504621254244586068310186213060536139983054033612991340454031400769202491697069946099404618396854805240190746648232317949380432286733942599371355612704404536, 7105641268536144618670361027652598960064104531185481910160922862075068992176387102684332253394974827260235053719678441738874207724748261471507842381280112222101587977086795417986752922092778755492665144466180174219188568564845277429322770513246825386914126795806237983888521249434315458401375, 2709801303728414568717770689574333576795314820024693307894557231544157982421718215107732023405457710251217515613259324253157200737280900325876823512524845820697810444585681541355651258920956150742102263386028920861983408248435384862096416161823925937642310995905612324579313615419993642720824, 577558023612962346763052842752353817846101905801130428472223548247606338141348681453526112816803210417505011227474551147718103676292969674357508389854459139957216260081104907165835031911480551834833855451736239863854876013523708884003661111033239122244652849445082898709126370464127, 2169433325170963475235187042849762135517000955418355113036778263859339370211978035420893672267978620368118077923267965812274084991983961538098328527179401352913901507652597250892051339286304861933325628895316069288865711908576738897738154203692139787329591413278465625916317312217948165064, 3456365268803144659538724068897687862715869447742281031310689701951694264874784107133410069055254247717095698049246285873603893347527540242494091998942064815458969571506723131750298719298674428742227455883294806982146555960957842062698747762616679112443135293193652723061022224523959286852024, 3932206191844188645490174240956646112068540674335642776445469881821238915503778449538575637914084745291008428056965225559824156139325866784142000696301967411309359909358279428968865491700007497678581659360341320219261246504843774468789168120378128378211060201, 1318116515822069556915364407768916726788313370629039757572551121576684575845487591709711399169140812245878238119409551874227870298326920100153010924187655257446240504655152063133055975574907980230626937694470958640211304923666941007156049349531083175139424377828353474919056342893182761605576⟩
private theorem h54Chk_p545_init : h54InitVec = h54Chk_p545_0 := by decide
private theorem h54Step_p545_0 : runH54Schedule 109 91 h54Chk_p545_0 h54Seg0 = h54Chk_p545_1 := by decide
private theorem h54Step_p545_1 : runH54Schedule 109 91 h54Chk_p545_1 h54Seg1 = h54Chk_p545_2 := by decide
private theorem h54Step_p545_2 : runH54Schedule 109 91 h54Chk_p545_2 h54Seg2 = h54Chk_p545_3 := by decide
private theorem h54Step_p545_3 : runH54Schedule 109 91 h54Chk_p545_3 h54Seg3 = h54Chk_p545_4 := by decide
private theorem h54Step_p545_4 : runH54Schedule 109 91 h54Chk_p545_4 h54Seg4 = h54Chk_p545_5 := by decide
private theorem h54Step_p545_5 : runH54Schedule 109 91 h54Chk_p545_5 h54Seg5 = h54Chk_p545_6 := by decide
private theorem h54Step_p545_6 : runH54Schedule 109 91 h54Chk_p545_6 h54Seg6 = h54Chk_p545_7 := by decide
private theorem h54Step_p545_7 : runH54Schedule 109 91 h54Chk_p545_7 h54Seg7 = h54Chk_p545_8 := by decide
private theorem h54Step_p545_8 : runH54Schedule 109 91 h54Chk_p545_8 h54Seg8 = h54Chk_p545_9 := by decide
private theorem h54Step_p545_9 : runH54Schedule 109 91 h54Chk_p545_9 h54Seg9 = h54Chk_p545_10 := by decide
private theorem h54Step_p545_10 : runH54Schedule 109 91 h54Chk_p545_10 h54Seg10 = h54Chk_p545_11 := by decide
private theorem h54Step_p545_11 : runH54Schedule 109 91 h54Chk_p545_11 h54Seg11 = h54Chk_p545_12 := by decide
private theorem h54Step_p545_12 : runH54Schedule 109 91 h54Chk_p545_12 h54Seg12 = h54Chk_p545_13 := by decide
private theorem h54Run_eq_p545 : runH54 109 91 = h54Chk_p545_13 := by
  unfold runH54 h54EdgeSchedule
  rw [h54Chk_p545_init]
  simp only [runH54Schedule_append, h54Step_p545_0, h54Step_p545_1, h54Step_p545_2, h54Step_p545_3, h54Step_p545_4, h54Step_p545_5, h54Step_p545_6, h54Step_p545_7, h54Step_p545_8, h54Step_p545_9, h54Step_p545_10, h54Step_p545_11, h54Step_p545_12]

private def h54Chk_p55_0 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
private def h54Chk_p55_1 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5810107769422, 0, 1580843777931, 0, 0, 0, 505751858667, 0, 0, 122492662776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 616276765368, 0, 72070898823, 251376139773, 0, 0, 0, 0, 467395057107, 0, 135566295084, 251376139773, 251376139773, 0, 44820139617, 6366131739, 124180224147⟩
private def h54Chk_p55_2 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82437238643765781886283767, 0, 9172415477706251152757760, 0, 0, 0, 9172415477706251152757760, 0, 0, 989648066723160450783177, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 509812511107662208074816, 0, 499007187419880991238937, 238775929478505696427623, 0, 0, 0, 0, 499007187419880991238937, 0, 509812511107662208074816, 238775929478505696427623, 238775929478505696427623, 0, 238775929478505696427623, 40527633318303164121, 113098691496127869915417⟩
private def h54Chk_p55_3 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 473345958807836492803893400286800814896, 0, 485108501351861078829524722582401168564, 0, 0, 0, 53803994279997171594486567291260276007, 0, 0, 55077896246007939516895208758055715573, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576305711127799366731614752001223168, 0, 575379939221521519404987854564056569, 1437994883681494587431034895002607623, 0, 0, 0, 0, 575379939221521519404987854564056569, 0, 576305711127799366731614752001223168, 1437994883681494587431034895002607623, 272638643367627624325598019297058311, 0, 272638643367627624325598019297058311, 315338531168471143342562833401, 680834644161899890942486697189300217⟩
private def h54Chk_p55_4 : Vec52 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3949710623544203118847960434018500882387038705350889, 0, 5873474702649239355210202188681137353238495070079251, 0, 0, 0, 449121923259274973348227497436236911322998763193548, 0, 0, 667867273358834831692733858665108117976464949698872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5480609969830809050452867129132193453973560832, 0, 8914445377867070158010944528874184027967748434491, 13289114402115913152098844897327775692783840075717, 0, 0, 0, 0, 5471805971117337168928732181207660992997327931, 0, 8917252371367921177347480722286007440428724667392, 13293240969443159042831300996912176025583840075717, 2592766370608484985020189142186506461010997189, 0, 4221304969421846559549197271016748172304964300229, 2998838054912970779140538817299023767099, 6292851672921416124920880215006778537726388470843⟩
private def h54Chk_p55_5 : Vec52 := ⟨73422857251899045721805100181777996516356771462256309386736057729, 6348394485099017459721857470227195661406151113273931033888020454, 8348882511240908037706169846774051106496824799913334827574231054, 0, 721873361888292717023887241493427644779437070308291758258040239, 742985988410395797288151229061778870625552920085136549888, 394992486624001321503421289193948790213391410040107700736, 245641704034139019509364701805654878656548459916882681344, 741792462922886111831313663043604729658112215917461191204, 394357974523484867363039916329481437378794132824452925213, 245247107582613321400649290684528309376145097175353742427, 351491730881781580113430280947148767856489385893068518876, 186863002767801042300704722278846868147359372698756408547, 0, 116208150724934662273453030916546684235985460983374536613, 8971573014924144709775503453652326022069694441569413136678497068, 7856872997894943979538727995458308423865525752979686413887253925, 3989803786325954191642274551337014658664158499681588140410853955, 0, 0, 0, 1020153483334265919464215536285886520485046646446750641210529400, 893401165458524583126195797116607314947305722255374016245067071, 0, 453678688463358005271933051868651655453113231024773706182694929, 0, 165965068924277685104446209803729310012120770888158604617324353, 14349482809259415395318957878475266090811092335548916176709723, 0, 166016883472339591179365801099314623588732136693057107947458560, 14353963513795793654133193556989730982764781196311977705648640, 0, 78590220986640486642140657260078673035903404304892703215405247, 0, 6794978381465133411078574101644974684520386880554471690912677, 34890285078019745956136449754318268274029121279442446848, 17762212937075095982959254444699037275225346573244727332797404, 20280869795329705252688927704409409398899896224626111967941404, 9019588976292913115363490662022001098367207882537053730967916, 0, 406541364661460392584035677212715819875672324641316, 216128954042194835093793251999262024055264345224477, 134408340309972063105320221055950300079178471061083, 34834237662379797444281606567816789997472546083730302009, 17767753792620547817469060985992235196748468708008247332797404, 20287198783364823602252866741141851377333837873932187680086243, 9022403050252815252108074210449923898621869257994333730967916, 16505892283742513005841965653856702638970675232932681671, 8411023301167389904744027835361028040280406916299843145717796, 9603695175965187620649797338773468672191909621792110202093796, 19090998121502488159866143306368837457444287855161, 4271088022298425152500860818363689298778389101322852323457684⟩
private def h54Chk_p55_6 : Vec52 := ⟨373784103615836262365618370269242300890736323964161112948721264368087394563339, 551620938509085511804259231372231151892811781154015563899014491442088098463601, 42502833282122835865784858266685327871446814653293776902194989977397652310418, 0, 62724585053511991232569804186465132409457377822098247373763765398446226786642, 2853473408945313816211902979731489647773935087106280874897389637943296, 24360656310728227685292412570993365401172539300144565349463375678976, 4326067104948305280502543209197055565522989066936555376016528511595008, 2848889616929540013021474942646501831493784630073440456604223176289568, 24321523588640798630261288795492427337420184624183301963469534952883, 4319117752698096956653141677486108583045457814975579426874145777571789, 1349920891080551925070415195306257702684040755092176465645451015213792, 11524536647580006471604354162093578038186498504414635487421572339277, 0, 2046575357204598783981050559343276824746526319350747398012482406077491, 433951078411648678250338298382973520676844006256588016438691139499142999464, 41280110069382861991372889672505766088098113436339344618873920287359568913499, 62917406719591282641323741403509962753142587801472994657385331147371210545117, 0, 0, 0, 49344375181315314336952310451701326129384443110466924892928005964625805200, 4693941717485814755660258152887159291580277436811839068118861214531154194629, 0, 7154308462336367405105568241448055509645201446860094693931089075433713944171, 0, 844910549795674226113461141594805973903025743645929347357688472291509099731, 1246896957496444323007333737792351939830357489236259147702342399051735600589, 0, 845174316455882021732861329077760535038315863486413574003028237851811479552, 1247286217882603150114235715369361758298818462832033325765369992634469623808, 0, 400094469493653895012250201760605110211734073499232965809175084888734540589, 0, 590448985314237209855715614100037591127627809044259058084305362058145456691, 331803139473712236000115255630679726864005409195901243721576177152, 93320037693775858917327915042900679630463304424281061796394112128858846432, 980996146581718321915407484303689019082737115288479333270393914007932744, 142234411396837247602394665543718076308290558953894804815044027991308884792, 0, 1561341656226563007152704679989079560560993312638700113538346272, 13329476753391895142628524875739372076635953162029686159273907, 2367104160639012783829710055986361867568836188803559057265976781, 331270134127750229242892574995802568537542374740467294856809802491, 93349153609222423088124236657237808417319953470372746072634936448858846432, 981302248435499976025116580043382375967806143906983099843937018774307405, 142278788742948010132410918272482047543029929422564071957506502231308884792, 156969393265603174021770499086752717700841841244033450656451053829, 44190272666813314080683542123377562242299816769886295273862635576187410208, 464535687561677876071253291341938704892157311130853674021601375230549176, 181553492562084574781252628002442517214599324338495233625339, 67352924195580392817191634778042960127827890366508913163348781198228093128⟩
private def h54Chk_p55_7 : Vec52 := ⟨7742396885206421228744695266555803170578594470400446958640674564096921018841860421542536404, 2294099983113178117726838611562475244219629162048206255309205057644272281900824956251731823, 882599762992128937951589597457725407745765113898124608318218903279869098944961904006414465, 0, 261290380343180721345241272893151512994510616138908703176662857447279721444237822001341244, 1014353837957629550867387818777658061808408326069542496743219529407961078669226272552960, 189546068949841531241793760311657555180790963643625201372818071978678630534656, 196567552454135653113241429578005286858833854460817991500418408258587824384182506124800, 1014670209195442087284939679381749099918285675009067572831210876711045382737060581620578, 189241583982590783148283920122702626652880099651976017935345408361589077154323, 196628848942458735917756708143656492455081908918336212869172020165356046809393802941266, 480331677969629213779645937002275891315365887092253501604567936256363842962518952613022, 89670433758189456016418299344545272911855182603614496502054697373990405126637, 0, 93081542089931155288885364617465035423302275503605949847193738807525980674364965826734, 284241233177395527715386099017562165659103552817993485711037887004090361142141571095202932, 86944095996291295134596268821581118044816878514375536165001821847507248451504770706763355, 161386759073349798048988730097845732695419359526210087141834867716198773710136617156349119, 535217323320293152806518891746917240578975872693690681093100913662802726, 0, 103714361696037668366813469453349991595447477722940060211820990446619667, 32320945414544723725667078124098406617278404265304890724834420622688346932683839046279846, 9886371891118130478682221080606053685933645677510306995146064096840144957784701869770149, 0, 18351213656986848605308319449638583765102817560371525514104253694428431371280552088248558, 5700380237190749193497288612202701247287431974460817262738888688725482473201578868462434, 1744311881371721391127616530341005874632359427336794178312253876643649074100023144449555, 3236908781326649586318887308310470844181237630533424051702607428155239871912408519715666, 5702159799540914770491477109250928964584676897628667002152263683261496201256323968340480, 1744856426047657591700451724139521001247293462281225398260902574345249208171173288884224, 3237919289528438517083438410480111898805203998043798347779362580774860702046557222899200, 2699327884637166683683907658529410430777434720116557570078168402833858191493333612894366, 825992215424750837599575019064756389704065733896509117757370829640996665617860817570285, 0, 1532788650913633121001539564276838630587755280620835145131330862125157827794338699356334, 642523636169121595458043673212572268424249698246686453695691521143536354879641169372318, 196550444970629149905992723076582185413046155218793399932820673324659470252141495607296, 7632961972277367447704271494264716530094698175882688296706705223886856748101486664, 364831817217446077104663877558835698623839619432824001996100618487383261092702474242643, 10713468740844858619044363720203089354112371207051184971277925505574900121954, 3277463416709529649049607066730075319124350190053471797368535249619408945664, 103714361696037668366813469453349991595447477722940060211820990446619667, 6083276175584344480255417304468031359633036338716941345051519428731296816466, 642724104313764070753739988114280490540045651142694902841743711386093425895200843581177, 196611768943520055466827787842253310025688762809937035389494599678481544179821495607296, 7635343698054477156531063437253601771797855209353323592464891935699747748427277805, 364945645181259426619721589979349257418133151295972722811222813297564273685342474242643, 304257214058127164315683430493860278174282243659182103692920803435954759390014226734343, 93073448885038293115704041659354191157795747166735612308823610547830082271161158626304, 3614472136592270612940495137635714311230187726253475679987826572341524785452540856, 1412636440509295270521084967815400473554673440136860727678599674208859, 172760511921550878312458121616261831912325676650432534753444709434928428657513742840237⟩
private def h54Chk_p55_8 : Vec52 := ⟨96667933515167823040720583522160122608425048233390059859518874606505093181486913784274941088940469990463, 10965466111853275835675989381042825354315117217610052951464385595669236595017363715036317529238755616600, 11037408598638903235196719194910441429283810516573046269322242704356765425777053851396035341134092645496, 0, 1251677350566498991534360818862086029412862410825550600194664107670962961094842747728400090345948838385, 20763904205350241357499079256451894334392889216753172037519661244580334912140239036043892940658084864, 1206675245544268571058743340812201693735577236776077479479763499896252561127728101046784, 2197721754296666552634846725000435533518525100447966501824528875899984910308906383360005698162407936, 20770381270568861633798429617153453729133465201048820527560657822205052849822674699607587665606974327, 1204736854130205208049156607276477965993567338155927381845035654098628212547855451357697, 2198407297828110424777586725056996368370960086229831896006461229888670241916497256407968684661528344, 9832428090009108220490896183271832816337370730752714232472521291526221356073147237373010373302987913, 570853794397906947121265040557712558406578227344510902302234887666600271158152120031743, 0, 1040697396957231900264663111490222682127220970713825911304419078279301836829324254361912018104157416, 312166184982176362953454779993867041692954907382016479813025406626212732258943650670262248904560341984, 319586760409414845876894376492771799811252409101170803183246888169142246357738891023709302571830323575, 149559891910328166791597460221264003395474347963522519619900538071079073663294769460904689253329297865, 313172797666626103501214106453661537344469115376941640462121222276861929500398013712, 278052100000212520166601147719088844685370555146259893967041041983800929407149924625, 139359754531563735805528377263317564934917465316880495488229779175366031892078441295, 35496274409208157049062371685201334297014702146610311533084575899027900637568187336077845824991099152, 36340063883068073614543077919643416936913347532932716069488167639994307418807997532601803042480527736, 0, 17006386850540300019172222488178394388713181915200970449606959872141105099747611623553649575082148584, 6261185616410771267962722548078765753769603377760022666404946754554665159742101400737852411865472136, 6410137834255233684292877497862782093396805800315755442131030905379614671484696379780960303131443440, 2999782663624646971742711076270605498704496843567843754361940032103412411596522702921908208851818264, 6263140252712292705502294741800645849762762915356964037448007478080440186390871622827183591797589504, 6412138970919715805034304343370259166071202047208087997397003968291148537084202423532483550900125696, 3000719145059360745420387627486787813692480143285632045613903078148326241445475024393886342352697856, 2964888695492514966999998261808362551422869370050960193866011286146076285739336226979650556265072504, 3035422740306018747329819923486492587471852191674916227728166650638395614278464935980229157623643920, 0, 1420501204277216196401951817064643605401099066610914550576809888445289646099258694794270430515774696, 705676267379299705990364717230485333534561311802608078264368039957107330264508008690010471201383288, 722454259785593666370948475583982192383715657443341133126878966777989215899972700498733002081059089, 48592441474294987020195585445511568370073806733112186306308405299903219689035202244775628696, 338092737654410583250289492538429536631806046477400298208958817627435216876544833159472215459862351, 11766642978839721667939802264647502731953542250772324544087607074659210504291860067882632, 12046431526373576254169250291401682442870523425927074549781493332286006266924144881006831, 660259289783271271129527522179678361371161435839504165709044670268641247350310913, 5637458898693622924717880384922064728378104620010940184418910327930628416421226499120408, 705896439219138128039738706386634879582127042249907376855132247845446286168844628497138868196259089, 722679666378896063187580177851870282257621464523939951438467673513115327611783030808805322081059089, 48607603854358239577242874087322589231508961140390682987128249795063311315556680567780752895, 338198222993067343619351904773523137915974167153089841632155211498209664458037158362795095459862351, 334162174048070324375053907282601260497307949695492683860990686779717978161406257494704069697808111, 342107135041912346000614693670163217871099827631100681876179548181806507998187789432379723461008111, 23010205788491197251117470214077894296659022219030495085435109875810960484324585821575828584, 8993029679594209946186870082325414447692036739035585582297369177056076994875801, 160098630869397196539975024632507017329893662389132037792908197422459115096376940526042741796867249⟩
private def h54Chk_p55_9 : Vec52 := ⟨547386140933264347810856818418374610999180757668333681268111852375592525825262183243169020272316322534626069179066360, 561414640704206977708429634974257371852308314750123862521004868842286541260554980270986796922469619829339172488298220, 62512396848439984870837985811557653854181680158042766070937538728050682019686675802633851868468884872490012251216287, 0, 64113764106838295184828513382430672932315085495402483747877647976321298408153798304124289837782553743552975118352253, 123355494893827101542911699830454682987787918659408662830244233962585855154915031645821756117825346575976480263168, 9388932152508316808592185663265995961172863658420794850936853319326202555789771385266382023227904, 126191466259208188781711370834399921157305787383272606234422727126192558886017948712787218618391224959580774578688, 123393974646840832622210533477094112610083756912000367610476268994814043382959841812943043905673314643095990024567, 9373849862937159860999241738600865777989325412661127266885710269842547500319905233110717850010657, 126230830649140888420018811102455234060087999532494345660910311963778118964690791897200139989476808833584105244776, 58413101073295708956008498175627515385115896173379075064393225598185340669950121631959321307368212967070757490313, 4441715005255117102623342291309037552491233123814081552039515842120208888989455944351820533077983, 0, 59756031775496705029999375439721365023537312097468028887832846957010253889610189378665482615445852007076921873304, 360307457360587514588349956449469481480738763188005345333179572122338962492725166760859484595677330580470062783232, 360941072921693976396098554771182806718869369295240386622830451155912478430981059400087222316987059528969714403703, 900551471496565506879305705352000292714255737291327806940278246265911497039834119931592752065406324090650770253705, 338758648410914973057797997928941356983914086807326629547103926184246289704211278693502428482176, 335708581820353161174610569689647613908070334220570985803037435001051728151378487111457455264929, 842130093861418595960833936869165294351250661271494730202797679486022619342749047938886049864415, 40970396106431475687067571344592483932229773150863748201721856944954409882000886779672481155634575729954315463296, 41042444175923076202725958718165768006524370935313722285148585717533649688183455428659076791799307238684413697000, 0, 102401295665514682058211412511765255032931292650862777879823358723411950844250790711453505545692362527348780233624, 7226826791203513723661567647984116220475821962857460126654939495319165881433910437372680129891198320493722499096, 7239545275520512913869933010310815614869000880673818960130887335621783556107347123737921845790425273680907765120, 18062723323394931764396489924770318640355100310357222830153069988531331573728244543799966654508487614812673198184, 7229082884354535675175003524756334862552341401283988423062949664376612081481167083055677083668856474678178694656, 7241805339167211423422452813862870344676378854069978529320252973015790203899842456710562444427655259241115025408, 18068362200256804767487590117497600632629594225830223716117047037390244653114026059272959703894730070409342532096, 3422153306134307815883805587394558529996459887019636950914066099361678866366743970664374956829758888150425381864, 3428175949877093795979943841644098524756681180393371690404546332042234750916306050093835859748358187996327148160, 0, 8553326394121443635400360049320396148357409230312431262117141102697808054270290829449854473330793735970025313176, 814505143064815340874900322508538256216815003886762321978049840672594210204763121333949471740584423052247009256, 815937753959152787738974577617662495243266858799780199319277775370638800974691266806047918765896564837424856737, 378089413710566884966273517268437128379594327442043478490553584880454078377469313809583549392014733976, 2035772260660700247684670199283975900310599611650788471752935183973222723214749676438217225427664289026120040671, 13581300401416332813317274548476508880172359197393279737243295988164411053006265813302106935543804440, 13605190514327993775359743155538724596290381548088710272403873968740605983219643343437882103965956959, 5137363758583077597136683881026982849833454015099719485863745762491761523641667055826782753, 33945073553064133709568086169718938814309903635117201225420971171833467977587034555759402963330666088, 814759269643966218766061032566112572780453681264181344979790041343880170733376395335723677717691256139824856737, 816192327514596183661070390575182260026749082758731639891325990000592567818764063952289150789032400997424856737, 378207389577072882993041092358637213469117442240705153340743252702511189831603946086263278864436886495, 2036407424041700418683999940732048304722150392415062521115554646760331672085238916165968023859287221506120040671, 385696419111056150906898887526731608103597439381684284146691847568113867573248979807822103368905971939968310623, 386374810029304175844129768008185326315246733294160024574912144426717356233513716769690441295934541258368310623, 179038446144598738796325920424390275833636545900226521143887962850986393659629903949377334086898233704, 69973214267041189596616319135308333584399526022357057542783873666314113970996927577847481, 964008733091528432213514639094658501582154337493395072392685324703235592962181666773816291519327124021726077729⟩
private def h54Chk_p55_10 : Vec52 := ⟨4633041912872221971024759000078480826555409199550078037333104062778516075488734875444382679978657946158813480621497566034932927996, 6733300206293735285260599383326814163331784598398430121859801900896982456187207753990158128435182827493062687050470379648541107224, 529119504889991069589471351736936445851975977155400192945161522098127905614715391683077845151634990001032804196230675849667392635, 0, 768980152509045743580050610957620692036847752549521172254546089256148195505360602716209164849968386621492637531025282474621311345, 1052548510618631315320060377182226465446048232689841808932765573167291356273561616510891948406224933091668648148723979868359680, 73053663187267625007011656849031406240728018779479449322191737090050049114702000011142380805052460414810624, 1529375739132759115846368469173860379059644178735532889596075443184134165919907930276828185072821690945004153056727093931670016, 1052876845208438226575813299454304283641046310999438882458602761752332838046157528532355560538703361610839720466876764636312407, 72936310491079509409985012439716182655944943693350446910848209130936873102046474993084631185143726130596417, 1529852816368735825895985445952860659976483059472912403639716444038303476231849267943330067423179911031682332854184333165578856, 498418190487667839469365499019188389871032344248462957981577629126325162642251140145256157339874276172503815482967902123316393, 34560219064002075618988219416955325113892277199596706037700506870206947052951414928942640806517346258047423, 0, 724212405204110730073531516346383349081206137240676551671203109001977380904887449560554933377040729516641007617020353438519704, 78046264313008742727333048662834014931784961830933159125341771523673742622124626795450029597129498268708137831851647332666368, 1837920932542742828401808609809324032969725956834141904700557655985471827016051125347820951884781279932684409050066931723956055, 2940598869639672698050367066787992062703521513268141664852732000816073022544365917915723571392616686004342650385362033260090537, 73053663187267625007011656849031406240728018779479449322191737090050049114702000011142380805052460414810624, 1718267601437868035085506439029018849244692038623508676628639583665240677234712137711154741139767569442803265, 2749425729501964853854894573334701497912938422103197085705466756589486182807423352076402201286743120686739391, 8874604996617837508895100531433261171504281505204508239144781546679540097894106236033965648861141897711305564645977258965504, 208989148064460441999451873919328629917569339754814641546061532974577782989465053182498954881340048822822490586096781332114536, 0, 334374151625762233768990232140555697705086519650310555440058408793955314922746340058077434246226677076527198732542861909266840, 1565405147644102739810602471579353613637984952490009838563735815189817742157312816391439083592570866099315870065215480560536, 36863921044123510859624793765019873386726362923179977475870865264894069366178992993616739794057487779048504302154776478384640, 58980776219793425512277651760017311555914663440584133226745511458827446119115672216190228225344081750185785116580822712568424, 1565893840667214818415350099047004613102614699139018071726212601291067247814026870166058202457804176080071220262415168570880, 36875429337069798648108105848944023884709802562065233530354536942519760254496064847583275254827965847564098555015286306635776, 58999189021028668496916636863239851355146916639602634606633297214010516220390174228986465198132357292735479552324223478659584, 741273667714095021995880330413294767114572492400001490832318750613076127200825864166535148888595381168582366840352340060264, 17456346045511336015629785249170849768632268261276724491602103190013179335849146994327522211764917680512380395381943962795520, 0, 27929444577890532357742921636464868529171251048908752274712441180558126834879623171955640366065718982818948343421124393669016, 176430132279885691525757581511296867227836493559550163034339729722446944124222752079722110658600565216764471184238459716712, 4154774711147940431533640426993862893414590791670903061194159917490926857777781140210472522409831146361866116815328402950209, 2941848576092239740747523734579487116104098218511629820644827430251620168888756803617683244191618962480311989656, 6647470827801283645816738796599588985810578677223778004039496769190199888979263750016676101226807909452571048307017090856383, 2941848576092239740747523734579487116104098218511629820644827430251620168888756803617683244191618962480311989656, 69277952381562060310549847460620404822544464305133387423210695587925367746542027649955458146809981811744455963071, 39972942140149411505972076282041258865896405240528489350943721223142349597601818952962803585715785793, 110841910518078295598897380668836565204956099607157529761588690529587217401351237415805414377286987022679233908840, 176485178692245014847804106993263967316525025006665291619297834775770351013257141319682579087632751238451437979241020638273, 4156071005828743907488801893316104436614021435847636184001476946564789206471324821049142145556870356210523475489248402950209, 2942766525980039570946728261794562009997215033226397322073004725741677124053989712336828934042232772917751068095, 6649544846652837811546532541958283650938417592604316299734546517910864175199915259854091907830782897507321515184457090856383, 83545783379082319364512969473873380478430264582659820467711794346302247485842038196316434020425380709253652368786376988607, 1967429846143283471534492530016085822261062974680098153769139064713958399985385438246875550994426429290863530332451446854591, 1393067297725121595464141342735899125753584587233709579886695245313654609941211248864686383777322636234090360424, 544449522497538213980521479864337066423477781838035618194602606023263815226521725263667962560921561, 3147807863779345634384354913423466254051185788793698343197241539716391416482660591488668338347623720513996012405635862933057⟩
private def h54Chk_p55_11 : Vec52 := ⟨89371931393329026065172501595421412929983431341890923196723439633950909777704125835440762977185450047013128595877826908492983222660540264092767, 27065600105902136890510692724430126671412098034631224280031574102636201017258498284006332537542307652941916027291307245356319963530570425020942, 10209133739057739722402416611369435536838451522241678771631082522695892475516761080239025333454349360216555403630885055663753883990351128550136, 0, 3091568620397252457989025811300084900339627189781896099511796299993117001735204254018138227266290619504550155741278089622841057017706700535451, 9664809639124699570680249929200662106320181635357539209283862426335240375896226625184489977170275228978140932605099679176276759033926002688, 968407376567095976301007755621094548981769437701288144871076828774874592173791879659461821802000135666555957199133625727693690390124303872, 3994031648548104064109201437248131592904871788746675801538522415181691458562772589698550497859398405739489081093475430041280392798055837184, 9667824503736276305349797471443395674008208855161753399166816756135376437058895464277725851206044805126157918902294422458492973329511017346, 968709463957963991376451028957664808296298812837697041078868261301520164468290084102383886043067392412323329892642627740309978431999505836, 3995277556653983938389729506599663094737990574680857449091158856883005120608755393854798341799660962875988994729647596143467846659102775601, 4576622248885025905744237109508649904085369995563859060243174621227304684335207749969604356158438746461226027037139318042051550589487940734, 458574448030437110073665944653680339583183038859726536793245187733081561759862323721933215958628607405795858761409527639285503310777945684, 0, 1891312378414399429515240266928786995881767176404922342948174500965856104521476642425194799399996546506200277034391506300846114619897477839, 1803094576295597169651110442286546249652045449685093593565001254836223302388791219999793768939402635260293671707197167199968349010224451222, 17965440552224203028751975641191093028765562537871311917411418832529769637101725859153877373445658489893455529395861218359582170557000124109, 7427644647822429122627306114087501245276116807927038178362267021382560990621548382869825216821071629837988833741974271337116364842629635931, 29662505081120510610804562489609962816856988709333616453399723862789414627273344326640402539123956377888664127729681265845, 44773618956945546272612371816788252008399904316916055777619030109255157636733780345802231926773405221900569755742087288086, 29834554411293763108057788760462186102293478922684912547279530191473179813392788144733197361790892390102353718425217017814, 205029471918188176584951888860150118834005408844075681056683096802004804806831606128357867047872192577418525794676474861443720417640546485, 2042842435717366180044068597317683919766329376200965448831641402235269801050011401394747430149298940345404177652346608307912601944951034397, 0, 844594411258599294961663658997112384199403933548715307415202861202766655678939970360670286126349451513158031103119378031312759131043396303, 12180147704769126534326276408151650385081812431395738427859056913600034157522540218354579753042348320899701416966027886375135904997016, 797121170786917737721898173235145335040012042364685609625019132658232785366054124465207941188082686747641000069602683330044165659714880150, 238222095144720440749786436396219930232403804169032167715969562706656696512765246673715084367013178151220035713731830454418794217324550449, 12183950140970868568299544605971025213763519744538358679646558461416552379823867011465858728340784967721216223069248027530584314529280, 797370011159483137149532613412675485614151424296762431748619316171334405396593817997361838662948754083180449141979994979879560033845131264, 238296462411235160403671598160618285627362077347579454208970867338311985354498736836600925315449894662559103891939298894366165316277612032, 5767722672946226541009849542843190094377514147347093724309373464185558451084462929967722680331839327005251807439909995334027339367784, 377464538197850996310066575231572557597191587291856174688695141832066462959926831739427546866205157673687728787120789465205576510120906090, 0, 112806429604004919601364103870491858894411149765291156737033688829516501800795249148304158434220006994415644186870180185711324043399166671, 1372772457005826228139441714718712478734931922830126130445653522582473629895612691991902117400184418560846762647649458268596147904872, 40610702529515153744857678115607330837607706575189809428336216909751650392868111642134337905682654038127649034814328747874706223953261334, 4072988605620560143792990557265671782690914459228833289850631972826630422431232825302207038267536212934553556903143755455730060564346701, 16789435868516789970028532702671259789587123009870684378092336552957708853887332514173300887266164450524216200022462138851848318934317526, 22890016834168933784096596306220570247765628296138075928898338538769903005187533947265550727496031291471311946631590467736, 677154962356414592841877092228809624111746313745221177615744063412576950250356916854469587320723763808923117340097423994546922, 67914226400526577102303726811518265706012118410603672771396424701409773061807698985167108136899523298601088527466281875201964, 279952059563360747833561263983151595056992860507715731920559627487778440995424342117683328336171348351454931411051941046938417, 1373200763654851391562050197758673957436297203301078510533369906606678375263037563151115081498524635598329980203133236752966846434913, 40623373117292507185056118182022451473274493817685516733799384171908791523396894933844853535125702126464519747654409212705221423953261334, 4074259382938587796556737166091763576948511277768948514769951914405351071199145169364877699805752581877569659305443071459522809865816660, 16794674192595268519564814762651938326222902065024432889009761322498177976181273315108234355908611028787760192645176383885371518934317526, 650055343946793426889084841965822005115615226092913443701662296179887827230352386391358222061335921617524231201404262448654767230367, 19230575370316313220919632276546495096750980721042099208919362528488360752092770143624788585026512130741898571634460542205863727214395626, 1928701290156204822966131480901370160113741563076575162114083003045974998838155452350665806264188554718740521577271476357204419665577139, 4236267915556077589694942725343517971142131593213866596712511201740548423480189525279424706686890130698530041, 7950379869935704169063241189584486406044726315822721478203163140505500905631026161512595744162045907091500561045327516679207209830543914⟩
private def h54Chk_p55_12 : Vec52 := ⟨1070507629361124865009348992056901708929186248477355506999830635185038007422863267433707485943528966250766596023857179215148738079900859027980982517129214090, 122316158001712039421902918426728215923141626616414765403846752951796688447776787740332544220949603713009473880966419094786404192429806729860253025941625091, 122313475609219015869376161743983812593639139293420046081036316519301811106463671661918698715902677580029140466187317318108158489244514468529130555019020195, 0, 13975065563899401836286887361194122620221913650155858748413316130307509306991870525250417207241756074422456506439819974271370164960971721147094212068124368, 7909566922256995589636080099469245416721993286442388137440414127007506072998014961909927827321978410855587005729681217641446135188857292635538544377856, 7725747251806795385882400129141177901521744622248970490512995063488716981804867415787269231549697666276670187736076803792971058814080818136088390983168, 3701471550463750344746087179862523519741158179368604422428952800481854508401143282061093920230812076847405126879185353407396966125266930071053418209792, 7912034252115811373053668034716563628342796897775575604362919709109096431447570259719486440861364932266117004596843391864336948523294424381053807803952, 7728157240503113276224447736928922369821774657442481967347382022448483191991878292328227048792126927698205155386432343114242318818889472835731030807659, 3702626196649518164988628859063925539349152080256475257330806434990946144432656965916406246048396862339142022006966413290198280775309056613420871636661, 3745454003450374416571283347336476630122678624820860068340599217071202672983909224274958024069907790237436326145059506408335989841401605001960308589008, 3658409020157620145570099818015312591320449755419336098579296744406150071764390457889149621811125052111152630347537391407069942169907517283691751907221, 0, 1752775034791168513439280293512662712989990005046474997179567143448110357721524917944762646435840863648593784270831890710769324097684159501793582282059, 14366743703890867287314816385370632476723350045904139842638993306762952613798005492057909130568425038272523349627330206108402478845894307167411739374688, 14707690701627527262803084416370183212845751205220413346369627338997551575353049652743426349843810907225477364956553687362220277653922030442939805510803, 6883022972561423315686462753888057101360016552642674969820717207497078818561302203817843041917065533381983391593350718301594158786206899220079279567277, 82550315076031428164285961279426486872426197641875965538888222418489989808721650281262686597515527843614220470673819628918383830312400, 75117861287882602591228868859757742394507327040534292295592314543906746659152093323342708526002777864106070262339887317747870513785304, 37192380886651751285259621825291400955097258897991123975174116611464005185345529315500304305901249098382420474442789109181512729298696, 1633636871297642060117896810052076396133228496099015766451882401445499807983620928535551179285709092050359983471990401509318034279173250888549149828560, 1672405683973926523389858262588696836195295337839248862369063086445010188638915695806268663800167915490562394265876511918662313841860042277858007546773, 0, 782665845927082557235208056927547917288815500705089694261339094657281722333897415209618121648636182008759412090879407107646002538342700061103951082827, 77540424889038738097481581223621139841700898231153170474935504036276558201688368891971080521849675456772946226170703212211838345239992257890824, 10013942602913611219639113723028267631667545979998157223572637846587549359506694636072808781429217514003250864508318763123868351505643870416410054527123, 1136213711444274069466009725011221380639143920375796900863439709741302462125950740884194972252206208809492832896457758128857057683683978243772782925493, 77564631698828170667049220175318392527709202686058817093464089123342921005152703011407880165380449991184125101362843862925598597940408252817920, 10017068612761315387877611719214691391544898025546528471816450401591418615249268935697147668611118171744014243467453760804485547727819873198516156349440, 1136568399767610299450480377037271862475224485588725952469713918616957932828172707677286603175115627767355142882733630591932654547361343387805329498624, 36718082369992889423006988286308672759827098261347856007733618265556063440888478428236453600810673391896533351030327356599293351842973916496376, 4741949333923889669868016382384930750415920250302482552343348933710770559928519378260014627764463128819394523618742102654361635339320883310419970023277, 0, 538036622433621338965573135532703881989490219286313526969556388688617747239003202024802086983718426252669141751086346764454872331797766110036483798347, 8739250308969803258877154817811378968089812681933164664403329104709438620408999215340879200562618191453467278406600890029865924150343991932408, 33244273708920734044765975099879994684790605082673001001420794401153914165925523786777957452419228832609279532287321778428736161553633975205809327064, 32473058669795709732528573697599889176712265130677835794659142540235350287521879836552074306613736622405950500751570092248063982060034087952730927064, 15557798869733770976911578726696036368544228137309154770549064215957413241476683852706608439526930299150652582778892470950799291774962482565149320456, 145720862674247149050726715186900935388979860129321096297351620276029961539275841508827174747627024801172678991421242216704005072904, 554324931844444619260852621672783007131410164177527718665251400415553535276879011930221224465054930011809329672746976708511229931258353192, 541465462338315445475233614424505851155554272063687950760515087311192035409001441733754225372777114140143822602587291917310817402639824491, 259415377024686702995887830790684005182903487070714032387285346550572644207275397995106053464479641812383844033165361174669323807453426869, 8741976965522187085151484551862720942987946696571931478837331981076240994126975904325530573569329364355937742366408165738863543504038647003707, 33254645962092594482873362626218203901493245578983001290448231738196185131733937437209404989125305467153598619631344787428483550516198921125809327064, 32483190302952653003575495704933708005623249469106269981050427391018273414453616889938507087893196303026287599136759810675017508986545263538075855765, 15562652921595053215345280911415906347365036858691798163153470801678625305840099298038935905762941692977559920066925715663758957260745901445149320456, 4138337957206243162195179045102418619991138455341757236928941990770402350390894791160417252783280615350137226852833776544266971518896483318213, 15742315975109968723264760234361971634036192137467512242691615038925089711950448498145827146040612563353514870640744254434076323482320811329369849896, 15377118920815318755807122123835366000557067007940280920971734851004652876902137878428160637938968878243394215754279554779289238262122612254128249896, 26968639632128917378103594211596529434004810015673433156243430619793537361983647374616688468900176796245770334655071299, 7367157057753296903994888368505353186000194340687724000582254746724098846554898316721410147087571956832512680294530073516339094196927896438568603384⟩
private def h54Chk_p55_13 : Vec52 := ⟨8929534554071486309431435650766502885407103474018688997146159614642391907948826340915777561419652702353339673973254337276077161594558978422280004457084120893993689887105, 3285106582955871063093072082439758626609443694886926531278025652527313553388631818190737490589695418853241812777215753024520282203138913245680759936183866190851969367434, 1020268215797018184722515660907344672443022107388634556240622619237258124503906076739070799049723768605735068039765057508811010120463892892832507303319250091150765392790, 0, 375348727246254170684617834655579598171462802001286035116545264034682584912385822689107016664554544046438384487029072642878891053730110166962422281755317166203565280607, 75219194420845696564120957366346546623637946899013116882996274889195331380349352912276688638103268323062773882726611270759316204114135426474497028312706418950144, 120764121458261491684257706774147356477595198713067404264191750952758520338030430840595494237921922099198124016065229981108922937290409430763311491339506534441892352, 44640546904591361864606179572428522068528032936057318505102007763735945788461438619883934361111202051092960925402554941606157397103000605260077231248788888962057728, 75242658482301246382392952797131397772742414761211598429943156718753530998862367705243903703971228359178647302807906266115510487065814959545301372980653218972048, 120801792916847071503962256405507992374100650629886156731922595084995781427816680751559473742694000302172340446696259014608396921856324280997141816421766447861495681, 44654472187147533252942339598874339744588209288147586731321403023571054401969119351098174203545896935877386033062630353153955454634329910816127898153279019316527679, 35618894896394263385888081373905549425705499885400530949521438596384439618339812150903126226306470105262983046487628146377328127552404054267543234628801165114992, 57185995976116328434767219577474392234999529498887099688139532248529848589460532043456268069798336196055819874896300302367597856897090288597339702354607579164992639, 0, 21138845750141922440846738449499951046406796410045055707828172893191770127786338800420003747233049513372805003494159648663584460290065111619070262630750389573476801, 224566607428622980656902026507858632046368050785586720302883844106797857743895829549167496889908797241038213099395033202752498570307294225809553391442798120447054272, 139868675142545281628667156629977929104563232596555460287626778869576857886228202993796486963349405918685209898513535024766268612208951666616406447454148399590697, 83011199887597393156775793291649103643288073238227191730641011704004224964208847821089513619330857805710957786945867837127151398496553227772985302816777490739296183, 1231312433166738383995992398410509405275614674726449916953723141010532687827695090430820522871283350410872605785135781298354051699213029489421645600, 714363386545447545035746112992615715416638684281933259528465207581663727463337075212551392159445371685248471776755155310654245355234248888466696, 455015706425474475896459114057930684332096423289797881215751016778431028606481849703766701490810801879143429550509030200874885488026187534160007304, 25535381225047649471318582629474362304639955394944679276030042110301433955037928334347093535917020136421008531836674779444427627601935949384764233233391772238116640, 15904411648554080147774548262931521074293360394769846338028735367945882528997308506366966573201280095807489143019693779367666185817199423146362962620202318539727, 0, 9439171116698334327771545551289648043266859035295744321370511600434653263857497091582930600146142569652609783855212594022686250251327968293246920100964892497895873, 737401725344941515063570399921823708367540153097191753245021216827402954944238761968251855748307409029353094245960937336994264373105136648072083845121176, 83570245013106181363124672741725527493059431403119815962118016771131892226396523522197539634512866006911007416312183355575777897804202897214341416608593103415981177, 30744076156111683116656431654039156733811930937933036445436002053447060196996891794053493295824538000013168265854036456595866155643857736560225610645961499868250687, 737631929697437237941828541802821248583139617951042885020483870792659317015019271939386602277283743896006456902328934432095237706427188815736855564142080, 83596332774231077019221061349240203146036462620887612362547099210139066035938589266687320282874177198519565418177320916703498845637849756469916746475970391477335040, 30753673401223364860908856796804487405024299368166359176756983802584875282812730306155210128543688817703668909228313697644201884120627659637693394591365769513780736, 349185309852718481750305979984454001946707428909314008260526084202687122228980998008036585788339769694122865071333452292656970789738880218132870454091624, 39573411130273228937312749831797391515953528998635594194732071636362548808498364827893543935932672804966577488367399964313045986398204789744515126183907978759865223, 0, 14558386963661013106946324223871618692879835763338394843010657769366210242710101028687632825294535532723472138745838964768295943663466925275463295884105208793883073, 83109400874157836187527680781604686936515414700732730926658386990137513586237413222060835564529163819649806006199105728988866076980452479899658813471592, 316149735133357869443766234940570336293007522986223908477239112384510014502338307456716067178962393032426174896129687992053005458698248356073079747144787804936, 507590155592191111115981847255866267456624291540872838048672867947069153244559671152504381441604834829780105683461127574960603434134066942638879767089721562037176, 187631056314202631516810641244758831361746293439643898280488149506761286588850794582951512006930416469956813286989183278482129991012603449274244136027921467099784, 1385790904660533437206833365068540083719226330944780898209411226041475848981310133263440462037218442222557435725683688075833283978108280979096, 5271574945955624875086647358011457334237718078885542776321005906772321372490805818717837775720616886981715620147711980501012323070377548718519042808, 8463709596035755047491662642694168417302936209302630683170733580111148108724181368822130820282607761165003352492385268834539728809018179332553419603329, 3128616176545240866731481645163472067775360676977955073228316729023826298474249304283823003838771013202644211540785745570354547635210096339090354469951, 83135331106665952756653458430350081275218824840714812759988951346665602787092384221906339460026721533183885149743238456197693116061965337655838054149793, 316248374228972699356882038192880447765694362976699987884551282940739538344172952369352501673575832035611435622477836990007184643867291827597595761224787804936, 507748524328035488225617491171217591201357523058584044912072059595639769717556240850457078730263084816906054317544086749893547363655265042785087514701862321358975, 187689597428261389955278460984264794049089462089123606568788878880031994542587903033404051653999810314624843018342827934960625747757089282018112067706641467099784, 39355182204266292494075271136413834340360618972032666363007406665569502706413143219512952821291929462775297073366240131122378968036772454637218984488287, 149707858547113963141249936261874270989144628992162171273061598961789615075297336435790802150899367290501260181710334234974005391288608101339259188881525498104, 240361533693043305641850281470245763355849045899678143675044686460843970790312723316079928134051353096902867972738655351028759662498876454343284623220959184955464, 256469079494933967806357142266555346851110530336452979793602545816646440235703431797707285604121337295805872632175659539240678201, 88849809176286042180089232830854690507974401451003969733051222359129250447528668235952954383769263807356003775787417383656534014350778888195495562238036312985976⟩
private theorem h54Chk_p55_init : h54InitVec = h54Chk_p55_0 := by decide
private theorem h54Step_p55_0 : runH54Schedule 11 9 h54Chk_p55_0 h54Seg0 = h54Chk_p55_1 := by decide
private theorem h54Step_p55_1 : runH54Schedule 11 9 h54Chk_p55_1 h54Seg1 = h54Chk_p55_2 := by decide
private theorem h54Step_p55_2 : runH54Schedule 11 9 h54Chk_p55_2 h54Seg2 = h54Chk_p55_3 := by decide
private theorem h54Step_p55_3 : runH54Schedule 11 9 h54Chk_p55_3 h54Seg3 = h54Chk_p55_4 := by decide
private theorem h54Step_p55_4 : runH54Schedule 11 9 h54Chk_p55_4 h54Seg4 = h54Chk_p55_5 := by decide
private theorem h54Step_p55_5 : runH54Schedule 11 9 h54Chk_p55_5 h54Seg5 = h54Chk_p55_6 := by decide
private theorem h54Step_p55_6 : runH54Schedule 11 9 h54Chk_p55_6 h54Seg6 = h54Chk_p55_7 := by decide
private theorem h54Step_p55_7 : runH54Schedule 11 9 h54Chk_p55_7 h54Seg7 = h54Chk_p55_8 := by decide
private theorem h54Step_p55_8 : runH54Schedule 11 9 h54Chk_p55_8 h54Seg8 = h54Chk_p55_9 := by decide
private theorem h54Step_p55_9 : runH54Schedule 11 9 h54Chk_p55_9 h54Seg9 = h54Chk_p55_10 := by decide
private theorem h54Step_p55_10 : runH54Schedule 11 9 h54Chk_p55_10 h54Seg10 = h54Chk_p55_11 := by decide
private theorem h54Step_p55_11 : runH54Schedule 11 9 h54Chk_p55_11 h54Seg11 = h54Chk_p55_12 := by decide
private theorem h54Step_p55_12 : runH54Schedule 11 9 h54Chk_p55_12 h54Seg12 = h54Chk_p55_13 := by decide
private theorem h54Run_eq_p55 : runH54 11 9 = h54Chk_p55_13 := by
  unfold runH54 h54EdgeSchedule
  rw [h54Chk_p55_init]
  simp only [runH54Schedule_append, h54Step_p55_0, h54Step_p55_1, h54Step_p55_2, h54Step_p55_3, h54Step_p55_4, h54Step_p55_5, h54Step_p55_6, h54Step_p55_7, h54Step_p55_8, h54Step_p55_9, h54Step_p55_10, h54Step_p55_11, h54Step_p55_12]

theorem h54_p_half_exact_mass :
    mass52 (runH54 1 1) = 2 ^ 130 :=
  h54_mass_conservation_universal 1 1

/-- Kernel-checked discharge of the `H_54` exact gap at `p = 1/2` (0 `#guard`, 0 VM trust!). -/
theorem h54_p_half_exact_stay_and_cross_gap :
    h54Gap 1 1 = -44048346544912417043202761606423595644343 := by
  unfold h54Gap h54Stay h54Cross
  rw [h54Run_eq_half]
  decide

theorem h54_p_half_refutes_bunkbed :
    h54Stay 1 1 < h54Cross 1 1 := by
  have h := h54_p_half_exact_stay_and_cross_gap
  unfold h54Gap at h
  omega

theorem h54_p_half_gap_tiny_relative_ratio :
    44048346544912417043202761606423595644343 * (4 * 10 ^ 37) < (2 ^ 130) ^ 2 := by
  decide

theorem h54_p_49_100_obeys_bunkbed :
    0 < h54Gap 49 51 := by
  unfold h54Gap h54Stay h54Cross
  rw [h54Run_eq_p49]
  decide

theorem h54_p_495_1000_obeys_bunkbed :
    0 < h54Gap 99 101 := by
  unfold h54Gap h54Stay h54Cross
  rw [h54Run_eq_p495]
  decide

theorem h54_p_545_1000_refutes_bunkbed :
    h54Gap 109 91 < 0 := by
  unfold h54Gap h54Stay h54Cross
  rw [h54Run_eq_p545]
  decide

theorem h54_p_55_100_obeys_bunkbed :
    0 < h54Gap 11 9 := by
  unfold h54Gap h54Stay h54Cross
  rw [h54Run_eq_p55]
  decide

/-- Exact `< 5.5%` phase-window sandwich `(0.495, 0.550)` enclosing `H_54`'s bunkbed refutation band. -/
theorem h54_narrow_phase_window_sandwich :
    0 < h54Gap 99 101 ∧ h54Gap 1 1 < 0 ∧ h54Gap 109 91 < 0 ∧ 0 < h54Gap 11 9 :=
  ⟨h54_p_495_1000_obeys_bunkbed,
   by rw [h54_p_half_exact_stay_and_cross_gap]; decide,
   h54_p_545_1000_refutes_bunkbed,
   h54_p_55_100_obeys_bunkbed⟩

-- -----------------------------------------------------------------------------
-- 2B. Lonely Runner k = 7, 1 <= v_i <= 10 (All 120 Subsets via 16 Rational Times)
-- -----------------------------------------------------------------------------

def lrWitnessPool16 : List (Nat × Nat) :=
  [(1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (1, 11),
   (1, 12), (2, 9), (3, 13), (3, 14), (4, 13), (5, 11), (5, 14), (6, 13)]

def lrSpeedOk (p q v : Nat) : Bool :=
  let r := (p * v) % q
  decide (q ≤ 8 * r ∧ q ≤ 8 * (q - r))

def lrSubsetOk (s : List Nat) (pq : Nat × Nat) : Bool :=
  s.all (lrSpeedOk pq.1 pq.2)

theorem lonelyRunner_pool_16_valid :
    lrWitnessPool16.length = 16 ∧
    lrWitnessPool16.all (fun pq => decide (1 ≤ pq.1 ∧ pq.1 < pq.2 ∧ pq.2 ≤ 14)) = true := by
  decide

theorem lonelyRunner_all_120_subsets_count :
    sumRange 4 (fun a1 =>
      let v1 := a1 + 1
      sumRange (5 - v1) (fun a2 =>
        let v2 := v1 + 1 + a2
        sumRange (6 - v2) (fun a3 =>
          let v3 := v2 + 1 + a3
          sumRange (7 - v3) (fun a4 =>
            let v4 := v3 + 1 + a4
            sumRange (8 - v4) (fun a5 =>
              let v5 := v4 + 1 + a5
              sumRange (9 - v5) (fun a6 =>
                let v6 := v5 + 1 + a6
                sumRange (10 - v6) (fun _ => 1))))))) = 120 := by
  decide

theorem lonelyRunner_120_pool_coverage :
    allRange 4 (fun a1 =>
      let v1 := a1 + 1
      allRange (5 - v1) (fun a2 =>
        let v2 := v1 + 1 + a2
        allRange (6 - v2) (fun a3 =>
          let v3 := v2 + 1 + a3
          allRange (7 - v3) (fun a4 =>
            let v4 := v3 + 1 + a4
            allRange (8 - v4) (fun a5 =>
              let v5 := v4 + 1 + a5
              allRange (9 - v5) (fun a6 =>
                let v6 := v5 + 1 + a6
                allRange (10 - v6) (fun a7 =>
                  let v7 := v6 + 1 + a7
                  lrWitnessPool16.any (lrSubsetOk [v1, v2, v3, v4, v5, v6, v7])))))))) = true := by
  decide

/-- Universal `LonelyRunner` theorem for all 7-runner speed sets in `{1..10}` (`q <= 14`). -/
theorem lonelyRunner_seven_le_10_universal (v1 v2 v3 v4 v5 v6 v7 : Nat)
    (h1 : 1 ≤ v1) (h12 : v1 < v2) (h23 : v2 < v3) (h34 : v3 < v4)
    (h45 : v4 < v5) (h56 : v5 < v6) (h67 : v6 < v7) (h7 : v7 ≤ 10) :
    ∃ p q, 1 ≤ p ∧ p < q ∧ q ≤ 14 ∧
      ∀ v, v ∈ [v1, v2, v3, v4, v5, v6, v7] →
        q ≤ 8 * ((p * v) % q) ∧ q ≤ 8 * (q - (p * v) % q) := by
  have c1 := allRange_sound lonelyRunner_120_pool_coverage (v1 - 1) (by omega)
  have e1 : v1 - 1 + 1 = v1 := by omega
  simp only [e1] at c1
  have c2 := allRange_sound c1 (v2 - v1 - 1) (by omega)
  have e2 : v1 + 1 + (v2 - v1 - 1) = v2 := by omega
  simp only [e2] at c2
  have c3 := allRange_sound c2 (v3 - v2 - 1) (by omega)
  have e3 : v2 + 1 + (v3 - v2 - 1) = v3 := by omega
  simp only [e3] at c3
  have c4 := allRange_sound c3 (v4 - v3 - 1) (by omega)
  have e4 : v3 + 1 + (v4 - v3 - 1) = v4 := by omega
  simp only [e4] at c4
  have c5 := allRange_sound c4 (v5 - v4 - 1) (by omega)
  have e5 : v4 + 1 + (v5 - v4 - 1) = v5 := by omega
  simp only [e5] at c5
  have c6 := allRange_sound c5 (v6 - v5 - 1) (by omega)
  have e6 : v5 + 1 + (v6 - v5 - 1) = v6 := by omega
  simp only [e6] at c6
  have c7 := allRange_sound c6 (v7 - v6 - 1) (by omega)
  have e7 : v6 + 1 + (v7 - v6 - 1) = v7 := by omega
  simp only [e7] at c7
  rcases List.any_eq_true.mp c7 with ⟨⟨p, q⟩, hpq_mem, hok⟩
  have hval := of_decide_eq_true (list_all_mem lonelyRunner_pool_16_valid.2 (p, q) hpq_mem)
  refine ⟨p, q, hval.1, hval.2.1, hval.2.2, ?_⟩
  intro v hv
  exact of_decide_eq_true (list_all_mem hok v hv)

-- =============================================================================
-- PILLAR 3 (U-3): SFT DIOPHANTINE PROBE SEPARATION LAW `(y+1)^k - y^k = 2^(k-1)`
-- =============================================================================

/-- Universal `k = 2` unique rational collision: `y = n / d = 1 / 2`. -/
theorem sft_k2_unique_rational_collision (n d : Nat) (hd : 0 < d) :
    (n + d) ^ 2 = n ^ 2 + 2 * d ^ 2 ↔ 2 * n = d := by
  have h1 : (n + d) ^ 2 = n * n + 2 * n * d + d * d := by grind
  have h2 : n ^ 2 + 2 * d ^ 2 = n * n + 2 * (d * d) := by grind
  rw [h1, h2]
  constructor
  · intro heq
    have hmul : 2 * n * d = d * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  · intro h2n
    have hmul : 2 * n * d = d * d := by rw [h2n]
    omega

/-- Concrete `k = 2` collision: `x = 1/4` and `x = 3/4` fold identically under `F(x^2)`. -/
theorem sft_k2_quarter_three_quarter_collide :
    let fold16 (x : Nat) : Nat := if 2 * x ≤ 16 then 2 * x else 2 * (16 - x)
    fold16 (1 ^ 2) = 2 ∧ fold16 (3 ^ 2) = 14 ∧
    ((1 + 2) ^ 2 - 1 ^ 2 = 2 * 2 ^ 2) := by
  decide

/-- Universal algebraic identity for `k = 3`: reduces `(n+d)^3 - n^3 = 4 d^3` to `(2n+d)^2 = 5 d^2`. -/
theorem sft_k3_algebraic_identity (n d : Int) :
    4 * ((n + d) ^ 3 - n ^ 3 - 4 * d ^ 3) = 3 * d * ((2 * n + d) ^ 2 - 5 * d ^ 2) := by
  grind

/-- Universal `k = 3` rational separation: `P_3(x) = F(x^3)` already has NO rational collisions! -/
theorem sft_k3_no_rational_collision (n d : Nat) (hd : 0 < d) :
    (n + d) ^ 3 ≠ n ^ 3 + 4 * d ^ 3 := by
  intro heq
  have hsq : (2 * n + d) * (2 * n + d) = 5 * (d * d) := by
    have h1 : 4 * (n + d) ^ 3 = 4 * (n ^ 3 + 4 * d ^ 3) := congrArg (4 * ·) heq
    have hmul : 3 * d * ((2 * n + d) * (2 * n + d)) = 3 * d * (5 * (d * d)) := by
      have hl : 4 * (n + d) ^ 3 = 4 * n ^ 3 + 12 * n ^ 2 * d + 12 * n * d ^ 2 + 4 * d ^ 3 := by grind
      have hr : 4 * (n ^ 3 + 4 * d ^ 3) = 4 * n ^ 3 + 16 * d ^ 3 := by grind
      grind
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3 * d) hmul
  exact five_not_square_nat (2 * n + d) d hd hsq

/-- Exact cleared-integer golden-ratio collision bracket `y_3 ∈ (61803/100000, 61804/100000)` for `k = 3`. -/
theorem sft_k3_golden_real_collision_bracket :
    let q : Int := 100000
    let p3 (n : Int) : Int := n ^ 2 + n * q - q ^ 2
    p3 61803 < 0 ∧ 0 < p3 61804 := by
  decide

/-- Universal `k = 4` factorization showing exact `d`-cancellation. -/
theorem sft_k4_factorization_identity (n d : Int) :
    (n + d) ^ 4 - n ^ 4 - 8 * d ^ 4 = d * ((2 * n + d) * ((n + d) ^ 2 + n ^ 2) - 8 * d ^ 3) := by
  grind

/-- Before cancelling `d`, `(n + d)^4 - n^4 ≡ 8 d^4 (mod 5)` has `5` solutions `(n, 0)` on `Fin 5 x Fin 5`. -/
theorem sft_k4_mod5_uncancelled_has_5_solutions :
    sumRange 5 (fun n => sumRange 5 (fun d =>
      if ((n + d) ^ 4 + 5 * 8 * d ^ 4 - n ^ 4) % 5 == (8 * d ^ 4) % 5 then 1 else 0)) = 5 := by
  decide

/-- After cancelling `d`, `(2n + d)((n + d)^2 + n^2) ≡ 8 d^3 (mod 5)` has UNIQUE solution `(0, 0)` (`5 -> 1`). -/
theorem sft_k4_mod5_cancelled_unique_zero :
    allRange 5 (fun n => allRange 5 (fun d =>
      (((2 * n + d) * ((n + d) ^ 2 + n ^ 2)) % 5 != (8 * d ^ 3) % 5) ||
      ((n == 0) && (d == 0)))) = true := by
  decide

/-- Universal mod-5 descent step for `k = 4`. -/
theorem sft_k4_mod5_forces_div5 (n d : Nat)
    (heq : (2 * n + d) * ((n + d) ^ 2 + n ^ 2) = 8 * d ^ 3) :
    n % 5 = 0 ∧ d % 5 = 0 := by
  have h1 : ((2 * n + d) * ((n + d) ^ 2 + n ^ 2)) % 5 = (8 * d ^ 3) % 5 := congrArg (· % 5) heq
  have hlhs : ((2 * n + d) * ((n + d) ^ 2 + n ^ 2)) % 5 =
      ((2 * (n % 5) + d % 5) * ((n % 5 + d % 5) ^ 2 + (n % 5) ^ 2)) % 5 := by
    have ha : (2 * n + d) % 5 = (2 * (n % 5) + d % 5) % 5 := by omega
    have hb : (n + d) % 5 = (n % 5 + d % 5) % 5 := by omega
    have hc : ((n + d) ^ 2 + n ^ 2) % 5 = ((n % 5 + d % 5) ^ 2 + (n % 5) ^ 2) % 5 := by
      rw [Nat.add_mod, Nat.pow_mod, hb, ← Nat.pow_mod, Nat.pow_mod n 2, ← Nat.add_mod]
    rw [Nat.mul_mod, ha, hc, ← Nat.mul_mod]
  have hrhs : (8 * d ^ 3) % 5 = (8 * (d % 5) ^ 3) % 5 := by
    rw [Nat.mul_mod, Nat.pow_mod d 3, ← Nat.mul_mod]
  have hmod : ((2 * (n % 5) + d % 5) * ((n % 5 + d % 5) ^ 2 + (n % 5) ^ 2)) % 5 =
      (8 * (d % 5) ^ 3) % 5 := by omega
  have h := allRange_sound (allRange_sound sft_k4_mod5_cancelled_unique_zero
    (n % 5) (Nat.mod_lt n (by decide))) (d % 5) (Nat.mod_lt d (by decide))
  simp [hmod] at h
  exact h

/-- Universal `5`-adic descent proving SFT's `k = 4` quartic probe has NO rational collisions. -/
theorem sft_k4_no_rational_collision (n d : Nat) (hd : 0 < d) :
    (n + d) ^ 4 ≠ n ^ 4 + 8 * d ^ 4 := by
  have hcore : ∀ d', ∀ n', 0 < d' → (2 * n' + d') * ((n' + d') ^ 2 + n' ^ 2) ≠ 8 * d' ^ 3 := by
    refine nat_strong_ind (P := fun d' => ∀ n', 0 < d' → (2 * n' + d') * ((n' + d') ^ 2 + n' ^ 2) ≠ 8 * d' ^ 3) ?_
    intro d' ih n' hd' heq
    have ⟨hn5, hd5⟩ := sft_k4_mod5_forces_div5 n' d' heq
    have hn_eq : n' = 5 * (n' / 5) := by omega
    have hd_eq : d' = 5 * (d' / 5) := by omega
    have hsub : (2 * (n' / 5) + (d' / 5)) * (((n' / 5) + (d' / 5)) ^ 2 + (n' / 5) ^ 2) =
        8 * (d' / 5) ^ 3 := by
      have h125 : 125 * ((2 * (n' / 5) + (d' / 5)) * (((n' / 5) + (d' / 5)) ^ 2 + (n' / 5) ^ 2)) =
          125 * (8 * (d' / 5) ^ 3) := by
        have hl : 125 * ((2 * (n' / 5) + (d' / 5)) * (((n' / 5) + (d' / 5)) ^ 2 + (n' / 5) ^ 2)) =
            (2 * (5 * (n' / 5)) + (5 * (d' / 5))) *
              (((5 * (n' / 5)) + (5 * (d' / 5))) ^ 2 + (5 * (n' / 5)) ^ 2) := by grind
        have hr : 125 * (8 * (d' / 5) ^ 3) = 8 * (5 * (d' / 5)) ^ 3 := by grind
        rw [hl, hr, ← hn_eq, ← hd_eq]
        exact heq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 125) h125
    exact ih (d' / 5) (by omega) (n' / 5) (by omega) hsub
  intro heq
  have hcancel : (2 * n + d) * ((n + d) ^ 2 + n ^ 2) = 8 * d ^ 3 := by
    have hmul : d * ((2 * n + d) * ((n + d) ^ 2 + n ^ 2)) = d * (8 * d ^ 3) := by
      have h1 : (n + d) ^ 4 = n ^ 4 + d * ((2 * n + d) * ((n + d) ^ 2 + n ^ 2)) := by grind
      grind
    exact Nat.eq_of_mul_eq_mul_left hd hmul
  exact hcore d n hd hcancel

/-- Exact real / cubic collision bracket `y_4 ∈ (69384/100000, 69385/100000)` breaking SFT's `k = 4` probe over `R`! -/
theorem sft_k4_cubic_real_collision_bracket :
    let q : Int := 100000
    let p4 (n : Int) : Int := 4 * n ^ 3 + 6 * n ^ 2 * q + 4 * n * q ^ 2 - 7 * q ^ 3
    p4 69384 < 0 ∧ 0 < p4 69385 := by
  decide

/-- Universal Rational Root Theorem denominator bound: `d ∣ k` for coprime solutions (`d > 0`). -/
theorem sft_rrt_denom_divides_k (k n d : Nat) (hk : 2 ≤ k) (hd : 0 < d) (hcop : Nat.gcd d n = 1)
    (heq : (n + d) ^ k = n ^ k + 2 ^ (k - 1) * d ^ k) : d ∣ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases binomial_mod_d_sq m n d with ⟨q, hbin⟩
  rw [hbin] at heq
  have hm_pos : 1 ≤ m := by omega
  have hd_eq : (m + 1) * n ^ m * d + d * d * q = 2 ^ m * d ^ (m + 1) := by
    have hsub : (m + 1) - 1 = m := by omega
    rw [hsub] at heq
    omega
  have hd_pow : d ^ (m + 1) = d * d * d ^ (m - 1) := by
    have h1 : m + 1 = (m - 1) + 2 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ]
    grind
  have hdvd_d2 : d * d ∣ (m + 1) * n ^ m * d := by
    refine ⟨2 ^ m * d ^ (m - 1) - q, ?_⟩
    have hge : d * d * q ≤ 2 ^ m * d ^ (m + 1) := by omega
    rw [hd_pow] at hge hd_eq
    have hdd : 0 < d * d := Nat.mul_pos hd hd
    have hle : d * d * q ≤ d * d * (2 ^ m * d ^ (m - 1)) := by grind
    have hge2 : q ≤ 2 ^ m * d ^ (m - 1) := Nat.le_of_mul_le_mul_left hle hdd
    have hsub_mul : d * d * (2 ^ m * d ^ (m - 1) - q) = d * d * (2 ^ m * d ^ (m - 1)) - d * d * q :=
      Nat.mul_sub_left_distrib (d * d) (2 ^ m * d ^ (m - 1)) q
    rw [hsub_mul]
    grind
  have hdvd_prod : d ∣ n ^ m * (m + 1) := by
    rcases hdvd_d2 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : (n ^ m * (m + 1)) * d = (d * t) * d := by grind
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  exact nat_gcd_coprime_dvd_mul_left (nat_coprime_pow_right hcop m) hdvd_prod

/-- Universal Rational Root Theorem numerator bound: `n ∣ (2^(k-1) - 1)`. -/
theorem sft_rrt_numer_divides_pow2_sub_1 (k n d : Nat) (hk : 2 ≤ k) (hcop : Nat.gcd n d = 1)
    (heq : (n + d) ^ k = n ^ k + 2 ^ (k - 1) * d ^ k) : n ∣ (2 ^ (k - 1) - 1) := by
  rcases binomial_mod_n k n d with ⟨q, hbin⟩
  rw [hbin] at heq
  have hp2 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
  have hpow_n : n ^ k = n * n ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hk1, Nat.pow_succ]
    exact Nat.mul_comm _ _
  have hdvd_prod : n ∣ d ^ k * (2 ^ (k - 1) - 1) := by
    have hdiff : d ^ k * (2 ^ (k - 1) - 1) = 2 ^ (k - 1) * d ^ k - d ^ k := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm]
    refine ⟨q - n ^ (k - 1), ?_⟩
    have hge : n * n ^ (k - 1) ≤ n * q := by
      have : n ^ k + d ^ k ≤ n ^ k + 2 ^ (k - 1) * d ^ k := by
        have := Nat.mul_le_mul_right (d ^ k) hp2
        omega
      omega
    rw [hdiff]
    have hsub_n : n * (q - n ^ (k - 1)) = n * q - n * n ^ (k - 1) :=
      Nat.mul_sub_left_distrib n q (n ^ (k - 1))
    rw [hsub_n, ← hpow_n]
    omega
  exact nat_gcd_coprime_dvd_mul_left (nat_coprime_pow_right hcop k) hdvd_prod

/-- Kernel check of all `253` RRT candidates `(k, d, n)` across `3 <= k <= 40`. -/
theorem sft_k3_to_40_rrt_candidate_sweep :
    allRange 38 (fun idx =>
      let k := idx + 3
      let C := 2 ^ (k - 1) - 1
      allRange k (fun d0 =>
        let d := d0 + 1
        if k % d == 0 then
          allRange d (fun n0 =>
            let n := n0 + 1
            if C % n == 0 then
              (n + d) ^ k != n ^ k + 2 ^ (k - 1) * d ^ k
            else true)
        else true)) = true := by
  decide

private theorem nat_pow_pos {g : Nat} (hg : 0 < g) : ∀ k, 0 < g ^ k
  | 0 => by simp
  | m + 1 => Nat.mul_pos (nat_pow_pos hg m) hg

/-- Universal infinite-domain theorem: NO rational `y = n / d ∈ (0, 1]` collides for ANY `k ∈ [3, 40]`! -/
theorem sft_k3_to_40_no_rational_collision_universal (k : Nat) (hk3 : 3 ≤ k) (hk40 : k ≤ 40)
    (n d : Nat) (hn : 0 < n) (hnd : n ≤ d) :
    (n + d) ^ k ≠ n ^ k + 2 ^ (k - 1) * d ^ k := by
  intro heq
  let g := Nat.gcd n d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n d
  have hgd : g ∣ d := Nat.gcd_dvd_right n d
  let n' := n / g
  let d' := d / g
  have hn_eq : n = g * n' := (Nat.mul_div_cancel' hgn).symm
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' hgd).symm
  have hcop : Nat.gcd n' d' = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hn
  have hcop_symm : Nat.gcd d' n' = 1 := by rw [Nat.gcd_comm]; exact hcop
  have hn'_pos : 0 < n' := Nat.div_gcd_pos_of_pos_left d hn
  have hd'_pos : 0 < d' := Nat.div_gcd_pos_of_pos_right n (by omega)
  have hnd' : n' ≤ d' := Nat.div_le_div_right hnd
  have heq' : (n' + d') ^ k = n' ^ k + 2 ^ (k - 1) * d' ^ k := by
    have hgk_pos : 0 < g ^ k := nat_pow_pos hg_pos k
    have hmul : g ^ k * ((n' + d') ^ k) = g ^ k * (n' ^ k + 2 ^ (k - 1) * d' ^ k) := by
      have h1 : g ^ k * (n' + d') ^ k = (g * (n' + d')) ^ k := (Nat.mul_pow g (n' + d') k).symm
      have h2 : g * (n' + d') = n + d := by rw [Nat.mul_add, ← hn_eq, ← hd_eq]
      have h3 : g ^ k * n' ^ k = n ^ k := by rw [← Nat.mul_pow, ← hn_eq]
      have h4 : g ^ k * (2 ^ (k - 1) * d' ^ k) = 2 ^ (k - 1) * d ^ k := by
        rw [Nat.mul_left_comm, ← Nat.mul_pow, ← hd_eq]
      rw [h1, h2, Nat.mul_add, h3, h4]
      exact heq
    exact Nat.eq_of_mul_eq_mul_left hgk_pos hmul
  have hd_dvd : d' ∣ k := sft_rrt_denom_divides_k k n' d' (by omega) hd'_pos hcop_symm heq'
  have hn_dvd : n' ∣ (2 ^ (k - 1) - 1) := sft_rrt_numer_divides_pow2_sub_1 k n' d' (by omega) hcop heq'
  have hd_le_k : d' ≤ k := Nat.le_of_dvd (by omega) hd_dvd
  have hchk1 := allRange_sound sft_k3_to_40_rrt_candidate_sweep (k - 3) (by omega)
  have hk_eq : k - 3 + 3 = k := by omega
  simp only [hk_eq] at hchk1
  have hchk2 := allRange_sound hchk1 (d' - 1) (by omega)
  have hd'_eq : d' - 1 + 1 = d' := by omega
  have hkd_mod : k % d' = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  simp only [hd'_eq, hkd_mod, beq_self_eq_true, ↓reduceIte] at hchk2
  have hchk3 := allRange_sound hchk2 (n' - 1) (by omega)
  have hn'_eq : n' - 1 + 1 = n' := by omega
  have hcn_mod : (2 ^ (k - 1) - 1) % n' = 0 := Nat.mod_eq_zero_of_dvd hn_dvd
  simp only [hn'_eq, hcn_mod, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hchk3
  exact hchk3 heq'

/-- Universal IVT endpoint sign-change: for EVERY `k >= 2`, `1 < 2^(k-1) < 2^k - 1`, forcing a real collision in `(0, 1)`. -/
theorem sft_ivt_endpoints_universal (k : Nat) (hk : 2 ≤ k) :
    (0 + 1) ^ k < 0 ^ k + 2 ^ (k - 1) ∧ (1 + 1) ^ k > 1 ^ k + 2 ^ (k - 1) := by
  have hk1 : k = (k - 1) + 1 := by omega
  have hp2 : 2 ≤ 2 ^ (k - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have h0k : 0 ^ k = 0 := Nat.zero_pow (by omega)
  have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by conv => lhs; rw [hk1, Nat.pow_succ]
  simp only [Nat.zero_add, Nat.one_pow, h0k, Nat.zero_add]
  constructor
  · omega
  · show 1 + 2 ^ (k - 1) < 2 ^ k
    omega

end Space8E8H54Bell5Sft
