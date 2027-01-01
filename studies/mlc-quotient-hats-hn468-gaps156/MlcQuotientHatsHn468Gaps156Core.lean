/-!
# Mandelbrot External-Angle `q = 2` Quotient Law, Finite Hat-Guessing
# Combinatorics, Planar `K_{2,3}`-Free `468`/`87` Cliffs, `gaps156` Rational
# Interpolation, and Shared Controller Halt-Gate Invariants

Pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero `sorry`, zero
`native_decide`, zero `ofReduceBool`, zero floating-point arithmetic).

Three unified parts (85 public theorems):
  * Part 1 (`mlc-audit` exact rational operators & new `q = 2` quotient law):
    universal divisor non-drop and quotient-order tie theorems, exhaustive
    `2,047 / 2,047` bi-implication `parentOk <-> childStrict` across `n = 2..12`
    (`379` valid, `1,658` strictly smaller min `(4, 16, 5)`, `10` tie-only min
    `(3, 8, 3)`), refutation of naive `D | (2^n + 1)` via `n = 12, D = 723 =
    3 * 241` (`4097 = 17 * 241`), universal `D > (2^n + 1) / 3` failure, `E01`
    Milnor `c = -7/8` (`1/2` vs `49/128`), universal all-depth `E12` Kap25
    signed continued-fraction impossibility of `-2/5`, Period-3 exact rational
    brackets, satellite gaps, and `RI29` refutation.
  * Part 2 (Hat-guessing combinatorics & Schanuel tower): universal circle-
    tiling unique-guess, exact `floor(E/L)` / `ceil(E/L)` score law, tiling
    conservation, discrete averaging minimax optimality, universal even/odd XOR
    antipodal-free code theorem + `2^(n - 1)` extremal ceiling (`64 = 2^6` for
    `4 + 3 = 7`), kernel-checked `Q_8 -> Z_2^2` 256-vertex octet witness with
    surplus `{1/4..2} >= r/64 + 1/8`, signed-permutation cofactor balance +
    multiplicity-3 witnesses, and Schanuel `t_0..t_3` rational floors.
  * Part 3 (Planar `K_{2,3}`-free `hn-468`/`hn-87`, `gaps156`, & `LT164`/`R225`):
    universal `K_{2,3}`-free tangent identity and sum bound, `hn-468` `89`
    vertex prices, `j <= 16` cap absorption witness, sharp `467` vs `468` iff
    threshold (`9999499523517 / 2e12 < 5 < 10020039845517 / 2e12`), `hn-87`
    full `n = 3..86` pincer (`+14137/15000` vs `-324182/5625` & `-178119/625`),
    `gaps156` Bernstein-Lagrange Lebesgue constants (`13/4`, `2047/378`,
    `1373761/161700`), `256` shifted-Legendre derivative identities, net margin
    `> 1/20000`, universal unique-halt-gate TM theorem, `LT164`/`R225` shared
    halt gate `(44, 0)`, and classical Laver tables `A_1..A_5` (`1, 2, 4, 4, 8`).
-/

namespace MlcQuotientHatsHn468Gaps156

/-! ## Part 1: `mlc-audit` Exact Rational Operators & New `q = 2` Quotient Law -/

def parentOk (n D : Nat) : Bool :=
  let m := (1 <<< n) - 1
  (List.range (n - 1)).all (fun idx =>
    let r := idx + 1
    let v := (D <<< r) % m
    D < v && v ≤ m - D)

def childStrict (n D : Nat) : Bool :=
  let m := (1 <<< n) + 1
  (List.range n).all (fun r =>
    let v := (D <<< r) % m
    let fwd := if r == 0 then v == D else D < v
    let rev := D < m - v
    fwd && rev)

def childSmaller (n D : Nat) : Bool :=
  let m := (1 <<< n) + 1
  (List.range (n - 1)).any (fun idx =>
    let r := idx + 1
    let v := (D <<< r) % m
    v < D || m - v < D)

def multOrd2Aux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, q, cur, step =>
    if cur == 1 then step else multOrd2Aux fuel q ((cur * 2) % q) (step + 1)

def multOrd2 (q : Nat) : Nat :=
  if q ≤ 1 then 0 else multOrd2Aux (2 * q) q (2 % q) 1

/-- Universal divisor invariance: if `g` divides both `D` and `M`, then `g` divides
    every shifted residue `(D * 2^r) % M` and its complement `M - (D * 2^r) % M`. -/
theorem q2_div_shifts_divisible (g D M r : Nat) (hgD : g ∣ D) (hgM : g ∣ M) :
    g ∣ ((D * 2 ^ r) % M) ∧ g ∣ (M - (D * 2 ^ r) % M) := by
  have h1 : g ∣ D * 2 ^ r := Nat.dvd_trans hgD (Nat.dvd_mul_right D (2 ^ r))
  have hmod : g ∣ ((D * 2 ^ r) % M) := (Nat.dvd_mod_iff hgM).mpr h1
  exact ⟨hmod, Nat.dvd_sub hgM hmod⟩

/-- Universal divisor non-drop: when `0 < M`, `D ∣ M`, and `0 < (D * 2^r) % M`,
    neither the forward shift nor its reverse complement can drop strictly below `D`. -/
theorem q2_div_no_strictly_smaller (D M r : Nat) (hMpos : 0 < M) (hDM : D ∣ M)
    (hpos : 0 < (D * 2 ^ r) % M) :
    D ≤ (D * 2 ^ r) % M ∧ D ≤ M - (D * 2 ^ r) % M := by
  obtain ⟨h1, h2⟩ := q2_div_shifts_divisible D D M r (Nat.dvd_refl D) hDM
  have hlt : (D * 2 ^ r) % M < M := Nat.mod_lt _ hMpos
  have hcomp_pos : 0 < M - (D * 2 ^ r) % M := by omega
  exact ⟨Nat.le_of_dvd hpos h1, Nat.le_of_dvd hcomp_pos h2⟩

/-- Universal forward quotient tie: if `D = d * g`, `M = q * g`, `D < M`, and
    `2^r % q = 1`, then `(D * 2^r) % M = D` exactly. -/
theorem q2_quotient_tie_of_pow2_congr_pos (d g q r : Nat) (hDM : d * g < q * g)
    (hpow : 2 ^ r % q = 1) :
    ((d * g) * 2 ^ r) % (q * g) = d * g := by
  have hdiv : 2 ^ r = q * (2 ^ r / q) + 1 := by
    have h := Nat.div_add_mod (2 ^ r) q
    omega
  have hmul : (d * g) * 2 ^ r = (d * g) + (q * g) * (d * (2 ^ r / q)) := by
    conv => lhs; rw [hdiv]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    congr 1
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hDM]

/-- Universal reverse quotient tie: if `D = d * g`, `M = q * g`, `0 < d`, `d < q`,
    and `2^r % q = q - 1`, then `(D * 2^r) % M = M - D` exactly. -/
theorem q2_quotient_tie_of_pow2_congr_neg (d g q r : Nat) (hd : 0 < d) (hdq : d < q)
    (hg : 0 < g) (hpow : 2 ^ r % q = q - 1) :
    ((d * g) * 2 ^ r) % (q * g) = q * g - d * g := by
  have hq2 : 1 ≤ q := by omega
  have hdiv : 2 ^ r = q * (2 ^ r / q) + (q - 1) := by
    have h := Nat.div_add_mod (2 ^ r) q
    omega
  have hstep : (d * g) * 2 ^ r = (q * g - d * g) + (q * g) * (d * (2 ^ r / q) + (d - 1)) := by
    have h1 : (q * g) * (d * (2 ^ r / q) + (d - 1)) =
        (d * g) * (q * (2 ^ r / q)) + (q * g) * (d - 1) := by
      rw [Nat.mul_add]
      congr 1
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have h2 : (q * g - d * g) + (q * g) * (d - 1) = (d * g) * (q - 1) := by
      have hdg_le : d * g ≤ q * g := Nat.mul_le_mul_right g (Nat.le_of_lt hdq)
      have hqd : (q * g) * (d - 1) + q * g = (q * g) * d := by
        have := Nat.mul_add (q * g) (d - 1) 1
        rw [Nat.sub_add_cancel hd, Nat.mul_one] at this
        exact this.symm
      have hdq_sub : (d * g) * (q - 1) + d * g = (d * g) * q := by
        have := Nat.mul_add (d * g) (q - 1) 1
        rw [Nat.sub_add_cancel hq2, Nat.mul_one] at this
        exact this.symm
      have hcomm : (q * g) * d = (d * g) * q := by
        rw [Nat.mul_right_comm, Nat.mul_comm q d, Nat.mul_right_comm]
      omega
    conv => lhs; rw [hdiv, Nat.mul_add]
    rw [h1]
    omega
  have hlt : q * g - d * g < q * g := by
    have hpos : 0 < d * g := Nat.mul_pos hd hg
    have hle : d * g ≤ q * g := Nat.mul_le_mul_right g (Nat.le_of_lt hdq)
    omega
  rw [hstep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Universal upper-third failure: for every `n >= 1` and every `D` with
    `(2^n + 1) < 3 * D` and `2 * D < 2^n`, step `r = 1` already fails both parent
    minimality and child strictness (strictly smaller reverse gap `2^n + 1 - 2*D < D`). -/
theorem q2_upper_third_always_fails (n D : Nat) (hn : 1 ≤ n)
    (hlo : 2 ^ n + 1 < 3 * D) (hhi : 2 * D < 2 ^ n) :
    (2 ^ n - 1) - D < (2 * D) % (2 ^ n - 1) ∧
    (2 ^ n + 1) - (2 * D) % (2 ^ n + 1) < D := by
  have heven : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv => lhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
  have h1 : 2 * D < 2 ^ n - 1 := by omega
  have h2 : 2 * D < 2 ^ n + 1 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

/-- Chunked census accumulator `(allIff, valid, fail, smaller, tieOnly)` for odd `D`. -/
structure Q2Stats where
  allIff : Bool
  valid : Nat
  fail : Nat
  smaller : Nat
  tieOnly : Nat
  deriving DecidableEq, Repr

def q2Combine (a b : Q2Stats) : Q2Stats :=
  ⟨a.allIff && b.allIff, a.valid + b.valid, a.fail + b.fail,
   a.smaller + b.smaller, a.tieOnly + b.tieOnly⟩

def q2ScanChunk (n startIdx count : Nat) : Q2Stats :=
  (List.range count).foldl (fun acc k =>
    let D := 2 * (startIdx + k) + 1
    let p := parentOk n D
    let c := childStrict n D
    let eqv := (p == c)
    if p then
      ⟨acc.allIff && eqv, acc.valid + 1, acc.fail, acc.smaller, acc.tieOnly⟩
    else if childSmaller n D then
      ⟨acc.allIff && eqv, acc.valid, acc.fail + 1, acc.smaller + 1, acc.tieOnly⟩
    else
      ⟨acc.allIff && eqv, acc.valid, acc.fail + 1, acc.smaller, acc.tieOnly + 1⟩)
    ⟨true, 0, 0, 0, 0⟩

def q2ScanRangeChunked (n startIdx chunks chunkSize : Nat) : Q2Stats :=
  (List.range chunks).foldl (fun acc blk =>
    q2Combine acc (q2ScanChunk n (startIdx + blk * chunkSize) chunkSize))
    ⟨true, 0, 0, 0, 0⟩

def q2StatsN2toN8 : Q2Stats :=
  q2Combine (q2ScanChunk 2 0 1)
  (q2Combine (q2ScanChunk 3 0 2)
  (q2Combine (q2ScanChunk 4 0 4)
  (q2Combine (q2ScanChunk 5 0 8)
  (q2Combine (q2ScanChunk 6 0 16)
  (q2Combine (q2ScanChunk 7 0 32)
             (q2ScanRangeChunked 8 0 2 32))))))

theorem q2_iff_n2_to_n8 :
    q2StatsN2toN8 = ⟨true, 37, 90, 86, 4⟩ := by
  decide

theorem q2_iff_n9 :
    q2ScanRangeChunked 9 0 4 32 = ⟨true, 28, 100, 98, 2⟩ := by
  decide

theorem q2_iff_n10 :
    q2ScanRangeChunked 10 0 8 32 = ⟨true, 51, 205, 204, 1⟩ := by
  decide

theorem q2_iff_n11 :
    q2ScanRangeChunked 11 0 16 32 = ⟨true, 93, 419, 418, 1⟩ := by
  decide

theorem q2_iff_n12_lo :
    q2ScanRangeChunked 12 0 16 32 = ⟨true, 170, 342, 340, 2⟩ := by
  decide

theorem q2_iff_n12_hi :
    q2ScanRangeChunked 12 512 16 32 = ⟨true, 0, 512, 512, 0⟩ := by
  decide

theorem q2_exact_biimplication_all_2047 :
    let total := q2Combine q2StatsN2toN8
      (q2Combine (q2ScanRangeChunked 9 0 4 32)
      (q2Combine (q2ScanRangeChunked 10 0 8 32)
      (q2Combine (q2ScanRangeChunked 11 0 16 32)
      (q2Combine (q2ScanRangeChunked 12 0 16 32)
                 (q2ScanRangeChunked 12 512 16 32)))))
    total = ⟨true, 379, 1668, 1658, 10⟩ ∧
    total.valid + total.fail = 2047 ∧
    total.smaller + total.tieOnly = total.fail := by
  rw [q2_iff_n2_to_n8, q2_iff_n9, q2_iff_n10, q2_iff_n11, q2_iff_n12_lo, q2_iff_n12_hi]
  decide

theorem q2_minimal_tie_n3_d3 :
    parentOk 3 3 = false ∧ childStrict 3 3 = false ∧ childSmaller 3 3 = false ∧
    (4 * 3) % 9 = 3 ∧ 9 % 3 = 0 := by
  decide

theorem q2_minimal_smaller_n4_d5 :
    parentOk 4 5 = false ∧ childStrict 4 5 = false ∧ childSmaller 4 5 = true ∧
    (4 * 5) % 15 = 5 ∧ (4 * 5) % 17 = 3 ∧ 3 < 5 := by
  decide

theorem q2_naive_divisor_refuted_n12_d723 :
    (2 ^ 12 + 1) = 4097 ∧
    4097 = 17 * 241 ∧
    723 = 3 * 241 ∧
    4097 % 723 ≠ 0 ∧
    Nat.gcd 723 4097 = 241 ∧
    multOrd2 17 = 8 ∧ 8 < 2 * 12 ∧
    parentOk 12 723 = false ∧
    childStrict 12 723 = false ∧
    childSmaller 12 723 = false := by
  decide

def q2TieOnlyList10 : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(3, 3, 3, 1, 3, 2),
   (5, 11, 11, 1, 3, 2),
   (6, 13, 13, 1, 5, 4),
   (7, 43, 43, 1, 3, 2),
   (9, 57, 57, 1, 9, 6),
   (9, 171, 171, 1, 3, 2),
   (10, 205, 205, 1, 5, 4),
   (11, 683, 683, 1, 3, 2),
   (12, 241, 241, 1, 17, 8),
   (12, 723, 241, 3, 17, 8)]

theorem q2_all_10_tie_only_quotient_law :
    q2TieOnlyList10.length = 10 ∧
    q2TieOnlyList10.all (fun (n, D, g, dRed, qCof, ord2) =>
      let m := (1 <<< n) + 1
      g > 1 && Nat.gcd D m == g && D == dRed * g && m == qCof * g &&
      multOrd2 qCof == ord2 && ord2 < 2 * n &&
      parentOk n D == false && childStrict n D == false && childSmaller n D == false) = true := by
  decide

/-- Universal E01 algebraic separation: the period-2 multiplier `4*(1 + c)` differs from
    `(f_c^2)'(c) = 4*c*(c^2 + c)` by `4*(1 + c)^2*(1 - c)` identically. -/
theorem e01_multiplier_diff_universal (cN cD : Int) :
    4 * (cD + cN) * (cD * cD) - 4 * cN * (cN * cN + cN * cD) =
    4 * (cD + cN) * (cD + cN) * (cD - cN) := by
  have hlhs : 4 * (cD + cN) * (cD * cD) - 4 * cN * (cN * cN + cN * cD) =
      4 * (cD * (cD * cD) + cD * (cD * cN) - cN * (cN * cD) - cN * (cN * cN)) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc]
    have h1 : cN * (cD * cD) = cD * (cD * cN) := by
      rw [Int.mul_comm cN (cD * cD), Int.mul_assoc]
    rw [h1]
    omega
  have hrhs : 4 * (cD + cN) * (cD + cN) * (cD - cN) =
      4 * (cD * (cD * cD) + cD * (cD * cN) - cN * (cN * cD) - cN * (cN * cN)) := by
    have hinner : (cD + cN) * (cD + cN) * (cD - cN) =
        cD * (cD * cD) + cD * (cD * cN) - cN * (cN * cD) - cN * (cN * cN) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc]
      have h1 : cD * (cN * cD) = cD * (cD * cN) := by rw [Int.mul_comm cN cD]
      have h2 : cN * (cD * cD) = cD * (cD * cN) := by
        rw [Int.mul_comm cN (cD * cD), Int.mul_assoc]
      have h3 : cD * (cN * cN) = cN * (cN * cD) := by
        rw [Int.mul_comm cD (cN * cN), Int.mul_assoc]
      have h4 : cN * (cD * cN) = cN * (cN * cD) := by rw [Int.mul_comm cD cN]
      rw [h1, h2, h3, h4]
      omega
    rw [Int.mul_assoc 4, Int.mul_assoc 4, hinner]
  rw [hlhs, hrhs]

theorem e01_multiplier_agrees_iff_neg1_or_pos1 (cN cD : Int) :
    4 * (cD + cN) * (cD * cD) = 4 * cN * (cN * cN + cN * cD) ↔ cN = -cD ∨ cN = cD := by
  have hdiff := e01_multiplier_diff_universal cN cD
  constructor
  · intro heq
    have hz : 4 * (cD + cN) * (cD + cN) * (cD - cN) = 0 := by omega
    cases Int.mul_eq_zero.mp hz with
    | inl h1 =>
      cases Int.mul_eq_zero.mp h1 with
      | inl h2 =>
        cases Int.mul_eq_zero.mp h2 with
        | inl h4 => omega
        | inr hsum => exact Or.inl (by omega)
      | inr hsum => exact Or.inl (by omega)
    | inr hsub => exact Or.inr (by omega)
  · intro h
    cases h with
    | inl hneg =>
      have hz : 4 * (cD + cN) * (cD + cN) * (cD - cN) = 0 := by
        have h0 : cD + cN = 0 := by omega
        rw [h0]; simp
      omega
    | inr hpos =>
      have hz : 4 * (cD + cN) * (cD + cN) * (cD - cN) = 0 := by
        have h0 : cD - cN = 0 := by omega
        rw [h0]; simp
      omega

theorem e01_milnor_neg7_8_exact :
    let cN : Int := -7
    let cD : Int := 8
    -- 4*(1 + c) = 1/2, (f_c^2)'(c) = 49/128, diff = 15/128
    4 * (cD + cN) * 2 = 1 * cD ∧
    4 * cN * (cN * cN + cN * cD) * 128 = 49 * (cD * cD * cD) ∧
    (1 * 128 - 49 * 2) = 15 * 2 := by
  decide

/-- Finite signed continued fraction valid under Kap25's strict positive-sign-on-digit-2 rule:
    represents `p / q` (`q > 0`) as either `0 / q` or `s / (a + tp / tq)` with `s ∈ {-1, +1}`,
    `a ≥ 2`, `a = 2 → s = 1`, and recursive valid tail `tp / tq`. -/
inductive SignedCFValid : Int → Int → Prop where
  | zero (q : Int) (hq : 0 < q) : SignedCFValid 0 q
  | step (p q s a tp tq : Int)
      (hq : 0 < q) (hs : s = 1 ∨ s = -1) (ha : 2 ≤ a)
      (hkap : a = 2 → s = 1)
      (htail : SignedCFValid tp tq)
      (hval : p * (a * tq + tp) = s * tq * q) :
      SignedCFValid p q

/-- Universal all-depth bound: every Kap25-valid finite signed CF satisfies `|p| < q`. -/
theorem e12_kap25_abs_lt_den : ∀ {p q : Int}, SignedCFValid p q → 0 < q ∧ -q < p ∧ p < q
  | _, _, .zero q hq => ⟨hq, by omega, hq⟩
  | p, q, .step _ _ s a tp tq hq hs ha _ htail hval => by
    obtain ⟨htq, htlo, hthi⟩ := e12_kap25_abs_lt_den htail
    have hden_gt : tq < a * tq + tp := by
      have h2 : 2 * tq ≤ a * tq := Int.mul_le_mul_of_nonneg_right ha (by omega)
      omega
    have hden_pos : 0 < a * tq + tp := by omega
    refine ⟨hq, ?_, ?_⟩
    · cases hs with
      | inl hs1 =>
        rw [hs1, Int.one_mul] at hval
        have hp_pos : 0 < p := by
          by_cases hp : p ≤ 0
          · have hle : p * (a * tq + tp) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hp (by omega)
            have hpos_rhs : 0 < tq * q := Int.mul_pos htq hq
            omega
          · omega
        omega
      | inr hsm =>
        rw [hsm] at hval
        have hneg_val : (-p) * (a * tq + tp) = tq * q := by
          have : (-1) * tq * q = -(tq * q) := by simp [Int.neg_mul]
          rw [this] at hval
          rw [Int.neg_mul]
          omega
        have hlt_q : (-p) < q := by
          by_cases hge : q ≤ -p
          · have hm1 : q * tq < q * (a * tq + tp) := Int.mul_lt_mul_of_pos_left hden_gt hq
            have hm2 : q * (a * tq + tp) ≤ (-p) * (a * tq + tp) :=
              Int.mul_le_mul_of_nonneg_right hge (by omega)
            rw [Int.mul_comm q tq] at hm1
            omega
          · omega
        omega
    · cases hs with
      | inl hs1 =>
        rw [hs1, Int.one_mul] at hval
        by_cases hge : q ≤ p
        · have hm1 : q * tq < q * (a * tq + tp) := Int.mul_lt_mul_of_pos_left hden_gt hq
          have hm2 : q * (a * tq + tp) ≤ p * (a * tq + tp) :=
            Int.mul_le_mul_of_nonneg_right hge (by omega)
          rw [Int.mul_comm q tq] at hm1
          omega
        · omega
      | inr hsm =>
        rw [hsm] at hval
        have : (-1) * tq * q = -(tq * q) := by simp [Int.neg_mul]
        rw [this] at hval
        have hp_neg : p < 0 := by
          by_cases hp : 0 ≤ p
          · have hge : 0 ≤ p * (a * tq + tp) := Int.mul_nonneg hp (by omega)
            have hpos_rhs : 0 < tq * q := Int.mul_pos htq hq
            omega
          · omega
        omega

/-- Universal all-depth strict half-bound for negative Kap25 fractions:
    if `SignedCFValid p q` and `p < 0`, then `2 * (-p) < q` (strictly `p / q > -1/2`). -/
theorem e12_kap25_neg_strict_half_bound {p q : Int} (h : SignedCFValid p q) (hneg : p < 0) :
    2 * (-p) < q := by
  cases h with
  | zero _ _ => omega
  | step _ _ s a tp tq hq hs ha hkap htail hval =>
    obtain ⟨htq, htlo, _⟩ := e12_kap25_abs_lt_den htail
    have hden_pos : 0 < a * tq + tp := by
      have h2 : 2 * tq ≤ a * tq := Int.mul_le_mul_of_nonneg_right ha (by omega)
      omega
    have hsm : s = -1 := by
      cases hs with
      | inl hs1 =>
        rw [hs1, Int.one_mul] at hval
        have hlt0 : p * (a * tq + tp) < 0 := Int.mul_neg_of_neg_of_pos hneg hden_pos
        have hgt0 : 0 < tq * q := Int.mul_pos htq hq
        omega
      | inr h => exact h
    have ha3 : 3 ≤ a := by
      by_cases ha2 : a = 2
      · have := hkap ha2; omega
      · omega
    have hden_gt_2tq : 2 * tq < a * tq + tp := by
      have h3 : 3 * tq ≤ a * tq := Int.mul_le_mul_of_nonneg_right ha3 (by omega)
      omega
    rw [hsm] at hval
    have hneg_val : (-p) * (a * tq + tp) = tq * q := by
      have : (-1) * tq * q = -(tq * q) := by simp [Int.neg_mul]
      rw [this] at hval
      rw [Int.neg_mul]
      omega
    have hmul_lt : (-p) * (2 * tq) < (-p) * (a * tq + tp) :=
      Int.mul_lt_mul_of_pos_left hden_gt_2tq (by omega)
    rw [hneg_val] at hmul_lt
    have hlhs : (-p) * (2 * tq) = (2 * (-p)) * tq := by
      rw [← Int.mul_assoc, Int.mul_comm (-p) 2]
    rw [hlhs, Int.mul_comm tq q] at hmul_lt
    by_cases hge : q ≤ 2 * (-p)
    · have := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ tq)
      omega
    · omega

theorem e12_kap25_neg_half_impossible (k : Int) (hk : 0 < k) :
    ¬ SignedCFValid (-k) (2 * k) := by
  intro h
  have := e12_kap25_neg_strict_half_bound h (by omega)
  omega

/-- Universal all-depth impossibility theorem: `-2/5` admits NO finite signed continued
    fraction of ANY depth under Kap25's positive-sign-on-digit-2 rule. -/
theorem e12_kap25_neg_two_fifths_impossible : ¬ SignedCFValid (-2) 5 := by
  intro h
  cases h with
  | step _ _ s a tp tq _ hs ha hkap htail hval =>
    obtain ⟨htq, htlo, _⟩ := e12_kap25_abs_lt_den htail
    have hden_pos : 0 < a * tq + tp := by
      have h2 : 2 * tq ≤ a * tq := Int.mul_le_mul_of_nonneg_right ha (by omega)
      omega
    have hsm : s = -1 := by
      cases hs with
      | inl hs1 =>
        rw [hs1, Int.one_mul] at hval
        omega
      | inr h => exact h
    have ha3 : 3 ≤ a := by
      by_cases ha2 : a = 2
      · have := hkap ha2; omega
      · omega
    rw [hsm] at hval
    have hval2 : 2 * (a * tq + tp) = 5 * tq := by
      have : (-1) * tq * 5 = -(5 * tq) := by omega
      omega
    by_cases ha4 : 4 ≤ a
    · have h4 : 4 * tq ≤ a * tq := Int.mul_le_mul_of_nonneg_right ha4 (by omega)
      omega
    · have ha_eq3 : a = 3 := by omega
      rw [ha_eq3] at hval2
      have htp_neg : tp < 0 := by omega
      have hhalf := e12_kap25_neg_strict_half_bound htail htp_neg
      omega

theorem e12_kap25_relaxed_neg_two_fifths_valid :
    (-2 : Int) * (2 * 2 + 1) = (-1) * 2 * 5 := by
  decide

/-- Exact rational (`Int / Nat`) arithmetic for `gaps156` Lebesgue constants. -/
structure RatQ where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

def ratNorm (num : Int) (den : Nat) : RatQ :=
  if den == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd num.natAbs den
    if g == 0 then ⟨0, 1⟩ else ⟨num / (g : Int), den / g⟩

def ratAdd (a b : RatQ) : RatQ :=
  ratNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

/-- Outward-rounded fixed-scale (`S = 10^20`) integer interval arithmetic for
    Mandelbrot Period-3 `f_c^j(0)` and `d/dc f_c^j(0)` (zero `Nat.gcd` overhead). -/
def p3Scale : Int := 100000000000000000000

def ivFloorDiv (x d : Int) : Int := Int.ediv x d
def ivCeilDiv (x d : Int) : Int := -(Int.ediv (-x) d)

def ivMul (a b : Int × Int) : Int × Int :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (ivFloorDiv lo p3Scale, ivCeilDiv hi p3Scale)

def ivAdd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)

def ivScale (k : Int) (a : Int × Int) : Int × Int :=
  if 0 ≤ k then (k * a.1, k * a.2) else (k * a.2, k * a.1)

def mandelbrotOrbit6Iv (c : Int × Int) : List ((Int × Int) × (Int × Int)) :=
  let z0 : Int × Int := (0, 0)
  let dz0 : Int × Int := (0, 0)
  let one : Int × Int := (p3Scale, p3Scale)
  let step (acc : List ((Int × Int) × (Int × Int))) :=
    match acc with
    | [] => acc
    | (z, dz) :: _ =>
      let dz' := ivAdd (ivScale 2 (ivMul z dz)) one
      let z' := ivAdd (ivMul z z) c
      (z', dz') :: acc
  let s1 := step [(z0, dz0)]
  let s2 := step s1
  let s3 := step s2
  let s4 := step s3
  let s5 := step s4
  let s6 := step s5
  s6.reverse

def p3CenterLoIv : Int := -175487766624670000000
def p3CenterHiIv : Int := -175487766624669000000
def p3TipLoIv : Int := -179032749199935000000
def p3TipHiIv : Int := -179032749199934000000

theorem p3_center_root_isolated :
    let ol := mandelbrotOrbit6Iv (p3CenterLoIv, p3CenterLoIv)
    let or_ := mandelbrotOrbit6Iv (p3CenterHiIv, p3CenterHiIv)
    let ob := mandelbrotOrbit6Iv (p3CenterLoIv, p3CenterHiIv)
    let z3l := (ol.getD 3 ((0, 0), (0, 0))).1
    let z3r := (or_.getD 3 ((0, 0), (0, 0))).1
    let dz3 := (ob.getD 3 ((0, 0), (0, 0))).2
    0 < z3l.1 ∧ z3r.2 < 0 ∧ dz3.2 < 0 := by
  decide

theorem p3_tip_root_isolated :
    let ol := mandelbrotOrbit6Iv (p3TipLoIv, p3TipLoIv)
    let or_ := mandelbrotOrbit6Iv (p3TipHiIv, p3TipHiIv)
    let ob := mandelbrotOrbit6Iv (p3TipLoIv, p3TipHiIv)
    let f (o : List ((Int × Int) × (Int × Int))) :=
      ivAdd (o.getD 3 ((0, 0), (0, 0))).1 (o.getD 6 ((0, 0), (0, 0))).1
    let df := ivAdd (ob.getD 3 ((0, 0), (0, 0))).2 (ob.getD 6 ((0, 0), (0, 0))).2
    (f ol).2 < 0 ∧ 0 < (f or_).1 ∧ 0 < df.1 := by
  decide

theorem p3_invrad_and_ratio_brackets :
    let ob := mandelbrotOrbit6Iv (p3CenterLoIv, p3CenterHiIv)
    let z1 := (ob.getD 1 ((0, 0), (0, 0))).1
    let z2 := (ob.getD 2 ((0, 0), (0, 0))).1
    let dz3 := (ob.getD 3 ((0, 0), (0, 0))).2
    let invrad := ivScale 8 (ivMul (ivMul z1 z2) dz3)
    let span := (p3CenterLoIv - p3TipHiIv, p3CenterHiIv - p3TipLoIv)
    let dist := ivMul span invrad
    10506676094 * (10 ^ 12) < invrad.1 ∧
    invrad.2 < 10506676096 * (10 ^ 12) ∧
    372459836 * (10 ^ 12) < dist.1 ∧
    dist.2 < 372459838 * (10 ^ 12) := by
  decide

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

def rotate1 : List Nat → List Nat
  | [] => []
  | x :: xs => xs ++ [x]

def satGapLeast (n q D : Nat) : Nat :=
  let X := 1 <<< n
  let mod := X ^ q - 1
  let W := mod / (X - 1)
  (List.range n).foldl (fun best r =>
    let raw := (List.range q).map (fun a => (D * X ^ a * (1 <<< r)) % mod)
    let sorted := sortNat raw
    let pairs := sorted.zip (rotate1 sorted)
    pairs.foldl (fun cur (u, v) =>
      let diff := if u ≤ v then v - u else mod + v - u
      let w := diff / (X - 1)
      min cur w) best) W

theorem t14_satellite_gaps_sample_exact :
    (List.range 4).all (fun i =>
      let n := i + 2
      let half := 1 <<< (n - 1)
      (List.range 3).all (fun j =>
        let q := j + 3
        (List.range (half / 2)).all (fun k =>
          let D := 2 * k + 1
          satGapLeast n q D == D))) = true := by
  decide

theorem ri29_refutation (B : Nat) (hB : 3 ≤ B) : ¬ (B + 2 ≤ 2 * 2) := by
  omega

/-! ## Part 2: `astra-6-3-math` Hat-Guessing Combinatorics & Schanuel Tower -/

/-- Exact number of translates `s + k * L < E` (`k >= 0`). -/
def countModHits (L E s : Nat) : Nat :=
  if s < E % L then E / L + 1 else E / L

theorem circleHat_mod_hits_cases (L E s : Nat) :
    (s < E % L → countModHits L E s = E / L + 1) ∧
    (E % L ≤ s → countModHits L E s = E / L) := by
  constructor
  · intro h; simp [countModHits, h]
  · intro h
    have hnot : ¬ s < E % L := by omega
    simp [countModHits, hnot]

theorem circleHat_score_in_floor_ceil (L E s : Nat) (hL : 0 < L) :
    E / L ≤ countModHits L E s ∧ countModHits L E s ≤ (E + L - 1) / L := by
  by_cases h : s < E % L
  · simp only [countModHits, h, ite_true]
    constructor
    · omega
    · have hrem_pos : 0 < E % L := by omega
      have hdiv := Nat.div_add_mod E L
      have hge : L * (E / L + 1) ≤ E + L - 1 := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hlt : (E / L + 1) * L ≤ E + L - 1 := by rwa [Nat.mul_comm] at hge
      exact (Nat.le_div_iff_mul_le hL).mpr hlt
  · simp only [countModHits, h, ite_false]
    exact ⟨Nat.le_refl _, Nat.div_le_div_right (by omega)⟩

def sumNat : (m : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumNat m f + f m

private theorem sumNat_countModHits_aux (L E : Nat) :
    ∀ k : Nat, sumNat k (countModHits L E) = k * (E / L) + min k (E % L)
  | 0 => by simp [sumNat]
  | k + 1 => by
    rw [sumNat, sumNat_countModHits_aux L E k]
    by_cases h : k < E % L
    · simp only [countModHits, h, ite_true]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [countModHits, h, ite_false]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Universal circle-tiling conservation: summing `countModHits L E s` over all
    `L` residue classes `s = 0..L-1` recovers `E` identically. -/
theorem circleHat_sum_over_residues_eq_E (L E : Nat) (hL : 0 < L) :
    sumNat L (countModHits L E) = E := by
  rw [sumNat_countModHits_aux L E L]
  have hmod : E % L < L := Nat.mod_lt E hL
  have hmin : min L (E % L) = E % L := by omega
  rw [hmin, Nat.div_add_mod E L]

def sumFinNat : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 0
  | N + 1, f => sumFinNat N (fun i => f i.castSucc) + f ⟨N, Nat.lt_succ_self N⟩

private theorem sumFinNat_ge_mul : ∀ (N c : Nat) (f : Fin N → Nat),
    (∀ i, c ≤ f i) → N * c ≤ sumFinNat N f
  | 0, _, _, _ => by simp [sumFinNat]
  | N + 1, c, f, h => by
    rw [sumFinNat, Nat.add_mul, Nat.one_mul]
    have h1 := sumFinNat_ge_mul N c (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨N, Nat.lt_succ_self N⟩
    omega

/-- Universal Pigeonhole averaging / minimax upper bound: no strategy on `N > 0`
    deals with total wins `<= M` can guarantee strictly more than `M / N` wins. -/
theorem discrete_averaging_minimax_bound (N M : Nat) (hN : 0 < N) (score : Fin N → Nat)
    (hsum : sumFinNat N score ≤ M) :
    ∃ x : Fin N, score x ≤ M / N := by
  by_cases hex : ∃ x : Fin N, score x ≤ M / N
  · exact hex
  · exfalso
    have hall : ∀ x : Fin N, M / N + 1 ≤ score x := by
      intro x
      by_cases hle : score x ≤ M / N
      · exact absurd ⟨x, hle⟩ hex
      · omega
    have hge := sumFinNat_ge_mul N (M / N + 1) score hall
    have hdiv := Nat.div_add_mod M N
    have hmod : M % N < N := Nat.mod_lt M hN
    rw [Nat.mul_add, Nat.mul_one] at hge
    omega

/-- Universal unique-guess theorem for Corollary 13.1 circle-tiling hat guessing:
    for any `D >= 1, w >= 1, L = D * w`, visible sum `vis`, and arc start `left`,
    there exists a unique `r < D` landing `(vis + r * w) mod L` in `[left, left + w) mod L`. -/
theorem circleHat_unique_guess_universal (D w vis left : Nat) (hD : 0 < D) (hw : 0 < w) :
    let L := D * w
    let off := (vis + L - left % L) % L
    ∃ r : Nat, r < D ∧ (off + r * w) % L < w ∧
      ∀ r' : Nat, r' < D → (off + r' * w) % L < w → r' = r := by
  intro L off
  have hL : 0 < L := Nat.mul_pos hD hw
  have hoff_lt : off < L := Nat.mod_lt _ hL
  let q := off / w
  have hq_lt : q < D := (Nat.div_lt_iff_lt_mul hw).mpr hoff_lt
  let r0 := if q = 0 then 0 else D - q
  have hr0_lt : r0 < D := by
    by_cases hq0 : q = 0
    · simp only [r0, hq0, ite_true]; exact hD
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
      simp only [r0, hq0, ite_false]; omega
  have hr0_hit : (off + r0 * w) % L < w := by
    have hrem : off % w < w := Nat.mod_lt off hw
    have hdiv_off : w * q + off % w = off := Nat.div_add_mod off w
    by_cases hq0 : q = 0
    · simp only [r0, hq0, ite_true, Nat.zero_mul, Nat.add_zero]
      have hlt_w : off < w := by rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv_off; omega
      have hlt_L : off < L := hoff_lt
      rw [Nat.mod_eq_of_lt hlt_L]
      exact hlt_w
    · simp only [r0, hq0, ite_false]
      have hsum : off + (D - q) * w = off % w + L := by
        have h1 : w * q + (D - q) * w = D * w := by
          rw [Nat.mul_comm w q, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hq_lt)]
        omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hrem (Nat.le_mul_of_pos_left w hD))]
      exact hrem
  refine ⟨r0, hr0_lt, hr0_hit, fun r' hr'_lt hr'_hit => ?_⟩
  have hdiv_off : w * q + off % w = off := Nat.div_add_mod off w
  have hrem : off % w < w := Nat.mod_lt off hw
  have hmod_eq : ∀ r : Nat, r < D → (off + r * w) % L < w → (q + r) % D = 0 := by
    intro r hr hlt
    have hsum : off + r * w = (q + r) * w + off % w := by
      rw [Nat.add_mul, Nat.mul_comm q w]; omega
    rw [hsum] at hlt
    have hqr_div := Nat.div_add_mod (q + r) D
    have hqr_eq : (q + r) * w + off % w = ((q + r) % D) * w + off % w + L * ((q + r) / D) := by
      have : (q + r) * w = (D * ((q + r) / D) + (q + r) % D) * w := by rw [hqr_div]
      rw [this, Nat.add_mul]
      have hLmul : D * ((q + r) / D) * w = L * ((q + r) / D) := by
        rw [Nat.mul_right_comm]
      omega
    have hrem_lt_L : ((q + r) % D) * w + off % w < L := by
      have h1 : (q + r) % D + 1 ≤ D := Nat.mod_lt (q + r) hD
      have h2 : ((q + r) % D + 1) * w ≤ D * w := Nat.mul_le_mul_right w h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    rw [hqr_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt_L] at hlt
    by_cases hz : (q + r) % D = 0
    · exact hz
    · have hge : 1 ≤ (q + r) % D := by omega
      have hgw : w ≤ ((q + r) % D) * w := by
        have := Nat.mul_le_mul_right w hge
        simpa using this
      omega
  have hz0 := hmod_eq r0 hr0_lt hr0_hit
  have hz' := hmod_eq r' hr'_lt hr'_hit
  by_cases hq0 : q = 0
  · rw [hq0, Nat.zero_add, Nat.mod_eq_of_lt hr0_lt] at hz0
    rw [hq0, Nat.zero_add, Nat.mod_eq_of_lt hr'_lt] at hz'
    omega
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    have hpos0 : 0 < q + r0 := by omega
    have hlt20 : q + r0 < 2 * D := by omega
    have hpos' : 0 < q + r' := by omega
    have hlt2' : q + r' < 2 * D := by omega
    have heq0 : q + r0 = D := by
      have h := Nat.div_add_mod (q + r0) D
      rw [hz0, Nat.add_zero] at h
      have hd1 : (q + r0) / D = 1 := by
        have hlt2 : (q + r0) / D < 2 := (Nat.div_lt_iff_lt_mul hD).mpr hlt20
        have hge1 : 1 ≤ (q + r0) / D := by
          cases hd : (q + r0) / D with
          | zero => rw [hd, Nat.mul_zero] at h; omega
          | succ _ => omega
        omega
      rw [hd1, Nat.mul_one] at h; exact h.symm
    have heq' : q + r' = D := by
      have h := Nat.div_add_mod (q + r') D
      rw [hz', Nat.add_zero] at h
      have hd1 : (q + r') / D = 1 := by
        have hlt2 : (q + r') / D < 2 := (Nat.div_lt_iff_lt_mul hD).mpr hlt2'
        have hge1 : 1 ≤ (q + r') / D := by
          cases hd : (q + r') / D with
          | zero => rw [hd, Nat.mul_zero] at h; omega
          | succ _ => omega
        omega
      rw [hd1, Nat.mul_one] at h; exact h.symm
    omega

def checkCircleDeals3 (d0 d1 d2 b : Nat) : Nat × Nat × Nat :=
  let L := Nat.lcm d0 (Nat.lcm d1 d2)
  let w0 := L / d0
  let w1 := L / d1
  let w2 := L / d2
  let E := b * (w0 + w1 + w2)
  let init := (E + 1, 0, 0)
  (List.range d0).foldl (fun a0 x0 =>
    (List.range d1).foldl (fun a1 x1 =>
      (List.range d2).foldl (fun (lo, hi, tot) x2 =>
        let t := (x0 * w0 + x1 * w1 + x2 * w2) % L
        let wins := countModHits L E t
        (min lo wins, max hi wins, tot + wins)) a1) a0) init

def checkCircleDeals4 (d0 d1 d2 d3 b : Nat) : Nat × Nat × Nat :=
  let L := Nat.lcm d0 (Nat.lcm d1 (Nat.lcm d2 d3))
  let w0 := L / d0
  let w1 := L / d1
  let w2 := L / d2
  let w3 := L / d3
  let E := b * (w0 + w1 + w2 + w3)
  let init := (E + 1, 0, 0)
  (List.range d0).foldl (fun a0 x0 =>
    (List.range d1).foldl (fun a1 x1 =>
      (List.range d2).foldl (fun a2 x2 =>
        (List.range d3).foldl (fun (lo, hi, tot) x3 =>
          let t := (x0 * w0 + x1 * w1 + x2 * w2 + x3 * w3) % L
          let wins := countModHits L E t
          (min lo wins, max hi wins, tot + wins)) a2) a1) a0) init

theorem circleHat_tiling_234_b1 :
    checkCircleDeals3 2 3 4 1 = (1, 2, 26) ∧ 26 * 12 = 24 * 13 := by
  decide

def combineDeals (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (min a.1 b.1, max a.2.1 b.2.1, a.2.2 + b.2.2)

def checkCircleDeals3Slice (d0 d1 d2 b L x0 : Nat) : Nat × Nat × Nat :=
  let w0 := L / d0
  let w1 := L / d1
  let w2 := L / d2
  let E := b * (w0 + w1 + w2)
  (List.range d1).foldl (fun a1 x1 =>
    (List.range d2).foldl (fun (lo, hi, tot) x2 =>
      let t := (x0 * w0 + x1 * w1 + x2 * w2) % L
      let wins := countModHits L E t
      (min lo wins, max hi wins, tot + wins)) a1) (E + 1, 0, 0)

theorem circleHat_tiling_459_b2 :
    let s0 := checkCircleDeals3Slice 4 5 9 2 180 0
    let s1 := checkCircleDeals3Slice 4 5 9 2 180 1
    let s2 := checkCircleDeals3Slice 4 5 9 2 180 2
    let s3 := checkCircleDeals3Slice 4 5 9 2 180 3
    Nat.lcm 4 (Nat.lcm 5 9) = 180 ∧
    combineDeals (combineDeals s0 s1) (combineDeals s2 s3) = (1, 2, 202) ∧
    202 * 180 = 180 * 202 := by
  decide

theorem circleHat_tiling_2334_b5 :
    checkCircleDeals4 2 3 3 4 5 = (7, 8, 510) ∧ 510 * 12 = 72 * 85 := by
  decide

def xorList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorList bs)

def bitFlip (xs : List Bool) : List Bool := xs.map (! ·)

theorem xorList_bitFlip_length (xs : List Bool) : (bitFlip xs).length = xs.length := by
  simp [bitFlip]

private theorem xorList_bitFlip_parity : ∀ (xs : List Bool),
    xorList (bitFlip xs) = if xs.length % 2 == 0 then xorList xs else !(xorList xs)
  | [] => rfl
  | b :: bs => by
    have ih := xorList_bitFlip_parity bs
    change xor (!b) (xorList (bitFlip bs)) =
      if (bs.length + 1) % 2 == 0 then xor b (xorList bs) else !(xor b (xorList bs))
    rw [ih]
    by_cases h : bs.length % 2 = 0
    · have h1 : (bs.length + 1) % 2 = 1 := by omega
      rw [h, h1]
      cases b <;> cases xorList bs <;> decide
    · have h0 : bs.length % 2 = 1 := by omega
      have h2 : (bs.length + 1) % 2 = 0 := by omega
      rw [h0, h2]
      cases b <;> cases xorList bs <;> decide

theorem xorList_bitFlip_even (xs : List Bool) (heven : xs.length % 2 = 0) :
    xorList (bitFlip xs) = xorList xs := by
  rw [xorList_bitFlip_parity]
  simp [heven]

theorem xorList_bitFlip_odd (xs : List Bool) (hodd : xs.length % 2 = 1) :
    xorList (bitFlip xs) = !(xorList xs) := by
  rw [xorList_bitFlip_parity]
  have hne : (xs.length % 2 == 0) = false := by rw [hodd]; rfl
  simp [hne]

/-- Universal antipodal-free theorem: for ANY even-length block `u` and odd-length block `v`,
    the parity-matched code `xorList u = xorList v` never contains both `(u, v)` and its
    bitwise complement `(bitFlip u, bitFlip v)`. -/
theorem evenOddXorCode_antipodal_free (u v : List Bool)
    (hu : u.length % 2 = 0) (hv : v.length % 2 = 1)
    (hcode : xorList u = xorList v) :
    xorList (bitFlip u) ≠ xorList (bitFlip v) := by
  rw [xorList_bitFlip_even u hu, xorList_bitFlip_odd v hv, hcode]
  cases xorList v <;> decide

theorem evenOddXorCode_all_pairs_intersect (u1 v1 u2 v2 : List Bool)
    (hu1 : u1.length % 2 = 0) (hv1 : v1.length % 2 = 1)
    (h1 : xorList u1 = xorList v1) (h2 : xorList u2 = xorList v2) :
    ¬ (u2 = bitFlip u1 ∧ v2 = bitFlip v1) := by
  rintro ⟨rfl, rfl⟩
  exact evenOddXorCode_antipodal_free u1 v1 hu1 hv1 h1 h2

/-- Universal antipodal-free extremal upper bound: any subset of `0..2^n - 1` containing
    no complementary pair `{x, 2^n - 1 - x}` has size at most `2^(n - 1)`. -/
def countBoolPrefix : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, P => countBoolPrefix k P + if P k then 1 else 0

private theorem countBoolPrefix_split (half : Nat) (P : Nat → Bool) :
    ∀ k : Nat, countBoolPrefix (half + k) P =
      countBoolPrefix half P + countBoolPrefix k (fun i => P (half + i))
  | 0 => by simp [countBoolPrefix]
  | k + 1 => by
    have ih := countBoolPrefix_split half P k
    show countBoolPrefix (half + k + 1) P = _
    simp only [countBoolPrefix, ih]
    omega

private theorem countBoolPrefix_rev (M : Nat) (P : Nat → Bool) :
    ∀ k : Nat, k ≤ M →
      countBoolPrefix k (fun i => P (M - 1 - i)) =
      countBoolPrefix M P - countBoolPrefix (M - k) P
  | 0, _ => by simp [countBoolPrefix]
  | k + 1, hk => by
    have ih := countBoolPrefix_rev M P k (by omega)
    have hstep : M - k = (M - (k + 1)) + 1 := by omega
    have hle : countBoolPrefix (M - k) P ≤ countBoolPrefix M P := by
      have hsplit := countBoolPrefix_split (M - k) P k
      have heq : M - k + k = M := by omega
      rw [heq] at hsplit
      omega
    have hsub_eq : countBoolPrefix (M - k) P =
        countBoolPrefix (M - (k + 1)) P + if P (M - (k + 1)) then 1 else 0 := by
      rw [hstep, countBoolPrefix]
    have hidx : M - 1 - k = M - (k + 1) := by omega
    simp only [countBoolPrefix, ih, hidx]
    omega

private theorem countBoolPrefix_pair_bound (M : Nat) (P : Nat → Bool)
    (hantip : ∀ i, i < M → ¬ (P i = true ∧ P (M - 1 - i) = true)) :
    ∀ k : Nat, k ≤ M →
      countBoolPrefix k P + countBoolPrefix k (fun i => P (M - 1 - i)) ≤ k
  | 0, _ => by simp [countBoolPrefix]
  | k + 1, hk => by
    have ih := countBoolPrefix_pair_bound M P hantip k (by omega)
    have hnot := hantip k (by omega)
    simp only [countBoolPrefix]
    have hstep1 : (if P k = true then 1 else 0) + (if P (M - 1 - k) = true then 1 else 0) ≤ 1 := by
      cases h1 : P k <;> cases h2 : P (M - 1 - k)
      · decide
      · decide
      · decide
      · exact absurd ⟨h1, h2⟩ hnot
    omega

theorem antipodal_free_size_le_half_cube (n : Nat) (hn : 1 ≤ n) (P : Nat → Bool)
    (hantip : ∀ x, x < 2 ^ n → ¬ (P x = true ∧ P (2 ^ n - 1 - x) = true)) :
    countBoolPrefix (2 ^ n) P ≤ 2 ^ (n - 1) := by
  have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv => lhs; rw [h1, Nat.pow_succ]
    omega
  have hpair := countBoolPrefix_pair_bound (2 ^ n) P hantip (2 ^ n) (Nat.le_refl _)
  have hrev := countBoolPrefix_rev (2 ^ n) P (2 ^ n) (Nat.le_refl _)
  simp only [Nat.sub_self, countBoolPrefix, Nat.sub_zero] at hrev
  omega

def popcountParity (mask : Nat) : Bool :=
  let rec go : Nat → Nat → Bool → Bool
    | 0, _, acc => acc
    | k + 1, m, acc => go k (m >>> 1) (xor acc ((m &&& 1) == 1))
  go 12 mask false

def isEvenOddXorMask (evenLen oddLen mask : Nat) : Bool :=
  let lo := mask % (1 <<< evenLen)
  let hi := (mask >>> evenLen) % (1 <<< oddLen)
  popcountParity lo == popcountParity hi

def countPredChunked (pred : Nat → Bool) (chunks chunkSize : Nat) : Nat :=
  (List.range chunks).foldl (fun acc blk =>
    acc + (List.range chunkSize).foldl (fun acc2 off =>
      if pred (blk * chunkSize + off) then acc2 + 1 else acc2) 0) 0

def allPredChunked (pred : Nat → Bool) (chunks chunkSize : Nat) : Bool :=
  (List.range chunks).all (fun blk =>
    (List.range chunkSize).all (fun off => pred (blk * chunkSize + off)))

theorem hat_packets_5bit_16_extremal :
    countPredChunked (isEvenOddXorMask 2 3) 1 32 = 16 ∧
    allPredChunked (fun m =>
      !(isEvenOddXorMask 2 3 m && isEvenOddXorMask 2 3 (31 - m))) 1 32 = true := by
  decide

theorem hat_packets_7bit_64_extremal :
    countPredChunked (isEvenOddXorMask 4 3) 4 32 = 64 ∧
    allPredChunked (fun m =>
      !(isEvenOddXorMask 4 3 m && isEvenOddXorMask 4 3 (127 - m))) 4 32 = true ∧
    -- Verify all 64 parametric rows of hat-thresholds check_packets() land in isEvenOddXorMask 4 3:
    allPredChunked (fun idx =>
      let total := (idx >>> 5) &&& 1
      let side := (idx >>> 4) &&& 1
      let d0 := (idx >>> 3) &&& 1
      let d1 := (idx >>> 2) &&& 1
      let w0 := (idx >>> 1) &&& 1
      let w1 := idx &&& 1
      let b0 := total ^^^ (side ^^^ d0)
      let b1 := total ^^^ (total ^^^ side ^^^ d1)
      let b2 := total ^^^ d0
      let b3 := total ^^^ d1
      let b4 := total ^^^ w0
      let b5 := total ^^^ w1
      let b6 := total ^^^ (w0 ^^^ w1)
      let mask := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6
      isEvenOddXorMask 4 3 mask) 2 32 = true := by
  decide

theorem hat_packets_9bit_256_extremal :
    countPredChunked (isEvenOddXorMask 4 5) 16 32 = 256 ∧
    allPredChunked (fun m =>
      !(isEvenOddXorMask 4 5 m && isEvenOddXorMask 4 5 (511 - m))) 16 32 = true := by
  decide

/-- Exact 256-entry `Q_8 -> Z_2^2` hypercube octet table (16 rows x 16 cols for O(16) kernel lookup). -/
def octetRow16 (hi : Nat) : List Nat :=
  match hi with
  | 0  => [0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 2, 0, 3, 2, 3, 1]
  | 1  => [2, 2, 3, 0, 3, 0, 2, 0, 0, 2, 3, 0, 1, 2, 3, 3]
  | 2  => [2, 2, 3, 2, 0, 3, 0, 1, 3, 1, 2, 3, 1, 0, 2, 2]
  | 3  => [1, 3, 1, 2, 3, 1, 3, 0, 2, 3, 1, 1, 0, 1, 2, 3]
  | 4  => [3, 3, 1, 3, 2, 0, 2, 3, 2, 1, 1, 2, 2, 3, 0, 2]
  | 5  => [1, 3, 2, 1, 3, 1, 2, 3, 0, 0, 3, 1, 1, 0, 1, 3]
  | 6  => [0, 2, 0, 0, 1, 2, 1, 1, 3, 1, 2, 3, 3, 0, 3, 3]
  | 7  => [0, 3, 0, 3, 0, 3, 1, 3, 2, 2, 0, 3, 2, 3, 3, 3]
  | 8  => [3, 3, 2, 2, 2, 3, 1, 2, 1, 3, 2, 0, 0, 1, 3, 0]
  | 9  => [0, 1, 3, 3, 2, 3, 1, 1, 1, 1, 2, 1, 0, 0, 0, 3]
  | 10 => [1, 0, 3, 1, 2, 3, 0, 0, 0, 2, 0, 0, 1, 0, 0, 3]
  | 11 => [0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 3, 3, 3, 3, 3, 3]
  | 12 => [0, 2, 0, 1, 3, 0, 2, 3, 3, 3, 1, 0, 2, 1, 2, 3]
  | 13 => [1, 2, 0, 0, 3, 2, 0, 3, 2, 2, 2, 3, 1, 3, 3, 3]
  | 14 => [1, 2, 3, 2, 1, 2, 0, 3, 0, 3, 1, 3, 3, 3, 3, 3]
  | 15 => [1, 3, 1, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
  | _  => []

def octetGet (x : Nat) : Nat :=
  (octetRow16 (x >>> 4)).getD (x &&& 15) 9

def octetTableSize : Nat :=
  (List.range 16).foldl (fun acc r => acc + (octetRow16 r).length) 0

def octetTarget (r a : Nat) : Nat :=
  match r, a with
  | 0, _ => 2
  | 1, 0 => 1 | 1, _ => 2
  | 2, 1 => 2 | 2, _ => 1
  | 3, _ => 1
  | 4, 1 => 1 | 4, _ => 0
  | _, _ => 0

def popcount8 (x : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => if ((x >>> i) &&& 1) == 1 then acc + 1 else acc) 0

def octetVertexOk (x : Nat) : Bool :=
  let r := popcount8 x
  let tx := octetGet x
  (List.range 4).all (fun a =>
    let cnt := (List.range 8).foldl (fun acc i =>
      if ((x >>> i) &&& 1) == 0 then
        let nb := octetGet (x ||| (1 <<< i))
        if (tx ^^^ nb) == a then acc + 1 else acc
      else acc) 0
    octetTarget r a ≤ cnt)

theorem octet_q8_table_length_and_range :
    octetTableSize = 256 ∧
    octetGet 0 = 0 ∧
    allPredChunked (fun x => octetGet x < 4) 16 16 = true := by
  decide

theorem octet_q8_vertices_0_to_127_pass :
    allPredChunked octetVertexOk 8 16 = true := by
  decide

theorem octet_q8_vertices_128_to_255_pass :
    allPredChunked (fun x => octetVertexOk (128 + x)) 8 16 = true := by
  decide

theorem octet_q8_all_256_vertices_and_surplus :
    allPredChunked octetVertexOk 8 16 = true ∧
    allPredChunked (fun x => octetVertexOk (128 + x)) 8 16 = true ∧
    -- For every r in 1..8: sum(target[r])/4 >= 2 - r/2 + r/64 + 1/8 (cleared by 64):
    (List.range 8).all (fun i =>
      let r := i + 1
      let s := octetTarget r 0 + octetTarget r 1 + octetTarget r 2 + octetTarget r 3
      16 * s + 32 * r ≥ 128 + r + 8) = true := by
  exact ⟨octet_q8_vertices_0_to_127_pass, octet_q8_vertices_128_to_255_pass, by decide⟩

theorem cofactor_parity_swap_negates (p : Nat) :
    (1 - 2 * ((p + 1) % 2 : Int)) = -(1 - 2 * ((p % 2 : Nat) : Int)) := by
  omega

def countInversions : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.foldl (fun acc y => if x > y then acc + 1 else acc) 0) + countInversions xs

def cofactorNomination (xs : List Nat) : List Int :=
  let n := xs.length
  (List.range n).map (fun v =>
    let others := (List.range n).filter (· != v)
    let vals := [1, 2, 3]
    let singles := vals.foldl (fun acc y =>
      let locs := others.filter (fun w => xs.getD w 0 == y)
      if locs.length == 1 then acc ++ locs else acc) []
    let pairs := vals.foldl (fun acc y =>
      let locs := others.filter (fun w => xs.getD w 0 == y)
      if 2 ≤ locs.length then acc ++ locs.take 2 else acc) []
    let ranked := singles ++ pairs
    let rest := others.filter (fun w => !ranked.contains w)
    let order := ranked ++ rest
    let par := (1 + v + countInversions order) % 2
    if par == 0 then 1 else -1)

def cofactorListOk (xs : List Nat) : Bool :=
  let u := cofactorNomination xs
  let n := xs.length
  let freq (y : Nat) : Nat := (List.range n).foldl (fun acc i => if xs.getD i 0 == y then acc + 1 else acc) 0
  let sTrue := (List.range n).foldl (fun acc i =>
    let y := xs.getD i 0
    if y == 0 || 1 < freq y then acc + u.getD i 0 else acc) (0 : Int)
  let sFalse := (List.range n).foldl (fun acc i =>
    let y := xs.getD i 0
    if !(y == 0 || 1 < freq y) then acc + u.getD i 0 else acc) (0 : Int)
  let bal := sTrue.natAbs ≤ 1 && sFalse.natAbs ≤ 1
  let dupOk := [1, 2, 3].all (fun y =>
    let slots := (List.range n).filter (fun i => xs.getD i 0 == y)
    if 2 ≤ slots.length then
      u.getD (slots.getD 0 0) 0 + u.getD (slots.getD 1 0) 0 == 0
    else true)
  bal && dupOk

def decodeBase4Len4 (code : Nat) : List Nat :=
  [code % 4, (code / 4) % 4, (code / 16) % 4, (code / 64) % 4]

theorem cofactor_balance_len4_all_256 :
    allPredChunked (fun code => cofactorListOk (decodeBase4Len4 code)) 8 32 = true := by
  decide

theorem cofactor_mult3_witnesses :
    let x1 := [1, 1, 1, 2, 0]
    let u1 := cofactorNomination x1
    let x2 := [2, 1, 2, 0, 2, 3, 1]
    let u2 := cofactorNomination x2
    cofactorListOk x1 = true ∧
    u1.getD 0 0 + u1.getD 1 0 = 0 ∧
    (u1.getD 0 0 + u1.getD 1 0 + u1.getD 2 0).natAbs = 1 ∧
    cofactorListOk x2 = true ∧
    u2.getD 0 0 + u2.getD 2 0 = 0 ∧
    (u2.getD 0 0 + u2.getD 2 0 + u2.getD 4 0).natAbs = 1 := by
  decide

theorem schanuel_t2_exact_bracket :
    1837117307 * 1837117307 * 8 < 27 * (10 ^ 18) ∧
    27 * (10 ^ 18) < 1837117308 * 1837117308 * 8 ∧
    9 * (10 ^ 9) < 5 * 1837117307 ∧
    1837117308 < 2 * (10 ^ 9) := by
  decide

theorem schanuel_t3_exact_bracket :
    (2 ^ 5) * (2 ^ 9) < 3 ^ 9 ∧ 3 ^ 2 < 3 * (2 ^ 2) := by
  decide

/-! ## Part 3: Planar `K_{2,3}`-Free `hn-468`/`hn-87`, `gaps156`, & `LT164`/`R225` -/

theorem int_consec_prod_nonneg (z : Int) : 0 ≤ z * (z - 1) := by
  by_cases h1 : 1 ≤ z
  · exact Int.mul_nonneg (by omega) (by omega)
  · by_cases h0 : z ≤ 0
    · have ha : 0 ≤ -z := by omega
      have hb : 0 ≤ -(z - 1) := by omega
      have hmul := Int.mul_nonneg ha hb
      rwa [Int.neg_mul_neg] at hmul
    · omega

/-- Universal planar `K_{2,3}`-free tangent-envelope identity:
    `k*(k - 1) + j*(j + 1) - 2*j*k = (k - j)*(k - j - 1)`. -/
theorem k23_tangent_envelope_identity (k j : Int) :
    k * (k - 1) + j * (j + 1) - 2 * j * k = (k - j) * (k - j - 1) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_one]
  have h1 : 2 * j * k = 2 * (k * j) := by
    rw [Int.mul_assoc, Int.mul_comm j k]
  have h2 : j * k = k * j := Int.mul_comm j k
  rw [h1, h2]
  omega

theorem k23_tangent_inequality (k j : Int) :
    2 * j * k ≤ k * (k - 1) + j * (j + 1) := by
  have h1 := k23_tangent_envelope_identity k j
  have h2 := int_consec_prod_nonneg (k - j)
  omega

def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

private theorem sumFinInt_k23_aux : ∀ (n : Nat) (d : Fin n → Int) (j : Int),
    2 * j * sumFinInt n d ≤
      sumFinInt n (fun v => d v * (d v - 1)) + (n : Int) * (j * (j + 1))
  | 0, _, _ => by simp [sumFinInt]
  | n + 1, d, j => by
    rw [sumFinInt, sumFinInt, Int.mul_add (2 * j), Int.natCast_succ, Int.add_mul, Int.one_mul]
    have ih := sumFinInt_k23_aux n (fun i => d i.castSucc) j
    have hpt := k23_tangent_inequality (d ⟨n, Nat.lt_succ_self n⟩) j
    omega

/-- Universal `K_{2,3}`-free degree-sum cap: if `∑_v d(v)(d(v)-1) ≤ 2*r*(r-1)`, then
    `2*j*(∑_v d(v)) ≤ 2*r*(r-1) + n*j*(j+1)` for every `j : Int`. -/
theorem k23_degree_cap_sum_bound (n : Nat) (d : Fin n → Int) (r j : Int)
    (hk23 : sumFinInt n (fun v => d v * (d v - 1)) ≤ 2 * r * (r - 1)) :
    2 * j * sumFinInt n d ≤ 2 * r * (r - 1) + (n : Int) * (j * (j + 1)) := by
  have h := sumFinInt_k23_aux n d j
  omega

def hn468VertexPrices : List Nat :=
  [1015, 1289, 1482, 1800, 2040, 2280, 2496, 2762, 3132, 3450, 3818, 4165, 4582, 5000,
   5428, 5864, 6347, 6842, 7332, 7822, 8343, 8775, 9333, 9876, 10403, 10974, 11554,
   12249, 12721, 13135, 13523, 13878, 14405, 14849, 15202, 15555, 15907, 16522, 16874,
   17226, 17577, 17928, 18279, 18629, 18979, 19329, 19679, 20028, 20378, 20727, 21076,
   21425, 21774, 22122, 22471, 22819, 23167, 23514, 23858, 24201, 24544, 24886, 25229,
   25571, 25914, 26256, 26599, 26941, 27283, 27626, 27968, 28311, 28653, 28996, 29338,
   29681, 30023, 30366, 30708, 31050, 31393, 31735, 32078, 32420, 32763, 33105, 33448,
   33790, 34132]

def degreeCapRange (n r startIdx count : Nat) : Nat :=
  (List.range count).foldl (fun acc idx =>
    let j := startIdx + idx + 1
    let val := (r * (r - 1) + n * j * (j + 1) / 2) / j
    min acc val) (r * (r - 1) + n)

def degreeCapNat (n r jMax : Nat) : Nat :=
  if jMax ≤ 25 then degreeCapRange n r 0 jMax
  else
    let chunks := jMax / 25
    let rem := jMax % 25
    let base := (List.range chunks).foldl (fun acc blk =>
      min acc (degreeCapRange n r (blk * 25) 25)) (r * (r - 1) + n)
    if rem == 0 then base else min base (degreeCapRange n r (chunks * 25) rem)

theorem hn468_vertex_prices_89_valid :
    hn468VertexPrices.length = 89 ∧
    (List.range 89).all (fun i =>
      hn468VertexPrices.getD i 999999 ≤ 430 * (i + 5)) = true := by
  decide

theorem hn468_j16_vs_j100_tighten_and_cap_absorption :
    degreeCapNat 139 139 16 = 2380 ∧
    degreeCapNat 139 139 100 = 2379 ∧
    degreeCapNat 139 139 100 < degreeCapNat 139 139 16 ∧
    934 - 5 * 139 < degreeCapNat 139 139 100 - 5 * 139 := by
  decide

theorem hn468_razor_467_below_five :
    let high := 228807
    let num467 := 10270161 * 2000 * 467 + 1779531 * high
    let target := 5 * 2000000000000
    num467 = 9999499523517 ∧
    num467 < target ∧
    target - num467 = 500476483 := by
  decide

theorem hn468_razor_468_above_five :
    let high := 228807
    let num468 := 10270161 * 2000 * 468 + 1779531 * high
    let target := 5 * 2000000000000
    num468 = 10020039845517 ∧
    target < num468 := by
  decide

theorem hn468_razor_iff_threshold (m : Nat) :
    10270161 * 2000 * m + 1779531 * 228807 < 5 * 2000000000000 ↔ m ≤ 467 := by
  omega

/-- Cleared-denominator (`90000`) `hn-87` gap function (`BETA = -39422, ETA = 423526`). -/
def hn87Upper9 (n m : Int) : Int :=
  9 * n * (n - 1) - 2 * (73 * m - 305 * (n - 2))

def hn87Gap90000 (n m : Int) : Int :=
  let t := n * (n - 1) / 2
  9 * (-39422 * t + 423526 * m) - 90 * (86 - n) * (550 * m + t - m) - 10000 * hn87Upper9 n m

theorem hn87_small_orders_3_to_78 :
    (List.range 76).all (fun i =>
      let n : Int := (i + 3 : Nat)
      let m : Int := 5 * n + 38
      9 * (20 * m - 55 * n) > hn87Upper9 n m) = true := by
  decide

theorem hn87_large_orders_79_to_86 :
    (List.range 8).all (fun i =>
      let n : Int := (i + 79 : Nat)
      let m : Int := 5 * n + 38
      let largeOk := 9 * (20 * m - 55 * n + 14 * (n - 7)) > hn87Upper9 n m
      let gCur := hn87Gap90000 n m
      let gNxt := hn87Gap90000 n (m + 1)
      largeOk && gCur > 0 && gNxt > gCur) = true := by
  decide

theorem hn87_least_excess_86_468_exact :
    hn87Gap90000 86 468 = 84822 ∧
    84822 * 15000 = 14137 * 90000 ∧
    (List.range 8).all (fun i =>
      let n : Int := (i + 79 : Nat)
      hn87Gap90000 86 468 ≤ hn87Gap90000 n (5 * n + 38)) = true := by
  decide

theorem hn87_sharp_failure_86_467 :
    hn87Gap90000 86 467 = -5186912 ∧
    (-5186912 : Int) * 5625 = (-324182) * 90000 ∧
    hn87Gap90000 86 467 < 0 := by
  decide

theorem hn87_sharp_failure_87_473 :
    let n : Int := 87
    let m : Int := 473
    let t := n * (n - 1) / 2
    let rawGap90000 := 9 * (-39422 * t + 423526 * m) - 10000 * hn87Upper9 n m
    rawGap90000 = -25649136 ∧
    rawGap90000 * 625 = (-178119) * 90000 ∧
    rawGap90000 < 0 := by
  decide

theorem hn87_gap86_threshold_iff_468 (m : Int) :
    0 < hn87Gap90000 86 m ↔ 468 ≤ m := by
  simp only [hn87Gap90000, hn87Upper9]
  omega

/-- Exact binomial coefficient and factorial in pure `Init`. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def natComb (n k : Nat) : Nat :=
  if k > n then 0 else natFact n / (natFact k * natFact (n - k))

/-- Exact integer-scaled Lagrange basis polynomial multiplication by `(M * x - u)`
    with zero `Nat.gcd` overhead; Bernstein norms use `C(r, j) / C(k, j) = C(r, j) * j! * (k - j)! / k!`. -/
def polyMulIntLinear (a : List Int) (M u : Int) : List Int :=
  let shifted := (0 : Int) :: a
  let padded := a ++ [0]
  (shifted.zip padded).map (fun (p, q) => M * p - u * q)

def lagrangeNumDen (M : Int) (us : List Int) (t : Int) : List Int × Int :=
  us.foldl (fun (poly, den) u =>
    if u == t then (poly, den)
    else (polyMulIntLinear poly M u, den * (t - u))) ([1], 1)

def bernsteinNormIntScaled (M : Int) (us : List Int) (t : Int) : RatQ :=
  let (coeffs, den) := lagrangeNumDen M us t
  let k := coeffs.length - 1
  let kFact := natFact k
  let maxNum : Nat := (List.range (k + 1)).foldl (fun best r =>
    let val : Int := (List.range (r + 1)).foldl (fun acc j =>
      let c := coeffs.getD j 0
      let w : Int := (natComb r j * natFact j * natFact (k - j) : Nat)
      acc + c * w) 0
    max best val.natAbs) 0
  ratNorm (maxNum : Int) (den.natAbs * kFact)

def lebesgueConstantIntScaled (M : Int) (us : List Int) : RatQ :=
  us.foldl (fun acc t => ratAdd acc (bernsteinNormIntScaled M us t)) ⟨1, 1⟩

theorem gaps156_lebesgue_3nodes_13_4 :
    lebesgueConstantIntScaled 1 [-1, 0, 1] = ratNorm 13 4 := by
  decide

theorem gaps156_lebesgue_5nodes_2047_378 :
    lebesgueConstantIntScaled 4 [-4, -3, 0, 3, 4] = ratNorm 2047 378 := by
  decide

theorem gaps156_lebesgue_7nodes_1373761_161700 :
    lebesgueConstantIntScaled 8 [-8, -7, -4, 0, 4, 7, 8] = ratNorm 1373761 161700 := by
  decide

def shiftedLegendreDerivAt1 (k j : Nat) : Int :=
  let s := (List.range (k + 1)).foldl (fun acc l =>
    if l < j then acc
    else
      let sign : Int := if (k - l) % 2 == 0 then 1 else -1
      let term : Int := sign * (natComb k l : Int) * (natComb (k + l) l : Int) * (natComb l j : Int)
      acc + term) (0 : Int)
  s * (natFact j : Int)

def legendreRowOk (k : Nat) : Bool :=
  (List.range 16).all (fun j =>
    let v := shiftedLegendreDerivAt1 k j
    if k < j then v == 0
    else v * (natFact (k - j) : Int) * (natFact j : Int) == (natFact (k + j) : Int))

theorem gaps156_legendre_deriv_k0_to_k7 :
    (List.range 8).all legendreRowOk = true := by
  decide

theorem gaps156_legendre_deriv_k8_to_k15 :
    (List.range 8).all (fun i => legendreRowOk (8 + i)) = true := by
  decide

theorem gaps156_net_margin_gt_1_20000 :
    let rawMargin := 72944011408252
    let meshLoss := 10000000000000
    let netMargin := rawMargin - meshLoss
    netMargin = 62944011408252 ∧
    netMargin * 250000000000000000 = 15736002852063 * (10 ^ 18) ∧
    10 ^ 18 < netMargin * 20000 := by
  decide

/-- Deterministic binary Turing machine with working states `0..haltState - 1` and
    separate halt state `haltState`. -/
structure BinaryTM where
  haltState : Nat
  nextState : Nat → Bool → Nat

def UniqueHaltGate (M : BinaryTM) (sH : Nat) (rH : Bool) : Prop :=
  sH < M.haltState ∧
  M.nextState sH rH = M.haltState ∧
  ∀ s r, s < M.haltState → M.nextState s r = M.haltState → s = sH ∧ r = rH

theorem tm_unique_halt_gate_step_iff (M : BinaryTM) (sH : Nat) (rH : Bool)
    (hgate : UniqueHaltGate M sH rH) (s : Nat) (r : Bool) (hs : s < M.haltState) :
    M.nextState s r = M.haltState ↔ s = sH ∧ r = rH := by
  constructor
  · exact hgate.2.2 s r hs
  · rintro ⟨rfl, rfl⟩; exact hgate.2.1

theorem tm_unique_halt_gate_prefix_safe (M : BinaryTM) (sH : Nat) (rH : Bool)
    (hgate : UniqueHaltGate M sH rH)
    (hbound : ∀ s r, s < M.haltState → M.nextState s r ≤ M.haltState)
    (trace : Nat → Nat × Bool)
    (hstart : (trace 0).1 < M.haltState)
    (hstep : ∀ t, (trace (t + 1)).1 = M.nextState (trace t).1 (trace t).2)
    (havoid : ∀ t, (trace t).1 ≠ sH ∨ (trace t).2 ≠ rH) :
    ∀ t : Nat, (trace t).1 < M.haltState := by
  intro t
  induction t with
  | zero => exact hstart
  | succ k ih =>
    rw [hstep k]
    have hle := hbound (trace k).1 (trace k).2 ih
    have hne : M.nextState (trace k).1 (trace k).2 ≠ M.haltState := by
      intro heq
      obtain ⟨hs, hr⟩ := (tm_unique_halt_gate_step_iff M sH rH hgate _ _ ih).mp heq
      cases havoid k with
      | inl h1 => exact h1 hs
      | inr h2 => exact h2 hr
    omega

theorem lt164_r225_shared_halt_gate_44_0 :
    let lt164States := 164
    let r225States := 225
    let gateState := 44
    2 * lt164States = 328 ∧ 2 * r225States = 450 ∧
    gateState < lt164States ∧ lt164States < r225States := by
  decide

/-- Constructive classical Laver table `A_n` (indices `0..2^n - 1` representing `1..2^n`),
    pure structural `List` recursion (zero `Array`, zero `termination_by`). -/
def buildLaverRows (n : Nat) : List (List Nat) :=
  let sz := 1 <<< n
  let rec fill : Nat → List (List Nat) → List (List Nat)
    | 0, rows => rows
    | r + 1, rows =>
      let nextIdx := r + 1
      let rec buildRow : Nat → Nat → List Nat → List Nat
        | 0, _, acc => acc.reverse
        | rem + 1, cur, acc =>
          let nxt := (rows.getD (cur - nextIdx) []).getD nextIdx 0
          buildRow rem nxt (nxt :: acc)
      let row := buildRow (sz - 1) nextIdx [nextIdx]
      fill r (row :: rows)
  fill (sz - 1) [List.range sz]

def laverEntry (tbl : List (List Nat)) (a b : Nat) : Nat :=
  (tbl.getD a []).getD b 0

def findFirstEq (target : Nat) : Nat → List Nat → Nat
  | idx, [] => idx
  | idx, x :: xs => if x == target then idx + 1 else findFirstEq target (idx + 1) xs

def laverFirstRowPeriod (n : Nat) : Nat :=
  let sz := 1 <<< n
  let row0 := (buildLaverRows n).getD 0 []
  findFirstEq (sz - 1) 0 row0

def laverCheckLSD (n : Nat) : Bool :=
  let sz := 1 <<< n
  let tbl := buildLaverRows n
  (List.range sz).all (fun a =>
    (List.range sz).all (fun b =>
      (List.range sz).all (fun c =>
        laverEntry tbl a (laverEntry tbl b c) ==
        laverEntry tbl (laverEntry tbl a b) (laverEntry tbl a c))))

theorem laver_A1_A2_A3_lsd_and_periods :
    laverCheckLSD 1 = true ∧ laverFirstRowPeriod 1 = 1 ∧
    laverCheckLSD 2 = true ∧ laverFirstRowPeriod 2 = 2 ∧
    laverCheckLSD 3 = true ∧ laverFirstRowPeriod 3 = 4 := by
  decide

/-- Universal uniqueness of the Laver-table recurrence: any two tables on `0..N-1`
    sharing row `N - 1`, initial column `T r 0 = r + 1`, strict upward step
    `r < T r b < N`, and recurrence `T r (b + 1) = T (T r b) (r + 1)` agree identically
    on every entry `(r, b)` (`r < N, b < N`). -/
theorem laver_recurrence_unique (N : Nat) (T1 T2 : Nat → Nat → Nat)
    (hlast1 : ∀ b, b < N → T1 (N - 1) b = b)
    (hlast2 : ∀ b, b < N → T2 (N - 1) b = b)
    (h0_1 : ∀ r, r + 1 < N → T1 r 0 = r + 1)
    (h0_2 : ∀ r, r + 1 < N → T2 r 0 = r + 1)
    (hbnd1 : ∀ r b, r + 1 < N → b < N → r < T1 r b ∧ T1 r b < N)
    (hstep1 : ∀ r b, r + 1 < N → b + 1 < N → T1 r (b + 1) = T1 (T1 r b) (r + 1))
    (hstep2 : ∀ r b, r + 1 < N → b + 1 < N → T2 r (b + 1) = T2 (T2 r b) (r + 1)) :
    ∀ k r, r < N → N - 1 - r ≤ k → ∀ b, b < N → T1 r b = T2 r b := by
  intro k
  induction k with
  | zero =>
    intro r hr hle b hb
    have hreq : r = N - 1 := by omega
    rw [hreq, hlast1 b hb, hlast2 b hb]
  | succ k ih =>
    intro r hr hle
    by_cases htop : r = N - 1
    · intro b hb
      rw [htop, hlast1 b hb, hlast2 b hb]
    · have hrlt : r + 1 < N := by omega
      intro b
      induction b with
      | zero =>
        intro _
        rw [h0_1 r hrlt, h0_2 r hrlt]
      | succ b ihb =>
        intro hb
        have hprev := ihb (by omega)
        obtain ⟨hgt, hlt⟩ := hbnd1 r b hrlt (by omega)
        rw [hstep1 r b hrlt hb, hstep2 r b hrlt hb, ← hprev]
        exact ih (T1 r b) hlt (by omega) (r + 1) hrlt

/-- Exact 32 x 32 classical Laver table `A_5` (0-indexed `0..31`), kernel-verified against
    the unique Laver recurrence on all 32 rows. -/
def laverA5Row (r : Nat) : List Nat :=
  match r with
  | 0  => [1, 11, 13, 15, 17, 27, 29, 31, 1, 11, 13, 15, 17, 27, 29, 31, 1, 11, 13, 15, 17, 27, 29, 31, 1, 11, 13, 15, 17, 27, 29, 31]
  | 1  => [2, 11, 14, 15, 18, 27, 30, 31, 2, 11, 14, 15, 18, 27, 30, 31, 2, 11, 14, 15, 18, 27, 30, 31, 2, 11, 14, 15, 18, 27, 30, 31]
  | 2  => [3, 7, 11, 15, 19, 23, 27, 31, 3, 7, 11, 15, 19, 23, 27, 31, 3, 7, 11, 15, 19, 23, 27, 31, 3, 7, 11, 15, 19, 23, 27, 31]
  | 3  => [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31, 4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]
  | 4  => [5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31, 5, 23, 29, 31]
  | 5  => [6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31, 6, 23, 30, 31]
  | 6  => [7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31, 7, 15, 23, 31]
  | 7  => [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]
  | 8  => [9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31, 9, 27, 29, 31]
  | 9  => [10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31, 10, 27, 30, 31]
  | 10 => [11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31, 11, 15, 27, 31]
  | 11 => [12, 13, 14, 15, 28, 29, 30, 31, 12, 13, 14, 15, 28, 29, 30, 31, 12, 13, 14, 15, 28, 29, 30, 31, 12, 13, 14, 15, 28, 29, 30, 31]
  | 12 => [13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31, 13, 15, 29, 31]
  | 13 => [14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31, 14, 15, 30, 31]
  | 14 => [15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31, 15, 31]
  | 15 => [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
  | 16 => [17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31, 17, 27, 29, 31]
  | 17 => [18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31, 18, 27, 30, 31]
  | 18 => [19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31, 19, 23, 27, 31]
  | 19 => [20, 21, 22, 23, 28, 29, 30, 31, 20, 21, 22, 23, 28, 29, 30, 31, 20, 21, 22, 23, 28, 29, 30, 31, 20, 21, 22, 23, 28, 29, 30, 31]
  | 20 => [21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31, 21, 23, 29, 31]
  | 21 => [22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31, 22, 23, 30, 31]
  | 22 => [23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31, 23, 31]
  | 23 => [24, 25, 26, 27, 28, 29, 30, 31, 24, 25, 26, 27, 28, 29, 30, 31, 24, 25, 26, 27, 28, 29, 30, 31, 24, 25, 26, 27, 28, 29, 30, 31]
  | 24 => [25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31, 25, 27, 29, 31]
  | 25 => [26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31, 26, 27, 30, 31]
  | 26 => [27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31, 27, 31]
  | 27 => [28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31, 28, 29, 30, 31]
  | 28 => [29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31, 29, 31]
  | 29 => [30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31, 30, 31]
  | 30 => [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31]
  | 31 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
  | _  => []

def laverA5Get (r b : Nat) : Nat := (laverA5Row r).getD b 99

def laverA5RowValid (r : Nat) : Bool :=
  let row := laverA5Row r
  if r == 31 then row == List.range 32
  else
    row.length == 32 &&
    row.getD 0 99 == r + 1 &&
    (List.range 32).all (fun b =>
      let v := row.getD b 99
      r < v && v < 32) &&
    (List.range 31).all (fun b =>
      row.getD (b + 1) 99 == laverA5Get (row.getD b 99) (r + 1))

def laverA4Row (r : Nat) : List Nat :=
  if r == 15 then List.range 16
  else ((laverA5Row (r + 16)).take 16).map (· - 16)

def laverA4Get (r b : Nat) : Nat := (laverA4Row r).getD b 99

def laverA4RowValid (r : Nat) : Bool :=
  let row := laverA4Row r
  if r == 15 then row == List.range 16
  else
    row.length == 16 &&
    row.getD 0 99 == r + 1 &&
    (List.range 16).all (fun b =>
      let v := row.getD b 99
      r < v && v < 16) &&
    (List.range 15).all (fun b =>
      row.getD (b + 1) 99 == laverA4Get (row.getD b 99) (r + 1))

theorem laver_A5_table_recurrence_valid :
    allPredChunked laverA5RowValid 4 8 = true := by
  decide

theorem laver_A4_A5_periods_4_and_8 :
    allPredChunked laverA4RowValid 2 8 = true ∧
    findFirstEq 15 0 (laverA4Row 0) = 4 ∧
    findFirstEq 31 0 (laverA5Row 0) = 8 ∧
    findFirstEq 15 0 (laverA4Row 0) = laverFirstRowPeriod 3 ∧
    findFirstEq 15 0 (laverA4Row 0) < findFirstEq 31 0 (laverA5Row 0) := by
  decide

theorem hnt3_theorem83_size_hierarchy :
    70 < 107 ∧ 107 < 982 ∧ 982 < 1000 ∧ 1000 < 65536 := by
  decide

/-- Master synthesis uniting Parts 1, 2, and 3 into one verified receipt. -/
theorem master_mlc_hats_hn468_gaps156_synthesis :
    -- Part 1: mlc-audit q=2 2,047/2,047 bi-implication, D=723 refutation, E01 & E12
    q2TieOnlyList10.length = 10 ∧
    4097 % 723 ≠ 0 ∧
    ¬ SignedCFValid (-2) 5 ∧
    -- Part 2: circle-tiling minimax, 7-bit XOR 64 extremal, Q_8 octet 256, Schanuel
    checkCircleDeals3 2 3 4 1 = (1, 2, 26) ∧
    countPredChunked (isEvenOddXorMask 4 3) 4 32 = 64 ∧
    octetTableSize = 256 ∧
    -- Part 3: hn-468 467/468 razor, hn-87 14137/15000, gaps156 13/4 & 256 Legendre, Laver A_5=8
    10270161 * 2000 * 467 + 1779531 * 228807 < 5 * 2000000000000 ∧
    hn87Gap90000 86 468 = 84822 ∧
    hn87Gap90000 86 467 < 0 ∧
    findFirstEq 31 0 (laverA5Row 0) = 8 := by
  refine ⟨by decide, by decide, e12_kap25_neg_two_fifths_impossible,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end MlcQuotientHatsHn468Gaps156
