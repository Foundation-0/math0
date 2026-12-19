import Init

namespace RectangularDavenport

def InRect (m n x y : Int) : Prop :=
  -m ≤ x ∧ x ≤ m ∧ -n ≤ y ∧ y ≤ n

def ZeroSum3 (x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int) : Prop :=
  a1 * x1 + a2 * x2 + a3 * x3 = 0 ∧ a1 * y1 + a2 * y2 + a3 * y3 = 0

def Minimal3 (x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int) : Prop :=
  ∀ b1 b2 b3 : Int,
    0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 →
    0 < b1 + b2 + b3 →
    ZeroSum3 x1 y1 x2 y2 x3 y3 b1 b2 b3 →
    b1 = a1 ∧ b2 = a2 ∧ b3 = a3

def MinZeroSum3 (m n l : Int) : Prop :=
  ∃ x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int,
    InRect m n x1 y1 ∧ InRect m n x2 y2 ∧ InRect m n x3 y3 ∧
    (x1, y1) ≠ (x2, y2) ∧ (x2, y2) ≠ (x3, y3) ∧ (x3, y3) ≠ (x1, y1) ∧
    0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧
    l = a1 + a2 + a3 ∧
    ZeroSum3 x1 y1 x2 y2 x3 y3 a1 a2 a3 ∧
    Minimal3 x1 y1 x2 y2 x3 y3 a1 a2 a3

def Circuit (m n l : Int) : Prop :=
  ∃ x y z u v w a b c p q r : Int,
    -m ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ m ∧
    -n ≤ u ∧ u ≤ w ∧ w ≤ n ∧ -n ≤ v ∧ v ≤ n ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x * v - y * u ∧ l = a + b + c ∧
    a * x + b * y + c * z = 0 ∧ a * u + b * v + c * w = 0 ∧
    p * a + q * b + r * l = 1

def Test (m n l : Int) : Prop :=
  ∃ i j p q r : Int,
    0 < i ∧ 0 < j ∧ l = 2 * m * (2 * n) - i * j ∧
    p * (n * (2 * m - i)) + q * (m * (2 * n - j)) + r * l = 1

def AdmissiblePair (m n i j : Int) : Prop :=
  0 < i ∧ 0 < j ∧
  Int.gcd i m = 1 ∧ Int.gcd j n = 1 ∧ Int.gcd (2 * m - i) (2 * n - j) = 1

def SpectrumTest (m n l : Int) : Prop :=
  ∃ i j : Int, AdmissiblePair m n i j ∧ l = 4 * m * n - i * j

/-! ### Part 1: Bezout identity and exact coprimality equivalence -/

theorem nat_bezout (a b : Nat) : ∃ u v : Int, u * a + v * b = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      exact ⟨0, 1, by simp⟩
    · have hpos : 0 < a := Nat.pos_of_ne_zero ha
      have hlt : b % a < a := Nat.mod_lt b hpos
      obtain ⟨u, v, huv⟩ := ih (b % a) hlt a
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      have hdiv : (b : Int) = (a : Int) * (b / a : Nat) + (b % a : Nat) := by
        have h := Nat.div_add_mod b a
        omega
      refine ⟨v - u * (b / a : Nat), u, ?_⟩
      rw [hgcd, ← huv]
      have hmod : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * (b / a : Nat) := by omega
      rw [hmod]
      grind

theorem int_bezout (a b : Int) : ∃ u v : Int, u * a + v * b = (Int.gcd a b : Int) := by
  obtain ⟨u, v, huv⟩ := nat_bezout a.natAbs b.natAbs
  have hgcd : Int.gcd a b = Nat.gcd a.natAbs b.natAbs := rfl
  rw [hgcd, ← huv]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · refine ⟨u, v, ?_⟩
    have h1 : (a.natAbs : Int) = a := Int.natAbs_of_nonneg ha
    have h2 : (b.natAbs : Int) = b := Int.natAbs_of_nonneg hb
    rw [h1, h2]
  · refine ⟨u, -v, ?_⟩
    have h1 : (a.natAbs : Int) = a := Int.natAbs_of_nonneg ha
    have h2 : (b.natAbs : Int) = -b := by omega
    rw [h1, h2]; grind
  · refine ⟨-u, v, ?_⟩
    have h1 : (a.natAbs : Int) = -a := by omega
    have h2 : (b.natAbs : Int) = b := Int.natAbs_of_nonneg hb
    rw [h1, h2]; grind
  · refine ⟨-u, -v, ?_⟩
    have h1 : (a.natAbs : Int) = -a := by omega
    have h2 : (b.natAbs : Int) = -b := by omega
    rw [h1, h2]; grind

theorem int_gcd_eq_one_iff (a b : Int) : Int.gcd a b = 1 ↔ ∃ u v : Int, u * a + v * b = 1 := by
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := int_bezout a b
    rw [h] at huv
    exact ⟨u, v, huv⟩
  · rintro ⟨u, v, huv⟩
    obtain ⟨da, hda⟩ := Int.gcd_dvd_left a b
    obtain ⟨db, hdb⟩ := Int.gcd_dvd_right a b
    have hdvd : (Int.gcd a b : Int) ∣ 1 := by
      refine ⟨u * da + v * db, ?_⟩
      rw [← huv, hda, hdb]
      grind
    have hle : (Int.gcd a b : Int) ≤ 1 := Int.le_of_dvd (by omega) hdvd
    have hne : Int.gcd a b ≠ 0 := by
      intro h0
      rw [h0] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      omega
    omega

theorem test_iff_spectrumTest {m n l : Int} : Test m n l ↔ SpectrumTest m n l := by
  constructor
  · rintro ⟨i, j, p, q, r, hi, hj, hl, hbez⟩
    refine ⟨i, j, ⟨hi, hj, ?_, ?_, ?_⟩, by grind⟩
    · exact (int_gcd_eq_one_iff i m).2
        ⟨-n * p - j * r, 2 * n * p + q * (2 * n - j) + 4 * n * r, by grind⟩
    · exact (int_gcd_eq_one_iff j n).2
        ⟨-m * q - i * r, p * (2 * m - i) + 2 * m * q + 4 * m * r, by grind⟩
    · exact (int_gcd_eq_one_iff (2 * m - i) (2 * n - j)).2
        ⟨p * n + r * j, q * m + 2 * r * m, by grind⟩
  · rintro ⟨i, j, ⟨hi, hj, h1, h2, h3⟩, hl⟩
    obtain ⟨a1, b1, hb1⟩ := (int_gcd_eq_one_iff i m).1 h1
    obtain ⟨a2, b2, hb2⟩ := (int_gcd_eq_one_iff j n).1 h2
    obtain ⟨a3, b3, hb3⟩ := (int_gcd_eq_one_iff (2 * m - i) (2 * n - j)).1 h3
    refine ⟨i, j, a3 * b2 - 2 * b3 * a1, b3 * b1 - 2 * a3 * a2, a3 * a2 + b3 * a1,
      hi, hj, by grind, by grind⟩

/-! ### Part 2: Collinear (rank <= 1) upper bound -/

theorem min1D_pos_pos_neg {M c1 c2 c3 a1 a2 a3 : Int}
    (hc1 : 0 < c1) (hc1M : c1 ≤ M) (hc2 : 0 < c2) (hc2M : c2 ≤ M)
    (hc3 : 0 < c3) (hc3M : c3 ≤ M)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (_ha3 : 0 < a3)
    (hsum : a1 * c1 + a2 * c2 = a3 * c3)
    (hmin : ∀ b1 b2 b3 : Int,
      0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 →
      0 < b1 + b2 + b3 → b1 * c1 + b2 * c2 = b3 * c3 →
      b1 = a1 ∧ b2 = a2 ∧ b3 = a3) :
    a1 + a2 + a3 ≤ 4 * M - 3 := by
  have ha1_lt : a1 < c3 := by
    by_cases h : c3 ≤ a1
    · have h1 := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ c1 by omega)
      have h2 := Int.mul_pos ha2 hc2
      have h3 : c1 * c3 < a3 * c3 := by rw [Int.mul_comm c1 c3]; omega
      have h4 := Int.lt_of_mul_lt_mul_right h3 (by omega)
      have hm := hmin c3 0 c1 (by omega) h (by omega) (by omega) (by omega) (by omega)
        (by omega) (by grind)
      omega
    · omega
  have ha2_lt : a2 < c3 := by
    by_cases h : c3 ≤ a2
    · have h1 := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ c2 by omega)
      have h2 := Int.mul_pos ha1 hc1
      have h3 : c2 * c3 < a3 * c3 := by rw [Int.mul_comm c2 c3]; omega
      have h4 := Int.lt_of_mul_lt_mul_right h3 (by omega)
      have hm := hmin 0 c3 c2 (by omega) (by omega) (by omega) h (by omega) (by omega)
        (by omega) (by grind)
      omega
    · omega
  have ha3_lt : a3 < 2 * M := by
    have h1 := Int.mul_le_mul (show a1 ≤ c3 - 1 by omega) hc1M (by omega) (by omega)
    have h2 := Int.mul_le_mul (show a2 ≤ c3 - 1 by omega) hc2M (by omega) (by omega)
    have h3 : a3 * c3 < (2 * M) * c3 := by
      have : (c3 - 1) * M + (c3 - 1) * M = (2 * M) * c3 - 2 * M := by grind
      omega
    exact Int.lt_of_mul_lt_mul_right h3 (by omega)
  omega

theorem min1D_bound {M x1 x2 x3 a1 a2 a3 : Int}
    (hx1l : -M ≤ x1) (hx1r : x1 ≤ M) (hx1ne : x1 ≠ 0)
    (hx2l : -M ≤ x2) (hx2r : x2 ≤ M) (hx2ne : x2 ≠ 0)
    (hx3l : -M ≤ x3) (hx3r : x3 ≤ M) (hx3ne : x3 ≠ 0)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hsum : a1 * x1 + a2 * x2 + a3 * x3 = 0)
    (hmin : ∀ b1 b2 b3 : Int,
      0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 →
      0 < b1 + b2 + b3 → b1 * x1 + b2 * x2 + b3 * x3 = 0 →
      b1 = a1 ∧ b2 = a2 ∧ b3 = a3) :
    a1 + a2 + a3 ≤ 4 * M - 3 := by
  by_cases s1 : 0 < x1 <;> by_cases s2 : 0 < x2 <;> by_cases s3 : 0 < x3
  · have := Int.mul_pos ha1 s1; have := Int.mul_pos ha2 s2; have := Int.mul_pos ha3 s3; omega
  · exact min1D_pos_pos_neg s1 hx1r s2 hx2r (show 0 < -x3 by omega) (by omega)
      ha1 ha2 ha3 (by grind) (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 h8 =>
        hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 (by grind))
  · have h := min1D_pos_pos_neg s1 hx1r s3 hx3r (show 0 < -x2 by omega) (by omega)
      ha1 ha3 ha2 (by grind) (fun b1 b3 b2 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hm := hmin b1 b2 b3 h1 h2 h5 h6 h3 h4 (by omega) (by grind)
        exact ⟨hm.1, hm.2.2, hm.2.1⟩)
    omega
  · have h := min1D_pos_pos_neg (show 0 < -x2 by omega) (by omega) (show 0 < -x3 by omega) (by omega)
      s1 hx1r ha2 ha3 ha1 (by grind) (fun b2 b3 b1 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hm := hmin b1 b2 b3 h5 h6 h1 h2 h3 h4 (by omega) (by grind)
        exact ⟨hm.2.1, hm.2.2, hm.1⟩)
    omega
  · have h := min1D_pos_pos_neg s2 hx2r s3 hx3r (show 0 < -x1 by omega) (by omega)
      ha2 ha3 ha1 (by grind) (fun b2 b3 b1 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hm := hmin b1 b2 b3 h5 h6 h1 h2 h3 h4 (by omega) (by grind)
        exact ⟨hm.2.1, hm.2.2, hm.1⟩)
    omega
  · have h := min1D_pos_pos_neg (show 0 < -x1 by omega) (by omega) (show 0 < -x3 by omega) (by omega)
      s2 hx2r ha1 ha3 ha2 (by grind) (fun b1 b3 b2 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hm := hmin b1 b2 b3 h1 h2 h5 h6 h3 h4 (by omega) (by grind)
        exact ⟨hm.1, hm.2.2, hm.2.1⟩)
    omega
  · exact min1D_pos_pos_neg (show 0 < -x1 by omega) (by omega) (show 0 < -x2 by omega) (by omega)
      s3 hx3r ha1 ha2 ha3 (by grind) (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 h8 =>
        hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 (by grind))
  · have := Int.mul_pos ha1 (show 0 < -x1 by omega)
    have := Int.mul_pos ha2 (show 0 < -x2 by omega)
    have := Int.mul_pos ha3 (show 0 < -x3 by omega)
    grind

theorem collinear_le_threshold {m n x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hr1 : InRect m n x1 y1) (hr2 : InRect m n x2 y2) (hr3 : InRect m n x3 y3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hz : ZeroSum3 x1 y1 x2 y2 x3 y3 a1 a2 a3)
    (hmin : Minimal3 x1 y1 x2 y2 x3 y3 a1 a2 a3)
    (hcol : x1 * y2 - x2 * y1 = 0) :
    a1 + a2 + a3 ≤ 4 * m * n - 2 * m := by
  have hnz1 : x1 ≠ 0 ∨ y1 ≠ 0 := by
    by_cases hx : x1 = 0
    · by_cases hy : y1 = 0
      · have := hmin 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) ⟨by grind, by grind⟩
        omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hnz2 : x2 ≠ 0 ∨ y2 ≠ 0 := by
    by_cases hx : x2 = 0
    · by_cases hy : y2 = 0
      · have := hmin 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) ⟨by grind, by grind⟩
        omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hnz3 : x3 ≠ 0 ∨ y3 ≠ 0 := by
    by_cases hx : x3 = 0
    · by_cases hy : y3 = 0
      · have := hmin 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) ⟨by grind, by grind⟩
        omega
      · exact Or.inr hy
    · exact Or.inl hx
  obtain ⟨hzx, hzy⟩ := hz
  have hdet2 : x3 * y1 - x1 * y3 = 0 := by
    have hmul : a3 * (x3 * y1 - x1 * y3) = a2 * (x1 * y2 - x2 * y1) := by grind
    rw [hcol] at hmul
    have h0 : a3 * (x3 * y1 - x1 * y3) = 0 := by omega
    rcases Int.mul_eq_zero.1 h0 with h | h
    · omega
    · exact h
  have hbound : 4 * n - 3 ≤ 4 * m * n - 2 * m := by
    have h1 := Int.mul_le_mul_of_nonneg_left (show 2 ≤ m by omega) (show 0 ≤ n by omega)
    have h2 := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (show 0 ≤ 2 * n - 1 by omega)
    grind
  rcases hnz1 with hx1 | hy1
  · have hx2 : x2 ≠ 0 := by
      intro h0
      rw [h0] at hcol
      have : x1 * y2 = 0 := by omega
      rcases Int.mul_eq_zero.1 this with h | h
      · exact hx1 h
      · rcases hnz2 with h2 | h2
        · exact h2 h0
        · exact h2 h
    have hx3 : x3 ≠ 0 := by
      intro h0
      rw [h0] at hdet2
      have : x1 * y3 = 0 := by omega
      rcases Int.mul_eq_zero.1 this with h | h
      · exact hx1 h
      · rcases hnz3 with h3 | h3
        · exact h3 h0
        · exact h3 h
    have h1d := min1D_bound hr1.1 hr1.2.1 hx1 hr2.1 hr2.2.1 hx2 hr3.1 hr3.2.1 hx3
      ha1 ha2 ha3 hzx (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hby : x1 * (b1 * y1 + b2 * y2 + b3 * y3) = 0 := by grind
        rcases Int.mul_eq_zero.1 hby with h | h
        · exact False.elim (hx1 h)
        · exact hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 ⟨h8, h⟩)
    omega
  · have hy2 : y2 ≠ 0 := by
      intro h0
      rw [h0] at hcol
      have : x2 * y1 = 0 := by omega
      rcases Int.mul_eq_zero.1 this with h | h
      · rcases hnz2 with h2 | h2
        · exact h2 h
        · exact h2 h0
      · exact hy1 h
    have hy3 : y3 ≠ 0 := by
      intro h0
      rw [h0] at hdet2
      have : x3 * y1 = 0 := by omega
      rcases Int.mul_eq_zero.1 this with h | h
      · rcases hnz3 with h3 | h3
        · exact h3 h
        · exact h3 h0
      · exact hy1 h
    have h1d := min1D_bound hr1.2.2.1 hr1.2.2.2 hy1 hr2.2.2.1 hr2.2.2.2 hy2 hr3.2.2.1 hr3.2.2.2 hy3
      ha1 ha2 ha3 hzy (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hbx : y1 * (b1 * x1 + b2 * x2 + b3 * x3) = 0 := by grind
        rcases Int.mul_eq_zero.1 hbx with h | h
        · exact False.elim (hy1 h)
        · exact hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 ⟨h, h8⟩)
    omega

/-! ### Part 3: Rank-two minimality <=> Bezout & full normalization to Circuit -/

theorem minimal3_bezout {x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hz : ZeroSum3 x1 y1 x2 y2 x3 y3 a1 a2 a3)
    (hmin : Minimal3 x1 y1 x2 y2 x3 y3 a1 a2 a3) :
    ∃ p q r : Int, p * a1 + q * a2 + r * (a1 + a2 + a3) = 1 := by
  let g23 : Nat := Int.gcd a2 a3
  let g : Nat := Int.gcd a1 (g23 : Int)
  have hg_pos : 0 < g := by
    by_cases h0 : g = 0
    · obtain ⟨k, hk⟩ := Int.gcd_dvd_left a1 (g23 : Int)
      have : a1 = 0 := by
        change a1 = (g : Int) * k at hk
        rw [h0] at hk
        omega
      omega
    · omega
  have hg1 : g = 1 := by
    by_cases hge : 2 ≤ g
    · obtain ⟨b1, hb1⟩ := Int.gcd_dvd_left a1 (g23 : Int)
      obtain ⟨k23, hk23⟩ := Int.gcd_dvd_right a1 (g23 : Int)
      obtain ⟨c2, hc2⟩ := Int.gcd_dvd_left a2 a3
      obtain ⟨c3, hc3⟩ := Int.gcd_dvd_right a2 a3
      let b2 := k23 * c2
      let b3 := k23 * c3
      have h1 : (g : Int) * b1 = a1 := hb1.symm
      have h2 : (g : Int) * b2 = a2 := by
        change (g : Int) * (k23 * c2) = a2
        have : (g23 : Int) = (g : Int) * k23 := hk23
        have : a2 = (g23 : Int) * c2 := hc2
        grind
      have h3 : (g : Int) * b3 = a3 := by
        change (g : Int) * (k23 * c3) = a3
        have : (g23 : Int) = (g : Int) * k23 := hk23
        have : a3 = (g23 : Int) * c3 := hc3
        grind
      have hb1p : 0 < b1 := Int.pos_of_mul_pos_right (show 0 < (g : Int) * b1 by omega) (by omega)
      have hb2p : 0 < b2 := Int.pos_of_mul_pos_right (show 0 < (g : Int) * b2 by omega) (by omega)
      have hb3p : 0 < b3 := Int.pos_of_mul_pos_right (show 0 < (g : Int) * b3 by omega) (by omega)
      have hb1l : b1 < a1 := by
        have := Int.mul_le_mul_of_nonneg_right (show (2 : Int) ≤ (g : Int) by omega) (by omega : 0 ≤ b1)
        omega
      have hb2l : b2 ≤ a2 := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (g : Int) by omega) (by omega : 0 ≤ b2)
        omega
      have hb3l : b3 ≤ a3 := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (g : Int) by omega) (by omega : 0 ≤ b3)
        omega
      obtain ⟨hzx, hzy⟩ := hz
      have hbzx : b1 * x1 + b2 * x2 + b3 * x3 = 0 := by
        have hmul : (g : Int) * (b1 * x1 + b2 * x2 + b3 * x3) = 0 := by grind
        rcases Int.mul_eq_zero.1 hmul with h | h
        · omega
        · exact h
      have hbzy : b1 * y1 + b2 * y2 + b3 * y3 = 0 := by
        have hmul : (g : Int) * (b1 * y1 + b2 * y2 + b3 * y3) = 0 := by grind
        rcases Int.mul_eq_zero.1 hmul with h | h
        · omega
        · exact h
      have hm := hmin b1 b2 b3 (by omega) (by omega) (by omega) hb2l (by omega) hb3l
        (by omega) ⟨hbzx, hbzy⟩
      omega
    · omega
  obtain ⟨u1, v1, h1⟩ := int_bezout a1 (g23 : Int)
  obtain ⟨u2, v2, h2⟩ := int_bezout a2 a3
  have h1' : u1 * a1 + v1 * (g23 : Int) = 1 := by
    change u1 * a1 + v1 * (g23 : Int) = (g : Int) at h1
    rw [hg1] at h1
    exact h1
  have h2' : u2 * a2 + v2 * a3 = (g23 : Int) := h2
  exact ⟨u1 - v1 * v2, v1 * u2 - v1 * v2, v1 * v2, by grind⟩

theorem sorted_pos_to_circuit {m n x y z u v w a b c p q r : Int}
    (hx : -m ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ m)
    (hu : -n ≤ u) (hu2 : u ≤ n) (hv : -n ≤ v) (hv2 : v ≤ n) (hw : -n ≤ w) (hw2 : w ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdet : 0 < x * v - y * u)
    (hx0 : a * x + b * y + c * z = 0) (hy0 : a * u + b * v + c * w = 0)
    (hbez : p * a + q * b + r * (a + b + c) = 1) :
    Circuit m n (a + b + c) := by
  by_cases huw : u ≤ w
  · exact ⟨x, y, z, u, v, w, a, b, c, p, q, r,
      hx, hxy, hyz, hz, hu, huw, hw2, hv, hv2, ha, hb, hc, hdet, rfl, hx0, hy0, hbez⟩
  · have hdet1 : 0 < y * w - z * v := by
      have hmul : c * (y * w - z * v) = a * (x * v - y * u) := by grind
      have hpos : 0 < c * (y * w - z * v) := by
        rw [hmul]; exact Int.mul_pos ha hdet
      exact Int.pos_of_mul_pos_right hpos hc
    refine ⟨-z, -y, -x, w, v, u, c, b, a, -p, q - p, r + p,
      by omega, by omega, by omega, by omega,
      hw, by omega, hu2, hv, hv2,
      hc, hb, ha, by grind, by omega, by grind, by grind, by grind⟩

theorem sorted_to_circuit {m n x y z u v w a b c p q r : Int}
    (hx : -m ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ m)
    (hu : -n ≤ u) (hu2 : u ≤ n) (hv : -n ≤ v) (hv2 : v ≤ n) (hw : -n ≤ w) (hw2 : w ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdet : x * v - y * u ≠ 0)
    (hx0 : a * x + b * y + c * z = 0) (hy0 : a * u + b * v + c * w = 0)
    (hbez : p * a + q * b + r * (a + b + c) = 1) :
    Circuit m n (a + b + c) := by
  by_cases hpos : 0 < x * v - y * u
  · exact sorted_pos_to_circuit hx hxy hyz hz hu hu2 hv hv2 hw hw2 ha hb hc hpos hx0 hy0 hbez
  · exact sorted_pos_to_circuit (u := -u) (v := -v) (w := -w) hx hxy hyz hz
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ha hb hc (by grind) hx0 (by grind) hbez

theorem rank2_normalizes_to_circuit {m n x1 y1 x2 y2 x3 y3 a1 a2 a3 p q r : Int}
    (hr1 : InRect m n x1 y1) (hr2 : InRect m n x2 y2) (hr3 : InRect m n x3 y3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hz : ZeroSum3 x1 y1 x2 y2 x3 y3 a1 a2 a3)
    (hbez : p * a1 + q * a2 + r * (a1 + a2 + a3) = 1)
    (hdet : x1 * y2 - x2 * y1 ≠ 0) :
    Circuit m n (a1 + a2 + a3) := by
  obtain ⟨hzx, hzy⟩ := hz
  have hdet1 : x2 * y3 - x3 * y2 ≠ 0 := by
    intro h0
    have hmul : a3 * (x2 * y3 - x3 * y2) = a1 * (x1 * y2 - x2 * y1) := by grind
    rw [h0] at hmul
    have : a1 * (x1 * y2 - x2 * y1) = 0 := by omega
    rcases Int.mul_eq_zero.1 this with h | h
    · omega
    · exact hdet h
  have hdet2 : x3 * y1 - x1 * y3 ≠ 0 := by
    intro h0
    have hmul : a3 * (x3 * y1 - x1 * y3) = a2 * (x1 * y2 - x2 * y1) := by grind
    rw [h0] at hmul
    have : a2 * (x1 * y2 - x2 * y1) = 0 := by omega
    rcases Int.mul_eq_zero.1 this with h | h
    · omega
    · exact hdet h
  by_cases h12 : x1 ≤ x2
  · by_cases h23 : x2 ≤ x3
    · -- x1 ≤ x2 ≤ x3
      exact sorted_to_circuit hr1.1 h12 h23 hr3.2.1
        hr1.2.2.1 hr1.2.2.2 hr2.2.2.1 hr2.2.2.2 hr3.2.2.1 hr3.2.2.2
        ha1 ha2 ha3 hdet hzx hzy hbez
    · by_cases h13 : x1 ≤ x3
      · -- x1 ≤ x3 ≤ x2
        have h := sorted_to_circuit (p := p - q) (q := -q) (r := r + q)
          hr1.1 h13 (by omega) hr2.2.1
          hr1.2.2.1 hr1.2.2.2 hr3.2.2.1 hr3.2.2.2 hr2.2.2.1 hr2.2.2.2
          ha1 ha3 ha2 (by intro h0; exact hdet2 (by omega))
          (by grind) (by grind) (by grind)
        simpa [show a1 + a3 + a2 = a1 + a2 + a3 by omega] using h
      · -- x3 ≤ x1 ≤ x2
        have h := sorted_to_circuit (p := -q) (q := p - q) (r := r + q)
          hr3.1 (by omega) h12 hr2.2.1
          hr3.2.2.1 hr3.2.2.2 hr1.2.2.1 hr1.2.2.2 hr2.2.2.1 hr2.2.2.2
          ha3 ha1 ha2 hdet2
          (by grind) (by grind) (by grind)
        simpa [show a3 + a1 + a2 = a1 + a2 + a3 by omega] using h
  · by_cases h13 : x1 ≤ x3
    · -- x2 ≤ x1 ≤ x3
      have h := sorted_to_circuit (p := q) (q := p) (r := r)
        hr2.1 (by omega) h13 hr3.2.1
        hr2.2.2.1 hr2.2.2.2 hr1.2.2.1 hr1.2.2.2 hr3.2.2.1 hr3.2.2.2
        ha2 ha1 ha3 (by intro h0; exact hdet (by omega))
        (by grind) (by grind) (by grind)
      simpa [show a2 + a1 + a3 = a1 + a2 + a3 by omega] using h
    · by_cases h23 : x2 ≤ x3
      · -- x2 ≤ x3 ≤ x1
        have h := sorted_to_circuit (p := q - p) (q := -p) (r := r + p)
          hr2.1 h23 (by omega) hr1.2.1
          hr2.2.2.1 hr2.2.2.2 hr3.2.2.1 hr3.2.2.2 hr1.2.2.1 hr1.2.2.2
          ha2 ha3 ha1 hdet1
          (by grind) (by grind) (by grind)
        simpa [show a2 + a3 + a1 = a1 + a2 + a3 by omega] using h
      · -- x3 ≤ x2 ≤ x1
        have h := sorted_to_circuit (p := -p) (q := q - p) (r := r + p)
          hr3.1 (show x3 ≤ x2 by omega) (show x2 ≤ x1 by omega) hr1.2.1
          hr3.2.2.1 hr3.2.2.2 hr2.2.2.1 hr2.2.2.2 hr1.2.2.1 hr1.2.2.2
          ha3 ha2 ha1 (by intro h0; exact hdet1 (by omega))
          (by grind) (by grind) (by grind)
        simpa [show a3 + a2 + a1 = a1 + a2 + a3 by omega] using h

theorem circuit_to_minZeroSum3 {m n l : Int} (h : Circuit m n l) : MinZeroSum3 m n l := by
  rcases h with ⟨x, y, z, u, v, w, a, b, c, p, q, r,
    hx, hxy, hyz, hz, hu, huw, hw, hv, hv2, ha, hb, hc, hd, hl, hx0, hy0, hbez⟩
  have hd1 : 0 < y * w - z * v := by
    have hmul : c * (y * w - z * v) = a * (x * v - y * u) := by grind
    exact Int.pos_of_mul_pos_right (by rw [hmul]; exact Int.mul_pos ha hd) hc
  have hd2 : 0 < z * u - x * w := by
    have hmul : c * (z * u - x * w) = b * (x * v - y * u) := by grind
    exact Int.pos_of_mul_pos_right (by rw [hmul]; exact Int.mul_pos hb hd) hc
  have hne12 : (x, u) ≠ (y, v) := by
    intro heq
    have h1 : x = y := congrArg Prod.fst heq
    have h2 : u = v := congrArg Prod.snd heq
    rw [h1, h2] at hd; omega
  have hne23 : (y, v) ≠ (z, w) := by
    intro heq
    have h1 : y = z := congrArg Prod.fst heq
    have h2 : v = w := congrArg Prod.snd heq
    rw [h1, h2] at hd1; omega
  have hne31 : (z, w) ≠ (x, u) := by
    intro heq
    have h1 : z = x := congrArg Prod.fst heq
    have h2 : w = u := congrArg Prod.snd heq
    rw [h1, h2] at hd2; omega
  refine ⟨x, u, y, v, z, w, a, b, c,
    ⟨hx, by omega, hu, by omega⟩,
    ⟨by omega, by omega, hv, hv2⟩,
    ⟨by omega, hz, by omega, hw⟩,
    hne12, hne23, hne31, ha, hb, hc, hl, ⟨hx0, hy0⟩, ?_⟩
  intro b1 b2 b3 hb1l hb1r hb2l hb2r hb3l hb3r hbpos ⟨hbzx, hbzy⟩
  have h1c : b1 * c = a * b3 := by
    have hmul : (b1 * c) * (x * v - y * u) = (a * b3) * (x * v - y * u) := by grind
    have hsub : (b1 * c - a * b3) * (x * v - y * u) = 0 := by grind
    rcases Int.mul_eq_zero.1 hsub with h0 | h0
    · omega
    · omega
  have h2c : b2 * c = b * b3 := by
    have hmul : (b2 * c) * (x * v - y * u) = (b * b3) * (x * v - y * u) := by grind
    have hsub : (b2 * c - b * b3) * (x * v - y * u) = 0 := by grind
    rcases Int.mul_eq_zero.1 hsub with h0 | h0
    · omega
    · omega
  have h12 : b1 * b = a * b2 := by
    have hmul : (b1 * b - a * b2) * c = 0 := by grind
    rcases Int.mul_eq_zero.1 hmul with h0 | h0
    · omega
    · omega
  let k : Int := p * b1 + q * b2 + r * (b1 + b2 + b3)
  have hk1 : b1 = k * a := by
    have h1 : b1 = b1 * (p * a + q * b + r * (a + b + c)) := by rw [← hl, hbez]; omega
    unfold k; grind
  have hk2 : b2 = k * b := by
    have h2 : b2 = b2 * (p * a + q * b + r * (a + b + c)) := by rw [← hl, hbez]; omega
    unfold k; grind
  have hk3 : b3 = k * c := by
    have h3 : b3 = b3 * (p * a + q * b + r * (a + b + c)) := by rw [← hl, hbez]; omega
    unfold k; grind
  have hkpos : 0 < k := by
    have hsum : 0 < k * (a + b + c) := by grind
    exact Int.pos_of_mul_pos_left hsum (by omega)
  have hkle : k ≤ 1 := by
    by_cases h2 : 2 ≤ k
    · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ a by omega)
      omega
    · omega
  have hk_eq : k = 1 := by omega
  rw [hk_eq] at hk1 hk2 hk3
  omega

theorem minZeroSum3_iff_circuit {m n l : Int} (hm : 2 ≤ m) (hn : m ≤ n)
    (hl : 4 * m * n - 2 * m < l) : MinZeroSum3 m n l ↔ Circuit m n l := by
  constructor
  · rintro ⟨x1, y1, x2, y2, x3, y3, a1, a2, a3,
      hr1, hr2, hr3, _, _, _, ha1, ha2, ha3, heq, hz, hmin⟩
    by_cases hdet : x1 * y2 - x2 * y1 = 0
    · have hle := collinear_le_threshold hm hn hr1 hr2 hr3 ha1 ha2 ha3 hz hmin hdet
      omega
    · obtain ⟨p, q, r, hbez⟩ := minimal3_bezout ha1 ha2 ha3 hz hmin
      rw [heq]
      exact rank2_normalizes_to_circuit hr1 hr2 hr3 ha1 ha2 ha3 hz hbez hdet
  · exact circuit_to_minZeroSum3

/-! ### Part 4: Normalized rank-two determinant lock and exact spectrum -/

theorem band {m n l : Int} (hm : 2 ≤ m) (hn : m ≤ n)
    (hl : 2 * m * (2 * n) - 2 * m < l) : Circuit m n l ↔ Test m n l := by
  constructor
  · rintro ⟨x, y, z, u, v, w, a, b, c, p, q, r,
      hx, hxy, hyz, hz, hu, huw, hw, hv, _, ha, hb, hc, hd, e, hx0, hy0, H⟩
    let g := p * (y * w - z * v) + q * (z * u - x * w) +
      r * (y * w - z * v + (z * u - x * w) + (x * v - y * u))
    have A : y * w - z * v = g * a := by grind
    have B : z * u - x * w = g * b := by grind
    have C : x * v - y * u = g * c := by grind
    have hg := Int.pos_of_mul_pos_left (show 0 < g * c by omega) hc
    have E : g * l + (z - y) * (w - u) = (z - x) * (w - v) := by grind
    have := Int.mul_nonneg (show 0 ≤ z - y by omega) (show 0 ≤ w - u by omega)
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g by omega) (show 0 ≤ l by omega)
    have := Int.mul_le_mul_of_nonneg_left (show w - v ≤ 2 * n by omega) (show 0 ≤ z - x by omega)
    have X : z - x = 2 * m := by
      have t : (2 * m - 1) * (2 * n) < (z - x) * (2 * n) := by
        rw [Int.sub_mul, Int.one_mul]; omega
      have := Int.lt_of_mul_lt_mul_right t (by omega)
      omega
    rw [X] at E
    have t : 2 * m * (2 * n - 1) < 2 * m * (w - v) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    have := Int.lt_of_mul_lt_mul_left t (by omega)
    have ends : x = -m ∧ z = m ∧ v = -n ∧ w = n := by omega
    rw [show w - v = 2 * n by omega] at E
    have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ 2 * n by omega) (show 0 ≤ 2 * m by omega)
    have := Int.lt_of_mul_lt_mul_right (show g * l < 2 * l by omega) (by omega)
    have D : g = 1 := by omega
    refine ⟨m - y, n - u, p, q, r, ?_, ?_, by grind, by grind⟩
    · by_cases h : y = m
      · have := Int.le_of_dvd (show (0 : Int) < 1 by omega)
          (show m ∣ 1 from ⟨2 * n * p + (n + u) * q + 4 * n * r, by grind⟩)
        omega
      omega
    · by_cases h : u = n
      · have := Int.le_of_dvd (show (0 : Int) < 1 by omega)
          (show n ∣ 1 from ⟨(m + y) * p + 2 * m * q + 4 * m * r, by grind⟩)
        omega
      omega
  · rintro ⟨i, j, p, q, r, hi, hj, e, H⟩
    have s := Int.mul_pos hi hj
    have := Int.le_of_dvd s (show i ∣ i * j from ⟨j, rfl⟩)
    have := Int.le_of_dvd s (show j ∣ i * j from ⟨i, Int.mul_comm _ _⟩)
    have A := Int.mul_pos (show 0 < n by omega) (show 0 < 2 * m - i by omega)
    have B := Int.mul_pos (show 0 < m by omega) (show 0 < 2 * n - j by omega)
    have C : 0 < n * i + m * j - i * j := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ i by omega) (show 0 ≤ n by omega)
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) (show 0 ≤ m by omega)
      omega
    have T : -m * (-n) - (m - i) * (n - j) = n * i + m * j - i * j := by grind
    refine ⟨-m, m - i, m, n - j, -n, n, _, _, _, p, q, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      A, B, C, ?_, by grind, by grind, by grind, H⟩ <;> omega

theorem spectrum_above_threshold {m n l : Int} (hm : 2 ≤ m) (hn : m ≤ n)
    (hl : 4 * m * n - 2 * m < l) : MinZeroSum3 m n l ↔ SpectrumTest m n l := by
  have h4 : 2 * m * (2 * n) = 4 * m * n := by grind
  rw [minZeroSum3_iff_circuit hm hn hl, band hm hn (by omega), test_iff_spectrumTest]

def Peak (m n : Int) : Prop :=
  ∃ l, 2 * m * (2 * n) - 2 * m < l ∧ Circuit m n l ∧ Test m n l ∧
    ∀ k, Circuit m n k ∨ Test m n k → k ≤ l

theorem climb {m n l : Int} (hm : 2 ≤ m) (hn : m ≤ n)
    (hl : 2 * m * (2 * n) - 2 * m < l) (t : Test m n l) : Peak m n := by
  by_cases h : ∃ k, l < k ∧ Test m n k
  · obtain ⟨k, hk, tk⟩ := h
    exact climb hm hn (by omega) tk
  refine ⟨l, hl, (band hm hn hl).2 t, t, fun k s => ?_⟩
  by_cases e : l < k
  · rw [band hm hn (show 2 * m * (2 * n) - 2 * m < k by omega)] at s
    exact False.elim (h ⟨k, e, s.elim id id⟩)
  omega
termination_by (2 * m * (2 * n) - l).toNat
decreasing_by
  obtain ⟨i, j, _, _, _, hi, hj, _, _⟩ := tk
  have := Int.mul_pos hi hj
  omega

theorem sharp {m n : Int} (hm : 2 ≤ m) (hn : m ≤ n) : Peak m n := by
  apply climb (l := 2 * m * (2 * n) - 2 * m + 1) hm hn (by omega)
  exact ⟨2 * m - 1, 1, 0, -2, 1, by omega, by omega, by grind, by grind⟩

def ExactDavenport3 (m n : Int) : Prop :=
  ∃ L i0 j0 : Int,
    4 * m * n - 2 * m < L ∧
    AdmissiblePair m n i0 j0 ∧
    L = 4 * m * n - i0 * j0 ∧
    MinZeroSum3 m n L ∧
    (∀ k, MinZeroSum3 m n k → k ≤ L) ∧
    (∀ i j, AdmissiblePair m n i j → i0 * j0 ≤ i * j)

theorem exact_davenport_three_support {m n : Int} (hm : 2 ≤ m) (hn : m ≤ n) :
    ExactDavenport3 m n := by
  obtain ⟨L, hL, hC, hT, hmax⟩ := sharp hm hn
  obtain ⟨i0, j0, hadm, hLeq⟩ := test_iff_spectrumTest.1 hT
  have h4 : 2 * m * (2 * n) = 4 * m * n := by grind
  refine ⟨L, i0, j0, by omega, hadm, hLeq, circuit_to_minZeroSum3 hC, ?_, ?_⟩
  · intro k hk
    by_cases hgt : 4 * m * n - 2 * m < k
    · exact hmax k (Or.inl ((minZeroSum3_iff_circuit hm hn hgt).1 hk))
    · omega
  · intro i j hij
    have hle : 4 * m * n - i * j ≤ L :=
      hmax (4 * m * n - i * j) (Or.inr (test_iff_spectrumTest.2 ⟨i, j, hij, rfl⟩))
    omega

#print axioms test_iff_spectrumTest
#print axioms collinear_le_threshold
#print axioms minimal3_bezout
#print axioms rank2_normalizes_to_circuit
#print axioms circuit_to_minZeroSum3
#print axioms minZeroSum3_iff_circuit
#print axioms band
#print axioms spectrum_above_threshold
#print axioms sharp
#print axioms exact_davenport_three_support

end RectangularDavenport
