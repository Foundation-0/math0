/-
Exact integer half-tie boundary (al-Kashi
cancellation / FIPS-203 Compress_1 at q = 3329), pure Init, constructive.

  naive q x := (2x + q/2) / q          (Nat floor division; q/2 = (q-1)/2 for odd q)
  plus  q x := (2x + (q+1)/2) / q
  rhu   q x := (4x + q) / (2q)         (exact round-half-up of 2x/q)

Exact rounding convention note: for odd q the value 2x/q is never an
exact half, and `naive` coincides with exact round-half-up `rhu` for ALL x
(proved below in general).  The `(q+1)/2` variant `plus` is the off-by-one one:
at the unique witness 4x + 1 = q (x = 832 for q = 3329: 2x/q = 1664/3329 < 1/2)
it rounds UP to 1 while the exact rounding is 0.  The disagreement theorem
(1664 vs 1665 offsets, 0 vs 1 outputs) holds exactly as stated; only the label
of which side is "exact" is reversed.
-/

namespace HalfTie

def naive (q x : Nat) : Nat := (2 * x + q / 2) / q
def plus (q x : Nat) : Nat := (2 * x + (q + 1) / 2) / q
def rhu (q x : Nat) : Nat := (4 * x + q) / (2 * q)

/-- Concrete FIPS-203 witness: offsets 1664 vs 1665 and outputs 0 vs 1 at x = 832. -/
theorem halftie_3329_witness :
    3329 / 2 = 1664 ∧ (3329 + 1) / 2 = 1665 ∧ naive 3329 832 = 0 ∧ plus 3329 832 = 1 ∧
    rhu 3329 832 = 0 ∧ 4 * 832 = 3329 - 1 := by decide

/-- Shifted controls x = 831 and x = 833 are NOT half-tie witnesses. -/
theorem halftie_3329_neighbors :
    naive 3329 831 = plus 3329 831 ∧ naive 3329 833 = plus 3329 833 := by decide

/-- Uniqueness on the full residue range for q = 3329. -/
theorem halftie_3329_unique (x : Nat) (hx : x < 3329)
    (hdis : (2 * x + 1664) / 3329 ≠ (2 * x + 1665) / 3329) : x = 832 := by
  omega

/-- naive = exact round-half-up for q = 3329, for every x (no range bound needed). -/
theorem naive_eq_rhu_3329 (x : Nat) : (2 * x + 1664) / 3329 = (4 * x + 3329) / 6658 := by
  omega

/-- General odd q = 2t+1: naive coincides with exact round-half-up for all x. -/
theorem naive_eq_rhu_odd (t x : Nat) : naive (2 * t + 1) x = rhu (2 * t + 1) x := by
  unfold naive rhu
  have h1 : (2 * t + 1) / 2 = t := by omega
  have h2 : (4 * x + (2 * t + 1)) / 2 = 2 * x + t := by omega
  rw [h1, ← Nat.div_div_eq_div_mul, h2]

/-- General odd q = 2t+1 witness: 4x + 1 = q forces naive = 0, plus = 1. -/
theorem halftie_general_witness (t x : Nat) (hw : 4 * x + 1 = 2 * t + 1) :
    naive (2 * t + 1) x = 0 ∧ plus (2 * t + 1) x = 1 := by
  unfold naive plus
  have h1 : (2 * t + 1) / 2 = t := by omega
  have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  rw [h1, h2]
  have e1 : 2 * x + t < 2 * t + 1 := by omega
  have e2 : 2 * x + (t + 1) = 2 * t + 1 := by omega
  exact ⟨Nat.div_eq_of_lt e1, by rw [e2]; exact Nat.div_self (Nat.succ_pos _)⟩

/-- General odd q = 2t+1, x < q: away from 4x+1 = q and 4x+1 = 3q the two agree. -/
theorem halftie_general_agree (t x : Nat) (hx : x < 2 * t + 1)
    (h1 : 4 * x + 1 ≠ 2 * t + 1) (h3 : 4 * x + 1 ≠ 3 * (2 * t + 1)) :
    naive (2 * t + 1) x = plus (2 * t + 1) x := by
  unfold naive plus
  have e1 : (2 * t + 1) / 2 = t := by omega
  have e2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  rw [e1, e2]
  cases Nat.lt_or_ge (2 * x + t + 1) (2 * t + 1) with
  | inl hA =>
    rw [Nat.div_eq_of_lt (by omega : 2 * x + t < 2 * t + 1),
        Nat.div_eq_of_lt (by omega : 2 * x + (t + 1) < 2 * t + 1)]
  | inr hA =>
    cases Nat.lt_or_ge (2 * x + t + 1) (2 * (2 * t + 1)) with
    | inl hB =>
      have hlo : 2 * t + 1 ≤ 2 * x + t := by omega
      rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega),
          Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    | inr hB =>
      have hlo : 2 * (2 * t + 1) ≤ 2 * x + t := by omega
      rw [Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega),
          Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega)]

/-- q = 3329 has q ≡ 1 (mod 4) and 3q - 1 ≢ 0 (mod 4): exactly one witness. -/
theorem halftie_3329_arith : (3329 - 1) % 4 = 0 ∧ (3 * 3329 - 1) % 4 = 2 ∧ (3329 - 1) / 4 = 832 := by
  decide

/-- NonVacuity witnesses. -/
theorem nonvacuity_halftie_3329_unique :
    832 < 3329 ∧ (2 * 832 + 1664) / 3329 ≠ (2 * 832 + 1665) / 3329 := by decide

theorem nonvacuity_halftie_general_witness : 4 * 832 + 1 = 2 * 1664 + 1 := by decide

theorem nonvacuity_halftie_general_agree :
    831 < 2 * 1664 + 1 ∧ 4 * 831 + 1 ≠ 2 * 1664 + 1 ∧ 4 * 831 + 1 ≠ 3 * (2 * 1664 + 1) := by decide

end HalfTie

#print axioms HalfTie.halftie_3329_witness
#print axioms HalfTie.halftie_3329_neighbors
#print axioms HalfTie.halftie_3329_unique
#print axioms HalfTie.naive_eq_rhu_3329
#print axioms HalfTie.naive_eq_rhu_odd
#print axioms HalfTie.halftie_general_witness
#print axioms HalfTie.halftie_general_agree
#print axioms HalfTie.halftie_3329_arith
#print axioms HalfTie.nonvacuity_halftie_3329_unique
#print axioms HalfTie.nonvacuity_halftie_general_witness
#print axioms HalfTie.nonvacuity_halftie_general_agree
