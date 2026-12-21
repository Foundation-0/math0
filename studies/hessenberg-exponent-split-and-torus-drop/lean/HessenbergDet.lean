import Init
import HessenbergBasic

namespace Hessenberg

/-! ### det/cut/skip helper lemmas -/

theorem det_zero (A : Mat) : det 0 A = 1 := rfl

theorem det_one (A : Mat) : det 1 A = A 0 0 := by
  rw [det]
  simp [sumZ, det_zero]

theorem skip_eq_self_of_lt {i j : Nat} (h : j < i) : skip i j = j := skip_lt h

theorem skip_eq_succ_of_ge {i j : Nat} (h : i ≤ j) : skip i j = j+1 := by
  rw [skip_ge (by omega)]

theorem skip_lt_succ {i j k : Nat} (h : j < k) : skip i j < k+1 := by
  unfold skip; split <;> omega

/-! sumZ only depends on values at indices < k -/

theorem sumZ_congr {k : Nat} {f g : Vec} (h : ∀ i, i < k → f i = g i) :
    sumZ k f = sumZ k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumZ, sumZ]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

/-! `det k A` only depends on entries `A i j` with `i < k` and `j < k` -/

theorem det_reads_lt (k : Nat) (A B : Mat)
    (h : ∀ i, i < k → ∀ j, j < k → A i j = B i j) : det k A = det k B := by
  induction k generalizing A B with
  | zero => rfl
  | succ k ih =>
    rw [det, det]
    apply sumZ_congr
    intro i hi
    have h_entry : A i k = B i k := h i hi k (by omega)
    rw [h_entry]
    have h_det : det k (cut A i k) = det k (cut B i k) := by
      apply ih
      intro u hu v hv
      unfold cut
      have hsu : skip i u < k+1 := skip_lt_succ hu
      have hsv : skip k v < k+1 := by
        unfold skip; split <;> omega
      exact h (skip i u) hsu (skip k v) hsv
    rw [h_det]

/-! `cut A k k` restricted to indices `< k` equals `A` restricted to indices `< k` -/

theorem cut_diag_eq (A : Mat) (k i j : Nat) (hi : i < k) (hj : j < k) :
    cut A k k i j = A i j := by
  unfold cut
  rw [skip_eq_self_of_lt hi, skip_eq_self_of_lt hj]

/-! `det k (cut A k k) = det k A` -/

theorem det_cut_diag (A : Mat) (k : Nat) : det k (cut A k k) = det k A := by
  apply det_reads_lt
  intro i hi j hj
  rw [cut_diag_eq A k i j hi hj]

/-! ### Column entries of the Hessenberg matrix -/

theorem M_column_entries (R m k i : Nat) (hi : i < k+1) (hk : k ≤ R) :
    M R m i k = if i = k then (m : Int)^R else if i+1 = k then 1 else 0 := by
  by_cases hik : i = k
  · rw [ite_eq_left hik, hik]; exact M_diag R m k hk
  · rw [ite_eq_right hik]
    by_cases hi1k : i+1 = k
    · rw [ite_eq_left hi1k, ← hi1k]; exact M_superdiag R m i
    · rw [ite_eq_right hi1k]
      have hlt : i+1 < k := by omega
      apply M_above; omega

/-! ### Row 0 of M attains the minimum q = m^R -/

theorem M_row0_entry (R m : Nat) : M R m 0 0 = (m : Int)^R := by
  apply M_diag; omega

theorem M_row0_superdiag (R m : Nat) (_hR : 1 ≤ R) : M R m 0 1 = 1 :=
  M_superdiag R m 0

theorem M_row0_above (R m j : Nat) (hj : 2 ≤ j) (_hjR : j < R+1) : M R m 0 j = 0 := by
  apply M_above; omega

theorem M_row0_small (R m : Nat) (_hR : 1 ≤ R) (hm : 2 ≤ m) :
    small (R+1) ((m^R)+1) (M R m 0) := by
  intro i hi
  have hmR_pos : 0 < m^R := Nat.pow_pos (a := m) (n := R) (by omega)
  by_cases hi0 : i = 0
  · rw [hi0, M_row0_entry R m]
    -- |(m:Int)^R| = m^R < m^R + 1
    have h_natAbs : ((m : Int)^R).natAbs = m^R := by simp
    rw [h_natAbs]
    omega
  · by_cases hi1 : i = 1
    · rw [hi1, M_row0_superdiag R m _hR]
      -- |1| = 1 < m^R + 1
      have h_natAbs : (1 : Int).natAbs = 1 := by simp
      rw [h_natAbs]
      omega
    · have hi2 : 2 ≤ i := by omega
      rw [M_row0_above R m i hi2 hi]
      -- |0| = 0 < m^R + 1
      simp

end Hessenberg
