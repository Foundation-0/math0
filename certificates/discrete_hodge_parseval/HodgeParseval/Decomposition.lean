import HodgeParseval.Parseval

/-!
# The orthogonal split of a skew matrix

Every skew matrix is a difference of scores plus a part with zero row sums. The two parts
are orthogonal, the split is unique, and the curl energy is the exact squared distance to
the nearest difference of scores.
-/

namespace HodgeParseval

/-- The matrix of score differences `a i - a j`. -/
def gradient {n : Nat} (a : Vec n) : Mat n := fun i j => a i - a j

/-- The part `(I - P) K + K (I - P)`. -/
def gradientPart {n : Nat} (K : Mat n) : Mat n :=
  add (mul (sub one proj) K) (mul K (sub one proj))

def rowMean {n : Nat} (K : Mat n) : Vec n := fun i => rowSum K i / n

theorem gradient_skew {n : Nat} (a : Vec n) : IsSkew (gradient a) := fun i j => by
  unfold gradient; grind

theorem cycleSum_gradient {n : Nat} (a : Vec n) (i j k : Fin n) :
    cycleSum (gradient a) i j k = 0 := by
  unfold cycleSum gradient; grind

/-- The first part is the difference of the row averages. -/
theorem gradientPart_eq {n : Nat} {K : Mat n} (hK : IsSkew K) (i j : Fin n) :
    gradientPart K i j = gradient (rowMean K) i j := by
  have e : ∀ i j : Fin n, sub one proj i j = 1 / (n : Rat) := fun i j => by
    unfold sub proj sub average; grind
  have h1 : mul (sub one proj) K i j = (1 / (n : Rat)) * -rowSum K j := by
    unfold mul
    rw [sum_congr fun k => by rw [e], sum_mul_left, colSum_skew hK]
  have h2 : mul K (sub one proj) i j = rowSum K i * (1 / (n : Rat)) := by
    unfold mul
    rw [sum_congr fun k => by rw [e], sum_mul_right]; rfl
  unfold gradientPart add
  rw [h1, h2]; unfold gradient rowMean; grind

/-- **The split.** -/
theorem split {n : Nat} {K : Mat n} (hK : IsSkew K) (i j : Fin n) :
    K i j = gradientPart K i j + tangentPart K i j := by
  rw [gradientPart_eq hK, tangentPart_eq hK]; unfold gradient rowMean; grind

/-- The split formula needs skewness: for a general matrix it counts the average twice. -/
theorem split_needs_skew : ∃ A : Mat 1, A 0 0 ≠ gradientPart A 0 0 + tangentPart A 0 0 :=
  ⟨fun _ _ => 1, by decide +kernel⟩

/-- Score differences are orthogonal to skew matrices with zero row sums. -/
theorem frob_gradient {n : Nat} (a : Vec n) {H : Mat n} (hH : IsSkew H)
    (h0 : ∀ i, rowSum H i = 0) : frob (gradient a) H = 0 := by
  have e : ∀ i, (sum fun j => gradient a i j * H i j) =
      a i * rowSum H i - sum (fun j => a j * H i j) := fun i => by
    unfold rowSum; rw [← sum_mul_left, ← sum_sub]
    exact sum_congr fun j => by unfold gradient; grind
  unfold frob
  rw [sum_congr e, sum_sub, sum_comm (fun i j => a j * H i j)]
  have e1 : (sum fun i => a i * rowSum H i) = 0 :=
    (sum_congr fun i => by rw [h0]; grind).trans sum_zero
  have e2 : (sum fun j => sum fun i => a j * H i j) = 0 :=
    (sum_congr fun j => by rw [sum_mul_left, colSum_skew hH, h0]; grind).trans sum_zero
  rw [e1, e2]; grind

/-- **The two parts are orthogonal.** -/
theorem split_orthogonal {n : Nat} {K : Mat n} (hK : IsSkew K) :
    frob (gradientPart K) (tangentPart K) = 0 := by
  rw [← frob_gradient (rowMean K) (tangentPart_skew hK) (rowSum_tangentPart hK)]
  unfold frob
  exact sum_congr fun i => sum_congr fun j => by rw [gradientPart_eq hK]

theorem frob_add_of_orthogonal {n : Nat} {A B C : Mat n} (h : ∀ i j, A i j = B i j + C i j)
    (h0 : frob B C = 0) : frob A A = frob B B + frob C C := by
  have e : ∀ i j, A i j * A i j = B i j * B i j + 2 * (B i j * C i j) + C i j * C i j :=
    fun i j => by rw [h]; grind
  unfold frob at *
  rw [sum_congr fun i => sum_congr fun j => e i j]
  simp only [sum_add, sum_mul_left]
  rw [h0]; grind

/-- **The squared sizes add up.** -/
theorem split_pythagoras {n : Nat} {K : Mat n} (hK : IsSkew K) :
    frob K K = frob (gradientPart K) (gradientPart K) + frob (tangentPart K) (tangentPart K) :=
  frob_add_of_orthogonal (split hK) (split_orthogonal hK)

theorem cycleSum_gradientPart {n : Nat} {K : Mat n} (hK : IsSkew K) (i j k : Fin n) :
    cycleSum (gradientPart K) i j k = 0 := by
  rw [← cycleSum_gradient (rowMean K) i j k]
  unfold cycleSum; rw [gradientPart_eq hK, gradientPart_eq hK, gradientPart_eq hK]

/-- All of the triangle sums live in the second part. -/
theorem cycleSum_tangentPart {n : Nat} {K : Mat n} (hK : IsSkew K) (i j k : Fin n) :
    cycleSum (tangentPart K) i j k = cycleSum K i j k := by
  unfold cycleSum; simp only [tangentPart_eq hK]; grind

theorem frob_self_nonneg {n : Nat} (A : Mat n) : 0 ≤ frob A A :=
  sum_nonneg _ fun _ => sum_nonneg _ fun _ => sq_nonneg _

theorem eq_zero_of_frob {n : Nat} {A : Mat n} (h : frob A A = 0) (i j : Fin n) : A i j = 0 :=
  eq_zero_of_sq (eq_zero_of_sum_eq_zero (fun _ => sq_nonneg _)
    (eq_zero_of_sum_eq_zero (fun _ => sum_nonneg _ fun _ => sq_nonneg _) h i) j)

/-! ## When the curl vanishes -/

/-- **Zero triangle sums, zero projection and a score are the same condition.** -/
theorem kernel_characterization {n : Nat} {K : Mat n} (hK : IsSkew K) :
    ((∀ i j k, cycleSum K i j k = 0) ↔ ∀ i j, tangentPart K i j = 0) ∧
    ((∀ i j, tangentPart K i j = 0) ↔ ∃ a : Vec n, ∀ i j, K i j = a i - a j) := by
  have h12 : (∀ i j k, cycleSum K i j k = 0) → ∀ i j, tangentPart K i j = 0 := fun h i j => by
    have hn : (n : Rat) ≠ 0 := natCast_ne_zero (by have := i.isLt; omega)
    have h1 := sum_cycleSum hK i j
    rw [(sum_congr fun k => h i j k).trans sum_zero] at h1
    rcases Rat.mul_eq_zero.mp h1.symm with e | e
    · exact absurd e hn
    · exact e
  have h23 : (∀ i j, tangentPart K i j = 0) → ∃ a : Vec n, ∀ i j, K i j = a i - a j :=
    fun h => ⟨rowMean K, fun i j => by
      have := split hK i j
      rw [h, gradientPart_eq hK] at this; unfold gradient at this; grind⟩
  have h31 : (∃ a : Vec n, ∀ i j, K i j = a i - a j) → ∀ i j k, cycleSum K i j k = 0 :=
    fun ⟨a, h⟩ i j k => by unfold cycleSum; rw [h, h, h]; grind
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-- A skew matrix with zero triangle sums and zero row sums is zero, so there is no third
part in the split. -/
theorem no_third_part {n : Nat} {K : Mat n} (hK : IsSkew K)
    (hc : ∀ i j k, cycleSum K i j k = 0) (h0 : ∀ i, rowSum K i = 0) (i j : Fin n) :
    K i j = 0 := by
  have h := (kernel_characterization hK).1.mp hc i j
  rw [tangentPart_eq hK, h0, h0] at h; grind

/-- **The split is unique.** -/
theorem split_unique {n : Nat} {K H : Mat n} (hK : IsSkew K) (hH : IsSkew H) (a : Vec n)
    (h0 : ∀ i, rowSum H i = 0) (h : ∀ i j, K i j = gradient a i j + H i j) (i j : Fin n) :
    H i j = tangentPart K i j ∧ gradient a i j = gradientPart K i j := by
  have hD : IsSkew (sub H (tangentPart K)) := fun i j => by
    unfold sub; rw [hH i j, tangentPart_skew hK i j]; grind
  have e : H i j = tangentPart K i j := by
    have := no_third_part hD (fun i j k => by
        have h1 := cycleSum_tangentPart hK i j k
        have h2 := cycleSum_gradient a i j k
        unfold cycleSum sub at *; rw [h i j, h j k, h k i] at h1; grind)
      (fun i => by
        have : rowSum (sub H (tangentPart K)) i = rowSum H i - rowSum (tangentPart K) i := by
          unfold rowSum sub; exact sum_sub _ _
        rw [this, h0, rowSum_tangentPart hK]; grind) i j
    unfold sub at this; grind
  have h1 := split hK i j
  have h2 := h i j
  exact ⟨e, by grind⟩

/-! ## Curl energy is an exact distance -/

/-- Distance to any score splits into the fixed part and the error in the score. -/
theorem distance_split {n : Nat} {K : Mat n} (hK : IsSkew K) (a : Vec n) :
    frob (sub K (gradient a)) (sub K (gradient a)) =
      frob (gradient fun i => rowMean K i - a i) (gradient fun i => rowMean K i - a i) +
        frob (tangentPart K) (tangentPart K) :=
  frob_add_of_orthogonal
    (fun i j => by
      have := split hK i j
      rw [gradientPart_eq hK] at this
      unfold sub gradient at *; grind)
    (frob_gradient _ (tangentPart_skew hK) (rowSum_tangentPart hK))

/-- **Curl energy is `3 n` times the least squared distance to a score**, and the row
averages attain it. -/
theorem curl_energy_is_distance {n : Nat} {K : Mat n} (hK : IsSkew K) :
    tripleEnergy (cycleSum K) =
        3 * n * frob (sub K (gradient (rowMean K))) (sub K (gradient (rowMean K))) ∧
      ∀ a : Vec n, tripleEnergy (cycleSum K) ≤
        3 * n * frob (sub K (gradient a)) (sub K (gradient a)) := by
  have h0 : frob (gradient fun i => rowMean K i - rowMean K i)
      (gradient fun i => rowMean K i - rowMean K i) = 0 := by
    unfold frob
    exact (sum_congr fun i => (sum_congr fun j => by unfold gradient; grind).trans
      sum_zero).trans sum_zero
  constructor
  · rw [parseval hK, distance_split hK, h0]; grind
  · intro a
    rw [parseval hK, distance_split hK]
    have h1 := frob_self_nonneg (gradient fun i => rowMean K i - a i)
    have hn : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
    have := Rat.mul_nonneg hn h1
    grind

end HodgeParseval
