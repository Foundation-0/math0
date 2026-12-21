import VPVNP.BSSTransferWall

/-!
# Exact-rational exponent wall at `4/3`

Eventual inequalities `c * n^(3Q) + d < (a/2) * n^(4Q)` over `Rat`, the `4/3`
specialization, the obstruction when `4Q < 3P`, and exact constants. These are
elementary inequalities; no circuit lower bound is claimed.
-/

namespace VPVNP

namespace ExponentWall

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h1 h2 ⊢
  exact ⟨Rat.le_trans h1.1 h2.1, fun hca => h2.2 (Rat.le_trans hca h1.1)⟩

theorem rat_lt_of_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h1 ⊢
  exact ⟨Rat.le_trans h1.1 h2, fun hca => h1.2 (Rat.le_trans h2 hca)⟩

theorem rat_add_lt_add {a b c d : Rat} (h1 : a < b) (h2 : c < d) :
    a + c < b + d := by
  have h1' : a + c < b + c := (Rat.add_lt_add_right (c := c)).mpr h1
  have h2' : b + c < b + d := (Rat.add_lt_add_left (c := b)).mpr h2
  exact rat_lt_trans h1' h2'

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_mul_div_self (y x : Rat) (hy : y ≠ 0) : y * (x / y) = x := by
  rw [Rat.div_def, ← Rat.mul_assoc y x, Rat.mul_comm y x, Rat.mul_assoc x y,
      Rat.mul_inv_cancel y hy, Rat.mul_one]

theorem exists_nat_gt_rat (q : Rat) : ∃ n : Nat, q < (n : Rat) := by
  let z : Int := q.floor + 1
  have hz : q < (z : Rat) := by
    dsimp [z]
    exact Rat.lt_floor_add_one q
  by_cases h : 0 ≤ z
  · refine ⟨z.toNat, ?_⟩
    have hcast : ((z.toNat : Nat) : Rat) = (z : Rat) := by
      rw [← Rat.intCast_natCast, Int.toNat_of_nonneg h]
    rw [hcast]
    exact hz
  · refine ⟨0, ?_⟩
    have hz0 : z < 0 := Int.lt_of_not_ge h
    have hzle : (z : Rat) < 0 := by
      rw [← Rat.intCast_zero]
      exact (Rat.intCast_lt_intCast).mpr hz0
    exact rat_lt_trans hz hzle

theorem rat_pow_add (q : Rat) (m n : Nat) : q ^ (m + n) = q ^ m * q ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 from rfl, Rat.pow_succ, ih, Rat.pow_succ,
          Rat.mul_assoc]

def polyLoss (c d : Rat) (Q : Nat) (n : Nat) : Rat :=
  c * (n : Rat) ^ (3 * Q) + d

theorem frontier_preservation
    (a c d : Rat) (ha : 0 < a) (Q : Nat) (hQ : 0 < Q) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      polyLoss c d Q n < (a / 2) * (n : Rat) ^ (4 * Q) := by
  let q : Rat := a / 4
  have hqpos : 0 < q := by
    dsimp [q]
    exact rat_div_pos ha (Rat.natCast_pos.mpr (by decide : 0 < 4))
  have hqne : q ≠ 0 := Rat.ne_of_gt hqpos
  have hqnonneg : 0 ≤ q := Rat.le_of_lt hqpos
  obtain ⟨n1, hn1⟩ := exists_nat_gt_rat (c / q)
  obtain ⟨n2, hn2⟩ := exists_nat_gt_rat (d / q)
  let N : Nat := n1 + n2 + 1
  have hcN : c < q * (N : Rat) := by
    have hn1N : c / q < (N : Rat) :=
      rat_lt_trans hn1 (Rat.natCast_lt_natCast.mpr (by dsimp [N]; omega))
    have hmul := Rat.mul_lt_mul_of_pos_left hn1N hqpos
    have heq : q * (c / q) = c := rat_mul_div_self q c hqne
    rwa [heq] at hmul
  have hdN : d < q * (N : Rat) := by
    have hn2N : d / q < (N : Rat) :=
      rat_lt_trans hn2 (Rat.natCast_lt_natCast.mpr (by dsimp [N]; omega))
    have hmul := Rat.mul_lt_mul_of_pos_left hn2N hqpos
    have heq : q * (d / q) = d := rat_mul_div_self q d hqne
    rwa [heq] at hmul
  refine ⟨N, ?_⟩
  intro n hNn
  have hnposNat : 0 < n := by omega
  have hnpos : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hnposNat
  have hNnRat : (N : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hNn
  have hcNn : c < q * (n : Rat) := by
    have hle : q * (N : Rat) ≤ q * (n : Rat) :=
      Rat.mul_le_mul_of_nonneg_left hNnRat hqnonneg
    exact rat_lt_of_lt_le hcN hle
  have hpowQNat : n ≤ n ^ Q := Nat.le_self_pow (Nat.ne_of_gt hQ) n
  have hpowQ : (n : Rat) ≤ (n : Rat) ^ Q := by
    have h' : (n : Rat) ≤ ((n ^ Q : Nat) : Rat) := Rat.natCast_le_natCast.mpr hpowQNat
    rwa [Rat.natCast_pow] at h'
  have hcNq : c < q * (n : Rat) ^ Q := by
    have hle : q * (n : Rat) ≤ q * (n : Rat) ^ Q :=
      Rat.mul_le_mul_of_nonneg_left hpowQ hqnonneg
    exact rat_lt_of_lt_le hcNn hle
  have htermC : c * (n : Rat) ^ (3 * Q) < q * (n : Rat) ^ (4 * Q) := by
    have hm := Rat.mul_lt_mul_of_pos_right hcNq
      (Rat.pow_pos (a := (n : Rat)) (n := 3 * Q) hnpos)
    have hlhs : (q * (n : Rat) ^ Q) * (n : Rat) ^ (3 * Q) =
        q * (n : Rat) ^ (4 * Q) := by
      rw [Rat.mul_assoc, ← rat_pow_add, show Q + 3 * Q = 4 * Q from by omega]
    rwa [hlhs] at hm
  have hpow4Nat : n ≤ n ^ (4 * Q) := Nat.le_self_pow (by omega : 4 * Q ≠ 0) n
  have hNle4 : N ≤ n ^ (4 * Q) := Nat.le_trans hNn hpow4Nat
  have hNle4Rat : (N : Rat) ≤ (n : Rat) ^ (4 * Q) := by
    have h' : (N : Rat) ≤ ((n ^ (4 * Q) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hNle4
    rwa [Rat.natCast_pow] at h'
  have htermD : d < q * (n : Rat) ^ (4 * Q) := by
    have hle : q * (N : Rat) ≤ q * (n : Rat) ^ (4 * Q) :=
      Rat.mul_le_mul_of_nonneg_left hNle4Rat hqnonneg
    exact rat_lt_of_lt_le hdN hle
  have hsum := rat_add_lt_add htermC htermD
  have hqq : q + q = a / 2 := by
    dsimp [q]
    grind
  have hrhs : q * (n : Rat) ^ (4 * Q) + q * (n : Rat) ^ (4 * Q) =
      (a / 2) * (n : Rat) ^ (4 * Q) := by
    rw [← Rat.add_mul, hqq]
  rw [hrhs] at hsum
  exact hsum

theorem four_thirds_preservation (a c d : Rat) (ha : 0 < a) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      c * (n : Rat) ^ 3 + d < (a / 2) * (n : Rat) ^ 4 := by
  have h := frontier_preservation a c d ha 1 (by decide)
  simpa only [polyLoss, Nat.mul_one] using h

theorem no_local_transport_above_four_thirds
    (a b c d : Rat) (ha : 0 < a) (hb : 0 < b)
    (P Q : Nat) (hQ : 0 < Q) (hgt : 4 * Q < 3 * P) :
    ∃ n : Nat,
      polyLoss c d Q n < (a / 2) * (n : Rat) ^ (4 * Q) ∧
      (a / 2) * (n : Rat) ^ (4 * Q) < b * (n : Rat) ^ (3 * P) := by
  obtain ⟨N, hN⟩ := frontier_preservation a c d ha Q hQ
  have ha2pos : 0 < a / 2 := rat_div_pos ha (Rat.natCast_pos.mpr (by decide : 0 < 2))
  obtain ⟨M, hM⟩ := exists_nat_gt_rat ((a / 2) / b)
  let n : Nat := N + M + 1
  have hNn : N ≤ n := by dsimp [n]; omega
  have hMn : M < n := by dsimp [n]; omega
  have hnposNat : 0 < n := by dsimp [n]; omega
  have hnpos : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hnposNat
  have hMlt : (M : Rat) < (n : Rat) :=
    Rat.natCast_lt_natCast.mpr hMn
  have hratio : (a / 2) / b < (n : Rat) := rat_lt_trans hM hMlt
  have hless : a / 2 < b * (n : Rat) := by
    have h := (Rat.div_lt_iff hb).mp hratio
    rwa [Rat.mul_comm] at h
  let D : Nat := 3 * P - 4 * Q
  have hDpos : 0 < D := by dsimp [D]; omega
  have hpowDNat : n ≤ n ^ D := Nat.le_self_pow (Nat.ne_of_gt hDpos) n
  have hpowD : (n : Rat) ≤ (n : Rat) ^ D := by
    have h' : (n : Rat) ≤ ((n ^ D : Nat) : Rat) := Rat.natCast_le_natCast.mpr hpowDNat
    rwa [Rat.natCast_pow] at h'
  have hlessD : a / 2 < b * (n : Rat) ^ D := by
    have hle : b * (n : Rat) ≤ b * (n : Rat) ^ D :=
      Rat.mul_le_mul_of_nonneg_left hpowD (Rat.le_of_lt hb)
    exact rat_lt_of_lt_le hless hle
  have hmul := Rat.mul_lt_mul_of_pos_right hlessD
    (Rat.pow_pos (a := (n : Rat)) (n := 4 * Q) hnpos)
  have hpowEq : (n : Rat) ^ D * (n : Rat) ^ (4 * Q) = (n : Rat) ^ (3 * P) := by
    rw [← rat_pow_add]
    congr 1
    dsimp [D]
    omega
  have hsecond : (a / 2) * (n : Rat) ^ (4 * Q) < b * (n : Rat) ^ (3 * P) := by
    have h' : (a / 2) * (n : Rat) ^ (4 * Q) <
        (b * (n : Rat) ^ D) * (n : Rat) ^ (4 * Q) := hmul
    rw [Rat.mul_assoc, hpowEq] at h'
    exact h'
  exact ⟨n, hN n hNn, hsecond⟩

def fourThirds : Rat := (4 : Rat) / 3

def paperExponentConstant : Rat := (1 : Rat) / 1600 / 1600

def bssExponentConstant : Rat := ExponentTransfer.scale paperExponentConstant 3

theorem paperExponentConstant_eq :
    paperExponentConstant = (1 : Rat) / ((1600 * 1600 : Nat) : Rat) := by
  unfold paperExponentConstant
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  grind

theorem paperExponentConstant_pos : 0 < paperExponentConstant := by
  unfold paperExponentConstant
  exact rat_div_pos (rat_div_pos (Rat.natCast_pos.mpr (by decide : 0 < 1))
    (Rat.natCast_pos.mpr (by decide : 0 < 1600)))
    (Rat.natCast_pos.mpr (by decide : 0 < 1600))

theorem bssExponentConstant_pos : 0 < bssExponentConstant :=
  ExponentTransfer.scale_pos paperExponentConstant paperExponentConstant_pos 3 (by decide)

theorem bssExponentConstant_lt_paper :
    bssExponentConstant < paperExponentConstant :=
  ExponentTransfer.scale_lt_self paperExponentConstant paperExponentConstant_pos (by decide)

theorem fourThirds_gt_one : (1 : Rat) < fourThirds := by
  unfold fourThirds
  grind

end ExponentWall

end VPVNP
