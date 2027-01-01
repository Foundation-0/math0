import Init

/-
Exact three-wall dilation lattice, disjoint-support commutator elimination,
and the modified-SQG smooth-weight Hardy threshold.

All quantities are integer or `RatPair` (numerator / positive denominator).
`dilExp(d, α) = 1 - d/(4α) = (4α - d)/(4α)`.
`E(d, α) = (d+2)/(2α) - 2`, and `2·dilExp + E = 1/α`.
`λ_ess(w) = 1 + (4/5)w`, negative exactly for `w < -5/4`.
-/

@[ext] structure RatPair where
  num : Int
  den : Nat
deriving Repr, DecidableEq

namespace RatPair

def d (q : RatPair) : Int := (q.den + 1 : Nat)

def zero : RatPair := ⟨0, 0⟩

def equiv (a b : RatPair) : Prop :=
  a.num * b.d = b.num * a.d

def lt (a b : RatPair) : Prop :=
  a.num * b.d < b.num * a.d

instance (a b : RatPair) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * b.d = b.num * a.d))

instance (a b : RatPair) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * b.d < b.num * a.d))

def neg (a : RatPair) : RatPair := ⟨-a.num, a.den⟩

def add (a b : RatPair) : RatPair where
  num := a.num * b.d + b.num * a.d
  den := (a.den + 1) * (b.den + 1) - 1

def mul (a b : RatPair) : RatPair where
  num := a.num * b.num
  den := (a.den + 1) * (b.den + 1) - 1

private theorem d_pos (q : RatPair) : 0 < q.d := by
  unfold d
  omega

theorem equiv_refl (a : RatPair) : equiv a a := rfl

theorem equiv_symm {a b : RatPair} (h : equiv a b) : equiv b a := by
  unfold equiv at *
  exact h.symm

private theorem mul_right_comm (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

theorem equiv_trans {a b c : RatPair} (hab : equiv a b) (hbc : equiv b c) :
    equiv a c := by
  unfold equiv at *
  have hb : b.d ≠ 0 := by
    have := d_pos b
    omega
  have step : a.num * c.d * b.d = c.num * a.d * b.d := by
    calc
      a.num * c.d * b.d = a.num * b.d * c.d := by rw [mul_right_comm]
      _ = b.num * a.d * c.d := by rw [hab]
      _ = b.num * c.d * a.d := by rw [mul_right_comm]
      _ = c.num * b.d * a.d := by rw [hbc]
      _ = c.num * a.d * b.d := by rw [mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb step

theorem add_comm_eq (a b : RatPair) : add a b = add b a := by
  ext
  · exact Int.add_comm _ _
  · exact congrArg (fun t => t - 1) (Nat.mul_comm _ _)

theorem mul_comm_eq (a b : RatPair) : mul a b = mul b a := by
  ext
  · exact Int.mul_comm _ _
  · exact congrArg (fun t => t - 1) (Nat.mul_comm _ _)

theorem neg_neg_eq (a : RatPair) : neg (neg a) = a := by
  ext
  · exact Int.neg_neg _
  · rfl

theorem add_zero_eq (a : RatPair) : add a zero = a := by
  apply RatPair.ext
  · have hnum : (add a zero).num = a.num * zero.d + zero.num * a.d := rfl
    rw [hnum]
    have hzn : zero.num = 0 := rfl
    have hzd : zero.d = 1 := rfl
    rw [hzn, hzd]
    omega
  · have hden : (add a zero).den = (a.den + 1) * (zero.den + 1) - 1 := rfl
    rw [hden]
    have hzd : zero.den = 0 := rfl
    rw [hzd]
    omega

theorem mul_one_eq (a : RatPair) : mul a ⟨1, 0⟩ = a := by
  apply RatPair.ext
  · have hnum : (mul a ⟨1, 0⟩).num = a.num * 1 := rfl
    rw [hnum]
    omega
  · have hden : (mul a ⟨1, 0⟩).den = (a.den + 1) * 1 - 1 := rfl
    rw [hden]
    omega

theorem lt_zero_iff_num (q : RatPair) : lt q zero ↔ q.num < 0 := by
  have hzn : zero.num = 0 := rfl
  have hzd : zero.d = 1 := rfl
  unfold lt
  rw [hzn, hzd]
  omega

/-- Cross-multiplication order. `le a b` is `a.num / a.d ≤ b.num / b.d`. -/
def le (a b : RatPair) : Prop :=
  a.num * b.d ≤ b.num * a.d

instance (a b : RatPair) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * b.d ≤ b.num * a.d))

private theorem le_refl (a : RatPair) : le a a := by
  unfold le
  exact Int.le_refl _

private theorem add_d (a b : RatPair) : (add a b).d = a.d * b.d := by
  unfold add d
  have hnat : (a.den + 1) * (b.den + 1) - 1 + 1 = (a.den + 1) * (b.den + 1) := by
    have hpos : 0 < (a.den + 1) * (b.den + 1) :=
      Nat.mul_pos (Nat.succ_pos a.den) (Nat.succ_pos b.den)
    omega
  rw [hnat, Int.natCast_mul]

private theorem shuffle_left (x p q r : Int) :
    x * p * (q * r) = (x * q) * (p * r) := by
  calc
    x * p * (q * r) = x * (p * (q * r)) := by rw [Int.mul_assoc]
    _ = x * (p * q * r) := by rw [Int.mul_assoc]
    _ = x * (q * p * r) := by
      rw [Int.mul_comm p q]
    _ = x * (q * (p * r)) := by rw [← Int.mul_assoc]
    _ = x * q * (p * r) := by rw [← Int.mul_assoc]

private theorem shuffle_right (x p q r : Int) :
    x * p * (q * r) = (x * r) * (p * q) := by
  calc
    x * p * (q * r) = x * (p * (q * r)) := by rw [Int.mul_assoc]
    _ = x * ((p * q) * r) := by rw [← Int.mul_assoc]
    _ = x * (r * (p * q)) := by rw [Int.mul_comm]
    _ = x * r * (p * q) := by rw [← Int.mul_assoc]

/-- Addition preserves the cross-multiplication order. -/
private theorem le_add (a b c d : RatPair) (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  unfold le at *
  have hAd : (add a c).d = a.d * c.d := add_d a c
  have hBd : (add b d).d = b.d * d.d := add_d b d
  have hAn : (add a c).num = a.num * c.d + c.num * a.d := rfl
  have hBn : (add b d).num = b.num * d.d + d.num * b.d := rfl
  rw [hAn, hBn, hAd, hBd, Int.add_mul, Int.add_mul]
  have hpos1 : 0 ≤ c.d * d.d :=
    Int.mul_nonneg (Int.le_of_lt (d_pos c)) (Int.le_of_lt (d_pos d))
  have hpos2 : 0 ≤ a.d * b.d :=
    Int.mul_nonneg (Int.le_of_lt (d_pos a)) (Int.le_of_lt (d_pos b))
  have raw1 : a.num * b.d * (c.d * d.d) ≤ b.num * a.d * (c.d * d.d) :=
    Int.mul_le_mul_of_nonneg_right hab hpos1
  have raw2 : c.num * d.d * (a.d * b.d) ≤ d.num * c.d * (a.d * b.d) :=
    Int.mul_le_mul_of_nonneg_right hcd hpos2
  have h1 : (a.num * c.d) * (b.d * d.d) ≤ (b.num * d.d) * (a.d * c.d) := by
    have hL : a.num * b.d * (c.d * d.d) = (a.num * c.d) * (b.d * d.d) :=
      shuffle_left a.num b.d c.d d.d
    have hR : b.num * a.d * (c.d * d.d) = (b.num * d.d) * (a.d * c.d) :=
      shuffle_right b.num a.d c.d d.d
    rw [← hL, ← hR]
    exact raw1
  have h2 : (c.num * a.d) * (b.d * d.d) ≤ (d.num * b.d) * (a.d * c.d) := by
    have hL : c.num * d.d * (a.d * b.d) = (c.num * a.d) * (b.d * d.d) := by
      have hstep := shuffle_right c.num d.d a.d b.d
      -- c.num * d.d * (a.d * b.d) = (c.num * b.d) * (d.d * a.d)
      -- reshuffle into (c.num * a.d) * (b.d * d.d)
      calc
        c.num * d.d * (a.d * b.d) = (c.num * b.d) * (d.d * a.d) := hstep
        _ = (c.num * b.d) * (a.d * d.d) := by rw [Int.mul_comm d.d a.d]
        _ = c.num * b.d * (a.d * d.d) := by rw [Int.mul_assoc]
        _ = (c.num * a.d) * (b.d * d.d) := shuffle_left c.num b.d a.d d.d
    have hR : d.num * c.d * (a.d * b.d) = (d.num * b.d) * (a.d * c.d) := by
      have hstep := shuffle_right d.num c.d a.d b.d
      calc
        d.num * c.d * (a.d * b.d) = (d.num * b.d) * (c.d * a.d) := hstep
        _ = (d.num * b.d) * (a.d * c.d) := by rw [Int.mul_comm c.d a.d]
    rw [← hL, ← hR]
    exact raw2
  exact Int.add_le_add h1 h2

end RatPair

structure PosRat where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

def dilNum (dim : Nat) (α : PosRat) : Int :=
  4 * (α.num : Int) - (dim : Int) * (α.den : Int)

def energyNum (dim : Nat) (α : PosRat) : Int :=
  ((dim + 2 : Nat) : Int) * (α.den : Int) - 4 * (α.num : Int)

def velNum (α : PosRat) : Int :=
  2 * (α.num : Int) - (α.den : Int)

def dilExp (dim : Nat) (α : PosRat) : RatPair :=
  ⟨dilNum dim α, 4 * α.num - 1⟩

def alphaNS : PosRat := ⟨1, 1, by decide, by decide⟩
def alphaLions : PosRat := ⟨5, 4, by decide, by decide⟩
def alphaHalf : PosRat := ⟨1, 2, by decide, by decide⟩
def alphaFiveEighths : PosRat := ⟨5, 8, by decide, by decide⟩
def alphaOne : PosRat := ⟨1, 1, by decide, by decide⟩

private theorem nat_sub_neg_iff_lt (a b : Nat) :
    (a : Int) - (b : Int) < 0 ↔ a < b := by omega

private theorem nat_sub_eq_zero_iff (a b : Nat) :
    (a : Int) - (b : Int) = 0 ↔ a = b := by omega

private theorem nat_sub_pos_iff_gt (a b : Nat) :
    0 < (a : Int) - (b : Int) ↔ b < a := by omega

private theorem cast_four_mul (n : Nat) :
    (4 : Int) * (n : Int) = ↑(4 * n) := by
  have : (4 : Int) = ((4 : Nat) : Int) := rfl
  rw [this]
  exact Int.natCast_mul 4 n

private theorem dilExp_d (dim : Nat) (α : PosRat) :
    (dilExp dim α).d = 4 * (α.num : Int) := by
  have hnum : 0 < α.num := α.num_pos
  have hnat : 4 * α.num - 1 + 1 = 4 * α.num := by omega
  unfold dilExp RatPair.d
  rw [hnat]
  exact (cast_four_mul α.num).symm

private theorem dilNum_neg_iff (dim : Nat) (α : PosRat) :
    dilNum dim α < 0 ↔ 4 * α.num < dim * α.den := by
  unfold dilNum
  rw [cast_four_mul α.num, ← Int.natCast_mul dim α.den]
  exact nat_sub_neg_iff_lt (4 * α.num) (dim * α.den)

private theorem dilNum_zero_iff (dim : Nat) (α : PosRat) :
    dilNum dim α = 0 ↔ 4 * α.num = dim * α.den := by
  unfold dilNum
  rw [cast_four_mul α.num, ← Int.natCast_mul dim α.den]
  exact nat_sub_eq_zero_iff (4 * α.num) (dim * α.den)

private theorem dilNum_pos_iff (dim : Nat) (α : PosRat) :
    0 < dilNum dim α ↔ dim * α.den < 4 * α.num := by
  unfold dilNum
  rw [cast_four_mul α.num, ← Int.natCast_mul dim α.den]
  exact nat_sub_pos_iff_gt (4 * α.num) (dim * α.den)

theorem dil_neg_iff (dim : Nat) (α : PosRat) :
    RatPair.lt (dilExp dim α) RatPair.zero ↔ 4 * α.num < dim * α.den := by
  rw [RatPair.lt_zero_iff_num]
  exact dilNum_neg_iff dim α

theorem dil_zero_iff (dim : Nat) (α : PosRat) :
    RatPair.equiv (dilExp dim α) RatPair.zero ↔ 4 * α.num = dim * α.den := by
  have hzN : RatPair.zero.num = 0 := rfl
  have hzD : RatPair.zero.d = 1 := rfl
  unfold RatPair.equiv
  rw [hzN, hzD, Int.zero_mul, Int.mul_one]
  exact dilNum_zero_iff dim α

theorem dil_pos_iff (dim : Nat) (α : PosRat) :
    RatPair.lt RatPair.zero (dilExp dim α) ↔ dim * α.den < 4 * α.num := by
  have hzN : RatPair.zero.num = 0 := rfl
  have hzD : RatPair.zero.d = 1 := rfl
  unfold RatPair.lt
  rw [hzN, hzD, Int.zero_mul, Int.mul_one]
  exact dilNum_pos_iff dim α

theorem dil_sign_trichotomy (dim : Nat) (α : PosRat) :
    (dilNum dim α < 0 ∨ dilNum dim α = 0 ∨ 0 < dilNum dim α) ∧
      (dilNum dim α < 0 → dilNum dim α ≠ 0) ∧
      (dilNum dim α < 0 → ¬ 0 < dilNum dim α) ∧
      (dilNum dim α = 0 → ¬ 0 < dilNum dim α) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Int.lt_trichotomy (dilNum dim α) 0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h heq
    exact Int.ne_of_lt h heq
  · intro h hp
    exact Int.lt_irrefl (0 : Int) (Int.lt_trans hp h)
  · intro heq hp
    simp [heq] at hp

theorem ns3d_supercritical_quarter :
    dilNum 3 alphaNS = 1 ∧ (dilExp 3 alphaNS).d = 4 ∧
      RatPair.equiv (dilExp 3 alphaNS) ⟨1, 3⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

theorem ns_between_walls :
    3 * alphaNS.den < 4 * alphaNS.num ∧ 4 * alphaNS.num < 5 * alphaNS.den := by
  decide

def allThreeWalls (dim : Nat) (α : PosRat) : Prop :=
  α.den < 2 * α.num ∧ dim * α.den < 4 * α.num ∧ 4 * α.num < (dim + 2) * α.den

instance (dim : Nat) (α : PosRat) : Decidable (allThreeWalls dim α) :=
  inferInstanceAs (Decidable
    (α.den < 2 * α.num ∧ dim * α.den < 4 * α.num ∧ 4 * α.num < (dim + 2) * α.den))

theorem ns3d_three_walls : allThreeWalls 3 alphaNS := by decide

theorem lions_dilExp_two_fifths :
    dilNum 3 alphaLions = 8 ∧ (dilExp 3 alphaLions).d = 20 ∧
      RatPair.equiv (dilExp 3 alphaLions) ⟨2, 4⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem lions_energy_zero : energyNum 3 alphaLions = 0 := by decide

theorem lions_edge_not_three_walls : ¬ allThreeWalls 3 alphaLions := by decide

theorem sqg_critical_zero :
    dilNum 2 alphaHalf = 0 ∧ RatPair.equiv (dilExp 2 alphaHalf) RatPair.zero := by
  refine ⟨?_, ?_⟩ <;> decide

theorem sqg_critical_not_three_walls : ¬ allThreeWalls 2 alphaHalf := by decide

theorem sqg2d_alpha_one_half :
    dilNum 2 alphaOne = 2 ∧ (dilExp 2 alphaOne).d = 4 ∧
      RatPair.equiv (dilExp 2 alphaOne) ⟨1, 1⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem ns4d_critical_zero :
    dilNum 4 alphaNS = 0 ∧ RatPair.equiv (dilExp 4 alphaNS) RatPair.zero := by
  refine ⟨?_, ?_⟩ <;> decide

theorem ns4d_not_three_walls : ¬ allThreeWalls 4 alphaNS := by decide

theorem hypo_half_neg_half :
    dilNum 3 alphaHalf = -2 ∧ (dilExp 3 alphaHalf).d = 4 ∧
      RatPair.equiv (dilExp 3 alphaHalf) ⟨-1, 1⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem hypo3d_iff_below_three_quarters (α : PosRat) :
    dilNum 3 α < 0 ↔ 4 * α.num < 3 * α.den :=
  dilNum_neg_iff 3 α

theorem velocity_pos_iff (α : PosRat) :
    0 < velNum α ↔ α.den < 2 * α.num := by
  unfold velNum
  have hL : (2 : Int) * (α.num : Int) = ↑(2 * α.num) := by
    have : (2 : Int) = ((2 : Nat) : Int) := rfl
    rw [this]
    exact Int.natCast_mul 2 α.num
  rw [hL]
  exact nat_sub_pos_iff_gt (2 * α.num) α.den

theorem energy_pos_iff (dim : Nat) (α : PosRat) :
    0 < energyNum dim α ↔ 4 * α.num < (dim + 2) * α.den := by
  unfold energyNum
  have hL : ((dim + 2 : Nat) : Int) * (α.den : Int) = ↑((dim + 2) * α.den) :=
    Int.natCast_mul (dim + 2) α.den
  rw [hL, cast_four_mul α.num]
  exact nat_sub_pos_iff_gt ((dim + 2) * α.den) (4 * α.num)

theorem two_dil_plus_energy_num (dim : Nat) (α : PosRat) :
    dilNum dim α + energyNum dim α = 2 * (α.den : Int) := by
  unfold dilNum energyNum
  have hcast : ((dim + 2 : Nat) : Int) = (dim : Int) + 2 := by omega
  rw [hcast, Int.add_mul]
  generalize a : 4 * (α.num : Int) = A
  generalize b : (dim : Int) * (α.den : Int) = B
  generalize c : (2 : Int) * (α.den : Int) = C
  omega

theorem balance_equals_inv_alpha (dim : Nat) (α : PosRat) :
    (dilNum dim α + energyNum dim α) * (α.num : Int) =
      (α.den : Int) * (2 * (α.num : Int)) := by
  rw [two_dil_plus_energy_num]
  calc
    (2 * (α.den : Int)) * (α.num : Int) = 2 * ((α.den : Int) * (α.num : Int)) := by
      rw [Int.mul_assoc]
    _ = 2 * ((α.num : Int) * (α.den : Int)) := by rw [Int.mul_comm (α.den : Int)]
    _ = (2 * (α.num : Int)) * (α.den : Int) := by rw [← Int.mul_assoc]
    _ = (α.den : Int) * (2 * (α.num : Int)) := by rw [Int.mul_comm]

private theorem sub_sub (x y z : Int) : x - (y - z) = x - y + z := by omega

private theorem four_swap (an bn : Int) : 4 * bn * an = 4 * an * bn := by
  calc
    4 * bn * an = 4 * (bn * an) := by rw [Int.mul_assoc]
    _ = 4 * (an * bn) := by rw [Int.mul_comm bn an]
    _ = 4 * an * bn := by rw [← Int.mul_assoc]

private theorem sub_lt_cancel (a b c : Int) (h : b < c) : a - c < a - b := by omega

private theorem diff_formula (d an ad bn bd : Int) :
    (4 * bn - d * bd) * an - (4 * an - d * ad) * bn
      = d * (ad * bn - bd * an) := by
  calc
    (4 * bn - d * bd) * an - (4 * an - d * ad) * bn
        = (4 * bn * an - (d * bd) * an) - (4 * an * bn - (d * ad) * bn) := by
          rw [Int.sub_mul, Int.sub_mul]
    _ = (4 * bn * an - (d * bd) * an) - (4 * an * bn) + (d * ad) * bn := by
          rw [sub_sub]
    _ = (4 * bn * an - 4 * an * bn) - (d * bd) * an + (d * ad) * bn := by
          omega
    _ = (4 * an * bn - 4 * an * bn) - (d * bd) * an + (d * ad) * bn := by
          rw [four_swap an bn]
    _ = 0 - (d * bd) * an + (d * ad) * bn := by
          omega
    _ = (d * ad) * bn - (d * bd) * an := by
          omega
    _ = d * (ad * bn) - d * (bd * an) := by
          rw [Int.mul_assoc, Int.mul_assoc]
    _ = d * (ad * bn - bd * an) := by
          rw [← Int.mul_sub]

private theorem scale_cross (x y : Int) : 4 * (x * y) = x * (4 * y) := by
  calc
    4 * (x * y) = 4 * x * y := by rw [← Int.mul_assoc]
    _ = x * 4 * y := by rw [Int.mul_comm 4 x]
    _ = x * (4 * y) := by rw [Int.mul_assoc]

theorem dilExp_strict_antitone_dim (d1 d2 : Nat) (α : PosRat) (h : d1 < d2) :
    RatPair.lt (dilExp d2 α) (dilExp d1 α) := by
  have hdenI : 0 < (α.den : Int) := by
    have := α.den_pos
    omega
  have hd : (d1 : Int) < (d2 : Int) := by omega
  have hmul : (d1 : Int) * (α.den : Int) < (d2 : Int) * (α.den : Int) :=
    Int.mul_lt_mul_of_pos_right hd hdenI
  have hnum : dilNum d2 α < dilNum d1 α := by
    unfold dilNum
    exact sub_lt_cancel (4 * (α.num : Int)) ((d1 : Int) * (α.den : Int))
      ((d2 : Int) * (α.den : Int)) hmul
  unfold RatPair.lt
  rw [dilExp_d, dilExp_d]
  have hpos : 0 < 4 * (α.num : Int) := by
    have := α.num_pos
    omega
  simpa [dilExp] using Int.mul_lt_mul_of_pos_right hnum hpos

theorem dilExp_strict_mono_alpha (dim : Nat) (α β : PosRat) (hd : 0 < dim)
    (hlt : (α.num : Int) * (β.den : Int) < (β.num : Int) * (α.den : Int)) :
    RatPair.lt (dilExp dim α) (dilExp dim β) := by
  have hdI : (0 : Int) < dim := by omega
  have hposCross :
      0 < (α.den : Int) * (β.num : Int) - (β.den : Int) * (α.num : Int) := by
    rw [Int.mul_comm (α.den : Int), Int.mul_comm (β.den : Int)]
    exact Int.sub_pos.mpr hlt
  have hdiff :
      dilNum dim β * (α.num : Int) - dilNum dim α * (β.num : Int) =
        (dim : Int) * ((α.den : Int) * (β.num : Int) - (β.den : Int) * (α.num : Int)) := by
    unfold dilNum
    exact diff_formula (dim : Int) (α.num : Int) (α.den : Int) (β.num : Int) (β.den : Int)
  have hmul : 0 < dilNum dim β * (α.num : Int) - dilNum dim α * (β.num : Int) := by
    rw [hdiff]
    exact Int.mul_pos hdI hposCross
  have hcross : dilNum dim α * (β.num : Int) < dilNum dim β * (α.num : Int) :=
    Int.lt_of_sub_pos hmul
  have h4 : (0 : Int) < 4 := by decide
  have hscaled := Int.mul_lt_mul_of_pos_left hcross h4
  unfold RatPair.lt
  rw [dilExp_d, dilExp_d]
  have hL : 4 * (dilNum dim α * (β.num : Int)) = dilNum dim α * (4 * (β.num : Int)) :=
    scale_cross _ _
  have hR : 4 * (dilNum dim β * (α.num : Int)) = dilNum dim β * (4 * (α.num : Int)) :=
    scale_cross _ _
  simpa [dilExp, hL, hR] using hscaled

theorem modSqg_velocity_quarter :
    velNum alphaFiveEighths = 2 ∧
      RatPair.equiv ⟨velNum alphaFiveEighths, alphaFiveEighths.den - 1⟩ ⟨1, 3⟩ := by
  refine ⟨?_, ?_⟩ <;> decide

theorem modSqg_dilExp_fifth :
    dilNum 2 alphaFiveEighths = 4 ∧ (dilExp 2 alphaFiveEighths).d = 20 ∧
      RatPair.equiv (dilExp 2 alphaFiveEighths) ⟨1, 4⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem modSqg_energy_six_fifths :
    energyNum 2 alphaFiveEighths = 12 ∧
      RatPair.equiv ⟨energyNum 2 alphaFiveEighths, 2 * alphaFiveEighths.num - 1⟩ ⟨6, 4⟩ := by
  refine ⟨?_, ?_⟩ <;> decide

theorem modSqg_q_four_fifths :
    RatPair.equiv ⟨(alphaFiveEighths.den : Int), 2 * alphaFiveEighths.num - 1⟩ ⟨4, 4⟩ := by
  decide

theorem modSqg_pu_fifth :
    RatPair.equiv
      ⟨(2 * alphaFiveEighths.num : Int) - alphaFiveEighths.den,
        2 * alphaFiveEighths.num - 1⟩
      ⟨1, 4⟩ := by
  decide

theorem modSqg_three_walls : allThreeWalls 2 alphaFiveEighths := by decide

theorem modSqg_three_d_subcritical :
    dilNum 3 alphaFiveEighths = -4 ∧ (dilExp 3 alphaFiveEighths).d = 20 ∧
      RatPair.equiv (dilExp 3 alphaFiveEighths) ⟨-1, 4⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

def lambdaEss (w : RatPair) : RatPair :=
  ⟨5 * w.d + 4 * w.num, 5 * (w.den + 1) - 1⟩

def radialExcess (w : RatPair) : Int :=
  4 * w.num + 5 * w.d

theorem lambdaEss_denominator (w : RatPair) : (lambdaEss w).d = 5 * w.d := by
  have hpos : 0 < 5 * (w.den + 1) := by omega
  have hnat : 5 * (w.den + 1) - 1 + 1 = 5 * (w.den + 1) := by omega
  have hden : (lambdaEss w).den = 5 * (w.den + 1) - 1 := rfl
  unfold RatPair.d
  rw [hden, hnat]
  have hmul := Int.natCast_mul 5 (w.den + 1)
  rw [hmul]
  rfl

theorem lambda_num_eq_radial_excess (w : RatPair) :
    (lambdaEss w).num = radialExcess w := by
  have hnum : (lambdaEss w).num = 5 * w.d + 4 * w.num := rfl
  rw [hnum]
  unfold radialExcess
  omega

theorem lambda_neg_iff_weight (w : RatPair) :
    (lambdaEss w).num < 0 ↔ RatPair.lt w ⟨-5, 3⟩ := by
  have hnum : (lambdaEss w).num = 5 * w.d + 4 * w.num := rfl
  have hthrN : (⟨-5, 3⟩ : RatPair).num = -5 := rfl
  have hthrD : (⟨-5, 3⟩ : RatPair).d = 4 := rfl
  rw [hnum]
  unfold RatPair.lt
  rw [hthrN, hthrD]
  omega

theorem lambda_zero_on_threshold :
    (lambdaEss ⟨-5, 3⟩).num = 0 ∧ RatPair.equiv (lambdaEss ⟨-5, 3⟩) RatPair.zero := by
  refine ⟨?_, ?_⟩ <;> decide

theorem lambda_neg_three_halves :
    (lambdaEss ⟨-3, 1⟩).num = -2 ∧ (lambdaEss ⟨-3, 1⟩).d = 10 ∧
      RatPair.equiv (lambdaEss ⟨-3, 1⟩) ⟨-1, 4⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem lambda_pos_neg_one :
    (lambdaEss ⟨-1, 0⟩).num = 1 ∧ (lambdaEss ⟨-1, 0⟩).d = 5 ∧
      RatPair.equiv (lambdaEss ⟨-1, 0⟩) ⟨1, 4⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem radial_excess_iff_weight (w : RatPair) :
    radialExcess w < 0 ↔ RatPair.lt w ⟨-5, 3⟩ := by
  have hthrN : (⟨-5, 3⟩ : RatPair).num = -5 := rfl
  have hthrD : (⟨-5, 3⟩ : RatPair).d = 4 := rfl
  unfold radialExcess RatPair.lt
  rw [hthrN, hthrD]
  omega

theorem lambda_neg_iff_radial_convergence (w : RatPair) :
    (lambdaEss w).num < 0 ↔ radialExcess w < 0 := by
  rw [lambda_num_eq_radial_excess]

theorem unweighted_scalar_outside :
    radialExcess ⟨0, 0⟩ = 5 ∧ (lambdaEss ⟨0, 0⟩).num = 5 ∧
      RatPair.lt ⟨-5, 3⟩ ⟨0, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

private theorem sumNat_zero {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → f i = 0) : sumNat n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : ∀ i, i < n → f i = 0 :=
      fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))
    have hlast : f n = 0 := h n (Nat.lt_succ_self n)
    unfold sumNat
    rw [ih hprev, hlast]
    omega

/-- Diagonal multiplier supported on `zone`. Off the zone the output site is zero. -/
def zoneMul (zone : Nat → Bool) (weight v : Nat → Int) (i : Nat) : Int :=
  if zone i then weight i * v i else 0

/-- Finite-grid pairing of the first `n` sites. -/
def dotN (n : Nat) (force u : Nat → Int) : Int :=
  sumNat n (fun i => force i * u i)

/-- `<force, M v>`, where `M` is the zone-supported diagonal multiplier. -/
def forcingPair (n : Nat) (zone : Nat → Bool) (weight force v : Nat → Int) : Int :=
  dotN n force (fun i => zoneMul zone weight v i)

/-- One-step difference stencil. The last site has no forward neighbor, so it is zero. -/
def localStep (n : Nat) (v : Nat → Int) (i : Nat) : Int :=
  if i + 1 < n then v i - v (i + 1) else 0

def mulDiag (weight v : Nat → Int) (i : Nat) : Int :=
  weight i * v i

/-- Site value of the commutator `[M_w, L]` of the diagonal weight and `localStep`. -/
def commutatorAt (n : Nat) (weight v : Nat → Int) (i : Nat) : Int :=
  weight i * localStep n v i - localStep n (mulDiag weight v) i

theorem cross_zero_of_disjoint (n : Nat) (zone : Nat → Bool) (weight force v : Nat → Int)
    (h : ∀ i, i < n → zone i = true → force i = 0) :
    forcingPair n zone weight force v = 0 := by
  unfold forcingPair dotN
  refine sumNat_zero ?_
  intro i hi
  unfold zoneMul
  cases hz : zone i
  · rw [hz]
    change force i * 0 = 0
    exact Int.mul_zero _
  · rw [hz, h i hi hz]
    change 0 * (weight i * v i) = 0
    exact Int.zero_mul _

/-- On every interior edge with equal endpoint weights the stencil commutator is zero. -/
theorem commutator_zero_on_constant_weight (n : Nat) (weight v : Nat → Int)
    (h : ∀ i, i + 1 < n → weight i = weight (i + 1)) (i : Nat) :
    commutatorAt n weight v i = 0 := by
  by_cases hi : i + 1 < n
  · have hL : localStep n v i = v i - v (i + 1) := by
      unfold localStep
      rw [if_pos hi]
    have hM : localStep n (mulDiag weight v) i =
        weight i * v i - weight (i + 1) * v (i + 1) := by
      unfold localStep mulDiag
      rw [if_pos hi]
    rw [commutatorAt, hL, hM, h i hi, Int.mul_sub]
    omega
  · have hL : localStep n v i = 0 := by
      unfold localStep
      rw [if_neg hi]
    have hM : localStep n (mulDiag weight v) i = 0 := by
      unfold localStep
      rw [if_neg hi]
    rw [commutatorAt, hL, hM]
    omega

theorem overlap_commutator_one :
    forcingPair 1 (fun _ => true) (fun _ => 1) (fun _ => 1) (fun _ => 1) = 1 := by
  decide

def zoneOnly0 (i : Nat) : Bool := i == 0

theorem two_site_overlap_commutator :
    forcingPair 2 zoneOnly0 (fun _ => 2) (fun i => if i == 0 then 1 else 4) (fun _ => 1) = 2 := by
  decide

/-- A weight jump across one interior edge produces a nonzero stencil commutator. -/
theorem commutator_jump_one :
    commutatorAt 2 (fun i => if i == 0 then 0 else 1) (fun _ => 1) 0 = 1 := by
  decide

private theorem disjoint_excludes_overlap (n : Nat) (zone : Nat → Bool) (force : Nat → Int)
    (h : ∀ i, i < n → zone i = true → force i = 0) :
    ¬ ∃ i, i < n ∧ zone i = true ∧ force i ≠ 0 := by
  intro hex
  rcases hex with ⟨i, hi, hz, hf⟩
  exact hf (h i hi hz)

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.lt_trichotomy a 0 with h | rfl | h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
  · simp
  · exact Int.le_of_lt (Int.mul_pos h h)

private theorem sq_ge_one_of_ne_zero (a : Int) (h : a ≠ 0) : 1 ≤ a * a := by
  have ha : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h
  have hpos : 1 ≤ a.natAbs := Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha)
  have hmul : 1 ≤ a.natAbs * a.natAbs := by
    have : 1 * 1 ≤ a.natAbs * a.natAbs := Nat.mul_le_mul hpos hpos
    simpa using this
  have hcast : (1 : Int) ≤ ↑(a.natAbs * a.natAbs) := by omega
  simpa [Int.natAbs_mul_self] using hcast

def singularShell (w : Int) (k : Nat) : Int :=
  -(w * w) * (((k + 1) * (k + 1) : Nat) : Int)

theorem singular_shell_negative (w : Int) (hw : w ≠ 0) (k : Nat) :
    singularShell w k < 0 := by
  unfold singularShell
  have hNnat : 0 < (k + 1) * (k + 1) :=
    Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
  have hN : (0 : Int) < ↑((k + 1) * (k + 1)) := Int.ofNat_lt.mpr hNnat
  have hsq : 0 < w * w :=
    Int.lt_of_lt_of_le Int.zero_lt_one (sq_ge_one_of_ne_zero w hw)
  have hprod : 0 < w * w * ↑((k + 1) * (k + 1)) := Int.mul_pos hsq hN
  have hneg : -(w * w * ↑((k + 1) * (k + 1))) < 0 := Int.neg_lt_zero_iff.mpr hprod
  rw [← Int.neg_mul_eq_neg_mul]
  exact hneg

theorem singular_unbounded_below (w : Int) (hw : w ≠ 0) (M : Int) :
    ∃ k : Nat, singularShell w k < M := by
  refine ⟨M.natAbs, ?_⟩
  have hsq : 1 ≤ w * w := sq_ge_one_of_ne_zero w hw
  have hNnat : M.natAbs < (M.natAbs + 1) * (M.natAbs + 1) := by
    have hpos : 0 < M.natAbs + 1 := by omega
    have hle : (M.natAbs + 1) * 1 ≤ (M.natAbs + 1) * (M.natAbs + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hpos)
    have hstep : M.natAbs + 1 ≤ (M.natAbs + 1) * (M.natAbs + 1) := by simpa using hle
    omega
  have hAbs : -M ≤ (M.natAbs : Int) := by
    simpa [Int.natAbs_neg] using (Int.le_natAbs (a := -M))
  have hNgt : -M < (((M.natAbs + 1) * (M.natAbs + 1) : Nat) : Int) := by
    have : (M.natAbs : Int) < ↑((M.natAbs + 1) * (M.natAbs + 1)) := by omega
    exact Int.lt_of_le_of_lt hAbs this
  have hS : singularShell w M.natAbs = -(w * w) * ↑((M.natAbs + 1) * (M.natAbs + 1)) := rfl
  rw [hS, ← Int.neg_mul_eq_neg_mul]
  have hNpos : 0 ≤ (((M.natAbs + 1) * (M.natAbs + 1) : Nat) : Int) := Int.natCast_nonneg _
  have hge : ↑((M.natAbs + 1) * (M.natAbs + 1)) ≤
      w * w * ↑((M.natAbs + 1) * (M.natAbs + 1)) := by
    have := Int.mul_le_mul_of_nonneg_right hsq hNpos
    simpa using this
  have hle : -(w * w * ↑((M.natAbs + 1) * (M.natAbs + 1))) ≤
      -↑((M.natAbs + 1) * (M.natAbs + 1)) := Int.neg_le_neg hge
  have hstrict : -↑((M.natAbs + 1) * (M.natAbs + 1)) < M := by omega
  exact Int.lt_of_le_of_lt hle hstrict

theorem smooth_gap_nonneg (w g : Int) (r2 : Nat) :
    0 ≤ (w * w) * (g * g) * (r2 : Int) := by
  exact Int.mul_nonneg (Int.mul_nonneg (sq_nonneg w) (sq_nonneg g)) (Int.natCast_nonneg _)

theorem smooth_shell_identity (A : Int) (r2 : Nat) :
    ((1 + r2 : Nat) : Int) * (-A) + A * (r2 : Int) = -A := by
  have hcast : ((1 + r2 : Nat) : Int) = (1 : Int) + (r2 : Int) := by omega
  rw [hcast, Int.add_mul, Int.one_mul, Int.mul_neg, Int.mul_comm (r2 : Int) A]
  omega

theorem smooth_gap_sum_nonneg (n : Nat) (w : Int) (g : Nat → Int) (r2 : Nat → Nat) :
    0 ≤ sumNat n (fun i => (w * w) * (g i * g i) * ((r2 i) : Int)) := by
  induction n with
  | zero =>
    unfold sumNat
    omega
  | succ n ih =>
    unfold sumNat
    have hterm := smooth_gap_nonneg w (g n) (r2 n)
    have hb :
        (fun i => (w * w) * (g i * g i) * ((r2 i) : Int)) n =
          (w * w) * (g n * g n) * ((r2 n) : Int) := rfl
    rw [hb]
    exact Int.add_nonneg ih hterm

theorem negative_weight_sum_factors (n : Nat) (w : Int) (g : Nat → Int) :
    sumNat n (fun i => -(w * w) * (g i * g i)) =
      -(w * w) * sumNat n (fun i => g i * g i) := by
  induction n with
  | zero =>
    unfold sumNat
    omega
  | succ n ih =>
    unfold sumNat
    rw [ih]
    exact (Int.mul_add (-(w * w)) (sumNat n (fun i => g i * g i)) (g n * g n)).symm

theorem singular_strictly_below_smooth (w : Int) (hw : w ≠ 0) (k : Nat) :
    singularShell w k * ((((k + 1) * (k + 1) + 1 : Nat) : Int)) < singularShell w k := by
  have hS : singularShell w k < 0 := singular_shell_negative w hw k
  have hDnat : 1 < (k + 1) * (k + 1) + 1 :=
    Nat.lt_succ_of_le (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)))
  have hD : (1 : Int) < ↑((k + 1) * (k + 1) + 1) := Int.ofNat_lt.mpr hDnat
  have hmul := Int.mul_lt_mul_of_neg_right hD hS
  simpa [Int.mul_comm, Int.one_mul] using hmul

theorem beat_ratio_fourth_lower :
    19 * 19 * 19 * 19 < 32 * (8 * 8 * 8 * 8) := by decide

theorem beat_ratio_fourth_upper :
    32 * (5 * 5 * 5 * 5) < 12 * 12 * 12 * 12 := by decide

theorem fourth_root_bound_gap :
    RatPair.equiv (RatPair.add ⟨-19, 7⟩ ⟨12, 4⟩) ⟨1, 39⟩ := by decide

theorem modSqg_scalar_square_power :
    RatPair.equiv (RatPair.mul ⟨-2, 0⟩ ⟨-1, 3⟩) ⟨1, 1⟩ := by decide

theorem modSqg_gradient_exponent :
    RatPair.equiv (RatPair.add ⟨-1, 4⟩ ⟨4, 4⟩) ⟨3, 4⟩ := by decide
