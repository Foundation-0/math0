namespace UlasStern18

structure RatQ where
  num : Int
  den : Nat
  denPos : 0 < den

namespace RatQ

def eqv (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def lt (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

def le (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

instance decEqv (a b : RatQ) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den))

instance decLt (a b : RatQ) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den))

instance decLe (a b : RatQ) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den))

def ofInt (n : Int) : RatQ := ⟨n, 1, by omega⟩

def zero : RatQ := ofInt 0

def one : RatQ := ofInt 1

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.denPos⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den,
    Nat.mul_pos a.denPos b.denPos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

def pow (a : RatQ) (n : Nat) : RatQ :=
  ⟨a.num ^ n, a.den ^ n, Nat.pow_pos a.denPos⟩

theorem eqv_refl (a : RatQ) : eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm


theorem ofNat_mul (n m : Nat) : Int.ofNat (n * m) = Int.ofNat n * Int.ofNat m :=
  Int.natCast_mul n m

theorem ofNat_pow (n m : Nat) : Int.ofNat (n ^ m) = Int.ofNat n ^ m :=
  Int.natCast_pow n m

theorem den_pos_int (a : RatQ) : 0 < Int.ofNat a.den :=
  Int.natCast_pos.mpr a.denPos

theorem den_ne_zero_int (a : RatQ) : Int.ofNat a.den ≠ 0 :=
  Int.ofNat_ne_zero.mpr (Nat.pos_iff_ne_zero.mp a.denPos)

theorem cross_trans {a b c A B C : Int} (hB : B ≠ 0)
    (h1 : a * B = b * A) (h2 : b * C = c * B) : a * C = c * A := by
  apply Int.eq_of_mul_eq_mul_right hB
  calc (a * C) * B = (a * B) * C := by ac_rfl
    _ = (b * A) * C := by rw [h1]
    _ = (b * C) * A := by ac_rfl
    _ = (c * B) * A := by rw [h2]
    _ = (c * A) * B := by ac_rfl

theorem eqv_trans {a b c : RatQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c :=
  cross_trans (den_ne_zero_int b) hab hbc

theorem neg_congr_int {A X AD XD : Int} (h : A * XD = X * AD) :
    (-A) * XD = (-X) * AD := by
  simpa only [Int.neg_mul] using congrArg Neg.neg h

theorem neg_congr {a b : RatQ} (h : eqv a b) : eqv (neg a) (neg b) :=
  neg_congr_int h

theorem add_congr_left_int {A X B AD XD BD : Int}
    (h : A * XD = X * AD) :
    (A * BD + B * AD) * (XD * BD) = (X * BD + B * XD) * (AD * BD) := by
  have hs : (A * XD) * (BD * BD) = (X * AD) * (BD * BD) := by rw [h]
  calc (A * BD + B * AD) * (XD * BD)
      = (A * XD) * (BD * BD) + (B * AD) * (XD * BD) := by
        simp only [Int.add_mul]
        ac_rfl
    _ = (X * AD) * (BD * BD) + (B * AD) * (XD * BD) := by rw [hs]
    _ = (X * BD) * (AD * BD) + (B * XD) * (AD * BD) := by ac_rfl
    _ = (X * BD + B * XD) * (AD * BD) := by
        simp only [Int.add_mul]

theorem add_congr_left {a x b : RatQ} (h : eqv a x) : eqv (add a b) (add x b) := by
  simp only [eqv, add, ofNat_mul]
  exact add_congr_left_int h

theorem add_comm (a b : RatQ) : eqv (add a b) (add b a) := by
  simp only [eqv, add, ofNat_mul, Int.add_mul]
  ac_rfl

theorem add_congr_right {a b x : RatQ} (h : eqv b x) : eqv (add a b) (add a x) := by
  exact eqv_trans (add_comm a b)
    (eqv_trans (add_congr_left h) (add_comm x a))

theorem add_congr {a x b y : RatQ} (ha : eqv a x) (hb : eqv b y) :
    eqv (add a b) (add x y) :=
  eqv_trans (add_congr_left ha) (add_congr_right hb)

theorem mul_congr_left_int {A X B AD XD BD : Int}
    (h : A * XD = X * AD) :
    (A * B) * (XD * BD) = (X * B) * (AD * BD) := by
  have hs : (A * XD) * (B * BD) = (X * AD) * (B * BD) := by rw [h]
  calc (A * B) * (XD * BD) = (A * XD) * (B * BD) := by ac_rfl
    _ = (X * AD) * (B * BD) := by rw [hs]
    _ = (X * B) * (AD * BD) := by ac_rfl

theorem mul_congr_left {a x b : RatQ} (h : eqv a x) : eqv (mul a b) (mul x b) := by
  simp only [eqv, mul, ofNat_mul]
  exact mul_congr_left_int h

theorem mul_comm (a b : RatQ) : eqv (mul a b) (mul b a) := by
  simp only [eqv, mul, ofNat_mul]
  ac_rfl

theorem mul_congr_right {a b x : RatQ} (h : eqv b x) : eqv (mul a b) (mul a x) := by
  exact eqv_trans (mul_comm a b)
    (eqv_trans (mul_congr_left h) (mul_comm x a))

theorem mul_congr {a x b y : RatQ} (ha : eqv a x) (hb : eqv b y) :
    eqv (mul a b) (mul x y) :=
  eqv_trans (mul_congr_left ha) (mul_congr_right hb)

theorem add_assoc (a b c : RatQ) : eqv (add (add a b) c) (add a (add b c)) := by
  simp only [eqv, add, ofNat_mul, Int.add_mul]
  ac_rfl

theorem zero_add (a : RatQ) : eqv (add zero a) a := by
  simp only [eqv, add, zero, ofInt, ofNat_mul, Int.add_mul]
  ac_rfl

theorem add_zero (a : RatQ) : eqv (add a zero) a := by
  simp only [eqv, add, zero, ofInt, ofNat_mul, Int.add_mul]
  ac_rfl

theorem add_neg (a : RatQ) : eqv (add a (neg a)) zero := by
  simp only [eqv, add, neg, zero, ofInt, ofNat_mul, Int.add_mul, Int.neg_mul]
  omega

theorem neg_add (a : RatQ) : eqv (add (neg a) a) zero :=
  eqv_trans (add_comm (neg a) a) (add_neg a)

theorem mul_assoc (a b c : RatQ) : eqv (mul (mul a b) c) (mul a (mul b c)) := by
  simp only [eqv, mul, ofNat_mul]
  ac_rfl

theorem one_mul (a : RatQ) : eqv (mul one a) a := by
  simp only [eqv, mul, one, ofInt, ofNat_mul]
  ac_rfl

theorem mul_one (a : RatQ) : eqv (mul a one) a := by
  simp only [eqv, mul, one, ofInt, ofNat_mul]
  ac_rfl

theorem mul_add (a b c : RatQ) : eqv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  simp only [eqv, mul, add, ofNat_mul, Int.add_mul, Int.mul_add]
  ac_rfl

theorem add_mul (a b c : RatQ) : eqv (mul (add a b) c) (add (mul a c) (mul b c)) := by
  simp only [eqv, mul, add, ofNat_mul, Int.add_mul]
  ac_rfl

theorem lt_congr_left_int {A X B AD XD BD : Int} (hXD : 0 < XD) (hAD : 0 < AD)
    (heq : A * XD = X * AD) (hlt : A * BD < B * AD) : X * BD < B * XD := by
  have hmul : (A * BD) * XD < (B * AD) * XD := Int.mul_lt_mul_of_pos_right hlt hXD
  have hm1 : (A * BD) * XD = (X * BD) * AD := by
    calc (A * BD) * XD = (A * XD) * BD := by ac_rfl
      _ = (X * AD) * BD := by rw [heq]
      _ = (X * BD) * AD := by ac_rfl
  have hm2 : (B * AD) * XD = (B * XD) * AD := by ac_rfl
  have h2 : (X * BD) * AD < (B * XD) * AD := by
    simpa only [hm1, hm2] using hmul
  exact Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hAD)

theorem lt_congr_left {a x b : RatQ} (h : eqv a x) :
    lt a b → lt x b := by
  intro hlt
  exact lt_congr_left_int (den_pos_int x) (den_pos_int a) h hlt

theorem lt_congr_right_int {A B X AD BD XD : Int} (hXD : 0 < XD) (hBD : 0 < BD)
    (heq : B * XD = X * BD) (hlt : A * BD < B * AD) : A * XD < X * AD := by
  have hmul : (A * BD) * XD < (B * AD) * XD := Int.mul_lt_mul_of_pos_right hlt hXD
  have hm1 : (A * BD) * XD = (A * XD) * BD := by ac_rfl
  have hm2 : (B * AD) * XD = (X * AD) * BD := by
    calc (B * AD) * XD = (B * XD) * AD := by ac_rfl
      _ = (X * BD) * AD := by rw [heq]
      _ = (X * AD) * BD := by ac_rfl
  have h2 : (A * XD) * BD < (X * AD) * BD := by
    simpa only [hm1, hm2] using hmul
  exact Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hBD)

theorem lt_congr_right {a b x : RatQ} (h : eqv b x) :
    lt a b → lt a x := by
  intro hlt
  exact lt_congr_right_int (den_pos_int x) (den_pos_int b) h hlt


theorem zero_mul (a : RatQ) : eqv (mul zero a) zero := by
  simp only [eqv, mul, zero, ofInt, ofNat_mul]
  omega

theorem mul_zero (a : RatQ) : eqv (mul a zero) zero := by
  simp only [eqv, mul, zero, ofInt, ofNat_mul]
  omega

theorem pow_zero (t : RatQ) : eqv (pow t 0) one := by
  simp only [eqv, pow, one, ofInt, Int.pow_zero, Nat.pow_zero]

theorem pow_add (t : RatQ) (m n : Nat) :
    eqv (pow t (m + n)) (mul (pow t m) (pow t n)) := by
  simp only [eqv, pow, mul, Int.pow_add, Nat.pow_add, ofNat_mul]

theorem pow_succ (t : RatQ) (n : Nat) :
    eqv (pow t (n + 1)) (mul (pow t n) t) := by
  simp only [eqv, pow, mul, Int.pow_succ, Nat.pow_succ, ofNat_mul]

theorem combine_linear (u v g x : RatQ) :
    eqv (add (mul u g) (add (mul v g) x)) (add (mul (add u v) g) x) := by
  simp only [eqv, add, mul, ofNat_mul, Int.add_mul]
  ac_rfl

theorem combine_ones (u v g x : RatQ) :
    eqv (add (add g (mul u x)) (mul v x)) (add g (mul (add v u) x)) := by
  simp only [eqv, add, mul, ofNat_mul, Int.add_mul]
  ac_rfl

theorem mul_pow_succ_left (t g : RatQ) (r : Nat) :
    eqv (mul t (mul (pow t r) g)) (mul (pow t (r + 1)) g) := by
  simp only [eqv, mul, pow, ofNat_mul, Int.pow_succ, Nat.pow_succ]
  ac_rfl

end RatQ

def tA : RatQ := ⟨-4, 5, by omega⟩

def tB : RatQ := ⟨-2, 3, by omega⟩

def sternB (n : Nat) (t : RatQ) : RatQ :=
  if n = 0 then RatQ.zero else if n = 1 then RatQ.one else
  if n % 2 = 0 then t.mul (sternB (n / 2) t) else (sternB (n / 2) t).add (sternB (n / 2 + 1) t)
termination_by n
decreasing_by all_goals omega

theorem sternB_zero (t : RatQ) : RatQ.eqv (sternB 0 t) RatQ.zero := by
  rw [sternB]
  simp only [ite_true]
  exact RatQ.eqv_refl RatQ.zero

theorem sternB_one (t : RatQ) : RatQ.eqv (sternB 1 t) RatQ.one := by
  rw [sternB]
  simp only [ite_true]
  exact RatQ.eqv_refl RatQ.one

theorem sternB_even (m : Nat) (t : RatQ) :
    RatQ.eqv (sternB (2 * m) t) (t.mul (sternB m t)) := by
  cases m with
  | zero =>
      simp [sternB, RatQ.eqv, RatQ.mul, RatQ.zero, RatQ.ofInt]
  | succ m =>
      rw [sternB]
      have h0 : 2 * (m + 1) ≠ 0 := by omega
      have h1 : 2 * (m + 1) ≠ 1 := by omega
      have hmod : 2 * (m + 1) % 2 = 0 := by omega
      have hdiv : 2 * (m + 1) / 2 = m + 1 := by omega
      simp only [h0, h1, hmod, hdiv, ite_false, ite_true]
      exact RatQ.eqv_refl _

theorem sternB_odd (m : Nat) (t : RatQ) :
    RatQ.eqv (sternB (2 * m + 1) t) ((sternB m t).add (sternB (m + 1) t)) := by
  cases m with
  | zero =>
      simp [sternB, RatQ.eqv, RatQ.add, RatQ.zero, RatQ.one, RatQ.ofInt]
  | succ m =>
      rw [sternB]
      have h0 : 2 * (m + 1) + 1 ≠ 0 := by omega
      have h1 : 2 * (m + 1) + 1 ≠ 1 := by omega
      have hmod : (2 * (m + 1) + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
      simp only [h0, h1, hmod, hdiv, ite_false]
      exact RatQ.eqv_refl _

def geomSum (t : RatQ) : Nat → RatQ
  | 0 => RatQ.zero
  | r + 1 => (t.pow r).add (geomSum t r)

structure Vec2 where
  fst : RatQ
  snd : RatQ

namespace Vec2

def eqv (v w : Vec2) : Prop := RatQ.eqv v.fst w.fst ∧ RatQ.eqv v.snd w.snd

theorem eqv_refl (v : Vec2) : eqv v v := ⟨RatQ.eqv_refl _, RatQ.eqv_refl _⟩

theorem eqv_trans {u v w : Vec2} (huv : eqv u v) (hvw : eqv v w) : eqv u w :=
  ⟨RatQ.eqv_trans huv.1 hvw.1, RatQ.eqv_trans huv.2 hvw.2⟩

end Vec2

structure Mat2 where
  a00 : RatQ
  a01 : RatQ
  a10 : RatQ
  a11 : RatQ

namespace Mat2

def eqv (m n : Mat2) : Prop :=
  RatQ.eqv m.a00 n.a00 ∧ RatQ.eqv m.a01 n.a01 ∧
    RatQ.eqv m.a10 n.a10 ∧ RatQ.eqv m.a11 n.a11

def mul (m n : Mat2) : Mat2 :=
  ⟨((m.a00.mul n.a00).add (m.a01.mul n.a10)),
   ((m.a00.mul n.a01).add (m.a01.mul n.a11)),
   ((m.a10.mul n.a00).add (m.a11.mul n.a10)),
   ((m.a10.mul n.a01).add (m.a11.mul n.a11))⟩

def matVec (m : Mat2) (v : Vec2) : Vec2 :=
  ⟨((m.a00.mul v.fst).add (m.a01.mul v.snd)),
   ((m.a10.mul v.fst).add (m.a11.mul v.snd))⟩

end Mat2

def sternVec (n : Nat) (t : RatQ) : Vec2 := ⟨sternB n t, sternB (n + 1) t⟩

def M0 (t : RatQ) : Mat2 := ⟨t, RatQ.zero, RatQ.one, RatQ.one⟩

def M1 (t : RatQ) : Mat2 := ⟨RatQ.one, RatQ.one, RatQ.zero, t⟩

def appendZeros (m r : Nat) : Nat := m * 2 ^ r

def appendOnes (m r : Nat) : Nat := m * 2 ^ r + (2 ^ r - 1)

theorem appendZeros_succ (m r : Nat) :
    appendZeros m (r + 1) = 2 * appendZeros m r := by
  simp only [appendZeros, Nat.pow_succ]
  ac_rfl

theorem appendOnes_succ (m r : Nat) :
    appendOnes m (r + 1) = 2 * appendOnes m r + 1 := by
  simp only [appendOnes, Nat.pow_succ, Nat.mul_add]
  have hm : m * (2 ^ r * 2) = 2 * (m * 2 ^ r) := by ac_rfl
  have hs : 2 ^ r * 2 - 1 = 2 * (2 ^ r - 1) + 1 := by
    have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    omega
  rw [hm, hs]
  ac_rfl

theorem sternVec_even (m : Nat) (t : RatQ) :
    Vec2.eqv (sternVec (2 * m) t)
      ⟨t.mul (sternB m t), (sternB m t).add (sternB (m + 1) t)⟩ := by
  constructor
  · exact sternB_even m t
  · exact sternB_odd m t

theorem sternVec_odd (m : Nat) (t : RatQ) :
    Vec2.eqv (sternVec (2 * m + 1) t)
      ⟨(sternB m t).add (sternB (m + 1) t), t.mul (sternB (m + 1) t)⟩ := by
  constructor
  · exact sternB_odd m t
  · change RatQ.eqv (sternB (2 * m + 1 + 1) t) (t.mul (sternB (m + 1) t))
    have hrewrite : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hrewrite]
    exact sternB_even (m + 1) t


theorem sternVec_appendZeros (m r : Nat) (t : RatQ) :
    Vec2.eqv (sternVec (appendZeros m r) t)
      ⟨(t.pow r).mul (sternB m t),
        ((geomSum t r).mul (sternB m t)).add (sternB (m + 1) t)⟩ := by
  induction r with
  | zero =>
      have hz : appendZeros m 0 = m := by simp [appendZeros]
      rw [hz]
      constructor
      · exact RatQ.eqv_symm (RatQ.eqv_trans
          (RatQ.mul_congr_left (RatQ.pow_zero t)) (RatQ.one_mul (sternB m t)))
      · exact RatQ.eqv_symm (RatQ.eqv_trans
          (RatQ.add_congr_left (RatQ.zero_mul (sternB m t)))
          (RatQ.zero_add (sternB (m + 1) t)))
  | succ r ih =>
      rw [appendZeros_succ]
      constructor
      · exact RatQ.eqv_trans (sternB_even (appendZeros m r) t)
          (RatQ.eqv_trans (RatQ.mul_congr_right ih.1)
            (RatQ.mul_pow_succ_left t (sternB m t) r))
      · exact RatQ.eqv_trans (sternB_odd (appendZeros m r) t)
          (RatQ.eqv_trans (RatQ.add_congr ih.1 ih.2)
            (RatQ.combine_linear (t.pow r) (geomSum t r) (sternB m t) (sternB (m + 1) t)))

theorem sternVec_appendOnes (m r : Nat) (t : RatQ) :
    Vec2.eqv (sternVec (appendOnes m r) t)
      ⟨(sternB m t).add ((geomSum t r).mul (sternB (m + 1) t)),
        (t.pow r).mul (sternB (m + 1) t)⟩ := by
  induction r with
  | zero =>
      have hz : appendOnes m 0 = m := by simp [appendOnes]
      rw [hz]
      constructor
      · exact RatQ.eqv_symm (RatQ.eqv_trans
          (RatQ.add_congr_right (RatQ.zero_mul (sternB (m + 1) t)))
          (RatQ.add_zero (sternB m t)))
      · exact RatQ.eqv_symm (RatQ.eqv_trans
          (RatQ.mul_congr_left (RatQ.pow_zero t)) (RatQ.one_mul (sternB (m + 1) t)))
  | succ r ih =>
      rw [appendOnes_succ]
      constructor
      · exact RatQ.eqv_trans (sternB_odd (appendOnes m r) t)
          (RatQ.eqv_trans (RatQ.add_congr ih.1 ih.2)
            (RatQ.combine_ones (geomSum t r) (t.pow r) (sternB m t) (sternB (m + 1) t)))
      · change RatQ.eqv (sternB (2 * appendOnes m r + 1 + 1) t)
            ((t.pow (r + 1)).mul (sternB (m + 1) t))
        have hrewrite : 2 * appendOnes m r + 1 + 1 = 2 * (appendOnes m r + 1) := by omega
        rw [hrewrite]
        exact RatQ.eqv_trans (sternB_even (appendOnes m r + 1) t)
          (RatQ.eqv_trans (RatQ.mul_congr_right ih.2)
            (RatQ.mul_pow_succ_left t (sternB (m + 1) t) r))

namespace RatQ

theorem sub_congr {a x b y : RatQ} (ha : eqv a x) (hb : eqv b y) :
    eqv (sub a b) (sub x y) :=
  add_congr ha (neg_congr hb)

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_of_eqv {a b : RatQ} (h : eqv a b) : le a b := by
  unfold le
  rw [h]
  exact Int.le_refl _

theorem le_congr_left_int {A X B AD XD BD : Int} (hXD : 0 < XD) (hAD : 0 < AD)
    (heq : A * XD = X * AD) (hle : A * BD ≤ B * AD) : X * BD ≤ B * XD := by
  have hmul : (A * BD) * XD ≤ (B * AD) * XD :=
    Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hXD)
  have hm1 : (A * BD) * XD = (X * BD) * AD := by
    calc (A * BD) * XD = (A * XD) * BD := by ac_rfl
      _ = (X * AD) * BD := by rw [heq]
      _ = (X * BD) * AD := by ac_rfl
  have hm2 : (B * AD) * XD = (B * XD) * AD := by ac_rfl
  have h2 : (X * BD) * AD ≤ (B * XD) * AD := by
    simpa only [hm1, hm2] using hmul
  exact Int.le_of_mul_le_mul_right h2 hAD

theorem le_congr_left {a x b : RatQ} (h : eqv a x) : le a b → le x b :=
  le_congr_left_int (den_pos_int x) (den_pos_int a) h

theorem le_congr_right_int {A B X AD BD XD : Int} (hXD : 0 < XD) (hBD : 0 < BD)
    (heq : B * XD = X * BD) (hle : A * BD ≤ B * AD) : A * XD ≤ X * AD := by
  have hmul : (A * BD) * XD ≤ (B * AD) * XD :=
    Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hXD)
  have hm1 : (A * BD) * XD = (A * XD) * BD := by ac_rfl
  have hm2 : (B * AD) * XD = (X * AD) * BD := by
    calc (B * AD) * XD = (B * XD) * AD := by ac_rfl
      _ = (X * BD) * AD := by rw [heq]
      _ = (X * AD) * BD := by ac_rfl
  have h2 : (A * XD) * BD ≤ (X * AD) * BD := by
    simpa only [hm1, hm2] using hmul
  exact Int.le_of_mul_le_mul_right h2 hBD

theorem le_congr_right {a b x : RatQ} (h : eqv b x) : le a b → le a x :=
  le_congr_right_int (den_pos_int x) (den_pos_int b) h

theorem le_trans_int {A B C AD BD CD : Int} (hBD : 0 < BD) (hCD : 0 < CD) (hAD : 0 < AD)
    (h1 : A * BD ≤ B * AD) (h2 : B * CD ≤ C * BD) : A * CD ≤ C * AD := by
  have m1 : (A * BD) * CD ≤ (B * AD) * CD :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hCD)
  have m2 : (B * CD) * AD ≤ (C * BD) * AD :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hAD)
  have e1 : (B * AD) * CD = (B * CD) * AD := by ac_rfl
  have e2 : (A * BD) * CD = (A * CD) * BD := by ac_rfl
  have e3 : (C * BD) * AD = (C * AD) * BD := by ac_rfl
  have h3 : (A * CD) * BD ≤ (C * AD) * BD := by
    rw [← e2, ← e3]
    exact Int.le_trans m1 (by rw [e1]; exact m2)
  exact Int.le_of_mul_le_mul_right h3 hBD

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c :=
  le_trans_int (den_pos_int b) (den_pos_int c) (den_pos_int a) hab hbc

theorem lt_of_le_of_lt_int {A B C AD BD CD : Int} (hBD : 0 < BD) (hCD : 0 < CD) (hAD : 0 < AD)
    (h1 : A * BD ≤ B * AD) (h2 : B * CD < C * BD) : A * CD < C * AD := by
  have m1 : (A * BD) * CD ≤ (B * AD) * CD :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hCD)
  have m2 : (B * CD) * AD < (C * BD) * AD :=
    Int.mul_lt_mul_of_pos_right h2 hAD
  have e1 : (B * AD) * CD = (B * CD) * AD := by ac_rfl
  have e2 : (A * BD) * CD = (A * CD) * BD := by ac_rfl
  have e3 : (C * BD) * AD = (C * AD) * BD := by ac_rfl
  have h3 : (A * CD) * BD < (C * AD) * BD := by
    rw [← e2, ← e3]
    exact Int.lt_of_le_of_lt m1 (by rw [e1]; exact m2)
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hBD)

theorem lt_of_le_of_lt {a b c : RatQ} (hab : le a b) (hbc : lt b c) : lt a c :=
  lt_of_le_of_lt_int (den_pos_int b) (den_pos_int c) (den_pos_int a) hab hbc

theorem lt_of_lt_of_le_int {A B C AD BD CD : Int} (hBD : 0 < BD) (hCD : 0 < CD) (hAD : 0 < AD)
    (h1 : A * BD < B * AD) (h2 : B * CD ≤ C * BD) : A * CD < C * AD := by
  have m1 : (A * BD) * CD < (B * AD) * CD :=
    Int.mul_lt_mul_of_pos_right h1 hCD
  have m2 : (B * CD) * AD ≤ (C * BD) * AD :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hAD)
  have e1 : (B * AD) * CD = (B * CD) * AD := by ac_rfl
  have e2 : (A * BD) * CD = (A * CD) * BD := by ac_rfl
  have e3 : (C * BD) * AD = (C * AD) * BD := by ac_rfl
  have h3 : (A * CD) * BD < (C * AD) * BD := by
    rw [← e2, ← e3]
    exact Int.lt_of_lt_of_le m1 (by rw [e1]; exact m2)
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hBD)

theorem lt_of_lt_of_le {a b c : RatQ} (hab : lt a b) (hbc : le b c) : lt a c :=
  lt_of_lt_of_le_int (den_pos_int b) (den_pos_int c) (den_pos_int a) hab hbc

theorem add_le_add_int {A B C D AD BD CD DD : Int}
    (hAD : 0 < AD) (hBD : 0 < BD) (hCD : 0 < CD) (hDD : 0 < DD)
    (h1 : A * BD ≤ B * AD) (h2 : C * DD ≤ D * CD) :
    (A * CD + C * AD) * (BD * DD) ≤ (B * DD + D * BD) * (AD * CD) := by
  have p1 : (A * BD) * (CD * DD) ≤ (B * AD) * (CD * DD) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos hCD hDD))
  have p2 : (C * DD) * (AD * BD) ≤ (D * CD) * (AD * BD) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos hAD hBD))
  have sum_le := Int.add_le_add p1 p2
  have hl : (A * CD + C * AD) * (BD * DD) = (A * BD) * (CD * DD) + (C * DD) * (AD * BD) := by
    simp only [Int.add_mul]
    ac_rfl
  have hr : (B * DD + D * BD) * (AD * CD) = (B * AD) * (CD * DD) + (D * CD) * (AD * BD) := by
    simp only [Int.add_mul]
    ac_rfl
  rw [hl, hr]
  exact sum_le

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  simp only [le, add, ofNat_mul]
  exact add_le_add_int (den_pos_int a) (den_pos_int b) (den_pos_int c) (den_pos_int d) hab hcd

theorem mul_le_mul_of_nonneg_left {c a b : RatQ} (hc : 0 ≤ c.num) (hab : le a b) :
    le (mul c a) (mul c b) := by
  simp only [le, mul, ofNat_mul]
  have h1 : (a.num * Int.ofNat b.den) * (c.num * Int.ofNat c.den) ≤
      (b.num * Int.ofNat a.den) * (c.num * Int.ofNat c.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc (Int.le_of_lt (den_pos_int c)))
  have hl : (c.num * a.num) * (Int.ofNat c.den * Int.ofNat b.den) =
      (a.num * Int.ofNat b.den) * (c.num * Int.ofNat c.den) := by ac_rfl
  have hr : (c.num * b.num) * (Int.ofNat c.den * Int.ofNat a.den) =
      (b.num * Int.ofNat a.den) * (c.num * Int.ofNat c.den) := by ac_rfl
  rw [hl, hr]
  exact h1

theorem sub_eq_add_neg (a b : RatQ) : sub a b = add a (neg b) := rfl

theorem mul_neg_right (a b : RatQ) : eqv (mul a (neg b)) (neg (mul a b)) := by
  simp only [eqv, mul, neg, ofNat_mul, Int.mul_neg, Int.neg_mul]

theorem mul_sub (a b c : RatQ) : eqv (mul a (sub b c)) (sub (mul a b) (mul a c)) := by
  exact eqv_trans (mul_add a b (neg c)) (add_congr_right (mul_neg_right a c))

theorem sub_mul (a b c : RatQ) : eqv (mul (sub a b) c) (sub (mul a c) (mul b c)) := by
  exact eqv_trans (mul_comm (sub a b) c)
    (eqv_trans (mul_sub c a b) (sub_congr (mul_comm c a) (mul_comm c b)))

theorem add_sub_sub_cancel (a b c : RatQ) :
    eqv (add (sub a b) (sub c a)) (sub c b) := by
  have h1 : eqv (add (add a (neg b)) (add c (neg a)))
      (add (add c (add a (neg a))) (neg b)) := by
    simp only [eqv, add, neg, ofNat_mul, Int.add_mul, Int.neg_mul]
    ac_rfl
  have h2 : eqv (add (add c (add a (neg a))) (neg b))
      (add (add c zero) (neg b)) :=
    add_congr_left (add_congr_right (add_neg a))
  have h3 : eqv (add (add c zero) (neg b)) (add c (neg b)) :=
    add_congr_left (add_zero c)
  exact eqv_trans h1 (eqv_trans h2 h3)

theorem neg_le_neg {a b : RatQ} (h : le a b) : le (neg b) (neg a) := by
  unfold le at h ⊢
  simp only [neg, Int.neg_mul]
  omega

theorem pow_two_mul (t : RatQ) (r : Nat) :
    eqv (pow t (2 * r)) (mul (pow t r) (pow t r)) := by
  have hr : 2 * r = r + r := by omega
  rw [hr]
  exact pow_add t r r

theorem mul_nonneg_of_nonneg {a b : RatQ} (ha : 0 ≤ a.num) (hb : 0 ≤ b.num) :
    le zero (mul a b) := by
  have h1 : Int.ofNat 1 = 1 := rfl
  simp only [le, zero, ofInt, mul, Int.zero_mul, h1, Int.mul_one]
  exact Int.mul_nonneg ha hb

end RatQ

theorem tA_lt_tB : RatQ.lt tA tB := by decide

def M0Pow (t : RatQ) (r : Nat) : Mat2 := ⟨t.pow r, RatQ.zero, geomSum t r, RatQ.one⟩

def M1Pow (t : RatQ) (r : Nat) : Mat2 := ⟨RatQ.one, geomSum t r, RatQ.zero, t.pow r⟩

theorem sternVec_appendZeros_matVec (m r : Nat) (t : RatQ) :
    Vec2.eqv (sternVec (appendZeros m r) t) (Mat2.matVec (M0Pow t r) (sternVec m t)) := by
  have h := sternVec_appendZeros m r t
  constructor
  · exact RatQ.eqv_trans h.1
      (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_congr_right (RatQ.zero_mul _)) (RatQ.add_zero _)))
  · exact RatQ.eqv_trans h.2
      (RatQ.eqv_symm (RatQ.add_congr_right (RatQ.one_mul _)))

theorem sternVec_appendOnes_matVec (m r : Nat) (t : RatQ) :
    Vec2.eqv (sternVec (appendOnes m r) t) (Mat2.matVec (M1Pow t r) (sternVec m t)) := by
  have h := sternVec_appendOnes m r t
  constructor
  · exact RatQ.eqv_trans h.1
      (RatQ.eqv_symm (RatQ.add_congr_left (RatQ.one_mul _)))
  · exact RatQ.eqv_trans h.2
      (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_congr_left (RatQ.zero_mul _)) (RatQ.zero_add _)))

theorem geomSum_mul_one_sub (t : RatQ) (r : Nat) :
    RatQ.eqv ((RatQ.one.sub t).mul (geomSum t r)) (RatQ.one.sub (t.pow r)) := by
  induction r with
  | zero =>
      have hL : RatQ.eqv ((RatQ.one.sub t).mul RatQ.zero) RatQ.zero := RatQ.mul_zero _
      have hR : RatQ.eqv (RatQ.one.sub (t.pow 0)) RatQ.zero :=
        RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl _) (RatQ.pow_zero t)) (RatQ.add_neg RatQ.one)
      exact RatQ.eqv_trans hL (RatQ.eqv_symm hR)
  | succ r ih =>
      simp only [geomSum]
      have h1 : RatQ.eqv ((RatQ.one.sub t).mul ((t.pow r).add (geomSum t r)))
          (((RatQ.one.sub t).mul (t.pow r)).add ((RatQ.one.sub t).mul (geomSum t r))) :=
        RatQ.mul_add _ _ _
      have h2 : RatQ.eqv ((RatQ.one.sub t).mul (t.pow r)) ((t.pow r).sub (t.pow (r + 1))) :=
        RatQ.eqv_trans (RatQ.sub_mul RatQ.one t (t.pow r))
          (RatQ.sub_congr (RatQ.one_mul _)
            (RatQ.eqv_trans (RatQ.mul_comm t (t.pow r)) (RatQ.eqv_symm (RatQ.pow_succ t r))))
      exact RatQ.eqv_trans h1
        (RatQ.eqv_trans (RatQ.add_congr h2 ih)
          (RatQ.add_sub_sub_cancel (t.pow r) (t.pow (r + 1)) RatQ.one))

theorem geomSum_eqv_inv (t inv : RatQ) (hinv : RatQ.eqv (inv.mul (RatQ.one.sub t)) RatQ.one)
    (r : Nat) : RatQ.eqv (geomSum t r) (inv.mul (RatQ.one.sub (t.pow r))) := by
  have h1 : RatQ.eqv (geomSum t r) (RatQ.one.mul (geomSum t r)) :=
    RatQ.eqv_symm (RatQ.one_mul _)
  have h2 : RatQ.eqv (RatQ.one.mul (geomSum t r)) ((inv.mul (RatQ.one.sub t)).mul (geomSum t r)) :=
    RatQ.mul_congr_left (RatQ.eqv_symm hinv)
  have h3 : RatQ.eqv ((inv.mul (RatQ.one.sub t)).mul (geomSum t r))
      (inv.mul ((RatQ.one.sub t).mul (geomSum t r))) :=
    RatQ.mul_assoc _ _ _
  have h4 : RatQ.eqv (inv.mul ((RatQ.one.sub t).mul (geomSum t r)))
      (inv.mul (RatQ.one.sub (t.pow r))) :=
    RatQ.mul_congr_right (geomSum_mul_one_sub t r)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 h4))

def ulasIdx (k n : Nat) : Nat :=
  2 ^ (2 * n + k) - 3 * 2 ^ (n + k - 1) + 2 ^ k - 3

def ulasRunIdx (k n : Nat) : Nat :=
  appendOnes
    (appendZeros
      (appendOnes
        (appendZeros
          (appendOnes
            (appendZeros (appendOnes 0 (n - 1)) 1)
            1)
          (n - 1))
        (k - 2))
      1)
    1

theorem ulasIdx_eq_ulasRunIdx (k n : Nat) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ulasIdx k n = ulasRunIdx k n := by
  have hkEq : k = (k - 2) + 2 := by omega
  have hnEq : n = (n - 2) + 2 := by omega
  generalize hs : k - 2 = s
  generalize hr : n - 2 = r
  rw [hs] at hkEq
  rw [hr] at hnEq
  subst hkEq hnEq
  simp only [ulasIdx, ulasRunIdx, appendOnes, appendZeros]
  have hsubk : s + 2 - 2 = s := by omega
  have hsubn : r + 2 - 1 = r + 1 := by omega
  have he1 : 2 * (r + 2) + (s + 2) = (r + 1) + (r + 1) + s + 4 := by omega
  have he2 : r + 2 + (s + 2) - 1 = (r + 1) + s + 2 := by omega
  rw [hsubk, hsubn, he1, he2]
  have hpr : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by omega)
  have hpr2 : 2 ≤ 2 ^ (r + 1) := by
    rw [Nat.pow_succ]
    have h0 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    omega
  have hps : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
  have hpA : 2 ^ ((r + 1) + (r + 1) + s + 4) =
      2 ^ (r + 1) * 2 ^ (r + 1) * 2 ^ s * 16 := by
    simp only [Nat.pow_add]
  have hpB : 2 ^ ((r + 1) + s + 2) = 2 ^ (r + 1) * 2 ^ s * 4 := by
    simp only [Nat.pow_add]
  have hpC : 2 ^ (s + 2) = 2 ^ s * 4 := by
    simp only [Nat.pow_add]
  rw [hpA, hpB, hpC]
  generalize 2 ^ (r + 1) = A at hpr hpr2 ⊢
  generalize 2 ^ s = S at hps ⊢
  have hstep1 : 0 * A + (A - 1) = A - 1 := by omega
  have hstep2 : (A - 1) * 2 ^ 1 = 2 * A - 2 := by omega
  have hstep3 : (2 * A - 2) * 2 ^ 1 + (2 ^ 1 - 1) = 4 * A - 3 := by omega
  have hstep4 : (4 * A - 3) * A = 4 * (A * A) - 3 * A := by
    rw [Nat.sub_mul]
    have hm : 4 * A * A = 4 * (A * A) := by ac_rfl
    rw [hm]
  have hge4 : 3 * A ≤ 4 * (A * A) := by
    have h1 : 3 * A ≤ 4 * A := by omega
    have h2 : 4 * A ≤ 4 * (A * A) := by
      have : A ≤ A * A := Nat.le_mul_of_pos_right A (by omega)
      omega
    exact Nat.le_trans h1 h2
  have hstep5 : (4 * (A * A) - 3 * A) * S = 4 * (A * A * S) - 3 * (A * S) := by
    rw [Nat.sub_mul]
    have m1 : 4 * (A * A) * S = 4 * (A * A * S) := by ac_rfl
    have m2 : 3 * A * S = 3 * (A * S) := by ac_rfl
    rw [m1, m2]
  have hge5 : 3 * (A * S) ≤ 4 * (A * A * S) := by
    have h1 : 3 * A * S ≤ 4 * (A * A) * S := Nat.mul_le_mul_right S hge4
    have m1 : 4 * (A * A) * S = 4 * (A * A * S) := by ac_rfl
    have m2 : 3 * A * S = 3 * (A * S) := by ac_rfl
    omega
  rw [hstep1, hstep2, hstep3, hstep4, hstep5]
  have hp1 : (2 : Nat) ^ 1 = 2 := rfl
  rw [hp1]
  have mL : A * A * S * 16 = 16 * (A * A * S) := by ac_rfl
  have mM : 3 * (A * S * 4) = 12 * (A * S) := by ac_rfl
  rw [mL, mM]
  omega

def eval7 (t tr tk gr gk : RatQ) : RatQ :=
  let v1_0 := gr
  let v1_1 := tr
  let v2_0 := t.mul v1_0
  let v2_1 := v1_0.add v1_1
  let v3_0 := v2_0.add v2_1
  let v3_1 := t.mul v2_1
  let v4_0 := tr.mul v3_0
  let v4_1 := (gr.mul v3_0).add v3_1
  let v5_0 := v4_0.add (gk.mul v4_1)
  let v5_1 := tk.mul v4_1
  let v6_0 := t.mul v5_0
  let v6_1 := v5_0.add v5_1
  v6_0.add v6_1

theorem sternB_ulasRunIdx_eqv (k n : Nat) (t : RatQ) :
    RatQ.eqv (sternB (ulasRunIdx k n) t)
      (eval7 t (t.pow (n - 1)) (t.pow (k - 2)) (geomSum t (n - 1)) (geomSum t (k - 2))) := by
  let s1 := appendOnes 0 (n - 1)
  let s2 := appendZeros s1 1
  let s3 := appendOnes s2 1
  let s4 := appendZeros s3 (n - 1)
  let s5 := appendOnes s4 (k - 2)
  let s6 := appendZeros s5 1
  let s7 := appendOnes s6 1
  let tr := t.pow (n - 1)
  let tk := t.pow (k - 2)
  let gr := geomSum t (n - 1)
  let gk := geomSum t (k - 2)
  have hv1 : Vec2.eqv (sternVec s1 t) ⟨gr, tr⟩ := by
    have h := sternVec_appendOnes 0 (n - 1) t
    constructor
    · exact RatQ.eqv_trans h.1
        (RatQ.eqv_trans (RatQ.add_congr (sternB_zero t) (RatQ.mul_congr_right (sternB_one t)))
          (RatQ.eqv_trans (RatQ.zero_add _) (RatQ.mul_one _)))
    · exact RatQ.eqv_trans h.2
        (RatQ.eqv_trans (RatQ.mul_congr_right (sternB_one t)) (RatQ.mul_one _))
  have hs2 : s2 = 2 * s1 := by simp [s2, appendZeros]; omega
  have hv2 : Vec2.eqv (sternVec s2 t) ⟨t.mul gr, gr.add tr⟩ := by
    rw [hs2]
    have h := sternVec_even s1 t
    constructor
    · exact RatQ.eqv_trans h.1 (RatQ.mul_congr_right hv1.1)
    · exact RatQ.eqv_trans h.2 (RatQ.add_congr hv1.1 hv1.2)
  have hs3 : s3 = 2 * s2 + 1 := by simp [s3, appendOnes]; omega
  have hv3 : Vec2.eqv (sternVec s3 t) ⟨(t.mul gr).add (gr.add tr), t.mul (gr.add tr)⟩ := by
    rw [hs3]
    have h := sternVec_odd s2 t
    constructor
    · exact RatQ.eqv_trans h.1 (RatQ.add_congr hv2.1 hv2.2)
    · exact RatQ.eqv_trans h.2 (RatQ.mul_congr_right hv2.2)
  let v3_0 := (t.mul gr).add (gr.add tr)
  let v3_1 := t.mul (gr.add tr)
  have hv4 : Vec2.eqv (sternVec s4 t) ⟨tr.mul v3_0, (gr.mul v3_0).add v3_1⟩ := by
    have h := sternVec_appendZeros s3 (n - 1) t
    constructor
    · exact RatQ.eqv_trans h.1 (RatQ.mul_congr_right hv3.1)
    · exact RatQ.eqv_trans h.2 (RatQ.add_congr (RatQ.mul_congr_right hv3.1) hv3.2)
  let v4_0 := tr.mul v3_0
  let v4_1 := (gr.mul v3_0).add v3_1
  have hv5 : Vec2.eqv (sternVec s5 t) ⟨v4_0.add (gk.mul v4_1), tk.mul v4_1⟩ := by
    have h := sternVec_appendOnes s4 (k - 2) t
    constructor
    · exact RatQ.eqv_trans h.1 (RatQ.add_congr hv4.1 (RatQ.mul_congr_right hv4.2))
    · exact RatQ.eqv_trans h.2 (RatQ.mul_congr_right hv4.2)
  let v5_0 := v4_0.add (gk.mul v4_1)
  let v5_1 := tk.mul v4_1
  have hs6 : s6 = 2 * s5 := by simp [s6, appendZeros]; omega
  have hv6 : Vec2.eqv (sternVec s6 t) ⟨t.mul v5_0, v5_0.add v5_1⟩ := by
    rw [hs6]
    have h := sternVec_even s5 t
    constructor
    · exact RatQ.eqv_trans h.1 (RatQ.mul_congr_right hv5.1)
    · exact RatQ.eqv_trans h.2 (RatQ.add_congr hv5.1 hv5.2)
  have hs7 : s7 = 2 * s6 + 1 := by simp [s7, appendOnes]; omega
  have hv7 : Vec2.eqv (sternVec s7 t)
      ⟨(t.mul v5_0).add (v5_0.add v5_1), t.mul (v5_0.add v5_1)⟩ := by
    rw [hs7]
    have h := sternVec_odd s6 t
    constructor
    · exact RatQ.eqv_trans h.1 (RatQ.add_congr hv6.1 hv6.2)
    · exact RatQ.eqv_trans h.2 (RatQ.mul_congr_right hv6.2)
  exact hv7.1

theorem sternB_ulasIdx_closed (k n : Nat) (hk : 2 ≤ k) (hn : 2 ≤ n) (t : RatQ) :
    RatQ.eqv (sternB (ulasIdx k n) t)
      (eval7 t (t.pow (n - 1)) (t.pow (k - 2)) (geomSum t (n - 1)) (geomSum t (k - 2))) := by
  rw [ulasIdx_eq_ulasRunIdx k n hk hn]
  exact sternB_ulasRunIdx_eqv k n t

theorem eval7_congr {t tr tk1 tk2 gr1 gr2 gk1 gk2 : RatQ}
    (htk : RatQ.eqv tk1 tk2) (hgr : RatQ.eqv gr1 gr2) (hgk : RatQ.eqv gk1 gk2) :
    RatQ.eqv (eval7 t tr tk1 gr1 gk1) (eval7 t tr tk2 gr2 gk2) := by
  unfold eval7
  dsimp only
  have hv2_0 : RatQ.eqv (t.mul gr1) (t.mul gr2) := RatQ.mul_congr_right hgr
  have hv2_1 : RatQ.eqv (gr1.add tr) (gr2.add tr) := RatQ.add_congr_left hgr
  have hv3_0 : RatQ.eqv ((t.mul gr1).add (gr1.add tr)) ((t.mul gr2).add (gr2.add tr)) :=
    RatQ.add_congr hv2_0 hv2_1
  have hv3_1 : RatQ.eqv (t.mul (gr1.add tr)) (t.mul (gr2.add tr)) := RatQ.mul_congr_right hv2_1
  have hv4_0 : RatQ.eqv (tr.mul ((t.mul gr1).add (gr1.add tr)))
      (tr.mul ((t.mul gr2).add (gr2.add tr))) := RatQ.mul_congr_right hv3_0
  have hv4_1 : RatQ.eqv ((gr1.mul ((t.mul gr1).add (gr1.add tr))).add (t.mul (gr1.add tr)))
      ((gr2.mul ((t.mul gr2).add (gr2.add tr))).add (t.mul (gr2.add tr))) :=
    RatQ.add_congr (RatQ.mul_congr hgr hv3_0) hv3_1
  have hv5_0 := RatQ.add_congr hv4_0 (RatQ.mul_congr hgk hv4_1)
  have hv5_1 := RatQ.mul_congr htk hv4_1
  have hv6_0 := RatQ.mul_congr_right (a := t) hv5_0
  have hv6_1 := RatQ.add_congr hv5_0 hv5_1
  exact RatQ.add_congr hv6_0 hv6_1

structure Poly2 where
  a0 : RatQ
  a1 : RatQ
  a2 : RatQ

def Poly2.eval (p : Poly2) (x : RatQ) : RatQ :=
  (p.a0.add (p.a1.mul x)).add (p.a2.mul (x.mul x))

def Poly2.add (p q : Poly2) : Poly2 :=
  ⟨p.a0.add q.a0, p.a1.add q.a1, p.a2.add q.a2⟩

def Poly2.scale (c : RatQ) (p : Poly2) : Poly2 :=
  ⟨c.mul p.a0, c.mul p.a1, c.mul p.a2⟩

theorem Poly2.eval_congr {p q : Poly2} (h0 : RatQ.eqv p.a0 q.a0)
    (h1 : RatQ.eqv p.a1 q.a1) (h2 : RatQ.eqv p.a2 q.a2) (x : RatQ) :
    RatQ.eqv (p.eval x) (q.eval x) :=
  RatQ.add_congr (RatQ.add_congr h0 (RatQ.mul_congr_left h1)) (RatQ.mul_congr_left h2)

theorem Poly2.eval_add (p q : Poly2) (x : RatQ) :
    RatQ.eqv ((p.eval x).add (q.eval x)) ((p.add q).eval x) := by
  unfold Poly2.eval Poly2.add
  dsimp only
  have h1 : RatQ.eqv (((p.a0.add (p.a1.mul x)).add (p.a2.mul (x.mul x))).add
      ((q.a0.add (q.a1.mul x)).add (q.a2.mul (x.mul x))))
      (((p.a0.add q.a0).add ((p.a1.mul x).add (q.a1.mul x))).add
      ((p.a2.mul (x.mul x)).add (q.a2.mul (x.mul x)))) := by
    simp only [RatQ.eqv, RatQ.add, RatQ.ofNat_mul, Int.add_mul]
    ac_rfl
  exact RatQ.eqv_trans h1
    (RatQ.add_congr
      (RatQ.add_congr_right (RatQ.eqv_symm (RatQ.add_mul p.a1 q.a1 x)))
      (RatQ.eqv_symm (RatQ.add_mul p.a2 q.a2 (x.mul x))))

theorem Poly2.eval_scale (c : RatQ) (p : Poly2) (x : RatQ) :
    RatQ.eqv (c.mul (p.eval x)) ((p.scale c).eval x) := by
  unfold Poly2.eval Poly2.scale
  dsimp only
  exact RatQ.eqv_trans (RatQ.mul_add c _ _)
    (RatQ.add_congr
      (RatQ.eqv_trans (RatQ.mul_add c _ _)
        (RatQ.add_congr_right (RatQ.eqv_symm (RatQ.mul_assoc c p.a1 x))))
      (RatQ.eqv_symm (RatQ.mul_assoc c p.a2 (x.mul x))))

theorem Poly2.eval_lin_mul_lin (u0 u1 w0 w1 x : RatQ) :
    RatQ.eqv ((u0.add (u1.mul x)).mul (w0.add (w1.mul x)))
      (Poly2.eval ⟨u0.mul w0, (u0.mul w1).add (u1.mul w0), u1.mul w1⟩ x) := by
  unfold Poly2.eval
  dsimp only
  have h1 : RatQ.eqv ((u0.add (u1.mul x)).mul (w0.add (w1.mul x)))
      (((u0.mul w0).add (u0.mul (w1.mul x))).add
       (((u1.mul x).mul w0).add ((u1.mul x).mul (w1.mul x)))) :=
    RatQ.eqv_trans (RatQ.add_mul u0 (u1.mul x) (w0.add (w1.mul x)))
      (RatQ.add_congr (RatQ.mul_add u0 w0 (w1.mul x)) (RatQ.mul_add (u1.mul x) w0 (w1.mul x)))
  have t1 : RatQ.eqv (u0.mul (w1.mul x)) ((u0.mul w1).mul x) :=
    RatQ.eqv_symm (RatQ.mul_assoc u0 w1 x)
  have t2 : RatQ.eqv ((u1.mul x).mul w0) ((u1.mul w0).mul x) := by
    simp only [RatQ.eqv, RatQ.mul, RatQ.ofNat_mul]
    ac_rfl
  have t3 : RatQ.eqv ((u1.mul x).mul (w1.mul x)) ((u1.mul w1).mul (x.mul x)) := by
    simp only [RatQ.eqv, RatQ.mul, RatQ.ofNat_mul]
    ac_rfl
  have h2 : RatQ.eqv (((u0.mul w0).add (u0.mul (w1.mul x))).add
      (((u1.mul x).mul w0).add ((u1.mul x).mul (w1.mul x))))
      (((u0.mul w0).add (((u0.mul w1).mul x).add ((u1.mul w0).mul x))).add
       ((u1.mul w1).mul (x.mul x))) := by
    have hsub := RatQ.add_congr (RatQ.add_congr_right (a := u0.mul w0) t1) (RatQ.add_congr t2 t3)
    have hass : RatQ.eqv (((u0.mul w0).add ((u0.mul w1).mul x)).add
        (((u1.mul w0).mul x).add ((u1.mul w1).mul (x.mul x))))
        (((u0.mul w0).add (((u0.mul w1).mul x).add ((u1.mul w0).mul x))).add
         ((u1.mul w1).mul (x.mul x))) := by
      simp only [RatQ.eqv, RatQ.add, RatQ.ofNat_mul, Int.add_mul]
      ac_rfl
    exact RatQ.eqv_trans hsub hass
  exact RatQ.eqv_trans h1
    (RatQ.eqv_trans h2
      (RatQ.add_congr_left (RatQ.add_congr_right (RatQ.eqv_symm (RatQ.add_mul _ _ x)))))

def eval7Poly (t tk gk inv : RatQ) : Poly2 :=
  let v1_0_p : Poly2 := ⟨inv, inv.neg, RatQ.zero⟩
  let v1_1_p : Poly2 := ⟨RatQ.zero, RatQ.one, RatQ.zero⟩
  let v2_0_p := v1_0_p.scale t
  let v2_1_p := v1_0_p.add v1_1_p
  let v3_0_p := v2_0_p.add v2_1_p
  let v3_1_p := v2_1_p.scale t
  let v4_0_p : Poly2 := ⟨RatQ.zero, v3_0_p.a0, v3_0_p.a1⟩
  let v4_1_p := (Poly2.mk (inv.mul v3_0_p.a0)
      ((inv.mul v3_0_p.a1).add (inv.neg.mul v3_0_p.a0))
      (inv.neg.mul v3_0_p.a1)).add v3_1_p
  let v5_0_p := v4_0_p.add (v4_1_p.scale gk)
  let v5_1_p := v4_1_p.scale tk
  let v6_0_p := v5_0_p.scale t
  let v6_1_p := v5_0_p.add v5_1_p
  v6_0_p.add v6_1_p

theorem eval7_poly2_form (t tk gk inv x : RatQ) :
    RatQ.eqv (eval7 t x tk (inv.mul (RatQ.one.sub x)) gk) ((eval7Poly t tk gk inv).eval x) := by
  let gr := inv.mul (RatQ.one.sub x)
  have hgr_lin : RatQ.eqv gr (inv.add (inv.neg.mul x)) := by
    have h1 := RatQ.mul_sub inv RatQ.one x
    have h2 : RatQ.eqv (inv.mul RatQ.one) inv := RatQ.mul_one inv
    have h3 : RatQ.eqv (inv.mul x).neg (inv.neg.mul x) := by
      simp only [RatQ.eqv, RatQ.mul, RatQ.neg, RatQ.ofNat_mul, Int.neg_mul]
    exact RatQ.eqv_trans h1 (RatQ.add_congr h2 h3)
  let v1_0_p : Poly2 := ⟨inv, inv.neg, RatQ.zero⟩
  let v1_1_p : Poly2 := ⟨RatQ.zero, RatQ.one, RatQ.zero⟩
  have hv1_0 : RatQ.eqv gr (v1_0_p.eval x) := by
    unfold Poly2.eval v1_0_p; dsimp only
    exact RatQ.eqv_trans hgr_lin
      (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_congr_right (RatQ.zero_mul _)) (RatQ.add_zero _)))
  have hv1_1 : RatQ.eqv x (v1_1_p.eval x) := by
    unfold Poly2.eval v1_1_p; dsimp only
    have h1 : RatQ.eqv (RatQ.zero.add (RatQ.one.mul x)) x :=
      RatQ.eqv_trans (RatQ.zero_add _) (RatQ.one_mul x)
    exact RatQ.eqv_symm
      (RatQ.eqv_trans (RatQ.add_congr h1 (RatQ.zero_mul _)) (RatQ.add_zero x))
  let v2_0_p := v1_0_p.scale t
  let v2_1_p := v1_0_p.add v1_1_p
  let v3_0_p := v2_0_p.add v2_1_p
  let v3_1_p := v2_1_p.scale t
  have hv2_0 : RatQ.eqv (t.mul gr) (v2_0_p.eval x) :=
    RatQ.eqv_trans (RatQ.mul_congr_right hv1_0) (Poly2.eval_scale t v1_0_p x)
  have hv2_1 : RatQ.eqv (gr.add x) (v2_1_p.eval x) :=
    RatQ.eqv_trans (RatQ.add_congr hv1_0 hv1_1) (Poly2.eval_add v1_0_p v1_1_p x)
  have hv3_0 : RatQ.eqv ((t.mul gr).add (gr.add x)) (v3_0_p.eval x) :=
    RatQ.eqv_trans (RatQ.add_congr hv2_0 hv2_1) (Poly2.eval_add v2_0_p v2_1_p x)
  have hv3_1 : RatQ.eqv (t.mul (gr.add x)) (v3_1_p.eval x) :=
    RatQ.eqv_trans (RatQ.mul_congr_right hv2_1) (Poly2.eval_scale t v2_1_p x)
  have hv3_0_a2_zero : RatQ.eqv v3_0_p.a2 RatQ.zero := by
    simp only [v3_0_p, v2_0_p, v2_1_p, v1_0_p, v1_1_p, Poly2.add, Poly2.scale]
    exact RatQ.eqv_trans (RatQ.add_congr (RatQ.mul_zero t) (RatQ.zero_add RatQ.zero))
      (RatQ.zero_add RatQ.zero)
  have hv3_0_lin : RatQ.eqv (v3_0_p.eval x) (v3_0_p.a0.add (v3_0_p.a1.mul x)) := by
    unfold Poly2.eval
    exact RatQ.eqv_trans
      (RatQ.add_congr_right (RatQ.eqv_trans (RatQ.mul_congr_left hv3_0_a2_zero) (RatQ.zero_mul _)))
      (RatQ.add_zero _)
  have hv3_0' : RatQ.eqv ((t.mul gr).add (gr.add x)) (v3_0_p.a0.add (v3_0_p.a1.mul x)) :=
    RatQ.eqv_trans hv3_0 hv3_0_lin
  let v4_0_p : Poly2 := ⟨RatQ.zero, v3_0_p.a0, v3_0_p.a1⟩
  have hv4_0 : RatQ.eqv (x.mul ((t.mul gr).add (gr.add x))) (v4_0_p.eval x) := by
    have h1 := RatQ.mul_congr_right (a := x) hv3_0'
    have h2 : RatQ.eqv (x.mul (v3_0_p.a0.add (v3_0_p.a1.mul x)))
        ((v3_0_p.a0.mul x).add (v3_0_p.a1.mul (x.mul x))) := by
      exact RatQ.eqv_trans (RatQ.mul_add x v3_0_p.a0 (v3_0_p.a1.mul x))
        (RatQ.add_congr (RatQ.mul_comm x v3_0_p.a0)
          (by simp only [RatQ.eqv, RatQ.mul, RatQ.ofNat_mul]; ac_rfl))
    have h3 : RatQ.eqv ((v3_0_p.a0.mul x).add (v3_0_p.a1.mul (x.mul x))) (v4_0_p.eval x) := by
      unfold Poly2.eval v4_0_p; dsimp only
      exact RatQ.add_congr_left (RatQ.eqv_symm (RatQ.zero_add _))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)
  let prod_p : Poly2 := ⟨inv.mul v3_0_p.a0,
      (inv.mul v3_0_p.a1).add (inv.neg.mul v3_0_p.a0),
      inv.neg.mul v3_0_p.a1⟩
  let v4_1_p := prod_p.add v3_1_p
  have hv4_1 : RatQ.eqv ((gr.mul ((t.mul gr).add (gr.add x))).add (t.mul (gr.add x)))
      (v4_1_p.eval x) := by
    have hp : RatQ.eqv (gr.mul ((t.mul gr).add (gr.add x))) (prod_p.eval x) :=
      RatQ.eqv_trans (RatQ.mul_congr hgr_lin hv3_0')
        (Poly2.eval_lin_mul_lin inv inv.neg v3_0_p.a0 v3_0_p.a1 x)
    exact RatQ.eqv_trans (RatQ.add_congr hp hv3_1) (Poly2.eval_add prod_p v3_1_p x)
  let v5_0_p := v4_0_p.add (v4_1_p.scale gk)
  let v5_1_p := v4_1_p.scale tk
  let v6_0_p := v5_0_p.scale t
  let v6_1_p := v5_0_p.add v5_1_p
  let v7_0_p := v6_0_p.add v6_1_p
  have hv5_0 := RatQ.eqv_trans
    (RatQ.add_congr hv4_0 (RatQ.eqv_trans (RatQ.mul_congr_right (a := gk) hv4_1) (Poly2.eval_scale gk v4_1_p x)))
    (Poly2.eval_add v4_0_p (v4_1_p.scale gk) x)
  have hv5_1 := RatQ.eqv_trans (RatQ.mul_congr_right (a := tk) hv4_1) (Poly2.eval_scale tk v4_1_p x)
  have hv6_0 := RatQ.eqv_trans (RatQ.mul_congr_right (a := t) hv5_0) (Poly2.eval_scale t v5_0_p x)
  have hv6_1 := RatQ.eqv_trans (RatQ.add_congr hv5_0 hv5_1) (Poly2.eval_add v5_0_p v5_1_p x)
  have hv7_0 := RatQ.eqv_trans (RatQ.add_congr hv6_0 hv6_1) (Poly2.eval_add v6_0_p v6_1_p x)
  exact hv7_0

-- Exact k = 18 constants and quadratic coefficients
def invA : RatQ := ⟨5, 9, by omega⟩
def invB : RatQ := ⟨3, 5, by omega⟩

def tkA : RatQ := ⟨4294967296, 152587890625, by omega⟩
def gkA : RatQ := ⟨16476991481, 30517578125, by omega⟩

def tkB : RatQ := ⟨65536, 43046721, by omega⟩
def gkB : RatQ := ⟨8596237, 14348907, by omega⟩

def c0A : RatQ := ⟨-214643574029, 4119873046875, by omega⟩
def c1A : RatQ := ⟨672407245904, 20599365234375, by omega⟩
def c2A : RatQ := ⟨91092484928, 823974609375, by omega⟩

def c0B : RatQ := ⟨-60632411, 1076168025, by omega⟩
def c1B : RatQ := ⟨275866016, 3228504075, by omega⟩
def c2B : RatQ := ⟨61012288, 358722675, by omega⟩

def quadVal (c0 c1 c2 t : RatQ) (r : Nat) : RatQ :=
  (c0.add (c1.mul (t.pow r))).add (c2.mul (t.pow (2 * r)))

theorem invA_spec : RatQ.eqv (invA.mul (RatQ.one.sub tA)) RatQ.one := by decide
theorem invB_spec : RatQ.eqv (invB.mul (RatQ.one.sub tB)) RatQ.one := by decide

theorem tkA_spec : RatQ.eqv (tA.pow 16) tkA := by decide
theorem tkB_spec : RatQ.eqv (tB.pow 16) tkB := by decide

theorem gkA_spec : RatQ.eqv (geomSum tA 16) gkA := by
  have h1 := geomSum_eqv_inv tA invA invA_spec 16
  have h1' : RatQ.eqv (geomSum tA 16) (invA.mul (RatQ.one.sub tkA)) :=
    RatQ.eqv_trans h1 (RatQ.mul_congr_right (RatQ.sub_congr (RatQ.eqv_refl _) tkA_spec))
  have h2 : RatQ.eqv (invA.mul (RatQ.one.sub tkA)) gkA := by decide
  exact RatQ.eqv_trans h1' h2

theorem gkB_spec : RatQ.eqv (geomSum tB 16) gkB := by
  have h1 := geomSum_eqv_inv tB invB invB_spec 16
  have h1' : RatQ.eqv (geomSum tB 16) (invB.mul (RatQ.one.sub tkB)) :=
    RatQ.eqv_trans h1 (RatQ.mul_congr_right (RatQ.sub_congr (RatQ.eqv_refl _) tkB_spec))
  have h2 : RatQ.eqv (invB.mul (RatQ.one.sub tkB)) gkB := by decide
  exact RatQ.eqv_trans h1' h2

theorem eval7PolyA_a0 : RatQ.eqv (eval7Poly tA tkA gkA invA).a0 c0A := by decide
theorem eval7PolyA_a1 : RatQ.eqv (eval7Poly tA tkA gkA invA).a1 c1A := by decide
theorem eval7PolyA_a2 : RatQ.eqv (eval7Poly tA tkA gkA invA).a2 c2A := by decide

theorem eval7PolyB_a0 : RatQ.eqv (eval7Poly tB tkB gkB invB).a0 c0B := by decide
theorem eval7PolyB_a1 : RatQ.eqv (eval7Poly tB tkB gkB invB).a1 c1B := by decide
theorem eval7PolyB_a2 : RatQ.eqv (eval7Poly tB tkB gkB invB).a2 c2B := by decide

theorem sternB_ulas18_tA_quad (n : Nat) (hn : 2 ≤ n) :
    RatQ.eqv (sternB (ulasIdx 18 n) tA) (quadVal c0A c1A c2A tA (n - 1)) := by
  have h1 := sternB_ulasIdx_closed 18 n (by omega) hn tA
  have h16 : (18 : Nat) - 2 = 16 := rfl
  rw [h16] at h1
  have h2 := eval7_congr (t := tA) (tr := tA.pow (n - 1)) tkA_spec
    (geomSum_eqv_inv tA invA invA_spec (n - 1)) gkA_spec
  have h3 := eval7_poly2_form tA tkA gkA invA (tA.pow (n - 1))
  have h4 := Poly2.eval_congr (p := eval7Poly tA tkA gkA invA) (q := ⟨c0A, c1A, c2A⟩)
    eval7PolyA_a0 eval7PolyA_a1 eval7PolyA_a2 (tA.pow (n - 1))
  have h5 : RatQ.eqv (Poly2.eval ⟨c0A, c1A, c2A⟩ (tA.pow (n - 1)))
      (quadVal c0A c1A c2A tA (n - 1)) := by
    unfold Poly2.eval quadVal
    exact RatQ.add_congr_right (RatQ.mul_congr_right (RatQ.eqv_symm (RatQ.pow_two_mul tA (n - 1))))
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 (RatQ.eqv_trans h4 h5)))

theorem sternB_ulas18_tB_quad (n : Nat) (hn : 2 ≤ n) :
    RatQ.eqv (sternB (ulasIdx 18 n) tB) (quadVal c0B c1B c2B tB (n - 1)) := by
  have h1 := sternB_ulasIdx_closed 18 n (by omega) hn tB
  have h16 : (18 : Nat) - 2 = 16 := rfl
  rw [h16] at h1
  have h2 := eval7_congr (t := tB) (tr := tB.pow (n - 1)) tkB_spec
    (geomSum_eqv_inv tB invB invB_spec (n - 1)) gkB_spec
  have h3 := eval7_poly2_form tB tkB gkB invB (tB.pow (n - 1))
  have h4 := Poly2.eval_congr (p := eval7Poly tB tkB gkB invB) (q := ⟨c0B, c1B, c2B⟩)
    eval7PolyB_a0 eval7PolyB_a1 eval7PolyB_a2 (tB.pow (n - 1))
  have h5 : RatQ.eqv (Poly2.eval ⟨c0B, c1B, c2B⟩ (tB.pow (n - 1)))
      (quadVal c0B c1B c2B tB (n - 1)) := by
    unfold Poly2.eval quadVal
    exact RatQ.add_congr_right (RatQ.mul_congr_right (RatQ.eqv_symm (RatQ.pow_two_mul tB (n - 1))))
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 (RatQ.eqv_trans h4 h5)))

-- Exact integer power bounds for tail dominance (r >= 11, i.e., n >= 12)
theorem int_neg_pow_bounds (a : Nat) (r : Nat) :
    -(Int.ofNat a ^ r) ≤ (-Int.ofNat a) ^ r ∧ (-Int.ofNat a) ^ r ≤ Int.ofNat a ^ r := by
  induction r with
  | zero =>
      simp only [Int.pow_zero]
      exact ⟨by decide, by decide⟩
  | succ r ih =>
      simp only [Int.pow_succ, Int.mul_neg]
      have ha : 0 ≤ Int.ofNat a := Int.natCast_nonneg a
      have h1 : (-(Int.ofNat a ^ r)) * Int.ofNat a ≤ ((-Int.ofNat a) ^ r) * Int.ofNat a :=
        Int.mul_le_mul_of_nonneg_right ih.1 ha
      have h2 : ((-Int.ofNat a) ^ r) * Int.ofNat a ≤ (Int.ofNat a ^ r) * Int.ofNat a :=
        Int.mul_le_mul_of_nonneg_right ih.2 ha
      simp only [Int.neg_mul] at h1
      constructor
      · exact Int.neg_le_neg h2
      · have h3 := Int.neg_le_neg h1
        rw [Int.neg_neg] at h3
        exact h3

theorem int_neg_pow_two_mul (a : Nat) (r : Nat) :
    (-Int.ofNat a) ^ (2 * r) = Int.ofNat (a * a) ^ r := by
  induction r with
  | zero =>
      simp only [Nat.mul_zero, Int.pow_zero]
  | succ r ih =>
      have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
      have hsq : (-Int.ofNat a) ^ 2 = Int.ofNat (a * a) := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul, Int.mul_neg,
          Int.neg_neg, RatQ.ofNat_mul]
      rw [h2, Int.pow_add, ih, hsq, Int.pow_succ]

theorem nat_pow_two_mul_sq (b r : Nat) : b ^ (2 * r) = (b * b) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
      have hsq : b ^ 2 = b * b := by simp [Nat.pow_succ]
      rw [h2, Nat.pow_add, ih, hsq, Nat.pow_succ]

theorem rat_neg_pow_bounds (a b : Nat) (hb : 0 < b) (r : Nat) :
    RatQ.le (RatQ.neg ((⟨Int.ofNat a, b, hb⟩ : RatQ).pow r))
      ((⟨-Int.ofNat a, b, hb⟩ : RatQ).pow r) ∧
    RatQ.le ((⟨-Int.ofNat a, b, hb⟩ : RatQ).pow r)
      ((⟨Int.ofNat a, b, hb⟩ : RatQ).pow r) := by
  have hbnd := int_neg_pow_bounds a r
  have hden : 0 ≤ Int.ofNat (b ^ r) := Int.natCast_nonneg _
  constructor
  · simp only [RatQ.le, RatQ.neg, RatQ.pow]
    exact Int.mul_le_mul_of_nonneg_right hbnd.1 hden
  · simp only [RatQ.le, RatQ.pow]
    exact Int.mul_le_mul_of_nonneg_right hbnd.2 hden

theorem rat_neg_pow_even_eqv (a b : Nat) (hb : 0 < b) (r : Nat) :
    RatQ.eqv ((⟨-Int.ofNat a, b, hb⟩ : RatQ).pow (2 * r))
      ((⟨Int.ofNat (a * a), b * b, Nat.mul_pos hb hb⟩ : RatQ).pow r) := by
  simp only [RatQ.eqv, RatQ.pow, int_neg_pow_two_mul, nat_pow_two_mul_sq]

theorem nat_frac_pow_antitone {a b : Nat} (hab : a ≤ b) (hb : 0 < b) :
    ∀ {r0 r : Nat}, r0 ≤ r →
      RatQ.le ((⟨Int.ofNat a, b, hb⟩ : RatQ).pow r)
        ((⟨Int.ofNat a, b, hb⟩ : RatQ).pow r0) := by
  intro r0 r hr
  induction r with
  | zero =>
      have hz : r0 = 0 := by omega
      subst hz
      exact RatQ.le_refl _
  | succ r ih =>
      by_cases hEq : r0 = r + 1
      · subst hEq
        exact RatQ.le_refl _
      · have hle : r0 ≤ r := by omega
        have hstep : RatQ.le ((⟨Int.ofNat a, b, hb⟩ : RatQ).pow (r + 1))
            ((⟨Int.ofNat a, b, hb⟩ : RatQ).pow r) := by
          simp only [RatQ.le, RatQ.pow, Int.pow_succ, Nat.pow_succ, RatQ.ofNat_mul]
          have h1 : Int.ofNat a ≤ Int.ofNat b := Int.ofNat_le.mpr hab
          have hp : 0 ≤ Int.ofNat a ^ r * Int.ofNat (b ^ r) :=
            Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg a)) (Int.natCast_nonneg _)
          have hm := Int.mul_le_mul_of_nonneg_left h1 hp
          have hl : (Int.ofNat a ^ r * Int.ofNat a) * Int.ofNat (b ^ r) =
              (Int.ofNat a ^ r * Int.ofNat (b ^ r)) * Int.ofNat a := by ac_rfl
          have hr' : Int.ofNat a ^ r * (Int.ofNat (b ^ r) * Int.ofNat b) =
              (Int.ofNat a ^ r * Int.ofNat (b ^ r)) * Int.ofNat b := by ac_rfl
          rw [hl, hr']
          exact hm
        exact RatQ.le_trans hstep (ih hle)

def absA : RatQ := ⟨4, 5, by omega⟩
def absB : RatQ := ⟨2, 3, by omega⟩
def sqB : RatQ := ⟨4, 9, by omega⟩
def sqA : RatQ := ⟨16, 25, by omega⟩

theorem tail_constant_gap_11 :
    RatQ.lt
      ((c0B.add (c1B.mul (absB.pow 11))).add (c2B.mul (sqB.pow 11)))
      ((c0A.add (c1A.mul (RatQ.neg (absA.pow 11)))).add RatQ.zero) := by
  decide

theorem quad_lt_of_ge_11 (r : Nat) (hr : 11 ≤ r) :
    RatQ.lt (quadVal c0B c1B c2B tB r) (quadVal c0A c1A c2A tA r) := by
  have hA_lo : RatQ.le (RatQ.neg (absA.pow 11)) (tA.pow r) :=
    RatQ.le_trans (RatQ.neg_le_neg (nat_frac_pow_antitone (a := 4) (b := 5) (by omega) (by omega) hr))
      (rat_neg_pow_bounds 4 5 (by omega) r).1
  have hB_hi : RatQ.le (tB.pow r) (absB.pow 11) :=
    RatQ.le_trans (rat_neg_pow_bounds 2 3 (by omega) r).2
      (nat_frac_pow_antitone (a := 2) (b := 3) (by omega) (by omega) hr)
  have hB_sq : RatQ.le (tB.pow (2 * r)) (sqB.pow 11) :=
    RatQ.le_congr_left (RatQ.eqv_symm (rat_neg_pow_even_eqv 2 3 (by omega) r))
      (nat_frac_pow_antitone (a := 4) (b := 9) (by omega) (by omega) hr)
  have hA_sq_nonneg : RatQ.le RatQ.zero (c2A.mul (tA.pow (2 * r))) := by
    have hsq : RatQ.le RatQ.zero (sqA.pow r) := by
      have h1 : Int.ofNat 1 = 1 := rfl
      simp only [RatQ.le, RatQ.zero, RatQ.ofInt, RatQ.pow, sqA, Int.zero_mul, h1, Int.mul_one]
      have h16 : (0 : Int) ≤ 16 := by decide
      exact Int.pow_nonneg h16
    have h1 : RatQ.le RatQ.zero (c2A.mul (sqA.pow r)) := by
      have hmul := RatQ.mul_le_mul_of_nonneg_left (c := c2A) (by decide) hsq
      exact RatQ.le_congr_left (RatQ.mul_zero c2A) hmul
    exact RatQ.le_congr_right
      (RatQ.mul_congr_right (RatQ.eqv_symm (rat_neg_pow_even_eqv 4 5 (by omega) r))) h1
  have hLHS : RatQ.le (quadVal c0B c1B c2B tB r)
      ((c0B.add (c1B.mul (absB.pow 11))).add (c2B.mul (sqB.pow 11))) :=
    RatQ.add_le_add
      (RatQ.add_le_add (RatQ.le_refl c0B) (RatQ.mul_le_mul_of_nonneg_left (c := c1B) (by decide) hB_hi))
      (RatQ.mul_le_mul_of_nonneg_left (c := c2B) (by decide) hB_sq)
  have hRHS : RatQ.le ((c0A.add (c1A.mul (RatQ.neg (absA.pow 11)))).add RatQ.zero)
      (quadVal c0A c1A c2A tA r) :=
    RatQ.add_le_add
      (RatQ.add_le_add (RatQ.le_refl c0A) (RatQ.mul_le_mul_of_nonneg_left (c := c1A) (by decide) hA_lo))
      hA_sq_nonneg
  exact RatQ.lt_of_le_of_lt hLHS (RatQ.lt_of_lt_of_le tail_constant_gap_11 hRHS)

theorem quad_lt_r3 : RatQ.lt (quadVal c0B c1B c2B tB 3) (quadVal c0A c1A c2A tA 3) := by decide
theorem quad_lt_r4 : RatQ.lt (quadVal c0B c1B c2B tB 4) (quadVal c0A c1A c2A tA 4) := by decide
theorem quad_lt_r5 : RatQ.lt (quadVal c0B c1B c2B tB 5) (quadVal c0A c1A c2A tA 5) := by decide
theorem quad_lt_r6 : RatQ.lt (quadVal c0B c1B c2B tB 6) (quadVal c0A c1A c2A tA 6) := by decide
theorem quad_lt_r7 : RatQ.lt (quadVal c0B c1B c2B tB 7) (quadVal c0A c1A c2A tA 7) := by decide
theorem quad_lt_r8 : RatQ.lt (quadVal c0B c1B c2B tB 8) (quadVal c0A c1A c2A tA 8) := by decide
theorem quad_lt_r9 : RatQ.lt (quadVal c0B c1B c2B tB 9) (quadVal c0A c1A c2A tA 9) := by decide
theorem quad_lt_r10 : RatQ.lt (quadVal c0B c1B c2B tB 10) (quadVal c0A c1A c2A tA 10) := by decide

theorem quad_lt_all_ge_3 (r : Nat) (hr : 3 ≤ r) :
    RatQ.lt (quadVal c0B c1B c2B tB r) (quadVal c0A c1A c2A tA r) := by
  by_cases h11 : 11 ≤ r
  · exact quad_lt_of_ge_11 r h11
  · have hcases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact quad_lt_r3
    · exact quad_lt_r4
    · exact quad_lt_r5
    · exact quad_lt_r6
    · exact quad_lt_r7
    · exact quad_lt_r8
    · exact quad_lt_r9
    · exact quad_lt_r10

theorem ulas_k18_nonmonotone_all_ge_4 :
    ∀ n : Nat, 4 ≤ n → RatQ.lt (sternB (ulasIdx 18 n) tB) (sternB (ulasIdx 18 n) tA) := by
  intro n hn
  have hlt := quad_lt_all_ge_3 (n - 1) (by omega)
  have hB := sternB_ulas18_tB_quad n (by omega)
  have hA := sternB_ulas18_tA_quad n (by omega)
  exact RatQ.lt_congr_right (RatQ.eqv_symm hA) (RatQ.lt_congr_left (RatQ.eqv_symm hB) hlt)

theorem ulas_k18_not_eventually_increasing :
    ∀ c : Nat, ∃ n : Nat, c ≤ n ∧ RatQ.lt tA tB ∧
      RatQ.lt (sternB (ulasIdx 18 n) tB) (sternB (ulasIdx 18 n) tA) := by
  intro c
  refine ⟨max c 4, Nat.le_max_left c 4, tA_lt_tB, ?_⟩
  exact ulas_k18_nonmonotone_all_ge_4 (max c 4) (Nat.le_max_right c 4)

theorem ulas_k18_n3_sharp_threshold :
    RatQ.lt (sternB (ulasIdx 18 3) tA) (sternB (ulasIdx 18 3) tB) := by
  have hlt : RatQ.lt (quadVal c0A c1A c2A tA 2) (quadVal c0B c1B c2B tB 2) := by decide
  have hA := sternB_ulas18_tA_quad 3 (by omega)
  have hB := sternB_ulas18_tB_quad 3 (by omega)
  exact RatQ.lt_congr_right (RatQ.eqv_symm hB) (RatQ.lt_congr_left (RatQ.eqv_symm hA) hlt)

theorem ulas_k18_n2_witness :
    RatQ.lt (sternB (ulasIdx 18 2) tB) (sternB (ulasIdx 18 2) tA) := by
  have hlt : RatQ.lt (quadVal c0B c1B c2B tB 1) (quadVal c0A c1A c2A tA 1) := by decide
  have hA := sternB_ulas18_tA_quad 2 (by omega)
  have hB := sternB_ulas18_tB_quad 2 (by omega)
  exact RatQ.lt_congr_right (RatQ.eqv_symm hA) (RatQ.lt_congr_left (RatQ.eqv_symm hB) hlt)

end UlasStern18
