import Init

/-!
Pure `Init` mixed-radix CRT for `2^k` with an odd modulus, the Hurwitz
`D_4/(2)` nilpotent sandwich, Zorn composition and `Zorn(F_2)` simplicity,
the Artin-Hensel square lift, and INT32 endpoint inequalities for a scalar
block length aligned to 16 (not a general sharpness proof).
-/

set_option maxHeartbeats 8000000

namespace MixedRadix

/-! ## Integer helpers -/

theorem emod_two (a : Int) : a % 2 = 0 ∨ a % 2 = 1 := by
  have h0 : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have h1 : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  omega

theorem emod_two_ne_one {a : Int} (h : a % 2 ≠ 1) : a % 2 = 0 := by
  rcases emod_two a with h0 | h1
  · exact h0
  · exact absurd h1 h

theorem not_two_dvd_one : ¬ (2 : Int) ∣ 1 := by decide

theorem sq_emod_two (a : Int) : (a * a) % 2 = a % 2 := by
  have hpar : a % 2 = 0 ∨ a % 2 = 1 := emod_two a
  have hdiff : a * a - a = a * (a - 1) := by grind
  have hdvd : 2 ∣ a * a - a := by
    rw [hdiff]
    rcases hpar with h | h
    · exact Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h)
    · have hsub : (a - 1) % 2 = 0 := by
        rw [Int.sub_emod, h]
        decide
      exact Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hsub)
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 ((Int.dvd_iff_emod_eq_zero).1 hdvd)

theorem dvd_of_sq_dvd_two {a : Int} (h : 2 ∣ a * a) : 2 ∣ a := by
  rw [Int.dvd_iff_emod_eq_zero] at h ⊢
  rwa [sq_emod_two] at h

theorem emod_eq_of_dvd_sub {m a b : Int} (h : m ∣ a - b) : a % m = b % m :=
  (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 ((Int.dvd_iff_emod_eq_zero).1 h)

theorem dvd_mul_congr {m a a' b b' : Int} (ha : m ∣ a - a') (hb : m ∣ b - b') :
    m ∣ a * b - a' * b' := by
  have h : a * b - a' * b' = a * (b - b') + (a - a') * b' := by grind
  rw [h]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_right hb) (Int.dvd_mul_of_dvd_left ha)

theorem dvd_add2 {m a b a' b' : Int} (ha : m ∣ a - a') (hb : m ∣ b - b') :
    m ∣ (a + b) - (a' + b') := by
  have h : (a + b) - (a' + b') = (a - a') + (b - b') := by grind
  rw [h]
  exact Int.dvd_add ha hb

theorem dvd_sub2 {m a b a' b' : Int} (ha : m ∣ a - a') (hb : m ∣ b - b') :
    m ∣ (a - b) - (a' - b') := by
  have h : (a - b) - (a' - b') = (a - a') - (b - b') := by grind
  rw [h]
  exact Int.dvd_sub ha hb

theorem odd_sub_one_even {n : Int} (h : n % 2 = 1) : 2 ∣ n - 1 := by
  rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h]
  decide

/-! ## `2^k` is coprime to every odd positive integer -/

theorem coprime_two_of_odd (m : Nat) (h : m % 2 = 1) : Nat.Coprime 2 m := by
  rw [Nat.Coprime, Nat.gcd_rec, h, Nat.gcd_one_left]

theorem pow_two_coprime_odd (k m : Nat) (h : m % 2 = 1) : Nat.Coprime (2 ^ k) m :=
  (coprime_two_of_odd m h).pow_left k

/-- Bézout witness from `Nat.extendedGcd`: `(2^k) * coeffA + m * coeffB = 1`. -/
theorem bezout_pow_two_odd (k m : Nat) (h : m % 2 = 1) :
    (2 ^ k : Int) * (Nat.extendedGcd (2 ^ k) m).coeffA +
        (m : Int) * (Nat.extendedGcd (2 ^ k) m).coeffB = 1 := by
  have hbez := Nat.extendedGcd_bezout (2 ^ k) m
  have hcop : Nat.gcd (2 ^ k) m = 1 := pow_two_coprime_odd k m h
  rw [hcop] at hbez
  simpa using hbez.symm

/-- `coeffA` is an inverse of `2^k` modulo the odd modulus. -/
theorem inv_pow_two_odd (k m : Nat) (h : m % 2 = 1) :
    (m : Int) ∣ (2 ^ k : Int) * (Nat.extendedGcd (2 ^ k) m).coeffA - 1 := by
  have hbez := bezout_pow_two_odd k m h
  refine ⟨-(Nat.extendedGcd (2 ^ k) m).coeffB, ?_⟩
  grind

theorem int_coprime_mul_dvd {m0 m1 x : Int} (hcop : Int.gcd m0 m1 = 1)
    (h0 : m0 ∣ x) (h1 : m1 ∣ x) : m0 * m1 ∣ x := by
  have h0n : m0.natAbs ∣ x.natAbs := (Int.natAbs_dvd_natAbs).2 h0
  have h1n : m1.natAbs ∣ x.natAbs := (Int.natAbs_dvd_natAbs).2 h1
  have hcn : Nat.Coprime m0.natAbs m1.natAbs := by
    simpa [Int.gcd, Nat.Coprime] using hcop
  have hmul : m0.natAbs * m1.natAbs ∣ x.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcn h0n h1n
  exact (Int.natAbs_dvd_natAbs).1 (by simpa [Int.natAbs_mul] using hmul)

/-! ## Garner mixed-radix reconstructor -/

def garnerRecon (r0 r1 m0 m1 inv : Int) : Int :=
  r0 + m0 * (((r1 - r0) * inv) % m1)

theorem garner_cong_r0 (r0 r1 m0 m1 inv : Int) :
    m0 ∣ garnerRecon r0 r1 m0 m1 inv - r0 := by
  unfold garnerRecon
  refine ⟨((r1 - r0) * inv) % m1, ?_⟩
  grind

theorem garner_cong_r1 (r0 r1 m0 m1 inv : Int) (hinv : m1 ∣ m0 * inv - 1) :
    m1 ∣ garnerRecon r0 r1 m0 m1 inv - r1 := by
  unfold garnerRecon
  let s : Int := (r1 - r0) * inv
  let t : Int := s % m1
  have hs : m1 ∣ s - t := Int.dvd_self_sub_emod (x := s) (m := m1)
  have hprod : m0 * s = (m0 * inv) * (r1 - r0) := by
    simp only [s]
    grind
  have hlin : (m0 * inv) * (r1 - r0) - (r1 - r0) = (m0 * inv - 1) * (r1 - r0) := by
    grind
  have h1 : m1 ∣ m0 * s - (r1 - r0) := by
    rw [hprod, hlin]
    exact Int.dvd_mul_of_dvd_left hinv
  have hgap : m0 * s - m0 * t = m0 * (s - t) := by grind
  have h2 : m1 ∣ m0 * s - m0 * t := by
    rw [hgap]
    exact Int.dvd_mul_of_dvd_right hs
  have hsub : m1 ∣ (m0 * s - m0 * t) - (m0 * s - (r1 - r0)) := Int.dvd_sub h2 h1
  have hsimp : (m0 * s - m0 * t) - (m0 * s - (r1 - r0)) = (r1 - r0) - m0 * t := by
    grind
  have hflip : m1 ∣ m0 * t - (r1 - r0) := by
    have hneg : m0 * t - (r1 - r0) = -((r1 - r0) - m0 * t) := by grind
    rw [hneg, ← hsimp]
    exact (Int.dvd_neg).2 hsub
  have hgar : r0 + m0 * t - r1 = m0 * t - (r1 - r0) := by grind
  have hgoal : r0 + m0 * (((r1 - r0) * inv) % m1) - r1 = r0 + m0 * t - r1 := by
    simp only [s, t]
  rw [hgoal, hgar]
  exact hflip

theorem garner_unique {x y r0 r1 m0 m1 : Int} (hcop : Int.gcd m0 m1 = 1)
    (hx0 : m0 ∣ x - r0) (hy0 : m0 ∣ y - r0) (hx1 : m1 ∣ x - r1) (hy1 : m1 ∣ y - r1) :
    m0 * m1 ∣ x - y := by
  have h0 : m0 ∣ x - y := by
    have h := Int.dvd_sub hx0 hy0
    have hform : (x - r0) - (y - r0) = x - y := by grind
    rwa [hform] at h
  have h1 : m1 ∣ x - y := by
    have h := Int.dvd_sub hx1 hy1
    have hform : (x - r1) - (y - r1) = x - y := by grind
    rwa [hform] at h
  exact int_coprime_mul_dvd hcop h0 h1

theorem bmod_eq_of_dvd_sub {a b : Int} {M : Nat} (h : (M : Int) ∣ a - b) :
    a.bmod M = b.bmod M := by
  rw [Int.bmod_eq_bmod_iff_bmod_sub_eq_zero, ← Int.dvd_iff_bmod_eq_zero]
  exact h

theorem bmod_eq_self_of_abs_lt {x : Int} {M : Nat} (h : 2 * x.natAbs < M) :
    x.bmod M = x := by
  have hM : 0 < M := by omega
  apply Int.bmod_eq_of_le_mul_two (x := x) (y := M)
  · omega
  · omega

theorem bmod_half_open_even {x : Int} {M : Nat} (hM : 0 < M) (he : M % 2 = 0) :
    -((M : Int) / 2) ≤ x.bmod M ∧ x.bmod M < (M : Int) / 2 := by
  refine ⟨Int.le_bmod (x := x) (m := M) hM, ?_⟩
  have hlt := Int.bmod_lt (x := x) (m := M) hM
  omega

/--
Universal Garner theorem. `g` meets both residues, it is the unique solution
modulo `m0 * m1`, and when `|x| < M/2` with `M` even the balanced representative
`g.bmod M` is exactly `x`, lying in `[-(M)/2, M/2)`.
-/
theorem garner_centered (r0 r1 m0 m1 inv x : Int) (hm0 : 0 < m0) (hm1 : 0 < m1)
    (hcop : Int.gcd m0 m1 = 1) (hinv : m1 ∣ m0 * inv - 1)
    (hx0 : m0 ∣ x - r0) (hx1 : m1 ∣ x - r1)
    (habs : 2 * x.natAbs < (m0 * m1).toNat) (heven : (m0 * m1).toNat % 2 = 0) :
    let g := garnerRecon r0 r1 m0 m1 inv
    let M := (m0 * m1).toNat
    m0 ∣ g - r0 ∧ m1 ∣ g - r1 ∧ (M : Int) ∣ g - x ∧ g.bmod M = x ∧
      -((M : Int) / 2) ≤ x ∧ x < (M : Int) / 2 := by
  intro g M
  have hg0 : m0 ∣ g - r0 := garner_cong_r0 r0 r1 m0 m1 inv
  have hg1 : m1 ∣ g - r1 := garner_cong_r1 r0 r1 m0 m1 inv hinv
  have hdiff : m0 * m1 ∣ g - x := by
    have h0 : m0 ∣ g - x := by
      have h := Int.dvd_sub hg0 hx0
      have hform : (g - r0) - (x - r0) = g - x := by grind
      rwa [hform] at h
    have h1 : m1 ∣ g - x := by
      have h := Int.dvd_sub hg1 hx1
      have hform : (g - r1) - (x - r1) = g - x := by grind
      rwa [hform] at h
    exact int_coprime_mul_dvd hcop h0 h1
  have hpos : 0 ≤ m0 * m1 := Int.mul_nonneg (Int.le_of_lt hm0) (Int.le_of_lt hm1)
  have hMcast : (M : Int) = m0 * m1 := by
    simp only [M, Int.toNat_of_nonneg hpos]
  have hMdvd : (M : Int) ∣ g - x := by rwa [hMcast]
  have hMpos : 0 < M := by omega
  have hbmod : g.bmod M = x := by
    rw [bmod_eq_of_dvd_sub hMdvd]
    exact bmod_eq_self_of_abs_lt habs
  have hhalf := bmod_half_open_even (x := x) (M := M) hMpos heven
  have hxself : x.bmod M = x := bmod_eq_self_of_abs_lt habs
  have hxint : -((M : Int) / 2) ≤ x ∧ x < (M : Int) / 2 := by
    rwa [hxself] at hhalf
  exact ⟨hg0, hg1, hMdvd, hbmod, hxint.1, hxint.2⟩

/-! ## Hardware `& 0xFF` is `Int.emod` by `256`, and it adds eight bits -/

theorem two_pow_eight : 2 ^ 8 = 256 := by decide

theorem nat_and_255 (n : Nat) : n &&& 255 = n % 256 := by
  have hmask : (255 : Nat) = 2 ^ 8 - 1 := by decide
  rw [← two_pow_eight, hmask]
  exact Nat.and_two_pow_sub_one_eq_mod n 8

theorem nat_and_255_cast (n : Nat) : ((n &&& 255 : Nat) : Int) = (n : Int) % 256 := by
  rw [nat_and_255, Int.natCast_emod]
  rfl

/-- Two's-complement low byte: `(BitVec.ofInt 8 x) &&& 255#8`. -/
def and255 (x : Int) : Int :=
  ((BitVec.ofInt 8 x &&& (255#8)).toNat : Int)

theorem and255_eq_emod (x : Int) : and255 x = Int.emod x 256 := by
  unfold and255
  have hpow : (2 ^ 8 : Nat) = 256 := two_pow_eight
  have htn : (BitVec.ofInt 8 x).toNat = (x % (256 : Nat)).toNat := by
    rw [BitVec.toNat_ofInt, hpow]
  have h255 : (255#8).toNat = 255 := by decide
  have hlt : (BitVec.ofInt 8 x).toNat < 256 := by
    rw [htn]
    have hnn : 0 ≤ x % (256 : Nat) := Int.emod_nonneg x (by decide)
    have hbd : x % (256 : Nat) < 256 := Int.emod_lt_of_pos x (by decide)
    have hcast : ((x % (256 : Nat)).toNat : Int) < 256 := by
      rwa [Int.toNat_of_nonneg hnn]
    exact Int.ofNat_lt.mp hcast
  have hand : (BitVec.ofInt 8 x).toNat &&& 255 = (BitVec.ofInt 8 x).toNat := by
    rw [nat_and_255, Nat.mod_eq_of_lt hlt]
  have hnat : ((BitVec.ofInt 8 x &&& (255#8)).toNat) = (x % (256 : Nat)).toNat := by
    rw [BitVec.toNat_and, h255, hand, htn]
  have hnn : 0 ≤ x % (256 : Nat) := Int.emod_nonneg x (by decide)
  rw [hnat, Int.toNat_of_nonneg hnn]
  rfl

theorem dynamic_range_256 (M_odd : Nat) :
    256 * M_odd = 2 ^ 8 * M_odd ∧ 2 ^ 8 * M_odd ≤ 256 * M_odd := by
  have h : (256 : Nat) = 2 ^ 8 := two_pow_eight.symm
  constructor <;> simp [h]

theorem nat_256_mul_even (M : Nat) : (256 * M) % 2 = 0 := by omega

/-- The free `m0 = 256` channel: coprime to the odd modulus, mask equals `emod`, eight extra bits. -/
theorem channel_256 (M_odd : Nat) (h : M_odd % 2 = 1) (x : Int) :
    Nat.Coprime 256 M_odd ∧
      (M_odd : Int) ∣ 256 * (Nat.extendedGcd 256 M_odd).coeffA - 1 ∧
      and255 x = x % 256 ∧
      256 * M_odd = 2 ^ 8 * M_odd := by
  have hpow : (256 : Nat) = 2 ^ 8 := two_pow_eight.symm
  refine ⟨?_, ?_, and255_eq_emod x, (dynamic_range_256 M_odd).1⟩
  · simpa [hpow] using pow_two_coprime_odd 8 M_odd h
  · simpa [hpow] using inv_pow_two_odd 8 M_odd h

/-! ## Hurwitz order on the integral basis `{1, i, j, ω}` -/

@[ext]
structure Hurwitz where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
deriving DecidableEq, Repr

namespace Hurwitz

def zero : Hurwitz := ⟨0, 0, 0, 0⟩

def scale (n : Int) (x : Hurwitz) : Hurwitz :=
  ⟨n * x.a0, n * x.a1, n * x.a2, n * x.a3⟩

/--
`e0 = 1`, `e1 = i`, `e2 = j`, `e3 = ω = (1+i+j+k)/2`.
The structure constants are integral, so the product stays on the `Z`-basis.
-/
def mul (x y : Hurwitz) : Hurwitz where
  a0 := x.a0 * y.a0 - x.a1 * y.a1 - x.a1 * y.a2 - x.a1 * y.a3
      + x.a2 * y.a1 - x.a2 * y.a2 - x.a3 * y.a2 - x.a3 * y.a3
  a1 := x.a0 * y.a1 + x.a1 * y.a0 - x.a1 * y.a2 + x.a2 * y.a1
      + x.a2 * y.a3 + x.a3 * y.a1 - x.a3 * y.a2
  a2 := x.a0 * y.a2 - x.a1 * y.a2 - x.a1 * y.a3 + x.a2 * y.a0
      + x.a2 * y.a1 + x.a2 * y.a3 + x.a3 * y.a1
  a3 := x.a0 * y.a3 + 2 * x.a1 * y.a2 + x.a1 * y.a3 - 2 * x.a2 * y.a1
      - x.a2 * y.a3 + x.a3 * y.a0 - x.a3 * y.a1 + x.a3 * y.a2 + x.a3 * y.a3

def cong (m : Int) (x y : Hurwitz) : Prop :=
  m ∣ x.a0 - y.a0 ∧ m ∣ x.a1 - y.a1 ∧ m ∣ x.a2 - y.a2 ∧ m ∣ x.a3 - y.a3

theorem cong_refl (m : Int) (x : Hurwitz) : cong m x x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Int.dvd_zero]

theorem cong_symm {m : Int} {x y : Hurwitz} (h : cong m x y) : cong m y x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hform : y.a0 - x.a0 = -(x.a0 - y.a0) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.1
  · have hform : y.a1 - x.a1 = -(x.a1 - y.a1) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.1
  · have hform : y.a2 - x.a2 = -(x.a2 - y.a2) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.2.1
  · have hform : y.a3 - x.a3 = -(x.a3 - y.a3) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.2.2

theorem cong_trans {m : Int} {x y z : Hurwitz} (hxy : cong m x y) (hyz : cong m y z) :
    cong m x z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Int.dvd_add hxy.1 hyz.1
    have hform : (x.a0 - y.a0) + (y.a0 - z.a0) = x.a0 - z.a0 := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.1 hyz.2.1
    have hform : (x.a1 - y.a1) + (y.a1 - z.a1) = x.a1 - z.a1 := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.2.1 hyz.2.2.1
    have hform : (x.a2 - y.a2) + (y.a2 - z.a2) = x.a2 - z.a2 := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.2.2 hyz.2.2.2
    have hform : (x.a3 - y.a3) + (y.a3 - z.a3) = x.a3 - z.a3 := by grind
    rwa [hform] at h

theorem scale2_even (x : Hurwitz) : cong 2 (scale 2 x) zero := by
  refine ⟨⟨x.a0, ?_⟩, ⟨x.a1, ?_⟩, ⟨x.a2, ?_⟩, ⟨x.a3, ?_⟩⟩ <;> simp [scale, zero]

theorem mul_scale_left (n : Int) (x y : Hurwitz) :
    (scale n x).mul y = scale n (x.mul y) := by
  cases x; cases y
  unfold scale mul
  ext <;> grind

theorem mul_scale_right (n : Int) (x y : Hurwitz) :
    x.mul (scale n y) = scale n (x.mul y) := by
  cases x; cases y
  unfold scale mul
  ext <;> grind

theorem mul_assoc (x y z : Hurwitz) : (x.mul y).mul z = x.mul (y.mul z) := by
  cases x; cases y; cases z
  unfold mul
  ext <;> grind

theorem one_mul (x : Hurwitz) : (⟨1, 0, 0, 0⟩ : Hurwitz).mul x = x := by
  cases x
  unfold mul
  ext <;> grind

theorem mul_one (x : Hurwitz) : x.mul ⟨1, 0, 0, 0⟩ = x := by
  cases x
  unfold mul
  ext <;> grind

/-- Ramified prime `π = 1 + i` above `2`. -/
def pi : Hurwitz := ⟨1, 1, 0, 0⟩

def iBasis : Hurwitz := ⟨0, 1, 0, 0⟩

theorem pi_sq : pi.mul pi = scale 2 iBasis := by
  unfold pi iBasis scale mul
  ext <;> grind

theorem pi_not_zero : ¬ cong 2 pi zero := by
  intro h
  have : (2 : Int) ∣ 1 := by simpa [pi, zero] using h.1
  exact not_two_dvd_one this

theorem pi_sq_even : cong 2 (pi.mul pi) zero := by
  rw [pi_sq]
  exact scale2_even iBasis

def sandwichHalf (x : Hurwitz) : Hurwitz :=
  ⟨-(x.a1 + x.a3), x.a0, x.a2, x.a3⟩

theorem pi_sandwich (x : Hurwitz) : (pi.mul x).mul pi = scale 2 (sandwichHalf x) := by
  cases x
  unfold pi mul scale sandwichHalf
  ext <;> grind

theorem pi_sandwich_even (x : Hurwitz) : cong 2 ((pi.mul x).mul pi) zero := by
  rw [pi_sandwich]
  exact scale2_even _

/--
Product of two principal generators `(a*π)*b` and `(c*π)*d`.
Associativity moves a sandwich `π * (b*c) * π` into the middle, and that sandwich is `2 * O`.
-/
theorem principal_product_even (a b c d : Hurwitz) :
    cong 2 (((a.mul pi).mul b).mul ((c.mul pi).mul d)) zero := by
  have hre :
      (((a.mul pi).mul b).mul ((c.mul pi).mul d))
        = a.mul ((((pi.mul (b.mul c)).mul pi).mul d)) := by
    calc
      (((a.mul pi).mul b).mul ((c.mul pi).mul d))
          = (a.mul pi).mul (b.mul ((c.mul pi).mul d)) := by rw [mul_assoc]
      _ = a.mul (pi.mul (b.mul ((c.mul pi).mul d))) := by rw [mul_assoc]
      _ = a.mul (pi.mul (((b.mul (c.mul pi)).mul d))) := by
            rw [← mul_assoc b (c.mul pi) d]
      _ = a.mul (pi.mul ((((b.mul c).mul pi).mul d))) := by
            rw [← mul_assoc b c pi]
      _ = a.mul ((pi.mul (((b.mul c).mul pi))).mul d) := by
            rw [← mul_assoc pi ((b.mul c).mul pi) d]
      _ = a.mul ((((pi.mul (b.mul c)).mul pi).mul d)) := by
            rw [← mul_assoc pi (b.mul c) pi]
  rw [hre, pi_sandwich (b.mul c), mul_scale_left, mul_scale_right]
  exact scale2_even _

end Hurwitz

/-! ## `M_2(F_2)` has no total sandwich nilpotent, and `F_4` is reduced -/

@[ext]
structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace M2

def zero : M2 := ⟨0, 0, 0, 0⟩
def e11 : M2 := ⟨1, 0, 0, 0⟩
def e12 : M2 := ⟨0, 1, 0, 0⟩
def e21 : M2 := ⟨0, 0, 1, 0⟩
def e22 : M2 := ⟨0, 0, 0, 1⟩
def one : M2 := ⟨1, 0, 0, 1⟩

def mul (x y : M2) : M2 where
  a := x.a * y.a + x.b * y.c
  b := x.a * y.b + x.b * y.d
  c := x.c * y.a + x.d * y.c
  d := x.c * y.b + x.d * y.d

def cong (m : Int) (x y : M2) : Prop :=
  m ∣ x.a - y.a ∧ m ∣ x.b - y.b ∧ m ∣ x.c - y.c ∧ m ∣ x.d - y.d

theorem cong_refl (m : Int) (x : M2) : cong m x x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Int.dvd_zero]

theorem cong_symm {m : Int} {x y : M2} (h : cong m x y) : cong m y x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hform : y.a - x.a = -(x.a - y.a) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.1
  · have hform : y.b - x.b = -(x.b - y.b) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.1
  · have hform : y.c - x.c = -(x.c - y.c) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.2.1
  · have hform : y.d - x.d = -(x.d - y.d) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.2.2

theorem cong_trans {m : Int} {x y z : M2} (hxy : cong m x y) (hyz : cong m y z) :
    cong m x z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Int.dvd_add hxy.1 hyz.1
    have hform : (x.a - y.a) + (y.a - z.a) = x.a - z.a := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.1 hyz.2.1
    have hform : (x.b - y.b) + (y.b - z.b) = x.b - z.b := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.2.1 hyz.2.2.1
    have hform : (x.c - y.c) + (y.c - z.c) = x.c - z.c := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.2.2 hyz.2.2.2
    have hform : (x.d - y.d) + (y.d - z.d) = x.d - z.d := by grind
    rwa [hform] at h

theorem mul_congr {m : Int} {x x' y y' : M2} (hx : cong m x x') (hy : cong m y y') :
    cong m (x.mul y) (x'.mul y') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dvd_add2 (dvd_mul_congr hx.1 hy.1) (dvd_mul_congr hx.2.1 hy.2.2.1)
  · exact dvd_add2 (dvd_mul_congr hx.1 hy.2.1) (dvd_mul_congr hx.2.1 hy.2.2.2)
  · exact dvd_add2 (dvd_mul_congr hx.2.2.1 hy.1) (dvd_mul_congr hx.2.2.2 hy.2.2.1)
  · exact dvd_add2 (dvd_mul_congr hx.2.2.1 hy.2.1) (dvd_mul_congr hx.2.2.2 hy.2.2.2)

theorem corners (p : M2) :
    ((p.mul e11).mul p).a = p.a * p.a ∧
    ((p.mul e21).mul p).b = p.b * p.b ∧
    ((p.mul e12).mul p).c = p.c * p.c ∧
    ((p.mul e22).mul p).d = p.d * p.d := by
  unfold mul e11 e12 e21 e22
  grind

/-- In `M_2`, `p * x * p = 0` for every `x` forces `p = 0` modulo `2`. -/
theorem sandwich_forces_zero (p : M2)
    (h : ∀ x, cong 2 ((p.mul x).mul p) zero) : cong 2 p zero := by
  have hc := corners p
  have ha : 2 ∣ p.a := by
    have h11 := (h e11).1
    have hform : ((p.mul e11).mul p).a - zero.a = p.a * p.a := by rw [hc.1]; exact Int.sub_zero _
    exact dvd_of_sq_dvd_two (by rwa [hform] at h11)
  have hb : 2 ∣ p.b := by
    have h21 := (h e21).2.1
    have hform : ((p.mul e21).mul p).b - zero.b = p.b * p.b := by rw [hc.2.1]; exact Int.sub_zero _
    exact dvd_of_sq_dvd_two (by rwa [hform] at h21)
  have hcv : 2 ∣ p.c := by
    have h12 := (h e12).2.2.1
    have hform : ((p.mul e12).mul p).c - zero.c = p.c * p.c := by rw [hc.2.2.1]; exact Int.sub_zero _
    exact dvd_of_sq_dvd_two (by rwa [hform] at h12)
  have hd : 2 ∣ p.d := by
    have h22 := (h e22).2.2.2
    have hform : ((p.mul e22).mul p).d - zero.d = p.d * p.d := by rw [hc.2.2.2]; exact Int.sub_zero _
    exact dvd_of_sq_dvd_two (by rwa [hform] at h22)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [zero] using ha
  · simpa [zero] using hb
  · simpa [zero] using hcv
  · simpa [zero] using hd

end M2

/-- The field `F_2[ω] / (ω^2 + ω + 1)`, four elements, no nonzero nilpotent. -/
inductive F4 where
  | zero
  | one
  | w
  | w1
deriving DecidableEq, Repr

namespace F4

def mul : F4 → F4 → F4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, x => x
  | x, .one => x
  | .w, .w => .w1
  | .w, .w1 => .one
  | .w1, .w => .one
  | .w1, .w1 => .w

theorem no_nonzero_square_zero (a : F4) (h : mul a a = .zero) : a = .zero := by
  cases a with
  | zero => rfl
  | one => simp [mul] at h
  | w => simp [mul] at h
  | w1 => simp [mul] at h

end F4

/--
`O_{D_4}/(2)` has a nonzero element `π` with `π * x * π = 0` for every `x`.
No zero-reflecting multiplicative map into `F_4` exists, so the quotient is not `F_4`.
-/
theorem hurwitzMod2_not_iso_f4 :
    ¬ ∃ f : Hurwitz → F4,
        (∀ x y, f (x.mul y) = F4.mul (f x) (f y)) ∧
        (∀ x, f x = F4.zero ↔ Hurwitz.cong 2 x Hurwitz.zero) := by
  intro ⟨f, hmul, hzero⟩
  have hpi0 : f (Hurwitz.pi.mul Hurwitz.pi) = F4.zero :=
    (hzero _).2 Hurwitz.pi_sq_even
  have hsq : F4.mul (f Hurwitz.pi) (f Hurwitz.pi) = F4.zero := by
    rw [← hmul, hpi0]
  have hfz : f Hurwitz.pi = F4.zero := F4.no_nonzero_square_zero _ hsq
  have hnot : ¬ Hurwitz.cong 2 Hurwitz.pi Hurwitz.zero := Hurwitz.pi_not_zero
  exact hnot ((hzero _).1 hfz)

/--
A residue bijection onto `M_2` would send `π` to a total sandwich nilpotent.
`M_2(F_2)` has none, so `O_{D_4}/(2)` is not isomorphic to `M_2(F_2)`.
-/
theorem hurwitzMod2_not_iso_m2 :
    ¬ ∃ f : Hurwitz → M2,
        (∀ x y, M2.cong 2 (f (x.mul y)) ((f x).mul (f y))) ∧
        (∀ x, M2.cong 2 (f x) M2.zero ↔ Hurwitz.cong 2 x Hurwitz.zero) ∧
        (∀ m, ∃ x, M2.cong 2 (f x) m) := by
  intro ⟨f, hmul, hzero, hsurj⟩
  let p : M2 := f Hurwitz.pi
  have hp : ¬ M2.cong 2 p M2.zero := by
    intro h
    exact Hurwitz.pi_not_zero ((hzero Hurwitz.pi).1 h)
  have hsand : ∀ m, M2.cong 2 ((p.mul m).mul p) M2.zero := by
    intro m
    obtain ⟨x, hx⟩ := hsurj m
    have h1 := hmul Hurwitz.pi x
    have h2 := hmul (Hurwitz.pi.mul x) Hurwitz.pi
    have h3 : M2.cong 2 ((f (Hurwitz.pi.mul x)).mul p) (((f Hurwitz.pi).mul (f x)).mul p) :=
      M2.mul_congr h1 (M2.cong_refl 2 p)
    have h4 : M2.cong 2 (f ((Hurwitz.pi.mul x).mul Hurwitz.pi)) ((p.mul (f x)).mul p) :=
      M2.cong_trans h2 h3
    have h5 : M2.cong 2 (f ((Hurwitz.pi.mul x).mul Hurwitz.pi)) M2.zero :=
      (hzero _).2 (Hurwitz.pi_sandwich_even x)
    have h6 : M2.cong 2 ((p.mul (f x)).mul p) M2.zero :=
      M2.cong_trans (M2.cong_symm h4) h5
    have h7 : M2.cong 2 ((p.mul m).mul p) ((p.mul (f x)).mul p) :=
      M2.mul_congr (M2.mul_congr (M2.cong_refl 2 p) (M2.cong_symm hx)) (M2.cong_refl 2 p)
    exact M2.cong_trans h7 h6
  exact hp (M2.sandwich_forces_zero p hsand)

/-! ## Zorn vector-matrix algebra -/

@[ext]
structure Zorn where
  a : Int
  b : Int
  u1 : Int
  u2 : Int
  u3 : Int
  v1 : Int
  v2 : Int
  v3 : Int
deriving DecidableEq, Repr

namespace Zorn

def zero : Zorn where
  a := 0; b := 0
  u1 := 0; u2 := 0; u3 := 0
  v1 := 0; v2 := 0; v3 := 0

def e1 : Zorn := { zero with a := 1 }
def e2 : Zorn := { zero with b := 1 }
def one : Zorn := { zero with a := 1, b := 1 }

def ofA (n : Int) : Zorn := { zero with a := n }
def ofB (n : Int) : Zorn := { zero with b := n }
def ofAB (p q : Int) : Zorn := { zero with a := p, b := q }

def pureU (x y z : Int) : Zorn := { zero with u1 := x, u2 := y, u3 := z }
def pureV (x y z : Int) : Zorn := { zero with v1 := x, v2 := y, v3 := z }

def add (x y : Zorn) : Zorn where
  a := x.a + y.a
  b := x.b + y.b
  u1 := x.u1 + y.u1
  u2 := x.u2 + y.u2
  u3 := x.u3 + y.u3
  v1 := x.v1 + y.v1
  v2 := x.v2 + y.v2
  v3 := x.v3 + y.v3

def neg (x : Zorn) : Zorn where
  a := -x.a
  b := -x.b
  u1 := -x.u1
  u2 := -x.u2
  u3 := -x.u3
  v1 := -x.v1
  v2 := -x.v2
  v3 := -x.v3

def mod (m : Int) (x : Zorn) : Zorn where
  a := x.a % m
  b := x.b % m
  u1 := x.u1 % m
  u2 := x.u2 % m
  u3 := x.u3 % m
  v1 := x.v1 % m
  v2 := x.v2 % m
  v3 := x.v3 % m

/-- Split-octonion product. `u` is the top-right vector and `v` the bottom-left vector. -/
def mul (x y : Zorn) : Zorn where
  a := x.a * y.a + (x.u1 * y.v1 + x.u2 * y.v2 + x.u3 * y.v3)
  b := x.b * y.b + (x.v1 * y.u1 + x.v2 * y.u2 + x.v3 * y.u3)
  u1 := x.a * y.u1 + y.b * x.u1 - (x.v2 * y.v3 - x.v3 * y.v2)
  u2 := x.a * y.u2 + y.b * x.u2 - (x.v3 * y.v1 - x.v1 * y.v3)
  u3 := x.a * y.u3 + y.b * x.u3 - (x.v1 * y.v2 - x.v2 * y.v1)
  v1 := y.a * x.v1 + x.b * y.v1 + (x.u2 * y.u3 - x.u3 * y.u2)
  v2 := y.a * x.v2 + x.b * y.v2 + (x.u3 * y.u1 - x.u1 * y.u3)
  v3 := y.a * x.v3 + x.b * y.v3 + (x.u1 * y.u2 - x.u2 * y.u1)

/-- Composition norm `N = ab - u·v`. Multiplicativity is the split eight-square identity. -/
def norm (x : Zorn) : Int :=
  x.a * x.b - (x.u1 * x.v1 + x.u2 * x.v2 + x.u3 * x.v3)

def cong (m : Int) (x y : Zorn) : Prop :=
  m ∣ x.a - y.a ∧ m ∣ x.b - y.b ∧
    m ∣ x.u1 - y.u1 ∧ m ∣ x.u2 - y.u2 ∧ m ∣ x.u3 - y.u3 ∧
    m ∣ x.v1 - y.v1 ∧ m ∣ x.v2 - y.v2 ∧ m ∣ x.v3 - y.v3

def allEven (x : Zorn) : Prop := cong 2 x zero

theorem cong_refl (m : Int) (x : Zorn) : cong m x x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Int.dvd_zero]

theorem cong_symm {m : Int} {x y : Zorn} (h : cong m x y) : cong m y x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hform : y.a - x.a = -(x.a - y.a) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.1
  · have hform : y.b - x.b = -(x.b - y.b) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.1
  · have hform : y.u1 - x.u1 = -(x.u1 - y.u1) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.2.1
  · have hform : y.u2 - x.u2 = -(x.u2 - y.u2) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.2.2.1
  · have hform : y.u3 - x.u3 = -(x.u3 - y.u3) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.2.2.2.1
  · have hform : y.v1 - x.v1 = -(x.v1 - y.v1) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.2.2.2.2.1
  · have hform : y.v2 - x.v2 = -(x.v2 - y.v2) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.2.2.2.2.2.1
  · have hform : y.v3 - x.v3 = -(x.v3 - y.v3) := by grind
    rw [hform]; exact (Int.dvd_neg).2 h.2.2.2.2.2.2.2

theorem cong_trans {m : Int} {x y z : Zorn} (hxy : cong m x y) (hyz : cong m y z) :
    cong m x z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := Int.dvd_add hxy.1 hyz.1
    have hform : (x.a - y.a) + (y.a - z.a) = x.a - z.a := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.1 hyz.2.1
    have hform : (x.b - y.b) + (y.b - z.b) = x.b - z.b := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.2.1 hyz.2.2.1
    have hform : (x.u1 - y.u1) + (y.u1 - z.u1) = x.u1 - z.u1 := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.2.2.1 hyz.2.2.2.1
    have hform : (x.u2 - y.u2) + (y.u2 - z.u2) = x.u2 - z.u2 := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.2.2.2.1 hyz.2.2.2.2.1
    have hform : (x.u3 - y.u3) + (y.u3 - z.u3) = x.u3 - z.u3 := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.2.2.2.2.1 hyz.2.2.2.2.2.1
    have hform : (x.v1 - y.v1) + (y.v1 - z.v1) = x.v1 - z.v1 := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.2.2.2.2.2.1 hyz.2.2.2.2.2.2.1
    have hform : (x.v2 - y.v2) + (y.v2 - z.v2) = x.v2 - z.v2 := by grind
    rwa [hform] at h
  · have h := Int.dvd_add hxy.2.2.2.2.2.2.2 hyz.2.2.2.2.2.2.2
    have hform : (x.v3 - y.v3) + (y.v3 - z.v3) = x.v3 - z.v3 := by grind
    rwa [hform] at h

theorem mul_congr {m : Int} {x x' y y' : Zorn} (hx : cong m x x') (hy : cong m y y') :
    cong m (x.mul y) (x'.mul y') := by
  have hx_a := hx.1
  have hx_b := hx.2.1
  have hx_u1 := hx.2.2.1
  have hx_u2 := hx.2.2.2.1
  have hx_u3 := hx.2.2.2.2.1
  have hx_v1 := hx.2.2.2.2.2.1
  have hx_v2 := hx.2.2.2.2.2.2.1
  have hx_v3 := hx.2.2.2.2.2.2.2
  have hy_a := hy.1
  have hy_b := hy.2.1
  have hy_u1 := hy.2.2.1
  have hy_u2 := hy.2.2.2.1
  have hy_u3 := hy.2.2.2.2.1
  have hy_v1 := hy.2.2.2.2.2.1
  have hy_v2 := hy.2.2.2.2.2.2.1
  have hy_v3 := hy.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dvd_add2 (dvd_mul_congr hx_a hy_a)
      (dvd_add2 (dvd_add2 (dvd_mul_congr hx_u1 hy_v1) (dvd_mul_congr hx_u2 hy_v2))
        (dvd_mul_congr hx_u3 hy_v3))
  · exact dvd_add2 (dvd_mul_congr hx_b hy_b)
      (dvd_add2 (dvd_add2 (dvd_mul_congr hx_v1 hy_u1) (dvd_mul_congr hx_v2 hy_u2))
        (dvd_mul_congr hx_v3 hy_u3))
  · exact dvd_sub2 (dvd_add2 (dvd_mul_congr hx_a hy_u1) (dvd_mul_congr hy_b hx_u1))
      (dvd_sub2 (dvd_mul_congr hx_v2 hy_v3) (dvd_mul_congr hx_v3 hy_v2))
  · exact dvd_sub2 (dvd_add2 (dvd_mul_congr hx_a hy_u2) (dvd_mul_congr hy_b hx_u2))
      (dvd_sub2 (dvd_mul_congr hx_v3 hy_v1) (dvd_mul_congr hx_v1 hy_v3))
  · exact dvd_sub2 (dvd_add2 (dvd_mul_congr hx_a hy_u3) (dvd_mul_congr hy_b hx_u3))
      (dvd_sub2 (dvd_mul_congr hx_v1 hy_v2) (dvd_mul_congr hx_v2 hy_v1))
  · exact dvd_add2 (dvd_add2 (dvd_mul_congr hy_a hx_v1) (dvd_mul_congr hx_b hy_v1))
      (dvd_sub2 (dvd_mul_congr hx_u2 hy_u3) (dvd_mul_congr hx_u3 hy_u2))
  · exact dvd_add2 (dvd_add2 (dvd_mul_congr hy_a hx_v2) (dvd_mul_congr hx_b hy_v2))
      (dvd_sub2 (dvd_mul_congr hx_u3 hy_u1) (dvd_mul_congr hx_u1 hy_u3))
  · exact dvd_add2 (dvd_add2 (dvd_mul_congr hy_a hx_v3) (dvd_mul_congr hx_b hy_v3))
      (dvd_sub2 (dvd_mul_congr hx_u1 hy_u2) (dvd_mul_congr hx_u2 hy_u1))

theorem cong_mod_self (m : Int) (x : Zorn) : cong m x (mod m x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Int.dvd_self_sub_emod

theorem mod_eq_of_cong {m : Int} {x y : Zorn} (h : cong m x y) : mod m x = mod m y := by
  cases x; cases y
  refine Zorn.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact emod_eq_of_dvd_sub h.1
  · exact emod_eq_of_dvd_sub h.2.1
  · exact emod_eq_of_dvd_sub h.2.2.1
  · exact emod_eq_of_dvd_sub h.2.2.2.1
  · exact emod_eq_of_dvd_sub h.2.2.2.2.1
  · exact emod_eq_of_dvd_sub h.2.2.2.2.2.1
  · exact emod_eq_of_dvd_sub h.2.2.2.2.2.2.1
  · exact emod_eq_of_dvd_sub h.2.2.2.2.2.2.2

/-- Reduction modulo any `m` is a Zorn-algebra homomorphism. -/
theorem mul_hom (m : Int) (x y : Zorn) :
    mod m (x.mul y) = mod m ((mod m x).mul (mod m y)) :=
  mod_eq_of_cong (mul_congr (cong_mod_self m x) (cong_mod_self m y))

theorem mul_hom_two (x y : Zorn) :
    mod 2 (x.mul y) = mod 2 ((mod 2 x).mul (mod 2 y)) :=
  mul_hom 2 x y

theorem mul_hom_256 (x y : Zorn) :
    mod 256 (x.mul y) = mod 256 ((mod 256 x).mul (mod 256 y)) :=
  mul_hom 256 x y

theorem norm_mul (x y : Zorn) : norm (x.mul y) = norm x * norm y := by
  cases x; cases y
  unfold mul norm
  grind

theorem e1_idem : e1.mul e1 = e1 := by
  unfold e1 zero mul
  ext <;> rfl

theorem e2_idem : e2.mul e2 = e2 := by
  unfold e2 zero mul
  ext <;> rfl

theorem e1_mul_e2 : e1.mul e2 = zero := by
  unfold e1 e2 zero mul
  ext <;> rfl

theorem e2_mul_e1 : e2.mul e1 = zero := by
  unfold e1 e2 zero mul
  ext <;> rfl

theorem one_split : one = e1.add e2 := by
  unfold one e1 e2 zero add
  ext <;> rfl

theorem one_mul (x : Zorn) : one.mul x = x := by
  cases x
  unfold one zero mul
  ext <;> grind

theorem mul_one (x : Zorn) : x.mul one = x := by
  cases x
  unfold one zero mul
  ext <;> grind

theorem one_not_zero : ¬ cong 2 one zero := by
  intro h
  have : (2 : Int) ∣ 1 := by simpa [one, zero] using h.1
  exact not_two_dvd_one this

inductive InIdeal (gen : Zorn) : Zorn → Prop where
  | self : InIdeal gen gen
  | add {x y : Zorn} : InIdeal gen x → InIdeal gen y → InIdeal gen (x.add y)
  | neg {x : Zorn} : InIdeal gen x → InIdeal gen (x.neg)
  | left {x : Zorn} (a : Zorn) : InIdeal gen x → InIdeal gen (a.mul x)
  | right {x : Zorn} (a : Zorn) : InIdeal gen x → InIdeal gen (x.mul a)

def tl (x : Zorn) : Zorn := e1.mul (x.mul e1)
def br (x : Zorn) : Zorn := e2.mul (x.mul e2)
def uProj (x : Zorn) : Zorn := e1.mul (x.mul e2)
def vProj (x : Zorn) : Zorn := e2.mul (x.mul e1)

def fromTop (s : Zorn) : Zorn :=
  s.add (((pureV 1 0 0).mul s).mul (s.mul (pureU 1 0 0)))

def fromBot (s : Zorn) : Zorn :=
  (((pureU 1 0 0).mul s).mul (s.mul (pureV 1 0 0))).add s

theorem tl_eq (x : Zorn) : tl x = ofA x.a := by
  cases x
  unfold tl e1 mul ofA zero
  ext <;> grind

theorem br_eq (x : Zorn) : br x = ofB x.b := by
  cases x
  unfold br e2 mul ofB zero
  ext <;> grind

theorem uProj_eq (x : Zorn) : uProj x = pureU x.u1 x.u2 x.u3 := by
  cases x
  unfold uProj e1 e2 mul pureU zero
  ext <;> grind

theorem vProj_eq (x : Zorn) : vProj x = pureV x.v1 x.v2 x.v3 := by
  cases x
  unfold vProj e1 e2 mul pureV zero
  ext <;> grind

theorem uDot1 (x : Zorn) : (uProj x).mul (pureV 1 0 0) = ofA x.u1 := by
  cases x
  unfold uProj e1 e2 mul pureV ofA zero
  ext <;> grind

theorem uDot2 (x : Zorn) : (uProj x).mul (pureV 0 1 0) = ofA x.u2 := by
  cases x
  unfold uProj e1 e2 mul pureV ofA zero
  ext <;> grind

theorem uDot3 (x : Zorn) : (uProj x).mul (pureV 0 0 1) = ofA x.u3 := by
  cases x
  unfold uProj e1 e2 mul pureV ofA zero
  ext <;> grind

theorem vDot1 (x : Zorn) : (vProj x).mul (pureU 1 0 0) = ofB x.v1 := by
  cases x
  unfold vProj e1 e2 mul pureU ofB zero
  ext <;> grind

theorem vDot2 (x : Zorn) : (vProj x).mul (pureU 0 1 0) = ofB x.v2 := by
  cases x
  unfold vProj e1 e2 mul pureU ofB zero
  ext <;> grind

theorem vDot3 (x : Zorn) : (vProj x).mul (pureU 0 0 1) = ofB x.v3 := by
  cases x
  unfold vProj e1 e2 mul pureU ofB zero
  ext <;> grind

theorem fromTop_ofA (n : Int) : fromTop (ofA n) = ofAB n (n * n) := by
  unfold fromTop ofA pureV pureU mul add ofAB zero
  ext <;> grind

theorem fromBot_ofB (n : Int) : fromBot (ofB n) = ofAB (n * n) n := by
  unfold fromBot ofB pureU pureV mul add ofAB zero
  ext <;> grind

theorem ofAB_cong_one_of_odd {p q : Int} (hp : p % 2 = 1) (hq : q % 2 = 1) :
    cong 2 (ofAB p q) one := by
  refine ⟨odd_sub_one_even hp, odd_sub_one_even hq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [ofAB, one, zero, Int.dvd_zero]

theorem fromTop_mem {gen s : Zorn} (hs : InIdeal gen s) : InIdeal gen (fromTop s) := by
  unfold fromTop
  exact InIdeal.add hs (InIdeal.right (s.mul (pureU 1 0 0))
    (InIdeal.left (pureV 1 0 0) hs))

theorem fromBot_mem {gen s : Zorn} (hs : InIdeal gen s) : InIdeal gen (fromBot s) := by
  unfold fromBot
  exact InIdeal.add (InIdeal.right (s.mul (pureV 1 0 0))
    (InIdeal.left (pureU 1 0 0) hs)) hs

def witness (x : Zorn) : Zorn :=
  if x.a % 2 = 1 then fromTop (tl x)
  else if x.b % 2 = 1 then fromBot (br x)
  else if x.u1 % 2 = 1 then fromTop ((uProj x).mul (pureV 1 0 0))
  else if x.u2 % 2 = 1 then fromTop ((uProj x).mul (pureV 0 1 0))
  else if x.u3 % 2 = 1 then fromTop ((uProj x).mul (pureV 0 0 1))
  else if x.v1 % 2 = 1 then fromBot ((vProj x).mul (pureU 1 0 0))
  else if x.v2 % 2 = 1 then fromBot ((vProj x).mul (pureU 0 1 0))
  else fromBot ((vProj x).mul (pureU 0 0 1))

theorem generates_one (x : Zorn) (h : ¬ allEven x) :
    InIdeal x (witness x) ∧ cong 2 (witness x) one := by
  unfold allEven at h
  by_cases ha : x.a % 2 = 1
  · have hmem : InIdeal x (tl x) :=
      InIdeal.left e1 (InIdeal.right e1 InIdeal.self)
    refine ⟨?_, ?_⟩
    · simpa [witness, ha] using fromTop_mem hmem
    · have hval : witness x = ofAB x.a (x.a * x.a) := by
        simp [witness, ha, tl_eq, fromTop_ofA]
      rw [hval]
      exact ofAB_cong_one_of_odd ha (by rw [sq_emod_two, ha])
  · by_cases hb : x.b % 2 = 1
    · have hmem : InIdeal x (br x) :=
        InIdeal.left e2 (InIdeal.right e2 InIdeal.self)
      refine ⟨?_, ?_⟩
      · simp [witness, ha, hb]
        exact fromBot_mem hmem
      · have hval : witness x = ofAB (x.b * x.b) x.b := by
          simp [witness, ha, hb, br_eq, fromBot_ofB]
        rw [hval]
        exact ofAB_cong_one_of_odd (by rw [sq_emod_two, hb]) hb
    · by_cases hu1 : x.u1 % 2 = 1
      · have hmem : InIdeal x ((uProj x).mul (pureV 1 0 0)) :=
          InIdeal.right (pureV 1 0 0)
            (InIdeal.left e1 (InIdeal.right e2 InIdeal.self))
        refine ⟨?_, ?_⟩
        · simp [witness, ha, hb, hu1]
          exact fromTop_mem hmem
        · have hval : witness x = ofAB x.u1 (x.u1 * x.u1) := by
            simp [witness, ha, hb, hu1, uDot1, fromTop_ofA]
          rw [hval]
          exact ofAB_cong_one_of_odd hu1 (by rw [sq_emod_two, hu1])
      · by_cases hu2 : x.u2 % 2 = 1
        · have hmem : InIdeal x ((uProj x).mul (pureV 0 1 0)) :=
            InIdeal.right (pureV 0 1 0)
              (InIdeal.left e1 (InIdeal.right e2 InIdeal.self))
          refine ⟨?_, ?_⟩
          · simp [witness, ha, hb, hu1, hu2]
            exact fromTop_mem hmem
          · have hval : witness x = ofAB x.u2 (x.u2 * x.u2) := by
              simp [witness, ha, hb, hu1, hu2, uDot2, fromTop_ofA]
            rw [hval]
            exact ofAB_cong_one_of_odd hu2 (by rw [sq_emod_two, hu2])
        · by_cases hu3 : x.u3 % 2 = 1
          · have hmem : InIdeal x ((uProj x).mul (pureV 0 0 1)) :=
              InIdeal.right (pureV 0 0 1)
                (InIdeal.left e1 (InIdeal.right e2 InIdeal.self))
            refine ⟨?_, ?_⟩
            · simp [witness, ha, hb, hu1, hu2, hu3]
              exact fromTop_mem hmem
            · have hval : witness x = ofAB x.u3 (x.u3 * x.u3) := by
                simp [witness, ha, hb, hu1, hu2, hu3, uDot3, fromTop_ofA]
              rw [hval]
              exact ofAB_cong_one_of_odd hu3 (by rw [sq_emod_two, hu3])
          · by_cases hv1 : x.v1 % 2 = 1
            · have hmem : InIdeal x ((vProj x).mul (pureU 1 0 0)) :=
                InIdeal.right (pureU 1 0 0)
                  (InIdeal.left e2 (InIdeal.right e1 InIdeal.self))
              refine ⟨?_, ?_⟩
              · simp [witness, ha, hb, hu1, hu2, hu3, hv1]
                exact fromBot_mem hmem
              · have hval : witness x = ofAB (x.v1 * x.v1) x.v1 := by
                  simp [witness, ha, hb, hu1, hu2, hu3, hv1, vDot1, fromBot_ofB]
                rw [hval]
                exact ofAB_cong_one_of_odd (by rw [sq_emod_two, hv1]) hv1
            · by_cases hv2 : x.v2 % 2 = 1
              · have hmem : InIdeal x ((vProj x).mul (pureU 0 1 0)) :=
                  InIdeal.right (pureU 0 1 0)
                    (InIdeal.left e2 (InIdeal.right e1 InIdeal.self))
                refine ⟨?_, ?_⟩
                · simp [witness, ha, hb, hu1, hu2, hu3, hv1, hv2]
                  exact fromBot_mem hmem
                · have hval : witness x = ofAB (x.v2 * x.v2) x.v2 := by
                    simp [witness, ha, hb, hu1, hu2, hu3, hv1, hv2, vDot2, fromBot_ofB]
                  rw [hval]
                  exact ofAB_cong_one_of_odd (by rw [sq_emod_two, hv2]) hv2
              · by_cases hv3 : x.v3 % 2 = 1
                · have hmem : InIdeal x ((vProj x).mul (pureU 0 0 1)) :=
                    InIdeal.right (pureU 0 0 1)
                      (InIdeal.left e2 (InIdeal.right e1 InIdeal.self))
                  refine ⟨?_, ?_⟩
                  · simp [witness, ha, hb, hu1, hu2, hu3, hv1, hv2]
                    exact fromBot_mem hmem
                  · have hval : witness x = ofAB (x.v3 * x.v3) x.v3 := by
                      simp [witness, ha, hb, hu1, hu2, hu3, hv1, hv2, vDot3, fromBot_ofB]
                    rw [hval]
                    exact ofAB_cong_one_of_odd (by rw [sq_emod_two, hv3]) hv3
                · apply False.elim
                  apply h
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · simpa [zero] using Int.dvd_of_emod_eq_zero (emod_two_ne_one ha)
                  · simpa [zero] using Int.dvd_of_emod_eq_zero (emod_two_ne_one hb)
                  · simpa [zero] using Int.dvd_of_emod_eq_zero (emod_two_ne_one hu1)
                  · simpa [zero] using Int.dvd_of_emod_eq_zero (emod_two_ne_one hu2)
                  · simpa [zero] using Int.dvd_of_emod_eq_zero (emod_two_ne_one hu3)
                  · simpa [zero] using Int.dvd_of_emod_eq_zero (emod_two_ne_one hv1)
                  · simpa [zero] using Int.dvd_of_emod_eq_zero (emod_two_ne_one hv2)
                  · simpa [zero] using Int.dvd_of_emod_eq_zero (emod_two_ne_one hv3)

theorem principal_contained {S : Zorn → Prop} {gen : Zorn}
    (hself : S gen)
    (hadd : ∀ x y, S x → S y → S (x.add y))
    (hneg : ∀ x, S x → S (x.neg))
    (hleft : ∀ (a : Zorn) (x : Zorn), S x → S (a.mul x))
    (hright : ∀ (a : Zorn) (x : Zorn), S x → S (x.mul a))
    {w : Zorn} (hw : InIdeal gen w) : S w := by
  induction hw with
  | self => exact hself
  | add hx hy ihx ihy => exact hadd _ _ ihx ihy
  | neg hx ih => exact hneg _ ih
  | left a hx ih => exact hleft a _ ih
  | right a hx ih => exact hright a _ ih

/--
Every nonzero class generates `1` as a two-sided ideal. A two-sided ideal whose
product of any two elements vanishes modulo `2` therefore contains only the zero class:
`Zorn(F_2)` has zero nilpotent radical, and `m0 = 256` is a clean split channel.
-/
theorem zero_nilpotent_radical (S : Zorn → Prop)
    (hadd : ∀ x y, S x → S y → S (x.add y))
    (hneg : ∀ x, S x → S (x.neg))
    (hleft : ∀ (a : Zorn) (x : Zorn), S x → S (a.mul x))
    (hright : ∀ (a : Zorn) (x : Zorn), S x → S (x.mul a))
    (hnil : ∀ x y, S x → S y → cong 2 (x.mul y) zero)
    {x : Zorn} (hx : S x) : allEven x := by
  unfold allEven
  apply Classical.byContradiction
  intro hne
  let w := witness x
  obtain ⟨hw, hc⟩ := generates_one x hne
  have hSw : S w := principal_contained hx hadd hneg hleft hright hw
  have hprod : cong 2 (w.mul w) zero := hnil w w hSw hSw
  have hone : cong 2 (w.mul w) one := by
    have hmul := mul_congr hc hc
    have hunit : one.mul one = one := one_mul one
    rw [hunit] at hmul
    exact hmul
  exact one_not_zero (cong_trans (cong_symm hone) hprod)

end Zorn

/-! ## Artin-Hensel quadratic lift `f(e) = 3e^2 - 2e^3` -/

def henselPoly (e : Int) : Int := 3 * e ^ 2 - 2 * e ^ 3

theorem hensel_identity (e : Int) :
    henselPoly e ^ 2 - henselPoly e =
      (e ^ 2 - e) ^ 2 * (4 * (e ^ 2 - e) - 3) := by
  unfold henselPoly
  grind

theorem hensel_cofactor_odd (e : Int) : (4 * (e ^ 2 - e) - 3) % 2 = 1 := by
  have h4 : (4 * (e ^ 2 - e)) % 2 = 0 := by
    have hfour : (4 : Int) % 2 = 0 := by decide
    rw [Int.mul_emod, hfour, Int.zero_mul, Int.zero_emod]
  rw [Int.sub_emod, h4]
  decide

theorem hensel_quadratic (e : Int) {k : Nat} (h : (2 : Int) ^ k ∣ e ^ 2 - e) :
    (2 : Int) ^ (2 * k) ∣ henselPoly e ^ 2 - henselPoly e := by
  rw [hensel_identity]
  obtain ⟨t, ht⟩ := h
  rw [ht]
  refine ⟨t ^ 2 * (4 * ((2 : Int) ^ k * t) - 3), ?_⟩
  have hpow : ((2 : Int) ^ k * t) ^ 2 = (2 : Int) ^ (2 * k) * t ^ 2 := by
    rw [Int.mul_pow]
    have hexp : ((2 : Int) ^ k) ^ 2 = (2 : Int) ^ (k * 2) :=
      (Int.pow_mul (a := (2 : Int)) (n := k) (m := 2)).symm
    have hk : k * 2 = 2 * k := by omega
    rw [hexp, hk]
  rw [hpow, Int.mul_assoc]

/-! ## INT32 endpoint checks and aligned split-rank arithmetic identities -/

theorem kBlock_scalar_lt : 131056 * 128 * 128 < 2 ^ 31 := by decide

theorem kBlock_overflow_eq : 131072 * 128 * 128 = 2 ^ 31 := by decide

theorem kBlock_pow_cut : 131072 = 2 ^ 17 ∧ 2 ^ 17 * 128 * 128 = 2 ^ 31 := by decide

def K1 : Nat := 131056

/-- Example split-rank inner dimensions derived from the aligned scalar length;
not a theorem of maximality. `S = 1, 2, 4, 8, 16` are the scalar, `D_4`, Dirac, `Spin(6)`, and rank-16 cuts. -/
def splitKMax : Nat → Nat
  | 1 => 131056
  | 2 => 65528
  | 4 => 32764
  | 8 => 16382
  | 16 => 8191
  | _ => 0

/-- Arithmetic identity for the listed example dimensions; not a conservation
law for an implemented algorithm or a sharp bound. -/
theorem dualConservation (S : Nat)
    (hS : S = 1 ∨ S = 2 ∨ S = 4 ∨ S = 8 ∨ S = 16) :
    S * splitKMax S = K1 ∧ S * splitKMax S ≤ K1 := by
  rcases hS with rfl | rfl | rfl | rfl | rfl <;> decide

end MixedRadix
