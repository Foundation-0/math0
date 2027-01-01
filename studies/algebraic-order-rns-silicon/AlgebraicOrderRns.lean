/-!
# Algebraic orders for residue-number arithmetic

Pure `Init` development of the split models used by literal residue arithmetic:

* `GaussInt` — Gaussian integers, split by a root of `s^2 + 1 = 0`
* `EisInt` — Eisenstein integers, split by a root of `ρ^2 + ρ + 1 = 0`
* `QuatInt` — Lipschitz quaternions, Wedderburn model `M₂` when `a^2 + b^2 = -1`
* `Hurwitz` — maximal order in doubled coordinates (common parity)
* `Cl20` — split quaternions `Cl_{2,0}`, matrix model for every odd modulus

Congruence is Euclidean remainder: `x ≡ y (mod p)` means `x % p = y % p`.
-/

-- Remainder bridge

theorem emod_zero_elim {p t : Int} (h : t % p = 0) : ∃ k, t = p * k := by
  have hd : p ∣ t := Int.dvd_iff_emod_eq_zero.mpr h
  rw [Int.dvd_def] at hd
  exact hd

theorem modEq_of_sub {p a b k : Int} (h : a - b = p * k) : a % p = b % p := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, h]
  exact Int.mul_emod_right p k

theorem emod_add_congr {n a b c d : Int} (ha : a % n = c % n) (hb : b % n = d % n) :
    (a + b) % n = (c + d) % n := by
  rw [Int.add_emod a b, Int.add_emod c d, ha, hb]

theorem emod_mul_left_congr {p c a b : Int} (h : a % p = b % p) :
    (c * a) % p = (c * b) % p := by
  rw [Int.mul_emod c a, Int.mul_emod c b, h]

theorem emod_mul_congr {p a b c d : Int} (ha : a % p = c % p) (hb : b % p = d % p) :
    (a * b) % p = (c * d) % p := by
  rw [Int.mul_emod a b, Int.mul_emod c d, ha, hb]

theorem emod_mul_right_congr {p c a b : Int} (h : a % p = b % p) :
    (a * c) % p = (b * c) % p := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact emod_mul_left_congr h

theorem emod_sub_congr {p a b c d : Int} (ha : a % p = c % p) (hb : b % p = d % p) :
    (a - b) % p = (c - d) % p := by
  rw [Int.sub_emod a b, Int.sub_emod c d, ha, hb]

theorem emod_neg_congr {p a b : Int} (h : a % p = b % p) : (-a) % p = (-b) % p := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h ⊢
  have hneg : -a - -b = -(a - b) := by grobner
  rw [hneg, show -(a - b) = (-1) * (a - b) by grobner, Int.mul_emod, h]
  simp

theorem mul_sum_mod (p c x y : Int) :
    (c * ((x % p) + (y % p))) % p = (c * (x + y)) % p := by
  have hxy : ((x % p) + (y % p)) % p = (x + y) % p := by
    rw [← Int.add_emod]
  calc
    (c * ((x % p) + (y % p))) % p
        = ((c % p) * (((x % p) + (y % p)) % p)) % p := by rw [Int.mul_emod]
    _ = ((c % p) * ((x + y) % p)) % p := by rw [hxy]
    _ = (c * (x + y)) % p := by rw [← Int.mul_emod]

theorem mul_sub_mod (p c x y : Int) :
    (c * ((x % p) - (y % p))) % p = (c * (x - y)) % p := by
  have hxy : ((x % p) - (y % p)) % p = (x - y) % p := by
    rw [← Int.sub_emod]
  calc
    (c * ((x % p) - (y % p))) % p
        = ((c % p) * (((x % p) - (y % p)) % p)) % p := by rw [Int.mul_emod]
    _ = ((c % p) * ((x - y) % p)) % p := by rw [hxy]
    _ = (c * (x - y)) % p := by rw [← Int.mul_emod]

theorem sq_emod_four_even (n : Int) (h : n % 2 = 0) : (n * n) % 4 = 0 := by
  have hd : (2 : Int) ∣ n := Int.dvd_iff_emod_eq_zero.mpr h
  rw [Int.dvd_def] at hd
  rcases hd with ⟨k, hk⟩
  rw [hk]
  have : (2 * k) * (2 * k) = 4 * (k * k) := by grobner
  rw [this]
  exact Int.mul_emod_right 4 (k * k)

theorem sq_emod_four_odd (n : Int) (h : n % 2 = 1) : (n * n) % 4 = 1 := by
  have hn : n = 2 * (n / 2) + 1 := by
    simpa [h] using (Int.mul_ediv_add_emod n 2).symm
  have hone : (1 : Int) = (1 : Int) % 4 := rfl
  have hsub : (n * n) % 4 = (1 : Int) % 4 := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hn]
    have hpoly :
        (2 * (n / 2) + 1) * (2 * (n / 2) + 1) - 1
          = 4 * ((n / 2) * ((n / 2) + 1)) := by grobner
    rw [hpoly]
    exact Int.mul_emod_right 4 _
  rw [hsub]
  rfl

-- Gaussian integers

structure GaussInt where
  re : Int
  im : Int
deriving DecidableEq

namespace GaussInt

def zero : GaussInt := { re := 0, im := 0 }
def one : GaussInt := { re := 1, im := 0 }
def i : GaussInt := { re := 0, im := 1 }

def add (q r : GaussInt) : GaussInt where
  re := q.re + r.re
  im := q.im + r.im

def neg (q : GaussInt) : GaussInt where
  re := -q.re
  im := -q.im

def mul (q r : GaussInt) : GaussInt where
  re := q.re * r.re - q.im * r.im
  im := q.re * r.im + q.im * r.re

def conj (q : GaussInt) : GaussInt where
  re := q.re
  im := -q.im

def norm (q : GaussInt) : Int := q.re * q.re + q.im * q.im

theorem i_sq : i.mul i = one.neg := by decide

theorem mul_one (q : GaussInt) : q.mul one = q := by
  cases q
  simp [mul, one]

theorem one_mul (q : GaussInt) : one.mul q = q := by
  cases q
  simp [mul, one]

theorem mul_comm (q r : GaussInt) : q.mul r = r.mul q := by
  cases q; cases r
  simp [mul]
  refine ⟨?_, ?_⟩
  all_goals grobner

theorem mul_assoc (q r s : GaussInt) : (q.mul r).mul s = q.mul (r.mul s) := by
  cases q; cases r; cases s
  simp [mul]
  refine ⟨?_, ?_⟩
  all_goals grobner

theorem left_distrib (q r s : GaussInt) : q.mul (r.add s) = (q.mul r).add (q.mul s) := by
  cases q; cases r; cases s
  simp [mul, add]
  refine ⟨?_, ?_⟩
  all_goals grobner

theorem norm_mul (q r : GaussInt) : (q.mul r).norm = q.norm * r.norm := by
  cases q; cases r
  simp [mul, norm]
  grobner

theorem conj_mul_self (q : GaussInt) : (q.mul q.conj).re = q.norm ∧ (q.mul q.conj).im = 0 := by
  cases q
  simp [mul, conj, norm]
  refine ⟨?_, ?_⟩
  all_goals grobner

end GaussInt

-- Split model of Z[i] / (p) once s^2 ≡ -1 and 2 is invertible.

def gaussCh1 (s : Int) (q : GaussInt) : Int := q.re + q.im * s
def gaussCh2 (s : Int) (q : GaussInt) : Int := q.re - q.im * s

theorem gauss_ch1_mul (s : Int) (q r : GaussInt) :
    gaussCh1 s (q.mul r) - gaussCh1 s q * gaussCh1 s r
      = -(s * s + 1) * (q.im * r.im) := by
  cases q; cases r
  simp [gaussCh1, GaussInt.mul]
  grobner

theorem gauss_ch2_mul (s : Int) (q r : GaussInt) :
    gaussCh2 s (q.mul r) - gaussCh2 s q * gaussCh2 s r
      = -(s * s + 1) * (q.im * r.im) := by
  cases q; cases r
  simp [gaussCh2, GaussInt.mul]
  grobner

theorem gauss_ch_add (s : Int) (q r : GaussInt) :
    gaussCh1 s (q.add r) = gaussCh1 s q + gaussCh1 s r ∧
    gaussCh2 s (q.add r) = gaussCh2 s q + gaussCh2 s r := by
  cases q; cases r
  simp [gaussCh1, gaussCh2, GaussInt.add]
  refine ⟨?_, ?_⟩
  all_goals grobner

theorem gauss_from_ch1 (s inv2 x y : Int) :
    inv2 * (x + y) + -(inv2 * s * (x - y)) * s - x
      = (inv2 * 2 - 1) * x - inv2 * (s * s + 1) * (x - y) := by
  grobner

theorem gauss_from_ch2 (s inv2 x y : Int) :
    inv2 * (x + y) - -(inv2 * s * (x - y)) * s - y
      = (inv2 * 2 - 1) * y + inv2 * (s * s + 1) * (x - y) := by
  grobner

theorem gauss_to_re (s inv2 : Int) (q : GaussInt) :
    inv2 * (gaussCh1 s q + gaussCh2 s q) - q.re = (inv2 * 2 - 1) * q.re := by
  cases q
  simp [gaussCh1, gaussCh2]
  grobner

theorem gauss_to_im (s inv2 : Int) (q : GaussInt) :
    (-(inv2 * s * (gaussCh1 s q - gaussCh2 s q))) - q.im
      = (inv2 * 2 - 1) * q.im - (inv2 * 2) * q.im * (s * s + 1) := by
  cases q
  simp [gaussCh1, gaussCh2]
  grobner

theorem gauss_eval_congr (p s a b : Int) :
    ((a % p) + (b % p) * s) % p = (a + b * s) % p := by
  calc
    ((a % p) + (b % p) * s) % p
        = ((a % p) % p + ((b % p) * s) % p) % p := by rw [Int.add_emod]
    _ = (a % p + (b * s) % p) % p := by
          rw [Int.emod_emod, emod_mul_right_congr (c := s) (Int.emod_emod b p)]
    _ = (a + b * s) % p := by rw [← Int.add_emod]

theorem gauss_eval_sub_congr (p s a b : Int) :
    ((a % p) - (b % p) * s) % p = (a - b * s) % p := by
  calc
    ((a % p) - (b % p) * s) % p
        = ((a % p) % p - ((b % p) * s) % p) % p := by rw [Int.sub_emod]
    _ = (a % p - (b * s) % p) % p := by
          rw [Int.emod_emod, emod_mul_right_congr (c := s) (Int.emod_emod b p)]
    _ = (a - b * s) % p := by rw [← Int.sub_emod]

namespace GaussSplit

def toSplit (p s : Int) (q : GaussInt) : Int × Int :=
  (gaussCh1 s q % p, gaussCh2 s q % p)

def fromSplit (p s inv2 x y : Int) : GaussInt where
  re := (inv2 * (x + y)) % p
  im := (-(inv2 * s * (x - y))) % p

theorem toSplit_add (p s : Int) (q r : GaussInt) :
    (toSplit p s (q.add r)).1 = ((toSplit p s q).1 + (toSplit p s r).1) % p ∧
    (toSplit p s (q.add r)).2 = ((toSplit p s q).2 + (toSplit p s r).2) % p := by
  have h := gauss_ch_add s q r
  constructor
  · simp [toSplit, h.1, Int.add_emod]
  · simp [toSplit, h.2, Int.add_emod]

theorem toSplit_one (p s : Int) :
    (toSplit p s GaussInt.one).1 = (1 : Int) % p ∧
    (toSplit p s GaussInt.one).2 = (1 : Int) % p := by
  have h1 : gaussCh1 s GaussInt.one = 1 := by simp [gaussCh1, GaussInt.one]
  have h2 : gaussCh2 s GaussInt.one = 1 := by simp [gaussCh2, GaussInt.one]
  simp [toSplit, h1, h2]

theorem toSplit_mul (p s : Int) (q r : GaussInt) (hs : (s * s + 1) % p = 0) :
    (toSplit p s (q.mul r)).1 = ((toSplit p s q).1 * (toSplit p s r).1) % p ∧
    (toSplit p s (q.mul r)).2 = ((toSplit p s q).2 * (toSplit p s r).2) % p := by
  obtain ⟨k, hk⟩ := emod_zero_elim hs
  have h1 := gauss_ch1_mul s q r
  have h2 := gauss_ch2_mul s q r
  have d1 : gaussCh1 s (q.mul r) - gaussCh1 s q * gaussCh1 s r
      = p * (-(k * (q.im * r.im))) := by rw [h1, hk]; grobner
  have d2 : gaussCh2 s (q.mul r) - gaussCh2 s q * gaussCh2 s r
      = p * (-(k * (q.im * r.im))) := by rw [h2, hk]; grobner
  have c1 := modEq_of_sub d1
  have c2 := modEq_of_sub d2
  constructor
  · simp only [toSplit]
    rw [← Int.mul_emod]
    exact c1
  · simp only [toSplit]
    rw [← Int.mul_emod]
    exact c2

theorem fromSplit_toSplit (p s inv2 x y : Int)
    (hs : (s * s + 1) % p = 0) (h2 : (inv2 * 2 - 1) % p = 0) :
    (toSplit p s (fromSplit p s inv2 x y)).1 = x % p ∧
    (toSplit p s (fromSplit p s inv2 x y)).2 = y % p := by
  obtain ⟨k, hk⟩ := emod_zero_elim hs
  obtain ⟨m, hm⟩ := emod_zero_elim h2
  have id1 := gauss_from_ch1 s inv2 x y
  have id2 := gauss_from_ch2 s inv2 x y
  have d1 :
      inv2 * (x + y) + -(inv2 * s * (x - y)) * s - x
        = p * (m * x - inv2 * k * (x - y)) := by
    rw [id1, hk, hm]; grobner
  have d2 :
      inv2 * (x + y) - -(inv2 * s * (x - y)) * s - y
        = p * (m * y + inv2 * k * (x - y)) := by
    rw [id2, hk, hm]; grobner
  have c1 := modEq_of_sub d1
  have c2 := modEq_of_sub d2
  have e1 := gauss_eval_congr p s (inv2 * (x + y)) (-(inv2 * s * (x - y)))
  have e2 := gauss_eval_sub_congr p s (inv2 * (x + y)) (-(inv2 * s * (x - y)))
  constructor
  · simp only [toSplit, fromSplit, gaussCh1]
    rw [e1]
    exact c1
  · simp only [toSplit, fromSplit, gaussCh2]
    rw [e2]
    exact c2

theorem toSplit_fromSplit (p s inv2 : Int) (q : GaussInt)
    (hs : (s * s + 1) % p = 0) (h2 : (inv2 * 2 - 1) % p = 0) :
    (fromSplit p s inv2 (toSplit p s q).1 (toSplit p s q).2).re = q.re % p ∧
    (fromSplit p s inv2 (toSplit p s q).1 (toSplit p s q).2).im = q.im % p := by
  obtain ⟨k, hk⟩ := emod_zero_elim hs
  obtain ⟨m, hm⟩ := emod_zero_elim h2
  have idr := gauss_to_re s inv2 q
  have idi := gauss_to_im s inv2 q
  have dr : inv2 * (gaussCh1 s q + gaussCh2 s q) - q.re = p * (m * q.re) := by
    rw [idr, hm]; grobner
  have di :
      (-(inv2 * s * (gaussCh1 s q - gaussCh2 s q))) - q.im
        = p * (m * q.im - (inv2 * 2) * q.im * k) := by
    rw [idi, hk, hm]; grobner
  have cr := modEq_of_sub dr
  have ci := modEq_of_sub di
  have hr :
      (inv2 * ((gaussCh1 s q % p) + (gaussCh2 s q % p))) % p
        = (inv2 * (gaussCh1 s q + gaussCh2 s q)) % p := mul_sum_mod p inv2 _ _
  have hi :
      (-(inv2 * s * ((gaussCh1 s q % p) - (gaussCh2 s q % p)))) % p
        = (-(inv2 * s * (gaussCh1 s q - gaussCh2 s q))) % p := by
    have hssub := mul_sub_mod p (inv2 * s) (gaussCh1 s q) (gaussCh2 s q)
    exact emod_neg_congr hssub
  constructor
  · simp only [fromSplit, toSplit]
    rw [hr]
    exact cr
  · simp only [fromSplit, toSplit]
    rw [hi]
    exact ci

end GaussSplit

theorem gauss_norm_split_prod (p s : Int) (q : GaussInt) (hs : (s * s + 1) % p = 0) :
    (gaussCh1 s q * gaussCh2 s q) % p = q.norm % p := by
  obtain ⟨k, hk⟩ := emod_zero_elim hs
  have hid : gaussCh1 s q * gaussCh2 s q - q.norm = -(s * s + 1) * (q.im * q.im) := by
    cases q
    simp [gaussCh1, gaussCh2, GaussInt.norm]
    grobner
  have h : gaussCh1 s q * gaussCh2 s q - q.norm = p * (-(k * (q.im * q.im))) := by
    rw [hid, hk]; grobner
  exact modEq_of_sub h

theorem gauss_split_idempotent (p s inv2 : Int)
    (hs : (s * s + 1) % p = 0) (h2 : (inv2 * 2 - 1) % p = 0) :
    let a := inv2
    let b := -(inv2 * s)
    (a * a - b * b) % p = a % p ∧ (a * b + b * a) % p = b % p := by
  intro a b
  obtain ⟨k, hk⟩ := emod_zero_elim hs
  obtain ⟨m, hm⟩ := emod_zero_elim h2
  have hre : a * a - b * b - a
      = (s * s + 1) * (-(inv2 * inv2)) + (inv2 * 2 - 1) * inv2 := by
    simp [a, b]; grobner
  have him : a * b + b * a - b = (inv2 * 2 - 1) * (-(inv2 * s)) := by
    simp [a, b]; grobner
  have dre : a * a - b * b - a = p * ((-(inv2 * inv2)) * k + inv2 * m) := by
    rw [hre, hk, hm]; grobner
  have dim_ : a * b + b * a - b = p * ((-(inv2 * s)) * m) := by
    rw [him, hm]; grobner
  exact ⟨modEq_of_sub dre, modEq_of_sub dim_⟩

theorem gauss_channels_distinct (p s u : Int)
    (hu : (u * (2 * s) - 1) % p = 0) (hp : ((1 : Int) % p) ≠ 0) :
    (s - (-s)) % p ≠ 0 := by
  intro hzero
  have hdiff : s - -s = 2 * s := by grobner
  have h2 : (2 * s) % p = 0 := by simpa [hdiff] using hzero
  have hmul : (u * (2 * s)) % p = 0 := by
    rw [Int.mul_emod, h2, Int.mul_zero, Int.zero_emod]
  have hone : (u * (2 * s)) % p = (1 : Int) % p := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact hu
  exact hp (by rw [← hone, hmul])

-- Eisenstein integers

structure EisInt where
  a : Int
  b : Int
deriving DecidableEq

namespace EisInt

def zero : EisInt := { a := 0, b := 0 }
def one : EisInt := { a := 1, b := 0 }
def omega : EisInt := { a := 0, b := 1 }

def add (q r : EisInt) : EisInt where
  a := q.a + r.a
  b := q.b + r.b

def neg (q : EisInt) : EisInt where
  a := -q.a
  b := -q.b

/-- `(a + b ω)(c + d ω)` with `ω^2 = -1 - ω`. -/
def mul (q r : EisInt) : EisInt where
  a := q.a * r.a - q.b * r.b
  b := q.a * r.b + q.b * r.a - q.b * r.b

/-- Conjugate `a + b ω^2 = (a - b) - b ω`. -/
def conj (q : EisInt) : EisInt where
  a := q.a - q.b
  b := -q.b

def norm (q : EisInt) : Int := q.a * q.a - q.a * q.b + q.b * q.b

theorem omega_sq : omega.mul omega = one.neg.add omega.neg := by decide

theorem omega_cube : (omega.mul omega).mul omega = one := by decide

theorem mul_one (q : EisInt) : q.mul one = q := by
  cases q
  simp [mul, one]

theorem mul_comm (q r : EisInt) : q.mul r = r.mul q := by
  cases q; cases r
  simp [mul]
  refine ⟨?_, ?_⟩
  all_goals grobner

theorem mul_assoc (q r s : EisInt) : (q.mul r).mul s = q.mul (r.mul s) := by
  cases q; cases r; cases s
  simp [mul]
  refine ⟨?_, ?_⟩
  all_goals grobner

theorem left_distrib (q r s : EisInt) : q.mul (r.add s) = (q.mul r).add (q.mul s) := by
  cases q; cases r; cases s
  simp [mul, add]
  refine ⟨?_, ?_⟩
  all_goals grobner

theorem norm_mul (q r : EisInt) : (q.mul r).norm = q.norm * r.norm := by
  cases q; cases r
  simp [mul, norm]
  grobner

theorem conj_mul_self (q : EisInt) : (q.mul q.conj).a = q.norm ∧ (q.mul q.conj).b = 0 := by
  cases q
  simp [mul, conj, norm]
  refine ⟨?_, ?_⟩
  all_goals grobner

end EisInt

def eisCh1 (rho : Int) (q : EisInt) : Int := q.a + q.b * rho
def eisCh2 (rho : Int) (q : EisInt) : Int := q.a + q.b * (-1 - rho)

theorem eis_ch1_mul (rho : Int) (q r : EisInt) :
    eisCh1 rho (q.mul r) - eisCh1 rho q * eisCh1 rho r
      = -(rho * rho + rho + 1) * (q.b * r.b) := by
  cases q; cases r
  simp [eisCh1, EisInt.mul]
  grobner

theorem eis_ch2_mul (rho : Int) (q r : EisInt) :
    eisCh2 rho (q.mul r) - eisCh2 rho q * eisCh2 rho r
      = -(rho * rho + rho + 1) * (q.b * r.b) := by
  cases q; cases r
  simp [eisCh2, EisInt.mul]
  grobner

theorem eis_ch_add (rho : Int) (q r : EisInt) :
    eisCh1 rho (q.add r) = eisCh1 rho q + eisCh1 rho r ∧
    eisCh2 rho (q.add r) = eisCh2 rho q + eisCh2 rho r := by
  cases q; cases r
  simp [eisCh1, eisCh2, EisInt.add]
  refine ⟨?_, ?_⟩
  all_goals grobner

theorem eis_other_root (rho : Int) :
    (-1 - rho) * (-1 - rho) + (-1 - rho) + 1 = rho * rho + rho + 1 := by
  grobner

theorem eis_from_ch1 (rho invD x y : Int) :
    (x - (invD * (x - y)) * rho) + (invD * (x - y)) * rho - x = 0 := by
  grobner

theorem eis_from_ch2 (rho invD x y : Int) :
    (x - (invD * (x - y)) * rho) + (invD * (x - y)) * (-1 - rho) - y
      = -(invD * (2 * rho + 1) - 1) * (x - y) := by
  grobner

theorem eis_to_b (rho invD : Int) (q : EisInt) :
    invD * (eisCh1 rho q - eisCh2 rho q) - q.b
      = (invD * (2 * rho + 1) - 1) * q.b := by
  cases q
  simp [eisCh1, eisCh2]
  grobner

theorem eis_to_a (rho invD : Int) (q : EisInt) :
    eisCh1 rho q - invD * (eisCh1 rho q - eisCh2 rho q) * rho - q.a
      = -(invD * (2 * rho + 1) - 1) * q.b * rho := by
  cases q
  simp [eisCh1, eisCh2]
  grobner

namespace EisSplit

def toSplit (p rho : Int) (q : EisInt) : Int × Int :=
  (eisCh1 rho q % p, eisCh2 rho q % p)

def fromSplit (p rho invD x y : Int) : EisInt where
  a := (x - (invD * (x - y)) * rho) % p
  b := (invD * (x - y)) % p

theorem toSplit_add (p rho : Int) (q r : EisInt) :
    (toSplit p rho (q.add r)).1 = ((toSplit p rho q).1 + (toSplit p rho r).1) % p ∧
    (toSplit p rho (q.add r)).2 = ((toSplit p rho q).2 + (toSplit p rho r).2) % p := by
  have h := eis_ch_add rho q r
  constructor
  · simp [toSplit, h.1, Int.add_emod]
  · simp [toSplit, h.2, Int.add_emod]

theorem toSplit_mul (p rho : Int) (q r : EisInt) (hs : (rho * rho + rho + 1) % p = 0) :
    (toSplit p rho (q.mul r)).1 = ((toSplit p rho q).1 * (toSplit p rho r).1) % p ∧
    (toSplit p rho (q.mul r)).2 = ((toSplit p rho q).2 * (toSplit p rho r).2) % p := by
  obtain ⟨k, hk⟩ := emod_zero_elim hs
  have h1 := eis_ch1_mul rho q r
  have h2 := eis_ch2_mul rho q r
  have d1 : eisCh1 rho (q.mul r) - eisCh1 rho q * eisCh1 rho r
      = p * (-(k * (q.b * r.b))) := by rw [h1, hk]; grobner
  have d2 : eisCh2 rho (q.mul r) - eisCh2 rho q * eisCh2 rho r
      = p * (-(k * (q.b * r.b))) := by rw [h2, hk]; grobner
  constructor
  · simp only [toSplit]
    rw [← Int.mul_emod]
    exact modEq_of_sub d1
  · simp only [toSplit]
    rw [← Int.mul_emod]
    exact modEq_of_sub d2

theorem fromSplit_toSplit (p rho invD x y : Int) (hD : (invD * (2 * rho + 1) - 1) % p = 0) :
    (toSplit p rho (fromSplit p rho invD x y)).1 = x % p ∧
    (toSplit p rho (fromSplit p rho invD x y)).2 = y % p := by
  obtain ⟨m, hm⟩ := emod_zero_elim hD
  have id1 := eis_from_ch1 rho invD x y
  have id2 := eis_from_ch2 rho invD x y
  have d2 : (x - (invD * (x - y)) * rho) + (invD * (x - y)) * (-1 - rho) - y
      = p * (-(m * (x - y))) := by
    rw [id2, hm]; grobner
  have c1 : (x - (invD * (x - y)) * rho + (invD * (x - y)) * rho) % p = x % p := by
    have hz : (x - (invD * (x - y)) * rho + (invD * (x - y)) * rho) - x = p * 0 := by
      rw [id1]; grobner
    exact modEq_of_sub hz
  have c2 := modEq_of_sub d2
  have e1 := gauss_eval_congr p rho (x - (invD * (x - y)) * rho) (invD * (x - y))
  have e2 := gauss_eval_congr p (-1 - rho) (x - (invD * (x - y)) * rho) (invD * (x - y))
  constructor
  · simp only [toSplit, fromSplit, eisCh1]
    rw [e1]
    exact c1
  · simp only [toSplit, fromSplit, eisCh2]
    rw [e2]
    exact c2

theorem toSplit_fromSplit (p rho invD : Int) (q : EisInt)
    (hD : (invD * (2 * rho + 1) - 1) % p = 0) :
    (fromSplit p rho invD (toSplit p rho q).1 (toSplit p rho q).2).a = q.a % p ∧
    (fromSplit p rho invD (toSplit p rho q).1 (toSplit p rho q).2).b = q.b % p := by
  obtain ⟨m, hm⟩ := emod_zero_elim hD
  have idb := eis_to_b rho invD q
  have ida := eis_to_a rho invD q
  have db : invD * (eisCh1 rho q - eisCh2 rho q) - q.b = p * (m * q.b) := by
    rw [idb, hm]; grobner
  have da : eisCh1 rho q - invD * (eisCh1 rho q - eisCh2 rho q) * rho - q.a
      = p * (-(m * q.b * rho)) := by
    rw [ida, hm]; grobner
  have cb := modEq_of_sub db
  have ca := modEq_of_sub da
  have hb :
      (invD * ((eisCh1 rho q % p) - (eisCh2 rho q % p))) % p
        = (invD * (eisCh1 rho q - eisCh2 rho q)) % p := mul_sub_mod p invD _ _
  have ha :
      ((eisCh1 rho q % p) - (invD * ((eisCh1 rho q % p) - (eisCh2 rho q % p))) * rho) % p
        = (eisCh1 rho q - invD * (eisCh1 rho q - eisCh2 rho q) * rho) % p := by
    have hsub := mul_sub_mod p invD (eisCh1 rho q) (eisCh2 rho q)
    exact emod_sub_congr (Int.emod_emod _ p) (emod_mul_right_congr (c := rho) hsub)
  constructor
  · simp only [fromSplit, toSplit]
    rw [ha]
    exact ca
  · simp only [fromSplit, toSplit]
    rw [hb]
    exact cb

end EisSplit

theorem eis_norm_split_prod (p rho : Int) (q : EisInt) (hs : (rho * rho + rho + 1) % p = 0) :
    (eisCh1 rho q * eisCh2 rho q) % p = q.norm % p := by
  obtain ⟨k, hk⟩ := emod_zero_elim hs
  have hid : eisCh1 rho q * eisCh2 rho q - q.norm = -(rho * rho + rho + 1) * (q.b * q.b) := by
    cases q
    simp [eisCh1, eisCh2, EisInt.norm]
    grobner
  have h : eisCh1 rho q * eisCh2 rho q - q.norm = p * (-(k * (q.b * q.b))) := by
    rw [hid, hk]; grobner
  exact modEq_of_sub h

theorem eis_split_roots (p rho u : Int)
    (hs : (rho * rho + rho + 1) % p = 0)
    (hu : (u * (2 * rho + 1) - 1) % p = 0)
    (hp : ((1 : Int) % p) ≠ 0) :
    ((-1 - rho) * (-1 - rho) + (-1 - rho) + 1) % p = 0 ∧ (rho - (-1 - rho)) % p ≠ 0 := by
  constructor
  · rw [eis_other_root, hs]
  · intro hzero
    have hdiff : rho - (-1 - rho) = 2 * rho + 1 := by grobner
    have h2 : (2 * rho + 1) % p = 0 := by simpa [hdiff] using hzero
    have hmul : (u * (2 * rho + 1)) % p = 0 := by
      rw [Int.mul_emod, h2, Int.mul_zero, Int.zero_emod]
    have hone : (u * (2 * rho + 1)) % p = (1 : Int) % p := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact hu
    exact hp (by rw [← hone, hmul])

-- 2×2 integer matrices

structure Mat2Int where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
deriving DecidableEq

namespace Mat2Int

def mul (A B : Mat2Int) : Mat2Int where
  a00 := A.a00 * B.a00 + A.a01 * B.a10
  a01 := A.a00 * B.a01 + A.a01 * B.a11
  a10 := A.a10 * B.a00 + A.a11 * B.a10
  a11 := A.a10 * B.a01 + A.a11 * B.a11

def det (A : Mat2Int) : Int := A.a00 * A.a11 - A.a01 * A.a10

theorem mul_assoc (A B C : Mat2Int) : (A.mul B).mul C = A.mul (B.mul C) := by
  cases A; cases B; cases C
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals grobner

theorem det_mul (A B : Mat2Int) : (A.mul B).det = A.det * B.det := by
  cases A; cases B
  simp [mul, det]
  grobner

end Mat2Int

theorem mat_entry00_mod (p : Int) (A B : Mat2Int) :
    (A.a00 * B.a00 + A.a01 * B.a10) % p
      = ((A.a00 % p) * (B.a00 % p) + (A.a01 % p) * (B.a10 % p)) % p := by
  have h1 : (A.a00 * B.a00) % p = ((A.a00 % p) * (B.a00 % p)) % p := by rw [Int.mul_emod]
  have h2 : (A.a01 * B.a10) % p = ((A.a01 % p) * (B.a10 % p)) % p := by rw [Int.mul_emod]
  calc
    (A.a00 * B.a00 + A.a01 * B.a10) % p
        = ((A.a00 * B.a00) % p + (A.a01 * B.a10) % p) % p := by rw [Int.add_emod]
    _ = (((A.a00 % p) * (B.a00 % p)) % p + ((A.a01 % p) * (B.a10 % p)) % p) % p := by rw [h1, h2]
    _ = ((A.a00 % p) * (B.a00 % p) + (A.a01 % p) * (B.a10 % p)) % p := by rw [← Int.add_emod]

theorem mat_entry01_mod (p : Int) (A B : Mat2Int) :
    (A.a00 * B.a01 + A.a01 * B.a11) % p
      = ((A.a00 % p) * (B.a01 % p) + (A.a01 % p) * (B.a11 % p)) % p := by
  have h1 : (A.a00 * B.a01) % p = ((A.a00 % p) * (B.a01 % p)) % p := by rw [Int.mul_emod]
  have h2 : (A.a01 * B.a11) % p = ((A.a01 % p) * (B.a11 % p)) % p := by rw [Int.mul_emod]
  calc
    (A.a00 * B.a01 + A.a01 * B.a11) % p
        = ((A.a00 * B.a01) % p + (A.a01 * B.a11) % p) % p := by rw [Int.add_emod]
    _ = (((A.a00 % p) * (B.a01 % p)) % p + ((A.a01 % p) * (B.a11 % p)) % p) % p := by rw [h1, h2]
    _ = ((A.a00 % p) * (B.a01 % p) + (A.a01 % p) * (B.a11 % p)) % p := by rw [← Int.add_emod]

theorem mat_entry10_mod (p : Int) (A B : Mat2Int) :
    (A.a10 * B.a00 + A.a11 * B.a10) % p
      = ((A.a10 % p) * (B.a00 % p) + (A.a11 % p) * (B.a10 % p)) % p := by
  have h1 : (A.a10 * B.a00) % p = ((A.a10 % p) * (B.a00 % p)) % p := by rw [Int.mul_emod]
  have h2 : (A.a11 * B.a10) % p = ((A.a11 % p) * (B.a10 % p)) % p := by rw [Int.mul_emod]
  calc
    (A.a10 * B.a00 + A.a11 * B.a10) % p
        = ((A.a10 * B.a00) % p + (A.a11 * B.a10) % p) % p := by rw [Int.add_emod]
    _ = (((A.a10 % p) * (B.a00 % p)) % p + ((A.a11 % p) * (B.a10 % p)) % p) % p := by rw [h1, h2]
    _ = ((A.a10 % p) * (B.a00 % p) + (A.a11 % p) * (B.a10 % p)) % p := by rw [← Int.add_emod]

theorem mat_entry11_mod (p : Int) (A B : Mat2Int) :
    (A.a10 * B.a01 + A.a11 * B.a11) % p
      = ((A.a10 % p) * (B.a01 % p) + (A.a11 % p) * (B.a11 % p)) % p := by
  have h1 : (A.a10 * B.a01) % p = ((A.a10 % p) * (B.a01 % p)) % p := by rw [Int.mul_emod]
  have h2 : (A.a11 * B.a11) % p = ((A.a11 % p) * (B.a11 % p)) % p := by rw [Int.mul_emod]
  calc
    (A.a10 * B.a01 + A.a11 * B.a11) % p
        = ((A.a10 * B.a01) % p + (A.a11 * B.a11) % p) % p := by rw [Int.add_emod]
    _ = (((A.a10 % p) * (B.a01 % p)) % p + ((A.a11 % p) * (B.a11 % p)) % p) % p := by rw [h1, h2]
    _ = ((A.a10 % p) * (B.a01 % p) + (A.a11 % p) * (B.a11 % p)) % p := by rw [← Int.add_emod]

-- Lipschitz quaternions

structure QuatInt where
  w : Int
  x : Int
  y : Int
  z : Int
deriving DecidableEq

namespace QuatInt

def zero : QuatInt := { w := 0, x := 0, y := 0, z := 0 }
def one : QuatInt := { w := 1, x := 0, y := 0, z := 0 }
def i : QuatInt := { w := 0, x := 1, y := 0, z := 0 }
def j : QuatInt := { w := 0, x := 0, y := 1, z := 0 }
def k : QuatInt := { w := 0, x := 0, y := 0, z := 1 }

def add (q r : QuatInt) : QuatInt where
  w := q.w + r.w
  x := q.x + r.x
  y := q.y + r.y
  z := q.z + r.z

def neg (q : QuatInt) : QuatInt where
  w := -q.w
  x := -q.x
  y := -q.y
  z := -q.z

def mul (q r : QuatInt) : QuatInt where
  w := q.w * r.w - q.x * r.x - q.y * r.y - q.z * r.z
  x := q.w * r.x + q.x * r.w + q.y * r.z - q.z * r.y
  y := q.w * r.y - q.x * r.z + q.y * r.w + q.z * r.x
  z := q.w * r.z + q.x * r.y - q.y * r.x + q.z * r.w

def conj (q : QuatInt) : QuatInt where
  w := q.w
  x := -q.x
  y := -q.y
  z := -q.z

def norm (q : QuatInt) : Int := q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

theorem i_sq : i.mul i = one.neg := by decide
theorem j_sq : j.mul j = one.neg := by decide
theorem k_sq : k.mul k = one.neg := by decide
theorem ij : i.mul j = k := by decide
theorem ji : j.mul i = k.neg := by decide

theorem ij_ne_ji : i.mul j ≠ j.mul i := by decide

theorem jk : j.mul k = i := by decide

theorem mul_one (q : QuatInt) : q.mul one = q := by
  cases q
  simp [mul, one]

theorem one_mul (q : QuatInt) : one.mul q = q := by
  cases q
  simp [mul, one]

theorem mul_assoc (q r s : QuatInt) : (q.mul r).mul s = q.mul (r.mul s) := by
  cases q; cases r; cases s
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals grobner

theorem left_distrib (q r s : QuatInt) : q.mul (r.add s) = (q.mul r).add (q.mul s) := by
  cases q; cases r; cases s
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals grobner

theorem right_distrib (q r s : QuatInt) : (r.add s).mul q = (r.mul q).add (s.mul q) := by
  cases q; cases r; cases s
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals grobner

/-- Euler's four-square identity. -/
theorem norm_mul (q r : QuatInt) : (q.mul r).norm = q.norm * r.norm := by
  cases q; cases r
  simp [mul, norm]
  grobner

theorem conj_mul_self (q : QuatInt) :
    (q.mul q.conj).w = q.norm ∧ (q.mul q.conj).x = 0 ∧
    (q.mul q.conj).y = 0 ∧ (q.mul q.conj).z = 0 := by
  cases q
  simp [mul, conj, norm]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals grobner

end QuatInt

/-
Wedderburn coordinates. With `a^2 + b^2 ≡ -1`,
`w + x i + y j + z k` maps to
`[[w + a x - b z, b x + y + a z], [b x - y + a z, w - a x + b z]]`.
-/

def quatMat00 (a b : Int) (q : QuatInt) : Int := q.w + a * q.x - b * q.z
def quatMat01 (a b : Int) (q : QuatInt) : Int := b * q.x + q.y + a * q.z
def quatMat10 (a b : Int) (q : QuatInt) : Int := b * q.x - q.y + a * q.z
def quatMat11 (a b : Int) (q : QuatInt) : Int := q.w - a * q.x + b * q.z

def quatToMat2 (p a b : Int) (q : QuatInt) : Mat2Int where
  a00 := quatMat00 a b q % p
  a01 := quatMat01 a b q % p
  a10 := quatMat10 a b q % p
  a11 := quatMat11 a b q % p

def mat2ToQuat (p a b inv2 : Int) (m : Mat2Int) : QuatInt where
  w := (inv2 * (m.a00 + m.a11)) % p
  x := (-(a * (inv2 * (m.a00 - m.a11)) + b * (inv2 * (m.a01 + m.a10)))) % p
  y := (inv2 * (m.a01 - m.a10)) % p
  z := (b * (inv2 * (m.a00 - m.a11)) - a * (inv2 * (m.a01 + m.a10))) % p

theorem quatMat_mul_00 (a b : Int) (q r : QuatInt) :
    quatMat00 a b (q.mul r)
        - (quatMat00 a b q * quatMat00 a b r + quatMat01 a b q * quatMat10 a b r)
      = -(a * a + b * b + 1) * (q.x * r.x + q.z * r.z) := by
  cases q; cases r
  simp [quatMat00, quatMat01, quatMat10, QuatInt.mul]
  grobner

theorem quatMat_mul_01 (a b : Int) (q r : QuatInt) :
    quatMat01 a b (q.mul r)
        - (quatMat00 a b q * quatMat01 a b r + quatMat01 a b q * quatMat11 a b r)
      = -(a * a + b * b + 1) * (q.x * r.z - q.z * r.x) := by
  cases q; cases r
  simp [quatMat00, quatMat01, quatMat11, QuatInt.mul]
  grobner

theorem quatMat_mul_10 (a b : Int) (q r : QuatInt) :
    quatMat10 a b (q.mul r)
        - (quatMat10 a b q * quatMat00 a b r + quatMat11 a b q * quatMat10 a b r)
      = -(a * a + b * b + 1) * (q.z * r.x - q.x * r.z) := by
  cases q; cases r
  simp [quatMat00, quatMat10, quatMat11, QuatInt.mul]
  grobner

theorem quatMat_mul_11 (a b : Int) (q r : QuatInt) :
    quatMat11 a b (q.mul r)
        - (quatMat10 a b q * quatMat01 a b r + quatMat11 a b q * quatMat11 a b r)
      = -(a * a + b * b + 1) * (q.x * r.x + q.z * r.z) := by
  cases q; cases r
  simp [quatMat01, quatMat10, quatMat11, QuatInt.mul]
  grobner

theorem quatToMat2_mul (p a b : Int) (q r : QuatInt) (hab : (a * a + b * b + 1) % p = 0) :
    (quatToMat2 p a b (q.mul r)).a00
        = ((quatToMat2 p a b q).mul (quatToMat2 p a b r)).a00 % p ∧
    (quatToMat2 p a b (q.mul r)).a01
        = ((quatToMat2 p a b q).mul (quatToMat2 p a b r)).a01 % p ∧
    (quatToMat2 p a b (q.mul r)).a10
        = ((quatToMat2 p a b q).mul (quatToMat2 p a b r)).a10 % p ∧
    (quatToMat2 p a b (q.mul r)).a11
        = ((quatToMat2 p a b q).mul (quatToMat2 p a b r)).a11 % p := by
  obtain ⟨k, hk⟩ := emod_zero_elim hab
  have d00 : quatMat00 a b (q.mul r)
      - (quatMat00 a b q * quatMat00 a b r + quatMat01 a b q * quatMat10 a b r)
      = p * (-(k * (q.x * r.x + q.z * r.z))) := by rw [quatMat_mul_00, hk]; grobner
  have d01 : quatMat01 a b (q.mul r)
      - (quatMat00 a b q * quatMat01 a b r + quatMat01 a b q * quatMat11 a b r)
      = p * (-(k * (q.x * r.z - q.z * r.x))) := by rw [quatMat_mul_01, hk]; grobner
  have d10 : quatMat10 a b (q.mul r)
      - (quatMat10 a b q * quatMat00 a b r + quatMat11 a b q * quatMat10 a b r)
      = p * (-(k * (q.z * r.x - q.x * r.z))) := by rw [quatMat_mul_10, hk]; grobner
  have d11 : quatMat11 a b (q.mul r)
      - (quatMat10 a b q * quatMat01 a b r + quatMat11 a b q * quatMat11 a b r)
      = p * (-(k * (q.x * r.x + q.z * r.z))) := by rw [quatMat_mul_11, hk]; grobner
  have c00 := modEq_of_sub d00
  have c01 := modEq_of_sub d01
  have c10 := modEq_of_sub d10
  have c11 := modEq_of_sub d11
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [quatToMat2, Mat2Int.mul]
    rw [c00]
    exact (mat_entry00_mod p
      { a00 := quatMat00 a b q, a01 := quatMat01 a b q, a10 := quatMat10 a b q, a11 := quatMat11 a b q }
      { a00 := quatMat00 a b r, a01 := quatMat01 a b r, a10 := quatMat10 a b r, a11 := quatMat11 a b r })
  · simp only [quatToMat2, Mat2Int.mul]
    rw [c01]
    exact (mat_entry01_mod p
      { a00 := quatMat00 a b q, a01 := quatMat01 a b q, a10 := quatMat10 a b q, a11 := quatMat11 a b q }
      { a00 := quatMat00 a b r, a01 := quatMat01 a b r, a10 := quatMat10 a b r, a11 := quatMat11 a b r })
  · simp only [quatToMat2, Mat2Int.mul]
    rw [c10]
    exact (mat_entry10_mod p
      { a00 := quatMat00 a b q, a01 := quatMat01 a b q, a10 := quatMat10 a b q, a11 := quatMat11 a b q }
      { a00 := quatMat00 a b r, a01 := quatMat01 a b r, a10 := quatMat10 a b r, a11 := quatMat11 a b r })
  · simp only [quatToMat2, Mat2Int.mul]
    rw [c11]
    exact (mat_entry11_mod p
      { a00 := quatMat00 a b q, a01 := quatMat01 a b q, a10 := quatMat10 a b q, a11 := quatMat11 a b q }
      { a00 := quatMat00 a b r, a01 := quatMat01 a b r, a10 := quatMat10 a b r, a11 := quatMat11 a b r })

theorem quat_round_w (a b inv2 : Int) (q : QuatInt) :
    inv2 * (quatMat00 a b q + quatMat11 a b q) - q.w = (inv2 * 2 - 1) * q.w := by
  cases q
  simp [quatMat00, quatMat11]
  grobner

theorem quat_round_y (a b inv2 : Int) (q : QuatInt) :
    inv2 * (quatMat01 a b q - quatMat10 a b q) - q.y = (inv2 * 2 - 1) * q.y := by
  cases q
  simp [quatMat01, quatMat10]
  grobner

theorem quat_round_x (a b inv2 : Int) (q : QuatInt) :
    (-(a * (inv2 * (quatMat00 a b q - quatMat11 a b q))
        + b * (inv2 * (quatMat01 a b q + quatMat10 a b q)))) - q.x
      = -(inv2 * 2) * (a * a + b * b + 1) * q.x + (inv2 * 2 - 1) * q.x := by
  cases q
  simp [quatMat00, quatMat01, quatMat10, quatMat11]
  grobner

theorem quat_round_z (a b inv2 : Int) (q : QuatInt) :
    (b * (inv2 * (quatMat00 a b q - quatMat11 a b q))
        - a * (inv2 * (quatMat01 a b q + quatMat10 a b q))) - q.z
      = -(inv2 * 2) * (a * a + b * b + 1) * q.z + (inv2 * 2 - 1) * q.z := by
  cases q
  simp [quatMat00, quatMat01, quatMat10, quatMat11]
  grobner

theorem mat_round_a00 (a b inv2 A B C D : Int) :
    (inv2 * (A + D)
        + a * (-(a * (inv2 * (A - D)) + b * (inv2 * (B + C))))
        - b * (b * (inv2 * (A - D)) - a * (inv2 * (B + C)))) - A
      = (inv2 * 2 - 1) * A - (a * a + b * b + 1) * (inv2 * (A - D)) := by
  grobner

theorem mat_round_a11 (a b inv2 A B C D : Int) :
    (inv2 * (A + D)
        - a * (-(a * (inv2 * (A - D)) + b * (inv2 * (B + C))))
        + b * (b * (inv2 * (A - D)) - a * (inv2 * (B + C)))) - D
      = (inv2 * 2 - 1) * D + (a * a + b * b + 1) * (inv2 * (A - D)) := by
  grobner

theorem mat_round_a01 (a b inv2 A B C D : Int) :
    (b * (-(a * (inv2 * (A - D)) + b * (inv2 * (B + C))))
        + inv2 * (B - C)
        + a * (b * (inv2 * (A - D)) - a * (inv2 * (B + C)))) - B
      = (inv2 * 2 - 1) * B - (a * a + b * b + 1) * (inv2 * (B + C)) := by
  grobner

theorem mat_round_a10 (a b inv2 A B C D : Int) :
    (b * (-(a * (inv2 * (A - D)) + b * (inv2 * (B + C))))
        - inv2 * (B - C)
        + a * (b * (inv2 * (A - D)) - a * (inv2 * (B + C)))) - C
      = (inv2 * 2 - 1) * C - (a * a + b * b + 1) * (inv2 * (B + C)) := by
  grobner

theorem quat_det_identity (a b : Int) (q : QuatInt) :
    quatMat00 a b q * quatMat11 a b q - quatMat01 a b q * quatMat10 a b q - q.norm
      = -(a * a + b * b + 1) * (q.x * q.x + q.z * q.z) := by
  cases q
  simp [quatMat00, quatMat01, quatMat10, quatMat11, QuatInt.norm]
  grobner

theorem mat2ToQuat_quatToMat2 (p a b inv2 : Int) (q : QuatInt)
    (hab : (a * a + b * b + 1) % p = 0) (h2 : (inv2 * 2 - 1) % p = 0) :
    (mat2ToQuat p a b inv2 (quatToMat2 p a b q)).w = q.w % p ∧
    (mat2ToQuat p a b inv2 (quatToMat2 p a b q)).x = q.x % p ∧
    (mat2ToQuat p a b inv2 (quatToMat2 p a b q)).y = q.y % p ∧
    (mat2ToQuat p a b inv2 (quatToMat2 p a b q)).z = q.z % p := by
  obtain ⟨k, hk⟩ := emod_zero_elim hab
  obtain ⟨m, hm⟩ := emod_zero_elim h2
  have dw : inv2 * (quatMat00 a b q + quatMat11 a b q) - q.w = p * (m * q.w) := by
    rw [quat_round_w a b inv2 q, hm]; grobner
  have dy : inv2 * (quatMat01 a b q - quatMat10 a b q) - q.y = p * (m * q.y) := by
    rw [quat_round_y a b inv2 q, hm]; grobner
  have dx : (-(a * (inv2 * (quatMat00 a b q - quatMat11 a b q))
        + b * (inv2 * (quatMat01 a b q + quatMat10 a b q)))) - q.x
      = p * (-(inv2 * 2) * k * q.x + m * q.x) := by
    rw [quat_round_x a b inv2 q, hk, hm]; grobner
  have dz : (b * (inv2 * (quatMat00 a b q - quatMat11 a b q))
        - a * (inv2 * (quatMat01 a b q + quatMat10 a b q))) - q.z
      = p * (-(inv2 * 2) * k * q.z + m * q.z) := by
    rw [quat_round_z a b inv2 q, hk, hm]; grobner
  have cw := modEq_of_sub dw
  have cy := modEq_of_sub dy
  have cx := modEq_of_sub dx
  have cz := modEq_of_sub dz
  have hw :
      (inv2 * ((quatMat00 a b q % p) + (quatMat11 a b q % p))) % p
        = (inv2 * (quatMat00 a b q + quatMat11 a b q)) % p := mul_sum_mod p inv2 _ _
  have hy :
      (inv2 * ((quatMat01 a b q % p) - (quatMat10 a b q % p))) % p
        = (inv2 * (quatMat01 a b q - quatMat10 a b q)) % p := mul_sub_mod p inv2 _ _
  have hp1 := mul_sub_mod p inv2 (quatMat00 a b q) (quatMat11 a b q)
  have hp2 := mul_sum_mod p inv2 (quatMat01 a b q) (quatMat10 a b q)
  have hx :
      (-(a * (inv2 * ((quatMat00 a b q % p) - (quatMat11 a b q % p)))
          + b * (inv2 * ((quatMat01 a b q % p) + (quatMat10 a b q % p))))) % p
        = (-(a * (inv2 * (quatMat00 a b q - quatMat11 a b q))
            + b * (inv2 * (quatMat01 a b q + quatMat10 a b q)))) % p := by
    have hpa := emod_mul_left_congr (c := a) hp1
    have hpb := emod_mul_left_congr (c := b) hp2
    have hsum := emod_add_congr hpa hpb
    exact emod_neg_congr hsum
  have hz :
      (b * (inv2 * ((quatMat00 a b q % p) - (quatMat11 a b q % p)))
          - a * (inv2 * ((quatMat01 a b q % p) + (quatMat10 a b q % p)))) % p
        = (b * (inv2 * (quatMat00 a b q - quatMat11 a b q))
            - a * (inv2 * (quatMat01 a b q + quatMat10 a b q))) % p := by
    have hpb := emod_mul_left_congr (c := b) hp1
    have hpa := emod_mul_left_congr (c := a) hp2
    exact emod_sub_congr hpb hpa
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mat2ToQuat, quatToMat2]; rw [hw]; exact cw
  · simp only [mat2ToQuat, quatToMat2]; rw [hx]; exact cx
  · simp only [mat2ToQuat, quatToMat2]; rw [hy]; exact cy
  · simp only [mat2ToQuat, quatToMat2]; rw [hz]; exact cz

theorem lin3_mod (p a b w x z : Int) :
    ((w % p) + a * (x % p) - b * (z % p)) % p = (w + a * x - b * z) % p := by
  have hx : (a * (x % p)) % p = (a * x) % p := emod_mul_left_congr (Int.emod_emod x p)
  have hz : (b * (z % p)) % p = (b * z) % p := emod_mul_left_congr (Int.emod_emod z p)
  have hadd : ((w % p) + a * (x % p)) % p = (w + a * x) % p := by
    calc
      ((w % p) + a * (x % p)) % p
          = (((w % p) % p) + (a * (x % p)) % p) % p := by rw [Int.add_emod]
      _ = (w % p + (a * x) % p) % p := by rw [Int.emod_emod, hx]
      _ = (w + a * x) % p := by rw [← Int.add_emod]
  exact emod_sub_congr hadd hz

theorem lin3_conj_mod (p a b w x z : Int) :
    ((w % p) - a * (x % p) + b * (z % p)) % p = (w - a * x + b * z) % p := by
  have hx : (a * (x % p)) % p = (a * x) % p := emod_mul_left_congr (Int.emod_emod x p)
  have hz : (b * (z % p)) % p = (b * z) % p := emod_mul_left_congr (Int.emod_emod z p)
  have hsub : ((w % p) - a * (x % p)) % p = (w - a * x) % p := by
    calc
      ((w % p) - a * (x % p)) % p
          = (((w % p) % p) - (a * (x % p)) % p) % p := by rw [Int.sub_emod]
      _ = (w % p - (a * x) % p) % p := by rw [Int.emod_emod, hx]
      _ = (w - a * x) % p := by rw [← Int.sub_emod]
  exact emod_add_congr hsub hz

theorem lin_yxz_mod (p a b x y z : Int) :
    (b * (x % p) + (y % p) + a * (z % p)) % p = (b * x + y + a * z) % p := by
  have hx : (b * (x % p)) % p = (b * x) % p := emod_mul_left_congr (Int.emod_emod x p)
  have hz : (a * (z % p)) % p = (a * z) % p := emod_mul_left_congr (Int.emod_emod z p)
  calc
    (b * (x % p) + (y % p) + a * (z % p)) % p
        = ((b * (x % p) + (y % p)) % p + (a * (z % p)) % p) % p := by
          rw [Int.add_emod (b * (x % p) + (y % p))]
    _ = (((b * (x % p)) % p + (y % p) % p) % p + (a * (z % p)) % p) % p := by
          rw [Int.add_emod (b * (x % p))]
    _ = (((b * x) % p + (y % p)) % p + (a * z) % p) % p := by
          rw [hx, Int.emod_emod y p, hz]
    _ = ((b * x + y) % p + (a * z) % p) % p := by
          rw [← Int.add_emod (b * x) y p]
    _ = (b * x + y + a * z) % p := by
          rw [← Int.add_emod (b * x + y) (a * z) p]

theorem lin_xmyz_mod (p a b x y z : Int) :
    (b * (x % p) - (y % p) + a * (z % p)) % p = (b * x - y + a * z) % p := by
  have hx : (b * (x % p)) % p = (b * x) % p := emod_mul_left_congr (Int.emod_emod x p)
  have hz : (a * (z % p)) % p = (a * z) % p := emod_mul_left_congr (Int.emod_emod z p)
  have hsub : (b * (x % p) - (y % p)) % p = (b * x - y) % p := by
    calc
      (b * (x % p) - (y % p)) % p
          = ((b * (x % p)) % p - ((y % p) % p)) % p := by rw [Int.sub_emod]
      _ = ((b * x) % p - (y % p)) % p := by rw [hx, Int.emod_emod]
      _ = (b * x - y) % p := by rw [← Int.sub_emod]
  exact emod_add_congr hsub hz

theorem det_entry_mod (p a00 a01 a10 a11 : Int) :
    ((a00 % p) * (a11 % p) - (a01 % p) * (a10 % p)) % p
      = (a00 * a11 - a01 * a10) % p := by
  have h1 : ((a00 % p) * (a11 % p)) % p = (a00 * a11) % p := by rw [← Int.mul_emod]
  have h2 : ((a01 % p) * (a10 % p)) % p = (a01 * a10) % p := by rw [← Int.mul_emod]
  exact emod_sub_congr h1 h2

theorem quatToMat2_mat2ToQuat (p a b inv2 : Int) (m : Mat2Int)
    (hab : (a * a + b * b + 1) % p = 0) (h2 : (inv2 * 2 - 1) % p = 0) :
    (quatToMat2 p a b (mat2ToQuat p a b inv2 m)).a00 = m.a00 % p ∧
    (quatToMat2 p a b (mat2ToQuat p a b inv2 m)).a01 = m.a01 % p ∧
    (quatToMat2 p a b (mat2ToQuat p a b inv2 m)).a10 = m.a10 % p ∧
    (quatToMat2 p a b (mat2ToQuat p a b inv2 m)).a11 = m.a11 % p := by
  obtain ⟨k, hk⟩ := emod_zero_elim hab
  obtain ⟨t, ht⟩ := emod_zero_elim h2
  let A := m.a00
  let B := m.a01
  let C := m.a10
  let D := m.a11
  have d00 := mat_round_a00 a b inv2 A B C D
  have d11 := mat_round_a11 a b inv2 A B C D
  have d01 := mat_round_a01 a b inv2 A B C D
  have d10 := mat_round_a10 a b inv2 A B C D
  have e00 :
      (inv2 * (A + D) + a * (-(a * (inv2 * (A - D)) + b * (inv2 * (B + C))))
          - b * (b * (inv2 * (A - D)) - a * (inv2 * (B + C)))) - A
        = p * (t * A - k * (inv2 * (A - D))) := by rw [d00, hk, ht]; grobner
  have e11 :
      (inv2 * (A + D) - a * (-(a * (inv2 * (A - D)) + b * (inv2 * (B + C))))
          + b * (b * (inv2 * (A - D)) - a * (inv2 * (B + C)))) - D
        = p * (t * D + k * (inv2 * (A - D))) := by rw [d11, hk, ht]; grobner
  have e01 :
      (b * (-(a * (inv2 * (A - D)) + b * (inv2 * (B + C)))) + inv2 * (B - C)
          + a * (b * (inv2 * (A - D)) - a * (inv2 * (B + C)))) - B
        = p * (t * B - k * (inv2 * (B + C))) := by rw [d01, hk, ht]; grobner
  have e10 :
      (b * (-(a * (inv2 * (A - D)) + b * (inv2 * (B + C)))) - inv2 * (B - C)
          + a * (b * (inv2 * (A - D)) - a * (inv2 * (B + C)))) - C
        = p * (t * C - k * (inv2 * (B + C))) := by rw [d10, hk, ht]; grobner
  have c00 := modEq_of_sub e00
  have c11 := modEq_of_sub e11
  have c01 := modEq_of_sub e01
  have c10 := modEq_of_sub e10
  let rawW := inv2 * (A + D)
  let rawX := -(a * (inv2 * (A - D)) + b * (inv2 * (B + C)))
  let rawY := inv2 * (B - C)
  let rawZ := b * (inv2 * (A - D)) - a * (inv2 * (B + C))
  have hW : (mat2ToQuat p a b inv2 m).w = rawW % p := by
    simp [mat2ToQuat, rawW, A, D]
  have hX : (mat2ToQuat p a b inv2 m).x = rawX % p := by
    simp [mat2ToQuat, rawX, A, B, C, D]
  have hY : (mat2ToQuat p a b inv2 m).y = rawY % p := by
    simp [mat2ToQuat, rawY, B, C]
  have hZ : (mat2ToQuat p a b inv2 m).z = rawZ % p := by
    simp [mat2ToQuat, rawZ, A, B, C, D]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [quatToMat2, quatMat00]
    rw [hW, hX, hZ, lin3_mod]
    exact c00
  · simp only [quatToMat2, quatMat01]
    rw [hX, hY, hZ, lin_yxz_mod]
    exact c01
  · simp only [quatToMat2, quatMat10]
    rw [hX, hY, hZ, lin_xmyz_mod]
    exact c10
  · simp only [quatToMat2, quatMat11]
    rw [hW, hX, hZ, lin3_conj_mod]
    exact c11

theorem quatToMat2_det_eq_norm (p a b : Int) (q : QuatInt)
    (hab : (a * a + b * b + 1) % p = 0) :
    (quatToMat2 p a b q).det % p = q.norm % p := by
  obtain ⟨k, hk⟩ := emod_zero_elim hab
  have hid := quat_det_identity a b q
  have h : quatMat00 a b q * quatMat11 a b q - quatMat01 a b q * quatMat10 a b q - q.norm
      = p * (-(k * (q.x * q.x + q.z * q.z))) := by
    rw [hid, hk]; grobner
  have hc := modEq_of_sub h
  have hdet : (quatToMat2 p a b q).det % p
      = (quatMat00 a b q * quatMat11 a b q - quatMat01 a b q * quatMat10 a b q) % p := by
    simp only [Mat2Int.det, quatToMat2]
    exact det_entry_mod p _ _ _ _
  rw [hdet]
  exact hc

theorem quatToMat2_one (p a b : Int) :
    (quatToMat2 p a b QuatInt.one).a00 = (1 : Int) % p ∧
    (quatToMat2 p a b QuatInt.one).a01 = 0 % p ∧
    (quatToMat2 p a b QuatInt.one).a10 = 0 % p ∧
    (quatToMat2 p a b QuatInt.one).a11 = (1 : Int) % p := by
  have h00 : quatMat00 a b QuatInt.one = 1 := by simp [quatMat00, QuatInt.one]
  have h01 : quatMat01 a b QuatInt.one = 0 := by simp [quatMat01, QuatInt.one]
  have h10 : quatMat10 a b QuatInt.one = 0 := by simp [quatMat10, QuatInt.one]
  have h11 : quatMat11 a b QuatInt.one = 1 := by simp [quatMat11, QuatInt.one]
  simp [quatToMat2, h00, h01, h10, h11]

-- Hurwitz order, doubled coordinates: all four integers have the same parity.

structure Hurwitz where
  r : Int
  x : Int
  y : Int
  z : Int
  parity : r % 2 = x % 2 ∧ x % 2 = y % 2 ∧ y % 2 = z % 2

namespace Hurwitz

def sumSq (q : Hurwitz) : Int := q.r * q.r + q.x * q.x + q.y * q.y + q.z * q.z

def norm (q : Hurwitz) : Int := q.sumSq / 4

def rawW (q1 q2 : Hurwitz) : Int :=
  q1.r * q2.r - q1.x * q2.x - q1.y * q2.y - q1.z * q2.z

def rawX (q1 q2 : Hurwitz) : Int :=
  q1.r * q2.x + q1.x * q2.r + q1.y * q2.z - q1.z * q2.y

def rawY (q1 q2 : Hurwitz) : Int :=
  q1.r * q2.y - q1.x * q2.z + q1.y * q2.r + q1.z * q2.x

def rawZ (q1 q2 : Hurwitz) : Int :=
  q1.r * q2.z + q1.x * q2.y - q1.y * q2.x + q1.z * q2.r

end Hurwitz

private def halfW (r x y z e1 R X Y Z e2 : Int) : Int :=
  2 * (r * R - x * X - y * Y - z * Z) + e2 * (r - x - y - z) + e1 * (R - X - Y - Z) - e1 * e2

private def halfX (r x y z e1 R X Y Z e2 : Int) : Int :=
  2 * (r * X + x * R + y * Z - z * Y) + e2 * (r + x + y - z) + e1 * (R + X - Y + Z) + e1 * e2

private def halfY (r x y z e1 R X Y Z e2 : Int) : Int :=
  2 * (r * Y - x * Z + y * R + z * X) + e2 * (r - x + y + z) + e1 * (R + X + Y - Z) + e1 * e2

private def halfZ (r x y z e1 R X Y Z e2 : Int) : Int :=
  2 * (r * Z + x * Y - y * X + z * R) + e2 * (r + x - y + z) + e1 * (R - X + Y + Z) + e1 * e2

private def diffWX (r x y z e1 R X Y Z e2 : Int) : Int :=
  (r * R - x * X - y * Y - z * Z) - (r * X + x * R + y * Z - z * Y)
    - e2 * (x + y) - e1 * (X + Z) - e1 * e2

private def diffXY (r x y z e1 R X Y Z e2 : Int) : Int :=
  (r * X + x * R + y * Z - z * Y) - (r * Y - x * Z + y * R + z * X)
    + e2 * (x - z) + e1 * (Z - Y)

private def diffYZ (r x y z e1 R X Y Z e2 : Int) : Int :=
  (r * Y - x * Z + y * R + z * X) - (r * Z + x * Y - y * X + z * R)
    + e2 * (y - x) + e1 * (X - Z)

private theorem half_diff_wx (r x y z e1 R X Y Z e2 : Int) :
    halfW r x y z e1 R X Y Z e2 - halfX r x y z e1 R X Y Z e2
      = 2 * diffWX r x y z e1 R X Y Z e2 := by
  simp [halfW, halfX, diffWX]
  grobner

private theorem half_diff_xy (r x y z e1 R X Y Z e2 : Int) :
    halfX r x y z e1 R X Y Z e2 - halfY r x y z e1 R X Y Z e2
      = 2 * diffXY r x y z e1 R X Y Z e2 := by
  simp [halfX, halfY, diffXY]
  grobner

private theorem half_diff_yz (r x y z e1 R X Y Z e2 : Int) :
    halfY r x y z e1 R X Y Z e2 - halfZ r x y z e1 R X Y Z e2
      = 2 * diffYZ r x y z e1 R X Y Z e2 := by
  simp [halfY, halfZ, diffYZ]
  grobner

theorem hurwitz_add_closed (q1 q2 : Hurwitz) :
    (q1.r + q2.r) % 2 = (q1.x + q2.x) % 2 ∧
    (q1.x + q2.x) % 2 = (q1.y + q2.y) % 2 ∧
    (q1.y + q2.y) % 2 = (q1.z + q2.z) % 2 := by
  exact ⟨emod_add_congr q1.parity.1 q2.parity.1,
    emod_add_congr q1.parity.2.1 q2.parity.2.1,
    emod_add_congr q1.parity.2.2 q2.parity.2.2⟩

theorem hurwitz_neg_closed (q : Hurwitz) :
    (-q.r) % 2 = (-q.x) % 2 ∧ (-q.x) % 2 = (-q.y) % 2 ∧ (-q.y) % 2 = (-q.z) % 2 := by
  have hx : (-q.r) % 2 = (-q.x) % 2 := by
    calc
      (-q.r) % 2 = q.r % 2 := Int.neg_emod_two q.r
      _ = q.x % 2 := q.parity.1
      _ = (-q.x) % 2 := (Int.neg_emod_two q.x).symm
  have hy : (-q.x) % 2 = (-q.y) % 2 := by
    calc
      (-q.x) % 2 = q.x % 2 := Int.neg_emod_two q.x
      _ = q.y % 2 := q.parity.2.1
      _ = (-q.y) % 2 := (Int.neg_emod_two q.y).symm
  have hz : (-q.y) % 2 = (-q.z) % 2 := by
    calc
      (-q.y) % 2 = q.y % 2 := Int.neg_emod_two q.y
      _ = q.z % 2 := q.parity.2.2
      _ = (-q.z) % 2 := (Int.neg_emod_two q.z).symm
  exact ⟨hx, hy, hz⟩

theorem hurwitz_conj_closed (q : Hurwitz) :
    q.r % 2 = (-q.x) % 2 ∧ (-q.x) % 2 = (-q.y) % 2 ∧ (-q.y) % 2 = (-q.z) % 2 := by
  have hx : q.r % 2 = (-q.x) % 2 := by
    calc
      q.r % 2 = q.x % 2 := q.parity.1
      _ = (-q.x) % 2 := (Int.neg_emod_two q.x).symm
  have hy : (-q.x) % 2 = (-q.y) % 2 := by
    calc
      (-q.x) % 2 = q.x % 2 := Int.neg_emod_two q.x
      _ = q.y % 2 := q.parity.2.1
      _ = (-q.y) % 2 := (Int.neg_emod_two q.y).symm
  have hz : (-q.y) % 2 = (-q.z) % 2 := by
    calc
      (-q.y) % 2 = q.y % 2 := Int.neg_emod_two q.y
      _ = q.z % 2 := q.parity.2.2
      _ = (-q.z) % 2 := (Int.neg_emod_two q.z).symm
  exact ⟨hx, hy, hz⟩

private theorem sum4_emod_zero {n a b c d : Int}
    (ha : a % n = 0) (hb : b % n = 0) (hc : c % n = 0) (hd : d % n = 0) :
    (a + b + c + d) % n = 0 := by
  have hab : (a + b) % n = 0 := by
    rw [Int.add_emod, ha, hb, Int.zero_add, Int.zero_emod]
  have habc : (a + b + c) % n = 0 := by
    rw [Int.add_emod, hab, hc, Int.zero_add, Int.zero_emod]
  rw [Int.add_emod, habc, hd, Int.zero_add, Int.zero_emod]

theorem hurwitz_sumSq_emod_four (q : Hurwitz) : q.sumSq % 4 = 0 := by
  cases Int.emod_two_eq q.r with
  | inl he =>
      have hx : q.x % 2 = 0 := by rw [← q.parity.1]; exact he
      have hy : q.y % 2 = 0 := by rw [← q.parity.2.1]; exact hx
      have hz : q.z % 2 = 0 := by rw [← q.parity.2.2]; exact hy
      exact sum4_emod_zero (sq_emod_four_even q.r he) (sq_emod_four_even q.x hx)
        (sq_emod_four_even q.y hy) (sq_emod_four_even q.z hz)
  | inr ho =>
      have hx : q.x % 2 = 1 := by rw [← q.parity.1]; exact ho
      have hy : q.y % 2 = 1 := by rw [← q.parity.2.1]; exact hx
      have hz : q.z % 2 = 1 := by rw [← q.parity.2.2]; exact hy
      have hr := sq_emod_four_odd q.r ho
      have hx4 := sq_emod_four_odd q.x hx
      have hy4 := sq_emod_four_odd q.y hy
      have hz4 := sq_emod_four_odd q.z hz
      calc
        q.sumSq % 4
            = ((q.r * q.r + q.x * q.x) % 4 + (q.y * q.y + q.z * q.z) % 4) % 4 := by
              simp only [Hurwitz.sumSq]
              have hgrp : q.r * q.r + q.x * q.x + q.y * q.y + q.z * q.z =
                  (q.r * q.r + q.x * q.x) + (q.y * q.y + q.z * q.z) := by grobner
              rw [hgrp, Int.add_emod (q.r * q.r + q.x * q.x)]
        _ = (((q.r * q.r) % 4 + (q.x * q.x) % 4) % 4
              + ((q.y * q.y) % 4 + (q.z * q.z) % 4) % 4) % 4 := by
              rw [Int.add_emod (q.r * q.r), Int.add_emod (q.y * q.y)]
        _ = (((1 + 1) % 4) + ((1 + 1) % 4)) % 4 := by rw [hr, hx4, hy4, hz4]
        _ = 0 := by decide

theorem hurwitz_norm_exact (q : Hurwitz) : 4 * q.norm = q.sumSq := by
  simpa [Hurwitz.norm] using Int.mul_ediv_cancel_of_emod_eq_zero (hurwitz_sumSq_emod_four q)

theorem hurwitz_mul_closed (q1 q2 : Hurwitz) :
    Hurwitz.rawW q1 q2 % 2 = 0 ∧ Hurwitz.rawX q1 q2 % 2 = 0 ∧
    Hurwitz.rawY q1 q2 % 2 = 0 ∧ Hurwitz.rawZ q1 q2 % 2 = 0 ∧
    (Hurwitz.rawW q1 q2 / 2) % 2 = (Hurwitz.rawX q1 q2 / 2) % 2 ∧
    (Hurwitz.rawX q1 q2 / 2) % 2 = (Hurwitz.rawY q1 q2 / 2) % 2 ∧
    (Hurwitz.rawY q1 q2 / 2) % 2 = (Hurwitz.rawZ q1 q2 / 2) % 2 := by
  let e1 := q1.r % 2
  let e2 := q2.r % 2
  let r1 := q1.r / 2
  let x1 := q1.x / 2
  let y1 := q1.y / 2
  let z1 := q1.z / 2
  let r2 := q2.r / 2
  let x2 := q2.x / 2
  let y2 := q2.y / 2
  let z2 := q2.z / 2
  have hq1r : q1.r = 2 * r1 + e1 := by
    simpa [r1, e1] using (Int.mul_ediv_add_emod q1.r 2).symm
  have hx1m : q1.x % 2 = e1 := by simpa [e1] using q1.parity.1.symm
  have hy1m : q1.y % 2 = e1 := by simpa [hx1m] using q1.parity.2.1.symm
  have hz1m : q1.z % 2 = e1 := by simpa [hy1m] using q1.parity.2.2.symm
  have hq1x : q1.x = 2 * x1 + e1 := by simpa [x1, hx1m] using (Int.mul_ediv_add_emod q1.x 2).symm
  have hq1y : q1.y = 2 * y1 + e1 := by simpa [y1, hy1m] using (Int.mul_ediv_add_emod q1.y 2).symm
  have hq1z : q1.z = 2 * z1 + e1 := by simpa [z1, hz1m] using (Int.mul_ediv_add_emod q1.z 2).symm
  have hq2r : q2.r = 2 * r2 + e2 := by
    simpa [r2, e2] using (Int.mul_ediv_add_emod q2.r 2).symm
  have hx2m : q2.x % 2 = e2 := by simpa [e2] using q2.parity.1.symm
  have hy2m : q2.y % 2 = e2 := by simpa [hx2m] using q2.parity.2.1.symm
  have hz2m : q2.z % 2 = e2 := by simpa [hy2m] using q2.parity.2.2.symm
  have hq2x : q2.x = 2 * x2 + e2 := by simpa [x2, hx2m] using (Int.mul_ediv_add_emod q2.x 2).symm
  have hq2y : q2.y = 2 * y2 + e2 := by simpa [y2, hy2m] using (Int.mul_ediv_add_emod q2.y 2).symm
  have hq2z : q2.z = 2 * z2 + e2 := by simpa [z2, hz2m] using (Int.mul_ediv_add_emod q2.z 2).symm
  have hW : Hurwitz.rawW q1 q2 = 2 * halfW r1 x1 y1 z1 e1 r2 x2 y2 z2 e2 := by
    simp only [Hurwitz.rawW, halfW]
    rw [hq1r, hq1x, hq1y, hq1z, hq2r, hq2x, hq2y, hq2z]
    grobner
  have hX : Hurwitz.rawX q1 q2 = 2 * halfX r1 x1 y1 z1 e1 r2 x2 y2 z2 e2 := by
    simp only [Hurwitz.rawX, halfX]
    rw [hq1r, hq1x, hq1y, hq1z, hq2r, hq2x, hq2y, hq2z]
    grobner
  have hY : Hurwitz.rawY q1 q2 = 2 * halfY r1 x1 y1 z1 e1 r2 x2 y2 z2 e2 := by
    simp only [Hurwitz.rawY, halfY]
    rw [hq1r, hq1x, hq1y, hq1z, hq2r, hq2x, hq2y, hq2z]
    grobner
  have hZ : Hurwitz.rawZ q1 q2 = 2 * halfZ r1 x1 y1 z1 e1 r2 x2 y2 z2 e2 := by
    simp only [Hurwitz.rawZ, halfZ]
    rw [hq1r, hq1x, hq1y, hq1z, hq2r, hq2x, hq2y, hq2z]
    grobner
  have hWe : Hurwitz.rawW q1 q2 % 2 = 0 := by rw [hW]; exact Int.mul_emod_right 2 _
  have hXe : Hurwitz.rawX q1 q2 % 2 = 0 := by rw [hX]; exact Int.mul_emod_right 2 _
  have hYe : Hurwitz.rawY q1 q2 % 2 = 0 := by rw [hY]; exact Int.mul_emod_right 2 _
  have hZe : Hurwitz.rawZ q1 q2 % 2 = 0 := by rw [hZ]; exact Int.mul_emod_right 2 _
  have hWd : Hurwitz.rawW q1 q2 / 2 = halfW r1 x1 y1 z1 e1 r2 x2 y2 z2 e2 := by
    rw [hW]; exact Int.mul_ediv_cancel_left _ (by decide)
  have hXd : Hurwitz.rawX q1 q2 / 2 = halfX r1 x1 y1 z1 e1 r2 x2 y2 z2 e2 := by
    rw [hX]; exact Int.mul_ediv_cancel_left _ (by decide)
  have hYd : Hurwitz.rawY q1 q2 / 2 = halfY r1 x1 y1 z1 e1 r2 x2 y2 z2 e2 := by
    rw [hY]; exact Int.mul_ediv_cancel_left _ (by decide)
  have hZd : Hurwitz.rawZ q1 q2 / 2 = halfZ r1 x1 y1 z1 e1 r2 x2 y2 z2 e2 := by
    rw [hZ]; exact Int.mul_ediv_cancel_left _ (by decide)
  have hwx : (Hurwitz.rawW q1 q2 / 2) % 2 = (Hurwitz.rawX q1 q2 / 2) % 2 := by
    rw [hWd, hXd, Int.emod_eq_emod_iff_emod_sub_eq_zero, half_diff_wx]
    exact Int.mul_emod_right 2 _
  have hxy : (Hurwitz.rawX q1 q2 / 2) % 2 = (Hurwitz.rawY q1 q2 / 2) % 2 := by
    rw [hXd, hYd, Int.emod_eq_emod_iff_emod_sub_eq_zero, half_diff_xy]
    exact Int.mul_emod_right 2 _
  have hyz : (Hurwitz.rawY q1 q2 / 2) % 2 = (Hurwitz.rawZ q1 q2 / 2) % 2 := by
    rw [hYd, hZd, Int.emod_eq_emod_iff_emod_sub_eq_zero, half_diff_yz]
    exact Int.mul_emod_right 2 _
  exact ⟨hWe, hXe, hYe, hZe, hwx, hxy, hyz⟩

namespace Hurwitz

def mul (q1 q2 : Hurwitz) : Hurwitz where
  r := rawW q1 q2 / 2
  x := rawX q1 q2 / 2
  y := rawY q1 q2 / 2
  z := rawZ q1 q2 / 2
  parity := by
    have h := hurwitz_mul_closed q1 q2
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

def one : Hurwitz where
  r := 2
  x := 0
  y := 0
  z := 0
  parity := by decide

def conj (q : Hurwitz) : Hurwitz where
  r := q.r
  x := -q.x
  y := -q.y
  z := -q.z
  parity := hurwitz_conj_closed q

end Hurwitz

theorem hurwitz_one_norm : Hurwitz.one.norm = 1 := by
  have h := hurwitz_norm_exact Hurwitz.one
  have hs : Hurwitz.one.sumSq = 4 := by decide
  have h4 : 4 * Hurwitz.one.norm = 4 * 1 := by rw [h, hs]; decide
  exact Int.eq_of_mul_eq_mul_left (by decide) h4

theorem hurwitz_raw_double (q1 q2 : Hurwitz) :
    Hurwitz.rawW q1 q2 = 2 * (q1.mul q2).r ∧
    Hurwitz.rawX q1 q2 = 2 * (q1.mul q2).x ∧
    Hurwitz.rawY q1 q2 = 2 * (q1.mul q2).y ∧
    Hurwitz.rawZ q1 q2 = 2 * (q1.mul q2).z := by
  have h := hurwitz_mul_closed q1 q2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Hurwitz.mul] using (Int.mul_ediv_cancel_of_emod_eq_zero h.1).symm
  · simpa [Hurwitz.mul] using (Int.mul_ediv_cancel_of_emod_eq_zero h.2.1).symm
  · simpa [Hurwitz.mul] using (Int.mul_ediv_cancel_of_emod_eq_zero h.2.2.1).symm
  · simpa [Hurwitz.mul] using (Int.mul_ediv_cancel_of_emod_eq_zero h.2.2.2.1).symm

theorem hurwitz_norm_mul (q1 q2 : Hurwitz) : (q1.mul q2).norm = q1.norm * q2.norm := by
  have heuler := QuatInt.norm_mul
    { w := q1.r, x := q1.x, y := q1.y, z := q1.z }
    { w := q2.r, x := q2.x, y := q2.y, z := q2.z }
  have hraw : Hurwitz.rawW q1 q2 * Hurwitz.rawW q1 q2
      + Hurwitz.rawX q1 q2 * Hurwitz.rawX q1 q2
      + Hurwitz.rawY q1 q2 * Hurwitz.rawY q1 q2
      + Hurwitz.rawZ q1 q2 * Hurwitz.rawZ q1 q2
      = q1.sumSq * q2.sumSq := by
    simpa [QuatInt.mul, QuatInt.norm, Hurwitz.rawW, Hurwitz.rawX, Hurwitz.rawY, Hurwitz.rawZ,
      Hurwitz.sumSq] using heuler
  have hd := hurwitz_raw_double q1 q2
  have hscale : Hurwitz.rawW q1 q2 * Hurwitz.rawW q1 q2
      + Hurwitz.rawX q1 q2 * Hurwitz.rawX q1 q2
      + Hurwitz.rawY q1 q2 * Hurwitz.rawY q1 q2
      + Hurwitz.rawZ q1 q2 * Hurwitz.rawZ q1 q2
      = 4 * (q1.mul q2).sumSq := by
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
    simp [Hurwitz.sumSq]
    grobner
  have hprod : (4 * q1.norm) * (4 * q2.norm) = 4 * (4 * (q1.mul q2).norm) := by
    calc
      (4 * q1.norm) * (4 * q2.norm) = q1.sumSq * q2.sumSq := by
        rw [hurwitz_norm_exact q1, hurwitz_norm_exact q2]
      _ = Hurwitz.rawW q1 q2 * Hurwitz.rawW q1 q2
          + Hurwitz.rawX q1 q2 * Hurwitz.rawX q1 q2
          + Hurwitz.rawY q1 q2 * Hurwitz.rawY q1 q2
          + Hurwitz.rawZ q1 q2 * Hurwitz.rawZ q1 q2 := hraw.symm
      _ = 4 * (q1.mul q2).sumSq := hscale
      _ = 4 * (4 * (q1.mul q2).norm) := by rw [hurwitz_norm_exact (q1.mul q2)]
  have hL : (4 * q1.norm) * (4 * q2.norm) = (16 : Int) * (q1.norm * q2.norm) := by grobner
  have hR : 4 * (4 * (q1.mul q2).norm) = (16 : Int) * (q1.mul q2).norm := by grobner
  have h16 : (16 : Int) * (q1.norm * q2.norm) = (16 : Int) * (q1.mul q2).norm := by
    rw [← hL, hprod, hR]
  exact Int.eq_of_mul_eq_mul_left (by decide : (16 : Int) ≠ 0) h16.symm

-- Split quaternions Cl(2,0): e1^2 = e2^2 = 1 and e1 e2 = -e2 e1.

structure Cl20 where
  w : Int
  x : Int
  y : Int
  z : Int
deriving DecidableEq

namespace Cl20

def one : Cl20 := { w := 1, x := 0, y := 0, z := 0 }
def e1 : Cl20 := { w := 0, x := 1, y := 0, z := 0 }
def e2 : Cl20 := { w := 0, x := 0, y := 1, z := 0 }
def e12 : Cl20 := { w := 0, x := 0, y := 0, z := 1 }

def neg (q : Cl20) : Cl20 where
  w := -q.w
  x := -q.x
  y := -q.y
  z := -q.z

def mul (q r : Cl20) : Cl20 where
  w := q.w * r.w + q.x * r.x + q.y * r.y - q.z * r.z
  x := q.w * r.x + q.x * r.w - q.y * r.z + q.z * r.y
  y := q.w * r.y + q.y * r.w + q.x * r.z - q.z * r.x
  z := q.w * r.z + q.z * r.w + q.x * r.y - q.y * r.x

def norm (q : Cl20) : Int := q.w * q.w - q.x * q.x - q.y * q.y + q.z * q.z

theorem e1_sq : e1.mul e1 = one := by decide
theorem e2_sq : e2.mul e2 = one := by decide
theorem e12_sq : e12.mul e12 = one.neg := by decide
theorem e1_e2 : e1.mul e2 = e12 := by decide
theorem e2_e1 : e2.mul e1 = e12.neg := by decide

theorem anticomm : e1.mul e2 = (e2.mul e1).neg := by decide

theorem mul_one (q : Cl20) : q.mul one = q := by
  cases q
  simp [mul, one]

theorem mul_assoc (q r s : Cl20) : (q.mul r).mul s = q.mul (r.mul s) := by
  cases q; cases r; cases s
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals grobner

end Cl20

def clMat00 (q : Cl20) : Int := q.w + q.x
def clMat01 (q : Cl20) : Int := q.y + q.z
def clMat10 (q : Cl20) : Int := q.y - q.z
def clMat11 (q : Cl20) : Int := q.w - q.x

def cl20ToMat2 (p : Int) (q : Cl20) : Mat2Int where
  a00 := clMat00 q % p
  a01 := clMat01 q % p
  a10 := clMat10 q % p
  a11 := clMat11 q % p

def mat2ToCl20 (p inv2 : Int) (m : Mat2Int) : Cl20 where
  w := (inv2 * (m.a00 + m.a11)) % p
  x := (inv2 * (m.a00 - m.a11)) % p
  y := (inv2 * (m.a01 + m.a10)) % p
  z := (inv2 * (m.a01 - m.a10)) % p

theorem clMat_mul_00 (q r : Cl20) :
    clMat00 (q.mul r) = clMat00 q * clMat00 r + clMat01 q * clMat10 r := by
  cases q; cases r
  simp [clMat00, clMat01, clMat10, Cl20.mul]
  grobner

theorem clMat_mul_01 (q r : Cl20) :
    clMat01 (q.mul r) = clMat00 q * clMat01 r + clMat01 q * clMat11 r := by
  cases q; cases r
  simp [clMat00, clMat01, clMat11, Cl20.mul]
  grobner

theorem clMat_mul_10 (q r : Cl20) :
    clMat10 (q.mul r) = clMat10 q * clMat00 r + clMat11 q * clMat10 r := by
  cases q; cases r
  simp [clMat00, clMat10, clMat11, Cl20.mul]
  grobner

theorem clMat_mul_11 (q r : Cl20) :
    clMat11 (q.mul r) = clMat10 q * clMat01 r + clMat11 q * clMat11 r := by
  cases q; cases r
  simp [clMat01, clMat10, clMat11, Cl20.mul]
  grobner

theorem cl20_toMat_mul (p : Int) (q r : Cl20) :
    (cl20ToMat2 p (q.mul r)).a00 = ((cl20ToMat2 p q).mul (cl20ToMat2 p r)).a00 % p ∧
    (cl20ToMat2 p (q.mul r)).a01 = ((cl20ToMat2 p q).mul (cl20ToMat2 p r)).a01 % p ∧
    (cl20ToMat2 p (q.mul r)).a10 = ((cl20ToMat2 p q).mul (cl20ToMat2 p r)).a10 % p ∧
    (cl20ToMat2 p (q.mul r)).a11 = ((cl20ToMat2 p q).mul (cl20ToMat2 p r)).a11 % p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cl20ToMat2, Mat2Int.mul, clMat_mul_00]
    exact (mat_entry00_mod p
      { a00 := clMat00 q, a01 := clMat01 q, a10 := clMat10 q, a11 := clMat11 q }
      { a00 := clMat00 r, a01 := clMat01 r, a10 := clMat10 r, a11 := clMat11 r })
  · simp only [cl20ToMat2, Mat2Int.mul, clMat_mul_01]
    exact (mat_entry01_mod p
      { a00 := clMat00 q, a01 := clMat01 q, a10 := clMat10 q, a11 := clMat11 q }
      { a00 := clMat00 r, a01 := clMat01 r, a10 := clMat10 r, a11 := clMat11 r })
  · simp only [cl20ToMat2, Mat2Int.mul, clMat_mul_10]
    exact (mat_entry10_mod p
      { a00 := clMat00 q, a01 := clMat01 q, a10 := clMat10 q, a11 := clMat11 q }
      { a00 := clMat00 r, a01 := clMat01 r, a10 := clMat10 r, a11 := clMat11 r })
  · simp only [cl20ToMat2, Mat2Int.mul, clMat_mul_11]
    exact (mat_entry11_mod p
      { a00 := clMat00 q, a01 := clMat01 q, a10 := clMat10 q, a11 := clMat11 q }
      { a00 := clMat00 r, a01 := clMat01 r, a10 := clMat10 r, a11 := clMat11 r })

theorem cl20_round_w (inv2 : Int) (q : Cl20) :
    inv2 * (clMat00 q + clMat11 q) - q.w = (inv2 * 2 - 1) * q.w := by
  cases q; simp [clMat00, clMat11]; grobner

theorem cl20_round_x (inv2 : Int) (q : Cl20) :
    inv2 * (clMat00 q - clMat11 q) - q.x = (inv2 * 2 - 1) * q.x := by
  cases q; simp [clMat00, clMat11]; grobner

theorem cl20_round_y (inv2 : Int) (q : Cl20) :
    inv2 * (clMat01 q + clMat10 q) - q.y = (inv2 * 2 - 1) * q.y := by
  cases q; simp [clMat01, clMat10]; grobner

theorem cl20_round_z (inv2 : Int) (q : Cl20) :
    inv2 * (clMat01 q - clMat10 q) - q.z = (inv2 * 2 - 1) * q.z := by
  cases q; simp [clMat01, clMat10]; grobner

theorem cl20_from_to (p inv2 : Int) (q : Cl20) (h2 : (inv2 * 2 - 1) % p = 0) :
    (mat2ToCl20 p inv2 (cl20ToMat2 p q)).w = q.w % p ∧
    (mat2ToCl20 p inv2 (cl20ToMat2 p q)).x = q.x % p ∧
    (mat2ToCl20 p inv2 (cl20ToMat2 p q)).y = q.y % p ∧
    (mat2ToCl20 p inv2 (cl20ToMat2 p q)).z = q.z % p := by
  obtain ⟨m, hm⟩ := emod_zero_elim h2
  have dw : inv2 * (clMat00 q + clMat11 q) - q.w = p * (m * q.w) := by
    rw [cl20_round_w, hm]; grobner
  have dx : inv2 * (clMat00 q - clMat11 q) - q.x = p * (m * q.x) := by
    rw [cl20_round_x, hm]; grobner
  have dy : inv2 * (clMat01 q + clMat10 q) - q.y = p * (m * q.y) := by
    rw [cl20_round_y, hm]; grobner
  have dz : inv2 * (clMat01 q - clMat10 q) - q.z = p * (m * q.z) := by
    rw [cl20_round_z, hm]; grobner
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mat2ToCl20, cl20ToMat2]
    rw [mul_sum_mod, modEq_of_sub dw]
  · simp only [mat2ToCl20, cl20ToMat2]
    rw [mul_sub_mod, modEq_of_sub dx]
  · simp only [mat2ToCl20, cl20ToMat2]
    rw [mul_sum_mod, modEq_of_sub dy]
  · simp only [mat2ToCl20, cl20ToMat2]
    rw [mul_sub_mod, modEq_of_sub dz]

theorem cl_back_00 (inv2 A D : Int) :
    inv2 * (A + D) + inv2 * (A - D) - A = (inv2 * 2 - 1) * A := by grobner

theorem cl_back_11 (inv2 A D : Int) :
    inv2 * (A + D) - inv2 * (A - D) - D = (inv2 * 2 - 1) * D := by grobner

theorem cl_back_01 (inv2 B C : Int) :
    inv2 * (B + C) + inv2 * (B - C) - B = (inv2 * 2 - 1) * B := by grobner

theorem cl_back_10 (inv2 B C : Int) :
    inv2 * (B + C) - inv2 * (B - C) - C = (inv2 * 2 - 1) * C := by grobner

theorem cl20_to_from (p inv2 : Int) (m : Mat2Int) (h2 : (inv2 * 2 - 1) % p = 0) :
    (cl20ToMat2 p (mat2ToCl20 p inv2 m)).a00 = m.a00 % p ∧
    (cl20ToMat2 p (mat2ToCl20 p inv2 m)).a01 = m.a01 % p ∧
    (cl20ToMat2 p (mat2ToCl20 p inv2 m)).a10 = m.a10 % p ∧
    (cl20ToMat2 p (mat2ToCl20 p inv2 m)).a11 = m.a11 % p := by
  obtain ⟨t, ht⟩ := emod_zero_elim h2
  let A := m.a00
  let B := m.a01
  let C := m.a10
  let D := m.a11
  have e00 : inv2 * (A + D) + inv2 * (A - D) - A = p * (t * A) := by
    rw [cl_back_00, ht]; grobner
  have e11 : inv2 * (A + D) - inv2 * (A - D) - D = p * (t * D) := by
    rw [cl_back_11, ht]; grobner
  have e01 : inv2 * (B + C) + inv2 * (B - C) - B = p * (t * B) := by
    rw [cl_back_01, ht]; grobner
  have e10 : inv2 * (B + C) - inv2 * (B - C) - C = p * (t * C) := by
    rw [cl_back_10, ht]; grobner
  have hW : (mat2ToCl20 p inv2 m).w = (inv2 * (A + D)) % p := by simp [mat2ToCl20, A, D]
  have hX : (mat2ToCl20 p inv2 m).x = (inv2 * (A - D)) % p := by simp [mat2ToCl20, A, D]
  have hY : (mat2ToCl20 p inv2 m).y = (inv2 * (B + C)) % p := by simp [mat2ToCl20, B, C]
  have hZ : (mat2ToCl20 p inv2 m).z = (inv2 * (B - C)) % p := by simp [mat2ToCl20, B, C]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cl20ToMat2, clMat00]
    rw [hW, hX]
    have hlin : ((inv2 * (A + D)) % p + (inv2 * (A - D)) % p) % p
        = (inv2 * (A + D) + inv2 * (A - D)) % p := by
      rw [← Int.add_emod]
    rw [hlin, modEq_of_sub e00]
  · simp only [cl20ToMat2, clMat01]
    rw [hY, hZ]
    have hlin : ((inv2 * (B + C)) % p + (inv2 * (B - C)) % p) % p
        = (inv2 * (B + C) + inv2 * (B - C)) % p := by rw [← Int.add_emod]
    rw [hlin, modEq_of_sub e01]
  · simp only [cl20ToMat2, clMat10]
    rw [hY, hZ]
    have hlin : ((inv2 * (B + C)) % p - (inv2 * (B - C)) % p) % p
        = (inv2 * (B + C) - inv2 * (B - C)) % p := by rw [← Int.sub_emod]
    rw [hlin, modEq_of_sub e10]
  · simp only [cl20ToMat2, clMat11]
    rw [hW, hX]
    have hlin : ((inv2 * (A + D)) % p - (inv2 * (A - D)) % p) % p
        = (inv2 * (A + D) - inv2 * (A - D)) % p := by rw [← Int.sub_emod]
    rw [hlin, modEq_of_sub e11]

theorem cl20_det_eq_norm (q : Cl20) :
    clMat00 q * clMat11 q - clMat01 q * clMat10 q = q.norm := by
  cases q
  simp [clMat00, clMat01, clMat10, clMat11, Cl20.norm]
  grobner

/-- Two-sided ring isomorphism `Cl_{2,0}(Z)/(p) ≅ M₂(Z/pZ)` for every modulus at which 2 is invertible. -/
theorem cl20_iso (p inv2 : Int) (h2 : (inv2 * 2 - 1) % p = 0) :
    (∀ q r : Cl20,
      (cl20ToMat2 p (q.mul r)).a00 = ((cl20ToMat2 p q).mul (cl20ToMat2 p r)).a00 % p ∧
      (cl20ToMat2 p (q.mul r)).a01 = ((cl20ToMat2 p q).mul (cl20ToMat2 p r)).a01 % p ∧
      (cl20ToMat2 p (q.mul r)).a10 = ((cl20ToMat2 p q).mul (cl20ToMat2 p r)).a10 % p ∧
      (cl20ToMat2 p (q.mul r)).a11 = ((cl20ToMat2 p q).mul (cl20ToMat2 p r)).a11 % p) ∧
    (∀ q : Cl20,
      (mat2ToCl20 p inv2 (cl20ToMat2 p q)).w = q.w % p ∧
      (mat2ToCl20 p inv2 (cl20ToMat2 p q)).x = q.x % p ∧
      (mat2ToCl20 p inv2 (cl20ToMat2 p q)).y = q.y % p ∧
      (mat2ToCl20 p inv2 (cl20ToMat2 p q)).z = q.z % p) ∧
    (∀ m : Mat2Int,
      (cl20ToMat2 p (mat2ToCl20 p inv2 m)).a00 = m.a00 % p ∧
      (cl20ToMat2 p (mat2ToCl20 p inv2 m)).a01 = m.a01 % p ∧
      (cl20ToMat2 p (mat2ToCl20 p inv2 m)).a10 = m.a10 % p ∧
      (cl20ToMat2 p (mat2ToCl20 p inv2 m)).a11 = m.a11 % p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q r; exact cl20_toMat_mul p q r
  · intro q; exact cl20_from_to p inv2 q h2
  · intro m; exact cl20_to_from p inv2 m h2

-- Channel counts. Schoolbook cost of a rank-d algebra is d² products.
-- A matrix model of side s blocks an N-fold product into an (s N)³ scalar product.

def schoolbookMulCount (deg : Nat) : Nat := deg * deg

theorem gauss_channel_strict (N : Nat) (hN : 0 < N) :
    2 * N < 3 * N ∧ 3 * N < schoolbookMulCount 2 * N := by
  simp only [schoolbookMulCount]
  constructor <;> omega

theorem rank4_blocked_cost (N : Nat) :
    schoolbookMulCount 4 * N ^ 3 = 2 * ((2 * N) ^ 3) := by
  simp only [schoolbookMulCount]
  rw [Nat.mul_pow, ← Nat.mul_assoc]

theorem quat_blocked_cost (N : Nat) : schoolbookMulCount 4 * N ^ 3 = 2 * ((2 * N) ^ 3) :=
  rank4_blocked_cost N

theorem hurwitz_blocked_cost (N : Nat) : schoolbookMulCount 4 * N ^ 3 = 2 * ((2 * N) ^ 3) :=
  rank4_blocked_cost N

theorem cl20_blocked_cost (N : Nat) : schoolbookMulCount 4 * N ^ 3 = 2 * ((2 * N) ^ 3) :=
  rank4_blocked_cost N

theorem cl06_dim_eq_m8 : 2 ^ 6 = 8 * 8 := by decide

theorem cl06_blocked_cost (N : Nat) :
    schoolbookMulCount (2 ^ 6) * N ^ 3 = 8 * ((8 * N) ^ 3) := by
  simp only [schoolbookMulCount]
  rw [Nat.mul_pow, ← Nat.mul_assoc]

theorem cl06_speedup_8x (N : Nat) :
    4096 * N ^ 3 = 8 * (512 * N ^ 3) := by
  rw [← Nat.mul_assoc]
