prelude
import Init.Omega
import Init.Grind
import Init.Data.Int.OfNat
import Init.GrindInstances
import Init.Data.Nat.Lemmas

/- Arithmetic certificate. The geometric inputs are in divisor_tower.md.
   q = p + 1 here, so p is the field size minus one, not the characteristic.
   All genus recurrences store twice the genus. -/
namespace DivisorTower

def geom (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + q * geom q n

def mass (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mass q n + geom q n

theorem geometric (p n : Nat) :
    p * geom (p+1) n + 1 = (p+1)^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, Nat.pow_succ, ← ih]
    grind

theorem nextGeom (p n : Nat) :
    geom (p+1) (n+1) = geom (p+1) n + (p+1)^n := by
  rw [geom, ← geometric p n]
  grind

theorem total (p n : Nat) :
    p * mass (p+1) n + n = geom (p+1) n := by
  induction n with
  | zero => simp [mass, geom]
  | succ n ih =>
    rw [mass, geom]
    grind

theorem dominates (p n : Nat) (hp : 1 ≤ p) :
    geom (p+1) n + 1 ≤ (p+1)^n := by
  rw [← geometric p n]
  have h := Nat.mul_le_mul_right (geom (p+1) n) hp
  omega

theorem linear (p n : Nat) (hp : 1 ≤ p) : n ≤ geom (p+1) n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := Nat.mul_le_mul_right (geom (p+1) n) hp
    rw [geom, Nat.add_mul, Nat.one_mul]
    omega

theorem quadratic (p n : Nat) (hp : 1 ≤ p) :
    n * (n+1) ≤ 2 * geom (p+1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.le_trans (Nat.succ_le_succ (linear p n hp)) (dominates p n hp)
    rw [nextGeom]
    have e : (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) := by grind
    rw [e]
    omega

-- The jet count is N * mass ≤ degree * geom after cancelling q - 1.
theorem jetBound (p s N D : Nat) (hp : 1 ≤ p) (hs : 0 < s)
    (jets : N * mass (p+1) s ≤ D * geom (p+1) s) :
    N*s ≤ N + p*D*(s+1) := by
  let H := geom (p+1) s
  have hpos : H > 0 := Nat.lt_of_lt_of_le hs (linear p s hp)
  have scale : N*H ≤ p*D*H + N*s := by
    calc
      _ = N * (p * mass (p+1) s + s) := by rw [total]
      _ = p * (N * mass (p+1) s) + N*s := by grind
      _ ≤ p * (D * H) + N*s :=
        Nat.add_le_add_right (Nat.mul_le_mul_left p jets) _
      _ = _ := by grind
  have aux : N*s*(s+1) ≤ 2*N*H := by
    calc
      _ = N*(s*(s+1)) := by grind
      _ ≤ N*(2*H) := Nat.mul_le_mul_left _ (quadratic p s hp)
      _ = _ := by grind
  apply Nat.le_of_mul_le_mul_right _ hpos
  apply Nat.le_of_add_le_add_right (b := N*H)
  calc
    _ = (N*H)*(s+1) := by grind
    _ ≤ (p*D*H+N*s)*(s+1) := Nat.mul_le_mul_right _ scale
    _ = p*D*H*(s+1) + N*s*(s+1) := Nat.add_mul _ _ _
    _ ≤ p*D*H*(s+1) + 2*N*H := Nat.add_le_add_left aux _
    _ = _ := by grind

-- c = initial pole order minus one. S is the pole order of the multiplier.
def pole (q S c i : Nat) := 1 + c + S * geom q i

def twice (p S c b : Nat) : Nat → Nat
  | 0 => 2*b
  | i+1 => (p+1)*twice p S c b i + p*(c + S*geom (p+1) (i+1))

theorem poleStep (p S c i : Nat) :
    pole (p+1) S c (i+1) = pole (p+1) S c i + S*(p+1)^i := by
  unfold pole
  rw [nextGeom]
  grind

theorem poleResidue (q S c i l : Nat) :
    pole q (l*S) (l*c) i = 1 + l*(c+S*geom q i) := by
  unfold pole
  grind

-- This is 2g' - 2 = q(2g - 2) + (q-1)(t+1), with no truncated subtraction.
theorem hurwitz (p S c b i : Nat) :
    twice p S c b (i+1) + 2*(p+1) =
      (p+1)*twice p S c b i + p*(pole (p+1) S c (i+1)+1) + 2 := by
  rw [twice, pole]
  grind

theorem genus (p S c b k : Nat) :
    twice p S c b k + S*geom (p+1) k =
      2*b*(p+1)^k + p*c*geom (p+1) k + S*k*(p+1)^k := by
  induction k with
  | zero => simp [twice, geom]
  | succ k ih =>
    have e : p*geom (p+1) (k+1) + 1 = (p+1)^(k+1) := geometric p (k+1)
    calc
      _ = (p+1)*(twice p S c b k + S*geom (p+1) k) +
            p*c + S*(p*geom (p+1) (k+1)+1) := by
              rw [twice, geom]
              grind
      _ = _ := by rw [ih, e, geom, Nat.pow_succ]; grind

theorem smallDegree (p S c b k D : Nat) (hp : 1 ≤ p)
    (bound : D ≤ S*(p+1)^k) :
    k*D ≤ twice p S c b k + S*(p+1)^k := by
  have h := Nat.mul_le_mul_left S (dominates p k hp)
  have a : k*D ≤ S*k*(p+1)^k := by
    calc
      _ ≤ k*(S*(p+1)^k) := Nat.mul_le_mul_left k bound
      _ = _ := by grind
  have g := genus p S c b k
  rw [Nat.mul_add] at h
  omega

theorem rationalData (p k : Nat) :
    let D := geom (p+1) (k+1)
    let Y := (p+1)^(k+1)
    pole (p+1) (p+1) 0 k = D ∧ p*D+1 = Y ∧
      twice p (p+1) 0 0 k + D = 1+k*Y := by
  dsimp
  refine ⟨?_, geometric p (k+1), ?_⟩
  · simp [pole, geom]
  · have g := genus p (p+1) 0 0 k
    rw [geom, Nat.pow_succ]
    grind

theorem rationalLimit (p k : Nat) (hp : 1 ≤ p) :
    k*geom (p+1) (k+1) < twice p (p+1) 0 0 k + geom (p+1) (k+1) := by
  rw [(rationalData p k).2.2]
  have h := Nat.mul_le_mul_left k (dominates p (k+1) hp)
  rw [Nat.mul_add] at h
  omega

theorem rationalWeights (p i : Nat) :
    (p+1)*geom (p+1) (i+1) + 1 = geom (p+1) (i+2) := by
  exact Nat.add_comm _ 1

theorem noProducts (p k : Nat) (hp : 1 ≤ p) :
    geom (p+1) (k+1) < 2*(p+1)^k := by
  rw [nextGeom]
  have := dominates p k hp
  omega

-- The even T2 base has R = 4^(m-1), b = (2^m - 1)^2.
theorem baseGenus (x R : Nat) (h : (x+1)^2 = 4*R) :
    x^2 < 4*R := by
  have e : (x+1)^2 = x^2+2*x+1 := by grind
  omega

theorem baseRR (R b : Nat) (h : b < 4*R) :
    2*b ≤ 17*R ∧ (17*R+1)+1-b = (17*R+1-b)+1 ∧
    16*R + (17*R+1) = 3*(11*R)+1 ∧ 12*R > 11*R := by omega

theorem baseCoprime (D R : Nat) (h : D ∣ 11*R) (j : D ∣ 3*(11*R)+1) :
    D = 1 := by
  have t : D ∣ 3*(11*R) := Nat.dvd_mul_left_of_dvd h 3
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right t).mpr j)

theorem windowStep (R i : Nat) :
    16*pole 16 (11*R) (33*R) i =
      pole 16 (11*R) (33*R) (i+1) + (484*R+15) := by
  unfold pole
  rw [geom]
  grind

theorem windowFormula (R a : Nat) :
    15*pole 16 (11*R) (33*R) a = 11*R*16^a + 484*R + 15 := by
  have e : 15*geom 16 a + 1 = 16^a := geometric 15 a
  unfold pole
  rw [← e]
  grind

theorem gap (R a : Nat) (hr : 1 ≤ R) (ha : 3 ≤ a) :
    4*pole 16 (11*R) (33*R) a < 3*R*16^a := by
  have power : 4096 ≤ 16^a :=
    Nat.pow_le_pow_right (by decide : 0 < 16) ha
  have e := Nat.mul_le_mul_left R power
  have f := windowFormula R a
  rw [Nat.mul_assoc 11 R] at f
  rw [Nat.mul_assoc 3 R]
  omega

theorem windowData (R a : Nat) (hr : 1 ≤ R) (ha : 3 ≤ a) :
    let D := 16^a * pole 16 (11*R) (33*R) a
    let Y := 11*R*16^(a+a)
    4*D < 3*R*16^(a+a) ∧
    15*D = Y + (484*R+15)*16^a ∧
    (15*D)*16^a ≤ Y*(16^a+46) := by
  dsimp
  have t := gap R a hr ha
  have pos : 0 < 16^a := Nat.pow_pos (by decide)
  have h : 15*(16^a * pole 16 (11*R) (33*R) a) =
      11*R*16^(a+a) + (484*R+15)*16^a := by
    calc
      _ = (15*pole 16 (11*R) (33*R) a)*16^a := by grind
      _ = _ := by rw [windowFormula, Nat.pow_add]; grind
  refine ⟨?_, h, ?_⟩
  · calc
      _ = 4*pole 16 (11*R) (33*R) a * 16^a := by grind
      _ < 3*R*16^a * 16^a := Nat.mul_lt_mul_of_pos_right t pos
      _ = _ := by rw [Nat.pow_add]; grind
  · rw [h, Nat.pow_add]
    have l : 484*R+15 ≤ 11*R*46 := by omega
    have m := Nat.mul_le_mul_right (16^a*16^a) l
    grind

theorem windowLimit (R a b : Nat) (hr : 1 ≤ R) (ha : 3 ≤ a) :
    (a+a)*(16^a * pole 16 (11*R) (33*R) a) ≤
      twice 15 (11*R) (33*R) b (a+a) + 11*R*16^(a+a) := by
  have h := (windowData R a hr ha).1
  rw [Nat.mul_assoc 3 R] at h
  apply smallDegree 15 (11*R) (33*R) b (a+a) _ (by decide)
  change _ ≤ 11*R*16^(a+a)
  rw [Nat.mul_assoc 11 R]
  omega

-- A direct denominator estimate for the T2 family.
theorem windowGenusRatio (R a b D : Nat) (hD : D = 16^a * pole 16 (11*R) (33*R) a)
    (hr : 1 ≤ R) (ha : 3 ≤ a) :
    (a+a)*D ≤ twice 15 (11*R) (33*R) b (a+a) + 15*D := by
  subst D
  have h := windowLimit R a b hr ha
  have t := (windowData R a hr ha).2.1
  omega

-- Local arithmetic at a pole. The Bezout relation witnesses coprimality.
theorem localIndex (q t e f w A B : Nat) (he : 0 < e) (hf : 0 < f)
    (fund : e*f ≤ q) (valuation : q*w = e*t) (bez : q*A = t*B+1) :
    e = q ∧ f = 1 ∧ q*A+t = t*B+(t+1) := by
  have e_le : e ≤ q := by
    have := Nat.mul_le_mul_left e hf
    omega
  have prodEq : q*(e*A) = q*(w*B)+e := by
    calc
      _ = e*(q*A) := by grind
      _ = (e*t)*B+e := by rw [bez]; grind
      _ = _ := by rw [← valuation]; grind
  have lt : w*B < e*A := by
    apply Nat.lt_of_not_ge
    intro h
    have z := Nat.mul_le_mul_left q h
    omega
  change w*B+1 ≤ e*A at lt
  have m := Nat.mul_le_mul_left q lt
  rw [Nat.mul_succ] at m
  have h : e = q := by omega
  have u : e*f ≤ e*1 := by omega
  have y := Nat.le_of_mul_le_mul_left u he
  omega

theorem fourQuadratics (t : Nat) :
    2*(2*(2*(t+1)+(t+1))+(t+1))+(t+1) = 15*(t+1) := by omega

-- For every positive denominator M this gives D/g < 1/M.
theorem capWitness (p M ell : Nat) (hp : 1 ≤ p) :
    ∃ k, ell < k+2 ∧
      2*M*geom (p+1) (k+1) < twice p (p+1) 0 0 k ∧
      p*geom (p+1) (k+1) < (p+1)^(k+1) := by
  let k := 2*M+ell+1
  refine ⟨k, by unfold k; omega, ?_, ?_⟩
  · have h := rationalLimit p k hp
    have hle : 2*M+1 ≤ k := by unfold k; omega
    have t := Nat.mul_le_mul_right (geom (p+1) (k+1)) hle
    rw [Nat.add_mul, Nat.one_mul] at t
    omega
  · rw [← geometric p (k+1)]
    omega

theorem finiteFactor (p s N D ell : Nat) (hp : 1 ≤ p) (hs : ell < s)
    (jets : N * mass (p+1) s ≤ D * geom (p+1) s) :
    ell*N ≤ (ell+2)*p*D := by
  have h := jetBound p s N D hp (by omega) jets
  by_cases c : N ≤ p*D
  · have h' := Nat.mul_le_mul_left ell c
    calc
      _ ≤ ell*(p*D) := h'
      _ ≤ (ell+2)*(p*D) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by grind
  · have m := Nat.mul_le_mul_right (s-(ell+1)) (Nat.le_of_not_ge c)
    have sum : s = ell + 1 + (s-(ell+1)) := by omega
    let u := s-(ell+1)
    have e₁ : N*s = ell*N + N + N*u := by
      calc
        _ = N*(ell+1+u) := congrArg (N*·) sum
        _ = _ := by grind
    have e₂ : p*D*(s+1) = (ell+2)*p*D + p*D*u := by
      calc
        _ = p*D*(ell+1+u+1) := by rw [← show ell+1+u = s from sum.symm]
        _ = _ := by grind
    change p*D*u ≤ N*u at m
    omega

theorem sample :
    (geom 16 4, twice 15 16 0 0 3, 16^4+1) = (4369,192240,65537) := by decide

#print axioms jetBound
#print axioms genus
#print axioms rationalData
#print axioms rationalLimit
#print axioms windowData
#print axioms windowGenusRatio
#print axioms localIndex
#print axioms capWitness
#print axioms finiteFactor

end DivisorTower
