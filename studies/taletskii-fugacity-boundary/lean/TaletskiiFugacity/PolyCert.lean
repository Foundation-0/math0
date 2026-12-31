import TaletskiiFugacity.OrderedRing

/-!
# Polynomial sign certificates

Dense integer polynomials, their value in an ordered field, and the Moebius
substitution `x = (a + b u) / (1 + u)`. If every coefficient of the cleared
substitution is nonnegative, the polynomial is nonnegative on `[a, b]`, endpoints
included.
-/

namespace Taletskii

universe u

/-! ### Polynomial arithmetic -/

/-- Coefficient-wise sum. -/
def padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def pscale (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: pscale c p

def psub (p q : List Int) : List Int := padd p (pscale (-1) q)

def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

def ppow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => pmul (ppow p n) p

/-- The monomial `x ^ n`. -/
def pX : Nat → List Int
  | 0 => [1]
  | n + 1 => 0 :: pX n

/-- Value of a polynomial, lowest coefficient first. -/
def evalPoly {K : Type u} [CommRing K] : List Int → K → K
  | [], _ => 0
  | a :: p, x => ofInt a + x * evalPoly p x

/-- Passes `z` on after reducing it to a literal. It changes speed only: see `forceZ_eq`. -/
def forceZ {β : Type} (z : Int) (k : Int → β) : β :=
  match z with
  | Int.ofNat n => match n with
    | 0 => k 0
    | m + 1 => k (Int.ofNat (m + 1))
  | Int.negSucc n => match n with
    | 0 => k (Int.negSucc 0)
    | m + 1 => k (Int.negSucc (m + 1))

/-- Passes `p` on after reducing all its coefficients to literals. See `forceP_eq`. -/
def forceP {β : Type} : List Int → (List Int → β) → β
  | [], k => k []
  | a :: p, k => forceZ a fun a' => forceP p fun p' => k (a' :: p')

theorem forceZ_eq {β : Type} (z : Int) (k : Int → β) : forceZ z k = k z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

theorem forceP_eq {β : Type} (p : List Int) (k : List Int → β) : forceP p k = k p := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih => rw [forceP, forceZ_eq, ih]

/-! ### The cleared Moebius substitution -/

/-- Multiplication by the linear form `A + B u`. The length grows by exactly one. -/
def mulLin (A B : Int) (r : List Int) : List Int :=
  padd (pscale A (r ++ [0])) (0 :: pscale B r)

/-- The cleared substitution, paired with the matching power of the denominator. -/
def mobiusAux (A B D : Int) : List Int → List Int × List Int
  | [] => ([], [1])
  | c :: p => match mobiusAux A B D p with
    | (r, w) => forceP (padd (pscale c w) (mulLin A B r)) fun r' =>
      forceP (mulLin D D w) fun w' => (r', w')

/-- Coefficients in `u` of `(aDen * bDen * (1 + u)) ^ deg * p ((a + b u) / (1 + u))`, where
`a = aNum / aDen` and `b = bNum / bDen`. -/
def mobiusClear (p : List Int) (aNum aDen bNum bDen : Nat) : List Int :=
  (mobiusAux ((aNum * bDen : Nat) : Int) ((bNum * aDen : Nat) : Int) ((aDen * bDen : Nat) : Int) p).1

/-- All coefficients are nonnegative. -/
def allNonneg : List Int → Bool
  | [] => true
  | Int.ofNat _ :: p => allNonneg p
  | Int.negSucc _ :: _ => false

section Ring

variable {K : Type u} [CommRing K]

open CommRing

theorem eval_nil (x : K) : evalPoly [] x = 0 := rfl

theorem eval_padd (p q : List Int) (x : K) :
    evalPoly (padd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => rw [eval_nil, zero_add]; rfl
  | cons a p ih =>
    cases q with
    | nil => rw [eval_nil, add_zero]; rfl
    | cons b q =>
      show ofInt (a + b) + x * evalPoly (padd p q) x
        = (ofInt a + x * evalPoly p x) + (ofInt b + x * evalPoly q x)
      rw [ih, ofInt_add]
      ring_in [(ofInt a : K), (ofInt b : K), x, evalPoly p x, evalPoly q x]

theorem eval_pscale (c : Int) (p : List Int) (x : K) :
    evalPoly (pscale c p) x = ofInt c * evalPoly p x := by
  induction p with
  | nil => rw [eval_nil, mul_zero]; rfl
  | cons a p ih =>
    show ofInt (c * a) + x * evalPoly (pscale c p) x = ofInt c * (ofInt a + x * evalPoly p x)
    rw [ih, ofInt_mul]
    ring_in [(ofInt a : K), (ofInt c : K), x, evalPoly p x]

theorem eval_psub (p q : List Int) (x : K) :
    evalPoly (psub p q) x = evalPoly p x - evalPoly q x := by
  rw [psub, eval_padd, eval_pscale]
  ring_in [evalPoly p x, evalPoly q x]

theorem eval_pmul (p q : List Int) (x : K) :
    evalPoly (pmul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => rw [eval_nil, zero_mul]; rfl
  | cons a p ih =>
    show evalPoly (padd (pscale a q) (0 :: pmul p q)) x = (ofInt a + x * evalPoly p x) * _
    rw [eval_padd, eval_pscale]
    show _ + (ofInt 0 + x * evalPoly (pmul p q) x) = _
    rw [ih]
    ring_in [(ofInt a : K), x, evalPoly p x, evalPoly q x]

theorem eval_one (x : K) : evalPoly [1] x = 1 := by
  show ofInt 1 + x * 0 = 1
  ring_in [x]

theorem eval_ppow (p : List Int) (n : Nat) (x : K) :
    evalPoly (ppow p n) x = evalPoly p x ^ n := by
  induction n with
  | zero => exact eval_one x
  | succ n ih => show evalPoly (pmul _ _) x = _; rw [eval_pmul, ih]; rfl

theorem eval_pX (n : Nat) (x : K) : evalPoly (pX n) x = x ^ n := by
  induction n with
  | zero => exact eval_one x
  | succ n ih =>
    show ofInt 0 + x * evalPoly (pX n) x = x ^ n * x
    rw [ih]
    generalize x ^ n = y
    ring_in [x, y]

/-- Homogeneous value of a coefficient list: `p` stands for `1`, `q` for `u`. -/
def hval (p q : K) : List Int → K
  | [] => 0
  | c :: r => ofInt c * p ^ r.length + q * hval p q r

theorem length_pscale (c : Int) (r : List Int) : (pscale c r).length = r.length := by
  induction r with
  | nil => rfl
  | cons a r ih => simp only [pscale, List.length_cons, ih]

theorem length_padd {r s : List Int} (h : r.length = s.length) :
    (padd r s).length = r.length := by
  induction r generalizing s with
  | nil => cases s with
    | nil => rfl
    | cons b s => cases h
  | cons a r ih => cases s with
    | nil => cases h
    | cons b s => simp only [padd, List.length_cons, ih (Nat.succ.inj h)]

theorem hval_pscale (p q : K) (c : Int) (r : List Int) :
    hval p q (pscale c r) = ofInt c * hval p q r := by
  induction r with
  | nil => exact (mul_zero _).symm
  | cons a r ih =>
    simp only [pscale, hval, ih, length_pscale, ofInt_mul]
    generalize p ^ r.length = P
    ring_in [(ofInt a : K), (ofInt c : K), q, P, hval p q r]

theorem hval_padd (p q : K) {r s : List Int} (h : r.length = s.length) :
    hval p q (padd r s) = hval p q r + hval p q s := by
  induction r generalizing s with
  | nil => cases s with
    | nil => exact (add_zero _).symm
    | cons b s => cases h
  | cons a r ih => cases s with
    | nil => cases h
    | cons b s =>
      have h' := Nat.succ.inj h
      simp only [padd, hval, ih h', length_padd h', ofInt_add, ← h']
      generalize p ^ r.length = P
      ring_in [(ofInt a : K), (ofInt b : K), q, P, hval p q r, hval p q s]

theorem hval_snoc_zero (p q : K) (r : List Int) : hval p q (r ++ [0]) = p * hval p q r := by
  induction r with
  | nil => show ofInt 0 * 1 + q * 0 = p * 0; ring_in [p, q]
  | cons a r ih =>
    simp only [List.cons_append, hval, ih, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, pow_succ]
    generalize p ^ r.length = P
    ring_in [(ofInt a : K), p, q, P, hval p q r]

theorem length_mulLin (A B : Int) (r : List Int) : (mulLin A B r).length = r.length + 1 := by
  rw [mulLin, length_padd] <;>
    simp only [length_pscale, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]

theorem hval_mulLin (p q : K) (A B : Int) (r : List Int) :
    hval p q (mulLin A B r) = (ofInt A * p + ofInt B * q) * hval p q r := by
  rw [mulLin, hval_padd]
  · rw [hval_pscale, hval_snoc_zero]
    simp only [hval, hval_pscale, length_pscale]
    generalize p ^ r.length = P
    ring_in [(ofInt A : K), (ofInt B : K), p, q, P, hval p q r]
  · simp only [length_pscale, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]

theorem length_mobiusAux (A B D : Int) (l : List Int) :
    (mobiusAux A B D l).1.length = l.length ∧ (mobiusAux A B D l).2.length = l.length + 1 := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons c l ih =>
    simp only [mobiusAux, forceP_eq, length_mulLin, ih.2, List.length_cons, and_true]
    rw [length_padd, length_pscale, ih.2]
    rw [length_pscale, length_mulLin, ih.1, ih.2]

theorem hval_mobiusAux {A B D : Int} {p q x : K} (l : List Int)
    (h : ofInt D * (p + q) * x = ofInt A * p + ofInt B * q) :
    hval p q (mobiusAux A B D l).2 = (ofInt D * (p + q)) ^ l.length ∧
    ofInt D * (p + q) * hval p q (mobiusAux A B D l).1
      = (ofInt D * (p + q)) ^ l.length * evalPoly l x := by
  induction l with
  | nil =>
    refine ⟨?_, ?_⟩
    · show ofInt 1 * 1 + q * 0 = 1; ring_in [q]
    · show _ * 0 = 1 * 0; ring_in [(ofInt D : K) * (p + q)]
  | cons c l ih =>
    have hl := length_mobiusAux A B D l
    obtain ⟨ih1, ih2⟩ := ih
    simp only [mobiusAux, forceP_eq, List.length_cons, evalPoly, pow_succ]
    rw [hval_mulLin, ih1, hval_padd, hval_pscale, ih1, hval_mulLin, ← h]
    · generalize (ofInt D * (p + q)) ^ l.length = W at *
      generalize hval p q (mobiusAux A B D l).1 = R at *
      refine ⟨by ring_in [(ofInt D : K), p, q, W], ?_⟩
      generalize ofInt D * (p + q) = S at *
      have e : S * (ofInt c * W + S * x * R) = S * ofInt c * W + S * x * (S * R) := by
        ring_in [S, (ofInt c : K), W, x, R]
      rw [e, ih2]
      ring_in [S, (ofInt c : K), W, x, evalPoly l x]
    · rw [length_pscale, length_mulLin, hl.1, hl.2]

end Ring

section Order

variable {K : Type u} [OrderedField K]

open CommRing OrderedField

theorem hval_nonneg {p q : K} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ r : List Int, allNonneg r = true → 0 ≤ hval p q r
  | [], _ => le_rfl
  | Int.ofNat n :: r, h =>
    add_nn (mul_nn (ofNat_nonneg n) (pow_nonneg hp _)) (mul_nn hq (hval_nonneg hp hq r h))
  | Int.negSucc _ :: _, h => by cases h

theorem nonneg_of_hom {A B D : Int} {p q x : K} (l : List Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hS : 0 < ofInt D * (p + q)) (h : ofInt D * (p + q) * x = ofInt A * p + ofInt B * q)
    (hc : allNonneg (mobiusAux A B D l).1 = true) : 0 ≤ evalPoly l x := by
  refine nonneg_of_mul_nonneg (pow_pos hS l.length) ?_
  rw [← (hval_mobiusAux l h).2]
  exact mul_nn (le_of_lt hS) (hval_nonneg hp hq _ hc)

/-- Soundness with the interval stated without division. -/
theorem evalPoly_nonneg_of_cleared {aNum aDen bNum bDen : Nat} (haD : 0 < aDen) (hbD : 0 < bDen)
    {x : K} (hax : ofNat aNum ≤ ofNat aDen * x) (hxb : ofNat bDen * x ≤ ofNat bNum)
    (p : List Int) (hc : allNonneg (mobiusClear p aNum aDen bNum bDen) = true) :
    0 ≤ evalPoly p x := by
  have hD : (0 : K) < ofNat (aDen * bDen) := ofNat_pos (Nat.mul_pos haD hbD)
  have hA := ofNat_pos (K := K) haD
  have hB := ofNat_pos (K := K) hbD
  have hle : (ofNat (aNum * bDen) : K) ≤ ofNat (bNum * aDen) := by
    rw [ofNat_mul, ofNat_mul]
    exact le_cert (add_le_add (mul_le_left (le_of_lt hB) hax) (mul_le_left (le_of_lt hA) hxb))
      (by ring_in [(ofNat aNum : K), (ofNat bDen : K), (ofNat aDen : K), (ofNat bNum : K), x])
  by_cases hlt : aNum * bDen < bNum * aDen
  · refine nonneg_of_hom (p := ofNat aDen * (ofNat bNum - ofNat bDen * x))
      (q := ofNat bDen * (ofNat aDen * x - ofNat aNum)) (x := x) p
      (mul_nn (le_of_lt hA) (sub_nonneg hxb)) (mul_nn (le_of_lt hB) (sub_nonneg hax)) ?_ ?_ hc
    · refine mul_pos hD ?_
      have h1 := ofNat_lt (K := K) hlt
      rw [ofNat_mul, ofNat_mul] at h1
      refine lt_of_not_le fun q => not_le_of_lt h1 (le_cert q ?_)
      ring_in [(ofNat aNum : K), (ofNat bDen : K), (ofNat aDen : K), (ofNat bNum : K), x]
    · show ofNat (aDen * bDen) * _ * x = ofNat (aNum * bDen) * _ + ofNat (bNum * aDen) * _
      rw [ofNat_mul, ofNat_mul, ofNat_mul]
      ring_in [(ofNat aNum : K), (ofNat bDen : K), (ofNat aDen : K), (ofNat bNum : K), x]
  · have heq : aNum * bDen = bNum * aDen := by
      refine Nat.le_antisymm ?_ (Nat.le_of_not_lt hlt)
      refine Nat.le_of_not_lt fun q => not_le_of_lt (ofNat_lt (K := K) q) hle
    refine nonneg_of_hom (p := 1) (q := 0) (x := x) p zero_le_one le_rfl ?_ ?_ hc
    · rw [add_zero, mul_one]; exact hD
    · show ofNat (aDen * bDen) * _ * x = ofNat (aNum * bDen) * _ + ofNat (bNum * aDen) * _
      rw [add_zero, mul_one, mul_one, mul_zero, add_zero]
      apply le_antisymm
      · rw [heq, ofNat_mul, ofNat_mul]
        exact le_cert (mul_le_left (le_of_lt hA) hxb)
          (by ring_in [(ofNat bDen : K), (ofNat aDen : K), (ofNat bNum : K), x])
      · rw [ofNat_mul, ofNat_mul]
        exact le_cert (mul_le_left (le_of_lt hB) hax)
          (by ring_in [(ofNat bDen : K), (ofNat aDen : K), (ofNat aNum : K), x])

/-- **Soundness of the Moebius certificate** in every ordered field. -/
theorem evalPoly_nonneg_of_mobius (p : List Int) (aNum aDen bNum bDen : Nat)
    (haD : 0 < aDen) (hbD : 0 < bDen) (x : K)
    (hax : ofNat aNum / ofNat aDen ≤ x) (hxb : x ≤ ofNat bNum / ofNat bDen)
    (hc : allNonneg (mobiusClear p aNum aDen bNum bDen) = true) : 0 ≤ evalPoly p x :=
  evalPoly_nonneg_of_cleared haD hbD ((div_le_iff (ofNat_pos haD)).1 hax)
    ((le_div_iff (ofNat_pos hbD)).1 hxb) p hc

end Order

end Taletskii
