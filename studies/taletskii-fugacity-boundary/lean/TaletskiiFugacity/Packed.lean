import TaletskiiFugacity.PolyCert

/-!
# A fast kernel route to `allNonneg (mobiusClear ...)`

`fastCert` packs the cleared polynomial into one integer in a base larger than twice
every coefficient, and reads the digits back. `mobiusClear_of_fastCert` shows that
success implies the list certificate, so nothing is trusted beyond the kernel.
-/

namespace Taletskii

open CommRing

/-- `Int` as a commutative ring. It is a local instance only, so that `Int` terms elsewhere keep
their standard operations. -/
@[reducible] def intCommRing : CommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  mul_add := Int.mul_add

attribute [local instance] intCommRing

theorem ofNat_int (n : Nat) : (ofNat n : Int) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ofNat_succ, ih]; rfl

theorem ofInt_int (z : Int) : (ofInt z : Int) = z := by
  cases z with
  | ofNat n => exact ofNat_int n
  | negSucc n => show -(ofNat (n + 1) : Int) = _; rw [ofNat_int]; rfl

/-- Bound on the coefficients, paired with a power of `2 * D`. -/
def boundAux (A B D : Nat) : List Int → Nat × Nat
  | [] => (0, 1)
  | c :: p => match boundAux A B D p with
    | (b, e) => (c.natAbs * e + (A + B) * b, (D + D) * e)

/-- Value of `mobiusAux` at `u = Z`, computed without lists. -/
def packAux (V T : Int) : List Int → Int × Int
  | [] => (0, 1)
  | c :: p => match packAux V T p with
    | (r, w) => forceZ (c * w + V * r) fun r' => forceZ (T * w) fun w' => (r', w')

/-- The lowest `n` digits in base `Z` are all below `Z / 2`, and nothing else remains. -/
def smallDigits (Z : Nat) : Nat → Nat → Bool
  | 0, m => Nat.beq m 0
  | n + 1, m => Nat.blt (2 * (m % Z)) Z && smallDigits Z n (m / Z)

def isDigits (Z n : Nat) : Int → Bool
  | Int.ofNat m => smallDigits Z n m
  | Int.negSucc _ => false

def packedCheck (A B D Z : Nat) (p : List Int) : Bool :=
  isDigits Z p.length (packAux ((A : Int) + B * Z) ((D : Int) + D * Z) p).1

/-- The fast check for `allNonneg (mobiusClear p aNum aDen bNum bDen)`. -/
def fastCert (p : List Int) (aNum aDen bNum bDen : Nat) : Bool :=
  packedCheck (aNum * bDen) (bNum * aDen) (aDen * bDen)
    (2 * (boundAux (aNum * bDen) (bNum * aDen) (aDen * bDen) p).1 + 1) p

def nrm : List Int → Nat
  | [] => 0
  | c :: r => c.natAbs + nrm r

theorem nrm_padd (p q : List Int) : nrm (padd p q) ≤ nrm p + nrm q := by
  induction p generalizing q with
  | nil => simp only [padd, nrm]; omega
  | cons a p ih => cases q with
    | nil => simp only [padd, nrm]; omega
    | cons b q => have := ih q; simp only [padd, nrm]; omega

theorem nrm_pscale (c : Int) (p : List Int) : nrm (pscale c p) = c.natAbs * nrm p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [pscale, nrm, ih, Int.natAbs_mul, Nat.mul_add]

theorem nrm_snoc (p : List Int) : nrm (p ++ [0]) = nrm p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append, nrm, ih]

theorem nrm_mulLin (A B : Nat) (r : List Int) : nrm (mulLin A B r) ≤ (A + B) * nrm r := by
  have h := nrm_padd (pscale A (r ++ [0])) (0 :: pscale B r)
  simp only [nrm, nrm_pscale, nrm_snoc, Int.natAbs_natCast, Int.natAbs_zero, Nat.zero_add] at h
  rw [Nat.add_mul]; exact h

theorem nrm_mobiusAux (A B D : Nat) (p : List Int) :
    nrm (mobiusAux A B D p).1 ≤ (boundAux A B D p).1 ∧
    nrm (mobiusAux A B D p).2 ≤ (boundAux A B D p).2 := by
  induction p with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons c p ih =>
    simp only [mobiusAux, forceP_eq, boundAux]
    refine ⟨Nat.le_trans (nrm_padd _ _) (Nat.add_le_add ?_ ?_), ?_⟩
    · rw [nrm_pscale]; exact Nat.mul_le_mul_left _ ih.2
    · exact Nat.le_trans (nrm_mulLin _ _ _) (Nat.mul_le_mul_left _ ih.1)
    · exact Nat.le_trans (nrm_mulLin _ _ _) (Nat.mul_le_mul_left _ ih.2)

theorem eval_snoc (p : List Int) (x : Int) : evalPoly (p ++ [0]) x = evalPoly p x := by
  induction p with
  | nil => show (0 : Int) + x * 0 = 0; rw [Int.mul_zero, Int.add_zero]
  | cons a p ih => show ofInt a + x * evalPoly (p ++ [0]) x = _; rw [ih]; rfl

theorem eval_mulLin (A B Z : Int) (r : List Int) :
    evalPoly (mulLin A B r) Z = (A + B * Z) * evalPoly r Z := by
  rw [mulLin, eval_padd, eval_pscale, eval_snoc, ofInt_int]
  show _ + ((0 : Int) + Z * evalPoly (pscale B r) Z) = _
  rw [eval_pscale, ofInt_int, Int.zero_add, Int.add_mul, Int.mul_assoc B Z,
    Int.mul_left_comm Z B]

theorem eval_mobiusAux (A B D Z : Int) (p : List Int) :
    evalPoly (mobiusAux A B D p).1 Z = (packAux (A + B * Z) (D + D * Z) p).1 ∧
    evalPoly (mobiusAux A B D p).2 Z = (packAux (A + B * Z) (D + D * Z) p).2 := by
  induction p with
  | nil => exact ⟨rfl, eval_one Z⟩
  | cons c p ih =>
    simp only [mobiusAux, forceP_eq, packAux, forceZ_eq]
    rw [eval_padd, eval_pscale, eval_mulLin, eval_mulLin, ih.1, ih.2, ofInt_int]
    exact ⟨rfl, rfl⟩

theorem allNonneg_of_digits {Z : Nat} : ∀ (r : List Int) (m : Nat), 2 * nrm r < Z →
    evalPoly r (Z : Int) = m → smallDigits Z r.length m = true → allNonneg r = true
  | [], _, _, _, _ => rfl
  | c :: r, m, hb, he, hd => by
    simp only [nrm] at hb
    simp only [List.length_cons, smallDigits, Bool.and_eq_true] at hd
    have hlt : 2 * (m % Z) < Z := Nat.le_of_ble_eq_true hd.1
    have hm := Nat.mod_add_div m Z
    have he' : c + (Z : Int) * evalPoly r (Z : Int) = m := by
      have : ofInt c + (Z : Int) * evalPoly r (Z : Int) = m := he
      rwa [ofInt_int] at this
    have hm' : ((m % Z : Nat) : Int) + (Z : Int) * ((m / Z : Nat) : Int) = m := by
      rw [← Int.natCast_mul, ← Int.natCast_add, hm]
    have key : (Z : Int) * (((m / Z : Nat) : Int) - evalPoly r (Z : Int)) = c - (m % Z : Nat) := by
      rw [Int.mul_sub]; omega
    have hq : ((m / Z : Nat) : Int) - evalPoly r (Z : Int) = 0 := by
      generalize ((m / Z : Nat) : Int) - evalPoly r (Z : Int) = q at key
      have hZ : (0 : Int) ≤ Z := Int.natCast_nonneg Z
      by_cases h1 : 1 ≤ q
      · have := Int.mul_le_mul_of_nonneg_left h1 hZ; omega
      · by_cases h2 : q ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left h2 hZ; omega
        · omega
    rw [hq, Int.mul_zero] at key
    have ih := allNonneg_of_digits r (m / Z) (by omega) (by omega) hd.2
    have hc : c = Int.ofNat (m % Z) := by
      show c = ((m % Z : Nat) : Int); omega
    rw [hc]; exact ih

/-- The fast check implies the list certificate. -/
theorem mobiusClear_of_fastCert {p : List Int} {aNum aDen bNum bDen : Nat}
    (h : fastCert p aNum aDen bNum bDen = true) :
    allNonneg (mobiusClear p aNum aDen bNum bDen) = true := by
  simp only [fastCert, packedCheck] at h
  generalize hA : aNum * bDen = A at h
  generalize hB : bNum * aDen = B at h
  generalize hD : aDen * bDen = D at h
  rw [mobiusClear, hA, hB, hD]
  generalize hZ : 2 * (boundAux A B D p).1 + 1 = Z at h
  have e := (eval_mobiusAux (A : Int) B D Z p).1
  have hn := (nrm_mobiusAux A B D p).1
  revert h
  rw [← e]
  cases hv : evalPoly (mobiusAux (A : Int) B D p).1 (Z : Int) with
  | negSucc m => intro h; cases h
  | ofNat m =>
    intro h
    refine allNonneg_of_digits _ m (by omega) hv ?_
    rw [(length_mobiusAux (A : Int) B D p).1]
    exact h

end Taletskii
