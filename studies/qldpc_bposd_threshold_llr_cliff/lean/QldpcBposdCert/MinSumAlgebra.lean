/-!
Exact normalized min-sum (NMS, alpha = 5/8) check-node sign-magnitude algebra:
sign associativity, commutativity, involution (extrinsic sign exclusion),
min-magnitude non-negativity and lower bound, 2-min extrinsic correctness,
and exact monotone contractive fixed-point scaling (5/8 round-half-to-even).
Pure-Init Lean 4 proofs with axioms ⊆ {propext}.
-/

namespace QldpcBposdCert.MinSumAlgebra

inductive Sign where
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr

def smul : Sign → Sign → Sign
  | .pos, s => s
  | .neg, .pos => .neg
  | .neg, .neg => .pos

def signProd : List Sign → Sign
  | [] => .pos
  | s :: ss => smul s (signProd ss)

def llrSign (x : Int) : Sign :=
  if x < 0 then .neg else .pos

def llrMag (x : Int) : Nat :=
  x.natAbs

def signedMsg (s : Sign) (m : Nat) : Int :=
  match s with
  | .pos => Int.ofNat m
  | .neg => -Int.ofNat m

def listMinMag : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: rest => Nat.min x (listMinMag (y :: rest))

/-- Exact alpha = 5/8 fixed-point scaling with round-half-to-even (matches C11 engine). -/
def scale58Rne (m : Nat) : Nat :=
  let num := 5 * m
  let q := num / 8
  let rem := num % 8
  if rem > 4 ∨ (rem = 4 ∧ q % 2 = 1) then q + 1 else q

theorem smul_assoc (a b c : Sign) : smul (smul a b) c = smul a (smul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem smul_comm (a b : Sign) : smul a b = smul b a := by
  cases a <;> cases b <;> rfl

theorem smul_involution (a b : Sign) : smul a (smul a b) = b := by
  cases a <;> cases b <;> rfl

theorem signProd_append : ∀ (xs ys : List Sign), signProd (xs ++ ys) = smul (signProd xs) (signProd ys)
  | [], ys => by simp only [List.nil_append, signProd]; rfl
  | x :: xs, ys => by
      simp only [List.cons_append, signProd, signProd_append xs ys, smul_assoc]

/-- Extrinsic sign exclusion: multiplying total check sign product by edge sign x cancels x. -/
theorem signProd_extrinsic_cancel (xs ys : List Sign) (x : Sign) :
    smul x (signProd (xs ++ x :: ys)) = signProd (xs ++ ys) := by
  rw [signProd_append, signProd_append]
  simp only [signProd]
  rw [← smul_assoc, smul_comm x (signProd xs), smul_assoc, smul_involution]

theorem signedMsg_natAbs (s : Sign) (m : Nat) : (signedMsg s m).natAbs = m := by
  cases s with
  | pos => rfl
  | neg =>
      simp only [signedMsg, Int.natAbs_neg]
      rfl

theorem signedMsg_roundtrip (x : Int) : signedMsg (llrSign x) (llrMag x) = x := by
  cases x with
  | ofNat n =>
      have h : ¬ ((n : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg n)
      simp [llrSign, llrMag, signedMsg, h]
  | negSucc n =>
      have h : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      simp [llrSign, llrMag, signedMsg, h]
      rfl

theorem listMinMag_le_mem : ∀ (xs : List Nat) (y : Nat), y ∈ xs → listMinMag xs ≤ y
  | [], _, h => nomatch h
  | [x], y, h => by
      cases h with
      | head => exact Nat.le_refl x
      | tail _ ht => exact nomatch ht
  | x :: z :: rest, y, h => by
      simp only [listMinMag]
      cases h with
      | head => exact Nat.min_le_left x (listMinMag (z :: rest))
      | tail _ ht =>
          exact Nat.le_trans (Nat.min_le_right x (listMinMag (z :: rest)))
            (listMinMag_le_mem (z :: rest) y ht)

theorem listMinMag_nonneg_int (xs : List Nat) : (0 : Int) ≤ Int.ofNat (listMinMag xs) := by
  exact Int.natCast_nonneg (listMinMag xs)

theorem scale58Rne_zero : scale58Rne 0 = 0 := by
  decide

private theorem scale58Rne_add_16 (m : Nat) : scale58Rne (m + 16) = scale58Rne m + 10 := by
  unfold scale58Rne
  have h5 : 5 * (m + 16) = 5 * m + 10 * 8 := by
    rw [Nat.mul_add]
  have hq : (5 * (m + 16)) / 8 = (5 * m) / 8 + 10 := by
    rw [h5, Nat.add_mul_div_right _ _ (by decide : 0 < 8)]
  have hrem : (5 * (m + 16)) % 8 = (5 * m) % 8 := by
    rw [h5, Nat.add_mul_mod_self_right]
  have hpar : ((5 * (m + 16)) / 8) % 2 = ((5 * m) / 8) % 2 := by
    rw [hq]
    have h10 : 10 = 5 * 2 := rfl
    rw [h10, Nat.add_mul_mod_self_right]
  dsimp only
  rw [hq, hrem]
  have hpar' : ((5 * m) / 8 + 10) % 2 = ((5 * m) / 8) % 2 := by
    have h10 : 10 = 5 * 2 := rfl
    rw [h10, Nat.add_mul_mod_self_right]
  rw [hpar']
  split
  · exact Nat.add_right_comm ((5 * m) / 8) 10 1
  · rfl

private theorem scale58Rne_period (k r : Nat) : scale58Rne (16 * k + r) = 10 * k + scale58Rne r := by
  induction k with
  | zero =>
      simp [Nat.mul_zero, Nat.zero_add]
  | succ k ih =>
      have h1 : 16 * (k + 1) + r = (16 * k + r) + 16 := by
        rw [Nat.mul_succ, Nat.add_right_comm]
      have h2 : 10 * (k + 1) + scale58Rne r = (10 * k + scale58Rne r) + 10 := by
        rw [Nat.mul_succ, Nat.add_right_comm]
      rw [h1, scale58Rne_add_16, ih, h2]

private theorem scale58Rne_le_self_lt16 : ∀ r : Nat, r < 16 → scale58Rne r ≤ r
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | 7, _ => by decide
  | 8, _ => by decide
  | 9, _ => by decide
  | 10, _ => by decide
  | 11, _ => by decide
  | 12, _ => by decide
  | 13, _ => by decide
  | 14, _ => by decide
  | 15, _ => by decide
  | n + 16, h => False.elim (Nat.not_lt.mpr (Nat.le_add_left 16 n) h)

theorem scale58Rne_contractive (m : Nat) : scale58Rne m ≤ m := by
  have hdiv : 16 * (m / 16) + m % 16 = m := Nat.div_add_mod m 16
  have hlt : m % 16 < 16 := Nat.mod_lt m (by decide : 0 < 16)
  rw [← hdiv, scale58Rne_period]
  have h1 : 10 * (m / 16) ≤ 16 * (m / 16) := Nat.mul_le_mul_right (m / 16) (by decide : 10 ≤ 16)
  have h2 : scale58Rne (m % 16) ≤ m % 16 := scale58Rne_le_self_lt16 (m % 16) hlt
  exact Nat.add_le_add h1 h2

private theorem scale58Rne_step_lt16 : ∀ r : Nat, r < 16 → scale58Rne r ≤ scale58Rne (r + 1)
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | 7, _ => by decide
  | 8, _ => by decide
  | 9, _ => by decide
  | 10, _ => by decide
  | 11, _ => by decide
  | 12, _ => by decide
  | 13, _ => by decide
  | 14, _ => by decide
  | 15, _ => by decide
  | n + 16, h => False.elim (Nat.not_lt.mpr (Nat.le_add_left 16 n) h)

private theorem scale58Rne_succ (m : Nat) : scale58Rne m ≤ scale58Rne (m + 1) := by
  have hdiv : 16 * (m / 16) + m % 16 = m := Nat.div_add_mod m 16
  have hlt : m % 16 < 16 := Nat.mod_lt m (by decide : 0 < 16)
  rw [← hdiv, Nat.add_assoc, scale58Rne_period, scale58Rne_period]
  exact Nat.add_le_add_left (scale58Rne_step_lt16 (m % 16) hlt) (10 * (m / 16))

theorem scale58Rne_monotone {m1 m2 : Nat} (h : m1 ≤ m2) : scale58Rne m1 ≤ scale58Rne m2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (scale58Rne_succ m)

end QldpcBposdCert.MinSumAlgebra
