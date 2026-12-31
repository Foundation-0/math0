import VPVNP.Bounded3CNF

/-!
# Register-operation path costs and rational exponent scaling

Per-operation costs bounded by `4`, path costs bounded by `4 * T`, the
exclusion-step bound `4 * T + 3`, the gate-convention bound `3 * r + 2`, and
exact rational scaling `scale a k = a / k` with strict decrease for `k > 1`.
-/

namespace VPVNP

inductive RegOp where
  | add
  | sub
  | mul
  | divOp
deriving DecidableEq, BEq, Repr

def regOpCost : RegOp → Nat
  | .add => 4
  | .sub => 4
  | .mul => 2
  | .divOp => 2

theorem regOpCost_le_four (op : RegOp) : regOpCost op ≤ 4 := by
  cases op <;> decide

def pathCost : List RegOp → Nat
  | [] => 0
  | op :: ops => regOpCost op + pathCost ops

theorem pathCost_le_four_mul_length : ∀ ops : List RegOp,
    pathCost ops ≤ 4 * ops.length := by
  intro ops
  induction ops with
  | nil => decide
  | cons op ops ih =>
      show regOpCost op + pathCost ops ≤ 4 * (ops.length + 1)
      have h := regOpCost_le_four op
      omega

def exclusionStepBound (T : Nat) : Nat := 4 * T + 3

theorem ec_bound_from_path (ops : List RegOp) :
    pathCost ops + 3 ≤ exclusionStepBound ops.length := by
  unfold exclusionStepBound
  have h := pathCost_le_four_mul_length ops
  omega

def gateConventionBound (r : Nat) : Nat := 3 * r + 2

theorem gateConventionBound_eq (r : Nat) : gateConventionBound r = 3 * r + 2 := rfl

namespace ExponentTransfer

def scale (a : Rat) (k : Nat) : Rat := a / (k : Rat)

theorem scale_def (a : Rat) (k : Nat) : scale a k = a / (k : Rat) := rfl

theorem scale_pos (a : Rat) (ha : 0 < a) (k : Nat) (hk : 0 < k) :
    0 < scale a k := by
  unfold scale
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hk))

theorem scale_lt_self (a : Rat) (ha : 0 < a) {k : Nat} (hk : 1 < k) :
    scale a k < a := by
  unfold scale
  have hkpos : (0 : Rat) < (k : Rat) :=
    Rat.natCast_pos.mpr (Nat.lt_trans Nat.zero_lt_one hk)
  rw [Rat.div_lt_iff hkpos]
  have h1k : (1 : Rat) < (k : Rat) := Rat.natCast_lt_natCast.mpr hk
  have hm : a * 1 < a * (k : Rat) := Rat.mul_lt_mul_of_pos_left h1k ha
  rw [Rat.mul_one] at hm
  exact hm

theorem scale_three_pos (a : Rat) (ha : 0 < a) : 0 < scale a 3 :=
  scale_pos a ha 3 (by decide)

theorem scale_three_lt_self (a : Rat) (ha : 0 < a) : scale a 3 < a :=
  scale_lt_self a ha (by decide)

def transport (γ a : Rat) (k : Nat) : Rat × Rat := (γ, scale a k)

theorem transport_fst (γ a : Rat) (k : Nat) : (transport γ a k).1 = γ := rfl

theorem transport_snd (γ a : Rat) (k : Nat) : (transport γ a k).2 = scale a k := rfl

theorem transport_preserves_exponent (γ a : Rat) (k : Nat) :
    (transport γ a k).1 = γ := rfl

end ExponentTransfer

end VPVNP
