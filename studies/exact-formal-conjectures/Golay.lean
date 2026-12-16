prelude
import Init.Data.Nat.Lemmas
import Init.Data.Int.Basic
import Init.Data.List.Basic

/- Finite Golay tests and cyclotomic obstructions. -/
namespace Golay

/-- Possible absolute row sums at the six lengths which fail the test at 1. -/
def misses (t : Nat) : Prop :=
  t ≠ 2*6 ∧ t ≠ 2*14 ∧ t ≠ 2*22 ∧ t ≠ 2*24 ∧ t ≠ 2*28 ∧ t ≠ 2*30

theorem dcObstruction (a b : Nat) : misses (a*a + b*b) := by
  have large : ∀ t : Nat, 64 ≤ t → misses t := by
    intro t h
    exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h),
           Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h),
           Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h),
           Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h),
           Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h),
           Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h)⟩
  cases Nat.lt_or_ge a 8 with
  | inr ha => exact large _ (Nat.le_trans (Nat.mul_self_le_mul_self ha) (Nat.le_add_right _ _))
  | inl ha =>
    cases Nat.lt_or_ge b 8 with
    | inr hb => exact large _ (Nat.le_trans (Nat.mul_self_le_mul_self hb) (Nat.le_add_left _ _))
    | inl hb =>
      have small : ∀ x y : Fin 8, misses (x.val*x.val + y.val*y.val) := by
        unfold misses
        decide
      exact small ⟨a, ha⟩ ⟨b, hb⟩

/-- Even the vanishing leading coefficient is impossible over the indicated fields.
The constant evaluation alone admits the pair of absolute sums (0,6) at length 18. -/
def anisotropic (p : Nat) : Prop :=
  ∀ x y : Fin p, (x.val*x.val + y.val*y.val) % p = 0 → x.val = 0 ∧ y.val = 0

theorem leadingObstruction :
    0^2 + 6^2 = 2*18 ∧ (2*18) % 3 = 0 ∧
    anisotropic 3 ∧ anisotropic 7 ∧ anisotropic 11 := by
  unfold anisotropic
  decide

def a : List Int := [1,-1,-1,-1,-1,-1,-1,1]
def b : List Int := [1,-1,-1,1,1,-1,1,-1]

def corr (row : List Int) (k : Nat) : Int :=
  (List.zipWith (· * ·) row (row.drop k)).sum

def lags := (List.range 7).map fun j => corr a (j+1) + corr b (j+1)

theorem periodicAlias :
    lags = [0,0,2,0,-2,0,0] ∧
    List.zipWith (· + ·) lags lags.reverse = [0,0,0,0,0,0,0] ∧
    (lags.map (fun c => c*c)).sum = 8 := ⟨rfl, rfl, rfl⟩

/-- Coefficient j of 1 + X^k reduced modulo X^d + 1, for j < d. -/
def gramCoeff (d k j : Nat) : Int :=
  (if j = 0 then 1 else 0) + (if k % d = j then (-1 : Int)^(k/d) else 0)

theorem gramDefect :
    let q := 2^56
    let d := q/2
    let k := d+1
    (k-d) * 2^54 < q ∧ gramCoeff d k 0 = 1 ∧ gramCoeff d k 1 = -1 ∧
    ∀ t : Nat, 1^t + 1 = 2 := by
  exact ⟨by decide, rfl, rfl, fun t => congrArg (· + 1) (Nat.one_pow t)⟩

/- Write Eisenstein norms in the form u²+uv+v². For factors of opposite signs
   take absolute values. For factors x ≥ y ≥ 0 use u = x−y, v = y. -/
def norm (u v : Nat) := u*u + u*v + v*v

/-- A multiple of 5 that is a norm loses two factors of 5 in one step. -/
theorem descent (x y k : Nat) (h : norm x y = 5*k) :
    ∃ a b, 5*norm a b = k := by
  have split5 (x : Nat) : ∃ a : Nat, ∃ r : Fin 5, x = 5*a + r.val := by
    induction x with
    | zero => exact ⟨0, ⟨0, by decide⟩, rfl⟩
    | succ x ih =>
      obtain ⟨a, r, h⟩ := ih
      cases Nat.lt_or_ge (r.val+1) 5 with
      | inl lt => exact ⟨a, ⟨r.val+1, lt⟩, congrArg Nat.succ h⟩
      | inr ge =>
        have rs : r.val+1 = 5 := Nat.le_antisymm r.isLt ge
        exact ⟨a+1, ⟨0, by decide⟩, (congrArg Nat.succ h).trans
          ((congrArg (5*a + ·) rs).trans (Nat.mul_succ 5 a).symm)⟩

  have assoc (x y z : Nat) : x*y*z = x*(y*z) := by
    induction z with
    | zero => rfl
    | succ z ih =>
      rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

  have product5 (a b r s : Nat) :
      ∃ k, (5*a+r)*(5*b+s) = 5*k + r*s := by
    refine ⟨a*(5*b+s) + b*r, ?_⟩
    rw [Nat.mul_add 5, Nat.add_assoc, ← assoc 5 b r, Nat.mul_comm (5*b) r,
        ← Nat.mul_add r (5*b) s, ← assoc 5 a _, Nat.mul_comm (5*a) _,
        Nat.mul_comm r _, ← Nat.mul_add, Nat.mul_comm]

  have add5 {x y r s : Nat} (hx : ∃ a, x = 5*a+r) (hy : ∃ b, y = 5*b+s) :
      ∃ c, x+y = 5*c+(r+s) := by
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a+b, ?_⟩
    rw [ha, hb, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm r, Nat.add_assoc]

  have cancel (a b c : Nat) (h : a+b = a+c) : b = c := by
    rw [Nat.add_comm a b, Nat.add_comm a c] at h
    induction a with
    | zero => exact h
    | succ _ ih => exact ih (Nat.succ.inj h)

  -- Both remainders must vanish since their norm is a multiple of 5.
  obtain ⟨a, r, hx⟩ := split5 x
  obtain ⟨b, s, hy⟩ := split5 y
  rw [hx, hy] at h
  have data := add5 (add5 (product5 a a r.val r.val) (product5 a b r.val s.val))
                    (product5 b b s.val s.val)
  obtain ⟨c, hc⟩ := data
  have eq : 5*c + norm r.val s.val = 5*k := hc.symm.trans h
  have ck : c ≤ k := Nat.le_of_mul_le_mul_left
    (eq ▸ Nat.le_add_right (5*c) (norm r.val s.val)) (by decide)
  obtain ⟨j, hj⟩ := Nat.le.dest ck
  rw [← hj, Nat.mul_add] at eq
  have rem := cancel _ _ _ eq
  have bounded : ∀ u v : Fin 5, norm u.val v.val < 5*10 := by decide
  have small : j < 10 := by
    cases Nat.lt_or_ge j 10 with
    | inl lt => exact lt
    | inr ge => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
        (bounded r s) (Nat.le_trans (Nat.mul_le_mul_left 5 ge) (Nat.le_of_eq rem.symm))))
  have table : ∀ u v : Fin 5, ∀ z : Fin 10, norm u.val v.val = 5*z.val →
      u.val = 0 ∧ v.val = 0 := by decide
  have zeros := table r s ⟨j, small⟩ rem
  rw [zeros.1, zeros.2] at h
  have factor (u v : Nat) : (5*u)*(5*v) = 5*(5*(u*v)) := by
    rw [assoc, Nat.mul_comm u (5*v), assoc 5 v u, Nat.mul_comm v u]
  change norm (5*a) (5*b) = 5*k at h
  unfold norm at h
  rw [factor, factor, factor, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
      ← Nat.mul_add] at h
  exact ⟨a,b,Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) (by decide))
       (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) (by decide))⟩

theorem normImpossible (x y : Nat) : norm x y ≠ 15^15 := by
  intro h
  have step (u v m : Nat) (h₀ : 5*norm u v = 5*(5*m)) :
      ∃ a b, 5*norm a b = m :=
    descent u v m (Nat.le_antisymm
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h₀) (by decide))
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h₀.symm) (by decide)))
  obtain ⟨a, b, h₀⟩ := descent x y (5^14*3^15) h
  obtain ⟨c, d, h₁⟩ := step a b (5^12*3^15) h₀
  obtain ⟨e, f, h₂⟩ := step c d (5^10*3^15) h₁
  obtain ⟨g, h, h₃⟩ := step e f (5^8*3^15) h₂
  obtain ⟨i, j, h₄⟩ := step g h (5^6*3^15) h₃
  obtain ⟨k, l, h₅⟩ := step i j (5^4*3^15) h₄
  obtain ⟨m, n, h₆⟩ := step k l (5^2*3^15) h₅
  obtain ⟨u, v, h₇⟩ := step m n (3^15) h₆
  cases Nat.lt_or_ge (norm u v) 2869782 with
  | inl lt =>
    have lower : 5*norm u v ≤ 5*2869781 := Nat.mul_le_mul_left 5 (Nat.le_of_lt_succ lt)
    rw [h₇] at lower
    exact (by decide : ¬ 3^15 ≤ 5*2869781) lower
  | inr ge =>
    have upper := Nat.mul_le_mul_left 5 ge
    rw [h₇] at upper
    exact (by decide : ¬ 5*2869782 ≤ 3^15) upper

#print axioms dcObstruction
#print axioms leadingObstruction
#print axioms periodicAlias
#print axioms gramDefect
#print axioms descent
#print axioms normImpossible
end Golay
