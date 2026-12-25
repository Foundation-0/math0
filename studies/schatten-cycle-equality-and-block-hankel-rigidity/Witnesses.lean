import DyadicRigidity
import KrylovHankel

/-!
Two by two witnesses for the conditions in `power_equality` and `pair_equality`.

* `J` is nilpotent: every power `J^(q/2)` with `q ≥ 4` is symmetric, yet the gap never closes.
* `R` is normal with eigenvalues `1 ± i`: equality fails at `q = 2, 4` and holds from `q = 8`.
* `Y = diag(1,-1)` and the swap `W` are symmetric but not Gram: equality in the pair lock
  holds from `q = 8` although `Y ≠ W` and `YW ≠ WY`.
* The quarter turn `K` gives a moment sequence `⟨e₁, K^k e₁⟩` whose Hankel form is negative
  somewhere, so the symmetry hypothesis in `hankel_psd` cannot be dropped.
-/

namespace SchattenHankel

def m2 (a b c d : Q) : Mat 2 := fun i j =>
  if i.val = 0 then (if j.val = 0 then a else b) else (if j.val = 0 then c else d)

theorem fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

theorem fsum2 (f : Fin 2 → Q) : fsum 2 f = f 0 + f 1 := by
  simp only [fsum]
  grind

theorem mul_m2 (a b c d e f g h : Q) :
    mul (m2 a b c d) (m2 e f g h) = m2 (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h) := by
  funext i j
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
    simp [mul, fsum2, m2]

theorem tp_m2 (a b c d : Q) : tp (m2 a b c d) = m2 a c b d := by
  funext i j
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;> simp [tp, m2]

theorem tr_m2 (a b c d : Q) : tr (m2 a b c d) = a + d := by
  simp [tr, fsum2, m2]

theorem m2_congr {a b c d a' b' c' d' : Q} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : m2 a b c d = m2 a' b' c' d' := by
  subst h1 h2 h3 h4; rfl

theorem m2_entry01 {a b c d a' b' c' d' : Q} (h : m2 a b c d = m2 a' b' c' d') : b = b' := by
  have := congrFun (congrFun h 0) 1
  simpa [m2] using this

theorem m2_entry00 {a b c d a' b' c' d' : Q} (h : m2 a b c d = m2 a' b' c' d') : a = a' := by
  have := congrFun (congrFun h 0) 0
  simpa [m2] using this

/-- Powers of a matrix fixed by multiplication on both sides. -/
theorem pw_idem {E : Mat 2} (h : mul E E = E) (k : Nat) : pw E k = E := by
  induction k with
  | zero => rfl
  | succ k ih => show mul E (pw E k) = E; rw [ih, h]

/-! ## The nilpotent witness -/

def J : Mat 2 := m2 0 1 0 0

theorem J_sq : mul J J = zero := by
  unfold J; rw [mul_m2]
  funext i j
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;> simp [m2, zero] <;> grind

theorem J_pw_zero (k : Nat) : pw J (k + 1) = zero := by
  induction k with
  | zero => exact J_sq
  | succ k ih => show mul J (pw J (k + 1)) = zero; rw [ih, mul_zero]

theorem J_not_normal : ¬ Normal J := by
  unfold Normal J
  rw [tp_m2, mul_m2, mul_m2]
  intro h
  have := m2_entry00 h
  grind

/-- Every dyadic power `J^(q/2)` with `q ≥ 4` is symmetric (it is zero). -/
theorem J_power_sym (m : Nat) : Sym (pw J (dy (m + 1))) := by
  show tp (pw J (2 * dy m + 1)) = pw J (2 * dy m + 1)
  rw [J_pw_zero]
  rfl

/-- Normality cannot be dropped: the gap is exactly one at every depth. -/
theorem J_gap (m : Nat) :
    tr (pw J (dy (m + 1))) = 0 ∧ tr (pw (mul (tp J) J) (dy m)) = 1 := by
  have e : mul (tp J) J = m2 0 0 0 1 := by
    unfold J; rw [tp_m2, mul_m2]; exact m2_congr (by grind) (by grind) (by grind) (by grind)
  have idem : mul (m2 0 0 0 1) (m2 0 0 0 1) = m2 0 0 0 1 := by
    rw [mul_m2]; exact m2_congr (by grind) (by grind) (by grind) (by grind)
  constructor
  · show tr (pw J (2 * dy m + 1)) = 0
    rw [J_pw_zero]
    exact tr_zero
  · rw [e, pw_idem idem, tr_m2]
    grind

/-! ## The scaled rotation witness -/

def R : Mat 2 := m2 1 (-1) 1 1

theorem R_normal : Normal R := by
  unfold Normal R
  rw [tp_m2, mul_m2, mul_m2]
  exact m2_congr (by grind) (by grind) (by grind) (by grind)

theorem R_sq : mul R R = m2 0 (-2) 2 0 := by
  unfold R; rw [mul_m2]; exact m2_congr (by grind) (by grind) (by grind) (by grind)

theorem R_fourth : mul (mul R R) (mul R R) = m2 (-4) 0 0 (-4) := by
  rw [R_sq, mul_m2]; exact m2_congr (by grind) (by grind) (by grind) (by grind)

/-- `R^(q/2)` is symmetric exactly when `q ≥ 8`. -/
theorem R_power_sym (m : Nat) : Sym (pw R (dy m)) ↔ 2 ≤ m := by
  match m with
  | 0 =>
    refine ⟨fun h => ?_, fun h => absurd h (by omega)⟩
    exfalso
    have h' : tp R = R := h
    unfold R at h'
    rw [tp_m2] at h'
    have := m2_entry01 h'
    grind
  | 1 =>
    refine ⟨fun h => ?_, fun h => absurd h (by omega)⟩
    exfalso
    have h' : tp (mul R R) = mul R R := h
    rw [R_sq, tp_m2] at h'
    have := m2_entry01 h'
    grind
  | k + 2 =>
    simp only [Nat.le_add_left, iff_true]
    have e : pw R (dy (k + 2)) = pw (mul (mul R R) (mul R R)) (dy k) := by
      rw [pw_sq, pw_sq]
      rfl
    rw [e, R_fourth]
    apply sym_pw
    unfold Sym
    rw [tp_m2]

/-- The depth at which equality first holds can exceed the first level: for `R` the lock
is strict at `q = 2, 4` and sharp for every `q ≥ 8`. -/
theorem R_depth (m : Nat) :
    tr (pw R (dy (m + 1))) = tr (pw (mul (tp R) R) (dy m)) ↔ 2 ≤ m := by
  rw [power_equality, R_power_sym]
  exact ⟨fun h => h.2, fun h => ⟨R_normal, h⟩⟩

/-! ## Symmetric pairs that are not Gram -/

def Ys : Mat 2 := m2 1 0 0 (-1)
def Ws : Mat 2 := m2 0 1 1 0

theorem Ys_sym : Sym Ys := by unfold Sym Ys; rw [tp_m2]
theorem Ws_sym : Sym Ws := by unfold Sym Ws; rw [tp_m2]

theorem Ys_ne_Ws : Ys ≠ Ws := by
  intro h
  have := m2_entry01 h
  grind

theorem Ys_Ws_noncommuting : mul Ys Ws ≠ mul Ws Ys := by
  unfold Ys Ws
  rw [mul_m2, mul_m2]
  intro h
  have := m2_entry01 h
  grind

/-- The pair lock for `Ys, Ws` is attained exactly from `q = 8` on. -/
theorem signed_pair_depth (m : Nat) :
    2 * tr (pw (mul Ys Ws) (dy m)) = tr (pw Ys (dy (m + 1))) + tr (pw Ws (dy (m + 1))) ↔
      2 ≤ m := by
  have one : mul (m2 1 0 0 1) (m2 1 0 0 1) = m2 1 0 0 1 := by
    rw [mul_m2]; exact m2_congr (by grind) (by grind) (by grind) (by grind)
  have y2 : mul Ys Ys = m2 1 0 0 1 := by
    unfold Ys; rw [mul_m2]; exact m2_congr (by grind) (by grind) (by grind) (by grind)
  have w2 : mul Ws Ws = m2 1 0 0 1 := by
    unfold Ws; rw [mul_m2]; exact m2_congr (by grind) (by grind) (by grind) (by grind)
  have k1 : mul Ys Ws = m2 0 1 (-1) 0 := by
    unfold Ys Ws; rw [mul_m2]; exact m2_congr (by grind) (by grind) (by grind) (by grind)
  have k2 : mul (m2 0 1 (-1) 0) (m2 0 1 (-1) 0) = m2 (-1) 0 0 (-1) := by
    rw [mul_m2]; exact m2_congr (by grind) (by grind) (by grind) (by grind)
  have k4 : mul (m2 (-1) 0 0 (-1)) (m2 (-1) 0 0 (-1)) = m2 1 0 0 1 := by
    rw [mul_m2]; exact m2_congr (by grind) (by grind) (by grind) (by grind)
  have rhs : tr (pw Ys (dy (m + 1))) + tr (pw Ws (dy (m + 1))) = 4 := by
    show tr (pw Ys (2 * dy m + 1)) + tr (pw Ws (2 * dy m + 1)) = 4
    rw [← pw_sq, ← pw_sq, y2, w2, pw_idem one, tr_m2]
    grind
  rw [rhs, k1]
  match m with
  | 0 =>
    show 2 * tr (m2 0 1 (-1) 0) = 4 ↔ 2 ≤ 0
    rw [tr_m2]
    refine ⟨fun h => ?_, fun h => absurd h (by omega)⟩
    exfalso
    grind
  | 1 =>
    show 2 * tr (mul (m2 0 1 (-1) 0) (m2 0 1 (-1) 0)) = 4 ↔ 2 ≤ 1
    rw [k2, tr_m2]
    refine ⟨fun h => ?_, fun h => absurd h (by omega)⟩
    exfalso
    grind
  | k + 2 =>
    simp only [Nat.le_add_left, iff_true]
    have e : pw (m2 0 1 (-1) 0) (dy (k + 2)) =
        pw (mul (mul (m2 0 1 (-1) 0) (m2 0 1 (-1) 0))
          (mul (m2 0 1 (-1) 0) (m2 0 1 (-1) 0))) (dy k) := by
      rw [pw_sq, pw_sq]
      rfl
    rw [e, k2, k4, pw_idem one, tr_m2]
    grind

/-! ## A non-symmetric moment sequence -/

def K : Mat 2 := m2 0 (-1) 1 0
def e1 : Vec 2 := fun i => if i.val = 0 then 1 else 0

/-- The sequence `⟨e₁, K^k e₁⟩ = (1, 0, -1, …)` has Hankel form `-1` at `v = x`. -/
def turnSeq : Seq 1 := fun k _ _ => dot e1 (vpow K k e1)
def degreeOne : Nat → Fin 1 → Q := fun j _ => if j = 1 then 1 else 0

theorem quarter_turn_indefinite : quad turnSeq 1 degreeOne = -1 := by
  simp [quad, hank, nsum, fsum, vpow, mv, dot, K, m2, e1, turnSeq, degreeOne]
  grind

end SchattenHankel
