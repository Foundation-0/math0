import Algebra

/-!
Equality in the dyadic Schatten power lock.

With `q = 2^(m+1)` and `S_q(A) = tr((AᵀA)^(q/2))`, we prove

* `tr(A^q) ≤ S_q(A)`, with equality iff `AᵀA = AAᵀ` and `A^(q/2)` is symmetric;
* `2 tr((YW)^(q/2)) ≤ tr(Y^q) + tr(W^q)` for symmetric `Y, W`, with equality for Gram
  matrices iff `Y = W`;
* uniqueness of dyadic roots of Gram matrices.

The two inequalities are proved together by induction on `m`. No eigenvalues are used.
-/

namespace SchattenHankel

variable {n : Nat}

/-- `dy m = 2^m - 1`, so `pw A (dy m)` is `A^(2^m)`. -/
def dy : Nat → Nat
  | 0 => 0
  | m + 1 => 2 * dy m + 1

theorem dy_succ_eq (m : Nat) : dy m + 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show 2 * dy m + 1 + 1 = 2 ^ (m + 1)
    rw [Nat.pow_succ]
    omega

/-! ## Two-factor identities -/

theorem tr_self_eq_ip (A : Mat n) : tr (mul (tp A) A) = ip A A := (ip_tr A A).symm

/-- `2 (tr(AᵀA) - tr(A²)) = ‖A - Aᵀ‖²`. -/
theorem base_gap (A : Mat n) :
    2 * (tr (mul (tp A) A) - tr (mul A A)) = ip (sub A (tp A)) (sub A (tp A)) := by
  rw [ip_sub_sub, ip_tp, ip_tr A (tp A), ← tp_mul, tr_tp, tr_self_eq_ip]
  grind

/-- `tr(Y²) - 2 tr(YW) + tr(W²) = ‖Y - W‖²` for symmetric `Y, W`. -/
theorem pair_gap {Y W : Mat n} (hY : Sym Y) (hW : Sym W) :
    tr (mul Y Y) - 2 * tr (mul Y W) + tr (mul W W) = ip (sub Y W) (sub Y W) := by
  rw [ip_sub_sub, ip_tr, ip_tr Y W, ip_tr W W, hY, hW]

/-! ## Gram square roots -/

theorem gram_annihilates {U D : Mat n} (hU : Gram U)
    (h : tr (mul (tp D) (mul U D)) = 0) : mul U D = zero := by
  obtain ⟨X, rfl⟩ := hU
  rw [← ip_mul_self] at h
  rw [mul_assoc, ip_self_eq_zero h, mul_zero]

theorem gram_quad_nonneg {U : Mat n} (hU : Gram U) (D : Mat n) :
    0 ≤ tr (mul (tp D) (mul U D)) := by
  obtain ⟨X, rfl⟩ := hU
  rw [← ip_mul_self]
  exact ip_self_nonneg _

theorem tr_zero : tr (zero : Mat n) = 0 := fsum_zero n

/-- Gram matrices with equal squares are equal. -/
theorem gram_root {U V : Mat n} (hU : Gram U) (hV : Gram V) (h : mul U U = mul V V) :
    U = V := by
  have sU := gram_sym hU
  have sV := gram_sym hV
  have sD : tp (sub U V) = sub U V := by rw [tp_sub, sU, sV]
  -- the two Gram quadratic forms in `D = U - V` add up to zero
  have key : tr (mul (tp (sub U V)) (mul U (sub U V))) +
      tr (mul (tp (sub U V)) (mul V (sub U V))) = 0 := by
    rw [sD]
    simp only [mul_sub_left, mul_sub_right, tr_sub]
    have e1 : tr (mul U (mul U U)) = tr (mul U (mul V V)) := by rw [h]
    have e2 : tr (mul V (mul V V)) = tr (mul V (mul U U)) := by rw [h]
    have e3 : tr (mul U (mul U V)) = tr (mul U (mul V U)) := tr_rot U U V
    have e4 : tr (mul V (mul U V)) = tr (mul U (mul V V)) := tr_rot V U V
    have e5 : tr (mul V (mul V U)) = tr (mul V (mul U V)) := tr_rot V V U
    have e6 : tr (mul U (mul V U)) = tr (mul V (mul U U)) := tr_rot U V U
    grind
  have q1 := gram_quad_nonneg hU (sub U V)
  have q2 := gram_quad_nonneg hV (sub U V)
  have z1 : mul U (sub U V) = zero := gram_annihilates hU (by grind)
  have z2 : mul V (sub U V) = zero := gram_annihilates hV (by grind)
  have dd : mul (sub U V) (sub U V) = zero := by
    rw [mul_sub_right, z1, z2, sub_self]
  have ipz : ip (sub U V) (sub U V) = 0 := by
    rw [ip_tr, sD, dd, tr_zero]
  exact sub_eq_zero (ip_self_eq_zero ipz)

/-- Gram matrices with equal `2^m`-th powers are equal. -/
theorem dyadic_root {U V : Mat n} (hU : Gram U) (hV : Gram V) (m : Nat)
    (h : pw U (dy m) = pw V (dy m)) : U = V := by
  induction m generalizing U V with
  | zero => exact h
  | succ m ih =>
    have h' : pw (mul U U) (dy m) = pw (mul V V) (dy m) := by
      rw [pw_sq, pw_sq]
      exact h
    exact gram_root hU hV
      (ih (gram_sq (gram_sym hU)) (gram_sq (gram_sym hV)) h')

/-! ## Normality -/

theorem normal_sq {A : Mat n} (h : Normal A) : Normal (mul A A) := by
  unfold Normal at *
  have l : mul (mul (tp A) (tp A)) (mul A A) = mul (mul (tp A) A) (mul (tp A) A) := by
    calc mul (mul (tp A) (tp A)) (mul A A) = mul (tp A) (mul (mul (tp A) A) A) := by
          rw [mul_assoc, ← mul_assoc (tp A) A A]
      _ = mul (tp A) (mul (mul A (tp A)) A) := by rw [h]
      _ = mul (tp A) (mul A (mul (tp A) A)) := by rw [mul_assoc A (tp A) A]
      _ = mul (mul (tp A) A) (mul (tp A) A) := by rw [← mul_assoc]
  have r : mul (mul A A) (mul (tp A) (tp A)) = mul (mul (tp A) A) (mul (tp A) A) := by
    calc mul (mul A A) (mul (tp A) (tp A)) = mul A (mul (mul A (tp A)) (tp A)) := by
          rw [mul_assoc, ← mul_assoc A (tp A) (tp A)]
      _ = mul A (mul (mul (tp A) A) (tp A)) := by rw [h]
      _ = mul A (mul (tp A) (mul A (tp A))) := by rw [mul_assoc (tp A) A (tp A)]
      _ = mul (mul A (tp A)) (mul A (tp A)) := by rw [← mul_assoc]
      _ = mul (mul (tp A) A) (mul (tp A) A) := by rw [h]
  rw [tp_mul, l, r]

theorem sym_normal {A : Mat n} (h : Sym A) : Normal A := by
  unfold Normal
  rw [h]

/-! ## The ladder -/

/-- The joint statement proved by induction on the depth. -/
def Ladder (n m : Nat) : Prop :=
  (∀ A : Mat n, tr (pw A (dy (m + 1))) ≤ tr (pw (mul (tp A) A) (dy m)) ∧
      (tr (pw A (dy (m + 1))) = tr (pw (mul (tp A) A) (dy m)) ↔
        Normal A ∧ Sym (pw A (dy m)))) ∧
  (∀ Y W : Mat n, Sym Y → Sym W →
      2 * tr (pw (mul Y W) (dy m)) ≤ tr (pw Y (dy (m + 1))) + tr (pw W (dy (m + 1)))) ∧
  (∀ Y W : Mat n, Gram Y → Gram W →
      (2 * tr (pw (mul Y W) (dy m)) = tr (pw Y (dy (m + 1))) + tr (pw W (dy (m + 1))) ↔
        Y = W))

theorem ladder_zero (n : Nat) : Ladder n 0 := by
  refine ⟨fun A => ⟨?_, ?_⟩, fun Y W hY hW => ?_, fun Y W hY hW => ⟨fun h => ?_, ?_⟩⟩
  · have g := base_gap A
    have p := ip_self_nonneg (sub A (tp A))
    show tr (mul A A) ≤ tr (mul (tp A) A)
    grind
  · show tr (mul A A) = tr (mul (tp A) A) ↔ Normal A ∧ Sym A
    constructor
    · intro h
      have g := base_gap A
      have z : ip (sub A (tp A)) (sub A (tp A)) = 0 := by grind
      have e : A = tp A := sub_eq_zero (ip_self_eq_zero z)
      have s : Sym A := e.symm
      exact ⟨sym_normal s, s⟩
    · intro ⟨_, s⟩
      unfold Sym at s
      rw [s]
  · have g := pair_gap hY hW
    have p := ip_self_nonneg (sub Y W)
    show 2 * tr (mul Y W) ≤ tr (mul Y Y) + tr (mul W W)
    grind
  · have g := pair_gap (gram_sym hY) (gram_sym hW)
    have h' : 2 * tr (mul Y W) = tr (mul Y Y) + tr (mul W W) := h
    have z : ip (sub Y W) (sub Y W) = 0 := by grind
    exact sub_eq_zero (ip_self_eq_zero z)
  · intro h
    subst h
    show 2 * tr (mul Y Y) = tr (mul Y Y) + tr (mul Y Y)
    grind

/-- `tr((A²)ᵀA²)^k = tr((AᵀA)(AAᵀ))^k`. -/
theorem tr_square_gram (A : Mat n) (k : Nat) :
    tr (pw (mul (tp (mul A A)) (mul A A)) k) =
      tr (pw (mul (mul (tp A) A) (mul A (tp A))) k) := by
  rw [tp_mul, mul_assoc, tr_pw_cyc]
  congr 2
  rw [mul_assoc, mul_assoc, mul_assoc]

/-- `tr(((YW)ᵀ(YW))^k) = tr((Y²W²)^k)` for symmetric `Y, W`. -/
theorem tr_pair_gram {Y W : Mat n} (hY : Sym Y) (hW : Sym W) (k : Nat) :
    tr (pw (mul (tp (mul Y W)) (mul Y W)) k) = tr (pw (mul (mul Y Y) (mul W W)) k) := by
  rw [tp_mul, hY, hW, mul_assoc, tr_pw_cyc]
  congr 2
  rw [← mul_assoc Y Y W, mul_assoc]

theorem ladder_succ (m : Nat) (ih : Ladder n m) : Ladder n (m + 1) := by
  obtain ⟨P, Qi, E⟩ := ih
  have sq_dy : ∀ B : Mat n, pw (mul B B) (dy (m + 1)) = pw B (dy (m + 1 + 1)) :=
    fun B => pw_sq B _
  have sq_dy' : ∀ B : Mat n, pw (mul B B) (dy m) = pw B (dy (m + 1)) :=
    fun B => pw_sq B _
  refine ⟨fun A => ?_, fun Y W hY hW => ?_, fun Y W hY hW => ?_⟩
  · -- the power lock at depth `m + 1`
    have gN : Gram (mul (tp A) A) := ⟨A, rfl⟩
    have gM : Gram (mul A (tp A)) := ⟨tp A, rfl⟩
    obtain ⟨p1, e1⟩ := P (mul A A)
    have q1 := Qi _ _ (gram_sym gN) (gram_sym gM)
    have c1 : tr (pw (mul A (tp A)) (dy (m + 1))) = tr (pw (mul (tp A) A) (dy (m + 1))) :=
      tr_pw_cyc _ _ _
    have r1 := tr_square_gram A (dy m)
    rw [sq_dy] at p1
    rw [sq_dy, sq_dy'] at e1
    refine ⟨?_, ⟨fun h => ?_, fun ⟨hn, hs⟩ => ?_⟩⟩
    · grind
    · have t1 : tr (pw A (dy (m + 1 + 1))) =
          tr (pw (mul (tp (mul A A)) (mul A A)) (dy m)) := by grind
      have t2 : 2 * tr (pw (mul (mul (tp A) A) (mul A (tp A))) (dy m)) =
          tr (pw (mul (tp A) A) (dy (m + 1))) + tr (pw (mul A (tp A)) (dy (m + 1))) := by
        grind
      have hs : Sym (pw A (dy (m + 1))) := (e1.mp t1).2
      have hn : mul (tp A) A = mul A (tp A) := (E _ _ gN gM).mp t2
      exact ⟨hn, hs⟩
    · have t1 := e1.mpr ⟨normal_sq hn, hs⟩
      have hn' : mul (tp A) A = mul A (tp A) := hn
      have t2 := (E _ _ gN gM).mpr hn'
      grind
  · -- the symmetric pair lock at depth `m + 1`
    have p1 := (P (mul Y W)).1
    rw [tr_pair_gram hY hW] at p1
    have q1 := Qi (mul Y Y) (mul W W) (gram_sym (gram_sq hY)) (gram_sym (gram_sq hW))
    rw [sq_dy, sq_dy] at q1
    grind
  · -- equality for Gram pairs at depth `m + 1`
    have sY := gram_sym hY
    have sW := gram_sym hW
    have p1 := (P (mul Y W)).1
    rw [tr_pair_gram sY sW] at p1
    have q1 := Qi (mul Y Y) (mul W W) (gram_sym (gram_sq sY)) (gram_sym (gram_sq sW))
    have e1 := E (mul Y Y) (mul W W) (gram_sq sY) (gram_sq sW)
    rw [sq_dy, sq_dy] at q1 e1
    constructor
    · intro h
      have t : 2 * tr (pw (mul (mul Y Y) (mul W W)) (dy m)) =
          tr (pw Y (dy (m + 1 + 1))) + tr (pw W (dy (m + 1 + 1))) := by grind
      exact gram_root hY hW (e1.mp t)
    · intro h
      subst h
      rw [sq_dy]
      grind

theorem ladder (n m : Nat) : Ladder n m := by
  induction m with
  | zero => exact ladder_zero n
  | succ m ih => exact ladder_succ m ih

/-! ## Public statements -/

/-- Dyadic power lock: `tr(A^q) ≤ tr((AᵀA)^(q/2))` for `q = 2^(m+1)`. -/
theorem power_lock (m : Nat) (A : Mat n) :
    tr (pw A (dy (m + 1))) ≤ tr (pw (mul (tp A) A) (dy m)) :=
  ((ladder n m).1 A).1

/-- Equality in the dyadic power lock holds exactly for normal `A` with symmetric
`A^(q/2)`. -/
theorem power_equality (m : Nat) (A : Mat n) :
    tr (pw A (dy (m + 1))) = tr (pw (mul (tp A) A) (dy m)) ↔
      Normal A ∧ Sym (pw A (dy m)) :=
  ((ladder n m).1 A).2

/-- Strict gap: either `A` is not normal or `A^(q/2)` is not symmetric. -/
theorem power_gap (m : Nat) (A : Mat n) :
    tr (pw A (dy (m + 1))) < tr (pw (mul (tp A) A) (dy m)) ↔
      ¬ (Normal A ∧ Sym (pw A (dy m))) := by
  have h1 := power_lock m A
  have h2 := power_equality m A
  constructor
  · intro h c
    have := h2.mpr c
    grind
  · intro c
    have : tr (pw A (dy (m + 1))) ≠ tr (pw (mul (tp A) A) (dy m)) := fun e => c (h2.mp e)
    grind

/-- The pair lock `2 tr((YW)^(q/2)) ≤ tr(Y^q) + tr(W^q)` for symmetric `Y, W`. -/
theorem pair_lock (m : Nat) {Y W : Mat n} (hY : Sym Y) (hW : Sym W) :
    2 * tr (pw (mul Y W) (dy m)) ≤ tr (pw Y (dy (m + 1))) + tr (pw W (dy (m + 1))) :=
  (ladder n m).2.1 Y W hY hW

/-- For Gram matrices the pair lock is attained only on the diagonal. -/
theorem pair_equality (m : Nat) {Y W : Mat n} (hY : Gram Y) (hW : Gram W) :
    2 * tr (pw (mul Y W) (dy m)) = tr (pw Y (dy (m + 1))) + tr (pw W (dy (m + 1))) ↔
      Y = W :=
  (ladder n m).2.2 Y W hY hW

/-- Once equality holds at some depth it holds at all greater depths. -/
theorem equality_monotone (m : Nat) (A : Mat n)
    (h : tr (pw A (dy (m + 1))) = tr (pw (mul (tp A) A) (dy m))) :
    tr (pw A (dy (m + 2))) = tr (pw (mul (tp A) A) (dy (m + 1))) := by
  obtain ⟨hn, hs⟩ := (power_equality m A).mp h
  refine (power_equality (m + 1) A).mpr ⟨hn, ?_⟩
  have e : pw A (dy (m + 1)) = mul (pw A (dy m)) (pw A (dy m)) := by
    rw [pw_add]
    show pw A (2 * dy m + 1) = pw A (dy m + dy m + 1)
    rw [Nat.two_mul]
  rw [e]
  exact gram_sym (gram_sq hs)

end SchattenHankel
