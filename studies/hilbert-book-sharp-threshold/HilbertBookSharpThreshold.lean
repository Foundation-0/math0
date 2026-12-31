import Init

namespace Book

/-!
# Hilbert-Book Universal Obstructions and Exact Sharp Thresholds (`r = 37` and `r = 42`)

Pure-`Init` Lean 4.36.0 formalization of:
1. Zero-axiom universal coordinate obstructions:
   - Matrix coercivity (`‖Ax - t·1‖² > 2 D² ‖x‖²`): `n ≥ max(9, 2r + 3)` and `n(r - 1) > 2r²` (`r ≥ 2`).
   - Star-cone coercivity (`‖Ax - t·1‖² > 2 D² ‖x‖² + 2t²`): `n ≥ 11` and `n(r - 1) > 2(r² + 1)` (`r ≥ 2`).
2. Pure-`Nat` exact phase-transition obstructions (coordinate + all-ones tests):
   - Matrix coercivity: `64r < n²` for all `r ≥ 1`, and `n ≥ 2r + 4` for all `1 ≤ r ≤ 36`.
   - Star-cone coercivity: `64r < (n - 2)²` for all `r ≥ 1`, and `n ≥ 2r + 4` for all `1 ≤ r ≤ 41`.
3. Rescaled three-moment integer construction (`K = 10000`) and exact sharp dichotomies:
   - `ExistsValid (2*r + 3) r ↔ 37 ≤ r` for every `r ≥ 1`.
   - `ExistsValidCone (2*r + 3) r ↔ 42 ≤ r` for every `r ≥ 1`.
-/

/-! ## Section 1: Zero-Axiom Universal Coordinate Obstruction -/

theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem turn (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a b, assoc]

theorem cancel {a b c : Nat} (h : a*c < b*c) : a < b :=
  (Nat.lt_or_ge a b).elim id fun e =>
    False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right c e) h)

theorem cancelL {a b c : Nat} (h : c*a < c*b) : a < b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b] at h
  exact cancel h

theorem sq_le_sq {x y : Nat} (h : x*x ≤ y*y) : x ≤ y :=
  match Nat.lt_or_ge y x with
  | Or.inr b => b
  | Or.inl b =>
    have u := Nat.mul_lt_mul_of_pos_left b (Nat.lt_of_le_of_lt (Nat.zero_le y) b)
    False.elim (Nat.not_lt_of_ge h (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.le_of_lt b)) u))

def S : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m+1, f => S m f + f m

theorem mono {m : Nat} (f g : Nat → Nat)
    (h : ∀ i, i < m → f i ≤ g i) :
    S m f ≤ S m g := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    exact Nat.add_le_add
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h m (Nat.lt_succ_self m))

theorem S_lt {m : Nat} (hm : 0 < m) (f g : Nat → Nat)
    (h : ∀ i, i < m → f i < g i) :
    S m f < S m g := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero 0 hm)
  | succ m ih =>
    match m with
    | 0 =>
      rw [S, S, S, S, Nat.zero_add, Nat.zero_add]
      exact h 0 (Nat.lt_succ_self 0)
    | m'+1 =>
      rw [S, S]
      exact Nat.add_lt_add
        (ih (Nat.zero_lt_succ m') fun i hi => h i (Nat.lt_succ_of_lt hi))
        (h (m'+1) (Nat.lt_succ_self (m'+1)))

theorem item {m j : Nat} (f : Nat → Nat) (hj : j < m) :
    f j ≤ S m f := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ m ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
    | inl e => rw [e]; exact Nat.le_add_left _ _
    | inr e => exact Nat.le_trans (ih e) (Nat.le_add_right _ _)

theorem plus (m : Nat) (f g : Nat → Nat) :
    S m (fun i => f i + g i) = S m f + S m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [S, ih, S, S, ← Nat.add_assoc,
        Nat.add_right_comm (S m f) (S m g), Nat.add_assoc]

theorem S_const (m c : Nat) : S m (fun _ => c) = m * c := by
  induction m with
  | zero => rw [S, Nat.zero_mul]
  | succ m ih => rw [S, ih, Nat.succ_mul]

theorem S_mul_left (m c : Nat) (f : Nat → Nat) :
    S m (fun i => c * f i) = c * S m f := by
  induction m with
  | zero => rw [S, S, Nat.mul_zero]
  | succ m ih => rw [S, ih, S, Nat.mul_add]

theorem S_mul_right (m c : Nat) (f : Nat → Nat) :
    S m (fun i => f i * c) = S m f * c := by
  induction m with
  | zero => rw [S, S, Nat.zero_mul]
  | succ m ih => rw [S, ih, S, dist]

theorem swap (n r : Nat) (f : Nat → Nat → Nat) :
    S r (fun j => S n (fun i => f i j)) =
      S n (fun i => S r (f i)) := by
  induction r with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  | succ r ih =>
    rw [S, ih]
    exact (plus n (fun i => S r (f i)) (fun i => f i r)).symm

theorem total {r a b c : Nat} (f : Nat → Nat)
    (h : ∀ j, j < r → a ≤ b*f j+c) :
    r*a ≤ b*S r f+r*c := by
  induction r with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ r ih =>
    have p := Nat.add_le_add
      (ih fun j hj => h j (Nat.lt_succ_of_lt hj))
      (h r (Nat.lt_succ_self r))
    rw [Nat.succ_mul, S, Nat.mul_add, Nat.succ_mul r c,
        ← Nat.add_assoc, Nat.add_right_comm (b*S r f),
        Nat.add_assoc]
    exact p

def sq (v : Nat → Nat) (j : Nat) := v j * v j

def col (n : Nat) (A : Nat → Nat → Nat) (j : Nat) :=
  S n (fun i => sq (A i) j)

def Rows (n r D : Nat) (A : Nat → Nat → Nat) :=
  ∀ i, i < n → S r (sq (A i)) ≤ D*D

def Tests (n r D k : Nat) (A : Nat → Nat → Nat) :=
  ∀ j, j < r →
    2*k*S n (fun i => A i j*D) + 2*(k*k)*(D*D) <
    k*k*col n A j + n*(D*D)

def TestsCone (n r D k : Nat) (A : Nat → Nat → Nat) :=
  ∀ j, j < r →
    2*k*S n (fun i => A i j*D) + 2*(k*k+1)*(D*D) <
    k*k*col n A j + n*(D*D)

section Obstructions
variable {n r D : Nat} {A : Nat → Nat → Nat}

theorem mass (h : Rows n r D A) :
    S r (col n A) ≤ n*(D*D) := by
  unfold col
  rw [swap n r (fun i => sq (A i))]
  induction n with
  | zero => rw [Nat.zero_mul]; exact Nat.le_refl _
  | succ n ih =>
    rw [S, Nat.succ_mul]
    exact Nat.add_le_add
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h n (Nat.lt_succ_self n))

theorem cap (h : Rows n r D A) (j : Nat) (hj : j < r) :
    col n A j ≤ S n (fun i => A i j*D) := by
  apply mono
  intro i hi
  apply Nat.mul_le_mul_left
  exact sq_le_sq (Nat.le_trans (item (sq (A i)) hj) (h i hi))

theorem budget (m : Nat) (h : Rows n r D A)
    (t : Tests n r D (m+2) A) :
    r*(2*((m+2)*(m+2))*(D*D)+1) ≤
      (m*(m+2)+r)*n*(D*D) := by
  let k := m+2
  have b (j : Nat) (hj : j < r) :
      2*(k*k)*(D*D)+1 ≤ m*k*col n A j+n*(D*D) := by
    have u := Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2*k) (cap h j hj))
      (2*(k*k)*(D*D))) (t j hj)
    have e : k*k = 2*k+m*k := by
      rw [← dist, Nat.add_comm 2 m]
    change 2*k*col n A j+2*(k*k)*(D*D) <
      k*k*col n A j+n*(D*D) at u
    have v : k*k*col n A j+n*(D*D) =
        2*k*col n A j+(m*k*col n A j+n*(D*D)) := by
      rw [e, dist, Nat.add_assoc]
    rw [v] at u
    exact Nat.lt_of_add_lt_add_left u
  have a := total (col n A) b
  have c := Nat.add_le_add_right
    (Nat.mul_le_mul_left (m*k) (mass h)) (r*(n*(D*D)))
  rw [assoc (m*(m+2)+r), dist (m*(m+2)) r]
  exact Nat.le_trans a c

theorem scale (hr : 0 < r) (m : Nat) (h : Rows n r D A)
    (t : Tests n r D (m+2) A) :
    r*(2*((m+2)*(m+2))) < (m*(m+2)+r)*n := by
  apply cancel (c := D*D)
  rw [assoc]
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hr)
    (budget m h t)

theorem sharp (m : Nat) (h : Rows n (m+2) D A)
    (t : Tests n (m+2) D (m+2) A) :
    2*((m+2)*(m+2)) < (m+1)*n := by
  have p := scale (Nat.zero_lt_succ _) m h t
  rw [← Nat.succ_mul, assoc, turn (m+1)] at p
  apply cancel (c := m+2)
  rw [Nat.mul_comm _ (m+2), Nat.mul_comm ((m+1)*n)]
  exact p

theorem lower (hr : 0 < r) (h : Rows n r D A)
    (t : ∀ k, Tests n r D k A) :
    9 ≤ n ∧ 2*r+3 ≤ n := by
  have a := scale hr 0 h (t 2)
  rw [Nat.zero_mul, Nat.zero_add r,
      Nat.mul_comm r, Nat.mul_comm r n] at a
  have z : 9 ≤ n := cancel a
  refine ⟨z, ?_⟩
  match r with
  | 0 => exact Nat.le_trans (show 2*0+3 ≤ 9 by decide) z
  | 1 => exact Nat.le_trans (show 2*1+3 ≤ 9 by decide) z
  | m+2 =>
    have p := sharp m h (t _)
    have e : (m+1)*(2*(m+2)+2)+2 =
        2*((m+2)*(m+2)) := by
      rw [← Nat.mul_succ, turn, ← Nat.mul_succ,
          Nat.succ_mul (m+1) (m+2),
          Nat.mul_succ (m+1) (m+2)]
      rfl
    cases Nat.lt_or_ge (2*(m+2)+2) n with
    | inl b => exact b
    | inr b =>
      rw [← e] at p
      exact False.elim (Nat.not_lt_of_ge
        (Nat.le_trans (Nat.mul_le_mul_left (m+1) b)
          (Nat.le_add_right _ 2)) p)

theorem cone_budget (m : Nat) (h : Rows n r D A)
    (t : TestsCone n r D (m+2) A) :
    r*(2*((m+2)*(m+2)+1)*(D*D)+1) ≤
      (m*(m+2)+r)*n*(D*D) := by
  let k := m+2
  have b (j : Nat) (hj : j < r) :
      2*(k*k+1)*(D*D)+1 ≤ m*k*col n A j+n*(D*D) := by
    have u := Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2*k) (cap h j hj))
      (2*(k*k+1)*(D*D))) (t j hj)
    have e : k*k = 2*k+m*k := by
      rw [← dist, Nat.add_comm 2 m]
    change 2*k*col n A j+2*(k*k+1)*(D*D) <
      k*k*col n A j+n*(D*D) at u
    have v : k*k*col n A j+n*(D*D) =
        2*k*col n A j+(m*k*col n A j+n*(D*D)) := by
      rw [e, dist, Nat.add_assoc]
    rw [v] at u
    exact Nat.lt_of_add_lt_add_left u
  have a := total (col n A) b
  have c := Nat.add_le_add_right
    (Nat.mul_le_mul_left (m*k) (mass h)) (r*(n*(D*D)))
  rw [assoc (m*(m+2)+r), dist (m*(m+2)) r]
  exact Nat.le_trans a c

theorem cone_scale (hr : 0 < r) (m : Nat) (h : Rows n r D A)
    (t : TestsCone n r D (m+2) A) :
    r*(2*((m+2)*(m+2)+1)) < (m*(m+2)+r)*n := by
  apply cancel (c := D*D)
  rw [assoc]
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hr)
    (cone_budget m h t)

theorem cone_sharp (m : Nat) (h : Rows n (m+2) D A)
    (t : TestsCone n (m+2) D (m+2) A) :
    2*((m+2)*(m+2)+1) < (m+1)*n := by
  have p := cone_scale (Nat.zero_lt_succ _) m h t
  rw [← Nat.succ_mul, assoc, turn (m+1)] at p
  apply cancel (c := m+2)
  rw [Nat.mul_comm _ (m+2), Nat.mul_comm ((m+1)*n)]
  exact p

theorem cone_lower (hr : 0 < r) (h : Rows n r D A)
    (t : ∀ k, TestsCone n r D k A) :
    11 ≤ n ∧ 2*r+3 ≤ n := by
  have a := cone_scale hr 0 h (t 2)
  rw [Nat.zero_mul, Nat.zero_add r,
      Nat.mul_comm r, Nat.mul_comm r n] at a
  have z : 11 ≤ n := cancel a
  refine ⟨z, ?_⟩
  match r with
  | 0 => exact Nat.le_trans (show 2*0+3 ≤ 11 by decide) z
  | 1 => exact Nat.le_trans (show 2*1+3 ≤ 11 by decide) z
  | m+2 =>
    have p := cone_sharp m h (t _)
    have e : (m+1)*(2*(m+2)+2)+2 =
        2*((m+2)*(m+2)) := by
      rw [← Nat.mul_succ, turn, ← Nat.mul_succ,
          Nat.succ_mul (m+1) (m+2),
          Nat.mul_succ (m+1) (m+2)]
      rfl
    have p' : 2*((m+2)*(m+2)) < (m+1)*n :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by decide)) p
    cases Nat.lt_or_ge (2*(m+2)+2) n with
    | inl b => exact b
    | inr b =>
      rw [← e] at p'
      exact False.elim (Nat.not_lt_of_ge
        (Nat.le_trans (Nat.mul_le_mul_left (m+1) b)
          (Nat.le_add_right _ 2)) p')

/-! ## Section 2: Pure-`Nat` Exact Phase-Transition Obstructions (`r ≤ 36` and `r ≤ 41`) -/

private theorem two_mul_le_sq_add_sq_of_le {a b : Nat} (h : a ≤ b) :
    2*(a*b) ≤ a*a + b*b := by
  have he : a + (b - a) = b := Nat.add_sub_of_le h
  generalize b - a = d at he
  rw [← he]
  have lhs : 2*(a*(a+d)) = (a*a + a*d) + (a*a + a*d) := by
    rw [Nat.mul_add, Nat.two_mul]
  have rhs : a*a + (a+d)*(a+d) = ((a*a + a*d) + (a*a + a*d)) + d*d := by
    rw [dist a d (a+d), Nat.mul_add a a d, Nat.mul_add d a d, Nat.mul_comm d a]
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    rw [Nat.add_right_comm (a*a) (a*a) (a*d)]
    rw [Nat.add_assoc (a*a + a*d) (a*a) (a*d)]
  rw [lhs, rhs]
  exact Nat.le_add_right _ _

theorem two_mul_le_sq_add_sq (a b : Nat) : 2*(a*b) ≤ a*a + b*b :=
  match Nat.le_total a b with
  | Or.inl h => two_mul_le_sq_add_sq_of_le h
  | Or.inr h => by
    rw [Nat.mul_comm a b, Nat.add_comm (a*a) (b*b)]
    exact two_mul_le_sq_add_sq_of_le h

theorem sum_sq_le_sq_sum (m : Nat) (f : Nat → Nat) :
    S m (fun j => f j * f j) ≤ S m f * S m f := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [S, S]
    have h1 := Nat.add_le_add_right ih (f m * f m)
    have h2 : S m f * S m f + f m * f m ≤ (S m f + f m) * (S m f + f m) := by
      have e : (S m f + f m) * (S m f + f m) =
          (S m f * S m f + f m * f m) + (S m f * f m + f m * S m f) := by
        rw [dist (S m f) (f m), Nat.mul_add, Nat.mul_add]
        rw [← Nat.add_assoc, Nat.add_assoc (S m f * S m f)]
        rw [Nat.add_right_comm (S m f * S m f) (S m f * f m + f m * S m f) (f m * f m)]
      rw [e]
      exact Nat.le_add_right _ _
    exact Nat.le_trans h1 h2

theorem sq_sum_le_mul_sum_sq (m : Nat) (f : Nat → Nat) :
    S m f * S m f ≤ m * S m (fun j => f j * f j) := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [S, S]
    have hcross : 2 * (S m f * f m) ≤ S m (fun j => f j * f j) + m * (f m * f m) := by
      have h0 : S m (fun j => 2 * (f j * f m)) ≤ S m (fun j => f j * f j + f m * f m) :=
        mono _ _ fun j _ => two_mul_le_sq_add_sq (f j) (f m)
      rw [plus, S_const, S_mul_left, S_mul_right] at h0
      exact h0
    have hexp : (S m f + f m) * (S m f + f m) =
        S m f * S m f + 2 * (S m f * f m) + f m * f m := by
      rw [dist (S m f) (f m), Nat.mul_add, Nat.mul_add, Nat.mul_comm (f m) (S m f)]
      rw [Nat.two_mul, ← Nat.add_assoc, Nat.add_assoc (S m f * S m f)]
    have hrhs : m * S m (fun j => f j * f j) +
        (S m (fun j => f j * f j) + m * (f m * f m)) + f m * f m =
        (m + 1) * (S m (fun j => f j * f j) + f m * f m) := by
      rw [Nat.succ_mul, Nat.mul_add]
      rw [Nat.add_comm (S m (fun j => f j * f j)) (m * (f m * f m))]
      rw [← Nat.add_assoc (m * S m (fun j => f j * f j))]
      rw [Nat.add_assoc (m * S m (fun j => f j * f j) + m * (f m * f m))]
    rw [hexp, ← hrhs]
    exact Nat.add_le_add_right (Nat.add_le_add ih hcross) (f m * f m)

private theorem row_interp_sq {p q qi ti2 : Nat}
    (h1 : qi ≤ ti2) (hqp : q*q*ti2 ≤ p*p*qi) :
    (p*qi + q*ti2)*(p*qi + q*ti2) ≤ (p+q)*(p+q)*qi*ti2 := by
  have ha : qi + (ti2 - qi) = ti2 := Nat.add_sub_of_le h1
  generalize ti2 - qi = a at ha
  have hmain : q*q*ti2*a ≤ p*p*qi*a := Nat.mul_le_mul_right a hqp
  have hl : (p*qi + q*ti2)*(p*qi + q*ti2) =
      (p*p*qi*qi + 2*(p*q*qi*ti2) + q*q*ti2*qi) + q*q*ti2*a := by
    have e1 : (p*qi + q*ti2)*(p*qi + q*ti2) =
        (p*qi)*(p*qi) + 2*((p*qi)*(q*ti2)) + (q*ti2)*(q*ti2) := by
      rw [dist (p*qi) (q*ti2), Nat.mul_add, Nat.mul_add, Nat.mul_comm (q*ti2) (p*qi)]
      rw [Nat.two_mul, ← Nat.add_assoc, Nat.add_assoc ((p*qi)*(p*qi))]
    have e2 : (p*qi)*(p*qi) = p*p*qi*qi := by
      rw [assoc, turn qi p qi, ← assoc, ← assoc]
    have e3 : (p*qi)*(q*ti2) = p*q*qi*ti2 := by
      rw [assoc, turn qi q ti2, ← assoc, ← assoc]
    have e4 : (q*ti2)*(q*ti2) = q*q*ti2*qi + q*q*ti2*a := by
      have e4a : (q*ti2)*(q*ti2) = q*q*ti2*ti2 := by
        rw [assoc, turn ti2 q ti2, ← assoc, ← assoc]
      rw [e4a, ← ha, Nat.mul_add]
    rw [e1, e2, e3, e4, ← Nat.add_assoc]
  have hr : (p+q)*(p+q)*qi*ti2 =
      (p*p*qi*qi + 2*(p*q*qi*ti2) + q*q*ti2*qi) + p*p*qi*a := by
    have e0 : (p+q)*(p+q) = p*p + 2*(p*q) + q*q := by
      rw [dist p q, Nat.mul_add, Nat.mul_add, Nat.mul_comm q p]
      rw [Nat.two_mul, ← Nat.add_assoc, Nat.add_assoc (p*p)]
    rw [e0, dist, dist, dist, dist]
    have e1 : p*p*qi*ti2 = p*p*qi*qi + p*p*qi*a := by rw [← ha, Nat.mul_add]
    have e2 : 2*(p*q)*qi*ti2 = 2*(p*q*qi*ti2) := by
      rw [assoc 2 (p*q) qi, assoc 2 (p*q*qi) ti2]
    have e3 : q*q*qi*ti2 = q*q*ti2*qi := by
      rw [assoc (q*q), Nat.mul_comm qi ti2, ← assoc]
    rw [e1, e2, e3]
    rw [Nat.add_assoc (p*p*qi*qi) (p*p*qi*a), Nat.add_comm (p*p*qi*a), ← Nat.add_assoc]
    rw [Nat.add_assoc (p*p*qi*qi + 2*(p*q*qi*ti2)) (p*p*qi*a), Nat.add_comm (p*p*qi*a), ← Nat.add_assoc]
  rw [hl, hr]
  exact Nat.add_le_add_left hmain _

theorem row_interp {p q r qi ti D : Nat}
    (hd : qi ≤ D*D) (h1 : qi ≤ ti*ti) (h2 : ti*ti ≤ r*qi) (hpq : r*(q*q) ≤ p*p) :
    p*qi + q*(ti*ti) ≤ (p+q)*D*ti := by
  have hqp : q*q*(ti*ti) ≤ p*p*qi := by
    have a := Nat.mul_le_mul_left (q*q) h2
    have b := Nat.mul_le_mul_right qi hpq
    rw [← assoc (q*q) r qi, Nat.mul_comm (q*q) r] at a
    exact Nat.le_trans a b
  apply sq_le_sq
  have hsq := row_interp_sq h1 hqp
  have hD : (p+q)*(p+q)*qi*(ti*ti) ≤ ((p+q)*D*ti)*((p+q)*D*ti) := by
    have e : ((p+q)*D*ti)*((p+q)*D*ti) = (p+q)*(p+q)*(D*D)*(ti*ti) := by
      have e1 : ((p+q)*D*ti)*((p+q)*D*ti) = ((p+q)*D)*((p+q)*D)*(ti*ti) := by
        rw [assoc, turn ti ((p+q)*D) ti, ← assoc, ← assoc]
      have e2 : ((p+q)*D)*((p+q)*D) = (p+q)*(p+q)*(D*D) := by
        rw [assoc, turn D (p+q) D, ← assoc, ← assoc]
      rw [e1, e2]
    rw [e]
    exact Nat.mul_le_mul_right (ti*ti) (Nat.mul_le_mul_left ((p+q)*(p+q)) hd)
  exact Nat.le_trans hsq hD

def rowSum (r : Nat) (A : Nat → Nat → Nat) (i : Nat) := S r (A i)
def colSum (n : Nat) (A : Nat → Nat → Nat) (j : Nat) := S n (fun i => A i j)

def ScoreCoord (k n r D : Nat) (A : Nat → Nat → Nat) :=
  ∀ j, j < r → colSum n A j * colSum n A j + 2*k*(D*D) < k*col n A j

def ScoreAllOnes (k n r D : Nat) (A : Nat → Nat → Nat) :=
  S n (rowSum r A) * S n (rowSum r A) + 2*k*r*(D*D) <
    k * S n (fun i => rowSum r A i * rowSum r A i)

theorem row_total_interp {p q : Nat} (hpq : r*(q*q) ≤ p*p) (h : Rows n r D A) :
    p * S r (col n A) + q * S n (fun i => rowSum r A i * rowSum r A i) ≤
      (p + q) * D * S n (rowSum r A) := by
  have hQ : S r (col n A) = S n (fun i => S r (sq (A i))) := swap n r (fun i => sq (A i))
  rw [hQ, ← S_mul_left, ← S_mul_left, ← plus, ← S_mul_left]
  apply mono
  intro i hi
  exact row_interp (h i hi) (sum_sq_le_sq_sum r (A i)) (sq_sum_le_mul_sum_sq r (A i)) hpq

theorem coord_sum_lt {k : Nat} (hr : 0 < r) (hc : ScoreCoord k n r D A) :
    S r (fun j => colSum n A j * colSum n A j) + 2*k*r*(D*D) < k * S r (col n A) := by
  have hs := S_lt hr _ _ hc
  rw [plus, S_const, S_mul_left] at hs
  have e : r*(2*k*(D*D)) = 2*k*r*(D*D) := by
    rw [← assoc, Nat.mul_comm r (2*k)]
  rw [e] at hs
  exact hs

theorem T_sq_le_r_W (n r : Nat) (A : Nat → Nat → Nat) :
    S n (rowSum r A) * S n (rowSum r A) ≤
      r * S r (fun j => colSum n A j * colSum n A j) := by
  have hswap : S r (colSum n A) = S n (rowSum r A) := swap n r A
  rw [← hswap]
  exact sq_sum_le_mul_sum_sq r (colSum n A)

theorem master_ineq {k p q : Nat}
    (hr : 0 < r) (hp : 0 < p) (hpq : r*(q*q) ≤ p*p)
    (h : Rows n r D A) (hc : ScoreCoord k n r D A) (hj : ScoreAllOnes k n r D A) :
    q * (S n (rowSum r A) * S n (rowSum r A)) + 2*k*r*p*(D*D) <
      k * p * D * S n (rowSum r A) := by
  let T := S n (rowSum r A)
  let W := S r (fun j => colSum n A j * colSum n A j)
  let Q := S r (col n A)
  let R := S n (fun i => rowSum r A i * rowSum r A i)
  have h1 : W + 2*k*r*(D*D) < k*Q := coord_sum_lt hr hc
  have h2 : T*T + 2*k*r*(D*D) < k*R := hj
  have hp1 : p*W + p*(2*k*r*(D*D)) < p*(k*Q) := by
    rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left h1 hp
  have hq2 : q*(T*T) + q*(2*k*r*(D*D)) ≤ q*(k*R) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left q (Nat.le_of_lt h2)
  have hcomb : (p*W + q*(T*T)) + (p+q)*(2*k*r*(D*D)) < k*(p*Q + q*R) := by
    have hsum := Nat.add_lt_add_of_lt_of_le hp1 hq2
    have hl : p*W + p*(2*k*r*(D*D)) + (q*(T*T) + q*(2*k*r*(D*D))) =
        (p*W + q*(T*T)) + (p+q)*(2*k*r*(D*D)) := by
      rw [dist p q, ← Nat.add_assoc, Nat.add_assoc (p*W), Nat.add_comm (p*(2*k*r*(D*D))) (q*(T*T))]
      rw [← Nat.add_assoc, Nat.add_assoc (p*W + q*(T*T))]
    have hr' : p*(k*Q) + q*(k*R) = k*(p*Q + q*R) := by
      rw [turn p k Q, turn q k R, ← Nat.mul_add]
    rw [hl, hr'] at hsum
    exact hsum
  have hint := Nat.mul_le_mul_left k (row_total_interp hpq h)
  have hlt : (p*W + q*(T*T)) + (p+q)*(2*k*r*(D*D)) < k*((p+q)*D*T) :=
    Nat.lt_of_lt_of_le hcomb hint
  have hrp : 0 < r*p := Nat.mul_pos hr hp
  have hmul := Nat.mul_lt_mul_of_pos_left hlt hrp
  have hTW : T*T ≤ r*W := T_sq_le_r_W n r A
  have hcoef : r*q*(p+q) ≤ p*(p + q*r) := by
    rw [Nat.mul_add, Nat.mul_add]
    have e1 : r*q*p = p*(q*r) := by rw [Nat.mul_comm (r*q) p, Nat.mul_comm r q]
    have e2 : r*q*q = r*(q*q) := assoc r q q
    rw [e1, e2, Nat.add_comm (p*p) (p*(q*r))]
    exact Nat.add_le_add_left hpq _
  have hWstep : r*(p+q)*(q*(T*T)) ≤ (r*p)*(p*W + q*(T*T)) := by
    have hA : r*(p+q)*(q*(T*T)) = r*q*(p+q)*(T*T) := by
      rw [← assoc (r*(p+q)) q (T*T), assoc r (p+q) q, Nat.mul_comm (p+q) q, ← assoc r q (p+q)]
    have hB : (r*p)*(p*W + q*(T*T)) = p*p*(r*W) + p*(q*r)*(T*T) := by
      rw [Nat.mul_add]
      have e1 : r*p*(p*W) = p*p*(r*W) := by
        rw [Nat.mul_comm r p, assoc p r (p*W), turn r p W, ← assoc p p (r*W)]
      have e2 : r*p*(q*(T*T)) = p*(q*r)*(T*T) := by
        rw [Nat.mul_comm r p, assoc p r (q*(T*T)), ← assoc r q (T*T), Nat.mul_comm r q, ← assoc]
      rw [e1, e2]
    have hC : p*(p + q*r)*(T*T) ≤ p*p*(r*W) + p*(q*r)*(T*T) := by
      rw [Nat.mul_add, dist]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left (p*p) hTW) _
    rw [hA, hB]
    exact Nat.le_trans (Nat.mul_le_mul_right (T*T) hcoef) hC
  have hLHS : r*(p+q)*(q*(T*T) + 2*k*r*p*(D*D)) ≤
      (r*p)*((p*W + q*(T*T)) + (p+q)*(2*k*r*(D*D))) := by
    rw [Nat.mul_add (r*(p+q)), Nat.mul_add (r*p)]
    have e : r*(p+q)*(2*k*r*p*(D*D)) = r*p*((p+q)*(2*k*r*(D*D))) := by
      have t1 : 2*k*r*p*(D*D) = p*(2*k*r*(D*D)) := by
        rw [assoc (2*k*r) p (D*D), turn (2*k*r) p (D*D)]
      rw [t1, ← assoc (r*(p+q)) p (2*k*r*(D*D)), assoc r (p+q) p, Nat.mul_comm (p+q) p,
          ← assoc r p (p+q), assoc (r*p) (p+q) (2*k*r*(D*D))]
    rw [e]
    exact Nat.add_le_add_right hWstep _
  have hRHS : (r*p)*(k*((p+q)*D*T)) = r*(p+q)*(k*p*D*T) := by
    rw [assoc r p (k*((p+q)*D*T)), turn p k ((p+q)*D*T)]
    have s1 : p*((p+q)*D*T) = (p+q)*(p*D*T) := by
      rw [assoc (p+q) D T, turn p (p+q) (D*T), ← assoc p D T]
    rw [s1, turn k (p+q) (p*D*T), ← assoc r (p+q) (k*(p*D*T))]
    rw [← assoc k (p*D) T, ← assoc k p D]
  have hfin : r*(p+q)*(q*(T*T) + 2*k*r*p*(D*D)) < r*(p+q)*(k*p*D*T) := by
    rw [← hRHS]
    exact Nat.lt_of_le_of_lt hLHS hmul
  exact cancelL hfin

theorem master_sqrt_step {k p q : Nat}
    (hr : 0 < r) (hp : 0 < p) (hpq : r*(q*q) ≤ p*p)
    (h : Rows n r D A) (hc : ScoreCoord k n r D A) (hj : ScoreAllOnes k n r D A) :
    8*r*q < k*p := by
  let T := S n (rowSum r A)
  have hm := master_ineq hr hp hpq h hc hj
  cases q with
  | zero =>
    rw [Nat.mul_zero]
    cases k with
    | zero =>
      have h0 := hc 0 hr
      rw [Nat.zero_mul (col n A 0)] at h0
      exact False.elim (Nat.not_lt_zero _ h0)
    | succ k' => exact Nat.mul_pos (Nat.zero_lt_succ k') hp
  | succ q' =>
    let q := q' + 1
    have hq : 0 < q := Nat.zero_lt_succ q'
    have h4q : 0 < 4*q := Nat.mul_pos (by decide) hq
    have hlt := Nat.mul_lt_mul_of_pos_left hm h4q
    have ham := two_mul_le_sq_add_sq (2*q*T) (k*p*D)
    have hL : 4*q*(q*(T*T) + 2*k*r*p*(D*D)) =
        (2*q*T)*(2*q*T) + (8*r*q)*(k*p*(D*D)) := by
      rw [Nat.mul_add]
      have e1 : 4*q*(q*(T*T)) = (2*q*T)*(2*q*T) := by
        have : (2*q*T)*(2*q*T) = (2*q)*(2*q)*(T*T) := by
          rw [assoc, turn T (2*q) T, ← assoc, ← assoc]
        rw [this]
        have : (2*q)*(2*q) = 4*q*q := by
          rw [assoc 2 q (2*q), turn q 2 q, ← assoc 2 2 (q*q), ← assoc 4 q q]
        rw [this, assoc (4*q) q (T*T)]
      have e2 : 4*q*(2*k*r*p*(D*D)) = (8*r*q)*(k*p*(D*D)) := by
        have t1 : 2*k*r*p*(D*D) = 2*r*(k*p*(D*D)) := by
          rw [assoc (2*k) r p, turn (2*k) r p, assoc 2 k p]
          rw [← assoc r 2 (k*p), Nat.mul_comm r 2, assoc (2*r) (k*p) (D*D)]
        have t2 : 4*q*(2*r*(k*p*(D*D))) = (8*r*q)*(k*p*(D*D)) := by
          rw [← assoc (4*q) (2*r) (k*p*(D*D))]
          have : 4*q*(2*r) = 8*r*q := by
            rw [assoc 4 q (2*r), turn q 2 r, ← assoc 4 2 (q*r), Nat.mul_comm q r, ← assoc 8 r q]
          rw [this]
        rw [t1, t2]
      rw [e1, e2]
    have hR : 4*q*(k*p*D*T) = 2*((2*q*T)*(k*p*D)) := by
      have : 2*((2*q*T)*(k*p*D)) = (4*q*T)*(k*p*D) := by
        rw [← assoc 2 (2*q*T), ← assoc 2 (2*q), ← assoc 2 2 q]
      rw [this, assoc (4*q) T (k*p*D), Nat.mul_comm T (k*p*D), ← assoc (4*q) (k*p*D) T]
    have hSq : (k*p*D)*(k*p*D) = (k*p)*(k*p*(D*D)) := by
      rw [assoc (k*p) D (k*p*D), turn D (k*p) D, ← assoc (k*p) (k*p) (D*D), assoc (k*p) (k*p) (D*D)]
    rw [hL, hR] at hlt
    have hlt2 := Nat.lt_of_lt_of_le hlt ham
    rw [hSq] at hlt2
    have hlt3 := Nat.lt_of_add_lt_add_left hlt2
    exact cancel hlt3

theorem master_sqrt {k : Nat}
    (hr : 0 < r)
    (h : Rows n r D A) (hc : ScoreCoord k n r D A) (hj : ScoreAllOnes k n r D A) :
    64*r < k*k := by
  cases Nat.lt_or_ge (64*r) (k*k) with
  | inl b => exact b
  | inr b =>
    apply False.elim
    cases Nat.eq_or_lt_of_le b with
    | inl heq =>
      have hk : 0 < k := by
        cases k with
        | zero =>
          rw [Nat.zero_mul] at heq
          have hpos : 0 < 64*r := Nat.mul_pos (by decide) hr
          rw [← heq] at hpos
          exact False.elim (Nat.not_lt_zero 0 hpos)
        | succ k' => exact Nat.zero_lt_succ k'
      have hpq : r*(8*8) ≤ k*k := by rw [heq, Nat.mul_comm r 64]; exact Nat.le_refl _
      have hs := master_sqrt_step hr hk hpq h hc hj
      have e : 8*r*8 = 64*r := by rw [Nat.mul_comm (8*r) 8, ← assoc 8 8 r]
      rw [e, heq] at hs
      exact Nat.lt_irrefl _ hs
    | inr hlt =>
      cases k with
      | zero =>
        have h0 := hc 0 hr
        rw [Nat.zero_mul (col n A 0)] at h0
        exact Nat.not_lt_zero _ h0
      | succ k' =>
        let k := k' + 1
        have hk : 0 < k := Nat.zero_lt_succ k'
        let q := 8*(k*k)
        let s := (r*(q*q)).sqrt
        let p := s + 1
        have hp : 0 < p := Nat.zero_lt_succ s
        have hsq_le : s*s ≤ r*(q*q) := Nat.sqrt_le (r*(q*q))
        have hsq_lt : r*(q*q) < p*p := Nat.lt_succ_sqrt (r*(q*q))
        have hs_step := master_sqrt_step hr hp (Nat.le_of_lt hsq_lt) h hc hj
        have hsq_step : (8*r*q)*(8*r*q) < (k*p)*(k*p) :=
          Nat.mul_lt_mul_of_lt_of_lt hs_step hs_step
        have hL : (8*r*q)*(8*r*q) = 64*r*(r*(q*q)) := by
          have e1 : (8*r*q)*(8*r*q) = (8*r)*(8*r)*(q*q) := by
            rw [assoc, turn q (8*r) q, ← assoc, ← assoc]
          have e2 : (8*r)*(8*r) = 64*r*r := by
            rw [assoc 8 r (8*r), turn r 8 r, ← assoc 8 8 (r*r), ← assoc 64 r r]
          rw [e1, e2, assoc (64*r) r (q*q)]
        have hR : (k*p)*(k*p) = k*k*(s*s) + 2*(k*k)*s + k*k := by
          have e1 : (k*p)*(k*p) = (k*k)*(p*p) := by
            rw [assoc, turn p k p, ← assoc, ← assoc]
          have e2 : p*p = s*s + 2*s + 1 := by
            change (s+1)*(s+1) = s*s + 2*s + 1
            rw [dist s 1, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            rw [Nat.two_mul, ← Nat.add_assoc, Nat.add_assoc (s*s)]
          rw [e1, e2, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          have e3 : k*k*(2*s) = 2*(k*k)*s := by
            rw [turn (k*k) 2 s, ← assoc 2 (k*k) s]
          rw [e3]
        have hs_rq : s ≤ r*q := by
          apply sq_le_sq
          have hrr : r*(q*q) ≤ (r*q)*(r*q) := by
            have e : (r*q)*(r*q) = (r*r)*(q*q) := by
              rw [assoc, turn q r q, ← assoc, ← assoc]
            rw [e]
            exact Nat.mul_le_mul_right (q*q) (Nat.le_mul_of_pos_left r hr)
          exact Nat.le_trans hsq_le hrr
        have hkk1 : k*k + 1 ≤ 64*r := hlt
        have hbound1 : k*k*(r*(q*q)) + r*(q*q) ≤ 64*r*(r*(q*q)) := by
          have := Nat.mul_le_mul_right (r*(q*q)) hkk1
          rw [dist (k*k) 1, Nat.one_mul] at this
          exact this
        have hbound2 : 2*(k*k)*s + k*k ≤ r*(q*q) := by
          have h1 : 2*(k*k)*s ≤ 2*(k*k)*(r*q) := Nat.mul_le_mul_left (2*(k*k)) hs_rq
          have h2 : 2*(k*k)*(r*q) + k*k ≤ r*(q*q) := by
            have hq_def : r*(q*q) = (8*(k*k))*(r*q) := by
              have e : r*(q*q) = q*(r*q) := by rw [turn r q q]
              rw [e]
            have hkk_le : k*k ≤ (k*k)*(r*q) :=
              Nat.le_mul_of_pos_right (k*k) (Nat.mul_pos hr (Nat.mul_pos (by decide) (Nat.mul_pos hk hk)))
            have h3 : 2*(k*k)*(r*q) + k*k ≤ 3*(k*k)*(r*q) := by
              have e : 3*(k*k)*(r*q) = 2*(k*k)*(r*q) + (k*k)*(r*q) := by
                have : 3*(k*k) = 2*(k*k) + k*k := by
                  rw [Nat.succ_mul 2, Nat.add_comm]
                rw [this, dist]
              rw [e]
              exact Nat.add_le_add_left hkk_le _
            have h4 : 3*(k*k)*(r*q) ≤ 8*(k*k)*(r*q) :=
              Nat.mul_le_mul_right (r*q) (Nat.mul_le_mul_right (k*k) (by decide))
            rw [hq_def]
            exact Nat.le_trans h3 h4
          exact Nat.le_trans (Nat.add_le_add_right h1 (k*k)) h2
        have hR_le : (k*p)*(k*p) ≤ 64*r*(r*(q*q)) := by
          rw [hR]
          have h1 : k*k*(s*s) + (2*(k*k)*s + k*k) ≤ k*k*(r*(q*q)) + r*(q*q) :=
            Nat.add_le_add (Nat.mul_le_mul_left (k*k) hsq_le) hbound2
          rw [Nat.add_assoc]
          exact Nat.le_trans h1 hbound1
        rw [hL] at hsq_step
        exact Nat.not_lt_of_ge hR_le hsq_step

theorem master_b3 {k p q : Nat}
    (hr : 0 < r) (hp : 0 < p) (hpq : r*(q*q) ≤ p*p)
    (hp3q : 3*q ≤ 2*p) (hn : n ≤ 2*r + 3)
    (h : Rows n r D A) (hc : ScoreCoord k n r D A) (hj : ScoreAllOnes k n r D A) :
    r*((2*p+3*q)*(2*p+3*q)) < 3*k*(p*p) := by
  let T := S n (rowSum r A)
  let W := S r (fun j => colSum n A j * colSum n A j)
  have h1 := master_ineq hr hp hpq h hc hj
  have hW : W < 3*k*(D*D) := by
    have hcs := coord_sum_lt hr hc
    have hm := Nat.mul_le_mul_left k (mass h)
    have hkn : k*(n*(D*D)) ≤ k*((2*r+3)*(D*D)) :=
      Nat.mul_le_mul_left k (Nat.mul_le_mul_right (D*D) hn)
    have hlt := Nat.lt_of_lt_of_le hcs (Nat.le_trans hm hkn)
    have e1 : k*((2*r+3)*(D*D)) = 3*k*(D*D) + 2*k*r*(D*D) := by
      rw [dist (2*r) 3, Nat.mul_add, Nat.add_comm]
      have a1 : k*(3*(D*D)) = 3*k*(D*D) := by rw [turn k 3 (D*D), ← assoc 3 k (D*D)]
      have a2 : k*(2*r*(D*D)) = 2*k*r*(D*D) := by
        rw [turn k (2*r) (D*D), ← assoc (2*r) k (D*D), assoc 2 r k, Nat.mul_comm r k, ← assoc 2 k r]
      rw [a1, a2]
    rw [e1] at hlt
    exact Nat.lt_of_add_lt_add_right hlt
  have hT2 : T*T < 3*k*r*(D*D) := by
    have hTW := T_sq_le_r_W n r A
    have hlt := Nat.mul_lt_mul_of_pos_left hW hr
    have e : r*(3*k*(D*D)) = 3*k*r*(D*D) := by
      rw [← assoc, Nat.mul_comm r (3*k)]
    rw [e] at hlt
    exact Nat.lt_of_le_of_lt hTW hlt
  have hl_eq : 3*q + (2*p - 3*q) = 2*p := Nat.add_sub_of_le hp3q
  generalize 2*p - 3*q = l at hl_eq
  have h6 := Nat.mul_lt_mul_of_pos_left h1 (show 0 < 6 by decide)
  have hlT := Nat.mul_le_mul_left l (Nat.le_of_lt hT2)
  have hcomb := Nat.add_lt_add_of_lt_of_le h6 hlT
  let M := 2*p + 3*q
  have hM1 : 6*q + l = M := by
    change 6*q + l = 2*p + 3*q
    rw [← hl_eq]
    have : 6*q = 3*q + 3*q := by rw [← dist 3 3 q]
    rw [this, Nat.add_assoc, Nat.add_comm (3*q) (3*q + l)]
  have hM2 : 12*p = 3*M + 3*l := by
    change 12*p = 3*(2*p + 3*q) + 3*l
    rw [Nat.mul_add 3 (2*p) (3*q), Nat.add_assoc, ← Nat.mul_add 3 (3*q) l, hl_eq]
    rw [← assoc 3 2 p, ← dist 6 6 p]
  have hL1 : 6*(q*(T*T) + 2*k*r*p*(D*D)) + l*(T*T) =
      (M*(T*T) + 3*M*(k*r*(D*D))) + 3*l*(k*r*(D*D)) := by
    rw [Nat.mul_add]
    have e1 : 6*(q*(T*T)) + l*(T*T) = M*(T*T) := by
      rw [← assoc 6 q (T*T), ← dist (6*q) l (T*T), hM1]
    have e2 : 6*(2*k*r*p*(D*D)) = 3*M*(k*r*(D*D)) + 3*l*(k*r*(D*D)) := by
      have t1 : 6*(2*k*r*p*(D*D)) = 12*p*(k*r*(D*D)) := by
        have a : 2*k*r*p*(D*D) = 2*p*(k*r*(D*D)) := by
          have : 2*k*r*p = 2*p*(k*r) := by
            rw [assoc 2 k r, assoc 2 (k*r) p, Nat.mul_comm (k*r) p, ← assoc 2 p (k*r)]
          rw [this, assoc (2*p) (k*r) (D*D)]
        rw [a, ← assoc 6 (2*p) (k*r*(D*D)), ← assoc 6 2 p]
      rw [t1, hM2, dist]
    rw [Nat.add_right_comm (6*(q*(T*T))) (6*(2*k*r*p*(D*D))) (l*(T*T)), e1, e2, ← Nat.add_assoc]
  have hR1 : 6*(k*p*D*T) + l*(3*k*r*(D*D)) =
      6*(k*p*D*T) + 3*l*(k*r*(D*D)) := by
    have e : l*(3*k*r*(D*D)) = 3*l*(k*r*(D*D)) := by
      rw [assoc 3 k r, assoc 3 (k*r) (D*D), turn l 3 (k*r*(D*D)), ← assoc 3 l (k*r*(D*D))]
    rw [e]
  rw [hL1, hR1] at hcomb
  have hmid : M*(T*T) + 3*M*(k*r*(D*D)) < 6*(k*p*D*T) :=
    Nat.lt_of_add_lt_add_right hcomb
  have hMpos : 0 < M := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hp) (Nat.le_add_right _ _)
  have h4M : 0 < 4*M := Nat.mul_pos (by decide) hMpos
  have hlt4 := Nat.mul_lt_mul_of_pos_left hmid h4M
  have ham := two_mul_le_sq_add_sq (2*M*T) (6*k*p*D)
  have hL2 : 4*M*(M*(T*T) + 3*M*(k*r*(D*D))) =
      (2*M*T)*(2*M*T) + (r*(M*M))*(12*k*(D*D)) := by
    rw [Nat.mul_add]
    have e1 : 4*M*(M*(T*T)) = (2*M*T)*(2*M*T) := by
      have : (2*M*T)*(2*M*T) = (2*M)*(2*M)*(T*T) := by
        rw [assoc, turn T (2*M) T, ← assoc, ← assoc]
      rw [this]
      have : (2*M)*(2*M) = 4*M*M := by
        rw [assoc 2 M (2*M), turn M 2 M, ← assoc 2 2 (M*M), ← assoc 4 M M]
      rw [this, assoc (4*M) M (T*T)]
    have e2 : 4*M*(3*M*(k*r*(D*D))) = (r*(M*M))*(12*k*(D*D)) := by
      have a : 4*M*(3*M) = 12*(M*M) := by
        rw [assoc 4 M (3*M), turn M 3 M, ← assoc 4 3 (M*M)]
      have b : 4*M*(3*M*(k*r*(D*D))) = (12*(M*M))*(k*r*(D*D)) := by
        rw [← assoc (4*M) (3*M), a]
      rw [b]
      have c : k*r*(D*D) = r*(k*(D*D)) := by
        rw [Nat.mul_comm k r, assoc r k (D*D)]
      rw [c, turn (12*(M*M)) r (k*(D*D))]
      rw [← assoc r (12*(M*M)), turn r 12 (M*M), assoc 12 (r*(M*M)) (k*(D*D))]
      rw [turn 12 (r*(M*M)) (k*(D*D)), ← assoc 12 k (D*D)]
    rw [e1, e2]
  have hR2 : 4*M*(6*(k*p*D*T)) = 2*((2*M*T)*(6*k*p*D)) := by
    have e1 : 2*((2*M*T)*(6*k*p*D)) = (4*M*T)*(6*k*p*D) := by
      rw [← assoc 2 (2*M*T), ← assoc 2 (2*M), ← assoc 2 2 M]
    rw [e1, assoc (4*M) T (6*k*p*D), Nat.mul_comm T (6*k*p*D)]
    have e2 : 6*k*p*D*T = 6*(k*p*D*T) := by
      rw [assoc 6 k p, assoc 6 (k*p) D, assoc 6 (k*p*D) T]
    rw [← assoc (4*M) (6*k*p*D) T, assoc (4*M) (6*k*p*D) T, e2]
  have hSq2 : (6*k*p*D)*(6*k*p*D) = (3*k*(p*p))*(12*k*(D*D)) := by
    have e1 : (6*k*p*D)*(6*k*p*D) = (6*k*p)*(6*k*p)*(D*D) := by
      rw [assoc, turn D (6*k*p) D, ← assoc, ← assoc]
    have e2 : (6*k*p)*(6*k*p) = (6*k)*(6*k)*(p*p) := by
      rw [assoc, turn p (6*k) p, ← assoc, ← assoc]
    have e3 : (6*k)*(6*k) = 36*(k*k) := by
      rw [assoc 6 k (6*k), turn k 6 k, ← assoc 6 6 (k*k)]
    have e4 : (3*k*(p*p))*(12*k*(D*D)) = (36*(k*k))*(p*p)*(D*D) := by
      rw [← assoc (3*k*(p*p)) (12*k) (D*D)]
      have : (3*k*(p*p))*(12*k) = 36*(k*k)*(p*p) := by
        rw [Nat.mul_comm (3*k*(p*p)) (12*k), ← assoc (12*k) (3*k) (p*p)]
        have : 12*k*(3*k) = 36*(k*k) := by
          rw [assoc 12 k (3*k), turn k 3 k, ← assoc 12 3 (k*k)]
        rw [this]
      rw [this]
    rw [e1, e2, e3, e4]
  rw [hL2, hR2] at hlt4
  have hlt5 := Nat.lt_of_lt_of_le hlt4 ham
  rw [hSq2] at hlt5
  have hlt6 := Nat.lt_of_add_lt_add_left hlt5
  exact cancel hlt6

private def pTable : Nat → Nat
  | 1 => 100 | 2 => 142 | 3 => 174 | 4 => 200 | 5 => 224 | 6 => 245 | 7 => 265
  | 8 => 283 | 9 => 300 | 10 => 317 | 11 => 332 | 12 => 347 | 13 => 361 | 14 => 375
  | 15 => 388 | 16 => 400 | 17 => 413 | 18 => 425 | 19 => 436 | 20 => 448 | 21 => 459
  | 22 => 470 | 23 => 480 | 24 => 490 | 25 => 500 | 26 => 510 | 27 => 520 | 28 => 530
  | 29 => 539 | 30 => 548 | 31 => 557 | 32 => 566 | 33 => 575 | 34 => 584 | 35 => 592
  | 36 => 600 | 37 => 609 | 38 => 617 | 39 => 625 | 40 => 633 | 41 => 641 | _ => 0

private def checkCert (offset r : Nat) : Bool :=
  let n := 2 * r + 3
  let k := n - offset
  let p := pTable r
  (0 < p) && (r * 10000 ≤ p * p) &&
    ((k * p ≤ 800 * r) ||
     ((300 ≤ 2 * p) && (3 * k * (p * p) ≤ r * ((2 * p + 300) * (2 * p + 300)))))

private theorem checkCert_formA :
    ∀ r : Fin 37, 0 < r.val → checkCert 0 r.val = true := by
  decide

private theorem checkCert_formB :
    ∀ r : Fin 42, 0 < r.val → checkCert 2 r.val = true := by
  decide

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl, rfl⟩

private theorem bool_or_elim {a b : Bool} (h : (a || b) = true) :
    a = true ∨ b = true := by
  cases a <;> cases b <;> cases h
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

private theorem master_no_2r3_of_cert {k offset : Nat}
    (hr : 0 < r) (hn : n ≤ 2*r + 3) (hk : k ≤ (2*r + 3) - offset)
    (hcert : checkCert offset r = true)
    (h : Rows n r D A) (hc : ScoreCoord k n r D A) (hj : ScoreAllOnes k n r D A) :
    False := by
  unfold checkCert at hcert
  have ⟨h12, h3⟩ := bool_and_elim hcert
  have ⟨hp_b, hpq_b⟩ := bool_and_elim h12
  have hp : 0 < pTable r := of_decide_eq_true hp_b
  have hpq : r * (100 * 100) ≤ pTable r * pTable r := of_decide_eq_true hpq_b
  match bool_or_elim h3 with
  | Or.inl hsqrt_b =>
    have hsqrt : ((2*r + 3) - offset) * pTable r ≤ 8 * r * 100 := by
      have := of_decide_eq_true hsqrt_b
      have e : 8 * r * 100 = 800 * r := by
        rw [Nat.mul_comm (8*r) 100, ← assoc 100 8 r]
      rw [e]; exact this
    have hlt := master_sqrt_step hr hp hpq h hc hj
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ hk) hsqrt) hlt
  | Or.inr hb3_b =>
    have ⟨h300_b, hmain_b⟩ := bool_and_elim hb3_b
    have h300 : 3 * 100 ≤ 2 * pTable r := of_decide_eq_true h300_b
    have hmain : 3 * ((2*r + 3) - offset) * (pTable r * pTable r) ≤
        r * ((2 * pTable r + 3 * 100) * (2 * pTable r + 3 * 100)) :=
      of_decide_eq_true hmain_b
    have hlt := master_b3 hr hp hpq h300 hn h hc hj
    have hle : 3 * k * (pTable r * pTable r) ≤
        3 * ((2*r + 3) - offset) * (pTable r * pTable r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hk)
    exact Nat.not_lt_of_ge (Nat.le_trans hle hmain) hlt

theorem no_2r3_below_37 (hr : 0 < r) (hr36 : r ≤ 36)
    (h : Rows n r D A) (hc : ScoreCoord n n r D A) (hj : ScoreAllOnes n n r D A) :
    2*r + 4 ≤ n := by
  cases Nat.lt_or_ge (2*r + 3) n with
  | inl b => exact b
  | inr hn =>
    have hcert := checkCert_formA ⟨r, Nat.lt_succ_of_le hr36⟩ hr
    exact False.elim (master_no_2r3_of_cert (offset := 0) hr hn hn hcert h hc hj)

theorem no_cone_2r3_below_42 (hr : 0 < r) (hr41 : r ≤ 41)
    (h : Rows n r D A) (hc : ScoreCoord (n - 2) n r D A) (hj : ScoreAllOnes (n - 2) n r D A) :
    2*r + 4 ≤ n := by
  cases Nat.lt_or_ge (2*r + 3) n with
  | inl b => exact b
  | inr hn =>
    have hcert := checkCert_formB ⟨r, Nat.lt_succ_of_le hr41⟩ hr
    have hk : n - 2 ≤ (2*r + 3) - 2 := Nat.sub_le_sub_right hn 2
    exact False.elim (master_no_2r3_of_cert (offset := 2) hr hn hk hcert h hc hj)

end Obstructions

/-! ## Section 3: Exact Three-Moment Construction (`r ≥ 37` and `r ≥ 42`) -/

set_option maxHeartbeats 2000000

def sm : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sm n f + f n

theorem sm_add (n : Nat) (f g : Nat → Int) :
    sm n (fun i => f i + g i) = sm n f + sm n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm, ih]; omega

theorem sm_sub (n : Nat) (f g : Nat → Int) :
    sm n (fun i => f i - g i) = sm n f - sm n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm, ih]; omega

theorem sm_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sm n (fun i => c * f i) = c * sm n f := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp only [sm, ih, Int.mul_add]

theorem sm_const (n : Nat) (c : Int) :
    sm n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp only [sm, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sm_congr {n : Nat} (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sm n f = sm n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sm]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sm_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sm n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sm]
    exact Int.add_nonneg (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem sm_sq_nonneg (n : Nat) (f : Nat → Int) :
    0 ≤ sm n (fun i => f i ^ 2) :=
  sm_nonneg n _ fun i _ => Int.sq_nonneg (f i)

theorem sm_sq_zero_imp {n : Nat} {f : Nat → Int}
    (h : sm n (fun i => f i ^ 2) = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    simp only [sm] at h
    have h1 := sm_sq_nonneg n f
    have h2 := Int.sq_nonneg (f n)
    have hz1 : sm n (fun i => f i ^ 2) = 0 := by omega
    have hz2 : f n ^ 2 = 0 := by omega
    intro i hi
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl e =>
      rw [e]
      by_cases hf : f n = 0
      · exact hf
      · have hpos : 0 < f n * f n := by
          cases Int.lt_or_gt_of_ne hf with
          | inl hn =>
            have : 0 < (-f n) * (-f n) := Int.mul_pos (by omega) (by omega)
            have eq : (-f n) * (-f n) = f n * f n := by grind
            omega
          | inr hp => exact Int.mul_pos hp hp
        have eq2 : f n ^ 2 = f n * f n := by grind
        omega
    | inr e => exact ih hz1 i e

theorem sm_single {n j : Nat} (hj : j < n) (v : Int) :
    sm n (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ n ih =>
    simp only [sm]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
    | inl e =>
      have h0 : sm n (fun i => if i = j then v else 0) = 0 := by
        rw [sm_congr _ (fun _ => 0) (fun i hi => by rw [e]; simp [Nat.ne_of_lt hi]), sm_const, Int.mul_zero]
      rw [h0, e]
      simp
    | inr e =>
      simp [Nat.ne_of_gt e, ih e]

theorem sm_ofNat (n : Nat) (f : Nat → Nat) :
    (S n f : Int) = sm n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, sm, Int.natCast_add, ih]

theorem sm_append (m k : Nat) (f : Nat → Int) :
    sm (m + k) f = sm m f + sm k (fun i => f (m + i)) := by
  induction k with
  | zero => simp [sm]
  | succ k ih =>
    rw [Nat.add_succ, sm, ih, sm, Int.add_assoc]

def Coercive (n r D : Nat) (A : Nat → Nat → Nat) : Prop :=
  ∀ (x : Nat → Int) (t : Int),
    (sm r (fun j => x j ^ 2) ≠ 0 ∨ t ≠ 0) →
    2 * (D : Int) ^ 2 * sm r (fun j => x j ^ 2) <
      sm n (fun i => (sm r (fun j => (A i j : Int) * x j) - t) ^ 2)

def CoerciveCone (n r D : Nat) (A : Nat → Nat → Nat) : Prop :=
  ∀ (x : Nat → Int) (t : Int),
    (sm r (fun j => x j ^ 2) ≠ 0 ∨ t ≠ 0) →
    2 * (D : Int) ^ 2 * sm r (fun j => x j ^ 2) + 2 * t ^ 2 <
      sm n (fun i => (sm r (fun j => (A i j : Int) * x j) - t) ^ 2)

def ExistsValid (n r : Nat) : Prop :=
  ∃ (D : Nat) (A : Nat → Nat → Nat),
    0 < D ∧ Rows n r D A ∧ Coercive n r D A

def ExistsValidCone (n r : Nat) : Prop :=
  ∃ (D : Nat) (A : Nat → Nat → Nat),
    0 < D ∧ Rows n r D A ∧ CoerciveCone n r D A

/-! ### Bridging `Coercive` / `CoerciveCone` to the Zero-Axiom Obstructions -/

private theorem sm_expand_coord (n r D k j : Nat) (A : Nat → Nat → Nat) (hj : j < r) :
    sm n (fun i => (sm r (fun l => (A i l : Int) * (if l = j then (k : Int) else 0)) - (D : Int)) ^ 2) =
      (k : Int) ^ 2 * (col n A j : Int) - 2 * (k : Int) * (S n (fun i => A i j * D) : Int) +
      (n : Int) * (D : Int) ^ 2 := by
  have hrow (i : Nat) :
      sm r (fun l => (A i l : Int) * (if l = j then (k : Int) else 0)) = (k : Int) * (A i j : Int) := by
    have heq : sm r (fun l => (A i l : Int) * (if l = j then (k : Int) else 0)) =
        sm r (fun l => if l = j then (k : Int) * (A i j : Int) else 0) :=
      sm_congr _ _ fun l _ => by
        by_cases hlj : l = j
        · subst hlj; simp [Int.mul_comm]
        · simp [hlj]
    rw [heq, sm_single hj]
  have h1 : sm n (fun i => (sm r (fun l => (A i l : Int) * (if l = j then (k : Int) else 0)) - (D : Int)) ^ 2) =
      sm n (fun i => ((k : Int) * (A i j : Int) - (D : Int)) ^ 2) :=
    sm_congr _ _ fun i _ => by rw [hrow i]
  rw [h1]
  have hexp (i : Nat) :
      ((k : Int) * (A i j : Int) - (D : Int)) ^ 2 =
        ((k : Int) ^ 2 * ((A i j : Int) * (A i j : Int)) + (D : Int) ^ 2) -
        2 * (k : Int) * ((A i j : Int) * (D : Int)) := by grind
  rw [sm_congr _ _ fun i _ => hexp i, sm_sub, sm_add, sm_mul_left, sm_mul_left, sm_const]
  unfold col sq
  rw [sm_ofNat, sm_ofNat]
  have e1 : sm n (fun i => ((A i j * A i j : Nat) : Int)) = sm n (fun i => (A i j : Int) * (A i j : Int)) :=
    sm_congr _ _ fun i _ => by simp [Int.natCast_mul]
  have e2 : sm n (fun i => ((A i j * D : Nat) : Int)) = sm n (fun i => (A i j : Int) * (D : Int)) :=
    sm_congr _ _ fun i _ => by simp [Int.natCast_mul]
  rw [e1, e2]
  grind

theorem tests_of_coercive {n r D : Nat} {A : Nat → Nat → Nat}
    (hD : 0 < D) (hc : Coercive n r D A) (k : Nat) :
    Tests n r D k A := by
  intro j hj
  let x : Nat → Int := fun l => if l = j then (k : Int) else 0
  have hne : sm r (fun l => x l ^ 2) ≠ 0 ∨ (D : Int) ≠ 0 := Or.inr (by omega)
  have hlt := hc x (D : Int) hne
  have hx2 : sm r (fun l => x l ^ 2) = (k : Int) ^ 2 := by
    have : sm r (fun l => x l ^ 2) = sm r (fun l => if l = j then (k : Int) ^ 2 else 0) :=
      sm_congr _ _ fun l _ => by by_cases hlj : l = j <;> simp [x, hlj]
    rw [this, sm_single hj]
  rw [hx2, sm_expand_coord n r D k j A hj] at hlt
  have : ((2 * k * S n (fun i => A i j * D) + 2 * (k * k) * (D * D) : Nat) : Int) <
      ((k * k * col n A j + n * (D * D) : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  exact Int.ofNat_lt.mp this

theorem testsCone_of_coerciveCone {n r D : Nat} {A : Nat → Nat → Nat}
    (hD : 0 < D) (hc : CoerciveCone n r D A) (k : Nat) :
    TestsCone n r D k A := by
  intro j hj
  let x : Nat → Int := fun l => if l = j then (k : Int) else 0
  have hne : sm r (fun l => x l ^ 2) ≠ 0 ∨ (D : Int) ≠ 0 := Or.inr (by omega)
  have hlt := hc x (D : Int) hne
  have hx2 : sm r (fun l => x l ^ 2) = (k : Int) ^ 2 := by
    have : sm r (fun l => x l ^ 2) = sm r (fun l => if l = j then (k : Int) ^ 2 else 0) :=
      sm_congr _ _ fun l _ => by by_cases hlj : l = j <;> simp [x, hlj]
    rw [this, sm_single hj]
  rw [hx2, sm_expand_coord n r D k j A hj] at hlt
  have : ((2 * k * S n (fun i => A i j * D) + 2 * (k * k + 1) * (D * D) : Nat) : Int) <
      ((k * k * col n A j + n * (D * D) : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  exact Int.ofNat_lt.mp this

private theorem sm_expand_vec (n : Nat) (v : Nat → Nat) (m t : Int) :
    sm n (fun i => (m * (v i : Int) - t) ^ 2) =
      m ^ 2 * (S n (fun i => v i * v i) : Int) - 2 * m * t * (S n v : Int) +
      (n : Int) * t ^ 2 := by
  have hexp (i : Nat) :
      (m * (v i : Int) - t) ^ 2 =
        (m ^ 2 * ((v i : Int) * (v i : Int)) + t ^ 2) - 2 * m * t * (v i : Int) := by grind
  rw [sm_congr _ _ fun i _ => hexp i, sm_sub, sm_add, sm_mul_left, sm_mul_left, sm_const]
  rw [sm_ofNat, sm_ofNat]
  have e1 : sm n (fun i => ((v i * v i : Nat) : Int)) = sm n (fun i => (v i : Int) * (v i : Int)) :=
    sm_congr _ _ fun i _ => by simp [Int.natCast_mul]
  rw [e1]
  grind

theorem pos_n_of_coercive {n r D : Nat} {A : Nat → Nat → Nat} (hc : Coercive n r D A) :
    0 < n := by
  have hlt := hc (fun _ => 0) 1 (Or.inr (by decide))
  have hz : sm r (fun _ => (0 : Int) ^ 2) = 0 := by rw [sm_const]; simp
  have hrow (i : Nat) : sm r (fun j => (A i j : Int) * 0) = 0 := by
    rw [sm_congr _ (fun _ => 0) (fun j _ => by simp), sm_const, Int.mul_zero]
  rw [hz, sm_congr _ (fun _ => (1 : Int)) (fun i _ => by rw [hrow i]; grind), sm_const] at hlt
  omega

theorem two_lt_n_of_coerciveCone {n r D : Nat} {A : Nat → Nat → Nat} (hc : CoerciveCone n r D A) :
    2 < n := by
  have hlt := hc (fun _ => 0) 1 (Or.inr (by decide))
  have hz : sm r (fun _ => (0 : Int) ^ 2) = 0 := by rw [sm_const]; simp
  have hrow (i : Nat) : sm r (fun j => (A i j : Int) * 0) = 0 := by
    rw [sm_congr _ (fun _ => 0) (fun j _ => by simp), sm_const, Int.mul_zero]
  rw [hz, sm_congr _ (fun _ => (1 : Int)) (fun i _ => by rw [hrow i]; grind), sm_const] at hlt
  omega

private theorem sq_pos_of_pos {a : Int} (h : 0 < a) : 0 < a ^ 2 := by
  have hp : 0 < a * a := Int.mul_pos h h
  have eq : a ^ 2 = a * a := by grind
  omega

theorem scores_of_coercive {n r D : Nat} {A : Nat → Nat → Nat}
    (hr : 0 < r) (hc : Coercive n r D A) :
    ScoreCoord n n r D A ∧ ScoreAllOnes n n r D A := by
  have hn : 0 < n := pos_n_of_coercive hc
  refine ⟨?_, ?_⟩
  · intro j hj
    let x : Nat → Int := fun l => if l = j then (n : Int) else 0
    let s : Int := (colSum n A j : Int)
    have hx2 : sm r (fun l => x l ^ 2) = (n : Int) ^ 2 := by
      have : sm r (fun l => x l ^ 2) = sm r (fun l => if l = j then (n : Int) ^ 2 else 0) :=
        sm_congr _ _ fun l _ => by by_cases hlj : l = j <;> simp [x, hlj]
      rw [this, sm_single hj]
    have hposn2 : 0 < (n : Int) ^ 2 := sq_pos_of_pos (by omega)
    have hlt := hc x s (Or.inl (by rw [hx2]; omega))
    have hrow (i : Nat) : sm r (fun l => (A i l : Int) * x l) = (n : Int) * (A i j : Int) := by
      have : sm r (fun l => (A i l : Int) * x l) =
          sm r (fun l => if l = j then (n : Int) * (A i j : Int) else 0) :=
        sm_congr _ _ fun l _ => by
          by_cases hlj : l = j
          · subst hlj; simp [x, Int.mul_comm]
          · simp [x, hlj]
      rw [this, sm_single hj]
    have hrhs : sm n (fun i => (sm r (fun l => (A i l : Int) * x l) - s) ^ 2) =
        (n : Int) ^ 2 * (col n A j : Int) - (n : Int) * s ^ 2 := by
      rw [sm_congr _ _ fun i _ => by rw [hrow i]]
      rw [sm_expand_vec n (fun i => A i j) (n : Int) s]
      have hcs : (S n (fun i => A i j) : Int) = s := rfl
      have hcol : (S n (fun i => A i j * A i j) : Int) = (col n A j : Int) := rfl
      rw [hcs, hcol]
      grind
    rw [hx2, hrhs] at hlt
    have hnat : ((n * (colSum n A j * colSum n A j + 2 * n * (D * D)) : Nat) : Int) <
        ((n * (n * col n A j) : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
    exact cancelL (Int.ofNat_lt.mp hnat)
  · let x : Nat → Int := fun _ => (n : Int)
    let t : Int := (S n (rowSum r A) : Int)
    have hx2 : sm r (fun l => x l ^ 2) = (r : Int) * (n : Int) ^ 2 := by
      change sm r (fun _ => (n : Int) ^ 2) = _
      rw [sm_const]
    have hpos : 0 < (r : Int) * (n : Int) ^ 2 :=
      Int.mul_pos (by omega) (sq_pos_of_pos (by omega))
    have hlt := hc x t (Or.inl (by rw [hx2]; omega))
    have hrow (i : Nat) : sm r (fun l => (A i l : Int) * x l) = (n : Int) * (rowSum r A i : Int) := by
      have : sm r (fun l => (A i l : Int) * (n : Int)) = sm r (fun l => (n : Int) * (A i l : Int)) :=
        sm_congr _ _ fun l _ => Int.mul_comm _ _
      rw [this, sm_mul_left, ← sm_ofNat]
      rfl
    have hrhs : sm n (fun i => (sm r (fun l => (A i l : Int) * x l) - t) ^ 2) =
        (n : Int) ^ 2 * (S n (fun i => rowSum r A i * rowSum r A i) : Int) - (n : Int) * t ^ 2 := by
      rw [sm_congr _ _ fun i _ => by rw [hrow i]]
      rw [sm_expand_vec n (rowSum r A) (n : Int) t]
      change (n : Int) ^ 2 * (S n (fun i => rowSum r A i * rowSum r A i) : Int) -
        2 * (n : Int) * t * t + (n : Int) * t ^ 2 = _
      grind
    rw [hx2, hrhs] at hlt
    have hnat : ((n * (S n (rowSum r A) * S n (rowSum r A) + 2 * n * r * (D * D)) : Nat) : Int) <
        ((n * (n * S n (fun i => rowSum r A i * rowSum r A i)) : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
    exact cancelL (Int.ofNat_lt.mp hnat)

theorem scores_of_coerciveCone {n r D : Nat} {A : Nat → Nat → Nat}
    (hr : 0 < r) (hc : CoerciveCone n r D A) :
    ScoreCoord (n - 2) n r D A ∧ ScoreAllOnes (n - 2) n r D A := by
  have hn2 : 2 < n := two_lt_n_of_coerciveCone hc
  let k := n - 2
  have hkpos : 0 < k := by omega
  have hkn : (n : Int) = (k : Int) + 2 := by omega
  refine ⟨?_, ?_⟩
  · intro j hj
    let x : Nat → Int := fun l => if l = j then (k : Int) else 0
    let s : Int := (colSum n A j : Int)
    have hx2 : sm r (fun l => x l ^ 2) = (k : Int) ^ 2 := by
      have : sm r (fun l => x l ^ 2) = sm r (fun l => if l = j then (k : Int) ^ 2 else 0) :=
        sm_congr _ _ fun l _ => by by_cases hlj : l = j <;> simp [x, hlj]
      rw [this, sm_single hj]
    have hposk2 : 0 < (k : Int) ^ 2 := sq_pos_of_pos (by omega)
    have hlt := hc x s (Or.inl (by rw [hx2]; omega))
    have hrow (i : Nat) : sm r (fun l => (A i l : Int) * x l) = (k : Int) * (A i j : Int) := by
      have : sm r (fun l => (A i l : Int) * x l) =
          sm r (fun l => if l = j then (k : Int) * (A i j : Int) else 0) :=
        sm_congr _ _ fun l _ => by
          by_cases hlj : l = j
          · subst hlj; simp [x, Int.mul_comm]
          · simp [x, hlj]
      rw [this, sm_single hj]
    have hrhs : sm n (fun i => (sm r (fun l => (A i l : Int) * x l) - s) ^ 2) =
        (k : Int) ^ 2 * (col n A j : Int) - (k : Int) * s ^ 2 + 2 * s ^ 2 := by
      rw [sm_congr _ _ fun i _ => by rw [hrow i]]
      rw [sm_expand_vec n (fun i => A i j) (k : Int) s]
      have hcs : (S n (fun i => A i j) : Int) = s := rfl
      have hcol : (S n (fun i => A i j * A i j) : Int) = (col n A j : Int) := rfl
      rw [hcs, hcol, hkn]
      grind
    rw [hx2, hrhs] at hlt
    have hnat : ((k * (colSum n A j * colSum n A j + 2 * k * (D * D)) : Nat) : Int) <
        ((k * (k * col n A j) : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
    exact cancelL (Int.ofNat_lt.mp hnat)
  · let x : Nat → Int := fun _ => (k : Int)
    let t : Int := (S n (rowSum r A) : Int)
    have hx2 : sm r (fun l => x l ^ 2) = (r : Int) * (k : Int) ^ 2 := by
      change sm r (fun _ => (k : Int) ^ 2) = _
      rw [sm_const]
    have hpos : 0 < (r : Int) * (k : Int) ^ 2 :=
      Int.mul_pos (by omega) (sq_pos_of_pos (by omega))
    have hlt := hc x t (Or.inl (by rw [hx2]; omega))
    have hrow (i : Nat) : sm r (fun l => (A i l : Int) * x l) = (k : Int) * (rowSum r A i : Int) := by
      have : sm r (fun l => (A i l : Int) * (k : Int)) = sm r (fun l => (k : Int) * (A i l : Int)) :=
        sm_congr _ _ fun l _ => Int.mul_comm _ _
      rw [this, sm_mul_left, ← sm_ofNat]
      rfl
    have hrhs : sm n (fun i => (sm r (fun l => (A i l : Int) * x l) - t) ^ 2) =
        (k : Int) ^ 2 * (S n (fun i => rowSum r A i * rowSum r A i) : Int) - (k : Int) * t ^ 2 + 2 * t ^ 2 := by
      rw [sm_congr _ _ fun i _ => by rw [hrow i]]
      rw [sm_expand_vec n (rowSum r A) (k : Int) t]
      rw [hkn]
      change ((k : Int) ^ 2 * (S n (fun i => rowSum r A i * rowSum r A i) : Int) -
        2 * (k : Int) * t * t + ((k : Int) + 2) * t ^ 2) = _
      grind
    rw [hx2, hrhs] at hlt
    have hnat : ((k * (S n (rowSum r A) * S n (rowSum r A) + 2 * k * r * (D * D)) : Nat) : Int) <
        ((k * (k * S n (fun i => rowSum r A i * rowSum r A i)) : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
    exact cancelL (Int.ofNat_lt.mp hnat)

/-! ### Three-Moment Construction (`K = 10000`, Sharp for `r ≥ 37` and `r ≥ 42`) -/

private theorem mulR {a b c : Int} (h : a ≤ b) (k : 0 ≤ c) : a * c ≤ b * c :=
  Int.mul_le_mul_of_nonneg_right h k

private theorem sqUp {x y : Int} (h : 0 ≤ x) (k : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  have := Int.mul_le_mul k k h (by omega)
  grind

def bTerm (i x S T U : Int) : Int :=
  x + (2 * i ^ 2 - 2) * S - 4 * i * T + 2 * U

def pair (D t i x S T U : Int) : Int :=
  (D * x - t) ^ 2 + (D * x + bTerm i x S T U - t) ^ 2

def tail3 (C d t S T U : Int) : Int :=
  (C * S + d * T - t) ^ 2 + (C * S + d * U - t) ^ 2 + (C * S - d * (T + U) - t) ^ 2

theorem step10000 (D t i x S T U B : Int) (hi : 0 ≤ i) (hj : i ≤ B) (hb : 1 ≤ B) :
    (20000 * D ^ 2 + 20000 * D - 400000000) * x ^ 2 - 40000 * D * x * t + 19999 * t ^ 2 +
    20000 * D * x * ((2 * i ^ 2 - 2) * S - 4 * i * T + 2 * U) -
    6400000000 * B ^ 4 * (S ^ 2 + T ^ 2 + U ^ 2)
    ≤ 10000 * pair D t i x S T U := by
  have h := Int.mul_le_mul hj hj hi (by omega)
  have g := Int.mul_le_mul hb hb (by decide) (by omega)
  have m : i ≤ B ^ 2 := by
    have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ B by omega)
    grind
  have aux (a y : Int) (ha : -4 * B ^ 2 ≤ a) (ha' : a ≤ 4 * B ^ 2) :
      (a * y) ^ 2 ≤ 16 * B ^ 4 * y ^ 2 := by
    have := mulR
      (Int.mul_nonneg (show 0 ≤ 4 * B ^ 2 - a by omega) (show 0 ≤ 4 * B ^ 2 + a by omega))
      (Int.sq_nonneg y)
    grind
  have hi2 := Int.sq_nonneg i
  have h1 := aux (2 * i ^ 2 - 2) S (by grind) (by grind)
  have h2 := aux (-4 * i) T (by grind) (by grind)
  have h3 := aux 2 U (by grind) (by grind)
  have four (a c d e : Int) : (a + c + d + e) ^ 2 ≤ 4 * (a ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
    have := Int.sq_nonneg (a - c)
    have := Int.sq_nonneg (d - e)
    have := Int.sq_nonneg (a + c - d - e)
    grind
  have h4 := four x ((2 * i ^ 2 - 2) * S) (-4 * i * T) (2 * U)
  have h5 := Int.sq_nonneg (10000 * bTerm i x S T U - t)
  have h6 := Int.sq_nonneg (bTerm i x S T U)
  unfold pair
  unfold bTerm at *
  grind

theorem bulk10000 (n : Nat) (x : Nat → Int) (D t S T U B : Int)
    (hn : (n : Int) ≤ B) (hb : 1 ≤ B) :
    (20000 * D ^ 2 + 20000 * D - 400000000) * sm n (fun i => x i ^ 2) -
    40000 * D * sm n x * t + 19999 * (n : Int) * t ^ 2 +
    20000 * D * ((2 * sm n (fun i => (i : Int) ^ 2 * x i) - 2 * sm n x) * S -
      4 * sm n (fun i => (i : Int) * x i) * T + 2 * sm n x * U) -
    6400000000 * (n : Int) * B ^ 4 * (S ^ 2 + T ^ 2 + U ^ 2)
    ≤ 10000 * sm n (fun i => pair D t (i : Int) (x i) S T U) := by
  induction n with
  | zero => simp [sm]
  | succ n ih =>
    have := ih (by omega)
    have := step10000 D t (n : Int) (x n) S T U B (by omega) (by omega) hb
    simp only [sm, Int.natCast_succ]
    grind

theorem finish37 (r u B C d D Q S T U t E : Int)
    (hD0 : 40000 ≤ D)
    (hDu : 10000 * D = u * C)
    (hQ0 : 0 ≤ Q)
    (hC2 : 10000 * (8 * D + 640000 * r * B ^ 4) ≤ C ^ 2)
    (hd2 : 8 * D + 640000 * r * B ^ 4 ≤ d ^ 2)
    (hquad : 10 * (2 * u + 30000) ^ 2 ≤ 29999 * (199990 * r + 290000))
    (h : (20000 * D ^ 2 + 20000 * D - 400000000) * Q - 40000 * D * S * t +
      19999 * r * t ^ 2 + 20000 * D * ((2 * U - 2 * S) * S - 4 * T * T + 2 * S * U) -
      6400000000 * r * B ^ 4 * (S ^ 2 + T ^ 2 + U ^ 2) ≤ 10000 * E) :
    10 * (2 * D ^ 2 + D) * Q + t ^ 2 ≤ 10 * (E + tail3 C d t S T U) := by
  have hDst : 40000 * D * S * t = 4 * u * C * S * t := by
    have : 40000 * D = 4 * (10000 * D) := by omega
    rw [this, hDu]; grind
  have hdiag : 0 ≤ (10000 * D - 400000000) * Q := Int.mul_nonneg (by omega) hQ0
  have hS := mulR hC2 (Int.sq_nonneg S)
  have hTU := mulR hd2 (show 0 ≤ T ^ 2 + U ^ 2 by
    have := Int.sq_nonneg T; have := Int.sq_nonneg U; omega)
  have hSU := Int.mul_nonneg (show 0 ≤ D by omega) (Int.sq_nonneg (S + U))
  have hU := Int.mul_nonneg (show 0 ≤ D by omega) (Int.sq_nonneg U)
  have hw := Int.sq_nonneg (d * (T + U))
  have hmid : 100000 * (2 * D ^ 2 + D) * Q + 10000 * t ^ 2 +
      (299990 * C ^ 2 * S ^ 2 - 20 * (2 * u + 30000) * C * S * t + (199990 * r + 290000) * t ^ 2)
      ≤ 100000 * (E + tail3 C d t S T U) := by
    unfold tail3
    grind
  have hpos_quad : 0 ≤ 299990 * C ^ 2 * S ^ 2 - 20 * (2 * u + 30000) * C * S * t +
      (199990 * r + 290000) * t ^ 2 := by
    have hsq := Int.sq_nonneg (29999 * C * S - (2 * u + 30000) * t)
    have hq := mulR hquad (Int.sq_nonneg t)
    have h29 : 0 ≤ 29999 * (299990 * C ^ 2 * S ^ 2 - 20 * (2 * u + 30000) * C * S * t +
        (199990 * r + 290000) * t ^ 2) := by
      grind
    omega
  have hdiv : 10000 * (10 * (2 * D ^ 2 + D) * Q + t ^ 2) ≤
      10000 * (10 * (E + tail3 C d t S T U)) := by grind
  omega

theorem finish42 (r u B C d D Q S T U t E : Int)
    (hD0 : 40000 ≤ D)
    (hDu : 10000 * D = u * C)
    (hQ0 : 0 ≤ Q)
    (hC2 : 10000 * (8 * D + 640000 * r * B ^ 4) ≤ C ^ 2)
    (hd2 : 8 * D + 640000 * r * B ^ 4 ≤ d ^ 2)
    (hquad : (2 * u + 30000) ^ 2 ≤ 29999 * (19999 * r + 10000))
    (h : (20000 * D ^ 2 + 20000 * D - 400000000) * Q - 40000 * D * S * t +
      19999 * r * t ^ 2 + 20000 * D * ((2 * U - 2 * S) * S - 4 * T * T + 2 * S * U) -
      6400000000 * r * B ^ 4 * (S ^ 2 + T ^ 2 + U ^ 2) ≤ 10000 * E) :
    (2 * D ^ 2 + D) * Q + 2 * t ^ 2 ≤ E + tail3 C d t S T U := by
  have hDst : 40000 * D * S * t = 4 * u * C * S * t := by
    have : 40000 * D = 4 * (10000 * D) := by omega
    rw [this, hDu]; grind
  have hdiag : 0 ≤ (10000 * D - 400000000) * Q := Int.mul_nonneg (by omega) hQ0
  have hS := mulR hC2 (Int.sq_nonneg S)
  have hTU := mulR hd2 (show 0 ≤ T ^ 2 + U ^ 2 by
    have := Int.sq_nonneg T; have := Int.sq_nonneg U; omega)
  have hSU := Int.mul_nonneg (show 0 ≤ D by omega) (Int.sq_nonneg (S + U))
  have hU := Int.mul_nonneg (show 0 ≤ D by omega) (Int.sq_nonneg U)
  have hw := Int.sq_nonneg (d * (T + U))
  have hmid : 10000 * (2 * D ^ 2 + D) * Q + 20000 * t ^ 2 +
      (29999 * C ^ 2 * S ^ 2 - 2 * (2 * u + 30000) * C * S * t + (19999 * r + 10000) * t ^ 2)
      ≤ 10000 * (E + tail3 C d t S T U) := by
    unfold tail3
    grind
  have hpos_quad : 0 ≤ 29999 * C ^ 2 * S ^ 2 - 2 * (2 * u + 30000) * C * S * t +
      (19999 * r + 10000) * t ^ 2 := by
    have hsq := Int.sq_nonneg (29999 * C * S - (2 * u + 30000) * t)
    have hq := mulR hquad (Int.sq_nonneg t)
    have h29 : 0 ≤ 29999 * (29999 * C ^ 2 * S ^ 2 - 2 * (2 * u + 30000) * C * S * t +
        (19999 * r + 10000) * t ^ 2) := by
      grind
    omega
  have hdiv : 10000 * ((2 * D ^ 2 + D) * Q + 2 * t ^ 2) ≤
      10000 * (E + tail3 C d t S T U) := by grind
  omega

def uNat (r : Nat) : Nat := (100000000 * r).sqrt + 2
def LNat (r : Nat) : Nat := r ^ 6
def DNat (r : Nat) : Nat := uNat r * LNat r * LNat r
def CNat (r : Nat) : Nat := 10000 * LNat r * LNat r
def dNat (r : Nat) : Nat := uNat r * LNat r

def tmMat (r : Nat) (i j : Nat) : Nat :=
  if i < r then
    if j = i then DNat r else 0
  else if i < 2 * r then
    let m := i - r
    if j = m then DNat r - 1
    else 2 * ((if m ≤ j then j - m else m - j) ^ 2) - 2
  else if i = 2 * r then
    CNat r + dNat r * j
  else if i = 2 * r + 1 then
    CNat r + dNat r * (j * j)
  else
    CNat r - dNat r * (j * (j + 1))

private theorem tmParams_bounds (r : Nat) (hr37 : 37 ≤ r) :
    let w : Int := ((100000000 * r).sqrt : Int)
    let u : Int := (uNat r : Int)
    let D : Int := (DNat r : Int)
    let C : Int := (CNat r : Int)
    let d : Int := (dNat r : Int)
    60827 ≤ w ∧
    w ^ 2 ≤ 100000000 * (r : Int) ∧
    100000000 * (r : Int) < (w + 1) ^ 2 ∧
    40000 ≤ D ∧
    10000 * D = u * C ∧
    2 * d * (r : Int) ^ 2 ≤ C ∧
    (r : Int) * (C + d * (r : Int) ^ 2) ^ 2 ≤ D ^ 2 ∧
    (D - 1) ^ 2 + (r : Int) * (2 * (r : Int) ^ 2) ^ 2 ≤ D ^ 2 ∧
    8 * D + 640000 * (r : Int) ^ 5 ≤ d ^ 2 ∧
    10000 * (8 * D + 640000 * (r : Int) ^ 5) ≤ C ^ 2 := by
  intro w u D C d
  let L : Int := (LNat r : Int)
  have hw_lo : w ^ 2 ≤ 100000000 * (r : Int) := by
    have h := Int.ofNat_le.mpr (Nat.sqrt_le (100000000 * r))
    simp only [Int.natCast_mul] at h
    unfold w; grind
  have hw_hi : 100000000 * (r : Int) < (w + 1) ^ 2 := by
    have h := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt (100000000 * r))
    simp only [Int.natCast_mul] at h
    unfold w; grind
  have hw60827 : 60827 ≤ w := by
    by_cases hlt : w < 60827
    · have h1 : w + 1 ≤ 60827 := by omega
      have h2 : (w + 1) ^ 2 ≤ 60827 ^ 2 := sqUp (by unfold w; omega) h1
      omega
    · omega
  have hrI : (37 : Int) ≤ (r : Int) := by omega
  have hr2 : (1369 : Int) ≤ (r : Int) ^ 2 := by
    have := sqUp (by decide) hrI; grind
  have hr3 : (50653 : Int) ≤ (r : Int) ^ 3 := by
    have := Int.mul_le_mul hrI hr2 (by decide) (by omega); grind
  have hr4 : (1874161 : Int) ≤ (r : Int) ^ 4 := by
    have := sqUp (by decide) hr2; grind
  have hr5 : (69343957 : Int) ≤ (r : Int) ^ 5 := by
    have := Int.mul_le_mul hrI hr4 (by decide) (by omega); grind
  have hL_eq : L = (r : Int) ^ 6 := by
    unfold L LNat; simp [Int.natCast_pow]
  have hL_ge : (2565726409 : Int) ≤ L := by
    have := Int.mul_le_mul hrI hr5 (by decide) (by omega); rw [hL_eq]; grind
  have hw_le_r : w ≤ 10000 * (r : Int) := by
    by_cases hgt : 10000 * (r : Int) < w
    · have h1 : 10000 * (r : Int) ≤ w := by omega
      have h2 := sqUp (by omega) h1
      have h3 : 100000000 * (r : Int) < (10000 * (r : Int)) ^ 2 := by
        have := Int.mul_le_mul_of_nonneg_left hrI (show (0 : Int) ≤ 100000000 * (r : Int) by omega)
        grind
      omega
    · omega
  have hu_eq : u = w + 2 := by unfold u uNat w; simp
  have hu_ge : 60829 ≤ u := by omega
  have hu_le : u ≤ 10001 * (r : Int) := by omega
  have hD_eq : D = u * L * L := by unfold D DNat u L; simp [Int.natCast_mul]
  have hC_eq : C = 10000 * L * L := by unfold C CNat L; simp [Int.natCast_mul]
  have hd_eq : d = u * L := by unfold d dNat u L; simp [Int.natCast_mul]
  have hL2_ge : L ≤ L * L := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ L by omega) (show (0 : Int) ≤ L by omega)
    grind
  have hD_ge : 40000 ≤ D := by
    have h1 : 60829 * 1 ≤ u * L := Int.mul_le_mul hu_ge (by omega) (by decide) (by omega)
    have h1' : 60829 ≤ u * L := by omega
    have h2 : 60829 * 1 ≤ (u * L) * L := Int.mul_le_mul h1' (by omega) (by decide) (by omega)
    rw [hD_eq]; omega
  have hDu : 10000 * D = u * C := by rw [hD_eq, hC_eq]; grind
  have h2dr2 : 2 * d * (r : Int) ^ 2 ≤ C := by
    rw [hd_eq, hC_eq]
    have h1 : 2 * u * (r : Int) ^ 2 ≤ 10000 * L := by
      have ha : 2 * u ≤ 20002 * (r : Int) := by omega
      have hb : 2 * u * (r : Int) ^ 2 ≤ 20002 * (r : Int) ^ 3 := by
        have := mulR ha (show (0 : Int) ≤ (r : Int) ^ 2 by omega); grind
      have hc : 20002 * (r : Int) ^ 3 ≤ 10000 * (r : Int) ^ 6 := by
        have := mulR (show (20002 : Int) ≤ 10000 * (r : Int) ^ 3 by omega)
          (show (0 : Int) ≤ (r : Int) ^ 3 by omega)
        grind
      rw [hL_eq]; omega
    have := mulR h1 (show 0 ≤ L by omega)
    grind
  have htail_norm : (r : Int) * (C + d * (r : Int) ^ 2) ^ 2 ≤ D ^ 2 := by
    rw [hC_eq, hd_eq, hD_eq]
    have hstep1 : 100000000 * (r : Int) + 2 * u ≤ u ^ 2 := by
      rw [hu_eq]; grind
    have hstep2 : 20000 * (r : Int) ^ 3 * L ≤ L * L := by
      have ha : 20000 * (r : Int) ^ 3 ≤ (r : Int) ^ 6 := by
        have := mulR (show (20000 : Int) ≤ (r : Int) ^ 3 by omega)
          (show (0 : Int) ≤ (r : Int) ^ 3 by omega)
        grind
      rw [← hL_eq] at ha
      have := mulR ha (show 0 ≤ L by omega)
      grind
    have hstep3 : (r : Int) ^ 5 * u ≤ L * L := by
      have ha : (r : Int) ^ 5 * u ≤ 10001 * L := by
        have := Int.mul_le_mul_of_nonneg_left hu_le (show (0 : Int) ≤ (r : Int) ^ 5 by omega)
        rw [hL_eq]; grind
      have hb : 10001 * L ≤ L * L := mulR (show (10001 : Int) ≤ L by omega) (by omega)
      omega
    have hstep4 : 20000 * (r : Int) ^ 3 * u * L + (r : Int) ^ 5 * u ^ 2 ≤ 2 * u * (L * L) := by
      have ha := Int.mul_le_mul_of_nonneg_left
        (show 20000 * (r : Int) ^ 3 * L + (r : Int) ^ 5 * u ≤ 2 * (L * L) by omega)
        (show 0 ≤ u by omega)
      grind
    have hstep5 : 100000000 * (r : Int) * (L * L) + 2 * u * (L * L) ≤ u ^ 2 * (L * L) := by
      have := mulR hstep1 (Int.mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ L by omega))
      grind
    have hstep6 : (r : Int) * (10000 * L + u * (r : Int) ^ 2) ^ 2 ≤ u ^ 2 * (L * L) := by
      have hexp : (r : Int) * (10000 * L + u * (r : Int) ^ 2) ^ 2 =
          100000000 * (r : Int) * (L * L) + 20000 * (r : Int) ^ 3 * u * L + (r : Int) ^ 5 * u ^ 2 := by
        grind
      omega
    have hstep7 := mulR hstep6 (Int.mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ L by omega))
    grind
  have hMrow : (D - 1) ^ 2 + (r : Int) * (2 * (r : Int) ^ 2) ^ 2 ≤ D ^ 2 := by
    have hr5_le_L : (r : Int) ^ 5 ≤ L := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (r : Int) by omega)
        (show (0 : Int) ≤ (r : Int) ^ 5 by omega)
      rw [hL_eq]; grind
    have h4r5 : 4 * (r : Int) ^ 5 + 1 ≤ 2 * D := by
      have h1 : 60829 * L ≤ D := by
        have ha : 60829 * L ≤ u * L := mulR hu_ge (by omega)
        have hb : (u * L) * 1 ≤ (u * L) * L :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by omega) (by omega))
        rw [hD_eq]; omega
      omega
    grind
  have h640 : 640000 * (r : Int) ^ 5 ≤ D := by
    have hr5_le : 640000 * (r : Int) ^ 5 ≤ L * L := by
      have ha : (r : Int) ^ 5 ≤ L := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (r : Int) by omega)
          (show (0 : Int) ≤ (r : Int) ^ 5 by omega)
        rw [hL_eq]; grind
      have hb : 640000 * (r : Int) ^ 5 ≤ 640000 * L := by omega
      have hc : 640000 * L ≤ L * L := mulR (show (640000 : Int) ≤ L by omega) (by omega)
      omega
    have hL2_le_D : L * L ≤ D := by
      have := mulR (show (1 : Int) ≤ u by omega) (Int.mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ L by omega))
      rw [hD_eq]; grind
    omega
  have hd2_ok : 8 * D + 640000 * (r : Int) ^ 5 ≤ d ^ 2 := by
    have h9D : 9 * D ≤ d ^ 2 := by
      have : 9 * D ≤ u * D := mulR (show 9 ≤ u by omega) (by omega)
      have heq : u * D = d ^ 2 := by rw [hD_eq, hd_eq]; grind
      omega
    omega
  have hC2_ok : 10000 * (8 * D + 640000 * (r : Int) ^ 5) ≤ C ^ 2 := by
    have hu_le_L2 : u ≤ L * L := by
      have ha : 10001 * (r : Int) ≤ L := by
        have := mulR (show (10001 : Int) ≤ (r : Int) ^ 5 by omega) (show (0 : Int) ≤ (r : Int) by omega)
        rw [hL_eq]; grind
      omega
    have h90kD : 90000 * D ≤ C ^ 2 := by
      have h1 : u * (L * L) ≤ (L * L) * (L * L) :=
        mulR hu_le_L2 (Int.mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ L by omega))
      have h2 : 90000 * D ≤ 90000 * ((L * L) * (L * L)) := by
        rw [hD_eq]; grind
      have h3 : 90000 * ((L * L) * (L * L)) ≤ 100000000 * ((L * L) * (L * L)) :=
        mulR (by decide) (Int.mul_nonneg
          (Int.mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ L by omega))
          (Int.mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ L by omega)))
      have h4 : C ^ 2 = 100000000 * ((L * L) * (L * L)) := by rw [hC_eq]; grind
      omega
    omega
  exact ⟨hw60827, hw_lo, hw_hi, hD_ge, hDu, h2dr2, htail_norm, hMrow, hd2_ok, hC2_ok⟩

private theorem S_single_nat {n j : Nat} (hj : j < n) (v : Nat) :
    S n (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ n ih =>
    rw [S]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
    | inl e =>
      have h0 : S n (fun i => if i = j then v else 0) = 0 := by
        have hle : S n (fun i => if i = j then v else 0) ≤ S n (fun _ => 0) :=
          mono _ _ fun i hi => by rw [e]; simp [Nat.ne_of_lt hi]
        rw [S_const, Nat.mul_zero] at hle
        exact Nat.eq_zero_of_le_zero hle
      rw [h0, e]
      simp
    | inr e =>
      simp [Nat.ne_of_gt e, ih e]

private theorem S_le_single_add_rest {n m : Nat} (hm : m < n) (v b : Nat) (f : Nat → Nat)
    (hdiag : f m = v) (hoff : ∀ j, j < n → j ≠ m → f j ≤ b) :
    S n f ≤ v + n * b := by
  have h1 : S n f ≤ S n (fun j => (if j = m then v else 0) + b) := by
    apply mono
    intro j hj
    by_cases hjm : j = m
    · subst hjm; simp [hdiag]
    · simp [hjm, hoff j hj hjm]
  rw [plus, S_single_nat hm, S_const] at h1
  exact h1

theorem tmMat_rows (r : Nat) (hr37 : 37 ≤ r) :
    Rows (2 * r + 3) r (DNat r) (tmMat r) := by
  have pb := tmParams_bounds r hr37
  have hDpos : 40000 ≤ (DNat r : Int) := pb.2.2.2.1
  have htail : (r : Int) * ((CNat r : Int) + (dNat r : Int) * (r : Int) ^ 2) ^ 2 ≤ (DNat r : Int) ^ 2 :=
    pb.2.2.2.2.2.2.1
  have hMrow : ((DNat r : Int) - 1) ^ 2 + (r : Int) * (2 * (r : Int) ^ 2) ^ 2 ≤ (DNat r : Int) ^ 2 :=
    pb.2.2.2.2.2.2.2.1
  intro i hi
  by_cases h1 : i < r
  · have heq : S r (sq (tmMat r i)) = S r (fun j => if j = i then DNat r * DNat r else 0) := by
      have hle1 : S r (sq (tmMat r i)) ≤ S r (fun j => if j = i then DNat r * DNat r else 0) :=
        mono _ _ fun j _ => by unfold sq tmMat; by_cases hji : j = i <;> simp [h1, hji]
      have hle2 : S r (fun j => if j = i then DNat r * DNat r else 0) ≤ S r (sq (tmMat r i)) :=
        mono _ _ fun j _ => by unfold sq tmMat; by_cases hji : j = i <;> simp [h1, hji]
      exact Nat.le_antisymm hle1 hle2
    rw [heq, S_single_nat h1]
    exact Nat.le_refl _
  · by_cases h2 : i < 2 * r
    · let m := i - r
      have hm : m < r := by omega
      have hle := S_le_single_add_rest hm ((DNat r - 1) * (DNat r - 1)) ((2 * (r * r)) * (2 * (r * r)))
        (sq (tmMat r i))
        (by unfold sq tmMat; simp [h1, h2, m])
        (fun j hj hjm => by
          unfold sq tmMat
          simp only [h1, h2, ↓reduceIte]
          change (if j = m then DNat r - 1 else 2 * ((if m ≤ j then j - m else m - j) ^ 2) - 2) *
                 (if j = m then DNat r - 1 else 2 * ((if m ≤ j then j - m else m - j) ^ 2) - 2) ≤ _
          simp only [hjm, ↓reduceIte]
          have hdist : (if m ≤ j then j - m else m - j) ≤ r := by
            by_cases hmj : m ≤ j <;> simp [hmj] <;> omega
          have hsq : (if m ≤ j then j - m else m - j) ^ 2 ≤ r * r := by
            have : (if m ≤ j then j - m else m - j) * (if m ≤ j then j - m else m - j) ≤ r * r :=
              Nat.mul_le_mul hdist hdist
            simpa [Nat.pow_two] using this
          have hval : 2 * ((if m ≤ j then j - m else m - j) ^ 2) - 2 ≤ 2 * (r * r) := by omega
          exact Nat.mul_le_mul hval hval)
      have hMnat : (DNat r - 1) * (DNat r - 1) + r * ((2 * (r * r)) * (2 * (r * r))) ≤ DNat r * DNat r := by
        have hI : (((DNat r - 1) * (DNat r - 1) + r * ((2 * (r * r)) * (2 * (r * r))) : Nat) : Int) ≤
            ((DNat r * DNat r : Nat) : Int) := by
          have hD1 : ((DNat r - 1 : Nat) : Int) = (DNat r : Int) - 1 := by omega
          simp only [Int.natCast_add, Int.natCast_mul, hD1]
          grind
        exact Int.ofNat_le.mp hI
      exact Nat.le_trans hle hMnat
    · have hbound (j : Nat) (hj : j < r) : tmMat r i j ≤ CNat r + dNat r * (r * r) := by
        unfold tmMat
        simp only [h1, h2, ↓reduceIte]
        by_cases h3 : i = 2 * r
        · simp only [h3, ↓reduceIte]
          have : j ≤ r * r := Nat.le_trans (Nat.le_of_lt hj) (Nat.le_mul_of_pos_left r (by omega))
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
        · by_cases h4 : i = 2 * r + 1
          · have h3' : ¬ (2 * r + 1 = 2 * r) := by omega
            simp only [h4, h3', ↓reduceIte]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_of_lt hj) (Nat.le_of_lt hj))) _
          · simp only [h3, h4, ↓reduceIte]
            exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
      have hle : S r (sq (tmMat r i)) ≤ r * ((CNat r + dNat r * (r * r)) * (CNat r + dNat r * (r * r))) := by
        rw [← S_const]
        exact mono _ _ fun j hj => Nat.mul_le_mul (hbound j hj) (hbound j hj)
      have hTnat : r * ((CNat r + dNat r * (r * r)) * (CNat r + dNat r * (r * r))) ≤ DNat r * DNat r := by
        have hI : ((r * ((CNat r + dNat r * (r * r)) * (CNat r + dNat r * (r * r))) : Nat) : Int) ≤
            ((DNat r * DNat r : Nat) : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul]
          grind
        exact Int.ofNat_le.mp hI
      exact Nat.le_trans hle hTnat

private theorem tmMat_energy_eq (r : Nat) (hr37 : 37 ≤ r) (x : Nat → Int) (t : Int) :
    let S0 := sm r x
    let T0 := sm r (fun j => (j : Int) * x j)
    let U0 := sm r (fun j => (j : Int) ^ 2 * x j)
    sm (2 * r + 3) (fun i => (sm r (fun j => (tmMat r i j : Int) * x j) - t) ^ 2) =
      sm r (fun i => pair (DNat r : Int) t (i : Int) (x i) S0 T0 U0) +
      tail3 (CNat r : Int) (dNat r : Int) t S0 T0 U0 := by
  intro S0 T0 U0
  have pb := tmParams_bounds r hr37
  have hDpos : 40000 ≤ (DNat r : Int) := pb.2.2.2.1
  have h2dr2 : 2 * (dNat r : Int) * (r : Int) ^ 2 ≤ (CNat r : Int) := pb.2.2.2.2.2.1
  have hsplit : sm (2 * r + 3) (fun i => (sm r (fun j => (tmMat r i j : Int) * x j) - t) ^ 2) =
      sm r (fun i => (sm r (fun j => (tmMat r i j : Int) * x j) - t) ^ 2) +
      sm r (fun m => (sm r (fun j => (tmMat r (r + m) j : Int) * x j) - t) ^ 2) +
      ((sm r (fun j => (tmMat r (2 * r) j : Int) * x j) - t) ^ 2 +
       (sm r (fun j => (tmMat r (2 * r + 1) j : Int) * x j) - t) ^ 2 +
       (sm r (fun j => (tmMat r (2 * r + 2) j : Int) * x j) - t) ^ 2) := by
    have h2r : 2 * r = r + r := Nat.two_mul r
    simp only [sm]
    rw [h2r, sm_append r r]
    grind
  rw [hsplit]
  have hrow1 (m : Nat) (hm : m < r) :
      sm r (fun j => (tmMat r m j : Int) * x j) = (DNat r : Int) * x m := by
    have : sm r (fun j => (tmMat r m j : Int) * x j) =
        sm r (fun j => if j = m then (DNat r : Int) * x m else 0) :=
      sm_congr _ _ fun j _ => by
        unfold tmMat
        by_cases hjm : j = m
        · subst hjm; simp [hm]
        · simp [hm, hjm]
    rw [this, sm_single hm]
  have hrow2 (m : Nat) (hm : m < r) :
      sm r (fun j => (tmMat r (r + m) j : Int) * x j) =
        (DNat r : Int) * x m + bTerm (m : Int) (x m) S0 T0 U0 := by
    have hentry (j : Nat) :
        (tmMat r (r + m) j : Int) =
          (if j = m then (DNat r : Int) + 1 else 0) +
          (2 * (m : Int) ^ 2 - 2) - 4 * (m : Int) * (j : Int) + 2 * (j : Int) ^ 2 := by
      unfold tmMat
      have hnotlt : ¬ (r + m < r) := by omega
      have hlt2 : r + m < 2 * r := by omega
      have hsub : r + m - r = m := by omega
      simp only [hnotlt, hlt2, hsub, ↓reduceIte]
      by_cases hjm : j = m
      · subst hjm
        have hD1 : ((DNat r - 1 : Nat) : Int) = (DNat r : Int) - 1 := by omega
        simp only [↓reduceIte, hD1]; grind
      · simp only [hjm, ↓reduceIte]
        have hdist_ge : 1 ≤ (if m ≤ j then j - m else m - j) := by
          by_cases hmj : m ≤ j <;> simp [hmj] <;> omega
        have hsq_ge : 1 ≤ (if m ≤ j then j - m else m - j) ^ 2 := by
          have := Nat.mul_le_mul hdist_ge hdist_ge; simpa [Nat.pow_two] using this
        have hcast : ((2 * ((if m ≤ j then j - m else m - j) ^ 2) - 2 : Nat) : Int) =
            2 * ((if m ≤ j then j - m else m - j : Nat) : Int) ^ 2 - 2 := by
          have h2le : 2 ≤ 2 * ((if m ≤ j then j - m else m - j) ^ 2) := by omega
          have := Int.ofNat_sub h2le
          simp only [Int.natCast_mul, Int.natCast_pow] at this
          exact this
        have hdiff : ((if m ≤ j then j - m else m - j : Nat) : Int) ^ 2 = ((m : Int) - (j : Int)) ^ 2 := by
          by_cases hmj : m ≤ j
          · simp only [hmj, ↓reduceIte]
            have : ((j - m : Nat) : Int) = (j : Int) - (m : Int) := by omega
            rw [this]; grind
          · simp only [hmj, ↓reduceIte]
            have : ((m - j : Nat) : Int) = (m : Int) - (j : Int) := by omega
            rw [this]
        rw [hcast, hdiff]; grind
    have hlin : sm r (fun j => (tmMat r (r + m) j : Int) * x j) =
        sm r (fun j => (if j = m then ((DNat r : Int) + 1) * x m else 0) +
          ((2 * (m : Int) ^ 2 - 2) * x j +
           ((-4 * (m : Int)) * ((j : Int) * x j) + 2 * ((j : Int) ^ 2 * x j)))) :=
      sm_congr _ _ fun j _ => by
        rw [hentry j]
        by_cases hjm : j = m
        · subst hjm; simp; grind
        · simp [hjm]; grind
    rw [hlin, sm_add, sm_add, sm_add, sm_single hm, sm_mul_left, sm_mul_left, sm_mul_left]
    unfold bTerm S0 T0 U0
    grind
  have hbulk_eq :
      sm r (fun i => (sm r (fun j => (tmMat r i j : Int) * x j) - t) ^ 2) +
      sm r (fun m => (sm r (fun j => (tmMat r (r + m) j : Int) * x j) - t) ^ 2) =
      sm r (fun i => pair (DNat r : Int) t (i : Int) (x i) S0 T0 U0) := by
    rw [← sm_add]
    exact sm_congr _ _ fun m hm => by rw [hrow1 m hm, hrow2 m hm]; rfl
  have ht1 : sm r (fun j => (tmMat r (2 * r) j : Int) * x j) = (CNat r : Int) * S0 + (dNat r : Int) * T0 := by
    have : sm r (fun j => (tmMat r (2 * r) j : Int) * x j) =
        sm r (fun j => (CNat r : Int) * x j + (dNat r : Int) * ((j : Int) * x j)) :=
      sm_congr _ _ fun j _ => by
        unfold tmMat
        have h1 : ¬ (2 * r < r) := by omega
        have h2 : ¬ (2 * r < 2 * r) := by omega
        simp only [h1, h2, ↓reduceIte, Int.natCast_add, Int.natCast_mul]
        grind
    rw [this, sm_add, sm_mul_left, sm_mul_left]
  have ht2 : sm r (fun j => (tmMat r (2 * r + 1) j : Int) * x j) = (CNat r : Int) * S0 + (dNat r : Int) * U0 := by
    have : sm r (fun j => (tmMat r (2 * r + 1) j : Int) * x j) =
        sm r (fun j => (CNat r : Int) * x j + (dNat r : Int) * ((j : Int) ^ 2 * x j)) :=
      sm_congr _ _ fun j _ => by
        unfold tmMat
        have h1 : ¬ (2 * r + 1 < r) := by omega
        have h2 : ¬ (2 * r + 1 < 2 * r) := by omega
        have h3 : ¬ (2 * r + 1 = 2 * r) := by omega
        simp only [h1, h2, h3, ↓reduceIte, Int.natCast_add, Int.natCast_mul]
        grind
    rw [this, sm_add, sm_mul_left, sm_mul_left]
  have ht3 : sm r (fun j => (tmMat r (2 * r + 2) j : Int) * x j) = (CNat r : Int) * S0 - (dNat r : Int) * (T0 + U0) := by
    have : sm r (fun j => (tmMat r (2 * r + 2) j : Int) * x j) =
        sm r (fun j => (CNat r : Int) * x j - (dNat r : Int) * ((j : Int) * x j + (j : Int) ^ 2 * x j)) :=
      sm_congr _ _ fun j hj => by
        unfold tmMat
        have h1 : ¬ (2 * r + 2 < r) := by omega
        have h2 : ¬ (2 * r + 2 < 2 * r) := by omega
        have h3 : ¬ (2 * r + 2 = 2 * r) := by omega
        have h4 : ¬ (2 * r + 2 = 2 * r + 1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
        have hle_sub : dNat r * (j * (j + 1)) ≤ CNat r := by
          have hj1 : j * (j + 1) ≤ 2 * (r * r) := by
            have : j * (j + 1) ≤ r * r := Nat.mul_le_mul (Nat.le_of_lt hj) hj
            omega
          have hI : ((dNat r * (j * (j + 1)) : Nat) : Int) ≤ (CNat r : Int) := by
            have h1' : ((j * (j + 1) : Nat) : Int) ≤ 2 * (r : Int) ^ 2 := by
              have := Int.ofNat_le.mpr hj1
              simp only [Int.natCast_mul] at this
              grind
            have h2' := Int.mul_le_mul_of_nonneg_left h1' (show (0 : Int) ≤ (dNat r : Int) by omega)
            simp only [Int.natCast_mul]
            grind
          exact Int.ofNat_le.mp hI
        have hcast : ((CNat r - dNat r * (j * (j + 1)) : Nat) : Int) =
            (CNat r : Int) - (dNat r : Int) * ((j : Int) * ((j : Int) + 1)) := by
          have := Int.ofNat_sub hle_sub
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at this
          exact this
        rw [hcast]; grind
    rw [this, sm_sub, sm_mul_left, sm_mul_left, sm_add]
  rw [hbulk_eq, ht1, ht2, ht3]
  rfl

theorem strike37 (r : Nat) (hr37 : 37 ≤ r) :
    0 < DNat r ∧ Rows (2 * r + 3) r (DNat r) (tmMat r) ∧
    ∀ (x : Nat → Int) (t : Int),
      10 * (2 * (DNat r : Int) ^ 2 + (DNat r : Int)) * sm r (fun j => x j ^ 2) + t ^ 2 ≤
        10 * sm (2 * r + 3) (fun i => (sm r (fun j => (tmMat r i j : Int) * x j) - t) ^ 2) := by
  have pb := tmParams_bounds r hr37
  have ⟨hw60827, hw_lo, _, hD40, hDu, _, _, _, hd2_ok, hC2_ok⟩ := pb
  refine ⟨by omega, tmMat_rows r hr37, ?_⟩
  intro x t
  rw [tmMat_energy_eq r hr37 x t]
  let Q := sm r (fun j => x j ^ 2)
  let S0 := sm r x
  let T0 := sm r (fun j => (j : Int) * x j)
  let U0 := sm r (fun j => (j : Int) ^ 2 * x j)
  have hbulk := bulk10000 r x (DNat r : Int) t S0 T0 U0 (r : Int) (Int.le_refl _) (by omega)
  have hquad37 : 10 * (2 * (uNat r : Int) + 30000) ^ 2 ≤ 29999 * (199990 * (r : Int) + 290000) := by
    let w : Int := ((100000000 * r).sqrt : Int)
    have hu_eq : (uNat r : Int) = w + 2 := by unfold uNat w; simp
    have hstep1 : 100000000 * (10 * (2 * w + 30004) ^ 2) ≤
        29999 * (199990 * w ^ 2 + 290000 * 100000000) := by
      have hsq := Int.sq_nonneg (w - 60827)
      have hlin : 0 ≤ w - 60827 := by omega
      grind
    have hstep2 : 199990 * w ^ 2 ≤ 199990 * (100000000 * (r : Int)) :=
      Int.mul_le_mul_of_nonneg_left hw_lo (by decide)
    have hstep3 : 100000000 * (10 * (2 * w + 30004) ^ 2) ≤
        100000000 * (29999 * (199990 * (r : Int) + 290000)) := by
      grind
    rw [hu_eq]
    have : 10 * (2 * (w + 2) + 30000) ^ 2 = 10 * (2 * w + 30004) ^ 2 := by grind
    omega
  have hr5 : 640000 * (r : Int) * (r : Int) ^ 4 = 640000 * (r : Int) ^ 5 := by grind
  have hC2' : 10000 * (8 * (DNat r : Int) + 640000 * (r : Int) * (r : Int) ^ 4) ≤ (CNat r : Int) ^ 2 := by
    rw [hr5]; exact hC2_ok
  have hd2' : 8 * (DNat r : Int) + 640000 * (r : Int) * (r : Int) ^ 4 ≤ (dNat r : Int) ^ 2 := by
    rw [hr5]; exact hd2_ok
  exact finish37 (r : Int) (uNat r : Int) (r : Int) (CNat r : Int) (dNat r : Int) (DNat r : Int)
    Q S0 T0 U0 t _ hD40 hDu (sm_sq_nonneg r x) hC2' hd2' hquad37 hbulk

theorem strike42 (r : Nat) (hr42 : 42 ≤ r) :
    0 < DNat r ∧ Rows (2 * r + 3) r (DNat r) (tmMat r) ∧
    ∀ (x : Nat → Int) (t : Int),
      (2 * (DNat r : Int) ^ 2 + (DNat r : Int)) * sm r (fun j => x j ^ 2) + 2 * t ^ 2 ≤
        sm (2 * r + 3) (fun i => (sm r (fun j => (tmMat r i j : Int) * x j) - t) ^ 2) := by
  have hr37 : 37 ≤ r := by omega
  have pb := tmParams_bounds r hr37
  have ⟨_, hw_lo, hw_hi, hD40, hDu, _, _, _, hd2_ok, hC2_ok⟩ := pb
  refine ⟨by omega, tmMat_rows r hr37, ?_⟩
  intro x t
  rw [tmMat_energy_eq r hr37 x t]
  let Q := sm r (fun j => x j ^ 2)
  let S0 := sm r x
  let T0 := sm r (fun j => (j : Int) * x j)
  let U0 := sm r (fun j => (j : Int) ^ 2 * x j)
  have hbulk := bulk10000 r x (DNat r : Int) t S0 T0 U0 (r : Int) (Int.le_refl _) (by omega)
  have hw64807 : 64807 ≤ ((100000000 * r).sqrt : Int) := by
    by_cases hlt : ((100000000 * r).sqrt : Int) < 64807
    · have h1 : ((100000000 * r).sqrt : Int) + 1 ≤ 64807 := by omega
      have h2 : (((100000000 * r).sqrt : Int) + 1) ^ 2 ≤ 64807 ^ 2 := sqUp (by omega) h1
      omega
    · omega
  have hquad42 : (2 * (uNat r : Int) + 30000) ^ 2 ≤ 29999 * (19999 * (r : Int) + 10000) := by
    let w : Int := ((100000000 * r).sqrt : Int)
    have hu_eq : (uNat r : Int) = w + 2 := by unfold uNat w; simp
    have hstep1 : 100000000 * (2 * w + 30004) ^ 2 ≤
        29999 * (19999 * w ^ 2 + 10000 * 100000000) := by
      have hsq := Int.sq_nonneg (w - 64807)
      have hlin : 0 ≤ w - 64807 := by omega
      grind
    have hstep2 : 19999 * w ^ 2 ≤ 19999 * (100000000 * (r : Int)) :=
      Int.mul_le_mul_of_nonneg_left hw_lo (by decide)
    have hstep3 : 100000000 * (2 * w + 30004) ^ 2 ≤
        100000000 * (29999 * (19999 * (r : Int) + 10000)) := by
      grind
    rw [hu_eq]
    have : (2 * (w + 2) + 30000) ^ 2 = (2 * w + 30004) ^ 2 := by grind
    omega
  have hr5 : 640000 * (r : Int) * (r : Int) ^ 4 = 640000 * (r : Int) ^ 5 := by grind
  have hC2' : 10000 * (8 * (DNat r : Int) + 640000 * (r : Int) * (r : Int) ^ 4) ≤ (CNat r : Int) ^ 2 := by
    rw [hr5]; exact hC2_ok
  have hd2' : 8 * (DNat r : Int) + 640000 * (r : Int) * (r : Int) ^ 4 ≤ (dNat r : Int) ^ 2 := by
    rw [hr5]; exact hd2_ok
  exact finish42 (r : Int) (uNat r : Int) (r : Int) (CNat r : Int) (dNat r : Int) (DNat r : Int)
    Q S0 T0 U0 t _ hD40 hDu (sm_sq_nonneg r x) hC2' hd2' hquad42 hbulk

theorem tmMat_coercive_37 (r : Nat) (hr37 : 37 ≤ r) :
    Coercive (2 * r + 3) r (DNat r) (tmMat r) := by
  have ⟨hDpos, _, hE⟩ := strike37 r hr37
  intro x t hne
  have hle := hE x t
  have hQ0 := sm_sq_nonneg r x
  have ht0 := Int.sq_nonneg t
  have hdist : 10 * (2 * (DNat r : Int) ^ 2 + (DNat r : Int)) * sm r (fun j => x j ^ 2) =
      10 * (2 * (DNat r : Int) ^ 2 * sm r (fun j => x j ^ 2)) +
      10 * ((DNat r : Int) * sm r (fun j => x j ^ 2)) := by grind
  rw [hdist] at hle
  cases hne with
  | inl hQne =>
    have hQpos : 0 < sm r (fun j => x j ^ 2) := by omega
    have hDQ : 0 < (DNat r : Int) * sm r (fun j => x j ^ 2) := Int.mul_pos (by omega) hQpos
    omega
  | inr htne =>
    have htpos : 0 < t ^ 2 := by
      cases Int.lt_or_gt_of_ne htne with
      | inl hn =>
        have : 0 < (-t) * (-t) := Int.mul_pos (by omega) (by omega)
        grind
      | inr hp =>
        have : 0 < t * t := Int.mul_pos hp hp
        grind
    have hDQ : 0 ≤ (DNat r : Int) * sm r (fun j => x j ^ 2) := Int.mul_nonneg (by omega) hQ0
    omega

theorem tmMat_coerciveCone_42 (r : Nat) (hr42 : 42 ≤ r) :
    CoerciveCone (2 * r + 3) r (DNat r) (tmMat r) := by
  have ⟨hDpos, _, hE⟩ := strike42 r hr42
  intro x t hne
  have hle := hE x t
  have hQ0 := sm_sq_nonneg r x
  have hdist : (2 * (DNat r : Int) ^ 2 + (DNat r : Int)) * sm r (fun j => x j ^ 2) =
      2 * (DNat r : Int) ^ 2 * sm r (fun j => x j ^ 2) +
      (DNat r : Int) * sm r (fun j => x j ^ 2) := by grind
  rw [hdist] at hle
  cases hne with
  | inl hQne =>
    have hQpos : 0 < sm r (fun j => x j ^ 2) := by omega
    have hDQ : 0 < (DNat r : Int) * sm r (fun j => x j ^ 2) := Int.mul_pos (by omega) hQpos
    omega
  | inr htne =>
    by_cases hQ0eq : sm r (fun j => x j ^ 2) = 0
    · have hx0 : ∀ j, j < r → x j = 0 := sm_sq_zero_imp hQ0eq
      have hrow0 (i : Nat) : sm r (fun j => (tmMat r i j : Int) * x j) = 0 := by
        rw [sm_congr _ (fun _ => (0 : Int)) (fun j hj => by rw [hx0 j hj, Int.mul_zero]), sm_const, Int.mul_zero]
      have hsum : sm (2 * r + 3) (fun i => (sm r (fun j => (tmMat r i j : Int) * x j) - t) ^ 2) =
          ((2 * r + 3 : Nat) : Int) * t ^ 2 := by
        rw [sm_congr _ (fun _ => t ^ 2) (fun i _ => by rw [hrow0 i]; grind), sm_const]
      have htpos : 0 < t ^ 2 := by
        cases Int.lt_or_gt_of_ne htne with
        | inl hn =>
          have : 0 < (-t) * (-t) := Int.mul_pos (by omega) (by omega); grind
        | inr hp =>
          have : 0 < t * t := Int.mul_pos hp hp; grind
      rw [hQ0eq, hsum]
      have : 2 * t ^ 2 < ((2 * r + 3 : Nat) : Int) * t ^ 2 :=
        Int.mul_lt_mul_of_pos_right (by omega) htpos
      omega
    · have hQpos : 0 < sm r (fun j => x j ^ 2) := by omega
      have hDQ : 0 < (DNat r : Int) * sm r (fun j => x j ^ 2) := Int.mul_pos (by omega) hQpos
      omega

/-! ## Section 4: Master Universal Obstructions and Exact Sharp Dichotomies -/

theorem universal_obstruction (n r : Nat) (hr : 0 < r) (h : ExistsValid n r) :
    9 ≤ n ∧ 2 * r + 3 ≤ n ∧ 64 * r < n * n ∧ (2 ≤ r → 2 * r * r < (r - 1) * n) := by
  obtain ⟨D, A, hD, hRows, hCoerc⟩ := h
  have hTests := tests_of_coercive hD hCoerc
  have ⟨h9, h2r3⟩ := lower hr hRows hTests
  have ⟨hCoord, hOnes⟩ := scores_of_coercive hr hCoerc
  have hSqrt := master_sqrt hr hRows hCoord hOnes
  refine ⟨h9, h2r3, hSqrt, ?_⟩
  intro hr2
  match r with
  | 0 => omega
  | 1 => omega
  | m + 2 =>
    have hsh := sharp m hRows (hTests (m + 2))
    simpa [Nat.mul_assoc] using hsh

theorem exact_threshold_37 (r : Nat) (hr : 0 < r) :
    ExistsValid (2 * r + 3) r ↔ 37 ≤ r := by
  constructor
  · intro h
    cases Nat.lt_or_ge r 37 with
    | inr h37 => exact h37
    | inl hlt =>
      have hr36 : r ≤ 36 := by omega
      obtain ⟨D, A, _, hRows, hCoerc⟩ := h
      have ⟨hCoord, hOnes⟩ := scores_of_coercive hr hCoerc
      have h2r4 := no_2r3_below_37 hr hr36 hRows hCoord hOnes
      omega
  · intro hr37
    have ⟨hDpos, hRows, _⟩ := strike37 r hr37
    exact ⟨DNat r, tmMat r, hDpos, hRows, tmMat_coercive_37 r hr37⟩

theorem universal_cone_obstruction (n r : Nat) (hr : 0 < r) (h : ExistsValidCone n r) :
    11 ≤ n ∧ 2 * r + 3 ≤ n ∧ 64 * r < (n - 2) * (n - 2) ∧
      (2 ≤ r → 2 * (r * r + 1) < (r - 1) * n) := by
  obtain ⟨D, A, hD, hRows, hCoerc⟩ := h
  have hTests := testsCone_of_coerciveCone hD hCoerc
  have ⟨h11, h2r3⟩ := cone_lower hr hRows hTests
  have ⟨hCoord, hOnes⟩ := scores_of_coerciveCone hr hCoerc
  have hSqrt := master_sqrt hr hRows hCoord hOnes
  refine ⟨h11, h2r3, hSqrt, ?_⟩
  intro hr2
  match r with
  | 0 => omega
  | 1 => omega
  | m + 2 =>
    have hsh := cone_sharp m hRows (hTests (m + 2))
    simpa [Nat.mul_assoc] using hsh

theorem exact_threshold_cone_42 (r : Nat) (hr : 0 < r) :
    ExistsValidCone (2 * r + 3) r ↔ 42 ≤ r := by
  constructor
  · intro h
    cases Nat.lt_or_ge r 42 with
    | inr h42 => exact h42
    | inl hlt =>
      have hr41 : r ≤ 41 := by omega
      obtain ⟨D, A, _, hRows, hCoerc⟩ := h
      have ⟨hCoord, hOnes⟩ := scores_of_coerciveCone hr hCoerc
      have h2r4 := no_cone_2r3_below_42 hr hr41 hRows hCoord hOnes
      omega
  · intro hr42
    have ⟨hDpos, hRows, _⟩ := strike42 r hr42
    exact ⟨DNat r, tmMat r, hDpos, hRows, tmMat_coerciveCone_42 r hr42⟩

end Book

-- Zero-axiom audit for all universal & phase-transition obstructions
#print axioms Book.budget
#print axioms Book.scale
#print axioms Book.sharp
#print axioms Book.lower
#print axioms Book.cone_sharp
#print axioms Book.cone_lower
#print axioms Book.master_ineq
#print axioms Book.master_sqrt_step
#print axioms Book.master_b3
#print axioms Book.master_sqrt
#print axioms Book.no_2r3_below_37
#print axioms Book.no_cone_2r3_below_42

-- Standard-axiom audit for three-moment constructions & master dichotomies
#print axioms Book.strike37
#print axioms Book.strike42
#print axioms Book.universal_obstruction
#print axioms Book.exact_threshold_37
#print axioms Book.universal_cone_obstruction
#print axioms Book.exact_threshold_cone_42
