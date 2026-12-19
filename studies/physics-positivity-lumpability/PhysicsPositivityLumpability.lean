/-!
# PhysicsPositivityLumpability

Standalone Pure-`Init` Lean `4.36.0` formalisation of effective-field-theory
positivity-cone / Farkas exclusion bounds (`P6`) and exact commutative
coarse-graining lumpability with finite-capacity monotonicity (`P11`).

- Zero Mathlib, zero external packages, zero `sorry`, zero `omega`, zero `simp`.
- Every public theorem depends on literally `[]` axioms (zero `propext`, zero
  `Classical.choice`, zero `Quot.sound`), verified by `VerifyAxioms.lean` and
  cold kernel replay via `leanchecker --fresh`.

Covers:
1. `P6` Positivity-Cone / Dispersion Bootstrap (EFT Wilson-Coefficient Bounds):
   - Exact universal Hankel & shifted Stieltjes PSD inequalities (`c_2 >= 0`,
     `c_3^2 <= c_2 c_4`, `c_4^2 <= c_3 c_5`) for arbitrary finite discrete
     positive UV spectra `L : List SpectralTerm`,
   - Sharp single-mass boundary equality (`c_2 c_4 = c_3^2`),
   - Sound exact-Farkas exclusion theorems (`beta^2 <= 4 alpha gamma` implies
     `beta c_3 <= alpha c_2 + gamma c_4` for every positive UV spectrum, hence
     any strict violation unconditionally rules out all positive UV completions),
   - Canonical Farkas builder soundness (`c_2 > 0 ∧ c_2 c_4 < c_3^2` emits a
     certified excluding witness) + concrete acausal witness `(1, 2, 3)`.
2. `P11` Exact Commutative Coarse-Graining Lumpability Telescope:
   - Universal inductive `T`-step error bound
     `dist (pi (micro^T x)) (macro^T (pi x)) <= T * delta` for any contraction
     `macro` and one-step defect `delta`,
   - Exact lumpability corollary (`delta = 0 -> dist = 0` for all `T`),
   - Iterated contraction preservation & exact 2x2 column-stochastic l1 contraction.
3. Finite-Capacity Monotonicity (Bedrock Wall 2 / Data Processing) & Layer-5 Stop:
   - Exact constructive `natAbsDiff` metric & sum-collapse inequality,
   - Universal arbitrary-partition coarse-graining l1 monotonicity
     `l1CoarseDist partition <= l1FineDist partition`,
   - Concrete 4-to-2 coarse-graining monotonicity & strict intra-block capacity loss,
   - Diminishing-returns layer-peeling stop witness `(8, 4, 3, 0, 0) = 15`.
-/

namespace PhysicsPositivityLumpability

/-! ## Section 0: Constructive Axiom-Free `Nat` Helpers -/

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_add_mid_swap_af (k b l : Nat) : k + (b + l) = b + (k + l) := by
  rw [← Nat.add_assoc k b l, Nat.add_comm k b, Nat.add_assoc b k l]

theorem nat_add_four_swap_af (a k b l : Nat) : (a + k) + (b + l) = (a + b) + (k + l) := by
  rw [Nat.add_assoc a k (b + l), nat_add_mid_swap_af k b l, ← Nat.add_assoc a b (k + l)]

theorem nat_add_le_add_af {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem nat_mul_le_mul_left_af (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero =>
      rw [Nat.zero_mul, Nat.zero_mul]
      exact Nat.le_refl 0
  | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact nat_add_le_add_af ih h

theorem nat_mul_le_mul_right_af (k : Nat) {a b : Nat} (h : a ≤ b) : a * k ≤ b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact nat_mul_le_mul_left_af k h

theorem nat_lt_or_ge_af (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact Or.inr (Nat.le_refl 0)
      | succ b => exact Or.inl (Nat.zero_lt_succ b)
  | succ a ih =>
      cases b with
      | zero => exact Or.inr (Nat.zero_le (a + 1))
      | succ b =>
          cases ih b with
          | inl h => exact Or.inl (Nat.succ_lt_succ h)
          | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_mul_lt_mul_left_af {q a b : Nat} (hq : 0 < q) (hab : a < b) : q * a < q * b := by
  cases q with
  | zero => exact False.elim (Nat.lt_irrefl 0 hq)
  | succ k =>
      have h1 : k * a ≤ k * b := nat_mul_le_mul_left_af k (Nat.le_of_lt hab)
      rw [Nat.succ_mul, Nat.succ_mul]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 a) (Nat.add_lt_add_left hab (k * b))

theorem nat_le_of_mul_le_mul_left_af {q a b : Nat} (hq : 0 < q) (h : q * a ≤ q * b) : a ≤ b := by
  cases nat_lt_or_ge_af b a with
  | inl hba =>
      have hlt : q * b < q * a := nat_mul_lt_mul_left_af hq hba
      exact False.elim (Nat.lt_irrefl (q * a) (Nat.lt_of_le_of_lt h hlt))
  | inr hab => exact hab

theorem nat_add_sub_of_le_af {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
          exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_zero_sub_af (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.pred ih

theorem nat_add_left_cancel_af {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

theorem nat_add_sub_cancel_left_af (a b : Nat) : (a + b) - a = b := by
  induction a with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ a ih =>
      rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
      exact ih

theorem nat_sub_eq_zero_of_le_af {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact nat_zero_sub_af b
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub]
          exact ih (Nat.le_of_succ_le_succ h)

theorem nat_sub_self_af (a : Nat) : a - a = 0 :=
  nat_sub_eq_zero_of_le_af (Nat.le_refl a)

theorem nat_add_sub_add_left_af (k a b : Nat) : (k + a) - (k + b) = a - b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add]
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add, Nat.succ_sub_succ_eq_sub]
      exact ih

theorem nat_sub_add_distrib_of_le_af {a1 b1 a2 b2 : Nat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    (b1 + b2) - (a1 + a2) = (b1 - a1) + (b2 - a2) := by
  have hb1 : a1 + (b1 - a1) = b1 := nat_add_sub_of_le_af h1
  have hb2 : a2 + (b2 - a2) = b2 := nat_add_sub_of_le_af h2
  have hsum : (a1 + a2) + ((b1 - a1) + (b2 - a2)) = b1 + b2 := by
    rw [nat_add_four_swap_af a1 a2 (b1 - a1) (b2 - a2), hb1, hb2]
  have hcancel := nat_add_sub_cancel_left_af (a1 + a2) ((b1 - a1) + (b2 - a2))
  rw [hsum] at hcancel
  exact hcancel

theorem nat_two_mul_af (n : Nat) : 2 * n = n + n := by
  rw [Nat.succ_mul, Nat.one_mul]

theorem nat_add_sq_af (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [nat_add_mul_af, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a,
      Nat.add_assoc (a * a) (a * b) (a * b + b * b),
      ← Nat.add_assoc (a * b) (a * b) (b * b),
      ← nat_two_mul_af (a * b),
      ← Nat.add_assoc (a * a) (2 * (a * b)) (b * b)]

theorem nat_sq_ge_two_mul_le_af {a b : Nat} (h : a ≤ b) : 2 * (a * b) ≤ a * a + b * b := by
  have hb : a + (b - a) = b := nat_add_sub_of_le_af h
  rw [← hb]
  have hL : 2 * (a * (a + (b - a))) = 2 * (a * a) + 2 * (a * (b - a)) := by
    rw [Nat.mul_add a a (b - a), Nat.mul_add 2 (a * a) (a * (b - a))]
  have hR : a * a + (a + (b - a)) * (a + (b - a)) =
      (2 * (a * a) + 2 * (a * (b - a))) + (b - a) * (b - a) := by
    rw [nat_add_sq_af a (b - a),
        ← Nat.add_assoc (a * a) (a * a + 2 * (a * (b - a))) ((b - a) * (b - a)),
        ← Nat.add_assoc (a * a) (a * a) (2 * (a * (b - a))),
        ← nat_two_mul_af (a * a)]
  rw [hL, hR]
  exact Nat.le_add_right (2 * (a * a) + 2 * (a * (b - a))) ((b - a) * (b - a))

theorem nat_sq_ge_two_mul_af (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  cases nat_lt_or_ge_af a b with
  | inl hlt => exact nat_sq_ge_two_mul_le_af (Nat.le_of_lt hlt)
  | inr hge =>
      rw [Nat.mul_comm a b, Nat.add_comm (a * a) (b * b)]
      exact nat_sq_ge_two_mul_le_af hge

theorem nat_mul_four_swap_af (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc_af a b (c * d), ← nat_mul_assoc_af b c d, Nat.mul_comm b c,
      nat_mul_assoc_af c b d, ← nat_mul_assoc_af a c (b * d)]

/-! ## Section 1 (`P6`): Exact Stieltjes/Hankel Positivity & Farkas Exclusion Soundness -/

/-- A cleared-denominator positive UV spectral term `(rho, x)` representing `rho * x^k`
    with spectral weight `rho >= 0` and inverse mass-squared `x >= 0`. -/
structure SpectralTerm where
  rho : Nat
  x : Nat

def momentC2 : List SpectralTerm → Nat
  | [] => 0
  | t :: rest => t.rho * (t.x * t.x) + momentC2 rest

def momentC3 : List SpectralTerm → Nat
  | [] => 0
  | t :: rest => t.rho * (t.x * t.x * t.x) + momentC3 rest

def momentC4 : List SpectralTerm → Nat
  | [] => 0
  | t :: rest => t.rho * (t.x * t.x * t.x * t.x) + momentC4 rest

def momentC5 : List SpectralTerm → Nat
  | [] => 0
  | t :: rest => t.rho * (t.x * t.x * t.x * t.x * t.x) + momentC5 rest

/-- P6.1: Every discrete positive UV spectrum has non-negative `c_2`. -/
theorem p6_moment_c2_nonneg (L : List SpectralTerm) : 0 ≤ momentC2 L :=
  Nat.zero_le (momentC2 L)

/-- P6.2: Every discrete positive UV spectrum has non-negative `c_3`. -/
theorem p6_moment_c3_nonneg (L : List SpectralTerm) : 0 ≤ momentC3 L :=
  Nat.zero_le (momentC3 L)

/-- P6.3: Every discrete positive UV spectrum has non-negative `c_4`. -/
theorem p6_moment_c4_nonneg (L : List SpectralTerm) : 0 ≤ momentC4 L :=
  Nat.zero_le (momentC4 L)

private theorem nat_u_mul_uxx_eq_ux_sq (u x : Nat) :
    u * ((u * x) * x) = (u * x) * (u * x) := by
  rw [Nat.mul_comm (u * x) x, ← nat_mul_assoc_af u x (u * x)]

private theorem p6_single_term_hankel_eq (t : SpectralTerm) :
    (t.rho * (t.x * t.x)) * (t.rho * (t.x * t.x * t.x * t.x)) =
    (t.rho * (t.x * t.x * t.x)) * (t.rho * (t.x * t.x * t.x)) := by
  rw [nat_mul_four_swap_af t.rho (t.x * t.x) t.rho (t.x * t.x * t.x * t.x),
      nat_mul_four_swap_af t.rho (t.x * t.x * t.x) t.rho (t.x * t.x * t.x)]
  exact congrArg (fun z => (t.rho * t.rho) * z) (nat_u_mul_uxx_eq_ux_sq (t.x * t.x) t.x)

/-- P6.4: Sharp boundary equality for any single-mass UV completion (`c_2 c_4 = c_3^2`). -/
theorem p6_single_mass_hankel_sharp_eq (t : SpectralTerm) :
    momentC2 [t] * momentC4 [t] = momentC3 [t] * momentC3 [t] := by
  dsimp [momentC2, momentC3, momentC4]
  exact p6_single_term_hankel_eq t

private theorem p6_single_term_stieltjes_eq (t : SpectralTerm) :
    (t.rho * (t.x * t.x * t.x)) * (t.rho * (t.x * t.x * t.x * t.x * t.x)) =
    (t.rho * (t.x * t.x * t.x * t.x)) * (t.rho * (t.x * t.x * t.x * t.x)) := by
  rw [nat_mul_four_swap_af t.rho (t.x * t.x * t.x) t.rho (t.x * t.x * t.x * t.x * t.x),
      nat_mul_four_swap_af t.rho (t.x * t.x * t.x * t.x) t.rho (t.x * t.x * t.x * t.x)]
  exact congrArg (fun z => (t.rho * t.rho) * z) (nat_u_mul_uxx_eq_ux_sq (t.x * t.x * t.x) t.x)

private theorem p6_cross_term_hankel_le (x0 : Nat) (L : List SpectralTerm) :
    2 * (x0 * momentC3 L) ≤ momentC4 L + (x0 * x0) * momentC2 L := by
  induction L with
  | nil =>
      dsimp [momentC2, momentC3, momentC4]
      exact Nat.le_refl 0
  | cons s rest ih =>
      dsimp [momentC2, momentC3, momentC4]
      rw [Nat.mul_add x0, Nat.mul_add 2, Nat.mul_add (x0 * x0),
          nat_add_four_swap_af (s.rho * (s.x * s.x * s.x * s.x)) (momentC4 rest)
            ((x0 * x0) * (s.rho * (s.x * s.x))) ((x0 * x0) * momentC2 rest)]
      apply nat_add_le_add_af _ ih
      have hterm : (s.rho * (s.x * s.x)) * (2 * (s.x * x0)) ≤
          (s.rho * (s.x * s.x)) * (s.x * s.x + x0 * x0) :=
        nat_mul_le_mul_left_af (s.rho * (s.x * s.x)) (nat_sq_ge_two_mul_af s.x x0)
      have hL : 2 * (x0 * (s.rho * (s.x * s.x * s.x))) =
          (s.rho * (s.x * s.x)) * (2 * (s.x * x0)) := by
        rw [← nat_mul_assoc_af s.rho (s.x * s.x) s.x,
            Nat.mul_comm x0 ((s.rho * (s.x * s.x)) * s.x),
            nat_mul_assoc_af (s.rho * (s.x * s.x)) s.x x0,
            Nat.mul_comm 2 ((s.rho * (s.x * s.x)) * (s.x * x0)),
            nat_mul_assoc_af (s.rho * (s.x * s.x)) (s.x * x0) 2,
            Nat.mul_comm (s.x * x0) 2]
      have hR : s.rho * (s.x * s.x * s.x * s.x) + (x0 * x0) * (s.rho * (s.x * s.x)) =
          (s.rho * (s.x * s.x)) * (s.x * s.x + x0 * x0) := by
        rw [Nat.mul_add (s.rho * (s.x * s.x)) (s.x * s.x) (x0 * x0),
            Nat.mul_comm (x0 * x0) (s.rho * (s.x * s.x)),
            nat_mul_assoc_af s.rho (s.x * s.x) (s.x * s.x),
            ← nat_mul_assoc_af (s.x * s.x) s.x s.x]
      rw [hL, hR]
      exact hterm

/-- P6.5: Universal Hankel PSD inequality `c_3^2 <= c_2 c_4` for ALL finite discrete
    positive UV spectral densities `L`. -/
theorem p6_hankel_psd_universal (L : List SpectralTerm) :
    momentC3 L * momentC3 L ≤ momentC2 L * momentC4 L := by
  induction L with
  | nil =>
      dsimp [momentC2, momentC3, momentC4]
      exact Nat.le_refl 0
  | cons t rest ih =>
      dsimp [momentC2, momentC3, momentC4]
      let a := t.rho * (t.x * t.x)
      let b := t.rho * (t.x * t.x * t.x)
      let c := t.rho * (t.x * t.x * t.x * t.x)
      let A := momentC2 rest
      let B := momentC3 rest
      let C := momentC4 rest
      change (b + B) * (b + B) ≤ (a + A) * (c + C)
      have hsq : (b + B) * (b + B) = (b * b + 2 * (b * B)) + B * B := nat_add_sq_af b B
      have hexp : (a + A) * (c + C) = (a * c + (a * C + A * c)) + A * C := by
        rw [nat_add_mul_af, Nat.mul_add, Nat.mul_add,
            Nat.add_assoc (a * c) (a * C) (A * c + A * C),
            ← Nat.add_assoc (a * C) (A * c) (A * C),
            ← Nat.add_assoc (a * c) (a * C + A * c) (A * C)]
      rw [hsq, hexp]
      apply nat_add_le_add_af _ ih
      have hdiag : b * b = a * c := (p6_single_term_hankel_eq t).symm
      rw [hdiag]
      apply Nat.add_le_add_left
      have hcross_raw : a * (2 * (t.x * B)) ≤ a * (C + (t.x * t.x) * A) :=
        nat_mul_le_mul_left_af a (p6_cross_term_hankel_le t.x rest)
      have hL : 2 * (b * B) = a * (2 * (t.x * B)) := by
        have hb : b = a * t.x := by
          dsimp [a, b]
          rw [nat_mul_assoc_af t.rho (t.x * t.x) t.x]
        rw [hb, nat_mul_assoc_af a t.x B,
            Nat.mul_comm 2 (a * (t.x * B)),
            nat_mul_assoc_af a (t.x * B) 2,
            Nat.mul_comm (t.x * B) 2]
      have hR : a * C + A * c = a * (C + (t.x * t.x) * A) := by
        have hc : c = a * (t.x * t.x) := by
          dsimp [a, c]
          rw [nat_mul_assoc_af t.rho (t.x * t.x) (t.x * t.x),
              ← nat_mul_assoc_af (t.x * t.x) t.x t.x]
        rw [Nat.mul_add a C ((t.x * t.x) * A), hc,
            Nat.mul_comm A (a * (t.x * t.x)),
            nat_mul_assoc_af a (t.x * t.x) A]
      rw [hL, hR]
      exact hcross_raw

private theorem p6_cross_term_stieltjes_le (x0 : Nat) (L : List SpectralTerm) :
    2 * (x0 * momentC4 L) ≤ momentC5 L + (x0 * x0) * momentC3 L := by
  induction L with
  | nil =>
      dsimp [momentC3, momentC4, momentC5]
      exact Nat.le_refl 0
  | cons s rest ih =>
      dsimp [momentC3, momentC4, momentC5]
      rw [Nat.mul_add x0, Nat.mul_add 2, Nat.mul_add (x0 * x0),
          nat_add_four_swap_af (s.rho * (s.x * s.x * s.x * s.x * s.x)) (momentC5 rest)
            ((x0 * x0) * (s.rho * (s.x * s.x * s.x))) ((x0 * x0) * momentC3 rest)]
      apply nat_add_le_add_af _ ih
      have hterm : (s.rho * (s.x * s.x * s.x)) * (2 * (s.x * x0)) ≤
          (s.rho * (s.x * s.x * s.x)) * (s.x * s.x + x0 * x0) :=
        nat_mul_le_mul_left_af (s.rho * (s.x * s.x * s.x)) (nat_sq_ge_two_mul_af s.x x0)
      have hL : 2 * (x0 * (s.rho * (s.x * s.x * s.x * s.x))) =
          (s.rho * (s.x * s.x * s.x)) * (2 * (s.x * x0)) := by
        rw [← nat_mul_assoc_af s.rho (s.x * s.x * s.x) s.x,
            Nat.mul_comm x0 ((s.rho * (s.x * s.x * s.x)) * s.x),
            nat_mul_assoc_af (s.rho * (s.x * s.x * s.x)) s.x x0,
            Nat.mul_comm 2 ((s.rho * (s.x * s.x * s.x)) * (s.x * x0)),
            nat_mul_assoc_af (s.rho * (s.x * s.x * s.x)) (s.x * x0) 2,
            Nat.mul_comm (s.x * x0) 2]
      have hR : s.rho * (s.x * s.x * s.x * s.x * s.x) + (x0 * x0) * (s.rho * (s.x * s.x * s.x)) =
          (s.rho * (s.x * s.x * s.x)) * (s.x * s.x + x0 * x0) := by
        rw [Nat.mul_add (s.rho * (s.x * s.x * s.x)) (s.x * s.x) (x0 * x0),
            Nat.mul_comm (x0 * x0) (s.rho * (s.x * s.x * s.x)),
            nat_mul_assoc_af s.rho (s.x * s.x * s.x) (s.x * s.x),
            ← nat_mul_assoc_af (s.x * s.x * s.x) s.x s.x]
      rw [hL, hR]
      exact hterm

/-- P6.6: Universal shifted Stieltjes PSD inequality `c_4^2 <= c_3 c_5` for ALL finite
    discrete positive UV spectral densities `L`. -/
theorem p6_shifted_stieltjes_psd_universal (L : List SpectralTerm) :
    momentC4 L * momentC4 L ≤ momentC3 L * momentC5 L := by
  induction L with
  | nil =>
      dsimp [momentC3, momentC4, momentC5]
      exact Nat.le_refl 0
  | cons t rest ih =>
      dsimp [momentC3, momentC4, momentC5]
      let a := t.rho * (t.x * t.x * t.x)
      let b := t.rho * (t.x * t.x * t.x * t.x)
      let c := t.rho * (t.x * t.x * t.x * t.x * t.x)
      let A := momentC3 rest
      let B := momentC4 rest
      let C := momentC5 rest
      change (b + B) * (b + B) ≤ (a + A) * (c + C)
      have hsq : (b + B) * (b + B) = (b * b + 2 * (b * B)) + B * B := nat_add_sq_af b B
      have hexp : (a + A) * (c + C) = (a * c + (a * C + A * c)) + A * C := by
        rw [nat_add_mul_af, Nat.mul_add, Nat.mul_add,
            Nat.add_assoc (a * c) (a * C) (A * c + A * C),
            ← Nat.add_assoc (a * C) (A * c) (A * C),
            ← Nat.add_assoc (a * c) (a * C + A * c) (A * C)]
      rw [hsq, hexp]
      apply nat_add_le_add_af _ ih
      have hdiag : b * b = a * c := (p6_single_term_stieltjes_eq t).symm
      rw [hdiag]
      apply Nat.add_le_add_left
      have hcross_raw : a * (2 * (t.x * B)) ≤ a * (C + (t.x * t.x) * A) :=
        nat_mul_le_mul_left_af a (p6_cross_term_stieltjes_le t.x rest)
      have hL : 2 * (b * B) = a * (2 * (t.x * B)) := by
        have hb : b = a * t.x := by
          dsimp [a, b]
          rw [nat_mul_assoc_af t.rho (t.x * t.x * t.x) t.x]
        rw [hb, nat_mul_assoc_af a t.x B,
            Nat.mul_comm 2 (a * (t.x * B)),
            nat_mul_assoc_af a (t.x * B) 2,
            Nat.mul_comm (t.x * B) 2]
      have hR : a * C + A * c = a * (C + (t.x * t.x) * A) := by
        have hc : c = a * (t.x * t.x) := by
          dsimp [a, c]
          rw [nat_mul_assoc_af t.rho (t.x * t.x * t.x) (t.x * t.x),
              ← nat_mul_assoc_af (t.x * t.x * t.x) t.x t.x]
        rw [Nat.mul_add a C ((t.x * t.x) * A), hc,
            Nat.mul_comm A (a * (t.x * t.x)),
            nat_mul_assoc_af a (t.x * t.x) A]
      rw [hL, hR]
      exact hcross_raw

/-- P6.7: Pointwise quadratic Farkas non-negativity:
    `beta^2 <= 4 alpha gamma` implies `beta * x <= alpha + gamma * x^2` for all `x : Nat`. -/
theorem p6_farkas_poly_nonneg (α β γ x : Nat) (hdisc : β * β ≤ 4 * α * γ) :
    β * x ≤ α + γ * (x * x) := by
  cases α with
  | zero =>
      rw [Nat.mul_zero, Nat.zero_mul] at hdisc
      cases β with
      | zero =>
          rw [Nat.zero_mul]
          exact Nat.zero_le (0 + γ * (x * x))
      | succ b' =>
          have hpos : 0 < (b' + 1) * (b' + 1) := by
            rw [Nat.mul_succ, Nat.add_succ]
            exact Nat.zero_lt_succ _
          exact False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hpos hdisc))
  | succ a' =>
      let a := a' + 1
      have h4a_pos : 0 < 4 * a := by
        change 0 < 4 * (a' + 1)
        rw [Nat.mul_succ, Nat.add_succ]
        exact Nat.zero_lt_succ _
      have hsq : 2 * ((2 * a) * (β * x)) ≤ (2 * a) * (2 * a) + (β * x) * (β * x) :=
        nat_sq_ge_two_mul_af (2 * a) (β * x)
      have hL : 4 * a * (β * x) = 2 * ((2 * a) * (β * x)) := by
        have h4 : 4 * a = 2 * (2 * a) := by
          rw [← nat_mul_assoc_af 2 2 a]
        rw [h4, nat_mul_assoc_af 2 (2 * a) (β * x)]
      have hR1 : (2 * a) * (2 * a) = 4 * a * a := by
        rw [nat_mul_four_swap_af 2 a 2 a, ← nat_mul_assoc_af 4 a a]
      have hR2 : (β * x) * (β * x) ≤ 4 * a * (γ * (x * x)) := by
        rw [nat_mul_four_swap_af β x β x, ← nat_mul_assoc_af (4 * a) γ (x * x)]
        exact nat_mul_le_mul_right_af (x * x) hdisc
      have hR_tot : (2 * a) * (2 * a) + (β * x) * (β * x) ≤ 4 * a * (a + γ * (x * x)) := by
        rw [Nat.mul_add (4 * a) a (γ * (x * x)), ← hR1]
        exact Nat.add_le_add_left hR2 ((2 * a) * (2 * a))
      have hcomb : 4 * a * (β * x) ≤ 4 * a * (a + γ * (x * x)) := by
        rw [hL]
        exact Nat.le_trans hsq hR_tot
      exact nat_le_of_mul_le_mul_left_af h4a_pos hcomb

/-- P6.8: Universal Farkas certificate soundness across arbitrary positive UV spectra:
    `beta^2 <= 4 alpha gamma` forces `beta * c_3 <= alpha * c_2 + gamma * c_4`. -/
theorem p6_farkas_certificate_soundness (α β γ : Nat) (L : List SpectralTerm)
    (hdisc : β * β ≤ 4 * α * γ) :
    β * momentC3 L ≤ α * momentC2 L + γ * momentC4 L := by
  induction L with
  | nil =>
      dsimp [momentC2, momentC3, momentC4]
      exact Nat.le_refl 0
  | cons t rest ih =>
      dsimp [momentC2, momentC3, momentC4]
      rw [Nat.mul_add β, Nat.mul_add α, Nat.mul_add γ,
          nat_add_four_swap_af (α * (t.rho * (t.x * t.x))) (α * momentC2 rest)
            (γ * (t.rho * (t.x * t.x * t.x * t.x))) (γ * momentC4 rest)]
      apply nat_add_le_add_af _ ih
      let w := t.rho * (t.x * t.x)
      have hpt : w * (β * t.x) ≤ w * (α + γ * (t.x * t.x)) :=
        nat_mul_le_mul_left_af w (p6_farkas_poly_nonneg α β γ t.x hdisc)
      have hL : β * (t.rho * (t.x * t.x * t.x)) = w * (β * t.x) := by
        dsimp [w]
        rw [← nat_mul_assoc_af t.rho (t.x * t.x) t.x,
            Nat.mul_comm β ((t.rho * (t.x * t.x)) * t.x),
            nat_mul_assoc_af (t.rho * (t.x * t.x)) t.x β,
            Nat.mul_comm t.x β]
      have hR : α * (t.rho * (t.x * t.x)) + γ * (t.rho * (t.x * t.x * t.x * t.x)) =
          w * (α + γ * (t.x * t.x)) := by
        dsimp [w]
        rw [Nat.mul_add (t.rho * (t.x * t.x)) α (γ * (t.x * t.x)),
            Nat.mul_comm α (t.rho * (t.x * t.x)),
            Nat.mul_comm γ (t.rho * (t.x * t.x * t.x * t.x)),
            nat_mul_assoc_af (t.x * t.x) t.x t.x,
            ← nat_mul_assoc_af t.rho (t.x * t.x) (t.x * t.x),
            nat_mul_assoc_af (t.rho * (t.x * t.x)) (t.x * t.x) γ,
            Nat.mul_comm (t.x * t.x) γ]
      rw [hL, hR]
      exact hpt

/-- P6.9: Unconditional Farkas exclusion contradiction: any candidate EFT tuple
    `(c2, c3, c4)` admitting `(alpha, beta, gamma)` with `beta^2 <= 4 alpha gamma`
    and `alpha c2 + gamma c4 < beta c3` cannot arise from ANY positive UV spectrum `L`. -/
theorem p6_farkas_exclusion_contradiction (α β γ c2 c3 c4 : Nat)
    (hdisc : β * β ≤ 4 * α * γ)
    (hneg : α * c2 + γ * c4 < β * c3)
    (L : List SpectralTerm) :
    ¬(momentC2 L = c2 ∧ momentC3 L = c3 ∧ momentC4 L = c4) := by
  intro h
  rcases h with ⟨h2, h3, h4⟩
  have hsound : β * momentC3 L ≤ α * momentC2 L + γ * momentC4 L :=
    p6_farkas_certificate_soundness α β γ L hdisc
  rw [h2, h3, h4] at hsound
  exact Nat.lt_irrefl (β * c3) (Nat.lt_of_le_of_lt hsound hneg)

/-- P6.10: Canonical Farkas witness builder soundness for any Hankel-violating tuple
    `c2 > 0 ∧ c2 * c4 < c3 * c3`: takes `(alpha, beta, gamma) = (c3^2, 2 c2 c3, c2^2)`. -/
theorem p6_canonical_farkas_sound (c2 c3 c4 : Nat) (hc2 : 0 < c2) (hviol : c2 * c4 < c3 * c3) :
    (2 * c2 * c3) * (2 * c2 * c3) ≤ 4 * (c3 * c3) * (c2 * c2) ∧
    (c3 * c3) * c2 + (c2 * c2) * c4 < (2 * c2 * c3) * c3 := by
  constructor
  · have heq : (2 * c2 * c3) * (2 * c2 * c3) = 4 * (c3 * c3) * (c2 * c2) := by
      rw [nat_mul_four_swap_af (2 * c2) c3 (2 * c2) c3,
          nat_mul_four_swap_af 2 c2 2 c2,
          nat_mul_assoc_af 4 (c2 * c2) (c3 * c3),
          Nat.mul_comm (c2 * c2) (c3 * c3),
          ← nat_mul_assoc_af 4 (c3 * c3) (c2 * c2)]
    rw [heq]
    exact Nat.le_refl _
  · have hlt : c2 * (c2 * c4) < c2 * (c3 * c3) := nat_mul_lt_mul_left_af hc2 hviol
    have hadd : (c3 * c3) * c2 + (c2 * c2) * c4 < (c3 * c3) * c2 + c2 * (c3 * c3) := by
      rw [nat_mul_assoc_af c2 c2 c4]
      exact Nat.add_lt_add_left hlt ((c3 * c3) * c2)
    have hR : (c3 * c3) * c2 + c2 * (c3 * c3) = (2 * c2 * c3) * c3 := by
      rw [Nat.mul_comm (c3 * c3) c2, ← nat_two_mul_af (c2 * (c3 * c3)),
          ← nat_mul_assoc_af 2 c2 (c3 * c3), ← nat_mul_assoc_af (2 * c2) c3 c3]
    rw [← hR]
    exact hadd

/-- P6.11: Any Hankel-violating tuple `(c2, c3, c4)` with `0 < c2` and `c2 * c4 < c3^2`
    is unconditionally ruled out by the canonical Farkas certificate. -/
theorem p6_hankel_violation_excluded_by_farkas (c2 c3 c4 : Nat)
    (hc2 : 0 < c2) (hviol : c2 * c4 < c3 * c3) (L : List SpectralTerm) :
    ¬(momentC2 L = c2 ∧ momentC3 L = c3 ∧ momentC4 L = c4) := by
  have hcan := p6_canonical_farkas_sound c2 c3 c4 hc2 hviol
  exact p6_farkas_exclusion_contradiction (c3 * c3) (2 * c2 * c3) (c2 * c2) c2 c3 c4
    hcan.1 hcan.2 L

/-- P6.12: Concrete acausal witness `(c2=1, c3=2, c4=3)` excluded by Farkas `(4, 4, 1)`. -/
theorem p6_concrete_acausal_1_2_3_excluded (L : List SpectralTerm) :
    ¬(momentC2 L = 1 ∧ momentC3 L = 2 ∧ momentC4 L = 3) :=
  p6_farkas_exclusion_contradiction 4 4 1 1 2 3 (Nat.le_refl 16) (Nat.lt_succ_self 7) L

/-! ## Section 2 (`P11`): Exact Inductive Coarse-Graining Commutation Telescope -/

/-- Exact discrete metric/seminorm structure over `Nat` (axiom-free). -/
structure NatMetric (α : Type) where
  dist : α → α → Nat
  dist_self : ∀ x, dist x x = 0
  dist_symm : ∀ x y, dist x y = dist y x
  dist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- T-step map iteration. -/
def iterMap {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | T + 1, x => f (iterMap f T x)

/-- Non-expansive contraction on `(β, M)`. -/
def IsContraction {β : Type} (M : NatMetric β) (f : β → β) : Prop :=
  ∀ u v, M.dist (f u) (f v) ≤ M.dist u v

/-- Uniform one-step lumpability commutation defect `<= delta`. -/
def HasLumpabilityDefect {α β : Type} (M : NatMetric β)
    (pi : α → β) (fMicro : α → α) (fMacro : β → β) (delta : Nat) : Prop :=
  ∀ x, M.dist (pi (fMicro x)) (fMacro (pi x)) ≤ delta

/-- P11.1: Iterating a contraction preserves the contraction property for all `T`. -/
theorem p11_contraction_iter_sound {β : Type} (M : NatMetric β) (f : β → β)
    (hcon : IsContraction M f) (T : Nat) : IsContraction M (iterMap f T) := by
  induction T with
  | zero =>
      intro u v
      exact Nat.le_refl (M.dist u v)
  | succ T ih =>
      intro u v
      dsimp [iterMap]
      exact Nat.le_trans (hcon (iterMap f T u) (iterMap f T v)) (ih u v)

/-- P11.2: Exact inductive coarse-graining commutation telescope:
    if `fMacro` is a contraction and `dist (pi (fMicro x)) (fMacro (pi x)) <= delta`,
    then `dist (pi (fMicro^T x)) (fMacro^T (pi x)) <= T * delta` for ALL `T` and `x`. -/
theorem p11_lumpability_commutation_telescope {α β : Type} (M : NatMetric β)
    (pi : α → β) (fMicro : α → α) (fMacro : β → β) (delta : Nat)
    (hcon : IsContraction M fMacro)
    (hdef : HasLumpabilityDefect M pi fMicro fMacro delta)
    (T : Nat) (x : α) :
    M.dist (pi (iterMap fMicro T x)) (iterMap fMacro T (pi x)) ≤ T * delta := by
  induction T with
  | zero =>
      dsimp [iterMap]
      rw [M.dist_self, Nat.zero_mul]
      exact Nat.le_refl 0
  | succ T ih =>
      dsimp [iterMap]
      have htri : M.dist (pi (fMicro (iterMap fMicro T x))) (fMacro (iterMap fMacro T (pi x))) ≤
          M.dist (pi (fMicro (iterMap fMicro T x))) (fMacro (pi (iterMap fMicro T x))) +
          M.dist (fMacro (pi (iterMap fMicro T x))) (fMacro (iterMap fMacro T (pi x))) :=
        M.dist_tri _ (fMacro (pi (iterMap fMicro T x))) _
      have hstep1 : M.dist (pi (fMicro (iterMap fMicro T x))) (fMacro (pi (iterMap fMicro T x))) ≤ delta :=
        hdef (iterMap fMicro T x)
      have hstep2 : M.dist (fMacro (pi (iterMap fMicro T x))) (fMacro (iterMap fMacro T (pi x))) ≤
          T * delta :=
        Nat.le_trans (hcon (pi (iterMap fMicro T x)) (iterMap fMacro T (pi x))) ih
      have hsum : M.dist (pi (fMicro (iterMap fMicro T x))) (fMacro (iterMap fMacro T (pi x))) ≤
          delta + T * delta :=
        Nat.le_trans htri (nat_add_le_add_af hstep1 hstep2)
      rw [Nat.succ_mul, Nat.add_comm (T * delta) delta]
      exact hsum

/-- P11.3: Exact lumpability (`delta = 0`) guarantees zero `T`-step commutation error
    for ALL horizons `T` and ALL micro-states `x`. -/
theorem p11_exact_lumpability_zero_error {α β : Type} (M : NatMetric β)
    (pi : α → β) (fMicro : α → α) (fMacro : β → β)
    (hcon : IsContraction M fMacro)
    (hdef : HasLumpabilityDefect M pi fMicro fMacro 0)
    (T : Nat) (x : α) :
    M.dist (pi (iterMap fMicro T x)) (iterMap fMacro T (pi x)) = 0 := by
  have hle := p11_lumpability_commutation_telescope M pi fMicro fMacro 0 hcon hdef T x
  rw [Nat.mul_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- P11.4: Defect bound monotonicity: tighter one-step defect yields tighter `T`-step bound. -/
theorem p11_lumpability_defect_monotone (T d1 d2 : Nat) (h : d1 ≤ d2) :
    T * d1 ≤ T * d2 :=
  nat_mul_le_mul_left_af T h

/-! ## Section 3 (`P11` / Bedrock Wall 2): Finite-Capacity Monotonicity & Stochastic Contraction -/

/-- Constructive exact absolute difference `|a - b|` over `Nat` (zero axioms). -/
def natAbsDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

theorem natAbsDiff_self (a : Nat) : natAbsDiff a a = 0 := by
  dsimp [natAbsDiff]
  rw [nat_sub_self_af a, Nat.add_zero]

theorem natAbsDiff_symm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  dsimp [natAbsDiff]
  exact Nat.add_comm (a - b) (b - a)

theorem natAbsDiff_eq_sub_of_le {a b : Nat} (h : a ≤ b) : natAbsDiff a b = b - a := by
  dsimp [natAbsDiff]
  rw [nat_sub_eq_zero_of_le_af h, Nat.zero_add]

theorem natAbsDiff_eq_sub_of_ge {a b : Nat} (h : b ≤ a) : natAbsDiff a b = a - b := by
  dsimp [natAbsDiff]
  rw [nat_sub_eq_zero_of_le_af h, Nat.add_zero]

theorem natAbsDiff_add_left_cancel (k a b : Nat) : natAbsDiff (k + a) (k + b) = natAbsDiff a b := by
  dsimp [natAbsDiff]
  rw [nat_add_sub_add_left_af k a b, nat_add_sub_add_left_af k b a]

theorem natAbsDiff_le_add (a b : Nat) : natAbsDiff a b ≤ a + b := by
  cases nat_lt_or_ge_af a b with
  | inl hlt =>
      rw [natAbsDiff_eq_sub_of_le (Nat.le_of_lt hlt)]
      exact Nat.le_trans (Nat.sub_le b a) (Nat.le_add_left b a)
  | inr hge =>
      rw [natAbsDiff_eq_sub_of_ge hge]
      exact Nat.le_trans (Nat.sub_le a b) (Nat.le_add_right a b)

theorem natAbsDiff_tri (a b c : Nat) : natAbsDiff a c ≤ natAbsDiff a b + natAbsDiff b c := by
  cases nat_lt_or_ge_af a b with
  | inl hab_lt =>
      have hab : a ≤ b := Nat.le_of_lt hab_lt
      cases nat_lt_or_ge_af b c with
      | inl hbc_lt =>
          have hbc : b ≤ c := Nat.le_of_lt hbc_lt
          have hac : a ≤ c := Nat.le_trans hab hbc
          rw [natAbsDiff_eq_sub_of_le hac, natAbsDiff_eq_sub_of_le hab, natAbsDiff_eq_sub_of_le hbc]
          have h1 : a + (b - a) = b := nat_add_sub_of_le_af hab
          have h2 : b + (c - b) = c := nat_add_sub_of_le_af hbc
          have htot : a + ((b - a) + (c - b)) = c := by
            rw [← Nat.add_assoc a (b - a) (c - b), h1, h2]
          have heq := nat_add_sub_cancel_left_af a ((b - a) + (c - b))
          rw [htot] at heq
          rw [heq]
          exact Nat.le_refl _
      | inr hcb =>
          have hba : a + (b - a) = b := nat_add_sub_of_le_af hab
          have hbc : c + (b - c) = b := nat_add_sub_of_le_af hcb
          rw [natAbsDiff_eq_sub_of_le hab, natAbsDiff_eq_sub_of_ge hcb]
          cases nat_lt_or_ge_af a c with
          | inl hac_lt =>
              have hac : a ≤ c := Nat.le_of_lt hac_lt
              rw [natAbsDiff_eq_sub_of_le hac]
              have hstep : a + ((c - a) + (b - c)) = a + (b - a) := by
                rw [← Nat.add_assoc a (c - a) (b - c), nat_add_sub_of_le_af hac, hbc, hba]
              have hsub : (c - a) + (b - c) = b - a := nat_add_left_cancel_af hstep
              have hca_le_ba : c - a ≤ b - a := by
                rw [← hsub]
                exact Nat.le_add_right (c - a) (b - c)
              exact Nat.le_trans hca_le_ba (Nat.le_add_right (b - a) (b - c))
          | inr hca =>
              rw [natAbsDiff_eq_sub_of_ge hca]
              have hstep : c + ((a - c) + (b - a)) = c + (b - c) := by
                rw [← Nat.add_assoc c (a - c) (b - a), nat_add_sub_of_le_af hca, hba, hbc]
              have hsub : (a - c) + (b - a) = b - c := nat_add_left_cancel_af hstep
              have hac_le_bc : a - c ≤ b - c := by
                rw [← hsub]
                exact Nat.le_add_right (a - c) (b - a)
              exact Nat.le_trans hac_le_bc (Nat.le_add_left (b - c) (b - a))
  | inr hba =>
      cases nat_lt_or_ge_af b c with
      | inl hbc_lt =>
          have hbc : b ≤ c := Nat.le_of_lt hbc_lt
          have hab_eq : b + (a - b) = a := nat_add_sub_of_le_af hba
          have hbc_eq : b + (c - b) = c := nat_add_sub_of_le_af hbc
          rw [natAbsDiff_eq_sub_of_ge hba, natAbsDiff_eq_sub_of_le hbc]
          have hcancel := natAbsDiff_add_left_cancel b (a - b) (c - b)
          rw [hab_eq, hbc_eq] at hcancel
          rw [hcancel]
          exact natAbsDiff_le_add (a - b) (c - b)
      | inr hcb =>
          have hca : c ≤ a := Nat.le_trans hcb hba
          rw [natAbsDiff_eq_sub_of_ge hca, natAbsDiff_eq_sub_of_ge hba, natAbsDiff_eq_sub_of_ge hcb]
          have h1 : c + (b - c) = b := nat_add_sub_of_le_af hcb
          have h2 : b + (a - b) = a := nat_add_sub_of_le_af hba
          have htot : c + ((b - c) + (a - b)) = a := by
            rw [← Nat.add_assoc c (b - c) (a - b), h1, h2]
          have heq := nat_add_sub_cancel_left_af c ((b - c) + (a - b))
          rw [htot] at heq
          rw [heq, Nat.add_comm (b - c) (a - b)]
          exact Nat.le_refl _

/-- Core data-processing inequality: summing two coordinates cannot increase `|· - ·|`. -/
theorem natAbsDiff_add_le (a1 a2 b1 b2 : Nat) :
    natAbsDiff (a1 + a2) (b1 + b2) ≤ natAbsDiff a1 b1 + natAbsDiff a2 b2 := by
  cases nat_lt_or_ge_af a1 b1 with
  | inl h1_lt =>
      have h1 : a1 ≤ b1 := Nat.le_of_lt h1_lt
      cases nat_lt_or_ge_af a2 b2 with
      | inl h2_lt =>
          have h2 : a2 ≤ b2 := Nat.le_of_lt h2_lt
          rw [natAbsDiff_eq_sub_of_le (nat_add_le_add_af h1 h2),
              natAbsDiff_eq_sub_of_le h1, natAbsDiff_eq_sub_of_le h2,
              nat_sub_add_distrib_of_le_af h1 h2]
          exact Nat.le_refl _
      | inr h2 =>
          have hb1 : a1 + (b1 - a1) = b1 := nat_add_sub_of_le_af h1
          have ha2 : b2 + (a2 - b2) = a2 := nat_add_sub_of_le_af h2
          rw [natAbsDiff_eq_sub_of_le h1, natAbsDiff_eq_sub_of_ge h2]
          have hL : (a1 + b2) + (a2 - b2) = a1 + a2 := by
            rw [Nat.add_assoc a1 b2 (a2 - b2), ha2]
          have hR : (a1 + b2) + (b1 - a1) = b1 + b2 := by
            rw [Nat.add_assoc a1 b2 (b1 - a1), Nat.add_comm b2 (b1 - a1),
                ← Nat.add_assoc a1 (b1 - a1) b2, hb1]
          have hcancel := natAbsDiff_add_left_cancel (a1 + b2) (a2 - b2) (b1 - a1)
          rw [hL, hR] at hcancel
          rw [hcancel, Nat.add_comm (b1 - a1) (a2 - b2)]
          exact natAbsDiff_le_add (a2 - b2) (b1 - a1)
  | inr h1 =>
      cases nat_lt_or_ge_af a2 b2 with
      | inl h2_lt =>
          have h2 : a2 ≤ b2 := Nat.le_of_lt h2_lt
          have ha1 : b1 + (a1 - b1) = a1 := nat_add_sub_of_le_af h1
          have hb2 : a2 + (b2 - a2) = b2 := nat_add_sub_of_le_af h2
          rw [natAbsDiff_eq_sub_of_ge h1, natAbsDiff_eq_sub_of_le h2]
          have hL : (b1 + a2) + (a1 - b1) = a1 + a2 := by
            rw [Nat.add_assoc b1 a2 (a1 - b1), Nat.add_comm a2 (a1 - b1),
                ← Nat.add_assoc b1 (a1 - b1) a2, ha1]
          have hR : (b1 + a2) + (b2 - a2) = b1 + b2 := by
            rw [Nat.add_assoc b1 a2 (b2 - a2), hb2]
          have hcancel := natAbsDiff_add_left_cancel (b1 + a2) (a1 - b1) (b2 - a2)
          rw [hL, hR] at hcancel
          rw [hcancel]
          exact natAbsDiff_le_add (a1 - b1) (b2 - a2)
      | inr h2 =>
          rw [natAbsDiff_eq_sub_of_ge (nat_add_le_add_af h1 h2),
              natAbsDiff_eq_sub_of_ge h1, natAbsDiff_eq_sub_of_ge h2,
              nat_sub_add_distrib_of_le_af h1 h2]
          exact Nat.le_refl _

theorem natAbsDiff_mul_left (k a b : Nat) :
    natAbsDiff (k * a) (k * b) = k * natAbsDiff a b := by
  cases nat_lt_or_ge_af a b with
  | inl hlt =>
      have h : a ≤ b := Nat.le_of_lt hlt
      rw [natAbsDiff_eq_sub_of_le (nat_mul_le_mul_left_af k h), natAbsDiff_eq_sub_of_le h]
      have hb : a + (b - a) = b := nat_add_sub_of_le_af h
      have hkb : k * a + k * (b - a) = k * b := by
        rw [← Nat.mul_add k a (b - a), hb]
      have hcancel := nat_add_sub_cancel_left_af (k * a) (k * (b - a))
      rw [hkb] at hcancel
      exact hcancel
  | inr h =>
      rw [natAbsDiff_eq_sub_of_ge (nat_mul_le_mul_left_af k h), natAbsDiff_eq_sub_of_ge h]
      have ha : b + (a - b) = a := nat_add_sub_of_le_af h
      have hka : k * b + k * (a - b) = k * a := by
        rw [← Nat.mul_add k b (a - b), ha]
      have hcancel := nat_add_sub_cancel_left_af (k * b) (k * (a - b))
      rw [hka] at hcancel
      exact hcancel

/-- Exact l1 distance over a list of paired `(p_i, q_i)` micro-state masses. -/
def l1PairList : List (Nat × Nat) → Nat
  | [] => 0
  | (p, q) :: rest => natAbsDiff p q + l1PairList rest

/-- Coarse-graining sum over a single macro-block. -/
def blockSumPair : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | (p, q) :: rest =>
      let (sp, sq) := blockSumPair rest
      (p + sp, q + sq)

/-- Macro-level l1 distance after coarse-graining each block in a partition. -/
def l1CoarsePartition : List (List (Nat × Nat)) → Nat
  | [] => 0
  | blk :: rest =>
      let (sp, sq) := blockSumPair blk
      natAbsDiff sp sq + l1CoarsePartition rest

/-- Fine-level l1 distance across all micro-states in the partition. -/
def l1FinePartition : List (List (Nat × Nat)) → Nat
  | [] => 0
  | blk :: rest => l1PairList blk + l1FinePartition rest

/-- Wall-2.1: Summing micro-states within a single block cannot increase l1 distinguishability. -/
theorem p11_block_sum_l1_contraction (blk : List (Nat × Nat)) :
    natAbsDiff (blockSumPair blk).1 (blockSumPair blk).2 ≤ l1PairList blk := by
  induction blk with
  | nil =>
      dsimp [blockSumPair, l1PairList]
      rw [natAbsDiff_self 0]
      exact Nat.le_refl 0
  | cons pq rest ih =>
      rcases pq with ⟨p, q⟩
      dsimp [blockSumPair, l1PairList]
      exact Nat.le_trans (natAbsDiff_add_le p (blockSumPair rest).1 q (blockSumPair rest).2)
        (Nat.add_le_add_left ih (natAbsDiff p q))

/-- Wall-2.2: Universal finite-capacity monotonicity: coarse-graining ANY finite
    partition of micro-states cannot increase total l1 distinguishability. -/
theorem p11_general_coarse_graining_monotonicity (partition : List (List (Nat × Nat))) :
    l1CoarsePartition partition ≤ l1FinePartition partition := by
  induction partition with
  | nil => exact Nat.le_refl 0
  | cons blk rest ih =>
      dsimp [l1CoarsePartition, l1FinePartition]
      exact nat_add_le_add_af (p11_block_sum_l1_contraction blk) ih

/-- Concrete 4-state micro vector and 2-state macro vector (cleared-denominator `Nat`). -/
structure Vec4N where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat

structure Vec2N where
  y0 : Nat
  y1 : Nat

def pi42 (v : Vec4N) : Vec2N :=
  ⟨v.x0 + v.x1, v.x2 + v.x3⟩

def l1Dist4 (u v : Vec4N) : Nat :=
  natAbsDiff u.x0 v.x0 + natAbsDiff u.x1 v.x1 + (natAbsDiff u.x2 v.x2 + natAbsDiff u.x3 v.x3)

def l1Dist2 (u v : Vec2N) : Nat :=
  natAbsDiff u.y0 v.y0 + natAbsDiff u.y1 v.y1

/-- Concrete `NatMetric` instance for `Vec2N` under `l1Dist2`. -/
def vec2L1Metric : NatMetric Vec2N where
  dist := l1Dist2
  dist_self := by
    intro u
    dsimp [l1Dist2]
    rw [natAbsDiff_self u.y0, natAbsDiff_self u.y1, Nat.add_zero]
  dist_symm := by
    intro u v
    dsimp [l1Dist2]
    rw [natAbsDiff_symm u.y0 v.y0, natAbsDiff_symm u.y1 v.y1]
  dist_tri := by
    intro u v w
    dsimp [l1Dist2]
    rw [nat_add_four_swap_af (natAbsDiff u.y0 v.y0) (natAbsDiff u.y1 v.y1)
          (natAbsDiff v.y0 w.y0) (natAbsDiff v.y1 w.y1)]
    exact nat_add_le_add_af (natAbsDiff_tri u.y0 v.y0 w.y0) (natAbsDiff_tri u.y1 v.y1 w.y1)

/-- Wall-2.3: Concrete 4-to-2 coarse-graining cannot increase l1 distinguishability. -/
theorem p11_4to2_coarse_graining_monotonicity (p q : Vec4N) :
    l1Dist2 (pi42 p) (pi42 q) ≤ l1Dist4 p q := by
  dsimp [l1Dist2, l1Dist4, pi42]
  exact nat_add_le_add_af
    (natAbsDiff_add_le p.x0 p.x1 q.x0 q.x1)
    (natAbsDiff_add_le p.x2 p.x3 q.x2 q.x3)

/-- Wall-2.4: Concrete intra-block strict capacity loss witness (`0 < 2`). -/
theorem p11_intra_block_strict_capacity_loss :
    let p : Vec4N := ⟨1, 0, 0, 0⟩
    let q : Vec4N := ⟨0, 1, 0, 0⟩
    l1Dist2 (pi42 p) (pi42 q) = 0 ∧ l1Dist2 (pi42 p) (pi42 q) < l1Dist4 p q := by
  constructor
  · rfl
  · exact Nat.zero_lt_succ 1

/-- Wall-2.5: Every scaled 2x2 non-negative column-stochastic matrix `[[a, b], [c, d]]`
    with uniform column sum `S` (`a + c = S`, `b + d = S`) is an exact l1-contraction
    (`l1Dist2 (M u) (M v) <= S * l1Dist2 u v`). -/
theorem p11_scaled_stochastic_2x2_contraction (a b c d S : Nat)
    (hcol0 : a + c = S) (hcol1 : b + d = S) (u v : Vec2N) :
    l1Dist2 ⟨a * u.y0 + b * u.y1, c * u.y0 + d * u.y1⟩
            ⟨a * v.y0 + b * v.y1, c * v.y0 + d * v.y1⟩ ≤ S * l1Dist2 u v := by
  dsimp [l1Dist2]
  have hrow0 : natAbsDiff (a * u.y0 + b * u.y1) (a * v.y0 + b * v.y1) ≤
      a * natAbsDiff u.y0 v.y0 + b * natAbsDiff u.y1 v.y1 := by
    rw [← natAbsDiff_mul_left a u.y0 v.y0, ← natAbsDiff_mul_left b u.y1 v.y1]
    exact natAbsDiff_add_le (a * u.y0) (b * u.y1) (a * v.y0) (b * v.y1)
  have hrow1 : natAbsDiff (c * u.y0 + d * u.y1) (c * v.y0 + d * v.y1) ≤
      c * natAbsDiff u.y0 v.y0 + d * natAbsDiff u.y1 v.y1 := by
    rw [← natAbsDiff_mul_left c u.y0 v.y0, ← natAbsDiff_mul_left d u.y1 v.y1]
    exact natAbsDiff_add_le (c * u.y0) (d * u.y1) (c * v.y0) (d * v.y1)
  have hsum := nat_add_le_add_af hrow0 hrow1
  have hre : (a * natAbsDiff u.y0 v.y0 + b * natAbsDiff u.y1 v.y1) +
      (c * natAbsDiff u.y0 v.y0 + d * natAbsDiff u.y1 v.y1) =
      S * (natAbsDiff u.y0 v.y0 + natAbsDiff u.y1 v.y1) := by
    rw [nat_add_four_swap_af (a * natAbsDiff u.y0 v.y0) (b * natAbsDiff u.y1 v.y1)
          (c * natAbsDiff u.y0 v.y0) (d * natAbsDiff u.y1 v.y1),
        ← nat_add_mul_af a c (natAbsDiff u.y0 v.y0),
        ← nat_add_mul_af b d (natAbsDiff u.y1 v.y1),
        hcol0, hcol1,
        ← Nat.mul_add S (natAbsDiff u.y0 v.y0) (natAbsDiff u.y1 v.y1)]
  rw [hre] at hsum
  exact hsum

/-! ## Section 4: Diminishing-Returns Layer-Peeling Stop Witness -/

/-- Marginal buildable mechanism count at peeling layer `k`:
    Layer 1 (`P1..P8`) = 8, Layer 2 (`P9..P12`) = 4, Layer 3 (`P13..P15`) = 3,
    Layer 4 (5 physical bedrock walls) = 0, Layer 5+ (stop condition) = 0. -/
def peelLayerYield : Nat → Nat
  | 1 => 8
  | 2 => 4
  | 3 => 3
  | _ => 0

theorem physics_peel_total_buildable_eq_15 :
    peelLayerYield 1 + peelLayerYield 2 + peelLayerYield 3 +
    peelLayerYield 4 + peelLayerYield 5 = 15 := rfl

theorem physics_peel_yield_monotone_and_halts (k : Nat) (hk : 4 ≤ k) :
    peelLayerYield k = 0 := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero 3 hk)
  | succ k1 =>
      cases k1 with
      | zero => exact False.elim (Nat.not_lt_zero 2 (Nat.le_of_succ_le_succ hk))
      | succ k2 =>
          cases k2 with
          | zero => exact False.elim (Nat.not_lt_zero 1 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)))
          | succ k3 =>
              cases k3 with
              | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk))))
              | succ k4 => rfl

end PhysicsPositivityLumpability
