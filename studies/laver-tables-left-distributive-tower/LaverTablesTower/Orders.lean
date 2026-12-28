import LaverTablesTower.Bound

/-!
# Cyclic left-distributive tables exist only on `2 ^ m` elements

Let `op` be left distributive on `Fin N` with `a * 1 = a + 1` modulo `N`.  Then `N` is a power
of two.  The proof follows the rows of the last `2 ^ (k + 1)` elements and reads off
`2 ^ (k + 1) ∣ N` from the row of `N - 2 ^ (k + 1)`.
-/
namespace LaverTablesTower

/-- The laws of a cyclic left-distributive table, on natural numbers read modulo `N`. -/
structure CyclicLD (N : Nat) (op : Fin N → Fin N → Fin N) : Prop where
  distrib : ∀ a b c, op a (op b c) = op (op a b) (op a c)
  gen : ∀ a one : Fin N, one.val = 1 % N → (op a one).val = (a.val + 1) % N

private def lift {N : Nat} (hN : 0 < N) (op : Fin N → Fin N → Fin N) (a b : Nat) : Nat :=
  (op ⟨a % N, Nat.mod_lt _ hN⟩ ⟨b % N, Nat.mod_lt _ hN⟩).val

section
variable {N : Nat} {op : Fin N → Fin N → Fin N} (hN : 0 < N) (h : CyclicLD N op)
include hN h

private theorem lift_one (a : Nat) : lift hN op a 1 = (a + 1) % N := by
  unfold lift; rw [h.gen _ _ rfl]; exact Nat.mod_add_mod _ _ _

private theorem lift_succ (a b : Nat) :
    lift hN op a (b + 1) = lift hN op (lift hN op a b) (a + 1) := by
  have h1 := h.distrib ⟨a % N, Nat.mod_lt _ hN⟩ ⟨b % N, Nat.mod_lt _ hN⟩ ⟨1 % N, Nat.mod_lt _ hN⟩
  have e : ∀ x, op ⟨x % N, Nat.mod_lt _ hN⟩ ⟨1 % N, Nat.mod_lt _ hN⟩ =
      ⟨(x + 1) % N, Nat.mod_lt _ hN⟩ := fun x => Fin.ext (lift_one hN h x)
  rw [e, e] at h1
  unfold lift
  rw [h1]
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _)).symm

private theorem lift_zero (b : Nat) : lift hN op 0 (b + 1) = (b + 1) % N := by
  induction b with
  | zero => rw [lift_one hN h]
  | succ b ih =>
    rw [lift_succ hN h, ih, Nat.zero_add, lift_one hN h, Nat.mod_add_mod]

private theorem lift_rows {k : Nat} (hk : 2 ^ k ∣ N) (hle : 2 ^ (k + 1) ≤ N) :
    ∀ z, z < 2 ^ (k + 1) → ∀ j,
      lift hN op (N - 1 - z) (j + 1) = (N - row (2 ^ (k + 1)) z j) % N := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz j
    induction j with
    | zero => rw [lift_one hN h, row_zero]; congr 1; omega
    | succ j ihj =>
      rw [lift_succ hN h, ihj, row_succ]
      have hl := row_le (2 ^ (k + 1)) z j
      generalize row (2 ^ (k + 1)) z j = r at *
      have e1 : N - 1 - z + 1 = (N - 1 - z) + 1 := rfl
      by_cases h0 : r = 0
      · subst h0
        rw [ite_eq_left rfl, Nat.sub_zero, Nat.mod_self, lift_zero hN h]
        congr 1; omega
      · rw [ite_eq_right h0, Nat.mod_eq_of_lt (a := N - r) (by omega)]
        have e2 : N - r = N - 1 - (r - 1) := by omega
        rw [e2, ih (r - 1) (by omega) (by omega)]
        congr 2
        obtain ⟨o, ho⟩ := isOrd_exists (r - 1)
        have h3 := isOrd_lt ho (c := k + 1) (by omega)
        have hO : Ord (2 ^ (k + 1)) (r - 1) o := by
          intro i; rw [row_same (by omega)]; exact ho i
        apply row_congr hO (w := z)
        · have : N - 1 - z + z + 1 = N := by omega
          rw [this]; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hk
        · have : 2 ^ (k + 1) - 1 - z + z + 1 = 2 ^ (k + 1) := by omega
          rw [this]; exact Nat.pow_dvd_pow 2 (by omega)

private theorem pow_dvd_order : ∀ k, 2 ^ k ≤ N → 2 ^ k ∣ N := by
  intro k
  induction k with
  | zero => intro _; exact Nat.one_dvd _
  | succ k ih =>
    intro hle
    have hp := Nat.two_pow_pos (k + 1)
    have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hr := lift_rows hN h (ih (by omega)) hle (2 ^ (k + 1) - 1) (by omega)
    have zero : row (2 ^ (k + 1)) (2 ^ (k + 1) - 1) (2 ^ (k + 1) - 1) = 0 := by
      rw [row_full _ _ (by omega)]; omega
    have hO : Ord (2 ^ (k + 1)) (2 ^ (k + 1) - 1) (k + 1) := by
      apply Ord.of_first zero
      intro j hj; rw [row_full _ _ (by omega)]; omega
    have h3 := hr (2 ^ (k + 1) - 1)
    have h4 := hr (2 ^ (k + 1) - 1 + N)
    have e : lift hN op (N - 1 - (2 ^ (k + 1) - 1)) (2 ^ (k + 1) - 1 + N + 1) =
        lift hN op (N - 1 - (2 ^ (k + 1) - 1)) (2 ^ (k + 1) - 1 + 1) := by
      unfold lift
      congr 2
      apply Fin.ext
      show (2 ^ (k + 1) - 1 + N + 1) % N = _
      rw [Nat.add_right_comm, Nat.add_mod_right]
    rw [e, h3, zero, Nat.sub_zero, Nat.mod_self] at h4
    have h5 := row_le (2 ^ (k + 1)) (2 ^ (k + 1) - 1) (2 ^ (k + 1) - 1 + N)
    have h6 : row (2 ^ (k + 1)) (2 ^ (k + 1) - 1) (2 ^ (k + 1) - 1 + N) = 0 := by
      apply Classical.byContradiction
      intro h7
      rw [Nat.mod_eq_of_lt (by omega)] at h4
      omega
    have h8 := (hO _).1 h6
    have h9 : 2 ^ (k + 1) - 1 + N + 1 = 2 ^ (k + 1) + N := by omega
    rw [h9] at h8
    exact (Nat.dvd_add_right (Nat.dvd_refl _)).1 h8

/-- The order of a cyclic left-distributive table is a power of two. -/
theorem CyclicLD.order : ∃ m, N = 2 ^ m := by
  have h1 : 2 ^ N.log2 ≤ N := Nat.log2_self_le (by omega)
  have h2 : N < 2 ^ (N.log2 + 1) := Nat.lt_log2_self
  obtain ⟨t, ht⟩ := pow_dvd_order hN h _ h1
  refine ⟨N.log2, ?_⟩
  rw [Nat.pow_succ] at h2
  rcases t with _ | _ | t
  · omega
  · omega
  · exfalso
    have : 2 ^ N.log2 * (t + 1 + 1) = 2 ^ N.log2 * t + 2 ^ N.log2 + 2 ^ N.log2 := by
      rw [Nat.mul_succ, Nat.mul_succ]
    omega

end

/-- **Order theorem**: a left-distributive operation on `N > 0` cyclic elements with
`a * 1 = a + 1` exists exactly when `N` is a power of two. -/
theorem cyclicLD_exists_iff {N : Nat} (hN : 0 < N) :
    (∃ op, CyclicLD N op) ↔ ∃ m, N = 2 ^ m := by
  constructor
  · rintro ⟨op, h⟩; exact h.order hN
  · rintro ⟨m, rfl⟩
    refine ⟨fun a b => ⟨laverMul m a.val b.val, laverMul_lt _ _ _⟩,
      fun a b c => Fin.ext (laverMul_leftDistrib _ _ _ _), ?_⟩
    intro a one h1
    show laverMul m a.val one.val = _
    have : laverMul m a.val (1 % 2 ^ m) = laverMul m a.val 1 := by
      rw [laverMul_eq, laverMul_eq, Nat.mod_mod]
    rw [h1, this, laverMul_one]

end LaverTablesTower
