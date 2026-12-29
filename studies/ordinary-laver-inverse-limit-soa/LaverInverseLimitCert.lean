import Init

/-!
# Ordinary Laver tables and maximal masks

Status **compiled_verified**. Target Lean v4.37.1. `lake build` exits 0 with
0 warnings. `leanchecker --fresh` exits 0 with 0 warnings. Axiom audit confirms
zero custom axioms (only standard `propext`, `Classical.choice`, `Quot.sound`).
159 theorems.

The sections Row through Definable adapt an earlier formal development of the
ordinary Laver inverse limit. Their proofs are carried over in dependency order,
with a separate namespace and without inter-file imports. The final sections add
bounded certificates, quantifier-free tests and the Yang–Baxter equation.

* `laverMul` uses ordinary residues, with zero at the end of the successor cycle.
* `dot` uses complement masks `2^m - 1 - a` for composition. The arguments of
  `dot` are neither ordinary row labels nor the negations of both arguments of `laverMul`.
* `laverMul_leftDistrib`, `laverMul_reduce`, `partition_lemma`, `partition_sound`
  and `partition_iff` are uniform in width.
* `Lim.add_iff` uses ordinary set digits. `Lim.rigid` concerns automorphisms.
  `Mem` in that section is interpreted on the inverse limit, where every
  number has a successor. Finite membership at the last digit requires the
  extra top cut. No formal statement about multiplication is made here.
-/

/-! ## Row -/

/-!
# Rows of Laver tables in complement form

`row M z j` is the `j`-th entry of the composition row of the element `M - 1 - z`,
written in complement form.  All rows are strictly decreasing until they hit `0`,
and then they restart.
-/
namespace LaverInverseLimitCert

/-- Fuelled recursion for the rows. -/
def rowAux (M : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, z, j =>
    Nat.rec z (fun _ s => if s = 0 then z else rowAux M f (s - 1) (M - 1 - z)) j

def row (M z j : Nat) : Nat := rowAux M (z + 1) z j

theorem rowAux_zero (M f z : Nat) : rowAux M (f + 1) z 0 = z := rfl

theorem rowAux_succ (M f z j : Nat) : rowAux M (f + 1) z (j + 1) =
    if rowAux M (f + 1) z j = 0 then z
    else rowAux M f (rowAux M (f + 1) z j - 1) (M - 1 - z) := rfl

theorem rowAux_le (M : Nat) : ∀ f z j, rowAux M f z j ≤ z := by
  intro f
  induction f with
  | zero => intro z j; exact Nat.zero_le _
  | succ f ih =>
    intro z j
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ihj =>
      rw [rowAux_succ]
      split
      · exact Nat.le_refl _
      · have := ih (rowAux M (f + 1) z j - 1) (M - 1 - z)
        omega

theorem rowAux_fuel (M : Nat) : ∀ f g z j, z < f → z < g → rowAux M f z j = rowAux M g z j := by
  intro f
  induction f with
  | zero => intro g z j h; omega
  | succ f ih =>
    intro g z j hf hg
    cases g with
    | zero => omega
    | succ g =>
      induction j with
      | zero => rfl
      | succ j ihj =>
        rw [rowAux_succ, rowAux_succ, ← ihj]
        split
        · rfl
        · have := rowAux_le M (f + 1) z j
          exact ih g _ _ (by omega) (by omega)

theorem row_zero (M z : Nat) : row M z 0 = z := rfl

theorem row_le (M z j : Nat) : row M z j ≤ z := rowAux_le _ _ _ _

theorem row_succ (M z j : Nat) : row M z (j + 1) =
    if row M z j = 0 then z else row M (row M z j - 1) (M - 1 - z) := by
  unfold row
  rw [rowAux_succ]
  split
  · rfl
  · have := rowAux_le M (z + 1) z j
    exact rowAux_fuel _ _ _ _ _ (by omega) (by omega)

theorem row_lt (M z j : Nat) (h : row M z j ≠ 0) : row M z (j + 1) < row M z j := by
  rw [row_succ, ite_eq_right h]
  have := row_le M (row M z j - 1) (M - 1 - z)
  omega

/-- A zero at position `p - 1` makes the row periodic with period `p`. -/
theorem row_periodic (M z p : Nat) (hp : 0 < p) (h : row M z (p - 1) = 0) :
    ∀ j, row M z (j + p) = row M z j := by
  intro j
  induction j with
  | zero =>
    have : 0 + p = (p - 1) + 1 := by omega
    rw [this, row_succ, ite_eq_left h, row_zero]
  | succ j ih =>
    have : j + 1 + p = (j + p) + 1 := by omega
    rw [this, row_succ, row_succ, ih]

theorem row_periodic_mul (M z p : Nat) (hp : 0 < p) (h : row M z (p - 1) = 0) (t j : Nat) :
    row M z (j + p * t) = row M z j := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, row_periodic M z p hp h, ih]

/-- The full mask counts down. -/
theorem row_full (M : Nat) : ∀ j, j < M → row M (M - 1) j = M - 1 - j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [row_succ, ih (by omega), ite_eq_right (by omega)]
    have : M - 1 - (M - 1) = 0 := by omega
    rw [this, row_zero]; omega

/-- `Ord M z o`: the zeros of the row of `z` sit exactly at the multiples of `2 ^ o`. -/
def Ord (M z o : Nat) : Prop := ∀ j, row M z j = 0 ↔ 2 ^ o ∣ j + 1

theorem Ord.period {M z o : Nat} (h : Ord M z o) (t j : Nat) :
    row M z (j + 2 ^ o * t) = row M z j := by
  have hp : 0 < 2 ^ o := Nat.two_pow_pos o
  apply row_periodic_mul M z (2 ^ o) hp
  rw [h]; exact ⟨1, by omega⟩

theorem Ord.of_first {M z o : Nat} (h0 : row M z (2 ^ o - 1) = 0)
    (h1 : ∀ j, j < 2 ^ o - 1 → row M z j ≠ 0) : Ord M z o := by
  have hp : 0 < 2 ^ o := Nat.two_pow_pos o
  intro j
  have e : row M z j = row M z (j % 2 ^ o) := by
    have := row_periodic_mul M z (2 ^ o) hp h0 (j / 2 ^ o) (j % 2 ^ o)
    rw [Nat.mod_add_div] at this; exact this
  have hl := Nat.mod_lt j hp
  have hd := Nat.div_add_mod j (2 ^ o)
  rw [e]
  constructor
  · intro hz
    have : j % 2 ^ o = 2 ^ o - 1 := by
      rcases Nat.lt_or_ge (j % 2 ^ o) (2 ^ o - 1) with h | h
      · exact absurd hz (h1 _ h)
      · omega
    exact ⟨j / 2 ^ o + 1, by rw [Nat.mul_add]; omega⟩
  · rintro ⟨t, ht⟩
    have : j % 2 ^ o = 2 ^ o - 1 := by
      cases t with
      | zero => omega
      | succ t =>
        have h2 : j = (2 ^ o - 1) + 2 ^ o * t := by rw [Nat.mul_succ] at ht; omega
        rw [h2, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
    rw [this]; exact h0

/-- Statement of the width induction. -/
def Good (m : Nat) : Prop := ∀ z, z < 2 ^ m → ∃ o, o ≤ m ∧ Ord (2 ^ m) z o

theorem Good.shift {m : Nat} (h : Good m) {z : Nat} (hz : z < 2 ^ m) (j : Nat) :
    row (2 ^ m) z (j + 2 ^ m) = row (2 ^ m) z j := by
  obtain ⟨o, ho, hO⟩ := h z hz
  have : 2 ^ m = 2 ^ o * 2 ^ (m - o) := by rw [← Nat.pow_add]; congr 1; omega
  have h2 := hO.period (2 ^ (m - o)) j
  rw [← this] at h2; exact h2

/-- Rows do not depend on the ambient width. -/
theorem row_widen {m : Nat} (h : Good m) : ∀ z, z < 2 ^ m → ∀ j,
    row (2 ^ (m + 1)) z j = row (2 ^ m) z j := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz j
    induction j with
    | zero => rfl
    | succ j ihj =>
      rw [row_succ, row_succ, ihj]
      split
      · rfl
      · have hl := row_le (2 ^ m) z j
        have e : 2 ^ (m + 1) - 1 - z = (2 ^ m - 1 - z) + 2 ^ m := by
          rw [Nat.pow_succ]; omega
        rw [e, ih _ (by omega) (by omega), h.shift (by omega)]

/-- Reduction modulo `2 ^ m` of the rows of width `m + 1`. -/
theorem row_reduce {m : Nat} (h : Good m) : ∀ z0, z0 < 2 ^ m → ∀ j,
    row (2 ^ (m + 1)) (2 ^ m + z0) j % 2 ^ m = row (2 ^ m) z0 j := by
  have hM : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
  have hpos := Nat.two_pow_pos m
  intro z0
  induction z0 using Nat.strongRecOn with
  | ind z0 ih =>
    intro hz j
    induction j with
    | zero => rw [row_zero, row_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hz]
    | succ j ihj =>
      have hl := row_le (2 ^ (m + 1)) (2 ^ m + z0) j
      have hl0 := row_le (2 ^ m) z0 j
      have e : 2 ^ (m + 1) - 1 - (2 ^ m + z0) = 2 ^ m - 1 - z0 := by omega
      rw [row_succ, row_succ, ← ihj, e]
      generalize hs : row (2 ^ (m + 1)) (2 ^ m + z0) j = s at *
      by_cases h0 : s = 0
      · subst h0; simp only [Nat.zero_mod, ite_true]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hz]
      · rw [ite_eq_right h0]
        by_cases h1 : s < 2 ^ m
        · rw [Nat.mod_eq_of_lt h1, ite_eq_right h0, row_widen h _ (by omega)]
          have := row_le (2 ^ m) (s - 1) (2 ^ m - 1 - z0)
          exact Nat.mod_eq_of_lt (by omega)
        · have hs2 : s % 2 ^ m = s - 2 ^ m := by
            rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          by_cases h2 : s = 2 ^ m
          · have : s % 2 ^ m = 0 := by omega
            rw [ite_eq_left this, h2, row_widen h _ (by omega), row_full _ _ (by omega)]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [ite_eq_right (by omega), hs2]
            have e2 : s - 1 = 2 ^ m + (s - 2 ^ m - 1) := by omega
            rw [e2, ih _ (by omega) (by omega)]

theorem good_all : ∀ m, Good m := by
  intro m
  induction m with
  | zero =>
    intro z hz
    have : z = 0 := by simpa using hz
    subst this
    refine ⟨0, Nat.le_refl _, ?_⟩
    apply Ord.of_first
    · rfl
    · intro j hj; simp at hj
  | succ m h =>
    have hM : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    intro z hz
    by_cases hlt : z < 2 ^ m
    · obtain ⟨o, ho, hO⟩ := h z hlt
      refine ⟨o, by omega, ?_⟩
      intro j; rw [row_widen h z hlt]; exact hO j
    · obtain ⟨z0, rfl⟩ : ∃ z0, z = 2 ^ m + z0 := ⟨z - 2 ^ m, by omega⟩
      have hz0 : z0 < 2 ^ m := by omega
      obtain ⟨o, ho, hO⟩ := h z0 hz0
      have hp := Nat.two_pow_pos o
      have red := row_reduce h z0 hz0
      have dvd : ∀ j, row (2 ^ (m + 1)) (2 ^ m + z0) j = 0 → 2 ^ o ∣ j + 1 := by
        intro j hj; rw [← hO, ← red j, hj]; exact Nat.zero_mod _
      have small : ∀ j, j < 2 ^ o - 1 → row (2 ^ (m + 1)) (2 ^ m + z0) j ≠ 0 := by
        intro j hj h0
        have := Nat.le_of_dvd (by omega) (dvd j h0); omega
      by_cases hc : row (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1) = 0
      · exact ⟨o, by omega, Ord.of_first hc small⟩
      · refine ⟨o + 1, by omega, ?_⟩
        have ho2 : 2 ^ (o + 1) = 2 ^ o + 2 ^ o := by rw [Nat.pow_succ]; omega
        have hr := red (2 ^ o - 1)
        rw [(hO (2 ^ o - 1)).2 ⟨1, by omega⟩] at hr
        have hl := row_le (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1)
        have hv : row (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1) = 2 ^ m := by
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hr
          have ht2 : t = 1 := by
            rcases t with _ | _ | t
            · omega
            · rfl
            · exfalso
              have : 2 ^ m * (t + 1 + 1) = 2 ^ m * t + 2 ^ m + 2 ^ m := by
                rw [Nat.mul_succ, Nat.mul_succ]
              omega
          rw [ht, ht2, Nat.mul_one]
        have nz : ∀ j, j < 2 ^ (o + 1) - 1 → row (2 ^ (m + 1)) (2 ^ m + z0) j ≠ 0 := by
          intro j hj h0
          obtain ⟨t, ht⟩ := dvd j h0
          have : t = 1 := by
            rcases t with _ | _ | t
            · omega
            · rfl
            · exfalso
              have : 2 ^ o * (t + 1 + 1) = 2 ^ o * t + 2 ^ o + 2 ^ o := by
                rw [Nat.mul_succ, Nat.mul_succ]
              omega
          subst this
          have : j = 2 ^ o - 1 := by omega
          subst this; exact hc h0
        have below : ∀ i, i < 2 ^ o →
            row (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1 + i + 1) < 2 ^ m := by
          intro i
          induction i with
          | zero =>
            intro _
            have := row_lt (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1) hc
            rw [hv] at this; exact this
          | succ i ihi =>
            intro hi
            have a := ihi (by omega)
            have b := row_lt (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1 + i + 1) (nz _ (by omega))
            have : 2 ^ o - 1 + (i + 1) + 1 = 2 ^ o - 1 + i + 1 + 1 := by omega
            rw [this]; omega
        apply Ord.of_first _ nz
        have a := below (2 ^ o - 1) (by omega)
        have e : 2 ^ o - 1 + (2 ^ o - 1) + 1 = 2 ^ (o + 1) - 1 := by omega
        rw [e] at a
        have b := red (2 ^ (o + 1) - 1)
        rw [(hO (2 ^ (o + 1) - 1)).2 ⟨2, by omega⟩, Nat.mod_eq_of_lt a] at b
        exact b

end LaverInverseLimitCert

/-! ## Table -/


/-!
# The composition product on masks, and the finite Laver tables

`dot z w` is composition in complement form.  It does not depend on the width.
Its associativity gives left distributivity of every finite Laver table.
-/
namespace LaverInverseLimitCert

/-- Composition in complement form. -/
def dot (z w : Nat) : Nat := row (2 ^ z) z (2 ^ z - 1 - w % 2 ^ z)

/-- `2 ^ o` is the exact period of `dot z`. -/
def IsOrd (z o : Nat) : Prop := Ord (2 ^ z) z o

theorem row_wide {m z : Nat} (hz : z < 2 ^ m) (d j : Nat) :
    row (2 ^ (m + d)) z j = row (2 ^ m) z j := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have : 2 ^ m ≤ 2 ^ (m + d) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← Nat.add_assoc, row_widen (good_all _) z (by omega), ih]

theorem row_same {m z : Nat} (hz : z < 2 ^ m) (j : Nat) :
    row (2 ^ m) z j = row (2 ^ z) z j := by
  rw [← row_wide hz z j, Nat.add_comm, row_wide Nat.lt_two_pow_self]

theorem isOrd_exists (z : Nat) : ∃ o, IsOrd z o := by
  obtain ⟨o, _, h⟩ := good_all z z Nat.lt_two_pow_self
  exact ⟨o, h⟩

theorem isOrd_le {z o m : Nat} (h : IsOrd z o) (hz : z < 2 ^ m) : o ≤ m := by
  obtain ⟨o', ho', h'⟩ := good_all m z hz
  have hp := Nat.two_pow_pos o'
  have h1 := (h' (2 ^ o' - 1)).2 ⟨1, by omega⟩
  rw [row_same hz] at h1
  have h2 := Nat.le_of_dvd (by omega) ((h _).1 h1)
  have h3 : 2 ^ o ≤ 2 ^ o' := by omega
  exact Nat.le_trans ((Nat.pow_le_pow_iff_right (by omega)).1 h3) ho'

theorem row_congr {M z o : Nat} (h : Ord M z o) {j k w : Nat}
    (hj : 2 ^ o ∣ j + w + 1) (hk : 2 ^ o ∣ k + w + 1) : row M z j = row M z k := by
  rcases Nat.le_total j k with hle | hle
  · have hd := Nat.dvd_sub hk hj
    obtain ⟨t, ht⟩ := hd
    have : k = j + 2 ^ o * t := by omega
    rw [this, h.period]
  · have hd := Nat.dvd_sub hj hk
    obtain ⟨t, ht⟩ := hd
    have : j = k + 2 ^ o * t := by omega
    rw [this, h.period]

theorem dvd_index (m w : Nat) : 2 ^ m ∣ (2 ^ m - 1 - w % 2 ^ m) + w + 1 := by
  have hp := Nat.two_pow_pos m
  have h1 := Nat.mod_lt w hp
  have h2 := Nat.div_add_mod w (2 ^ m)
  exact ⟨w / 2 ^ m + 1, by rw [Nat.mul_add]; omega⟩

theorem row_eq_dot {m z j w : Nat} (hz : z < 2 ^ m) (h : 2 ^ m ∣ j + w + 1) :
    row (2 ^ m) z j = dot z w := by
  obtain ⟨o, ho⟩ := isOrd_exists z
  rw [row_same hz]
  have h1 := isOrd_le ho hz
  have h2 := isOrd_le ho Nat.lt_two_pow_self
  exact row_congr ho (Nat.dvd_trans (Nat.pow_dvd_pow 2 h1) h)
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 h2) (dvd_index z w))

theorem IsOrd.zero_iff {z o : Nat} (h : IsOrd z o) (w : Nat) : dot z w = 0 ↔ 2 ^ o ∣ w := by
  unfold dot
  rw [h]
  have h2 := Nat.pow_dvd_pow 2 (isOrd_le h Nat.lt_two_pow_self)
  have h1 := Nat.dvd_trans h2 (dvd_index z w)
  rw [Nat.add_right_comm] at h1
  constructor
  · intro h3; exact (Nat.dvd_add_right h3).1 h1
  · intro h3; exact (Nat.dvd_add_left h3).1 h1

theorem IsOrd.congr {z o : Nat} (h : IsOrd z o) {w w' : Nat} (e : w % 2 ^ o = w' % 2 ^ o) :
    dot z w = dot z w' := by
  have h2 := Nat.pow_dvd_pow 2 (isOrd_le h Nat.lt_two_pow_self)
  have h1 := Nat.dvd_trans h2 (dvd_index z w)
  have h3 := Nat.dvd_trans h2 (dvd_index z w')
  apply row_congr h h1
  have a := Nat.div_add_mod w (2 ^ o)
  have b := Nat.div_add_mod w' (2 ^ o)
  have c : 2 ^ o ∣ (2 ^ z - 1 - w' % 2 ^ z) + w' % 2 ^ o + 1 := by
    have : (2 ^ z - 1 - w' % 2 ^ z) + w' + 1 =
      ((2 ^ z - 1 - w' % 2 ^ z) + w' % 2 ^ o + 1) + 2 ^ o * (w' / 2 ^ o) := by omega
    rw [this] at h3
    exact (Nat.dvd_add_left (Nat.dvd_mul_right _ _)).1 h3
  have : (2 ^ z - 1 - w' % 2 ^ z) + w + 1 =
      ((2 ^ z - 1 - w' % 2 ^ z) + w' % 2 ^ o + 1) + 2 ^ o * (w / 2 ^ o) := by omega
  rw [this]
  exact Nat.dvd_add c (Nat.dvd_mul_right _ _)

theorem IsOrd.unique {z o o' : Nat} (h : IsOrd z o) (h' : IsOrd z o') : o = o' := by
  have h1 := (h'.zero_iff (2 ^ o)).1 ((h.zero_iff _).2 (Nat.dvd_refl _))
  have h2 := (h.zero_iff (2 ^ o')).1 ((h'.zero_iff _).2 (Nat.dvd_refl _))
  have h3 := Nat.dvd_antisymm h1 h2
  exact ((Nat.pow_right_inj (by omega)).1 h3).symm

theorem dot_le (z w : Nat) : dot z w ≤ z := row_le _ _ _

theorem dot_zero (z : Nat) : dot z 0 = 0 := by
  obtain ⟨o, h⟩ := isOrd_exists z
  exact (h.zero_iff 0).2 (Nat.dvd_zero _)

theorem zero_dot (w : Nat) : dot 0 w = 0 := Nat.le_zero.1 (dot_le 0 w)

theorem dot_congr {m z w w' : Nat} (hz : z < 2 ^ m) (e : w % 2 ^ m = w' % 2 ^ m) :
    dot z w = dot z w' := by
  obtain ⟨o, h⟩ := isOrd_exists z
  apply h.congr
  have h2 := Nat.pow_dvd_pow 2 (isOrd_le h hz)
  rw [← Nat.mod_mod_of_dvd w h2, ← Nat.mod_mod_of_dvd w' h2, e]

theorem dot_neg_one {m z : Nat} (hz : z < 2 ^ m) : dot z (2 ^ m - 1) = z := by
  have hp := Nat.two_pow_pos m
  rw [← row_eq_dot hz (j := 0) ⟨1, by omega⟩, row_zero]

/-- The defining recursion. -/
theorem dot_step (z w : Nat) :
    dot z w = if dot z (w + 1) = 0 then z else dot (dot z (w + 1) - 1) z := by
  obtain ⟨m, h1⟩ : ∃ m, z + w + 1 < 2 ^ m := ⟨_, Nat.lt_two_pow_self⟩
  have e1 : row (2 ^ m) z (2 ^ m - 1 - (w + 1)) = dot z (w + 1) :=
    row_eq_dot (by omega) ⟨1, by omega⟩
  have e2 : row (2 ^ m) z (2 ^ m - 1 - (w + 1) + 1) = dot z w :=
    row_eq_dot (by omega) ⟨1, by omega⟩
  rw [← e2, row_succ, e1]
  split
  · rfl
  · have := dot_le z (w + 1)
    exact row_eq_dot (by omega) ⟨1, by omega⟩

theorem dot_step_pos {z w : Nat} (h : dot z (w + 1) ≠ 0) :
    dot z w = dot (dot z (w + 1) - 1) z := by
  rw [dot_step, ite_eq_right h]

theorem dot_assoc : ∀ z w u, dot (dot z w) u = dot z (dot w u) := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ihz =>
  intro w
  induction w using Nat.strongRecOn with
  | ind w ihw =>
  intro u
  obtain ⟨B, hB⟩ : ∃ B, z + w + u < 2 ^ B := ⟨_, Nat.lt_two_pow_self⟩
  have key : ∀ j u, u + j + 1 = 2 ^ B → dot (dot z w) u = dot z (dot w u) := by
    intro j
    induction j with
    | zero =>
      intro u hu
      have : u = 2 ^ B - 1 := by omega
      have := dot_le z w
      subst u
      rw [dot_neg_one (by omega), dot_neg_one (by omega)]
    | succ j ihj =>
      intro u hu
      have ih := ihj (u + 1) (by omega)
      rw [dot_step (dot z w) u, dot_step w u, ih]
      by_cases hv : dot w (u + 1) = 0
      · rw [hv, dot_zero]; simp
      · rw [ite_eq_right hv]
        have hvl := dot_le w (u + 1)
        generalize dot w (u + 1) = v at *
        rw [← ihw (v - 1) (by omega) w]
        obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
        rw [Nat.add_sub_cancel, dot_step z v]
        split
        · rfl
        · have := dot_le z (v + 1)
          rw [ihz _ (by omega)]
  exact key (2 ^ B - 1 - u) u (by omega)

theorem dot_mod_top {m z0 : Nat} (hz : z0 < 2 ^ m) (w : Nat) :
    dot (2 ^ m + z0) w % 2 ^ m = dot z0 w := by
  have hM : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
  have h := dvd_index (m + 1) w
  rw [← row_eq_dot (m := m + 1) (by omega) h, row_reduce (good_all m) z0 hz]
  exact row_eq_dot hz (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h)

/-- Reduction modulo powers of two is a homomorphism in the left argument. -/
theorem dot_mod (m z w : Nat) : dot z w % 2 ^ m = dot (z % 2 ^ m) w := by
  have key : ∀ d z, z < 2 ^ (m + d) → dot z w % 2 ^ m = dot (z % 2 ^ m) w := by
    intro d
    induction d with
    | zero =>
      intro z hz
      have := dot_le z w
      rw [Nat.add_zero] at hz
      rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt (by omega)]
    | succ d ih =>
      intro z hz
      by_cases h : z < 2 ^ (m + d)
      · exact ih z h
      · have hM : 2 ^ (m + (d + 1)) = 2 ^ (m + d) + 2 ^ (m + d) := by
          rw [← Nat.add_assoc, Nat.pow_succ]; omega
        obtain ⟨z0, rfl⟩ : ∃ z0, z = 2 ^ (m + d) + z0 := ⟨z - 2 ^ (m + d), by omega⟩
        have hz0 : z0 < 2 ^ (m + d) := by omega
        have hd : 2 ^ m ∣ 2 ^ (m + d) := Nat.pow_dvd_pow 2 (by omega)
        rw [← Nat.mod_mod_of_dvd (dot _ w) hd, dot_mod_top hz0, ih z0 hz0]
        obtain ⟨t, ht⟩ := hd
        rw [ht, Nat.mul_add_mod]
  apply key z z
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))

theorem full_dot (m w : Nat) : dot (2 ^ m - 1) w = w % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have hl := Nat.mod_lt w hp
  rw [← row_eq_dot (m := m) (by omega) (dvd_index m w), row_full _ _ (by omega)]
  omega

/-! ### The finite tables -/

/-- The `m`-th Laver table on `{0, …, 2 ^ m - 1}`, with `0` standing for `2 ^ m`. -/
def laverMul (m a b : Nat) : Nat :=
  (2 ^ m - row (2 ^ m) (2 ^ m - 1 - a % 2 ^ m) ((b + (2 ^ m - 1)) % 2 ^ m)) % 2 ^ m

theorem laverMul_eq (m a b : Nat) :
    laverMul m a b = (2 ^ m - dot (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - b % 2 ^ m)) % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  unfold laverMul
  rw [row_eq_dot (by omega)]
  have hb := Nat.mod_lt b hp
  by_cases h : b % 2 ^ m = 0
  · have : (b + (2 ^ m - 1)) % 2 ^ m = 2 ^ m - 1 := by
      rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [this, h]; exact ⟨2, by omega⟩
  · have : (b + (2 ^ m - 1)) % 2 ^ m = b % 2 ^ m - 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 2 ^ m - 1) (by omega)]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [this]; exact ⟨1, by omega⟩

theorem laverMul_lt (m a b : Nat) : laverMul m a b < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)

theorem laverMul_one (m a : Nat) : laverMul m a 1 = (a + 1) % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have ha := Nat.mod_lt a hp
  have e : (1 + (2 ^ m - 1)) % 2 ^ m = 0 := by
    have : 1 + (2 ^ m - 1) = 2 ^ m := by omega
    rw [this, Nat.mod_self]
  unfold laverMul
  rw [e, row_zero, Nat.add_mod a 1]
  have : 2 ^ m - (2 ^ m - 1 - a % 2 ^ m) = a % 2 ^ m + 1 := by omega
  rw [this, Nat.add_mod (a % 2 ^ m) 1, Nat.mod_mod]

theorem laverMul_zero_left (m b : Nat) : laverMul m 0 b = b % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have hb := Nat.mod_lt b hp
  rw [laverMul_eq, Nat.zero_mod, Nat.sub_zero, full_dot]
  by_cases h : b % 2 ^ m = 0
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (a := 2 ^ m - b % 2 ^ m) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem laverMul_zero_right (m a : Nat) : laverMul m a 0 = 0 := by
  have hp := Nat.two_pow_pos m
  have : dot (2 ^ m - 1 - a % 2 ^ m) (2 ^ m) = dot (2 ^ m - 1 - a % 2 ^ m) 0 :=
    dot_congr (m := m) (by omega) (by rw [Nat.mod_self, Nat.zero_mod])
  rw [laverMul_eq, Nat.zero_mod, Nat.sub_zero, this, dot_zero, Nat.sub_zero, Nat.mod_self]

/-- Left distributivity of every finite Laver table. -/
theorem laverMul_leftDistrib (m a b c : Nat) :
    laverMul m a (laverMul m b c) = laverMul m (laverMul m a b) (laverMul m a c) := by
  have hp := Nat.two_pow_pos m
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  -- negation of a product
  have neg : ∀ x y, (2 ^ m - laverMul m x y % 2 ^ m) % 2 ^ m =
      dot (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m) % 2 ^ m := by
    intro x y
    have hl := dot_le (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m)
    rw [laverMul_eq]
    generalize dot (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m) = d at *
    rw [Nat.mod_mod]
    by_cases h : d = 0
    · rw [h, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (a := 2 ^ m - d) (by omega)]
      congr 1; omega
  rw [laverMul_eq m a, laverMul_eq m (laverMul m a b)]
  congr 2
  rw [dot_congr (m := m) (by omega) (neg b c)]
  have hl2 := Nat.mod_lt (laverMul m a b) hp
  rw [dot_congr (m := m) (by omega) (neg a c)]
  rw [← dot_assoc]
  have hstep := dot_step (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - 1 - b % 2 ^ m)
  have e : 2 ^ m - 1 - b % 2 ^ m + 1 = 2 ^ m - b % 2 ^ m := by omega
  rw [e] at hstep
  have hD := laverMul_eq m a b
  have hl := dot_le (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - b % 2 ^ m)
  rw [hstep]
  by_cases h : dot (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - b % 2 ^ m) = 0
  · rw [ite_eq_left h]
    rw [h, Nat.sub_zero, Nat.mod_self] at hD
    have hk := dot_le (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - c % 2 ^ m)
    rw [hD, Nat.zero_mod, Nat.sub_zero, full_dot]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [ite_eq_right h, dot_assoc]
    rw [Nat.mod_eq_of_lt (by omega)] at hD
    congr 1
    have hL : laverMul m a b % 2 ^ m =
        2 ^ m - dot (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - b % 2 ^ m) := by
      rw [hD]; exact Nat.mod_eq_of_lt (by omega)
    rw [hL]; omega

/-- Reduction `A_{m+1} → A_m` is a homomorphism. -/
theorem laverMul_reduce (m a b : Nat) :
    laverMul (m + 1) a b % 2 ^ m = laverMul m (a % 2 ^ m) (b % 2 ^ m) := by
  have hM : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
  have hp := Nat.two_pow_pos m
  have hd : 2 ^ m ∣ 2 ^ (m + 1) := Nat.pow_dvd_pow 2 (by omega)
  have cm : ∀ x, (2 ^ (m + 1) - 1 - x % 2 ^ (m + 1)) % 2 ^ m = 2 ^ m - 1 - x % 2 ^ m := by
    intro x
    have h1 := Nat.mod_lt x (Nat.two_pow_pos (m + 1))
    have h2 := Nat.mod_mod_of_dvd x hd
    generalize x % 2 ^ (m + 1) = y at *
    rw [← h2]
    have h3 := Nat.mod_lt y hp
    by_cases h : y < 2 ^ m
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · have : y % 2 ^ m = y - 2 ^ m := by
        rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  have sm : ∀ d, d ≤ 2 ^ (m + 1) → (2 ^ (m + 1) - d) % 2 ^ m = (2 ^ m - d % 2 ^ m) % 2 ^ m := by
    intro d hdl
    have h3 := Nat.mod_lt d hp
    have h4 := Nat.div_add_mod d (2 ^ m)
    have h5 : (2 ^ (m + 1) - d) + 2 ^ m * (d / 2 ^ m) = (2 ^ m - d % 2 ^ m) + 2 ^ m * 1 := by omega
    have h6 := congrArg (· % 2 ^ m) h5
    simpa [Nat.add_mul_mod_self_left] using h6
  have hk := dot_le (2 ^ (m + 1) - 1 - a % 2 ^ (m + 1)) (2 ^ (m + 1) - b % 2 ^ (m + 1))
  rw [laverMul_eq, laverMul_eq, Nat.mod_mod_of_dvd _ hd, sm _ (by omega), dot_mod, cm,
    Nat.mod_mod, Nat.mod_mod]
  congr 2
  apply dot_congr (m := m) (by omega)
  have h1 := Nat.mod_lt b (Nat.two_pow_pos (m + 1))
  rw [sm _ (by omega), Nat.mod_mod_of_dvd _ hd]

end LaverInverseLimitCert

/-! ## Absorb -/


/-!
# Period bounds

The key bound `absorb`: if `N` is a power of two dividing `c`, `X` has at most `N` ones and
`ρ < 2 ^ c - 1`, then the period of `2 ^ c * X + ρ` divides `2 ^ c`.
-/
namespace LaverInverseLimitCert

/-- Inclusion of binary masks. -/
def Sub (a b : Nat) : Prop := ∀ i, a.testBit i = true → b.testBit i = true

/-- `Pc n y`: the mask `y` has at most `n` ones. -/
inductive Pc : Nat → Nat → Prop
  | zero (n : Nat) : Pc n 0
  | top {n y M : Nat} : Pc n y → y < 2 ^ M → Pc (n + 1) (2 ^ M + y)

/-- The period of `y` divides `2 ^ n`. -/
def Lp (y n : Nat) : Prop := dot y (2 ^ n) = 0

theorem bit_iff (z i : Nat) : z.testBit i = true ↔ 2 ^ i ≤ z % 2 ^ (i + 1) := by
  have hp := Nat.two_pow_pos i
  have h1 : z % (2 ^ i * 2) / 2 ^ i = z / 2 ^ i % 2 := Nat.mod_mul_right_div_self ..
  have h2 := Nat.mod_lt z (Nat.two_pow_pos (i + 1))
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← h1, ← Nat.pow_succ]
  generalize z % 2 ^ (i + 1) = r at *
  rw [Nat.pow_succ] at h2
  constructor
  · intro h
    rcases Nat.lt_or_ge r (2 ^ i) with h3 | h3
    · rw [Nat.div_eq_of_lt h3] at h; omega
    · exact h3
  · intro h
    apply Nat.div_eq_of_lt_le <;> omega

theorem sub_dot (z w : Nat) : Sub (dot z w) z := by
  intro i h
  rw [bit_iff] at *
  rw [dot_mod] at h
  exact Nat.le_trans h (dot_le _ _)

theorem Sub.div {a b : Nat} (h : Sub a b) (c : Nat) : Sub (a / 2 ^ c) (b / 2 ^ c) := by
  intro i hi
  rw [Nat.testBit_div_two_pow] at *
  exact h _ hi

theorem Sub.mod {a b : Nat} (h : Sub a b) (c : Nat) : Sub (a % 2 ^ c) (b % 2 ^ c) := by
  intro i hi
  rw [Nat.testBit_mod_two_pow] at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨hi.1, h i hi.2⟩

theorem Sub.le {a b : Nat} (h : Sub a b) : a ≤ b := by
  have key : ∀ n, ∀ a b, a < 2 ^ n → b < 2 ^ n → Sub a b → a ≤ b := by
    intro n
    induction n with
    | zero => intro a b ha _ _; simp at ha; omega
    | succ n ih =>
      intro a b ha hb h
      have hp := Nat.two_pow_pos n
      have h1 := ih _ _ (Nat.mod_lt a hp) (Nat.mod_lt b hp) (h.mod n)
      have h2 := h n
      rw [bit_iff, bit_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
      rw [Nat.pow_succ] at ha hb
      by_cases h3 : 2 ^ n ≤ a
      · have h4 := h2 h3
        rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · by_cases h4 : 2 ^ n ≤ b
        · omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  obtain ⟨n, hn⟩ : ∃ n, a + b < 2 ^ n := ⟨_, Nat.lt_two_pow_self⟩
  exact key n a b (by omega) (by omega) h

theorem Sub.mod_le {a b : Nat} (h : Sub a b) (c : Nat) : a % 2 ^ c ≤ b % 2 ^ c := (h.mod c).le

theorem Sub.trans {a b c : Nat} (h : Sub a b) (h' : Sub b c) : Sub a c := fun i hi => h' i (h i hi)

theorem Pc.mono {n y : Nat} (h : Pc n y) : ∀ {k}, n ≤ k → Pc k y := by
  induction h with
  | zero n => intro k _; exact .zero k
  | top h hy ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .top (ih (by omega)) hy

theorem Pc.sub {n y : Nat} (h : Pc n y) : ∀ {y'}, Sub y' y → Pc n y' := by
  induction h with
  | zero n =>
    intro y' h
    have : y' = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases hi : y'.testBit i with
      | false => simp
      | true => have := h i hi; simp at this
    rw [this]; exact .zero n
  | @top n y M h hy ih =>
    intro y' hs
    have hp := Nat.two_pow_pos M
    have hM : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [Nat.pow_succ]; omega
    have hlt : y' < 2 ^ (M + 1) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      cases h1 : y'.testBit i with
      | false => rfl
      | true =>
        have h2 := hs i h1
        have : 2 ^ (M + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
        rw [Nat.testBit_lt_two_pow (by omega)] at h2
        exact absurd h2 (by simp)
    have hsub : Sub (y' % 2 ^ M) y := by
      intro i hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have h2 := hs i hi.2
      have h3 : (2 ^ M + y) % 2 ^ M = y := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hy]
      rw [← h3, Nat.testBit_mod_two_pow]
      simp [hi.1, h2]
    have hr := ih hsub
    by_cases hc : y' < 2 ^ M
    · rw [Nat.mod_eq_of_lt hc] at hr; exact hr.mono (by omega)
    · have : y' % 2 ^ M = y' - 2 ^ M := by
        rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [this] at hr
      have h4 : y' = 2 ^ M + (y' - 2 ^ M) := by omega
      rw [h4]; exact .top hr (by omega)

theorem Pc.of_lt : ∀ c {y}, y < 2 ^ c → Pc c y := by
  intro c
  induction c with
  | zero => intro y h; have : y = 0 := by simpa using h
            subst this; exact .zero 0
  | succ c ih =>
    intro y h
    by_cases hc : y < 2 ^ c
    · exact (ih hc).mono (by omega)
    · rw [Nat.pow_succ] at h
      have h4 : y = 2 ^ c + (y - 2 ^ c) := by omega
      rw [h4]; exact .top (ih (by omega)) (by omega)

theorem Pc.of_not_full : ∀ c {y}, y < 2 ^ (c + 1) - 1 → Pc c y := by
  intro c
  induction c with
  | zero => intro y h; have : y = 0 := by simp at h; exact h
            subst this; exact .zero 0
  | succ c ih =>
    intro y h
    by_cases hc : y < 2 ^ (c + 1)
    · exact Pc.of_lt _ hc
    · rw [Nat.pow_succ] at h
      have h4 : y = 2 ^ (c + 1) + (y - 2 ^ (c + 1)) := by omega
      rw [h4]; exact .top (ih (by omega)) (by omega)

theorem Pc.shift {n y : Nat} (h : Pc n y) (r : Nat) : Pc n (2 ^ r * y) := by
  induction h with
  | zero n => exact .zero n
  | top h hy ih =>
    rw [Nat.mul_add, ← Nat.pow_add]
    refine .top ih ?_
    rw [Nat.pow_add]
    exact (Nat.mul_lt_mul_left (Nat.two_pow_pos r)).2 hy

/-! ### Periods -/

theorem Lp.le {y n o : Nat} (h : Lp y n) (ho : IsOrd y o) : o ≤ n := by
  have := (ho.zero_iff _).1 h
  exact (Nat.pow_dvd_pow_iff_le_right (by omega)).1 this

theorem Lp.congr {y n w w' : Nat} (h : Lp y n) (e : w % 2 ^ n = w' % 2 ^ n) :
    dot y w = dot y w' := by
  obtain ⟨o, ho⟩ := isOrd_exists y
  have h2 := Nat.pow_dvd_pow 2 (h.le ho)
  apply ho.congr
  rw [← Nat.mod_mod_of_dvd w h2, ← Nat.mod_mod_of_dvd w' h2, e]

theorem Lp.mul {y n : Nat} (h : Lp y n) (t : Nat) : dot y (2 ^ n * t) = 0 := by
  rw [h.congr (w' := 0) (by rw [Nat.mul_mod_right, Nat.zero_mod]), dot_zero]

theorem Lp.mono {y n k : Nat} (h : Lp y n) (hk : n ≤ k) : Lp y k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = n + d := ⟨k - n, by omega⟩
  show dot y (2 ^ (n + d)) = 0
  rw [Nat.pow_add]; exact h.mul _

theorem Lp.neg_one {y n : Nat} (h : Lp y n) : dot y (2 ^ n - 1) = y := by
  have h1 : y < 2 ^ (n + y) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 := dot_neg_one h1
  have hp := Nat.two_pow_pos n
  have hq := Nat.two_pow_pos y
  have h3 : 2 ^ (n + y) - 1 = (2 ^ n - 1) + 2 ^ n * (2 ^ y - 1) := by
    rw [Nat.pow_add, Nat.mul_sub, Nat.mul_one]
    have : 2 ^ n * 1 ≤ 2 ^ n * 2 ^ y := Nat.mul_le_mul_left _ hq
    omega
  rw [h3] at h2
  rw [← h.congr (w := (2 ^ n - 1) + 2 ^ n * (2 ^ y - 1)) (by rw [Nat.add_mul_mod_self_left])]
  exact h2

theorem dot_down {z a b : Nat} (i : Nat) (h : dot z (a + i) = dot z (b + i)) :
    dot z a = dot z b := by
  induction i with
  | zero => exact h
  | succ i ih =>
    apply ih
    rw [dot_step z (a + i), dot_step z (b + i)]
    have : dot z (a + i + 1) = dot z (b + i + 1) := h
    rw [this]

/-- Adding a top bit at most doubles the period. -/
theorem Lp.top {n y M : Nat} (h : Lp y n) (hy : y < 2 ^ M) : Lp (2 ^ M + y) (n + 1) := by
  have hv : ∀ t, dot (2 ^ M + y) (2 ^ n * t) = 0 ∨ dot (2 ^ M + y) (2 ^ n * t) = 2 ^ M := by
    intro t
    have h1 := dot_mod_top hy (2 ^ n * t)
    rw [h.mul] at h1
    have h2 := dot_le (2 ^ M + y) (2 ^ n * t)
    obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero h1
    rcases s with _ | _ | s
    · left; rw [hs, Nat.mul_zero]
    · right; rw [hs, Nat.zero_add, Nat.mul_one]
    · exfalso
      have : 2 ^ M * (s + 1 + 1) = 2 ^ M * s + 2 ^ M + 2 ^ M := by
        rw [Nat.mul_succ, Nat.mul_succ]
      omega
  rcases hv 1 with h1 | h1
  · rw [Nat.mul_one] at h1; exact Lp.mono (n := n) h1 (by omega)
  · rcases hv 2 with h2 | h2
    · show dot _ _ = 0
      rw [Nat.pow_succ]; exact h2
    · exfalso
      have h3 : dot (2 ^ M + y) (0 + 2 ^ n) = dot (2 ^ M + y) (2 ^ n + 2 ^ n) := by
        rw [Nat.zero_add]
        rw [Nat.mul_one] at h1; rw [h1, ← Nat.mul_two, h2]
      have h4 := dot_down _ h3
      rw [dot_zero] at h4
      rw [Nat.mul_one] at h1
      have := Nat.two_pow_pos M
      omega

theorem Lp.zero (n : Nat) : Lp 0 n := zero_dot _

theorem Pc.lp {n y : Nat} (h : Pc n y) : Lp y n := by
  induction h with
  | zero n => exact Lp.zero n
  | top _ hy ih => exact ih.top hy

theorem Pc.lp_add {n X : Nat} (h : Pc n X) {ρ c r : Nat} (hρ : ρ < 2 ^ c) (hr : Lp ρ r) :
    Lp (2 ^ c * X + ρ) (r + n) := by
  induction h with
  | zero n => rw [Nat.mul_zero, Nat.zero_add]; exact hr.mono (by omega)
  | @top n y M h hy ih =>
    have e : 2 ^ c * (2 ^ M + y) + ρ = 2 ^ (c + M) + (2 ^ c * y + ρ) := by
      rw [Nat.mul_add, Nat.pow_add]; omega
    rw [e]
    apply Lp.top ih
    have : 2 ^ c * (y + 1) ≤ 2 ^ c * 2 ^ M := Nat.mul_le_mul_left _ hy
    rw [Nat.mul_add] at this
    rw [Nat.pow_add]; omega

end LaverInverseLimitCert

/-! ## Shift -/


/-!
# The shift formula and the absorption theorem
-/
namespace LaverInverseLimitCert

/-- Hypothesis of the shift formula: every submask of `X`, placed above `c` low bits which
are not all one, has period dividing `2 ^ c`. -/
def Hyp (X c : Nat) : Prop :=
  ∀ X', Sub X' X → ∀ ρ, ρ < 2 ^ c - 1 → Lp (2 ^ c * X' + ρ) c

theorem Hyp.sub {X c Y : Nat} (h : Hyp X c) (hs : Sub Y X) : Hyp Y c :=
  fun X' h' => h X' (h'.trans hs)

/-- One low cycle of the row of `2 ^ c * X + (2 ^ c - 1)`. -/
theorem cycle {x X c : Nat} (hx : Hyp X c) {Y : Nat} (hY : Sub Y X)
    {u : Nat} (h0 : dot (2 ^ c * X + (2 ^ c - 1)) (u + (2 ^ c - 1)) = 2 ^ c * Y + (2 ^ c - 1))
    (hx' : x = 2 ^ c * X + (2 ^ c - 1)) :
    ∀ j, j ≤ 2 ^ c - 1 → dot x (u + (2 ^ c - 1 - j)) = 2 ^ c * Y + (2 ^ c - 1 - j) := by
  subst hx'
  have hp := Nat.two_pow_pos c
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have e : u + (2 ^ c - 1 - j) = u + (2 ^ c - 1 - (j + 1)) + 1 := by omega
    rw [e] at h1
    rw [dot_step_pos (by omega), h1]
    have hl := hx Y hY (2 ^ c - 1 - (j + 1)) (by omega)
    have e2 : 2 ^ c * Y + (2 ^ c - 1 - j) - 1 = 2 ^ c * Y + (2 ^ c - 1 - (j + 1)) := by omega
    rw [e2, hl.congr (w' := 2 ^ c - 1) (by rw [Nat.mul_add_mod]), hl.neg_one]

theorem lt_big (a b : Nat) : a < 2 ^ (b + a) :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))

theorem big_index (c B : Nat) : 2 ^ (c + B) - 1 = 2 ^ c * (2 ^ B - 1) + (2 ^ c - 1) := by
  have hp := Nat.two_pow_pos c
  have hq := Nat.two_pow_pos B
  have : 2 ^ c * 1 ≤ 2 ^ c * 2 ^ B := Nat.mul_le_mul_left _ hq
  rw [Nat.pow_add, Nat.mul_sub, Nat.mul_one]
  omega

theorem mul_full_lt {c X B : Nat} (h : X < 2 ^ B) : 2 ^ c * X + (2 ^ c - 1) < 2 ^ (c + B) := by
  have hp := Nat.two_pow_pos c
  have : 2 ^ c * (X + 1) ≤ 2 ^ c * 2 ^ B := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add] at this
  rw [Nat.pow_add]; omega

/-- After the first low cycle the low bits are gone. -/
theorem first_cycle {X c B : Nat} (hx : Hyp X c) (hB : X < 2 ^ B) :
    dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * (2 ^ B - 1)) = 2 ^ c * X := by
  have h0 := dot_neg_one (mul_full_lt (c := c) hB)
  rw [big_index] at h0
  have := cycle hx (fun _ h => h) h0 rfl (2 ^ c - 1) (Nat.le_refl _)
  simpa using this

/-- The shift formula. -/
theorem shift_formula {X c : Nat} (hx : Hyp X c) (i i' : Nat) (hi : i' < 2 ^ c) :
    dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + i') = dot (2 ^ c * X) i + i' := by
  have hp := Nat.two_pow_pos c
  -- entries of the row of `2 ^ c * X`
  have ent : ∀ i, ∃ Y, dot (2 ^ c * X) i = 2 ^ c * Y ∧ Sub Y X := by
    intro i
    have h1 := dot_mod c (2 ^ c * X) i
    rw [Nat.mul_mod_right, zero_dot] at h1
    obtain ⟨Y, hY⟩ := Nat.dvd_of_mod_eq_zero h1
    refine ⟨Y, hY, ?_⟩
    have h2 := (sub_dot (2 ^ c * X) i).div c
    rwa [hY, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp] at h2
  -- it is enough to know the top of each low cycle
  have fill : ∀ i, dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + (2 ^ c - 1)) =
      dot (2 ^ c * X) i + (2 ^ c - 1) → ∀ i', i' < 2 ^ c →
      dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + i') = dot (2 ^ c * X) i + i' := by
    intro i h i' hi'
    obtain ⟨Y, hY, hs⟩ := ent i
    rw [hY] at h ⊢
    have := cycle hx hs h rfl (2 ^ c - 1 - i') (by omega)
    have e : 2 ^ c - 1 - (2 ^ c - 1 - i') = i' := by omega
    rwa [e] at this
  obtain ⟨B, hB⟩ : ∃ B, 2 ^ c * X + i < 2 ^ B := ⟨_, Nat.lt_two_pow_self⟩
  have hXB : X < 2 ^ B := by
    have : 1 * X ≤ 2 ^ c * X := Nat.mul_le_mul_right _ hp
    omega
  have top : ∀ j i, i + j + 1 = 2 ^ B →
      dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + (2 ^ c - 1)) =
      dot (2 ^ c * X) i + (2 ^ c - 1) := by
    intro j
    induction j with
    | zero =>
      intro i hi
      have : i = 2 ^ B - 1 := by omega
      subst this
      rw [← big_index, dot_neg_one (mul_full_lt hXB), dot_neg_one (by omega)]
    | succ j ih =>
      intro i hi
      have h1 := fill (i + 1) (ih (i + 1) (by omega)) 0 hp
      have e : 2 ^ c * (i + 1) + 0 = 2 ^ c * i + (2 ^ c - 1) + 1 := by
        rw [Nat.mul_add]; omega
      rw [e] at h1
      simp only [Nat.add_zero] at h1
      have s1 := dot_step (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + (2 ^ c - 1))
      have s2 := dot_step (2 ^ c * X) i
      rw [h1] at s1
      by_cases hz : dot (2 ^ c * X) (i + 1) = 0
      · rw [ite_eq_left hz] at s1 s2
        rw [s1, s2]
      · rw [ite_eq_right hz] at s1 s2
        rw [s1, s2]
        have hR := sub_dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + (2 ^ c - 1))
        rw [s1] at hR
        obtain ⟨Y, hY, _⟩ := ent (i + 1)
        rw [hY] at hz hR ⊢
        have hY0 : Y ≠ 0 := by intro h; rw [h] at hz; exact hz rfl
        have eG : 2 ^ c * Y - 1 = 2 ^ c * (Y - 1) + (2 ^ c - 1) := by
          obtain ⟨Y', rfl⟩ : ∃ Y', Y = Y' + 1 := ⟨Y - 1, by omega⟩
          rw [Nat.mul_add, Nat.add_sub_cancel]; omega
        -- the low bits of the next top entry are all one
        have hmod : dot (2 ^ c * Y - 1) (2 ^ c * X + (2 ^ c - 1)) % 2 ^ c = 2 ^ c - 1 := by
          rw [dot_mod, eG, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), full_dot,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hdiv := Nat.div_add_mod (dot (2 ^ c * Y - 1) (2 ^ c * X + (2 ^ c - 1))) (2 ^ c)
        rw [hmod] at hdiv
        have hT := hR.div c
        have eX : (2 ^ c * X + (2 ^ c - 1)) / 2 ^ c = X := by
          rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [eX] at hT
        generalize dot (2 ^ c * Y - 1) (2 ^ c * X + (2 ^ c - 1)) / 2 ^ c = T at *
        obtain ⟨D, hD⟩ : ∃ D, T + X < 2 ^ D := ⟨_, Nat.lt_two_pow_self⟩
        have f1 := first_cycle (hx.sub hT) (B := D) (by omega)
        have f2 := first_cycle hx (B := D) (by omega)
        have f3 := dot_assoc (2 ^ c * Y - 1) (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * (2 ^ D - 1))
        rw [f2, ← hdiv, f1] at f3
        rw [← hdiv, f3]
  exact fill i (top (2 ^ B - 1 - i) i (by omega)) i' hi

end LaverInverseLimitCert

/-! ## Bound -/


namespace LaverInverseLimitCert

theorem odd_part {r e : Nat} (h : ¬ 2 ^ e ∣ r) : ∃ f q, f < e ∧ r = 2 ^ f * (2 * q + 1) := by
  induction e with
  | zero => exact absurd (Nat.one_dvd r) h
  | succ e ih =>
    by_cases h1 : 2 ^ e ∣ r
    · obtain ⟨t, ht⟩ := h1
      refine ⟨e, t / 2, by omega, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
      · exfalso; apply h
        exact ⟨t / 2, by rw [Nat.pow_succ, Nat.mul_assoc, ht]; congr 1; omega⟩
      · rw [ht]; congr 1; omega
    · obtain ⟨f, q, hf, hq⟩ := ih h1
      exact ⟨f, q, by omega, hq⟩

theorem isOrd_lt {ρ r c : Nat} (h : IsOrd ρ r) (hρ : ρ < 2 ^ c - 1) : r < c := by
  cases c with
  | zero => simp at hρ
  | succ c => have := (Pc.of_not_full c hρ).lp.le h; omega

def AbsorbAt (c : Nat) : Prop := ∀ e X, Pc (2 ^ e) X → 2 ^ e ∣ c → ∀ ρ, ρ < 2 ^ c - 1 →
  Lp (2 ^ c * X + ρ) c

theorem AbsorbAt.hyp {c e X : Nat} (h : AbsorbAt c) (hX : Pc (2 ^ e) X) (hc : 2 ^ e ∣ c) :
    Hyp X c := fun X' hs ρ hρ => h e X' (hX.sub hs) hc ρ hρ

/-- A multiplier moving `2 ^ r` to `2 ^ (r + 2 ^ f)`. -/
theorem multiplier {c f q : Nat} (ih : ∀ c', c' < c → AbsorbAt c')
    (hr : 2 ^ f * (2 * q + 1) < c) :
    ∃ w, dot w (2 ^ (2 ^ f * (2 * q + 1))) = 2 ^ (2 ^ f * (2 * q + 1) + 2 ^ f) ∧
      ¬ 2 ^ (2 ^ f * (2 * q + 1)) ∣ w + 1 := by
  have hk := Nat.two_pow_pos f
  have hc0 : 2 ^ f * (2 * q + 1) = 2 ^ (f + 1) * q + 2 ^ f := by
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  generalize hrr : 2 ^ f * (2 * q + 1) = r at *
  generalize hcc : 2 ^ (f + 1) * q = c0 at *
  generalize hkk : 2 ^ f = k at *
  have hY : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have hkp : k < 2 ^ k := Nat.lt_two_pow_self
  have rowY : ∀ j v, v + j = 2 ^ (k + 1) - 1 →
      dot (2 ^ r * (2 ^ (k + 1) - 1)) v = 2 ^ r * v := by
    intro j
    induction j with
    | zero =>
      intro v hv
      have : v = 2 ^ (k + 1) - 1 := by omega
      subst this
      exact ((Pc.of_lt (k + 1) (by omega)).shift r).lp.neg_one
    | succ j ihj =>
      intro v hv
      have h1 := ihj (v + 1) (by omega)
      have hrp := Nat.two_pow_pos r
      have hne : 2 ^ r * (v + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      rw [dot_step_pos (by omega), h1]
      have e1 : 2 ^ r * (v + 1) - 1 = 2 ^ r * v + (2 ^ r - 1) := by rw [Nat.mul_add]; omega
      have hH : Hyp v r := (ih r hr).hyp (e := f) (by rw [hkk]; exact Pc.of_not_full k (by omega))
        (by rw [hkk]; exact ⟨2 * q + 1, hrr.symm⟩)
      have h2 := shift_formula hH (2 ^ (k + 1) - 1) 0 hrp
      simp only [Nat.add_zero] at h2
      rw [e1, h2]
      exact ((Pc.of_lt (k + 1) (by omega)).shift r).lp.neg_one
  have hH : Hyp (2 ^ k * (2 ^ (k + 1) - 1)) c0 := by
    apply (ih c0 (by omega)).hyp (e := f + 1)
    · refine Pc.mono ((Pc.of_lt (k + 1) (by omega)).shift k) ?_
      rw [Nat.pow_succ, hkk]; omega
    · exact ⟨q, hcc.symm⟩
  have h2 := shift_formula hH (2 ^ k) 0 (Nat.two_pow_pos c0)
  simp only [Nat.add_zero] at h2
  rw [← Nat.mul_assoc, ← Nat.pow_add, ← hc0, rowY (2 ^ (k + 1) - 1 - 2 ^ k) (2 ^ k) (by omega),
    ← Nat.pow_add] at h2
  refine ⟨_, h2, ?_⟩
  have hp0 := Nat.two_pow_pos c0
  have e3 : 2 ^ r * (2 ^ (k + 1) - 1) + (2 ^ c0 - 1) + 1 = 2 ^ r * (2 ^ (k + 1) - 1) + 2 ^ c0 := by
    omega
  rw [e3]
  intro hd
  have := (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 hd
  have := Nat.le_of_dvd hp0 this
  have : 2 ^ c0 < 2 ^ r := (Nat.pow_lt_pow_iff_right (by omega)).2 (by omega)
  omega

/-- Using a multiplier to bound a period. -/
theorem use_multiplier {y w r k h : Nat} (hw : dot w (2 ^ r) = 2 ^ (r + k))
    (hd : ¬ 2 ^ r ∣ w + 1) (hr : IsOrd (y % 2 ^ h) r)
    (hsmall : ∀ a, a < y → (∀ X ρ, a = 2 ^ h * X + ρ → ρ < 2 ^ h →
      Sub (2 ^ h * X + (ρ + 1)) y ∧ ρ < 2 ^ h - 1) → Lp a h) : Lp y (r + k) := by
  have hp := Nat.two_pow_pos h
  have hm := dot_mod h y (w + 1)
  have hne : dot (y % 2 ^ h) (w + 1) ≠ 0 := by rw [Ne, hr.zero_iff]; exact hd
  have hl := dot_le y (w + 1)
  have hne2 : dot y (w + 1) ≠ 0 := by intro h0; rw [h0, Nat.zero_mod] at hm; exact hne hm.symm
  have hv := hr.zero_iff (2 ^ r) |>.2 (Nat.dvd_refl _)
  have hV := dot_mod h y (2 ^ r)
  rw [hv] at hV
  obtain ⟨V, hV⟩ := Nat.dvd_of_mod_eq_zero hV
  show dot y (2 ^ (r + k)) = 0
  rw [← hw, ← dot_assoc, dot_step_pos hne2, dot_assoc, hV]
  apply Lp.mul
  apply hsmall _ (by omega)
  intro X ρ e hρ
  have e2 : dot y (w + 1) = 2 ^ h * X + (ρ + 1) := by omega
  refine ⟨by rw [← e2]; exact sub_dot _ _, ?_⟩
  rcases Nat.lt_or_ge ρ (2 ^ h - 1) with h1 | h1
  · exact h1
  · exfalso
    have : ρ + 1 = 2 ^ h := by omega
    rw [e2, this, Nat.mul_add_mod, Nat.mod_self] at hm
    exact hne hm.symm

theorem mul_add_div' {n X ρ : Nat} (h : ρ < 2 ^ n) : (2 ^ n * X + ρ) / 2 ^ n = X := by
  rw [Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt h, Nat.add_zero]

theorem mul_add_mod' {n X ρ : Nat} (h : ρ < 2 ^ n) : (2 ^ n * X + ρ) % 2 ^ n = ρ := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem round_up {e c r f q : Nat} (hc : 2 ^ e ∣ c) (hr : r = 2 ^ f * (2 * q + 1)) (hf : f < e)
    (h : r < c) : r + 2 ^ f ≤ c := by
  obtain ⟨s, hs⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt hf)) hc
  have h1 : 2 ^ f * (2 * q + 1) < 2 ^ f * s := by rw [← hr, ← hs]; exact h
  have h2 : 2 * q + 1 < s := Nat.lt_of_mul_lt_mul_left h1
  have h3 : 2 ^ f * (2 * q + 1 + 1) ≤ 2 ^ f * s := Nat.mul_le_mul_left _ h2
  rw [hr, hs]; rw [Nat.mul_succ] at h3; exact h3

theorem round_up_dvd {n c r : Nat} (hc : n ∣ c) (hr : n ∣ r) (h : r < c) : r + n ≤ c := by
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hc hr); omega

/-- **Absorption theorem.** -/
theorem absorb : ∀ c, AbsorbAt c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
  intro e X hX hc ρ hρ
  generalize hy : 2 ^ c * X + ρ = y
  induction y using Nat.strongRecOn generalizing X ρ with
  | ind y ihy =>
  have hp := Nat.two_pow_pos c
  obtain ⟨r, hr⟩ := isOrd_exists ρ
  have hrc := isOrd_lt hr hρ
  by_cases h1 : 2 ^ e ∣ r
  · have h2 : Lp ρ r := (hr.zero_iff _).2 (Nat.dvd_refl _)
    rw [← hy]
    exact (hX.lp_add (by omega) h2).mono (round_up_dvd hc h1 hrc)
  · obtain ⟨f, q, hf, hq⟩ := odd_part h1
    obtain ⟨w, hw, hd⟩ := multiplier (f := f) (q := q) ih (by omega)
    rw [← hq] at hw hd
    refine Lp.mono ?_ (round_up hc hq hf hrc)
    apply use_multiplier hw hd (h := c)
    · rw [← hy, mul_add_mod' (by omega)]; exact hr
    · intro a ha hform
      have hdm := Nat.div_add_mod a (2 ^ c)
      have hml := Nat.mod_lt a hp
      obtain ⟨hs, hnf⟩ := hform (a / 2 ^ c) (a % 2 ^ c) hdm.symm hml
      refine ihy a ha (a / 2 ^ c) ?_ (a % 2 ^ c) hnf hdm
      apply hX.sub
      have := hs.div c
      rwa [mul_add_div' (by omega), ← hy, mul_add_div' (by omega)] at this

/-- Two-level absorption. -/
theorem absorb_two {e c X E : Nat} (hX : Pc (2 ^ e) X) (hE : E < 2 ^ 2 ^ e - 1) (hc : 2 ^ e ∣ c)
    (ρ : Nat) (hρ : ρ < 2 ^ c - 1) : Lp (2 ^ c * (2 ^ 2 ^ e * X + E) + ρ) c := by
  generalize hy : 2 ^ c * (2 ^ 2 ^ e * X + E) + ρ = y
  induction y using Nat.strongRecOn generalizing X E ρ with
  | ind y ihy =>
  have hp := Nat.two_pow_pos c
  have hn := Nat.two_pow_pos (2 ^ e)
  have he := Nat.two_pow_pos e
  obtain ⟨r, hr⟩ := isOrd_exists ρ
  have hrc := isOrd_lt hr hρ
  -- the exponent of the lower two levels
  have hlow : 2 ^ c * E + ρ < 2 ^ (c + 2 ^ e) := by
    have : 2 ^ c * (E + 1) ≤ 2 ^ c * 2 ^ 2 ^ e := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.pow_add]; rw [Nat.mul_add] at this; omega
  by_cases h1 : 2 ^ e ∣ r
  · -- then the two lower levels together have exponent `< c`
    obtain ⟨n', hn'⟩ : ∃ n', 2 ^ e = n' + 1 := ⟨2 ^ e - 1, by omega⟩
    have hEp : Pc n' E := Pc.of_not_full n' (by rw [← hn']; exact hE)
    have h2 : Lp ρ r := (hr.zero_iff _).2 (Nat.dvd_refl _)
    have h3 := hEp.lp_add (c := c) (by omega) h2
    have h4 := round_up_dvd hc h1 hrc
    obtain ⟨r1, hr1⟩ := isOrd_exists (2 ^ c * E + ρ)
    have hr1c : r1 < c := by have := h3.le hr1; omega
    have ey : y = 2 ^ (c + 2 ^ e) * X + (2 ^ c * E + ρ) := by
      rw [← hy, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]; omega
    by_cases h5 : 2 ^ e ∣ r1
    · have h6 : Lp (2 ^ c * E + ρ) r1 := (hr1.zero_iff _).2 (Nat.dvd_refl _)
      rw [ey]
      exact (hX.lp_add hlow h6).mono (round_up_dvd hc h5 hr1c)
    · obtain ⟨f, q, hf, hq⟩ := odd_part h5
      obtain ⟨w, hw, hd⟩ := multiplier (c := c) (f := f) (q := q) (fun c' _ => absorb c') (by omega)
      rw [← hq] at hw hd
      refine Lp.mono ?_ (round_up hc hq hf hr1c)
      apply use_multiplier hw hd (h := c + 2 ^ e)
      · rw [ey, mul_add_mod' hlow]; exact hr1
      · intro a ha hform
        have hdm := Nat.div_add_mod a (2 ^ (c + 2 ^ e))
        have hml := Nat.mod_lt a (Nat.two_pow_pos (c + 2 ^ e))
        obtain ⟨hs, hnf⟩ := hform _ _ hdm.symm hml
        rw [← hdm]
        refine absorb (c + 2 ^ e) e _ (hX.sub ?_) (Nat.dvd_add hc (Nat.dvd_refl _)) _ hnf
        have := hs.div (c + 2 ^ e)
        rwa [mul_add_div' (by omega), ey, mul_add_div' hlow] at this
  · obtain ⟨f, q, hf, hq⟩ := odd_part h1
    obtain ⟨w, hw, hd⟩ := multiplier (c := c) (f := f) (q := q) (fun c' _ => absorb c') (by omega)
    rw [← hq] at hw hd
    refine Lp.mono ?_ (round_up hc hq hf hrc)
    apply use_multiplier hw hd (h := c)
    · rw [← hy, mul_add_mod' (by omega)]; exact hr
    · intro a ha hform
      have hdm := Nat.div_add_mod a (2 ^ c)
      have hml := Nat.mod_lt a hp
      obtain ⟨hs, hnf⟩ := hform (a / 2 ^ c) (a % 2 ^ c) hdm.symm hml
      have hs1 := hs.div c
      rw [mul_add_div' (by omega), ← hy, mul_add_div' (by omega)] at hs1
      have hs2 := hs1.div (2 ^ e)
      rw [mul_add_div' (by omega)] at hs2
      have hdm2 := Nat.div_add_mod (a / 2 ^ c) (2 ^ 2 ^ e)
      have hle := hs1.mod_le (2 ^ e)
      rw [mul_add_mod' (by omega)] at hle
      refine ihy a ha (X := a / 2 ^ c / 2 ^ 2 ^ e) (E := a / 2 ^ c % 2 ^ 2 ^ e)
        (hX.sub hs2) (by omega) (a % 2 ^ c) hnf ?_
      rw [hdm2]; exact hdm

/-- The same mask without low bits. -/
theorem absorb_shift {e c X E : Nat} (hX : Pc (2 ^ e) X) (hE : E < 2 ^ 2 ^ e - 1) (hc : 2 ^ e ∣ c) :
    Lp (2 ^ c * (2 ^ 2 ^ e * X + E)) (2 ^ e) := by
  have hp := Nat.two_pow_pos c
  have he := Nat.two_pow_pos e
  have hlow : 2 ^ c * E < 2 ^ (c + 2 ^ e) := by
    rw [Nat.pow_add]; exact (Nat.mul_lt_mul_left hp).2 (by omega)
  have ey : 2 ^ c * (2 ^ 2 ^ e * X + E) = 2 ^ (c + 2 ^ e) * X + 2 ^ c * E := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]
  obtain ⟨n', hn'⟩ : ∃ n', 2 ^ e = n' + 1 := ⟨2 ^ e - 1, by omega⟩
  have hEp : Pc n' E := Pc.of_not_full n' (by rw [← hn']; exact hE)
  obtain ⟨r, hr⟩ := isOrd_exists (2 ^ c * E)
  have hrn : r < 2 ^ e := by have := (hEp.shift c).lp.le hr; omega
  by_cases h1 : 2 ^ e ∣ r
  · have : r = 0 := by
      rcases Nat.eq_zero_or_pos r with h | h
      · exact h
      · have := Nat.le_of_dvd h h1; omega
    subst this
    have h2 : Lp (2 ^ c * E) 0 := (hr.zero_iff _).2 (Nat.dvd_refl _)
    rw [ey]
    exact (hX.lp_add hlow h2).mono (by omega)
  · obtain ⟨f, q, hf, hq⟩ := odd_part h1
    obtain ⟨w, hw, hd⟩ := multiplier (c := r + 1) (f := f) (q := q) (fun c' _ => absorb c') (by omega)
    rw [← hq] at hw hd
    refine Lp.mono ?_ (round_up (Nat.dvd_refl (2 ^ e)) hq hf hrn)
    apply use_multiplier hw hd (h := c + 2 ^ e)
    · rw [ey, mul_add_mod' hlow]; exact hr
    · intro a ha hform
      have hdm := Nat.div_add_mod a (2 ^ (c + 2 ^ e))
      have hml := Nat.mod_lt a (Nat.two_pow_pos (c + 2 ^ e))
      obtain ⟨hs, hnf⟩ := hform _ _ hdm.symm hml
      rw [← hdm]
      refine absorb (c + 2 ^ e) e _ (hX.sub ?_) (Nat.dvd_add hc (Nat.dvd_refl _)) _ hnf
      have := hs.div (c + 2 ^ e)
      rwa [mul_add_div' (by omega), ey, mul_add_div' hlow] at this

end LaverInverseLimitCert

/-! ## Partition -/


/-!
# The finite maximal-mask partition lemma
-/
namespace LaverInverseLimitCert

/-- The row of `z` contains every submask of `z`. -/
def Full (z : Nat) : Prop := ∀ w, Sub w z → ∃ u, dot z u = w

/-- Number of ones among the first `m` bits. -/
def pop : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, z => pop m z + (if z.testBit m then 1 else 0)

/-- Aligned block condition, with block sizes at most `2 ^ a`. -/
def Blk (a z : Nat) : Prop := ∀ s, z.testBit s = true → ∃ e c, e ≤ a ∧ 2 ^ e ∣ c ∧ c ≤ s ∧
  s < c + 2 ^ e ∧ z / 2 ^ c % 2 ^ 2 ^ e = 2 ^ 2 ^ e - 1 ∧ Pc (2 ^ e) (z / 2 ^ (c + 2 ^ e))

theorem low_bit {v : Nat} (h : v ≠ 0) : ∃ s h, v = 2 ^ s * (2 * h + 1) := by
  have : ¬ 2 ^ v ∣ v := by
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have : v < 2 ^ v := Nat.lt_two_pow_self
    omega
  obtain ⟨f, q, _, hq⟩ := odd_part this
  exact ⟨f, q, hq⟩

theorem Blk.full {a z : Nat} (h : Blk a z) : Full z := by
  intro w hw
  have key : ∀ v, (∃ u, dot z u = v) → w ≤ v → ∃ u, dot z u = w := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
    rintro ⟨u, hu⟩ hle
    by_cases heq : v = w
    · exact ⟨u, by rw [hu, heq]⟩
    have hv0 : v ≠ 0 := by omega
    obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := by
      cases u with
      | zero => rw [dot_zero] at hu; omega
      | succ u => exact ⟨u, rfl⟩
    have hs : Sub v z := by rw [← hu]; exact sub_dot _ _
    have hnext : dot z u = dot (v - 1) z := by rw [dot_step_pos (by omega), hu]
    have hlt := dot_le (v - 1) z
    refine ih _ (by omega) ⟨u, hnext⟩ ?_
    obtain ⟨s, t, hst⟩ := low_bit hv0
    have hbit : v.testBit s = true := by
      rw [bit_iff, hst, Nat.pow_succ, Nat.mul_mod_mul_left]
      have : (2 * t + 1) % 2 = 1 := by omega
      rw [this, Nat.mul_one]; exact Nat.le_refl _
    obtain ⟨e, c, _, hc, hcs, hsc, hb, hpc⟩ := h s (hs s hbit)
    have hp := Nat.two_pow_pos c
    have hn := Nat.two_pow_pos (2 ^ e)
    -- `v = 2 ^ c * V`
    obtain ⟨V, hV⟩ : 2 ^ c ∣ v :=
      ⟨2 ^ (s - c) * (2 * t + 1), by
        rw [← Nat.mul_assoc, ← Nat.pow_add, hst]; congr 2; omega⟩
    have hVv : v / 2 ^ c = V := by rw [hV, Nat.mul_div_cancel_left _ hp]
    have hdV := Nat.div_add_mod V (2 ^ 2 ^ e)
    have hE : V % 2 ^ 2 ^ e ≠ 0 := by
      intro h0
      obtain ⟨V', hV'⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [hV', ← Nat.mul_assoc, ← Nat.pow_add] at hV
      have h1 : 2 ^ (s + 1) ∣ v :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ⟨V', hV⟩
      rw [bit_iff, Nat.mod_eq_zero_of_dvd h1] at hbit
      have := Nat.two_pow_pos s
      omega
    have hEl := Nat.mod_lt V hn
    have hX : Pc (2 ^ e) (V / 2 ^ 2 ^ e) := by
      apply hpc.sub
      have := hs.div (c + 2 ^ e)
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hVv] at this
      rwa [Nat.pow_add]
    -- `v - 1 = 2 ^ c * Q + (2 ^ c - 1)`
    have hQ : V - 1 = 2 ^ 2 ^ e * (V / 2 ^ 2 ^ e) + (V % 2 ^ 2 ^ e - 1) := by omega
    have hv1 : v - 1 = 2 ^ c * (V - 1) + (2 ^ c - 1) := by
      obtain ⟨V', rfl⟩ : ∃ V', V = V' + 1 := ⟨V - 1, by
        have : V ≠ 0 := by intro h; rw [h] at hV; omega
        omega⟩
      rw [hV, Nat.mul_add, Nat.add_sub_cancel]; omega
    have hyp : Hyp (V - 1) c := by
      intro X' hs' ρ hρ
      have hdX := Nat.div_add_mod X' (2 ^ 2 ^ e)
      have h1 := hs'.mod_le (2 ^ e)
      have h2 := hs'.div (2 ^ e)
      rw [hQ, mul_add_mod' (by omega)] at h1
      rw [hQ, mul_add_div' (by omega)] at h2
      rw [← hdX]
      exact absorb_two (hX.sub h2) (by omega) hc ρ hρ
    have hdz := Nat.div_add_mod z (2 ^ c)
    have hval := shift_formula hyp (z / 2 ^ c) (z % 2 ^ c) (Nat.mod_lt _ hp)
    have hlp : Lp (2 ^ c * (V - 1)) (2 ^ e) := by
      rw [hQ]; exact absorb_shift hX (by omega) hc
    rw [hdz, ← hv1, hlp.congr (w' := 2 ^ 2 ^ e - 1)
      (by rw [hb, Nat.mod_eq_of_lt (by omega)]), hlp.neg_one] at hval
    rw [hval]
    have hdw := Nat.div_add_mod w (2 ^ c)
    have hml := hw.mod_le c
    have hwV : w / 2 ^ c < V := by
      rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, ← hV]; omega
    have : 2 ^ c * (w / 2 ^ c) ≤ 2 ^ c * (V - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨B, hB⟩ : ∃ B, z < 2 ^ B := ⟨_, Nat.lt_two_pow_self⟩
  exact key z ⟨_, dot_neg_one hB⟩ hw.le

/-! ### Period of a full mask -/

theorem index_of_top {z p u : Nat} (h : IsOrd z p) (hu : dot z u = z) : 2 ^ p ∣ u + 1 := by
  rw [← h.zero_iff]
  rcases Nat.eq_zero_or_pos (dot z (u + 1)) with h0 | h0
  · exact h0
  · exfalso
    rw [dot_step_pos (by omega)] at hu
    have := dot_le (dot z (u + 1) - 1) z
    have := dot_le z (u + 1)
    omega

theorem top_add_bit {M y i : Nat} (hy : y < 2 ^ M) (hi : i < M) :
    (2 ^ M + y).testBit i = y.testBit i := by
  have h3 : (2 ^ M + y) % 2 ^ M = y := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hy]
  have h4 := Nat.testBit_mod_two_pow (2 ^ M + y) M i
  rw [h3] at h4; rw [h4]; simp [hi]

theorem sub_top {M y : Nat} (hy : y < 2 ^ M) : Sub y (2 ^ M + y) := by
  intro i hi
  rcases Nat.lt_or_ge i M with h | h
  · rw [top_add_bit hy h]; exact hi
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) h))] at hi
    exact absurd hi (by simp)

theorem pop_top {M y : Nat} (hy : y < 2 ^ M) : pop (M + 1) (2 ^ M + y) = pop M y + 1 := by
  have h1 : (2 ^ M + y).testBit M = true := by
    rw [bit_iff, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]; omega
  have h2 : ∀ k, k ≤ M → pop k (2 ^ M + y) = pop k y := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; simp only [pop]; rw [ih (by omega), top_add_bit hy (by omega)]
  simp only [pop, h1, ite_true]; rw [h2 M (Nat.le_refl _)]

theorem Full.isOrd : ∀ m {z}, z < 2 ^ m → Full z → IsOrd z (pop m z) := by
  intro m
  induction m with
  | zero =>
    intro z hz _
    have : z = 0 := by simpa using hz
    subst this
    obtain ⟨o, ho⟩ := isOrd_exists 0
    have := (Lp.zero 0).le ho
    have : o = 0 := by omega
    subst this; exact ho
  | succ m ih =>
    intro z hz hF
    by_cases hc : z < 2 ^ m
    · have : z.testBit m = false := Nat.testBit_lt_two_pow hc
      simp only [pop, this]
      exact ih hc hF
    · rw [Nat.pow_succ] at hz
      obtain ⟨y, rfl⟩ : ∃ y, z = 2 ^ m + y := ⟨z - 2 ^ m, by omega⟩
      have hy : y < 2 ^ m := by omega
      have hFy : Full y := by
        intro w hw
        obtain ⟨u, hu⟩ := hF w (hw.trans (sub_top hy))
        refine ⟨u, ?_⟩
        have := hw.le
        rw [← dot_mod_top hy, hu, Nat.mod_eq_of_lt (by omega)]
      have hp := ih hy hFy
      rw [pop_top hy]
      obtain ⟨o, ho⟩ := isOrd_exists (2 ^ m + y)
      have h1 := (Lp.top ((hp.zero_iff _).2 (Nat.dvd_refl _)) hy).le ho
      have h2 : pop m y ≤ o := by
        have h3 : Lp y o := by
          show dot y (2 ^ o) = 0
          rw [← dot_mod_top hy, (ho.zero_iff _).2 (Nat.dvd_refl _), Nat.zero_mod]
        exact h3.le hp
      rcases Nat.lt_or_ge (pop m y) o with h3 | h3
      · have : o = pop m y + 1 := by omega
        rw [← this]; exact ho
      · exfalso
        have h4 : o = pop m y := by omega
        obtain ⟨u, hu⟩ := hF y (sub_top hy)
        obtain ⟨u', hu'⟩ := hF (2 ^ m + y) (fun _ h => h)
        have e1 : dot y u = y := by rw [← dot_mod_top hy, hu, Nat.mod_eq_of_lt hy]
        have e2 : dot y u' = y := by
          rw [← dot_mod_top hy, hu', Nat.add_mod_left, Nat.mod_eq_of_lt hy]
        have d1 := index_of_top hp e1
        have d2 := index_of_top hp e2
        rw [← h4] at d1 d2
        have h5 := row_congr ho (j := 2 ^ (2 ^ m + y) - 1 - u % 2 ^ (2 ^ m + y))
          (k := 2 ^ (2 ^ m + y) - 1 - u' % 2 ^ (2 ^ m + y)) (w := u)
          (Nat.dvd_trans (Nat.pow_dvd_pow 2 (isOrd_le ho Nat.lt_two_pow_self)) (dvd_index _ u))
          (by
            have h6 := Nat.dvd_trans (Nat.pow_dvd_pow 2
              (isOrd_le ho Nat.lt_two_pow_self)) (dvd_index (2 ^ m + y) u')
            have h7 : 2 ^ (2 ^ m + y) - 1 - u' % 2 ^ (2 ^ m + y) + u + 1 + (u' + 1) =
              (2 ^ (2 ^ m + y) - 1 - u' % 2 ^ (2 ^ m + y) + u' + 1) + (u + 1) := by omega
            exact (Nat.dvd_add_left d2).1 (h7 ▸ Nat.dvd_add h6 d1))
        have h8 : dot (2 ^ m + y) u = dot (2 ^ m + y) u' := h5
        rw [hu, hu'] at h8
        have := Nat.two_pow_pos m
        omega

/-! ### Building the partition -/

theorem pop_append {t L z : Nat} (hL : L < 2 ^ t) : ∀ m,
    pop (m + t) (2 ^ t * z + L) = pop m z + pop t L := by
  have low : ∀ k, k ≤ t → pop k (2 ^ t * z + L) = pop k L := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [pop]
      have hk2 : k < t := by omega
      have : (2 ^ t * z + L).testBit k = L.testBit k := by
        rw [Nat.testBit_two_pow_mul_add _ hL]; simp [hk2]
      rw [ih (by omega), this]
  intro m
  induction m with
  | zero => rw [Nat.zero_add, low t (Nat.le_refl _)]; simp [pop]
  | succ m ih =>
    have e : m + 1 + t = m + t + 1 := by omega
    rw [e]; simp only [pop]
    have : (2 ^ t * z + L).testBit (m + t) = z.testBit m := by
      rw [Nat.testBit_two_pow_mul_add _ hL]
      have : ¬ m + t < t := by omega
      simp [this]
    rw [ih, this]
    omega

theorem pop_zero : ∀ m, pop m 0 = 0 := by
  intro m; induction m with
  | zero => rfl
  | succ m ih => simp [pop, ih]

theorem pop_full : ∀ m, pop m (2 ^ m - 1) = m := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    have hp := Nat.two_pow_pos m
    have : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by rw [Nat.pow_succ]; omega
    rw [this, pop_top (by omega), ih]

theorem pop_compl : ∀ m {Z W}, Z + W + 1 = 2 ^ m → pop m Z + pop m W = m := by
  intro m
  induction m with
  | zero => intro Z W _; rfl
  | succ m ih =>
    have hp := Nat.two_pow_pos m
    have small : ∀ z, z < 2 ^ m → pop (m + 1) z = pop m z := by
      intro z hz; simp [pop, Nat.testBit_lt_two_pow hz]
    have main : ∀ Z W, W < 2 ^ m → Z + W + 1 = 2 ^ (m + 1) →
        pop (m + 1) Z + pop (m + 1) W = m + 1 := by
      intro Z W hW h
      rw [Nat.pow_succ] at h
      obtain ⟨y, rfl⟩ : ∃ y, Z = 2 ^ m + y := ⟨Z - 2 ^ m, by omega⟩
      have := ih (Z := y) (W := W) (by omega)
      rw [pop_top (by omega), small W hW]; omega
    intro Z W h
    by_cases hW : W < 2 ^ m
    · exact main Z W hW h
    · rw [Nat.add_comm (pop _ Z)]
      exact main W Z (by rw [Nat.pow_succ] at h; omega) (by omega)

theorem Pc.of_pop : ∀ m {z}, z < 2 ^ m → Pc (pop m z) z := by
  intro m
  induction m with
  | zero => intro z hz; have : z = 0 := by simpa using hz
            subst this; exact .zero _
  | succ m ih =>
    intro z hz
    by_cases hc : z < 2 ^ m
    · simp only [pop, Nat.testBit_lt_two_pow hc]; exact ih hc
    · rw [Nat.pow_succ] at hz
      obtain ⟨y, rfl⟩ : ∃ y, z = 2 ^ m + y := ⟨z - 2 ^ m, by omega⟩
      rw [pop_top (by omega)]; exact .top (ih (by omega)) (by omega)

theorem Blk.mono {a b z : Nat} (h : Blk a z) (hab : a ≤ b) : Blk b z := by
  intro s hs
  obtain ⟨e, c, he, r⟩ := h s hs
  exact ⟨e, c, by omega, r⟩

theorem Blk.append {a z L : Nat} (h : Blk a z)
    (hL : L = 0 ∨ L = 2 ^ 2 ^ a - 1 ∧ Pc (2 ^ a) z) : Blk a (2 ^ 2 ^ a * z + L) := by
  have hn := Nat.two_pow_pos (2 ^ a)
  have hlt : L < 2 ^ 2 ^ a := by omega
  intro s hs
  rw [Nat.testBit_two_pow_mul_add _ hlt] at hs
  split at hs
  · rename_i hlow
    rcases hL with h0 | ⟨h0, hz⟩
    · rw [h0] at hs; simp at hs
    · refine ⟨a, 0, Nat.le_refl _, Nat.dvd_zero _, Nat.zero_le _, by omega, ?_, ?_⟩
      · rw [Nat.pow_zero, Nat.div_one, mul_add_mod' hlt, h0]
      · rw [Nat.zero_add, mul_add_div' hlt]; exact hz
  · rename_i hhigh
    obtain ⟨e, c, he, hc, h1, h2, h3, h4⟩ := h _ hs
    have hd : ∀ k, (2 ^ 2 ^ a * z + L) / 2 ^ (k + 2 ^ a) = z / 2 ^ k := by
      intro k
      rw [Nat.add_comm k, Nat.pow_add, ← Nat.div_div_eq_div_mul, mul_add_div' hlt]
    refine ⟨e, c + 2 ^ a, he, Nat.dvd_add hc (Nat.pow_dvd_pow 2 he), by omega, by omega, ?_, ?_⟩
    · rw [hd]; exact h3
    · have : c + 2 ^ a + 2 ^ e = (c + 2 ^ e) + 2 ^ a := by omega
      rw [this, hd]; exact h4

structure Pair (a i j Z W : Nat) : Prop where
  compl : Z + W + 1 = 2 ^ (i + j)
  blkZ : Blk a Z
  blkW : Blk a W
  popZ : pop (i + j) Z = i
  popW : pop (i + j) W = j

theorem Pair.mono {a i j Z W : Nat} (h : Pair a i j Z W) : Pair (a + 1) i j Z W :=
  ⟨h.compl, h.blkZ.mono (by omega), h.blkW.mono (by omega), h.popZ, h.popW⟩

theorem Pair.symm {a i j Z W : Nat} (h : Pair a i j Z W) : Pair a j i W Z :=
  ⟨by rw [Nat.add_comm j, ← h.compl]; omega, h.blkW, h.blkZ,
    by rw [Nat.add_comm j]; exact h.popW, by rw [Nat.add_comm j]; exact h.popZ⟩

theorem Pair.append {a i j Z W : Nat} (h : Pair a i j Z W) (hi : i ≤ 2 ^ a) :
    Pair a (i + 2 ^ a) j (2 ^ 2 ^ a * Z + (2 ^ 2 ^ a - 1)) (2 ^ 2 ^ a * W + 0) := by
  have hn := Nat.two_pow_pos (2 ^ a)
  have hc := h.compl
  have e : i + 2 ^ a + j = (i + j) + 2 ^ a := by omega
  have pZ := Pc.of_pop (i + j) (z := Z) (by omega)
  rw [h.popZ] at pZ
  refine ⟨?_, h.blkZ.append (.inr ⟨rfl, pZ.mono hi⟩), h.blkW.append (.inl rfl), ?_, ?_⟩
  · rw [e, Nat.add_comm (i + j), Nat.pow_add, ← hc]
    simp only [Nat.mul_add]; omega
  · rw [e, pop_append (by omega), h.popZ, pop_full]
  · rw [e, pop_append (by omega), h.popW, pop_zero, Nat.add_zero]

theorem pair_exists : ∀ a i j, 1 ≤ i → 1 ≤ j → i ≤ 2 ^ a → j ≤ 2 ^ a →
    ∃ Z W, Pair a i j Z W := by
  intro a
  induction a with
  | zero =>
    intro i j hi hj hi' hj'
    have : i = 1 := by simp at hi'; omega
    have : j = 1 := by simp at hj'; omega
    subst i j
    have b1 : Blk 0 1 := by
      intro s hs
      have : s = 0 := by
        rcases s with _ | s
        · rfl
        · rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))] at hs
          exact absurd hs (by simp)
      subst this
      exact ⟨0, 0, Nat.le_refl _, ⟨0, rfl⟩, Nat.le_refl _, by decide, by decide, .zero _⟩
    have b2 : Blk 0 2 := by
      have := Blk.append (L := 0) b1 (.inl rfl)
      exact this
    exact ⟨2, 1, rfl, b2, b1, by decide, by decide⟩
  | succ a ih =>
    intro i j hi hj hi' hj'
    rw [Nat.pow_succ] at hi' hj'
    by_cases h1 : i ≤ 2 ^ a
    · by_cases h2 : j ≤ 2 ^ a
      · obtain ⟨Z, W, h⟩ := ih i j hi hj h1 h2
        exact ⟨Z, W, h.mono⟩
      · obtain ⟨Z, W, h⟩ := ih i (j - 2 ^ a) hi (by omega) h1 (by omega)
        have h3 := (h.symm.append (by omega)).symm
        rw [Nat.sub_add_cancel (by omega)] at h3
        exact ⟨_, _, h3.mono⟩
    · by_cases h2 : j ≤ 2 ^ a
      · obtain ⟨Z, W, h⟩ := ih (i - 2 ^ a) j (by omega) hj (by omega) h2
        have h3 := h.append (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h3
        exact ⟨_, _, h3.mono⟩
      · obtain ⟨Z, W, h⟩ := ih (i - 2 ^ a) (j - 2 ^ a) (by omega) (by omega) (by omega) (by omega)
        have h3 := ((h.append (by omega)).symm.append (by omega)).symm
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h3
        exact ⟨_, _, h3.mono⟩

theorem full_zero : Full 0 := by
  intro w hw
  exact ⟨0, by rw [dot_zero]; exact (Nat.le_zero.1 hw.le).symm⟩

theorem full_ones (m : Nat) : Full (2 ^ m - 1) := by
  intro w hw
  have := hw.le
  have hp := Nat.two_pow_pos m
  exact ⟨w, by rw [full_dot, Nat.mod_eq_of_lt (by omega)]⟩

/-- **Finite maximal-mask partition lemma.**  For all `i j`, the bits `0, …, i + j - 1` split
into complementary masks which are both maximal, with periods exactly `2 ^ i` and `2 ^ j`. -/
theorem partition_lemma (i j : Nat) : ∃ Z W, Z + W + 1 = 2 ^ (i + j) ∧
    Full Z ∧ Full W ∧ IsOrd Z i ∧ IsOrd W j := by
  have fin : ∀ Z W, Z + W + 1 = 2 ^ (i + j) → Full Z → Full W → pop (i + j) Z = i →
      ∃ Z W, Z + W + 1 = 2 ^ (i + j) ∧ Full Z ∧ Full W ∧ IsOrd Z i ∧ IsOrd W j := by
    intro Z W h fZ fW pZ
    have pW := pop_compl _ h
    have h1 := fZ.isOrd (i + j) (by omega)
    have h2 := fW.isOrd (i + j) (by omega)
    have : pop (i + j) W = j := by omega
    rw [pZ] at h1; rw [this] at h2
    exact ⟨Z, W, h, fZ, fW, h1, h2⟩
  have hp := Nat.two_pow_pos (i + j)
  rcases Nat.eq_zero_or_pos i with hi | hi
  · exact fin 0 (2 ^ (i + j) - 1) (by omega) full_zero (full_ones _) (by rw [pop_zero, hi])
  rcases Nat.eq_zero_or_pos j with hj | hj
  · exact fin (2 ^ (i + j) - 1) 0 (by omega) (full_ones _) full_zero (by rw [pop_full]; omega)
  · have h1 : i + j < 2 ^ (i + j) := Nat.lt_two_pow_self
    obtain ⟨Z, W, h⟩ := pair_exists (i + j) i j hi hj (by omega) (by omega)
    exact fin Z W h.compl h.blkZ.full h.blkW.full h.popZ

/-- Soundness: any such partition of width `m` witnesses `i + j = m`. -/
theorem partition_sound {m i j Z W : Nat} (h : Z + W + 1 = 2 ^ m) (fZ : Full Z) (fW : Full W)
    (hZ : IsOrd Z i) (hW : IsOrd W j) : i + j = m := by
  have h1 := (fZ.isOrd m (by omega)).unique hZ
  have h2 := (fW.isOrd m (by omega)).unique hW
  have := pop_compl m h
  omega

end LaverInverseLimitCert

/-! ## Limit -/


/-!
# The inverse limit and its element-level structure
-/
namespace LaverInverseLimitCert

/-- The inverse limit of the finite Laver tables. -/
@[ext] structure Lim where
  val : Nat → Nat
  lt : ∀ m, val m < 2 ^ m
  coh : ∀ m, val (m + 1) % 2 ^ m = val m

namespace Lim

def cm (x : Lim) (m : Nat) : Nat := 2 ^ m - 1 - x.val m

theorem cm_lt (x : Lim) (m : Nat) : x.cm m < 2 ^ m := by
  have := Nat.two_pow_pos m; unfold cm; omega

theorem val_eq (x : Lim) (m : Nat) : x.val m = 2 ^ m - 1 - x.cm m := by
  have := x.lt m; unfold cm; omega

theorem compl_mod {m d : Nat} (h : d < 2 ^ (m + 1)) :
    (2 ^ (m + 1) - 1 - d) % 2 ^ m = 2 ^ m - 1 - d % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  rw [Nat.pow_succ] at h ⊢
  by_cases h1 : d < 2 ^ m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (a := d) (by omega), Nat.mod_eq_of_lt (a := d - 2 ^ m) (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega

theorem cm_coh (x : Lim) (m : Nat) : x.cm (m + 1) % 2 ^ m = x.cm m := by
  unfold cm; rw [compl_mod (x.lt _), x.coh]

theorem val_mod (x : Lim) {k m : Nat} (h : k ≤ m) : x.val m % 2 ^ k = x.val k := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  induction d with
  | zero => exact Nat.mod_eq_of_lt (x.lt k)
  | succ d ih =>
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show k ≤ k + d by omega)), ← Nat.add_assoc,
      x.coh, ih (by omega)]

theorem cm_mod (x : Lim) {k m : Nat} (h : k ≤ m) : x.cm m % 2 ^ k = x.cm k := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  induction d with
  | zero => exact Nat.mod_eq_of_lt (x.cm_lt k)
  | succ d ih =>
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show k ≤ k + d by omega)), ← Nat.add_assoc,
      x.cm_coh, ih (by omega)]

theorem ext_cm {x y : Lim} (h : ∀ m, x.cm m = y.cm m) : x = y := by
  apply Lim.ext; funext m; rw [val_eq, val_eq, h]

/-- Coordinatewise Laver multiplication. -/
def mul (x y : Lim) : Lim where
  val m := laverMul m (x.val m) (y.val m)
  lt m := laverMul_lt _ _ _
  coh m := by rw [laverMul_reduce, x.coh, y.coh]

def comp (x y : Lim) : Lim where
  val m := 2 ^ m - 1 - dot (x.cm m) (y.cm m)
  lt m := by have := Nat.two_pow_pos m; omega
  coh m := by
    have h1 := dot_le (x.cm (m + 1)) (y.cm (m + 1))
    have h2 := x.cm_lt (m + 1)
    rw [compl_mod (by omega), dot_mod, x.cm_coh]
    congr 1
    apply dot_congr (x.cm_lt m)
    rw [y.cm_coh, Nat.mod_eq_of_lt (y.cm_lt m)]

theorem comp_cm (x y : Lim) (m : Nat) : (comp x y).cm m = dot (x.cm m) (y.cm m) := by
  have h1 := dot_le (x.cm m) (y.cm m)
  have h2 := x.cm_lt m
  show 2 ^ m - 1 - (2 ^ m - 1 - dot (x.cm m) (y.cm m)) = _
  omega

theorem mul_leftDistrib (x y z : Lim) : mul x (mul y z) = mul (mul x y) (mul x z) := by
  apply Lim.ext; funext m; exact laverMul_leftDistrib _ _ _ _

theorem neg_laver (m x y : Nat) : (2 ^ m - laverMul m x y % 2 ^ m) % 2 ^ m =
    dot (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m) % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have hx := Nat.mod_lt x hp
  have hl := dot_le (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m)
  rw [laverMul_eq]
  generalize dot (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m) = d at *
  rw [Nat.mod_mod]
  by_cases h : d = 0
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
  · rw [Nat.mod_eq_of_lt (a := 2 ^ m - d) (by omega)]
    congr 1; omega

theorem comp_mul (x y z : Lim) : mul (comp x y) z = mul x (mul y z) := by
  apply Lim.ext; funext m
  show laverMul m ((comp x y).val m) (z.val m) = laverMul m (x.val m) (laverMul m (y.val m) (z.val m))
  rw [laverMul_eq m ((comp x y).val m), laverMul_eq m (x.val m)]
  congr 2
  have e1 : 2 ^ m - 1 - x.val m % 2 ^ m = x.cm m := by rw [Nat.mod_eq_of_lt (x.lt m)]; rfl
  have e2 : 2 ^ m - 1 - y.val m % 2 ^ m = y.cm m := by rw [Nat.mod_eq_of_lt (y.lt m)]; rfl
  have e3 : 2 ^ m - 1 - (comp x y).val m % 2 ^ m = (comp x y).cm m := by
    rw [Nat.mod_eq_of_lt ((comp x y).lt m)]; rfl
  rw [e1, e3, comp_cm, dot_congr (m := m) (x.cm_lt m) (neg_laver m _ _), e2, dot_assoc]

/-- The element with all coordinates `n mod 2 ^ m`. -/
def ofNat (n : Nat) : Lim where
  val m := n % 2 ^ m
  lt m := Nat.mod_lt _ (Nat.two_pow_pos m)
  coh m := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem faithful {c d : Lim} (h : ∀ x, mul c x = mul d x) : c = d := by
  apply Lim.ext; funext m
  have h1 := congrArg (fun t => t.val (m + 1)) (h (ofNat 1))
  have h2 : laverMul (m + 1) (c.val (m + 1)) (1 % 2 ^ (m + 1)) =
    laverMul (m + 1) (d.val (m + 1)) (1 % 2 ^ (m + 1)) := h1
  rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)), laverMul_one, laverMul_one] at h2
  rw [← c.coh, ← d.coh]
  have hc := c.lt (m + 1); have hd := d.lt (m + 1)
  congr 1
  generalize 2 ^ (m + 1) = N at *
  rcases Nat.lt_or_ge (c.val (m + 1) + 1) N with a | a <;>
    rcases Nat.lt_or_ge (d.val (m + 1) + 1) N with b | b
  · rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at h2; omega
  · have : d.val (m + 1) + 1 = N := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt a] at h2; omega
  · have : c.val (m + 1) + 1 = N := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt b] at h2; omega
  · omega

/-- The number code of `k`: the 2-adic integer `-2 ^ k`. -/
def code (k : Nat) : Lim where
  val m := 2 ^ m - 2 ^ min k m
  lt m := by have := Nat.two_pow_pos m; have := Nat.two_pow_pos (min k m); omega
  coh m := by
    have hp := Nat.two_pow_pos m
    rcases Nat.lt_or_ge k (m + 1) with h | h
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      have h1 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := Nat.two_pow_pos k
      rw [Nat.pow_succ, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      simp

theorem code_cm (k m : Nat) : (code k).cm m = 2 ^ min k m - 1 := by
  have h1 : 2 ^ min k m ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)
  have h2 := Nat.two_pow_pos (min k m)
  show 2 ^ m - 1 - (2 ^ m - 2 ^ min k m) = _
  omega

theorem code_comp_cm (k : Nat) (x : Lim) (m : Nat) :
    (comp (code k) x).cm m = x.cm (min k m) := by
  rw [comp_cm, code_cm, full_dot, x.cm_mod (Nat.min_le_right _ _)]

theorem pow_sub_inj {a b : Nat} (h : 2 ^ a - 1 = 2 ^ b - 1) : a = b := by
  have h1 := Nat.two_pow_pos a; have h2 := Nat.two_pow_pos b
  exact (Nat.pow_right_inj (by omega)).1 (show 2 ^ a = 2 ^ b by omega)

theorem code_inj {j k : Nat} (h : code j = code k) : j = k := by
  have h1 := congrArg (fun t => t.cm (j + k)) h
  simp only [code_cm] at h1
  have := pow_sub_inj h1; omega

/-- Idempotent masks are exactly the initial segments. -/
theorem idem_mask : ∀ m {z}, z < 2 ^ m → dot z z = z → ∃ k, k ≤ m ∧ z = 2 ^ k - 1 := by
  intro m
  induction m with
  | zero => intro z hz _; exact ⟨0, Nat.le_refl _, by simp at hz; simp [hz]⟩
  | succ m ih =>
    intro z hz hi
    by_cases hc : z < 2 ^ m
    · obtain ⟨k, hk, h⟩ := ih hc hi; exact ⟨k, by omega, h⟩
    · have hp := Nat.two_pow_pos m
      have hz' := hz
      rw [Nat.pow_succ] at hz
      obtain ⟨y, rfl⟩ : ∃ y, z = 2 ^ m + y := ⟨z - 2 ^ m, by omega⟩
      have hy : y < 2 ^ m := by omega
      have h1 := dot_mod_top hy (2 ^ m + y)
      rw [hi, Nat.add_mod_left, Nat.mod_eq_of_lt hy,
        dot_congr (w' := y) hy (by rw [Nat.add_mod_left])] at h1
      obtain ⟨k, hk, h⟩ := ih hy h1.symm
      by_cases hkm : k = m
      · refine ⟨m + 1, Nat.le_refl _, ?_⟩; rw [h, hkm, Nat.pow_succ]; omega
      · exfalso
        have hkp := Nat.two_pow_pos k
        obtain ⟨o, ho⟩ := isOrd_exists (2 ^ m + y)
        have h2 := index_of_top ho hi
        have h3 := (ho.zero_iff _).2 h2
        -- the shift formula evaluates this entry
        have hH : Hyp (2 ^ (m - k)) k := by
          apply (absorb k).hyp (e := 0) _ (Nat.one_dvd _)
          exact .top (y := 0) (.zero 0) (Nat.two_pow_pos _)
        have h4 := shift_formula hH (2 ^ (m - k) + 1) 0 hkp
        have h5 : 2 ^ k * 2 ^ (m - k) = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.mul_add, h5, Nat.mul_one, Nat.add_zero, Nat.add_zero, ← h] at h4
        have h6 : 2 ^ m + y + 1 = 2 ^ m + 2 ^ k := by omega
        rw [h6, h4] at h3
        obtain ⟨o', ho'⟩ := isOrd_exists (2 ^ m)
        have h7 := (ho'.zero_iff _).1 h3
        have h8 : o' = 0 := by
          rcases o' with _ | o'
          · rfl
          · exfalso
            have h9 : 2 ∣ 2 ^ (m - k) := by
              obtain ⟨d, hd⟩ : ∃ d, m - k = d + 1 := ⟨m - k - 1, by omega⟩
              rw [hd, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
            have h10 := Nat.dvd_trans (show 2 ∣ 2 ^ (o' + 1) from ⟨2 ^ o', by
              rw [Nat.pow_succ, Nat.mul_comm]⟩) h7
            have := (Nat.dvd_add_right h9).1 h10
            omega
        subst h8
        have h11 := (ho'.zero_iff (2 ^ (m + 1) - 1)).2 (Nat.one_dvd _)
        rw [dot_neg_one (by rw [Nat.pow_succ]; omega)] at h11
        omega

end Lim
end LaverInverseLimitCert

/-! ## Definable -/


/-!
# Constant-free definitions in the language `{*}`

Every predicate in the section `Formulas` is built from one binary operation, equality,
connectives and quantifiers over elements.
-/
namespace LaverInverseLimitCert

section Formulas
variable {T : Type} (op : T → T → T)

/-- `c = a ∘ b`. -/
def IsComp (c a b : T) : Prop := ∀ x, op c x = op a (op b x)
/-- Nonidentity idempotents of the composition. -/
def IsNum (e : T) : Prop := IsComp op e e e ∧ ¬ ∀ y, op e y = y
/-- `e ∘ x = e ∘ y`. -/
def Same (e x y : T) : Prop := ∃ c, IsComp op c e x ∧ IsComp op c e y
def Le (e f : T) : Prop := IsComp op e e f
def Lt (e f : T) : Prop := Le op e f ∧ e ≠ f
def Next (e f : T) : Prop :=
  IsNum op f ∧ Lt op e f ∧ ∀ g, IsNum op g → Lt op e g → Le op f g
/-- Membership of a number code in a set code. -/
def Mem (e x : T) : Prop := ∀ f, Next op e f → ∃ c, IsComp op c e x ∧ IsComp op c f x
def MaxMask (k a : T) : Prop := ∀ c, (∀ n, IsNum op n → Lt op n k → Mem op n a → Mem op n c) →
  ∃ u d, IsComp op d a u ∧ Same op k d c
def Period (k a i : T) : Prop := ∀ u v,
  (∃ p q, IsComp op p a u ∧ IsComp op q a v ∧ Same op k p q) ↔ Same op i u v
/-- Addition of number codes. -/
def Add (i j k : T) : Prop := ∃ a b,
  (∀ n, IsNum op n → Lt op n k → (Mem op n a ↔ ¬ Mem op n b)) ∧
  MaxMask op k a ∧ MaxMask op k b ∧ Period op k a i ∧ Period op k b j
end Formulas

namespace Lim

theorem isComp_iff (c a b : Lim) : IsComp mul c a b ↔ c = comp a b := by
  constructor
  · intro h; apply faithful; intro x; rw [h x, comp_mul]
  · intro h x; rw [h, comp_mul]

/-- Classification of the number codes. -/
theorem isNum_iff (e : Lim) : IsNum mul e ↔ ∃ k, e = code k := by
  unfold IsNum
  rw [isComp_iff]
  constructor
  · rintro ⟨h, hne⟩
    have hz : ∀ m, dot (e.cm m) (e.cm m) = e.cm m := by
      intro m; rw [← comp_cm, ← h]
    -- some coordinate is not the identity
    have ⟨m0, hm0⟩ : ∃ m, e.cm m ≠ 2 ^ m - 1 := by
      apply Classical.byContradiction
      intro hall
      apply hne
      intro y
      apply Lim.ext; funext m
      have h1 : e.cm m = 2 ^ m - 1 := Classical.byContradiction fun h2 => hall ⟨m, h2⟩
      have h2 : e.val m = 0 := by rw [val_eq, h1]; omega
      show laverMul m (e.val m) (y.val m) = y.val m
      rw [h2, laverMul_zero_left, Nat.mod_eq_of_lt (y.lt m)]
    obtain ⟨k, hk, hk2⟩ := idem_mask m0 (e.cm_lt m0) (hz m0)
    have hkm : k < m0 := by
      rcases Nat.lt_or_ge k m0 with h1 | h1
      · exact h1
      · have : k = m0 := by omega
        rw [this] at hk2; exact absurd hk2 hm0
    have hkp := Nat.two_pow_pos k
    have up : ∀ d, e.cm (m0 + d) = 2 ^ k - 1 := by
      intro d
      induction d with
      | zero => exact hk2
      | succ d ih =>
        obtain ⟨k', hk', h2⟩ := idem_mask (m0 + d + 1) (e.cm_lt _) (hz _)
        have h3 := e.cm_coh (m0 + d)
        rw [ih, h2] at h3
        have hk'p := Nat.two_pow_pos k'
        show e.cm (m0 + d + 1) = _
        rw [h2]
        rcases Nat.lt_or_ge k' (m0 + d) with h4 | h4
        · have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).2 h4
          rw [Nat.mod_eq_of_lt (by omega)] at h3; exact h3
        · exfalso
          obtain ⟨t, rfl⟩ : ∃ t, k' = m0 + d + t := ⟨k' - (m0 + d), by omega⟩
          rw [big_index, mul_add_mod' (by have := Nat.two_pow_pos (m0 + d); omega)] at h3
          have := pow_sub_inj h3
          omega
    refine ⟨k, ext_cm ?_⟩
    intro m
    rw [code_cm]
    rw [← e.cm_mod (show m ≤ m0 + m by omega), up]
    rcases Nat.le_total k m with h1 | h1
    · have : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h1
      rw [Nat.min_eq_left h1, Nat.mod_eq_of_lt (by omega)]
    · obtain ⟨t, rfl⟩ : ∃ t, k = m + t := ⟨k - m, by omega⟩
      rw [Nat.min_eq_right h1, big_index, mul_add_mod' (by have := Nat.two_pow_pos m; omega)]
  · rintro ⟨k, rfl⟩
    constructor
    · apply ext_cm; intro m; rw [code_comp_cm, code_cm, code_cm]; congr 2; omega
    · intro h
      have h1 : code k = ofNat 0 := by
        apply faithful
        intro x; rw [h x]
        apply Lim.ext; funext m
        show x.val m = laverMul m (0 % 2 ^ m) (x.val m)
        rw [Nat.zero_mod, laverMul_zero_left, Nat.mod_eq_of_lt (x.lt m)]
      have h2 := congrArg (fun t => t.cm (k + 1)) h1
      simp only [code_cm] at h2
      have h3 : (ofNat 0).cm (k + 1) = 2 ^ (k + 1) - 1 := by
        show 2 ^ (k + 1) - 1 - 0 % 2 ^ (k + 1) = _
        rw [Nat.zero_mod, Nat.sub_zero]
      rw [h3] at h2
      have := pow_sub_inj h2
      omega

theorem isNum_code (k : Nat) : IsNum mul (code k) := (isNum_iff _).2 ⟨k, rfl⟩

theorem same_iff (k : Nat) (x y : Lim) : Same mul (code k) x y ↔ x.cm k = y.cm k := by
  constructor
  · rintro ⟨c, h1, h2⟩
    rw [isComp_iff] at h1 h2
    have := code_comp_cm k x k
    rw [← h1, h2, code_comp_cm, Nat.min_self] at this
    exact this.symm
  · intro h
    refine ⟨comp (code k) x, (isComp_iff _ _ _).2 rfl, (isComp_iff _ _ _).2 (ext_cm ?_)⟩
    intro m
    rw [code_comp_cm, code_comp_cm, ← x.cm_mod (Nat.min_le_left k m), h, y.cm_mod
      (Nat.min_le_left k m)]

/-- The order of the number sort. -/
theorem le_iff (j k : Nat) : Le mul (code j) (code k) ↔ j ≤ k := by
  unfold Le
  rw [isComp_iff]
  constructor
  · intro h
    have h1 := congrArg (fun t => t.cm (j + k)) h
    simp only [code_comp_cm, code_cm] at h1
    have := pow_sub_inj h1; omega
  · intro h; apply ext_cm; intro m
    rw [code_comp_cm, code_cm, code_cm]; congr 2; omega

theorem lt_iff (j k : Nat) : Lt mul (code j) (code k) ↔ j < k := by
  unfold Lt
  rw [le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have : j ≠ k := fun h => h2 (by rw [h])
    omega
  · intro h; exact ⟨by omega, fun h1 => by have := code_inj h1; omega⟩

/-- Successor. -/
theorem next_iff (k : Nat) (f : Lim) : Next mul (code k) f ↔ f = code (k + 1) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨j, rfl⟩ := (isNum_iff _).1 h1
    rw [lt_iff] at h2
    have := (le_iff _ _).1 (h3 (code (k + 1)) (isNum_code _) ((lt_iff _ _).2 (by omega)))
    have : j = k + 1 := by omega
    rw [this]
  · rintro rfl
    refine ⟨isNum_code _, (lt_iff _ _).2 (by omega), ?_⟩
    intro g hg h
    obtain ⟨j, rfl⟩ := (isNum_iff _).1 hg
    rw [lt_iff] at h; rw [le_iff]; omega

theorem val_bit (x : Lim) {k m : Nat} (h : k < m) : (x.val m).testBit k = (x.val (k + 1)).testBit k := by
  rw [← x.val_mod (show k + 1 ≤ m by omega), Nat.testBit_mod_two_pow]; simp

/-- Membership is the binary digit. -/
theorem mem_iff (k : Nat) (x : Lim) : Mem mul (code k) x ↔ (x.val (k + 1)).testBit k = true := by
  have hp := Nat.two_pow_pos k
  have a1 := x.cm_coh k
  have a2 := x.lt (k + 1)
  have key : (x.val (k + 1)).testBit k = true ↔ x.cm (k + 1) = x.cm k := by
    rw [bit_iff, Nat.mod_eq_of_lt a2, ← a1]
    unfold cm
    rw [Nat.pow_succ] at *
    constructor
    · intro h; rw [Nat.mod_eq_of_lt (by omega)]
    · intro h
      have := Nat.mod_lt (2 ^ k * 2 - 1 - x.val (k + 1)) hp
      omega
  rw [key]
  constructor
  · intro h
    obtain ⟨c, h1, h2⟩ := h _ ((next_iff _ _).2 rfl)
    rw [isComp_iff] at h1 h2
    have e1 := code_comp_cm k x (k + 1)
    have e2 := code_comp_cm (k + 1) x (k + 1)
    rw [← h1, Nat.min_eq_left (by omega)] at e1
    rw [← h2, Nat.min_self] at e2
    rw [← e1, ← e2]
  · intro h f hf
    rw [next_iff] at hf; subst hf
    refine ⟨comp (code k) x, (isComp_iff _ _ _).2 rfl, (isComp_iff _ _ _).2 (ext_cm ?_)⟩
    intro m
    rw [code_comp_cm, code_comp_cm]
    rcases Nat.lt_or_ge k m with h1 | h1
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), h]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

theorem mem_bit {k m : Nat} (h : k < m) (x : Lim) :
    Mem mul (code k) x ↔ (x.val m).testBit k = true := by rw [mem_iff, val_bit x h]

theorem cm_bit {k m : Nat} (h : k < m) (x : Lim) :
    (x.cm m).testBit k = true ↔ ¬ Mem mul (code k) x := by
  have e : x.cm m = 2 ^ m - (x.val m + 1) := by unfold cm; omega
  rw [mem_bit h, e, Nat.testBit_two_pow_sub_succ (x.lt m)]
  simp [h]

/-- Extensionality for set codes. -/
theorem ext_mem {x y : Lim} (h : ∀ k, Mem mul (code k) x ↔ Mem mul (code k) y) : x = y := by
  apply Lim.ext; funext m
  apply Nat.eq_of_testBit_eq
  intro i
  rcases Nat.lt_or_ge i m with h1 | h1
  · have := h i
    rw [mem_bit h1, mem_bit h1] at this
    exact Bool.eq_iff_iff.2 this
  · have hp : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
    have a := x.lt m; have b := y.lt m
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- **Full powerset semantics**: every set of naturals has a code. -/
theorem comprehension (S : Nat → Prop) : ∃ x : Lim, ∀ k, Mem mul (code k) x ↔ S k := by
  classical
  let v : Nat → Nat := fun m => Nat.rec 0 (fun n s => (if S n then 2 ^ n else 0) + s) m
  have vs : ∀ m, v (m + 1) = (if S m then 2 ^ m else 0) + v m := fun _ => rfl
  have vl : ∀ m, v m < 2 ^ m := by
    intro m
    induction m with
    | zero => exact Nat.one_pos
    | succ m ih => rw [vs, Nat.pow_succ]; split <;> omega
  refine ⟨⟨v, vl, ?_⟩, ?_⟩
  · intro m; rw [vs]
    split
    · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (vl m)]
    · rw [Nat.zero_add, Nat.mod_eq_of_lt (vl m)]
  · intro k
    have := vl k
    rw [mem_iff, bit_iff]
    show 2 ^ k ≤ v (k + 1) % 2 ^ (k + 1) ↔ _
    rw [Nat.mod_eq_of_lt (vl (k + 1)), vs]
    split
    · rename_i h; simp [h]
    · rename_i h; simp only [h, iff_false]; omega

/-! ### Addition -/

theorem ofNat_val {n k : Nat} (h : n < 2 ^ k) : (ofNat n).val k = n := Nat.mod_eq_of_lt h

theorem exists_cm {w k : Nat} (h : w < 2 ^ k) : ∃ x : Lim, x.cm k = w :=
  ⟨ofNat (2 ^ k - 1 - w), by unfold cm; rw [ofNat_val (by omega)]; omega⟩

theorem maxMask_iff (k : Nat) (a : Lim) : MaxMask mul (code k) a ↔ Full (a.cm k) := by
  have hsub : ∀ c : Lim, (∀ n, IsNum mul n → Lt mul n (code k) → Mem mul n a → Mem mul n c) ↔
      Sub (c.cm k) (a.cm k) := by
    intro c
    constructor
    · intro h i hi
      have hik : i < k := by
        rcases Nat.lt_or_ge i k with h1 | h1
        · exact h1
        · have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
          have b := c.cm_lt k
          rw [Nat.testBit_lt_two_pow (by omega)] at hi; exact absurd hi (by simp)
      rw [cm_bit hik] at hi ⊢
      exact fun h1 => hi (h _ (isNum_code i) ((lt_iff _ _).2 hik) h1)
    · intro h n hn hlt h1
      obtain ⟨i, rfl⟩ := (isNum_iff _).1 hn
      have hik := (lt_iff _ _).1 hlt
      apply Classical.byContradiction
      intro h2
      exact (cm_bit hik a).1 (h i ((cm_bit hik c).2 h2)) h1
  constructor
  · intro h w hw
    have hl := hw.le
    obtain ⟨c, hc⟩ := exists_cm (w := w) (k := k) (by have := a.cm_lt k; omega)
    obtain ⟨u, d, h1, h2⟩ := h c ((hsub c).2 (by rw [hc]; exact hw))
    rw [isComp_iff] at h1; subst h1
    rw [same_iff, comp_cm, hc] at h2
    exact ⟨_, h2⟩
  · intro h c hc
    obtain ⟨u, hu⟩ := h _ ((hsub c).1 hc)
    obtain ⟨x, hx⟩ := exists_cm (w := u % 2 ^ k) (k := k) (Nat.mod_lt _ (Nat.two_pow_pos k))
    refine ⟨x, _, (isComp_iff _ _ _).2 rfl, ?_⟩
    rw [same_iff, comp_cm, hx, ← hu]
    exact dot_congr (a.cm_lt k) (Nat.mod_mod _ _)

theorem period_iff (k i : Nat) (a : Lim) : Period mul (code k) a (code i) ↔ IsOrd (a.cm k) i := by
  have red : ∀ u v : Lim, (∃ p q, IsComp mul p a u ∧ IsComp mul q a v ∧ Same mul (code k) p q) ↔
      dot (a.cm k) (u.cm k) = dot (a.cm k) (v.cm k) := by
    intro u v
    constructor
    · rintro ⟨p, q, h1, h2, h3⟩
      rw [isComp_iff] at h1 h2; subst h1 h2
      rw [same_iff, comp_cm, comp_cm] at h3; exact h3
    · intro h
      exact ⟨_, _, (isComp_iff _ _ _).2 rfl, (isComp_iff _ _ _).2 rfl, by
        rw [same_iff, comp_cm, comp_cm]; exact h⟩
  obtain ⟨o, ho⟩ := isOrd_exists (a.cm k)
  have hok := isOrd_le ho (a.cm_lt k)
  -- at the true exponent the defining equivalence holds
  have main : ∀ u v : Lim, dot (a.cm k) (u.cm k) = dot (a.cm k) (v.cm k) ↔ u.cm o = v.cm o := by
    intro u v
    rw [← u.cm_mod hok, ← v.cm_mod hok]
    constructor
    · intro h
      obtain ⟨t, ht1, ht2⟩ : ∃ t, t + u.cm k % 2 ^ o = 2 ^ o ∧ 1 ≤ t := by
        have := Nat.mod_lt (u.cm k) (Nat.two_pow_pos o)
        exact ⟨2 ^ o - u.cm k % 2 ^ o, by omega, by omega⟩
      -- run the recursion down to a zero
      have step : ∀ t u v, dot (a.cm k) u = dot (a.cm k) v → t ≤ u → t ≤ v →
          dot (a.cm k) (u - t) = dot (a.cm k) (v - t) := by
        intro t u v h h1 h2
        apply dot_down t
        rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]; exact h
      have half : ∀ u v, dot (a.cm k) u = dot (a.cm k) v → u % 2 ^ o ≤ v % 2 ^ o := by
        intro u v h
        rw [ho.congr (w := u) (w' := u % 2 ^ o) (Nat.mod_mod _ _).symm,
          ho.congr (w := v) (w' := v % 2 ^ o) (Nat.mod_mod _ _).symm] at h
        rcases Nat.lt_or_ge (v % 2 ^ o) (u % 2 ^ o) with h1 | h1
        · exfalso
          have h2 := step (v % 2 ^ o) _ _ h (by omega) (Nat.le_refl _)
          rw [Nat.sub_self, dot_zero, ho.zero_iff] at h2
          have h3 := Nat.le_of_dvd (by omega) h2
          have := Nat.mod_lt u (Nat.two_pow_pos o)
          omega
        · exact h1
      exact Nat.le_antisymm (half _ _ h) (half _ _ h.symm)
    · intro h; exact ho.congr h
  constructor
  · intro h
    have h1 : ∀ u v : Lim, u.cm o = v.cm o ↔ u.cm i = v.cm i := by
      intro u v; rw [← main, ← red, h u v, same_iff]
    have le_of : ∀ p q : Nat, (∀ u v : Lim, u.cm p = v.cm p → u.cm q = v.cm q) → q ≤ p := by
      intro p q h2
      rcases Nat.lt_or_ge p q with h3 | h3
      · exfalso
        have h4 := h2 (code p) (code q) (by rw [code_cm, code_cm]; congr 2; omega)
        rw [code_cm, code_cm] at h4
        have := pow_sub_inj h4; omega
      · exact h3
    have : i = o := Nat.le_antisymm (le_of _ _ fun u v => (h1 u v).1) (le_of _ _ fun u v => (h1 u v).2)
    rw [this]; exact ho
  · intro h u v
    have := ho.unique h
    subst this
    rw [red, main, same_iff]

/-- **Addition is defined by the constant-free formula `Add`.** -/
theorem add_iff (i j k : Nat) : Add mul (code i) (code j) (code k) ↔ i + j = k := by
  have compl : ∀ a b : Lim, (∀ n, IsNum mul n → Lt mul n (code k) →
      (Mem mul n a ↔ ¬ Mem mul n b)) ↔ a.cm k + b.cm k + 1 = 2 ^ k := by
    intro a b
    have hp := Nat.two_pow_pos k
    have ha := a.lt k
    have hbits : a.cm k = b.val k ↔ a.cm k + b.cm k + 1 = 2 ^ k := by
      have := b.lt k; have := a.cm_lt k; unfold cm at *; omega
    rw [← hbits]
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rcases Nat.lt_or_ge i k with h1 | h1
      · apply Bool.eq_iff_iff.2
        rw [cm_bit h1, ← mem_bit h1, h _ (isNum_code i) ((lt_iff _ _).2 h1)]
        exact Classical.not_not
      · have hq : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
        have := b.lt k; have := a.cm_lt k
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
    · intro h n hn hlt
      obtain ⟨i, rfl⟩ := (isNum_iff _).1 hn
      have hik := (lt_iff _ _).1 hlt
      rw [mem_bit hik b, ← h, cm_bit hik]
      exact Classical.not_not.symm
  constructor
  · rintro ⟨a, b, h1, h2, h3, h4, h5⟩
    rw [compl] at h1
    exact partition_sound h1 ((maxMask_iff _ _).1 h2) ((maxMask_iff _ _).1 h3)
      ((period_iff _ _ _).1 h4) ((period_iff _ _ _).1 h5)
  · intro h
    obtain ⟨Z, W, h1, h2, h3, h4, h5⟩ := partition_lemma i j
    rw [h] at h1
    obtain ⟨a, ha⟩ := exists_cm (w := Z) (k := k) (by omega)
    obtain ⟨b, hb⟩ := exists_cm (w := W) (k := k) (by omega)
    refine ⟨a, b, (compl a b).2 (by rw [ha, hb]; exact h1), ?_, ?_, ?_, ?_⟩
    · rw [maxMask_iff, ha]; exact h2
    · rw [maxMask_iff, hb]; exact h3
    · rw [period_iff, ha]; exact h4
    · rw [period_iff, hb]; exact h5

/-! ### Rigidity -/

/-- **Rigidity**: a surjective, injective homomorphism of the inverse limit is the identity. -/
theorem rigid (σ τ : Lim → Lim) (hστ : ∀ x, σ (τ x) = x) (hτσ : ∀ x, τ (σ x) = x)
    (hom : ∀ x y, σ (mul x y) = mul (σ x) (σ y)) : ∀ x, σ x = x := by
  have inj : ∀ {x y}, σ x = σ y → x = y := fun {x y} h => by rw [← hτσ x, h, hτσ]
  have hc : ∀ c a b, IsComp mul (σ c) (σ a) (σ b) ↔ IsComp mul c a b := by
    intro c a b
    constructor
    · intro h x; apply inj; rw [hom, hom, hom]; exact h _
    · intro h x; rw [← hστ x, ← hom, ← hom, ← hom, h]
  have hn : ∀ e, IsNum mul (σ e) ↔ IsNum mul e := by
    intro e
    unfold IsNum
    rw [hc]
    have : (∀ y, mul (σ e) y = y) ↔ ∀ y, mul e y = y := by
      constructor
      · intro h y; apply inj; rw [hom]; exact h _
      · intro h y; rw [← hστ y, ← hom, h]
    rw [this]
  -- the order of the number codes is preserved, hence so is every code
  have ex : ∀ k, ∃ j, σ (code k) = code j := fun k => (isNum_iff _).1 ((hn _).2 (isNum_code k))
  have ex' : ∀ j, ∃ k, σ (code k) = code j := by
    intro j
    have h1 : IsNum mul (τ (code j)) := by rw [← hn, hστ]; exact isNum_code j
    obtain ⟨k, hk⟩ := (isNum_iff _).1 h1
    exact ⟨k, by rw [← hk, hστ]⟩
  have mono : ∀ a b i j, σ (code a) = code i → σ (code b) = code j → (i ≤ j ↔ a ≤ b) := by
    intro a b i j h1 h2
    rw [← le_iff, ← le_iff, ← h1, ← h2]; exact hc _ _ _
  have fixed : ∀ k, σ (code k) = code k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨j, hj⟩ := ex k
      obtain ⟨l, hl⟩ := ex' k
      have h1 : ¬ j < k := by
        intro h
        have := code_inj (inj ((ih j h).trans hj.symm))
        omega
      have h2 : ¬ l < k := by
        intro h
        have := code_inj ((ih l h).symm.trans hl)
        omega
      have h3 := (mono k l j k hj hl).2 (by omega)
      have : j = k := by omega
      rw [hj, this]
  intro x
  apply ext_mem
  intro k
  constructor
  · intro h f hf
    obtain ⟨c, h1, h2⟩ := h f hf
    rw [next_iff] at hf; subst hf
    refine ⟨τ c, ?_, ?_⟩
    · rw [← hc, hστ, fixed]; exact h1
    · rw [← hc, hστ, fixed]; exact h2
  · intro h f hf
    obtain ⟨c, h1, h2⟩ := h f hf
    rw [next_iff] at hf; subst hf
    refine ⟨σ c, ?_, ?_⟩
    · have := (hc _ _ _).2 h1; rwa [fixed] at this
    · have := (hc _ _ _).2 h2; rwa [fixed] at this

end Lim
end LaverInverseLimitCert

/-!
## Finite certificates and quantifier-free tests

All underlying quantifiers of the finite mask certificate have explicit finite
bounds. The endpoint `w = 2^m` tests the return to column zero.
-/
namespace LaverInverseLimitCert

def FullAt (m z : Nat) : Prop :=
  ∀ w : Nat, w < 2 ^ m → (∀ i : Nat, i < m → w.testBit i = true → z.testBit i = true) →
    ∃ u : Nat, u < 2 ^ m ∧ dot z u = w

def PeriodAt (m z i : Nat) : Prop :=
  i ≤ m ∧ ∀ w : Nat, w ≤ 2 ^ m → (dot z w = 0 ↔ w % 2 ^ i = 0)

def PartitionAt (m i j : Nat) : Prop :=
  ∃ Z, Z < 2 ^ m ∧ ∃ W, W < 2 ^ m ∧ Z + W + 1 = 2 ^ m ∧
    FullAt m Z ∧ FullAt m W ∧ PeriodAt m Z i ∧ PeriodAt m W j

theorem fullAt_iff {m z : Nat} (hz : z < 2 ^ m) : FullAt m z ↔ Full z := by
  constructor
  · intro h w hw
    obtain ⟨u, _, hu⟩ := h w (Nat.lt_of_le_of_lt hw.le hz) (fun i _ => hw i)
    exact ⟨u, hu⟩
  · intro h w hw hbits
    have hsub : Sub w z := by
      intro i hi
      have hm : (w % 2 ^ m).testBit i = true := by rw [Nat.mod_eq_of_lt hw]; exact hi
      rw [Nat.testBit_mod_two_pow] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hbits i hm.1 hi
    obtain ⟨u, hu⟩ := h w hsub
    refine ⟨u % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    exact (dot_congr hz (Nat.mod_mod _ _)).trans hu

theorem periodAt_iff {m z i : Nat} (hz : z < 2 ^ m) : PeriodAt m z i ↔ IsOrd z i := by
  constructor
  · rintro ⟨hi, h⟩
    obtain ⟨o, ho⟩ := isOrd_exists z
    have hi' : 2 ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hi
    have ho' : 2 ^ o ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (isOrd_le ho hz)
    have h1 : 2 ^ o ∣ 2 ^ i := (ho.zero_iff _).1 ((h _ hi').2 (Nat.mod_self _))
    have h2 : 2 ^ i ∣ 2 ^ o :=
      Nat.dvd_of_mod_eq_zero ((h _ ho').1 ((ho.zero_iff _).2 (Nat.dvd_refl _)))
    have eq : o = i := (Nat.pow_right_inj (by omega)).1 (Nat.dvd_antisymm h1 h2)
    rw [← eq]
    exact ho
  · intro h
    refine ⟨isOrd_le h hz, ?_⟩
    intro w _
    rw [h.zero_iff w]
    exact ⟨fun d => Nat.mod_eq_zero_of_dvd d, fun e => Nat.dvd_of_mod_eq_zero e⟩

/-- The bounded decision relation is exact, including zero width and empty masks. -/
theorem partition_iff (m i j : Nat) : PartitionAt m i j ↔ i + j = m := by
  constructor
  · rintro ⟨Z, hZ, W, hW, hc, fZ, fW, pZ, pW⟩
    exact partition_sound hc ((fullAt_iff hZ).1 fZ) ((fullAt_iff hW).1 fW)
      ((periodAt_iff hZ).1 pZ) ((periodAt_iff hW).1 pW)
  · intro h
    subst m
    obtain ⟨Z, W, hc, fZ, fW, pZ, pW⟩ := partition_lemma i j
    have hZ : Z < 2 ^ (i + j) := by omega
    have hW : W < 2 ^ (i + j) := by omega
    exact ⟨Z, hZ, W, hW, hc, (fullAt_iff hZ).2 fZ, (fullAt_iff hW).2 fW,
      (periodAt_iff hZ).2 pZ, (periodAt_iff hW).2 pW⟩

/-- Zero of the shelf in the ordinary residue convention. -/
def QFZero {T : Type} (op : T → T → T) (x : T) : Prop := op x x = x

/-- A test using only one variable and no bound variable. -/
def QFNum {T : Type} (op : T → T → T) (x : T) : Prop :=
  QFZero op (op x x) ∧ ¬ QFZero op x

theorem finite_zero {m a : Nat} (ha : a < 2 ^ m) : QFZero (laverMul m) a ↔ a = 0 := by
  unfold QFZero
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos a with h0 | hp
    · exact h0
    · have e := Lim.neg_laver m a a
      rw [h, Nat.mod_eq_of_lt ha] at e
      have b := dot_le (2 ^ m - 1 - a) (2 ^ m - a)
      rw [Nat.mod_eq_of_lt (a := 2 ^ m - a) (by omega), Nat.mod_eq_of_lt (by omega)] at e
      omega
  · intro h
    rw [h, laverMul_zero_right]

theorem product_zero_iff {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    laverMul m a b = 0 ↔ dot (2 ^ m - 1 - a) (2 ^ m - b) = 0 := by
  constructor
  · intro h
    have e := Lim.neg_laver m a b
    have d := dot_le (2 ^ m - 1 - a) (2 ^ m - b)
    rw [h, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)] at e
    exact e.symm
  · intro h
    rw [laverMul_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, h, Nat.sub_zero, Nat.mod_self]

/-- In ordinary coordinates the square is zero exactly at composition idempotents. -/
theorem square_zero_iff {m a : Nat} (ha : a < 2 ^ m) :
    laverMul m a a = 0 ↔ dot (2 ^ m - 1 - a) (2 ^ m - 1 - a) = 2 ^ m - 1 - a := by
  have e : 2 ^ m - a = 2 ^ m - 1 - a + 1 := by omega
  rw [product_zero_iff ha ha, e]
  constructor
  · intro h
    rw [dot_step (2 ^ m - 1 - a) (2 ^ m - 1 - a), ite_eq_left h]
  · intro h
    obtain ⟨o, ho⟩ := isOrd_exists (2 ^ m - 1 - a)
    exact (ho.zero_iff _).2 (index_of_top ho h)

theorem finite_num {m a : Nat} (ha : a < 2 ^ m) :
    QFNum (laverMul m) a ↔ ∃ i, i < m ∧ a = 2 ^ m - 2 ^ i := by
  unfold QFNum
  rw [finite_zero (laverMul_lt _ _ _), square_zero_iff ha, finite_zero ha]
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨i, hi, hcm⟩ := Lim.idem_mask m (z := 2 ^ m - 1 - a) (by omega) h
    have hp := Nat.two_pow_pos i
    have hlt : i < m := by
      rcases Nat.lt_or_ge i m with hl | hl
      · exact hl
      · have he : i = m := by omega
        rw [he] at hcm
        omega
    exact ⟨i, hlt, by omega⟩
  · rintro ⟨i, hi, h⟩
    have hl : 2 ^ i < 2 ^ m := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).2 hi
    have hp := Nat.two_pow_pos i
    have he : 2 ^ m - 1 - a = 2 ^ i - 1 := by omega
    refine ⟨?_, by omega⟩
    rw [he, full_dot, Nat.mod_eq_of_lt (by omega)]

/-- The comparison also works with the top cut at index m. -/
theorem finite_le {m i j : Nat} (hi : i ≤ m) (hj : j ≤ m) :
    QFZero (laverMul m) (laverMul m (2 ^ m - 2 ^ i) (2 ^ m - 2 ^ j)) ↔ i ≤ j := by
  have h1 : 2 ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hi
  have h2 : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hj
  have hp := Nat.two_pow_pos i
  have hq := Nat.two_pow_pos j
  have a : 2 ^ m - 2 ^ i < 2 ^ m := by omega
  have b : 2 ^ m - 2 ^ j < 2 ^ m := by omega
  have e : 2 ^ m - 1 - (2 ^ m - 2 ^ i) = 2 ^ i - 1 := by omega
  have f : 2 ^ m - (2 ^ m - 2 ^ j) = 2 ^ j := by omega
  rw [finite_zero (laverMul_lt _ _ _), product_zero_iff a b, e, f, full_dot]
  constructor
  · intro h
    exact (Nat.pow_dvd_pow_iff_le_right (by omega)).1 (Nat.dvd_of_mod_eq_zero h)
  · intro h
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)

namespace Lim

theorem qfZero_iff (x : Lim) : QFZero mul x ↔ ∀ y, mul x y = y := by
  unfold QFZero
  constructor
  · intro h y
    apply Lim.ext
    funext m
    have hz := (finite_zero (x.lt m)).1 (congrArg (fun t : Lim => t.val m) h)
    show laverMul m (x.val m) (y.val m) = y.val m
    rw [hz, laverMul_zero_left, Nat.mod_eq_of_lt (y.lt m)]
  · intro h
    exact h x

theorem qfIdem_iff (x : Lim) : QFZero mul (mul x x) ↔ IsComp mul x x x := by
  unfold QFZero
  rw [isComp_iff]
  constructor
  · intro h
    apply ext_cm
    intro m
    have hs := (finite_zero ((mul x x).lt m)).1 (congrArg (fun t : Lim => t.val m) h)
    rw [comp_cm]
    exact ((square_zero_iff (x.lt m)).1 hs).symm
  · intro h
    apply Lim.ext
    funext m
    apply (finite_zero ((mul x x).lt m)).2
    apply (square_zero_iff (x.lt m)).2
    show dot (x.cm m) (x.cm m) = x.cm m
    rw [← comp_cm, ← h]

theorem qfNum_iff (x : Lim) : QFNum mul x ↔ ∃ i, x = code i := by
  unfold QFNum
  rw [qfIdem_iff, qfZero_iff]
  exact isNum_iff x

theorem qfLe_iff (i j : Nat) : QFZero mul (mul (code i) (code j)) ↔ i ≤ j := by
  unfold QFZero
  have step : ∀ m, QFZero (laverMul m) ((mul (code i) (code j)).val m) ↔ min i m ≤ min j m :=
    fun m => finite_le (Nat.min_le_right i m) (Nat.min_le_right j m)
  constructor
  · intro h
    have hh := (step (i + j)).1 (congrArg (fun t : Lim => t.val (i + j)) h)
    omega
  · intro h
    apply Lim.ext
    funext m
    exact (step m).2 (by omega)

end Lim
end LaverInverseLimitCert

/-!
## Yang–Baxter equation

The two maps below apply `R(x,y) = (op x y, x)` to adjacent pairs.
The braid relation here makes no assumption that R is invertible.
-/
namespace LaverInverseLimitCert

section Braid
variable {T : Type} (op : T → T → T)

def cross12 (p : T × T × T) : T × T × T :=
  (op p.1 p.2.1, p.1, p.2.2)

def cross23 (p : T × T × T) : T × T × T :=
  (p.1, op p.2.1 p.2.2, p.2.1)

def BraidLaw : Prop := ∀ a b c : T,
  cross12 op (cross23 op (cross12 op (a, b, c))) =
  cross23 op (cross12 op (cross23 op (a, b, c)))

theorem braid_of_ld (ld : ∀ a b c : T, op a (op b c) = op (op a b) (op a c)) :
    BraidLaw op := by
  intro a b c
  change (op (op a b) (op a c), op a b, a) = (op a (op b c), op a b, a)
  rw [ld a b c]

end Braid

theorem finite_braid (m : Nat) : BraidLaw (laverMul m) :=
  braid_of_ld (laverMul m) (laverMul_leftDistrib m)

theorem limit_braid : BraidLaw Lim.mul :=
  braid_of_ld Lim.mul Lim.mul_leftDistrib

end LaverInverseLimitCert
