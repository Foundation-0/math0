import A380592Congruence.Block

/-!
# Counting patterns

The number of patterns on `q` distances with `h` matches that have a winner is
`2 ^ h * choose q h`. This gives the exact number of level tables fixed by all block rotations.
-/

namespace A380592

/-- Binomial coefficients by the Pascal recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, h + 1 => choose n h + choose n (h + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

/-- `(h + 1) * choose (m + 1) (h + 1) = (m + 1) * choose m h`. -/
theorem choose_absorb : ∀ m h, (h + 1) * choose (m + 1) (h + 1) = (m + 1) * choose m h
  | 0, 0 => rfl
  | 0, h + 1 => by show (h + 2) * (0 + 0) = _; rw [Nat.mul_zero]; rfl
  | m + 1, 0 => by
    have := choose_absorb m 0
    rw [Nat.zero_add, Nat.one_mul, choose_zero_right] at this
    show (0 + 1) * (choose (m + 1) 0 + choose (m + 1) 1) = _
    rw [this, choose_zero_right, Nat.zero_add, Nat.one_mul, Nat.mul_one, Nat.mul_one, Nat.add_comm]
  | m + 1, h + 1 => by
    have h1 := choose_absorb m h
    have h2 := choose_absorb m (h + 1)
    show (h + 2) * (choose (m + 1) (h + 1) + choose (m + 1) (h + 2)) = _
    have h3 : choose (m + 1) (h + 1) = choose m h + choose m (h + 1) := rfl
    rw [Nat.mul_add, h2, Nat.succ_mul (h + 1), h1, Nat.succ_mul (m + 1), Nat.add_right_comm,
      ← Nat.mul_add, ← h3]

/-- Splitting off the result at the first distance. -/
theorem weight_succ {q : Nat} (D : Pattern (q + 1)) :
    weight D = (D 0).decisive + weight fun d => D d.succ := sum_fin_succ _

/-- The patterns whose first result is `o` correspond to patterns on one distance fewer. -/
theorem card_pattern_first (q h : Nat) (o : Outcome) :
    card {D : {D : Pattern (q + 1) // weight D = h} // D.1 0 = o} =
      card {D : Pattern q // o.decisive + weight D = h} :=
  card_congr
    (fun D => ⟨fun d => D.1.1 d.succ, by have := D.1.2; rwa [weight_succ, D.2] at this⟩)
    (fun D => ⟨⟨fun d => Fin.cases o D.1 d, by rw [weight_succ]; exact D.2⟩, rfl⟩)
    (fun D => Subtype.ext (Subtype.ext (funext fun d => by
      refine Fin.cases ?_ (fun d => ?_) d
      · exact D.2.symm
      · rfl)))
    (fun _ => rfl)

theorem one_add_ne {x y : Nat} (hx : x = 1) : x + y ≠ 0 := by
  rw [hx, Nat.add_comm]; exact Nat.succ_ne_zero _

theorem one_add_iff {x y h : Nat} (hx : x = 1) : x + y = h + 1 ↔ y = h := by
  rw [hx, Nat.add_comm]; exact Nat.succ_inj

/-- There are exactly `2 ^ h * choose q h` patterns with `h` decisive distances. -/
theorem card_pattern : ∀ q h, card {D : Pattern q // weight D = h} = 2 ^ h * choose q h
  | 0, 0 => by decide
  | 0, h + 1 => by
    rw [show choose 0 (h + 1) = 0 from rfl, Nat.mul_zero]
    exact card_empty fun D => absurd D.2 (Nat.succ_ne_zero h).symm
  | q + 1, h => by
    rw [card_fibres fun D : {D : Pattern (q + 1) // weight D = h} => D.1 0]
    show card {D : {D : Pattern (q + 1) // weight D = h} // D.1 0 = .win} +
      (card {D : {D : Pattern (q + 1) // weight D = h} // D.1 0 = .draw} +
      (card {D : {D : Pattern (q + 1) // weight D = h} // D.1 0 = .loss} + 0)) = _
    rw [card_pattern_first, card_pattern_first, card_pattern_first]
    have hd : card {D : Pattern q // Outcome.draw.decisive + weight D = h} =
        2 ^ h * choose q h := by
      rw [← card_pattern q h]
      exact card_congr (fun D => ⟨D.1, (Nat.zero_add _).symm.trans D.2⟩)
        (fun D => ⟨D.1, (Nat.zero_add _).trans D.2⟩) (fun _ => rfl) (fun _ => rfl)
    rw [hd]
    cases h with
    | zero =>
      have h0 : ∀ o : Outcome, o.decisive = 1 → card {D : Pattern q // o.decisive + weight D = 0} = 0 :=
        fun o ho => card_empty fun D => one_add_ne ho D.2
      rw [h0 .win rfl, h0 .loss rfl, choose_zero_right, choose_zero_right]
    | succ h =>
      have h1 : ∀ o : Outcome, o.decisive = 1 →
          card {D : Pattern q // o.decisive + weight D = h + 1} = 2 ^ h * choose q h := fun o ho => by
        rw [← card_pattern q h]
        exact card_congr
          (fun D => ⟨D.1, (one_add_iff ho).mp D.2⟩) (fun D => ⟨D.1, (one_add_iff ho).mpr D.2⟩)
          (fun _ => rfl) (fun _ => rfl)
      rw [h1 .win rfl, h1 .loss rfl, Nat.add_comm (2 ^ (h + 1) * _), ← Nat.add_assoc]
      show _ = 2 ^ (h + 1) * (choose q h + choose q (h + 1))
      rw [Nat.mul_add, Nat.pow_succ, Nat.mul_two, Nat.add_mul (2 ^ h) (2 ^ h) (choose q h)]
      rfl

/-- Families of `k + 1` patterns of equal weight, sorted by the common weight. -/
theorem card_equal_weight (k q : Nat) :
    card {D : Fin (k + 1) → Pattern q // ∀ a b, weight (D a) = weight (D b)} =
      sum fun h : Fin (q + 1) => (2 ^ h.val * choose q h.val) ^ (k + 1) := by
  rw [card_fibres fun D : {D : Fin (k + 1) → Pattern q // ∀ a b, weight (D a) = weight (D b)} =>
    (⟨weight (D.1 0), Nat.lt_succ_of_le (weight_le _)⟩ : Fin (q + 1))]
  refine sum_congr fun h => ?_
  have e : card (Fin (k + 1) → {D : Pattern q // weight D = h.val}) =
      (2 ^ h.val * choose q h.val) ^ (k + 1) := by rw [card_fun, card_fin, card_pattern]
  rw [← e]
  exact card_congr
    (fun D a => ⟨D.1.1 a, (D.1.2 a 0).trans (congrArg Fin.val D.2)⟩)
    (fun D => ⟨⟨fun a => (D a).1, fun a b => (D a).2.trans (D b).2.symm⟩, Fin.ext (D 0).2⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- **Exact count of fixed tables.** For `k + 1` blocks of `q + 1` teams, the level tables fixed by
every block rotation number `a (k + 1)` times the sum over `h ≤ q` of
`(2 ^ h * choose q h) ^ (k + 1)`. No primality is needed. -/
theorem card_fixed (k q : Nat) :
    card {T : LevelTable (Fin (k + 1) × Fin (q + 1)) // ∀ c, act c T = T} =
      a (k + 1) * sum fun h : Fin (q + 1) => (2 ^ h.val * choose q h.val) ^ (k + 1) := by
  rw [card_fixed_eq, card_equal_weight]

end A380592
