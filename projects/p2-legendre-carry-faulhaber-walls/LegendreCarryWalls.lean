/-
  LegendreCarryWalls.lean
  Pure-Init Lean 4 (v4.36.0) formalization of Legendre-carry factorial valuations,
  base-p digit sums, exact carry surplus over linear approximations, supporting-ray
  collinearity of (p^k, d - v_p(d!)), general p^2/p^3 wall-breakdown theorems, and
  concrete certificates for p in {3, 5, 7}.

  Zero Mathlib imports. Zero axioms (`#print axioms` is `[]` for every theorem —
  no `propext`, no `Quot.sound`, no `Classical.choice`, no `sorry`, no `native_decide`).
-/

namespace LegendreCarryWalls

/-- Fuel-bounded Legendre factorial valuation `∑_{j ≥ 1} ⌊n / p^j⌋`. -/
def vpFactFuel (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n + 1 => (n + 1) / p + vpFactFuel p fuel ((n + 1) / p)

/-- Exact Legendre factorial valuation `v_p(n!)`. -/
def vpFact (p n : Nat) : Nat := vpFactFuel p n n

/-- Fuel-bounded base-`p` digit sum `s_p(n)`. -/
def digitSumFuel (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n + 1 => (n + 1) % p + digitSumFuel p fuel ((n + 1) / p)

/-- Exact base-`p` digit sum `s_p(n)`. -/
def digitSum (p n : Nat) : Nat := digitSumFuel p n n

/-- Newton-polygon order `g_p(d) = d - v_p(d!)`. -/
def order (p d : Nat) : Nat := d - vpFact p d

/-- Linear floor approximation `M - ⌊M / p⌋`. -/
def linearFloorOrder (p M : Nat) : Nat := M - M / p

/-- Naive filtration bound `B(K, r) = (K + 1) * r - C(K - 1, 2)`. -/
def naiveBound (K r : Nat) : Nat := (K + 1) * r - (K - 1) * (K - 2) / 2

/-- Linear-floor prediction `B(K, r) - ⌊(K + 1) / p⌋`. -/
def linearFloor (p K r : Nat) : Nat := naiveBound K r - (K + 1) / p

/-- Sum `∑_{j = 1}^{n} j` computed structurally. -/
def sumUpTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo n + (n + 1)

def sumRange (a b : Nat) : Nat := sumUpTo b - sumUpTo (a - 1)

/-- Genus-1 CM (single-trace, `h = 1`) base valuation `B(K, r) - K^2`. -/
def cmBase (K r : Nat) : Nat := naiveBound K r - K * K

/-- Genus-1 CM linear-floor valuation `cmBase(K, r) - ⌊(K + 1) / p⌋`. -/
def cmLinearFloor (p K r : Nat) : Nat := cmBase K r - (K + 1) / p

/-- Genus-1 CM eigen-mode order at `r = 3K - 1` for surviving mode order `ord_d`. -/
def cmActualOrder (K ord_d : Nat) : Nat :=
  sumRange 3 K + (K * K + 2 * K) + ord_d

/-! ### 0. Self-contained axiom-free `Nat` arithmetic & Euclidean `div`/`mod` lemmas -/

private theorem succ_ne_zero_af (n : Nat) : n + 1 ≠ 0 :=
  fun h => Nat.noConfusion h

private theorem pow_one_af (p : Nat) : p ^ 1 = p := by
  rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem add_right_cancel_af {a b : Nat} : ∀ {c : Nat}, a + c = b + c → a = b
  | 0, h => h
  | _ + 1, h => add_right_cancel_af (Nat.succ.inj h)

private theorem succ_sub_succ_af (a : Nat) : ∀ b, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (succ_sub_succ_af a b)

private theorem add_sub_cancel_af (a : Nat) : ∀ b, (a + b) - b = a
  | 0 => rfl
  | b + 1 => by
      change (a + b + 1) - (b + 1) = a
      rw [succ_sub_succ_af, add_sub_cancel_af a b]

private theorem add_sub_cancel_left_af (a b : Nat) : (a + b) - a = b := by
  rw [Nat.add_comm, add_sub_cancel_af]

private theorem sub_add_cancel_af : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
      rw [succ_sub_succ_af]
      change ((a - b) + b) + 1 = a + 1
      exact congrArg Nat.succ (sub_add_cancel_af (Nat.le_of_succ_le_succ h))

private theorem sub_sub_af (a b : Nat) : ∀ c, a - b - c = a - (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.pred (sub_sub_af a b c)

private theorem le_sub_of_add_le_af : ∀ {a b c : Nat}, a + b ≤ c → a ≤ c - b
  | _, 0, _, h => h
  | _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _, b + 1, c + 1, h => by
      rw [succ_sub_succ_af]
      exact le_sub_of_add_le_af (Nat.le_of_succ_le_succ h)

private theorem not_le_of_lt_af : ∀ {a b : Nat}, a < b → ¬(b ≤ a)
  | 0, _ + 1, _, hba => Nat.not_succ_le_zero _ hba
  | _ + 1, 0, hab, _ => Nat.not_succ_le_zero _ hab
  | _ + 1, _ + 1, hab, hba =>
      not_le_of_lt_af (Nat.le_of_succ_le_succ hab) (Nat.le_of_succ_le_succ hba)

private theorem dite_true_af {c : Prop} {d : Decidable c} (hc : c) {α : Sort u}
    (t : c → α) (e : ¬c → α) : (@dite α c d t e) = t hc := by
  cases d with
  | isTrue h => rfl
  | isFalse h => exact absurd hc h

private theorem dite_false_af {c : Prop} {d : Decidable c} (hc : ¬c) {α : Sort u}
    (t : c → α) (e : ¬c → α) : (@dite α c d t e) = e hc := by
  cases d with
  | isTrue h => exact absurd h hc
  | isFalse h => rfl

private theorem ite_true_af {c : Prop} {d : Decidable c} (hc : c) {α : Sort u}
    (t e : α) : (@ite α c d t e) = t := by
  cases d with
  | isTrue _ => rfl
  | isFalse h => exact absurd hc h

private theorem ite_false_af {c : Prop} {d : Decidable c} (hc : ¬c) {α : Sort u}
    (t e : α) : (@ite α c d t e) = e := by
  cases d with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

private theorem div_go_irrel {y : Nat} (hy : 0 < y) :
    ∀ f1 f2 x (h1 : x < f1) (h2 : x < f2),
      Nat.div.go y hy f1 x h1 = Nat.div.go y hy f2 x h2
  | 0, _, x, h1, _ => absurd h1 (Nat.not_succ_le_zero x)
  | _ + 1, 0, x, _, h2 => absurd h2 (Nat.not_succ_le_zero x)
  | f1 + 1, f2 + 1, x, h1, h2 => by
      rw [Nat.div.go.eq_def, Nat.div.go.eq_def]
      dsimp only
      cases Nat.decLe y x with
      | isTrue hle =>
          rw [dite_true_af hle, dite_true_af hle]
          exact congrArg (· + 1) (div_go_irrel hy f1 f2 (x - y) _ _)
      | isFalse hnle =>
          rw [dite_false_af hnle, dite_false_af hnle]

private theorem modCore_go_irrel {y : Nat} (hy : 0 < y) :
    ∀ f1 f2 x (h1 : x < f1) (h2 : x < f2),
      Nat.modCore.go y hy f1 x h1 = Nat.modCore.go y hy f2 x h2
  | 0, _, x, h1, _ => absurd h1 (Nat.not_succ_le_zero x)
  | _ + 1, 0, x, _, h2 => absurd h2 (Nat.not_succ_le_zero x)
  | f1 + 1, f2 + 1, x, h1, h2 => by
      rw [Nat.modCore.go.eq_def, Nat.modCore.go.eq_def]
      dsimp only
      cases Nat.decLe y x with
      | isTrue hle =>
          rw [dite_true_af hle, dite_true_af hle]
          exact modCore_go_irrel hy f1 f2 (x - y) _ _
      | isFalse hnle =>
          rw [dite_false_af hnle, dite_false_af hnle]

private theorem div_eq_zero_of_lt_af {x y : Nat} (hxy : x < y) : x / y = 0 := by
  have hy : 0 < y := Nat.lt_of_le_of_lt (Nat.zero_le x) hxy
  change Nat.div x y = 0
  rw [Nat.div.eq_def, dite_true_af hy, Nat.div.go.eq_def]
  dsimp only
  rw [dite_false_af (not_le_of_lt_af hxy)]

private theorem zero_div_af (y : Nat) : 0 / y = 0 := by
  cases y with
  | zero =>
      change Nat.div 0 0 = 0
      rw [Nat.div.eq_def]
      have h0 : ¬(0 < 0) := Nat.not_succ_le_zero 0
      rw [dite_false_af h0]
  | succ m =>
      exact div_eq_zero_of_lt_af (Nat.zero_lt_succ m)

private theorem mod_eq_of_lt_af {x y : Nat} (hxy : x < y) : x % y = x := by
  cases x with
  | zero => exact Nat.zero_mod y
  | succ m =>
      change Nat.mod (m + 1) y = m + 1
      rw [Nat.mod.eq_def]
      dsimp only
      rw [ite_false_af (not_le_of_lt_af hxy)]

private theorem div_add_right_af {x y : Nat} (hy : 0 < y) : (x + y) / y = x / y + 1 := by
  change Nat.div (x + y) y = Nat.div x y + 1
  rw [Nat.div.eq_def (x + y) y, Nat.div.eq_def x y, dite_true_af hy, dite_true_af hy]
  rw [Nat.div.go.eq_def y hy (x + y).succ (x + y) _]
  dsimp only
  have hle : y ≤ x + y := Nat.le_add_left y x
  rw [dite_true_af hle]
  have hsub : (x + y) - y = x := add_sub_cancel_af x y
  have hgo : ∀ z (hz : z < x + y), z = x →
      Nat.div.go y hy (x + y) z hz = Nat.div.go y hy x.succ x (Nat.lt_succ_self x) := by
    intro z hz hzx
    subst hzx
    exact div_go_irrel hy (z + y) z.succ z hz (Nat.lt_succ_self z)
  exact congrArg (· + 1) (hgo ((x + y) - y) _ hsub)

private theorem mod_eq_modCore_go_af {x y : Nat} (hy : 0 < y) :
    x % y = Nat.modCore.go y hy x.succ x (Nat.lt_succ_self x) := by
  cases x with
  | zero =>
      rw [Nat.zero_mod, Nat.modCore.go.eq_def]
      dsimp only
      rw [dite_false_af (not_le_of_lt_af hy)]
  | succ m =>
      change Nat.mod (m + 1) y = _
      rw [Nat.mod.eq_def]
      dsimp only
      cases Nat.decLe y m.succ with
      | isTrue hle =>
          rw [ite_true_af hle, Nat.modCore.eq_def, dite_true_af hy]
      | isFalse hnle =>
          rw [ite_false_af hnle, Nat.modCore.go.eq_def]
          dsimp only
          rw [dite_false_af hnle]

private theorem mod_add_right_af {x y : Nat} (hy : 0 < y) : (x + y) % y = x % y := by
  rw [mod_eq_modCore_go_af hy, mod_eq_modCore_go_af hy]
  rw [Nat.modCore.go.eq_def y hy (x + y).succ (x + y) _]
  dsimp only
  have hle : y ≤ x + y := Nat.le_add_left y x
  rw [dite_true_af hle]
  have hsub : (x + y) - y = x := add_sub_cancel_af x y
  have hgo : ∀ z (hz : z < x + y), z = x →
      Nat.modCore.go y hy (x + y) z hz = Nat.modCore.go y hy x.succ x (Nat.lt_succ_self x) := by
    intro z hz hzx
    subst hzx
    exact modCore_go_irrel hy (z + y) z.succ z hz (Nat.lt_succ_self z)
  exact hgo ((x + y) - y) _ hsub

private theorem div_go_add_modCore_go {y : Nat} (hy : 0 < y) :
    ∀ fuel x (hf : x < fuel),
      y * Nat.div.go y hy fuel x hf + Nat.modCore.go y hy fuel x hf = x
  | 0, x, hf => absurd hf (Nat.not_succ_le_zero x)
  | fuel + 1, x, hf => by
      rw [Nat.div.go.eq_def, Nat.modCore.go.eq_def]
      dsimp only
      cases Nat.decLe y x with
      | isTrue hle =>
          rw [dite_true_af hle, dite_true_af hle]
          have hsub_lt : x - y < fuel := by
            have h1 : (x - y) + 1 ≤ (x - y) + y := Nat.add_le_add_left hy (x - y)
            rw [sub_add_cancel_af hle] at h1
            exact Nat.le_trans h1 (Nat.le_of_succ_le_succ hf)
          have ih := div_go_add_modCore_go hy fuel (x - y) hsub_lt
          calc
            y * (Nat.div.go y hy fuel (x - y) hsub_lt + 1) + Nat.modCore.go y hy fuel (x - y) hsub_lt
                = (y * Nat.div.go y hy fuel (x - y) hsub_lt + y) + Nat.modCore.go y hy fuel (x - y) hsub_lt := by
                    rw [Nat.mul_succ]
            _ = (y * Nat.div.go y hy fuel (x - y) hsub_lt + Nat.modCore.go y hy fuel (x - y) hsub_lt) + y := by
                    rw [Nat.add_assoc, Nat.add_comm y, ← Nat.add_assoc]
            _ = (x - y) + y := by rw [ih]
            _ = x := sub_add_cancel_af hle
      | isFalse hnle =>
          rw [dite_false_af hnle, dite_false_af hnle, Nat.mul_zero, Nat.zero_add]

private theorem div_add_mod_af {x y : Nat} (hy : 0 < y) : y * (x / y) + x % y = x := by
  have hdiv : x / y = Nat.div.go y hy x.succ x (Nat.lt_succ_self x) := by
    change Nat.div x y = _
    rw [Nat.div.eq_def, dite_true_af hy]
  rw [hdiv, mod_eq_modCore_go_af hy]
  exact div_go_add_modCore_go hy x.succ x (Nat.lt_succ_self x)

private theorem mul_add_div_af {y : Nat} (hy : 0 < y) :
    ∀ q r, (y * q + r) / y = q + r / y
  | 0, r => by
      rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add]
  | q + 1, r => by
      have hre : y * (q + 1) + r = (y * q + r) + y := by
        rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm y r, ← Nat.add_assoc]
      rw [hre, div_add_right_af hy, mul_add_div_af hy q r, Nat.add_comm q (r / y),
          Nat.add_assoc (r / y) q 1, Nat.add_comm (r / y) (q + 1)]

private theorem mul_div_cancel_af {y : Nat} (hy : 0 < y) (q : Nat) : (q * y) / y = q := by
  rw [Nat.mul_comm]
  have h := mul_add_div_af hy q 0
  rw [Nat.add_zero, zero_div_af, Nat.add_zero] at h
  exact h

private theorem mul_mod_left_af {y : Nat} (hy : 0 < y) : ∀ q, (q * y) % y = 0
  | 0 => by rw [Nat.zero_mul]; exact Nat.zero_mod y
  | q + 1 => by
      rw [add_mul_af, Nat.one_mul, mod_add_right_af hy]
      exact mul_mod_left_af hy q

private theorem div_self_af {y : Nat} (hy : 0 < y) : y / y = 1 := by
  have h := mul_div_cancel_af hy 1
  rw [Nat.one_mul] at h
  exact h

private theorem div_lt_of_ge_two {p n : Nat} (hp : 2 ≤ p) : (n + 1) / p < n + 1 := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
  have hmul : p * ((n + 1) / p) ≤ n + 1 := by
    calc
      p * ((n + 1) / p) ≤ p * ((n + 1) / p) + (n + 1) % p := Nat.le_add_right _ _
      _ = n + 1 := div_add_mod_af hp_pos
  have h2 : 2 * ((n + 1) / p) ≤ n + 1 :=
    Nat.le_trans (Nat.mul_le_mul_right _ hp) hmul
  have h2eq : 2 * ((n + 1) / p) = (n + 1) / p + (n + 1) / p := by
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
  rw [h2eq] at h2
  cases Nat.decLe (n + 1) ((n + 1) / p) with
  | isFalse hnot =>
      cases Nat.decLt ((n + 1) / p) (n + 1) with
      | isTrue hlt => exact hlt
      | isFalse hnotlt =>
          -- Impossible: total order on Nat via trichotomy
          have hge : n + 1 ≤ (n + 1) / p := by
            have aux : ∀ a b : Nat, ¬(a < b) → b ≤ a := by
              intro a
              induction a with
              | zero =>
                  intro b h
                  cases b with
                  | zero => exact Nat.le_refl 0
                  | succ k => exact absurd (Nat.zero_lt_succ k) h
              | succ a ih =>
                  intro b h
                  cases b with
                  | zero => exact Nat.zero_le _
                  | succ k => exact Nat.succ_le_succ (ih k (fun hlt => h (Nat.succ_le_succ hlt)))
            exact aux ((n + 1) / p) (n + 1) hnotlt
          exact absurd hge hnot
  | isTrue hge =>
      have hbad : (n + 1) + (n + 1) ≤ n + 1 :=
        Nat.le_trans (Nat.le_trans (Nat.add_le_add_left hge _) (Nat.add_le_add_right hge _)) h2
      have hbad2 : n + 1 ≤ 0 := by
        have hsub := le_sub_of_add_le_af hbad
        rw [Nat.sub_self] at hsub
        exact hsub
      exact absurd hbad2 (Nat.not_succ_le_zero n)

private theorem div_le_pred_of_ge_two {p n : Nat} (hp : 2 ≤ p) : (n + 1) / p ≤ n :=
  Nat.le_of_lt_succ (div_lt_of_ge_two hp)

/-! ### Elementary fuel-independence and recurrence lemmas -/

private theorem vpFactFuel_eq_of_le (p : Nat) (hp : 2 ≤ p) :
    ∀ f g n, n ≤ f → n ≤ g → vpFactFuel p f n = vpFactFuel p g n
  | 0, _, 0, _, _ => by
      cases ‹Nat› with
      | zero => rfl
      | succ _ => rfl
  | 0, _, _ + 1, hnf, _ => absurd hnf (Nat.not_succ_le_zero _)
  | _ + 1, 0, 0, _, _ => rfl
  | _ + 1, 0, _ + 1, _, hng => absurd hng (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, 0, _, _ => rfl
  | f + 1, g + 1, n + 1, hnf, hng => by
      change (n + 1) / p + vpFactFuel p f ((n + 1) / p) =
             (n + 1) / p + vpFactFuel p g ((n + 1) / p)
      have hdiv : (n + 1) / p ≤ n := div_le_pred_of_ge_two hp
      have hf : (n + 1) / p ≤ f := Nat.le_trans hdiv (Nat.le_of_succ_le_succ hnf)
      have hg : (n + 1) / p ≤ g := Nat.le_trans hdiv (Nat.le_of_succ_le_succ hng)
      exact congrArg ((n + 1) / p + ·) (vpFactFuel_eq_of_le p hp f g ((n + 1) / p) hf hg)

private theorem digitSumFuel_eq_of_le (p : Nat) (hp : 2 ≤ p) :
    ∀ f g n, n ≤ f → n ≤ g → digitSumFuel p f n = digitSumFuel p g n
  | 0, _, 0, _, _ => by
      cases ‹Nat› with
      | zero => rfl
      | succ _ => rfl
  | 0, _, _ + 1, hnf, _ => absurd hnf (Nat.not_succ_le_zero _)
  | _ + 1, 0, 0, _, _ => rfl
  | _ + 1, 0, _ + 1, _, hng => absurd hng (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, 0, _, _ => rfl
  | f + 1, g + 1, n + 1, hnf, hng => by
      change (n + 1) % p + digitSumFuel p f ((n + 1) / p) =
             (n + 1) % p + digitSumFuel p g ((n + 1) / p)
      have hdiv : (n + 1) / p ≤ n := div_le_pred_of_ge_two hp
      have hf : (n + 1) / p ≤ f := Nat.le_trans hdiv (Nat.le_of_succ_le_succ hnf)
      have hg : (n + 1) / p ≤ g := Nat.le_trans hdiv (Nat.le_of_succ_le_succ hng)
      exact congrArg ((n + 1) % p + ·) (digitSumFuel_eq_of_le p hp f g ((n + 1) / p) hf hg)

theorem vpFact_zero (p : Nat) : vpFact p 0 = 0 := rfl

theorem digitSum_zero (p : Nat) : digitSum p 0 = 0 := rfl

/-- Exact recurrence `v_p(n!) = ⌊n / p⌋ + v_p(⌊n / p⌋!)` for all `p ≥ 2` and `n : Nat`. -/
theorem vpFact_eq_div_add {p : Nat} (hp : 2 ≤ p) : ∀ n, vpFact p n = n / p + vpFact p (n / p)
  | 0 => by
      rw [zero_div_af p, vpFact_zero]
  | n + 1 => by
      unfold vpFact
      change (n + 1) / p + vpFactFuel p n ((n + 1) / p) =
             (n + 1) / p + vpFactFuel p ((n + 1) / p) ((n + 1) / p)
      have hdiv : (n + 1) / p ≤ n := div_le_pred_of_ge_two hp
      exact congrArg ((n + 1) / p + ·)
        (vpFactFuel_eq_of_le p hp n ((n + 1) / p) ((n + 1) / p) hdiv (Nat.le_refl _))

/-- Exact recurrence `s_p(n) = (n mod p) + s_p(⌊n / p⌋)` for all `p ≥ 2` and `n : Nat`. -/
theorem digitSum_eq_mod_add {p : Nat} (hp : 2 ≤ p) :
    ∀ n, digitSum p n = n % p + digitSum p (n / p)
  | 0 => by
      rw [Nat.zero_mod p, zero_div_af p, digitSum_zero]
  | n + 1 => by
      unfold digitSum
      change (n + 1) % p + digitSumFuel p n ((n + 1) / p) =
             (n + 1) % p + digitSumFuel p ((n + 1) / p) ((n + 1) / p)
      have hdiv : (n + 1) / p ≤ n := div_le_pred_of_ge_two hp
      exact congrArg ((n + 1) % p + ·)
        (digitSumFuel_eq_of_le p hp n ((n + 1) / p) ((n + 1) / p) hdiv (Nat.le_refl _))

/-! ### 1. Exact Legendre-Carry Identity -/

private theorem mul_sub_one_add (p x : Nat) (hp : 1 ≤ p) : (p - 1) * x + x = p * x := by
  calc
    (p - 1) * x + x = (p - 1) * x + 1 * x := by rw [Nat.one_mul]
    _ = ((p - 1) + 1) * x := (add_mul_af (p - 1) 1 x).symm
    _ = p * x := by rw [sub_add_cancel_af hp]

private theorem legendre_carry_aux {p : Nat} (hp : 2 ≤ p) :
    ∀ bound n, n ≤ bound → (p - 1) * vpFact p n + digitSum p n = n
  | 0, 0, _ => by
      rw [vpFact_zero, digitSum_zero, Nat.mul_zero]
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | bound + 1, 0, _ => by
      rw [vpFact_zero, digitSum_zero, Nat.mul_zero]
  | bound + 1, n + 1, h => by
      have hp1 : 1 ≤ p := Nat.le_trans (Nat.le_succ 1) hp
      have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
      have hdiv_le_n : (n + 1) / p ≤ n := div_le_pred_of_ge_two hp
      have hdiv_le_b : (n + 1) / p ≤ bound := Nat.le_trans hdiv_le_n (Nat.le_of_succ_le_succ h)
      have ih : (p - 1) * vpFact p ((n + 1) / p) + digitSum p ((n + 1) / p) = (n + 1) / p :=
        legendre_carry_aux hp bound ((n + 1) / p) hdiv_le_b
      rw [vpFact_eq_div_add hp (n + 1), digitSum_eq_mod_add hp (n + 1)]
      calc
        (p - 1) * ((n + 1) / p + vpFact p ((n + 1) / p)) +
            ((n + 1) % p + digitSum p ((n + 1) / p))
            = (p - 1) * ((n + 1) / p) + (p - 1) * vpFact p ((n + 1) / p) +
              ((n + 1) % p + digitSum p ((n + 1) / p)) := by rw [Nat.mul_add]
        _ = (p - 1) * ((n + 1) / p) +
              ((p - 1) * vpFact p ((n + 1) / p) + digitSum p ((n + 1) / p)) + (n + 1) % p := by
              rw [Nat.add_comm ((n + 1) % p) (digitSum p ((n + 1) / p))]
              rw [Nat.add_assoc ((p - 1) * ((n + 1) / p))]
              rw [← Nat.add_assoc ((p - 1) * vpFact p ((n + 1) / p))]
              rw [← Nat.add_assoc ((p - 1) * ((n + 1) / p))]
        _ = (p - 1) * ((n + 1) / p) + (n + 1) / p + (n + 1) % p := by rw [ih]
        _ = p * ((n + 1) / p) + (n + 1) % p := by rw [mul_sub_one_add p ((n + 1) / p) hp1]
        _ = n + 1 := div_add_mod_af hp_pos

/-- **Theorem 1 (Exact Legendre-Carry Identity):**
    For every base `p ≥ 2` and every `n : Nat`, `(p - 1) * v_p(n!) + s_p(n) = n`. -/
theorem legendre_carry_identity {p : Nat} (hp : 2 ≤ p) (n : Nat) :
    (p - 1) * vpFact p n + digitSum p n = n :=
  legendre_carry_aux hp n n (Nat.le_refl n)

/-! ### 2. Exact `p^k` Power Formulas -/

private theorem digitSum_pos_aux {p : Nat} (hp : 2 ≤ p) :
    ∀ bound n, n ≤ bound → 1 ≤ n → 1 ≤ digitSum p n
  | 0, _, hle, hpos => absurd (Nat.le_trans hpos hle) (Nat.not_succ_le_zero _)
  | bound + 1, n, hle, hpos => by
      cases n with
      | zero => exact absurd hpos (Nat.not_succ_le_zero _)
      | succ m =>
          have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
          rw [digitSum_eq_mod_add hp (m + 1)]
          cases hmod : (m + 1) % p with
          | succ r =>
              exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le r)) (Nat.le_add_right _ _)
          | zero =>
              have hdiv_pos : 1 ≤ (m + 1) / p := by
                cases hdiv : (m + 1) / p with
                | zero =>
                    have hmul := div_add_mod_af (x := m + 1) hp_pos
                    rw [hdiv, hmod, Nat.mul_zero] at hmul
                    exact absurd hmul.symm (succ_ne_zero_af m)
                | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
              have hdiv_le_b : (m + 1) / p ≤ bound :=
                Nat.le_trans (div_le_pred_of_ge_two hp) (Nat.le_of_succ_le_succ hle)
              have ih := digitSum_pos_aux hp bound ((m + 1) / p) hdiv_le_b hdiv_pos
              exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Every positive integer has base-`p` digit sum at least `1`. -/
theorem digitSum_pos_of_pos {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) : 1 ≤ digitSum p n :=
  digitSum_pos_aux hp n n (Nat.le_refl n) hn

/-- `s_p(1) = 1` for every `p ≥ 2`. -/
theorem digitSum_one {p : Nat} (hp : 2 ≤ p) : digitSum p 1 = 1 := by
  rw [digitSum_eq_mod_add hp 1]
  have hlt : 1 < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hp
  rw [mod_eq_of_lt_af hlt, div_eq_zero_of_lt_af hlt, digitSum_zero]

/-- **Theorem 2 (`p^k` Digit Sum):** For every `p ≥ 2` and `k : Nat`, `s_p(p^k) = 1`. -/
theorem digitSum_pow {p : Nat} (hp : 2 ≤ p) : ∀ k, digitSum p (p ^ k) = 1
  | 0 => by
      rw [Nat.pow_zero]
      exact digitSum_one hp
  | k + 1 => by
      have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
      rw [digitSum_eq_mod_add hp (p ^ (k + 1))]
      rw [Nat.pow_succ, mul_mod_left_af hp_pos, mul_div_cancel_af hp_pos (p ^ k), Nat.zero_add]
      exact digitSum_pow hp k

/-- **Theorem 3 (`p^k` Legendre Identity):**
    For every `p ≥ 2` and `k : Nat`, `(p - 1) * v_p((p^k)!) + 1 = p^k`. -/
theorem legendre_pow_identity {p : Nat} (hp : 2 ≤ p) (k : Nat) :
    (p - 1) * vpFact p (p ^ k) + 1 = p ^ k := by
  have h := legendre_carry_identity hp (p ^ k)
  rw [digitSum_pow hp k] at h
  exact h

/-! ### 3. Exact Carry-Surplus Theorem Over the Linear Approximation `⌊n / p⌋` -/

/-- For every `p ≥ 2` and `n : Nat`, `⌊n / p⌋ ≤ v_p(n!)`. -/
theorem div_le_vpFact {p : Nat} (hp : 2 ≤ p) (n : Nat) : n / p ≤ vpFact p n := by
  rw [vpFact_eq_div_add hp n]
  exact Nat.le_add_right _ _

/-- **Theorem 4 (General Carry Surplus):**
    `v_p(n!) - ⌊n / p⌋ = v_p(⌊n / p⌋!)` for all `p ≥ 2` and `n : Nat`. -/
theorem carry_surplus_general {p : Nat} (hp : 2 ≤ p) (n : Nat) :
    vpFact p n - n / p = vpFact p (n / p) := by
  rw [vpFact_eq_div_add hp n, add_sub_cancel_left_af]

/-- Exact carry surplus at `n = p^k` (`k ≥ 1`) equals `v_p((p^(k - 1))!)`. -/
theorem carry_surplus_pow_eq {p : Nat} (hp : 2 ≤ p) {k : Nat} (hk : 1 ≤ k) :
    vpFact p (p ^ k) - p ^ (k - 1) = vpFact p (p ^ (k - 1)) := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
  have hdiv : p ^ k / p = p ^ (k - 1) := by
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ m =>
        change p ^ (m + 1) / p = p ^ m
        rw [Nat.pow_succ, mul_div_cancel_af hp_pos (p ^ m)]
  rw [← hdiv, carry_surplus_general hp (p ^ k), hdiv]

/-- **Theorem 5 (Exact `p^k` Carry-Surplus Formula):**
    For all `p ≥ 2` and `k ≥ 1`,
    `(p - 1) * (v_p((p^k)!) - p^(k - 1)) = p^(k - 1) - 1`. -/
theorem carry_surplus_pow {p : Nat} (hp : 2 ≤ p) {k : Nat} (hk : 1 ≤ k) :
    (p - 1) * (vpFact p (p ^ k) - p ^ (k - 1)) = p ^ (k - 1) - 1 := by
  rw [carry_surplus_pow_eq hp hk]
  have h := legendre_pow_identity hp (k - 1)
  calc
    (p - 1) * vpFact p (p ^ (k - 1))
        = (p - 1) * vpFact p (p ^ (k - 1)) + 1 - 1 := (add_sub_cancel_af _ 1).symm
    _ = p ^ (k - 1) - 1 := by rw [h]

theorem vpFact_one {p : Nat} (hp : 2 ≤ p) : vpFact p 1 = 0 := by
  rw [vpFact_eq_div_add hp 1]
  have hlt : 1 < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hp
  rw [div_eq_zero_of_lt_af hlt, vpFact_zero]

theorem vpFact_self {p : Nat} (hp : 2 ≤ p) : vpFact p p = 1 := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
  rw [vpFact_eq_div_add hp p, div_self_af hp_pos, vpFact_one hp]

/-- Corollary 5a: At `k = 1` (`d = p`), the carry surplus over `d / p` is strictly `0`. -/
theorem surplus_pow_one {p : Nat} (hp : 2 ≤ p) : vpFact p (p ^ 1) - p ^ 0 = 0 := by
  rw [carry_surplus_pow_eq hp (Nat.le_refl 1), Nat.sub_self, Nat.pow_zero, vpFact_one hp]

/-- Corollary 5b: At `k = 2` (`d = p^2`), the carry surplus is strictly `1` for every `p ≥ 2`. -/
theorem surplus_pow_two {p : Nat} (hp : 2 ≤ p) : vpFact p (p ^ 2) - p ^ 1 = 1 := by
  have h : vpFact p (p ^ 2) - p ^ 1 = vpFact p (p ^ 1) :=
    carry_surplus_pow_eq hp (Nat.le_succ 1)
  rw [h, pow_one_af, vpFact_self hp]

/-- Exact `v_p((p^2)!) = p + 1` for every `p ≥ 2`. -/
theorem vpFact_p2 {p : Nat} (hp : 2 ≤ p) : vpFact p (p ^ 2) = p + 1 := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
  rw [vpFact_eq_div_add hp (p ^ 2)]
  have hdiv : p ^ 2 / p = p := by
    rw [Nat.pow_succ, pow_one_af, mul_div_cancel_af hp_pos p]
  rw [hdiv, vpFact_self hp]

/-- Corollary 5c: At `k = 3` (`d = p^3`), the carry surplus is strictly `p + 1` for every `p ≥ 2`. -/
theorem surplus_pow_three {p : Nat} (hp : 2 ≤ p) : vpFact p (p ^ 3) - p ^ 2 = p + 1 := by
  have h : vpFact p (p ^ 3) - p ^ 2 = vpFact p (p ^ 2) :=
    carry_surplus_pow_eq hp (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))
  rw [h, vpFact_p2 hp]

/-- Corollary 5d: At `k = 3`, the carry surplus is at least `4` for every `p ≥ 3`. -/
theorem surplus_pow_three_ge_four {p : Nat} (hp3 : 3 ≤ p) : 4 ≤ vpFact p (p ^ 3) - p ^ 2 := by
  have hp2 : 2 ≤ p := Nat.le_trans (Nat.le_succ 2) hp3
  rw [surplus_pow_three hp2]
  exact Nat.succ_le_succ hp3

/-- Exact `v_p((p^3)!) = p^2 + p + 1` for every `p ≥ 2`. -/
theorem vpFact_p3 {p : Nat} (hp : 2 ≤ p) : vpFact p (p ^ 3) = p ^ 2 + p + 1 := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
  rw [vpFact_eq_div_add hp (p ^ 3)]
  have hdiv : p ^ 3 / p = p ^ 2 := by
    rw [Nat.pow_succ, mul_div_cancel_af hp_pos (p ^ 2)]
  rw [hdiv, vpFact_p2 hp, Nat.add_assoc]

/-! ### 4. Supporting-Ray Collinearity & Convexity Audit (`order p d = d - v_p(d!)`) -/

/-- `v_p(d!) ≤ d` for all `p ≥ 2` and `d : Nat`. -/
theorem vpFact_le_self {p : Nat} (hp : 2 ≤ p) (d : Nat) : vpFact p d ≤ d := by
  have h := legendre_carry_identity hp d
  have hp1 : 1 ≤ p - 1 := le_sub_of_add_le_af hp
  have h1 : vpFact p d ≤ (p - 1) * vpFact p d := by
    calc
      vpFact p d = 1 * vpFact p d := (Nat.one_mul _).symm
      _ ≤ (p - 1) * vpFact p d := Nat.mul_le_mul_right _ hp1
  have h2 : (p - 1) * vpFact p d ≤ d := by
    calc
      (p - 1) * vpFact p d ≤ (p - 1) * vpFact p d + digitSum p d := Nat.le_add_right _ _
      _ = d := h
  exact Nat.le_trans h1 h2

private theorem mul_sub_add_cancel {a b c : Nat} (hbc : b ≤ c) :
    a * (c - b) + a * b = a * c := by
  rw [← Nat.mul_add, sub_add_cancel_af hbc]

/-- **Theorem 6 (Supporting-Ray Identity):**
    For all `p ≥ 2` and `d : Nat`, `(p - 1) * order p d = (p - 2) * d + s_p(d)`. -/
theorem order_collinearity_identity {p : Nat} (hp : 2 ≤ p) (d : Nat) :
    (p - 1) * order p d = (p - 2) * d + digitSum p d := by
  unfold order
  have hle : vpFact p d ≤ d := vpFact_le_self hp d
  have hleg : (p - 1) * vpFact p d + digitSum p d = d := legendre_carry_identity hp d
  have hsplit : (p - 1) * d = (p - 2) * d + d := by
    calc
      (p - 1) * d = ((p - 2) + 1) * d := by
          have hsub : (p - 2) + 1 = p - 1 := by
            cases p with
            | zero => exact absurd hp (Nat.not_succ_le_zero _)
            | succ q =>
                cases q with
                | zero => exact absurd (Nat.le_of_succ_le_succ hp) (Nat.not_succ_le_zero 0)
                | succ r => rfl
          rw [hsub]
      _ = (p - 2) * d + 1 * d := add_mul_af (p - 2) 1 d
      _ = (p - 2) * d + d := by rw [Nat.one_mul]
  have hsum : (p - 1) * (d - vpFact p d) + (p - 1) * vpFact p d =
      ((p - 2) * d + digitSum p d) + (p - 1) * vpFact p d := by
    calc
      (p - 1) * (d - vpFact p d) + (p - 1) * vpFact p d
          = (p - 1) * d := mul_sub_add_cancel hle
      _ = (p - 2) * d + d := hsplit
      _ = (p - 2) * d + ((p - 1) * vpFact p d + digitSum p d) := by rw [hleg]
      _ = (p - 2) * d + (digitSum p d + (p - 1) * vpFact p d) := by
          rw [Nat.add_comm ((p - 1) * vpFact p d)]
      _ = ((p - 2) * d + digitSum p d) + (p - 1) * vpFact p d := (Nat.add_assoc _ _ _).symm
  exact add_right_cancel_af hsum

/-- Lower supporting-ray bound: `(p - 2) * d + 1 ≤ (p - 1) * order p d` for all `d ≥ 1`. -/
theorem order_supporting_line_bound {p d : Nat} (hp : 2 ≤ p) (hd : 1 ≤ d) :
    (p - 2) * d + 1 ≤ (p - 1) * order p d := by
  rw [order_collinearity_identity hp d]
  exact Nat.add_le_add_left (digitSum_pos_of_pos hp hd) ((p - 2) * d)

/-- Exact equality on the supporting ray at every power `d = p^k`. -/
theorem order_pow_on_supporting_line {p : Nat} (hp : 2 ≤ p) (k : Nat) :
    (p - 1) * order p (p ^ k) = (p - 2) * (p ^ k) + 1 := by
  rw [order_collinearity_identity hp (p ^ k), digitSum_pow hp k]

/-- Monotonicity of `order p (p^k)` along powers `k → k + 1`. -/
theorem order_pow_le_succ {p : Nat} (hp : 2 ≤ p) (k : Nat) :
    order p (p ^ k) ≤ order p (p ^ (k + 1)) := by
  have hp1_pos : 0 < p - 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_sub_of_add_le_af hp)
  have hpow : p ^ k ≤ p ^ (k + 1) := by
    rw [Nat.pow_succ]
    calc
      p ^ k = p ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ p ^ k * p := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_succ 1) hp)
  have hmul : (p - 1) * order p (p ^ k) ≤ (p - 1) * order p (p ^ (k + 1)) := by
    rw [order_pow_on_supporting_line hp k, order_pow_on_supporting_line hp (k + 1)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (p - 2) hpow) 1
  exact Nat.le_of_mul_le_mul_left hmul hp1_pos

/-- **Theorem 7 (Exact Power-Point Collinearity):**
    Consecutive power points `(p^k, order p (p^k))` and `(p^(k+1), order p (p^(k+1)))`
    have exact constant slope `(p - 2) / (p - 1)` — they are collinear, not strictly
    decreasing in slope. -/
theorem order_pow_collinear_slope {p : Nat} (hp : 2 ≤ p) (k : Nat) :
    (p - 1) * (order p (p ^ (k + 1)) - order p (p ^ k)) =
      (p - 2) * (p ^ (k + 1) - p ^ k) := by
  have hord : order p (p ^ k) ≤ order p (p ^ (k + 1)) := order_pow_le_succ hp k
  have hpow : p ^ k ≤ p ^ (k + 1) := by
    rw [Nat.pow_succ]
    calc
      p ^ k = p ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ p ^ k * p := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_succ 1) hp)
  have h1 := order_pow_on_supporting_line hp k
  have h2 := order_pow_on_supporting_line hp (k + 1)
  have hsum :
      (p - 1) * (order p (p ^ (k + 1)) - order p (p ^ k)) + (p - 1) * order p (p ^ k) =
      (p - 2) * (p ^ (k + 1) - p ^ k) + (p - 1) * order p (p ^ k) := by
    rw [mul_sub_add_cancel hord, h2, h1, ← Nat.add_assoc, mul_sub_add_cancel hpow]
  exact add_right_cancel_af hsum

/-- Off-power near-misses: every `d` with `s_p(d) ≥ 2` lies strictly above the supporting ray
    by at least `1 / (p - 1)`. -/
theorem order_strict_above_of_digitSum_ge_two {p d : Nat} (hp : 2 ≤ p) (hs : 2 ≤ digitSum p d) :
    (p - 2) * d + 2 ≤ (p - 1) * order p d := by
  rw [order_collinearity_identity hp d]
  exact Nat.add_le_add_left hs ((p - 2) * d)

/-! ### 5. General `p^2` and `p^3` Linear-Floor Breakdown Theorems -/

private theorem p_add_one_le_p2 {p : Nat} (hp : 2 ≤ p) : p + 1 ≤ p ^ 2 := by
  rw [Nat.pow_succ, pow_one_af]
  calc
    p + 1 ≤ p + p := Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) hp) p
    _ = p * 2 := by rw [Nat.mul_succ, Nat.mul_one]
    _ ≤ p * p := Nat.mul_le_mul_left p hp

/-- Exact order at `d = p^2`: `order p (p^2) = p^2 - p - 1`. -/
theorem order_p2 {p : Nat} (hp : 2 ≤ p) : order p (p ^ 2) = p ^ 2 - p - 1 := by
  unfold order
  rw [vpFact_p2 hp, sub_sub_af]

/-- Exact linear-floor order at `M = p^2 - 1` (`K = p^2 - 2`):
    `(p^2 - 1) - ⌊(p^2 - 1) / p⌋ = p^2 - p`. -/
theorem linearFloorOrder_p2_sub_one {p : Nat} (hp : 2 ≤ p) :
    linearFloorOrder p (p ^ 2 - 1) = p ^ 2 - p := by
  unfold linearFloorOrder
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
  have hp1 : 1 ≤ p := Nat.le_trans (Nat.le_succ 1) hp
  have hdecomp : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
    have hmul : p * (p - 1) + p = p ^ 2 := by
      rw [Nat.pow_succ, pow_one_af]
      calc
        p * (p - 1) + p = p * (p - 1) + p * 1 := by rw [Nat.mul_one]
        _ = p * ((p - 1) + 1) := (Nat.mul_add p (p - 1) 1).symm
        _ = p * p := by rw [sub_add_cancel_af hp1]
    have hadd : (p * (p - 1) + (p - 1)) + 1 = p ^ 2 := by
      rw [Nat.add_assoc, sub_add_cancel_af hp1, hmul]
    calc
      p ^ 2 - 1 = (p * (p - 1) + (p - 1)) + 1 - 1 := by rw [hadd]
      _ = p * (p - 1) + (p - 1) := add_sub_cancel_af _ 1
  have hlt : p - 1 < p := Nat.sub_lt hp_pos Nat.zero_lt_one
  have hdiv : (p ^ 2 - 1) / p = p - 1 := by
    rw [hdecomp, mul_add_div_af hp_pos, div_eq_zero_of_lt_af hlt, Nat.add_zero]
  rw [hdiv, sub_sub_af, Nat.add_comm 1 (p - 1), sub_add_cancel_af hp1]

/-- **Theorem 8 (Universal Early `p^2` Cliff at `K = p^2 - 2`):**
    For every `p ≥ 2`, the surviving mode `d = p^2` strictly undercuts the linear floor
    at `M = K + 1 = p^2 - 1` by exactly `1`:
    `order p (p^2) + 1 = linearFloorOrder p (p^2 - 1)`. -/
theorem p2_cliff_beats_linear_floor_early {p : Nat} (hp : 2 ≤ p) :
    order p (p ^ 2) + 1 = linearFloorOrder p (p ^ 2 - 1) := by
  rw [order_p2 hp, linearFloorOrder_p2_sub_one hp]
  have hle : 1 ≤ p ^ 2 - p := by
    have h := p_add_one_le_p2 hp
    exact le_sub_of_add_le_af (by rw [Nat.add_comm]; exact h)
  exact sub_add_cancel_af hle

/-- **Theorem 9 (Universal `p^2` Cliff at `K = p^2 - 1`):**
    For every `p ≥ 2`, `order p (p^2) + 1 = linearFloorOrder p (p^2)`. -/
theorem p2_cliff_beats_linear_floor_at_p2 {p : Nat} (hp : 2 ≤ p) :
    order p (p ^ 2) + 1 = linearFloorOrder p (p ^ 2) := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
  have hdiv : p ^ 2 / p = p := by
    rw [Nat.pow_succ, pow_one_af, mul_div_cancel_af hp_pos p]
  unfold linearFloorOrder
  rw [hdiv, order_p2 hp]
  have hle : 1 ≤ p ^ 2 - p := by
    have h := p_add_one_le_p2 hp
    exact le_sub_of_add_le_af (by rw [Nat.add_comm]; exact h)
  exact sub_add_cancel_af hle

/-- **Theorem 10 (Universal `p^3` Cliff):**
    For every `p ≥ 2`, `order p (p^3) + (p + 1) = linearFloorOrder p (p^3)`. -/
theorem p3_cliff_beats_linear_floor {p : Nat} (hp : 2 ≤ p) :
    order p (p ^ 3) + (p + 1) = linearFloorOrder p (p ^ 3) := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp
  have hdiv : p ^ 3 / p = p ^ 2 := by
    rw [Nat.pow_succ, mul_div_cancel_af hp_pos (p ^ 2)]
  unfold order linearFloorOrder
  rw [hdiv, vpFact_p3 hp]
  have hle : p ^ 2 + (p + 1) ≤ p ^ 3 := by
    have hp1 : p + 1 ≤ p ^ 2 := p_add_one_le_p2 hp
    calc
      p ^ 2 + (p + 1) ≤ p ^ 2 + p ^ 2 := Nat.add_le_add_left hp1 (p ^ 2)
      _ = p ^ 2 * 2 := by rw [Nat.mul_succ, Nat.mul_one]
      _ ≤ p ^ 2 * p := Nat.mul_le_mul_left (p ^ 2) hp
      _ = p ^ 3 := (Nat.pow_succ p 2).symm
  have hsub : p ^ 3 - (p ^ 2 + p + 1) = (p ^ 3 - p ^ 2) - (p + 1) := by
    rw [Nat.add_assoc, sub_sub_af]
  rw [hsub]
  have hle2 : p + 1 ≤ p ^ 3 - p ^ 2 :=
    le_sub_of_add_le_af (by rw [Nat.add_comm]; exact hle)
  exact sub_add_cancel_af hle2

/-! ### 6. Exact Concrete Milestone Certificates (`p = 3, 5, 7`) -/

/-- Exact certificate for `p = 5, d = 25`: `v_5(25!) = 6`, `order = 19`, `surplus = 1`. -/
theorem cert_p5_d25 :
    vpFact 5 25 = 6 ∧ order 5 25 = 19 ∧ vpFact 5 25 - 25 / 5 = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Exact certificate for the `p = 5, K = 23, r = 22` linear-floor breakdown:
    naive `297`, linear floor `293`, Newton-order value `292 < 293`.
    (The identification of `292` with the filtered sequence's valuation is the
    Python modular computation, not part of this theorem.) -/
theorem cert_p5_K23_r22_breakdown :
    naiveBound 23 22 = 297 ∧
    linearFloor 5 23 22 = 293 ∧
    sumRange 3 23 + order 5 25 = 292 ∧
    292 < 293 :=
  ⟨rfl, rfl, rfl, Nat.lt_succ_self 292⟩

/-- Exact certificate for `p = 5, K = 24, r = 23`: naive `322`, floor `317`,
    Newton-order value `316 < 317`. -/
theorem cert_p5_K24_r23_breakdown :
    naiveBound 24 23 = 322 ∧
    linearFloor 5 24 23 = 317 ∧
    sumRange 3 24 + order 5 25 = 316 ∧
    316 < 317 :=
  ⟨rfl, rfl, rfl, Nat.lt_succ_self 316⟩

/-- Exact certificate for `p = 7, d = 49`: `v_7(49!) = 8`, `order = 41`, `surplus = 1`. -/
theorem cert_p7_d49 :
    vpFact 7 49 = 8 ∧ order 7 49 = 41 ∧ vpFact 7 49 - 49 / 7 = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Exact certificate for `p = 7, K = 47, r = 46`: naive `1173`, floor `1167`, Newton-order value `1166 < 1167`. -/
theorem cert_p7_K47_r46_breakdown :
    naiveBound 47 46 = 1173 ∧
    linearFloor 7 47 46 = 1167 ∧
    sumRange 3 47 + order 7 49 = 1166 ∧
    1166 < 1167 :=
  ⟨rfl, rfl, rfl, Nat.lt_succ_self 1166⟩

/-- Exact certificate for `p = 3, d = 27`: `v_3(27!) = 13`, `order = 14`, `surplus = 4`. -/
theorem cert_p3_d27 :
    vpFact 3 27 = 13 ∧ order 3 27 = 14 ∧ vpFact 3 27 - 27 / 3 = 4 :=
  ⟨rfl, rfl, rfl⟩

/-- Exact certificate for `p = 5, d = 125`: `v_5(125!) = 31`, `order = 94`, `surplus = 6`. -/
theorem cert_p5_d125 :
    vpFact 5 125 = 31 ∧ order 5 125 = 94 ∧ vpFact 5 125 - 125 / 5 = 6 :=
  ⟨rfl, rfl, rfl⟩

/-- Exact certificate for the genus-1 CM `p = 5, K = 23, r = 68` breakdown:
    CM base `872`, linear floor `868`, Newton-order value `867 < 868`. -/
theorem cert_cm_p5_K23_breakdown :
    cmBase 23 68 = 872 ∧
    cmLinearFloor 5 23 68 = 868 ∧
    cmActualOrder 23 (order 5 25) = 867 ∧
    867 < 868 :=
  ⟨rfl, rfl, rfl, Nat.lt_succ_self 867⟩

/-- Exact certificate for the genus-1 CM `p = 5, K = 24, r = 71` breakdown:
    CM base `946`, linear floor `941`, Newton-order value `940 < 941`. -/
theorem cert_cm_p5_K24_breakdown :
    cmBase 24 71 = 946 ∧
    cmLinearFloor 5 24 71 = 941 ∧
    cmActualOrder 24 (order 5 25) = 940 ∧
    940 < 941 :=
  ⟨rfl, rfl, rfl, Nat.lt_succ_self 940⟩

end LegendreCarryWalls
