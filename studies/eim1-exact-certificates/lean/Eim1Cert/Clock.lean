import Eim1Cert.Basic
/-!
# The clock with letters of one, two and three years

Here `β ≈ 1.839` is the root of `β^3 = β^2 + β + 1`. A time of day `x` in `[0, 1)` moves to `βx`, less
one if that is at least one. The digit is 1 when one is taken off. A state `(a + bβ + cβ^2)/q` is
stored as `(a, b, c)` with `q` fixed.

**Scope.** Init has no real numbers. Each comparison of `a + bβ + cβ^2` with zero is decided by the
checked rational bounds `βlo < β < βlo + 2^(-64)` below, and gives no answer when they do not
settle it. That such bounds decide the real sign is monotonicity in `β`, which is not formalised.
-/
namespace Eim1.Clock
open Eim1

def betaNum : Nat := 33928852051599297607
def S : Nat := 2 ^ 64
/-- `βlo = betaNum / 2^64` and `βlo + 2^(-64)` lie on either side of the root. -/
theorem bracket : (betaNum : Int) ^ 3 - betaNum ^ 2 * S - betaNum * S * S - S * S * S < 0 ∧
    0 < ((betaNum + 1 : Nat) : Int) ^ 3 - (betaNum + 1 : Nat) ^ 2 * S - (betaNum + 1 : Nat) * S * S - S * S * S := by
  decide +kernel

abbrev St := Int × Int × Int
/-- `a + bβ + cβ^2`, scaled by `2^128`, at the low and at the high end of the bracket. -/
def lowEnd (v : St) : Int :=
  v.1 * (S * S) + v.2.1 * (if 0 ≤ v.2.1 then betaNum else betaNum + 1 : Nat) * S +
    v.2.2 * (if 0 ≤ v.2.2 then betaNum * betaNum else (betaNum + 1) * (betaNum + 1) : Nat)
def highEnd (v : St) : Int :=
  v.1 * (S * S) + v.2.1 * (if 0 ≤ v.2.1 then betaNum + 1 else betaNum : Nat) * S +
    v.2.2 * (if 0 ≤ v.2.2 then (betaNum + 1) * (betaNum + 1) else betaNum * betaNum : Nat)
/-- `some true` when `v ≥ 0` is certain, `some false` when `v < 0` is, `none` otherwise. -/
def atLeastZero (v : St) : Option Bool :=
  if v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0 then some true
  else if 0 < lowEnd v then some true else if highEnd v < 0 then some false else none

/-- `β (a + bβ + cβ^2) = c + (a + c) β + (b + c) β^2`. -/
def times (s : St) : St := (s.2.2, s.1 + s.2.2, s.2.1 + s.2.2)
/-- One year: the new state and the digit. -/
def step (q : Nat) (s : St) : Option (St × Bool) :=
  let w := times s
  match atLeastZero (w.1 - q, w.2.1, w.2.2) with
  | some true => some ((w.1 - q, w.2.1, w.2.2), true)
  | some false => some (w, false)
  | none => none
def T (q : Nat) : Option St → Option St
  | none => none
  | some s => (step q s).map (·.1)
def it (q : Nat) : Nat → Option St → Option St
  | 0, s => s
  | j + 1, s => it q j (T q s)

theorem it_add (q : Nat) : ∀ a b s, it q (a + b) s = it q b (it q a s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by rw [Nat.add_right_comm]; exact it_add q a b (T q s)

/-- **Eventually periodic.** If the states at `a` and `a + p` agree, every later state is one of
the states from `a` to `a + p - 1`. -/
theorem later {q a p : Nat} {x : Option St} (hp0 : 0 < p) (h : it q a x = it q (a + p) x) :
    ∀ j, ∃ i, i < p + 1 ∧ it q (a + j) x = it q (a + i) x := by
  intro j
  induction j using strong with
  | _ j ih =>
    cases Nat.lt_or_ge j p with
    | inl g => exact ⟨j, Nat.lt_succ_of_lt g, rfl⟩
    | inr g =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le g
      have : it q (a + j) x = it q (a + k) x := by
        rw [hk, ← Nat.add_assoc, it_add, ← h, ← it_add]
      obtain ⟨i, hi, e⟩ := ih k (by rw [hk]; exact Nat.lt_add_of_pos_left hp0)
      exact ⟨i, hi, this.trans e⟩

/-- The states for `j = 1, ..., n`. -/
def visits (q n : Nat) (x : Option St) : List (Option St) := (List.range n).map fun j => it q (j + 1) x
def avoids (q n : Nat) (x : Option St) : Bool := (visits q n x).all fun s => !(decide (s = x))

theorem avoids_out {q n x} (h : avoids q n x = true) {j} (hj : 0 < j) (hjn : j ≤ n) : it q j x ≠ x := by
  intro e
  have m : it q j x ∈ visits q n x := by
    unfold visits; rw [List.mem_map]
    exact ⟨j - 1, List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.sub_lt hj (by decide)) hjn), by rw [Nat.sub_add_cancel hj]⟩
  have := List.all_eq_true.mp h _ m
  rw [e] at this; simp only [decide_true, Bool.not_true] at this; cases this

/-- **Never back.** If the orbit repeats from year `a` with period `p` and avoids `x` up to year
`a + p`, it never comes back to `x`. -/
theorem never_back {q a p : Nat} {x : Option St} (h : it q a x = it q (a + p) x) (hp : 0 < p)
    (hv : avoids q (a + p) x = true) : ∀ j, 0 < j → it q j x ≠ x := by
  intro j hj
  cases Nat.lt_or_ge j (a + p + 1) with
  | inl g => exact avoids_out hv hj (Nat.le_of_lt_succ g)
  | inr g =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right a (p + 1)) g)
    obtain ⟨i, hi, e⟩ := later hp h k
    rw [hk, e]
    cases Nat.eq_zero_or_pos (a + i) with
    | inl z =>
      have : a = 0 := (Nat.add_eq_zero_iff.mp z).1
      have : i = 0 := (Nat.add_eq_zero_iff.mp z).2
      subst_vars
      rw [Nat.zero_add] at h hv
      exact fun q' => avoids_out hv hp (Nat.le_refl _) (h.symm.trans q')
    | inr z => exact avoids_out hv z (Nat.add_le_add_left (Nat.le_of_lt_succ hi) a)

/-! ### Every fraction with denominator up to 26 comes home -/

def firstReturn (q : Nat) (x : Option St) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, j => if it q (j + 1) x = x then some (j + 1) else firstReturn q x f (j + 1)
/-- Faster: carry the state along. -/
def back (q : Nat) (x : St) : Nat → St → Bool
  | 0, _ => false
  | f + 1, s => match step q s with
    | none => false
    | some (t, _) => decide (t = x) || back q x f t

theorem back_out {q x} : ∀ f s, back q x f s = true → ∃ j, it q (j + 1) (some s) = some x
  | 0, _, h => (nomatch h)
  | f + 1, s, h => by
    unfold back at h
    match e : step q s, h with
    | none, h => cases h
    | some (t, d), h =>
      have h : (decide (t = x) || back q x f t) = true := h
      have h1 : T q (some s) = some t := by show (step q s).map (·.1) = _; rw [e]; rfl
      cases g : decide (t = x) with
      | true => exact ⟨0, by show it q 0 (T q (some s)) = _; rw [h1, of_decide_eq_true g]; rfl⟩
      | false =>
        rw [g, Bool.false_or] at h
        obtain ⟨j, hj⟩ := back_out f t h
        exact ⟨j + 1, by show it q (j + 1) (T q (some s)) = _; rw [h1]; exact hj⟩

/-- Every fraction with denominator `q` is back within 700 years. The tables that evaluate this are
in the files `ClockTableA` to `ClockTableD`. -/
def allBack (q : Nat) : Bool := (List.range q).all fun p => back q (p, 0, 0) 700 (p, 0, 0)
theorem allBack_out {q p : Nat} (h : allBack q = true) (hp : p < q) :
    ∃ j, 0 < j ∧ it q j (some ((p : Int), 0, 0)) = some ((p : Int), 0, 0) := by
  obtain ⟨j, hj⟩ := back_out 700 _ (List.all_eq_true.mp h p (List.mem_range.mpr hp))
  exact ⟨j + 1, Nat.succ_pos j, hj⟩

/-! ### 26/27 and 27/28 -/

def start (p : Nat) : Option St := some ((p : Int), 0, 0)
/-- The digits of years `j + 1, ..., j + n`. -/
def digits (q : Nat) : Nat → Option St → List Bool
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some s => match step q s with
    | none => []
    | some (t, d) => d :: digits q n (some t)
def zeros : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 0 else 1) + zeros l

/-- **26/27 never comes home.** After eight years it runs round a cycle of 117 years, and no proper
divisor of 117 is a period. The cycle holds 73 zeros, so 73 letters. A letter ends with a zero. The
first nine digits `110 10 10 10` are the four letters that pass before the cycle is entered. The eight
digits before the common state are the digit preperiod. -/
theorem fails_26_27 : (∀ j, 0 < j → it 27 j (start 26) ≠ start 26) ∧
    it 27 8 (start 26) = it 27 (8 + 117) (start 26) ∧
    it 27 7 (start 26) ≠ it 27 (7 + 117) (start 26) ∧
    (∀ d, d ∈ [1, 3, 9, 13, 39] → it 27 8 (start 26) ≠ it 27 (8 + d) (start 26)) ∧
    (digits 27 117 (it 27 8 (start 26))).length = 117 ∧ zeros (digits 27 117 (it 27 8 (start 26))) = 73 ∧
    digits 27 9 (start 26) = [true, true, false, true, false, true, false, true, false] := by
  have h : it 27 8 (start 26) = it 27 (8 + 117) (start 26) := by decide +kernel
  exact ⟨never_back h (by decide) (by decide +kernel), h, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 27/28 fails the same way, with a cycle of 48 years and 28 letters. -/
theorem fails_27_28 : (∀ j, 0 < j → it 28 j (start 27) ≠ start 27) ∧
    it 28 8 (start 27) = it 28 (8 + 48) (start 27) ∧ it 28 7 (start 27) ≠ it 28 (7 + 48) (start 27) ∧
    (∀ d, d ∈ [1, 2, 3, 4, 6, 8, 12, 16, 24] → it 28 8 (start 27) ≠ it 28 (8 + d) (start 27)) ∧
    zeros (digits 28 48 (it 28 8 (start 27))) = 28 := by
  have h : it 28 8 (start 27) = it 28 (8 + 48) (start 27) := by decide +kernel
  exact ⟨never_back h (by decide) (by decide +kernel), h, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The wall lies between `25/26` and `26/27`. -/
theorem wall_between : 25 * 10 ^ 20 < 26 * 96159173517946807642 ∧ 96159173517946807643 * 27 < 26 * 10 ^ 20 := by
  decide +kernel

end Eim1.Clock
