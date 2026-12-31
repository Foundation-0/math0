import Eim1Cert.BurstRates
/-!
# What the queue logs keep

A queue starts at `q`. In each place `a` items arrive and one is served if there is any.
The dot says whether one was served. The beat is `|q + a - 1|`.
-/
namespace Eim1.Burst
open Eim1 Digits

def dot (q a : Nat) : Bool := Nat.ble 1 (q + a)
def beat (q a : Nat) : Nat := if q + a = 0 then 1 else q + a - 1
def next (q a : Nat) : Nat := q + a - 1

def log : Nat → List Nat → List (Bool × Nat)
  | _, [] => []
  | q, a :: A => (dot q a, beat q a) :: log (next q a) A
def last : Nat → List Nat → Nat
  | q, [] => q
  | q, a :: A => last (next q a) A
def dots (q : Nat) (A : List Nat) : List Bool := (log q A).map (·.1)
def beats (q : Nat) (A : List Nat) : List Nat := (log q A).map (·.2)
/-- Places with at least one arrival. -/
def bursts : List Nat → Nat
  | [] => 0
  | a :: A => (if a = 0 then 0 else 1) + bursts A

theorem step_inj {q a b : Nat} (h1 : dot q a = dot q b) (h2 : beat q a = beat q b) : a = b := by
  unfold dot at h1; unfold beat at h2
  match ha : q + a, hb : q + b with
  | 0, 0 => exact Nat.add_left_cancel (ha.trans hb.symm)
  | 0, y + 1 => rw [ha, hb] at h1; cases h1
  | x + 1, 0 => rw [ha, hb] at h1; cases h1
  | x + 1, y + 1 =>
    rw [ha, hb] at h2
    simp only [Nat.succ_ne_zero, ↓reduceIte] at h2
    exact Nat.add_left_cancel (ha.trans ((congrArg Nat.succ h2).trans hb.symm))

/-- **Dots and beats together forget nothing.** The joint price is zero. -/
theorem joint_injective : ∀ (q : Nat) (A A' : List Nat), log q A = log q A' → A = A'
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h
  | q, a :: A, b :: B, h => by
    simp only [log, List.cons.injEq, Prod.mk.injEq] at h
    have e := step_inj h.1.1 h.1.2
    subst e
    rw [joint_injective _ A B h.2]

/-- Dots alone, or beats alone, do forget: here are the shortest examples. -/
theorem dots_forget : dots 0 [2, 0, 1, 0] = dots 0 [1, 2, 0, 0] := by decide +kernel
theorem beats_forget : beats 0 [0, 1] = beats 0 [2, 0] := by decide +kernel

def allTrue : List Bool → Bool
  | [] => true
  | b :: l => b && allTrue l

theorem and_true_iff {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := (Bool.and_eq_true _ _).mp h

/-- One more item in the queue makes every beat of a busy run nonzero. -/
theorem raised : ∀ (q : Nat) (A : List Nat), allTrue (dots q A) = true →
    allTrue ((beats (q + 1) A).map fun b => Nat.ble 1 b) = true ∧ allTrue (dots (q + 1) A) = true ∧
      last (q + 1) A = last q A + 1
  | _, [], _ => ⟨rfl, rfl, rfl⟩
  | q, a :: A, h => by
    have ⟨h1, h2⟩ := and_true_iff h
    have h1 : 1 ≤ q + a := Nat.le_of_ble_eq_true h1
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
    have e1 : next q a = m := by unfold next; rw [hm, Nat.add_comm]; rfl
    have e2 : q + 1 + a = m + 1 + 1 := by rw [Nat.add_right_comm, hm, Nat.add_comm 1 m]
    have e3 : next (q + 1) a = m + 1 := by unfold next; rw [e2]; rfl
    have e4 : beat (q + 1) a = m + 1 := by unfold beat; rw [e2]; rfl
    have e5 : dot (q + 1) a = true := by unfold dot; rw [e2]; rfl
    rw [e1] at h2
    have ⟨i1, i2, i3⟩ := raised m A h2
    refine ⟨?_, ?_, ?_⟩
    · show (Nat.ble 1 (beat (q + 1) a) && allTrue ((beats (next (q + 1) a) A).map _)) = true
      rw [e4, e3, i1]; rfl
    · show (dot (q + 1) a && allTrue (dots (next (q + 1) a) A)) = true
      rw [e5, e3, i2]; rfl
    · show last (next (q + 1) a) A = last (next q a) A + 1
      rw [e3, e1, i3]

theorem last_append (q : Nat) (A B : List Nat) : last q (A ++ B) = last (last q A) B := by
  induction A generalizing q with
  | nil => rfl
  | cons a A ih => exact ih _
theorem log_append (q : Nat) (A B : List Nat) : log q (A ++ B) = log q A ++ log (last q A) B := by
  induction A generalizing q with
  | nil => rfl
  | cons a A ih => show _ :: log _ (A ++ B) = _ :: _; rw [ih]; rfl

/-- **Wrapping.** Put a 2 in front of a busy run and a 0 behind it. Every place then has a dot,
and the beat is nonzero in every place but the last. So all busy runs of one length get the
same dots and the same places of nonzero beats, and knowing those places saves nothing. -/
theorem wrap (A : List Nat) (h : allTrue (dots 0 A) = true) (h0 : last 0 A = 0) :
    allTrue (dots 0 (2 :: A)) = true ∧ allTrue ((beats 0 (2 :: A)).map fun b => Nat.ble 1 b) = true ∧
      log (last 0 (2 :: A)) [0] = [(true, 0)] ∧ last 0 (2 :: A ++ [0]) = 0 ∧ bursts (2 :: A ++ [0]) = bursts A + 1 := by
  have ⟨r1, r2, r3⟩ := raised 0 A h
  have e : last 0 (2 :: A) = 1 := by show last 1 A = 1; rw [r3, h0]
  refine ⟨r2, r1, ?_, ?_, ?_⟩
  · rw [e]; rfl
  · rw [last_append, e]; rfl
  · show 1 + bursts (A ++ [0]) = bursts A + 1
    have : ∀ A, bursts (A ++ [0]) = bursts A := by
      intro A; induction A with
      | nil => rfl
      | cons a A ih => show _ + bursts (A ++ [0]) = _; rw [ih]; rfl
    rw [this, Nat.add_comm]

/-! ### Beats alone -/

/-- `n` copies of `a` in front of `l`. -/
def rep : Nat → Nat → List Nat → List Nat
  | 0, _, l => l
  | n + 1, a, l => a :: rep n a l

/-- With one item waiting, the beats `1, ..., 1, 0` have one history. -/
theorem fibre_busy : ∀ (l : Nat) (A : List Nat), beats 1 A = rep l 1 [0] ↔ A = rep l 1 [0]
  | 0, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | 0, [a] => by
    show [beat 1 a] = [0] ↔ [a] = [0]
    have : beat 1 a = a := by
      unfold beat; rw [Nat.add_comm]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [this]
  | 0, a :: b :: A => ⟨fun h => (nomatch (List.cons.inj h).2), fun h => (nomatch (List.cons.inj h).2)⟩
  | l + 1, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | l + 1, a :: A => by
    have eb : beat 1 a = a := by
      unfold beat; rw [Nat.add_comm]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    show beat 1 a :: beats (next 1 a) A = 1 :: rep l 1 [0] ↔ a :: A = 1 :: rep l 1 [0]
    rw [eb, List.cons.injEq, List.cons.injEq]
    constructor
    · intro ⟨h1, h2⟩; subst h1; exact ⟨rfl, (fibre_busy l A).mp h2⟩
    · intro ⟨h1, h2⟩; subst h1; exact ⟨rfl, (fibre_busy l A).mpr h2⟩

/-- **The histories behind `1, ..., 1, 0`.** Either all but the last place are idle, or the queue
is idle for `i` places, a 2 arrives, and single arrivals keep it at one until the end. -/
theorem fibre : ∀ (l : Nat) (A : List Nat), beats 0 A = rep l 1 [0] ↔
    A = rep l 0 [1] ∨ ∃ i j, i + j + 1 = l ∧ A = rep i 0 (2 :: rep j 1 [0])
  | 0, [] => ⟨fun h => (nomatch h), fun h => by
      cases h with
      | inl h => cases h
      | inr h => obtain ⟨_, _, h, _⟩ := h; cases h⟩
  | 0, a :: A => by
    constructor
    · intro h
      have ⟨h1, h2⟩ := List.cons.inj h
      left
      match a, A, h1, h2 with
      | 0, _, h1, _ => cases h1
      | 1, [], _, _ => rfl
      | _ + 2, _, h1, _ => exact absurd h1 (by unfold beat; rw [Nat.zero_add]; exact Nat.succ_ne_zero _)
      | 1, _ :: _, _, h2 => cases h2
    · intro h
      cases h with
      | inl h => rw [h]; rfl
      | inr h => obtain ⟨_, _, h, _⟩ := h; cases h
  | l + 1, [] => ⟨fun h => (nomatch h), fun h => by
      cases h with
      | inl h => cases h
      | inr h =>
        obtain ⟨i, _, _, h⟩ := h
        cases i with
        | zero => cases h
        | succ i => cases h⟩
  | l + 1, a :: A => by
    constructor
    · intro h
      have ⟨h1, h2⟩ := List.cons.inj h
      match a, h1, h2 with
      | 0, _, h2 =>
        cases (fibre l A).mp h2 with
        | inl g => left; rw [g]; rfl
        | inr g => obtain ⟨i, j, e, g⟩ := g; right; exact ⟨i + 1, j, by rw [← e, Nat.add_right_comm i 1 j], by rw [g]; rfl⟩
      | 1, h1, _ => cases h1
      | 2, _, h2 => right; exact ⟨0, l, by rw [Nat.zero_add], by rw [(fibre_busy l A).mp h2]; rfl⟩
      | k + 3, h1, _ => 
        have h1 : k + 2 = 1 := by
          unfold beat at h1; rw [Nat.zero_add] at h1
          simp only [Nat.succ_ne_zero, ↓reduceIte] at h1; exact h1
        cases h1
    · intro h
      cases h with
      | inl h =>
        have ⟨e1, e2⟩ := List.cons.inj h
        rw [e1]; show 1 :: beats 0 A = 1 :: _; rw [(fibre l A).mpr (Or.inl e2)]
      | inr h =>
        obtain ⟨i, j, e, h⟩ := h
        cases i with
        | zero =>
          have ⟨e1, e2⟩ := List.cons.inj h
          have : j = l := by rw [Nat.zero_add] at e; exact Nat.succ.inj e
          rw [e1]; show 1 :: beats 1 A = 1 :: _; rw [(fibre_busy l A).mpr (by rw [e2, this])]
        | succ i =>
          have ⟨e1, e2⟩ := List.cons.inj h
          rw [e1]; show 1 :: beats 0 A = 1 :: _
          rw [(fibre l A).mpr (Or.inr ⟨i, j, by rw [Nat.add_right_comm i 1 j] at e; exact Nat.succ.inj e, e2⟩)]

theorem bursts_rep_zero (l : List Nat) : ∀ i, bursts (rep i 0 l) = bursts l
  | 0 => rfl
  | i + 1 => by show 0 + bursts (rep i 0 l) = _; rw [Nat.zero_add, bursts_rep_zero l i]
theorem bursts_rep_one (l : List Nat) : ∀ i, bursts (rep i 1 l) = i + bursts l
  | 0 => (Nat.zero_add _).symm
  | i + 1 => by show 1 + bursts (rep i 1 l) = _; rw [bursts_rep_one l i, ← Nat.add_assoc, Nat.add_comm 1 i]
/-- So the bursts number 1 in the first history and `j + 1` in the others. The weights add up to
`y + (y + y^2 + ... + y^l)`. -/
theorem fibre_bursts (l i j : Nat) : bursts (rep l 0 [1]) = 1 ∧ bursts (rep i 0 (2 :: rep j 1 [0])) = j + 1 := by
  rw [bursts_rep_zero, bursts_rep_zero]
  exact ⟨rfl, by show 1 + bursts (rep j 1 [0]) = _; rw [bursts_rep_one]; exact Nat.add_comm _ _⟩

/-! ### The threshold `y^2 - 3y + 1 = 0` -/

theorem geometric (p q : Int) : ∀ l, (q - p) * G l p q = p * (q ^ l - p ^ l)
  | 0 => by simp only [G, Int.pow_zero, Int.mul_zero]; rw [Int.sub_self, Int.mul_zero]
  | l + 1 => by
    have h := geometric p q l
    simp only [G, Int.pow_succ]
    generalize G l p q = g at *; generalize p ^ l = P at *; generalize q ^ l = Q at *
    have k : q * ((q - p) * g) = q * (p * (Q - P)) := by rw [h]
    lin_int [p, q, g, P, Q] [] [k]

/-- **The price of a burst in the beats.** The weights of every such block, at `y = p/q < 1`,
stay at most 1 exactly when `y^2 - 3y + 1 ≥ 0`. The boundary is `y = (3 - √5)/2 = φ^(-2)`. -/
theorem beat_threshold {p q : Int} (hp : 0 < p) (hpq : p < q) :
    (∀ l : Nat, p * q ^ l + q * G l p q ≤ q * q ^ l) ↔ 0 ≤ q * q - 3 * (p * q) + p * p := by
  have hq : 0 < q := Int.lt_trans hp hpq
  have key (l : Nat) : (q - p) * (q * q ^ l) - (q - p) * (p * q ^ l + q * G l p q) =
      q ^ l * (q * q - 3 * (p * q) + p * p) + p * q * p ^ l := by
    have h := geometric p q l
    generalize G l p q = g at *; generalize p ^ l = P at *; generalize q ^ l = Q at *
    have k : q * ((q - p) * g) = q * (p * (Q - P)) := by rw [h]
    lin_int [p, q, g, P, Q] [] [k]
  constructor
  · intro h
    apply Int.not_lt.mp; intro neg
    have bound (l : Nat) : q ^ l ≤ p * q * p ^ l := by
      have a := Int.mul_le_mul_of_nonneg_left (h l) (Int.le_of_lt (Int.sub_pos_of_lt hpq))
      have b := Int.sub_nonneg_of_le a
      rw [key l] at b
      have c := Int.mul_le_mul_of_nonneg_left (show q * q - 3 * (p * q) + p * p ≤ -1 from Int.le_of_lt_add_one neg)
        (show 0 ≤ q ^ l from Int.pow_nonneg (Int.le_of_lt hq))
      generalize q * q - 3 * (p * q) + p * p = d at *
      generalize p * q * p ^ l = R at *; generalize q ^ l = Q at *
      lin_int [Q, R, d] [] [b, c]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp) (Int.le_of_lt hp)) (Int.le_of_lt hq))
    have t := tangent (X := q) (Y := p) (Int.le_of_lt hq) (Int.le_of_lt hp) n
    have b := bound (n + 1)
    have hP : 0 < p ^ n := Int.pow_pos hp
    have s := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q - p from Int.sub_pos_of_lt hpq)
      (Int.mul_nonneg (Int.natCast_nonneg (n + 1)) (Int.le_of_lt hP))
    simp only [Int.pow_succ, Int.natCast_add, Int.natCast_one] at *
    rw [← hn] at t s
    generalize p ^ n = P at *; generalize q ^ n * q = Q at *
    have pP := Int.mul_pos hp hP
    lin_int [p, q, P, Q] [] [t, b, s, pP, hP]
  · intro h l
    have a : 0 ≤ q ^ l * (q * q - 3 * (p * q) + p * p) + p * q * p ^ l :=
      Int.add_nonneg (Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt hq)) h)
        (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp) (Int.le_of_lt hq)) (Int.pow_nonneg (Int.le_of_lt hp)))
    rw [← key l] at a
    exact Int.le_of_mul_le_mul_left (Int.le_of_sub_nonneg a) (Int.sub_pos_of_lt hpq)

/-- `z = φ^2` satisfies `z^2 - 3z + 1 = 0` whenever `φ^2 = φ + 1`. -/
theorem golden_square (f : Int) : (f * f) * (f * f) - 3 * (f * f) + 1 = (f * f - f - 1) * (f * f + f - 1) := by
  ring_int [f]

/-- A larger fraction has a larger logarithm. -/
theorem log_mono {a b p q c N : Nat} (hp : 0 < p) (h : LogAbove a b c N) (k : a * p ≤ q * b) : LogAbove q p c N := by
  unfold LogAbove at *
  have h2 := Nat.pow_le_pow_left k N
  rw [Nat.mul_pow, Nat.mul_pow] at h2
  have h3 := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hp (n := N))
  apply Nat.lt_of_not_le; intro bad
  refine absurd (Nat.mul_le_mul_right (b ^ N) bad) (Nat.not_le.mpr ?_)
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (Nat.lt_of_lt_of_le h3 h2)
  exact Nat.mul_right_comm _ _ _

/-- The boundary in digits: `2 log2 φ = 1.388483827261234...`. Every allowed weight costs at least
this much, and one allowed weight costs less than one unit more in the fifteenth place. -/
theorem beat_rate :
    (∀ p q : Nat, 0 < p → p < q → 3 * (p * q) ≤ q * q + p * p → LogAbove q p 1388483827261234 (10 ^ 15)) ∧
    ∃ p q : Nat, 0 < p ∧ p < q ∧ 3 * (p * q) ≤ q * q + p * p ∧ LogBelow q p 1388483827261235 (10 ^ 15) := by
  constructor
  · intro p q hp hpq h
    have a : LogAbove 261803398874989484820 (10 ^ 20) 1388483827261234 (10 ^ 15) := above 128 62 1 (by decide +kernel)
    -- `q/p` exceeds the fraction `u/v`, because `u^2 - 3uv + v^2 < 0`
    have b : 261803398874989484820 * p ≤ q * 10 ^ 20 := by
      apply Nat.le_of_not_lt; intro c
      have hp' : (0 : Int) < p := Int.ofNat_lt.mpr hp
      have d : (10 ^ 20 : Int) * q < 261803398874989484820 * p := by
        have := Int.ofNat_lt.mpr c
        rw [Int.natCast_mul, Int.natCast_mul] at this
        rw [Int.mul_comm]; exact this
      have hq' : (p : Int) < q := Int.ofNat_lt.mpr hpq
      have h' : 3 * ((p : Int) * q) ≤ q * q + p * p := by
        have := Int.ofNat_le.mpr h
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at this
        exact this
      have d1 : 0 < 261803398874989484820 * (p : Int) - 10 ^ 20 * q := Int.sub_pos_of_lt d
      have e : 0 < (10 ^ 20 : Int) * q - 38196601125010515180 * p := by
        have : (0 : Int) < q - p := Int.sub_pos_of_lt hq'
        lin_int [p, q] [] [hp', this]
      have f := Int.mul_pos d1 e
      have g := Int.mul_pos hp' hp'
      lin_int [p, q] [] [f, h', g]
    exact log_mono hp a b
  · exact ⟨10 ^ 20, 261803398874989484821, Nat.pow_pos (by decide), by decide +kernel, by decide +kernel, below 128 62 1 (by decide +kernel)⟩

/-! ### Counting only the overflows

If a burst has to hold two or more arrivals, no finite price exists. One such burst, followed later by
one empty place, can sit in `L (L-1) / 2` ways in a run of `L` places, and the dots never change. -/

/-- `i` single arrivals, then two at once, then `j` single arrivals, then none, then `k` more. -/
def late (i j k : Nat) : List Nat := rep i 1 (2 :: rep j 1 (0 :: rep k 1 []))
/-- Places with two or more arrivals. -/
def overflows : List Nat → Nat
  | [] => 0
  | a :: A => (if a ≤ 1 then 0 else 1) + overflows A

theorem ones_busy (q : Nat) (A : List Nat) : ∀ i, allTrue (dots q (rep i 1 A)) = allTrue (dots q A) ∧
    last q (rep i 1 A) = last q A ∧ overflows (rep i 1 A) = overflows A ∧ (rep i 1 A).length = i + A.length
  | 0 => ⟨rfl, rfl, rfl, (Nat.zero_add _).symm⟩
  | i + 1 => by
    have ⟨h1, h2, h3, h4⟩ := ones_busy q A i
    refine ⟨h1, h2, ?_, ?_⟩
    · show 0 + overflows (rep i 1 A) = _; rw [Nat.zero_add, h3]
    · show (rep i 1 A).length + 1 = _; rw [h4, Nat.add_right_comm]

/-- **One overflow, one unbroken row of dots.** -/
theorem late_story (i j k : Nat) : allTrue (dots 0 (late i j k)) = true ∧ last 0 (late i j k) = 0 ∧
    overflows (late i j k) = 1 ∧ (late i j k).length = i + j + k + 2 := by
  have ⟨a1, a2, a3, a4⟩ := ones_busy 0 [] k
  have ⟨b1, b2, b3, b4⟩ := ones_busy 1 (0 :: rep k 1 []) j
  have ⟨c1, c2, c3, c4⟩ := ones_busy 0 (2 :: rep j 1 (0 :: rep k 1 [])) i
  refine ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2), ?_, ?_⟩
  · refine c3.trans ?_
    show 1 + overflows (rep j 1 (0 :: rep k 1 [])) = 1
    rw [b3]; show 1 + (0 + overflows (rep k 1 [])) = 1
    rw [a3]; rfl
  · refine c4.trans ?_
    show i + ((rep j 1 (0 :: rep k 1 [])).length + 1) = _
    rw [b4]; show i + (j + ((rep k 1 []).length + 1) + 1) = _
    rw [a4]; show i + (j + (k + 0 + 1) + 1) = i + j + k + 2
    rw [Nat.add_zero, Nat.add_assoc i j k, ← Nat.add_assoc j k 1]; rfl

theorem rep_cancel {a : Nat} {l l' : List Nat} (h : ∀ x, l ≠ a :: x) (h' : ∀ x, l' ≠ a :: x) :
    ∀ i j, rep i a l = rep j a l' → i = j ∧ l = l'
  | 0, 0, e => ⟨rfl, e⟩
  | 0, _ + 1, e => absurd e (h _)
  | _ + 1, 0, e => absurd e.symm (h' _)
  | i + 1, j + 1, e => by
    have ⟨e1, e2⟩ := rep_cancel h h' i j (List.cons.inj e).2
    exact ⟨congrArg Nat.succ e1, e2⟩

/-- **Different places give different stories.** -/
theorem late_injective {i j k i' j' k' : Nat} (h : late i j k = late i' j' k') : i = i' ∧ j = j' := by
  have ⟨e1, e2⟩ := rep_cancel (by intro x e; cases e) (by intro x e; cases e) i i' h
  exact ⟨e1, (rep_cancel (by intro x e; cases e) (by intro x e; cases e) j j' (List.cons.inj e2).2).1⟩

end Eim1.Burst
