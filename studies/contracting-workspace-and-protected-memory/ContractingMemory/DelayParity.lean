import ContractingMemory.FeedbackWindow
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Delay and parity

The delay automaton of length `n` has states `(x, p)` with `n` bits `x` and one parity bit `p`. A
letter `(a, u)` puts `a` in front of `x`, removes the last bit of `x`, and replaces `p` by `p + u`.
The output is the sum of `p` and the last bit.

* `delay_minimal`: the automaton is minimal for `n ≥ 1`.
* `delay_card_range_run`, `delay_classes`: words of length `j` have images of size
  `2 ^ (1 + (n - j)⁺)`, and `E j` has the same number of classes.
* `delay_feasible_iff`: `2 ^ k` core values suffice exactly when `1 + (n - H)⁺ ≤ k * (H + 1)`.
* `delay_isLeast`, `delay_isGreatest`: the least `k` and the greatest `n`.
* `delay_seventeen_isLeast`: three core values suffice for `n = 17` at horizon `8`, and two do not.
-/

namespace ContractingMemory

theorem xor_right_cancel' {a b c : Bool} (h : xor a c = xor b c) : a = b := by
  revert h; cases a <;> cases b <;> cases c <;> simp

theorem xor_left_cancel' {a b c : Bool} (h : xor a b = xor a c) : b = c := by
  revert h; cases a <;> cases b <;> cases c <;> simp

/-- States of the delay automaton. -/
abbrev DelayState (n : ℕ) := (Fin n → Bool) × Bool

/-- Transitions of the delay automaton. -/
def delayStep (n : ℕ) (z : Bool × Bool) (s : DelayState n) : DelayState n :=
  (fun i => if (i : ℕ) = 0 then z.1 else s.1 ⟨i - 1, by omega⟩, xor s.2 z.2)

/-- The zero state. -/
def delayZero (n : ℕ) : DelayState n := (fun _ => false, false)

/-- The bit at a position, with value `false` outside the range. -/
def DelayState.bit {n : ℕ} (s : DelayState n) (i : ℕ) : Bool :=
  if h : i < n then s.1 ⟨i, h⟩ else false

/-- The delay transducer with output parity plus last bit. -/
def delayTransducer (n : ℕ) : Transducer (Bool × Bool) (DelayState n) Bool :=
  ⟨delayStep n, delayZero n, fun s => xor s.2 (s.bit (n - 1))⟩

section Run

variable {n : ℕ}

theorem DelayState.ext_bit {s t : DelayState n} (h : ∀ i < n, s.bit i = t.bit i)
    (hp : s.2 = t.2) : s = t := by
  refine Prod.ext (funext fun i => ?_) hp
  simpa [DelayState.bit] using h i i.2

theorem delayStep_bit_zero (z : Bool × Bool) (s : DelayState n) (hn : 0 < n) :
    (delayStep n z s).bit 0 = z.1 := by
  simp [DelayState.bit, delayStep, hn]

theorem delayStep_bit_succ (z : Bool × Bool) (s : DelayState n) {i : ℕ} (hi : i + 1 < n) :
    (delayStep n z s).bit (i + 1) = s.bit i := by
  simp [DelayState.bit, delayStep, hi, show i < n by omega]

/-- Old bits move by the length of the word. -/
theorem run_bit_add (u : List (Bool × Bool)) (s : DelayState n) (i : ℕ) (h : i + u.length < n) :
    (run (delayStep n) u s).bit (i + u.length) = s.bit i := by
  induction u generalizing s i with
  | nil => rfl
  | cons z u ih =>
    rw [run_cons, List.length_cons, show i + (u.length + 1) = (i + 1) + u.length by omega,
      ih _ _ (by simp only [List.length_cons] at h; omega),
      delayStep_bit_succ _ _ (by simp only [List.length_cons] at h; omega)]

/-- The first bits after a word depend only on the word. -/
theorem run_bit_common (u : List (Bool × Bool)) (s t : DelayState n) (i : ℕ) (h : i < u.length) :
    (run (delayStep n) u s).bit i = (run (delayStep n) u t).bit i := by
  induction u generalizing s t with
  | nil => simp at h
  | cons z u ih =>
    rw [run_cons, run_cons]
    rcases lt_or_ge i u.length with hi | hi
    · exact ih _ _ hi
    · have hi' : i = 0 + u.length := by simp only [List.length_cons] at h; omega
      rcases lt_or_ge i n with hn | hn
      · rw [hi', run_bit_add _ _ _ (by omega), run_bit_add _ _ _ (by omega),
          delayStep_bit_zero _ _ (by omega), delayStep_bit_zero _ _ (by omega)]
      · simp [DelayState.bit, Nat.not_lt.2 hn]

/-- Common letters preserve the difference of the parity bits. -/
theorem run_parity (u : List (Bool × Bool)) (s t : DelayState n) :
    xor (run (delayStep n) u s).2 (run (delayStep n) u t).2 = xor s.2 t.2 := by
  induction u generalizing s t with
  | nil => rfl
  | cons z u ih =>
    rw [run_cons, run_cons, ih]
    simp only [delayStep]
    cases s.2 <;> cases t.2 <;> cases z.2 <;> rfl

theorem run_parity_eq_iff (u : List (Bool × Bool)) (s t : DelayState n) :
    (run (delayStep n) u s).2 = (run (delayStep n) u t).2 ↔ s.2 = t.2 := by
  have h := run_parity u s t
  generalize (run (delayStep n) u s).2 = a at *
  generalize (run (delayStep n) u t).2 = b at *
  revert h
  cases a <;> cases b <;> cases s.2 <;> cases t.2 <;> simp

/-- Two states meet after a word of length `j` exactly when their parities and their first `n - j`
bits agree. -/
theorem run_eq_iff (u : List (Bool × Bool)) (s t : DelayState n) :
    run (delayStep n) u s = run (delayStep n) u t ↔
      s.2 = t.2 ∧ ∀ i, i + u.length < n → s.bit i = t.bit i := by
  constructor
  · intro h
    refine ⟨(run_parity_eq_iff u s t).1 (by rw [h]), fun i hi => ?_⟩
    rw [← run_bit_add u s i hi, ← run_bit_add u t i hi, h]
  · rintro ⟨hp, h⟩
    refine DelayState.ext_bit (fun i hi => ?_) ((run_parity_eq_iff u s t).2 hp)
    rcases lt_or_ge i u.length with hu | hu
    · exact run_bit_common u s t i hu
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hu
      rw [run_bit_add _ _ _ hi, run_bit_add _ _ _ hi, h j hi]

/-- The first `n - j` bits together with the parity. -/
def delayHead (n j : ℕ) (s : DelayState n) : DelayState (n - j) :=
  (fun i => s.1 ⟨i, by omega⟩, s.2)

theorem delayHead_surjective (n j : ℕ) : Function.Surjective (delayHead n j) := by
  intro t
  refine ⟨(fun i => t.bit i, t.2), Prod.ext (funext fun i => ?_) rfl⟩
  simp [delayHead, DelayState.bit]

theorem delayHead_eq_iff (j : ℕ) (s t : DelayState n) :
    delayHead n j s = delayHead n j t ↔ s.2 = t.2 ∧ ∀ i, i + j < n → s.bit i = t.bit i := by
  constructor
  · intro h
    have h2 : (delayHead n j s).2 = (delayHead n j t).2 := by rw [h]
    refine ⟨h2, fun i hi => ?_⟩
    have := congrFun (congrArg Prod.fst h) ⟨i, by omega⟩
    simpa [delayHead, DelayState.bit, show i < n by omega] using this
  · rintro ⟨hp, h⟩
    refine Prod.ext (funext fun i => ?_) hp
    have := h i (by omega)
    simpa [delayHead, DelayState.bit, show (i : ℕ) < n by omega] using this

theorem card_delayState (n : ℕ) : Nat.card (DelayState n) = 2 ^ (1 + n) := by
  simp [pow_add, mul_comm]

/-- **Image size.** A word of length `j` has an image of size `2 ^ (1 + (n - j)⁺)`. -/
theorem delay_card_range_run (n : ℕ) (u : List (Bool × Bool)) :
    Nat.card (Set.range (run (delayStep n) u)) = 2 ^ (1 + (n - u.length)) := by
  rw [← card_delayState]
  have hker : Setoid.ker (run (delayStep n) u) = Setoid.ker (delayHead n u.length) := by
    ext s t
    rw [Setoid.ker_def, Setoid.ker_def, run_eq_iff, delayHead_eq_iff]
  rw [← Nat.card_congr (Setoid.quotientKerEquivRange (run (delayStep n) u)), hker]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (delayHead_surjective n _))

/-- `E j` has `2 ^ (1 + (n - j)⁺)` classes on the delay automaton. -/
theorem delay_classes (n j : ℕ) : classes (delayStep n) j = 2 ^ (1 + (n - j)) := by
  rw [← card_delayState, classes]
  have hker : E (delayStep n) j = Setoid.ker (delayHead n j) := by
    ext s t
    rw [E_iff_run, Setoid.ker_def, delayHead_eq_iff]
    constructor
    · intro h
      have := (run_eq_iff _ s t).1 (h (List.replicate j (false, false)) (by simp))
      simpa using this
    · intro h u hu
      exact (run_eq_iff u s t).2 (by rwa [hu])
  rw [hker]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (delayHead_surjective n j))

theorem delay_reachable (n : ℕ) : Reachable (delayStep n) (delayZero n) := by
  intro s
  have hpar : ∀ (l : List Bool) (t : DelayState n),
      (run (delayStep n) (l.map fun b => (b, false)) t).2 = t.2 := by
    intro l
    induction l with
    | nil => intro t; rfl
    | cons b l ih => intro t; rw [List.map_cons, run_cons, ih]; simp [delayStep]
  have hbits : ∀ (l : List Bool) (t : DelayState n) (i : ℕ) (hi : i < l.length), i < n →
      (run (delayStep n) (l.map fun b => (b, false)) t).bit i =
        l[l.length - 1 - i]'(by omega) := by
    intro l
    induction l with
    | nil => intro t i hi; simp at hi
    | cons b l ih =>
      intro t i hi hn
      rw [List.map_cons, run_cons]
      rcases lt_or_ge i l.length with h | h
      · rw [ih _ i h hn]
        simp only [List.length_cons, show l.length + 1 - 1 - i = (l.length - 1 - i) + 1 by omega,
          List.getElem_cons_succ]
      · have hi' : i = 0 + (l.map fun b => (b, false)).length := by
          simp only [List.length_cons, List.length_map] at hi ⊢; omega
        have h0 : (b :: l).length - 1 - i = 0 := by simp only [List.length_cons]; omega
        simp only [h0, List.getElem_cons_zero]
        rw [hi', run_bit_add _ _ _ (by rw [← hi']; exact hn), delayStep_bit_zero _ _ (by omega)]
  refine ⟨(false, s.2) :: (List.ofFn fun i : Fin n => s.1 (Fin.rev i)).map fun b => (b, false), ?_⟩
  refine DelayState.ext_bit (fun i hi => ?_) ?_
  · rw [run_cons, hbits _ _ _ (by simpa using hi) hi]
    simp only [List.getElem_ofFn, DelayState.bit, hi, dite_true, List.length_ofFn]
    refine congrArg s.1 (Fin.ext ?_)
    simp only [Fin.val_rev]
    omega
  · rw [run_cons, hpar]
    simp [delayStep, delayZero]

/-- The delay automaton is minimal for its output. -/
theorem delay_minimal (n : ℕ) (hn : 0 < n) : (delayTransducer n).Minimal := by
  refine ⟨delay_reachable n, fun s t h => ?_⟩
  have h1 := h (List.replicate n (false, false))
  simp only [delayTransducer] at h h1
  rw [run_bit_common _ s t _ (by simp; omega)] at h1
  have hp : s.2 = t.2 := (run_parity_eq_iff (List.replicate n (false, false)) s t).1
    (xor_right_cancel' h1)
  refine DelayState.ext_bit (fun i hi => ?_) hp
  have h2 := h (List.replicate (n - 1 - i) (false, false))
  have h3 : n - 1 = i + (List.replicate (n - 1 - i) (false, false)).length := by simp; omega
  have h4 := (run_parity_eq_iff (List.replicate (n - 1 - i) (false, false)) s t).2 hp
  rw [h4] at h2
  have h5 := xor_left_cancel' h2
  have e1 := run_bit_add (List.replicate (n - 1 - i) (false, false)) s i (by rw [← h3]; omega)
  have e2 := run_bit_add (List.replicate (n - 1 - i) (false, false)) t i (by rw [← h3]; omega)
  rw [← h3] at e1 e2
  rw [← e1, ← e2, h5]

end Run

/-! ## The binary walls -/

/-- **Lower bound.** Feasibility with `K` core values forces `2 ^ (1 + (n - H)⁺) ≤ K ^ (H + 1)`. -/
theorem delay_pow_le {n K : ℕ} {G : Grid} (h : Feasible (delayStep n) (delayZero n) G K) :
    2 ^ (1 + (n - G.H)) ≤ K ^ (G.H + 1) := by
  have := h.card_range_run_le (delay_reachable n) (List.replicate G.H (false, false)) (by simp)
  rwa [delay_card_range_run, List.length_replicate] at this

/-- The observed symbol. For `i + 1 < k` the component `i` is the bit at position
`i * (H + 1) + H`. The last component is the parity plus the bit at position `Z`. -/
def delayEmit (n H k Z : ℕ) (s : DelayState n) : Fin k → Bool := fun i =>
  if (i : ℕ) + 1 < k then s.bit (i * (H + 1) + H) else xor s.2 (s.bit Z)

/-- The observed symbols along `H` letters determine the state. -/
theorem delayEmit_determined {n H k : ℕ} (hn : 0 < n) (hH : 0 < H) (hk : n < (k + 1) * (H + 1) + H)
    (u : List (Bool × Bool)) (hu : u.length = H) (s t : DelayState n)
    (h : trace (delayStep n) (delayEmit n H (k + 1) (min (k * (H + 1) + H - 1) (n - 1))) u s =
      trace (delayStep n) (delayEmit n H (k + 1) (min (k * (H + 1) + H - 1) (n - 1))) u t) :
    run (delayStep n) u s = run (delayStep n) u t := by
  set Z := min (k * (H + 1) + H - 1) (n - 1) with hZ
  rw [trace_eq_iff] at h
  have hsplit : ∀ τ ≤ H, ∀ (x : DelayState n) (P : ℕ), P + (H - τ) < n →
      (run (delayStep n) u x).bit (P + (H - τ)) = (run (delayStep n) (u.take τ) x).bit P := by
    intro τ hτ x P hP
    have hl : (u.drop τ).length = H - τ := by rw [List.length_drop, hu]
    have := run_bit_add (u.drop τ) (run (delayStep n) (u.take τ) x) P (by rwa [hl])
    rwa [hl, ← run_append, List.take_append_drop] at this
  -- positions seen by the plain components
  have hplain : ∀ i, i < k * (H + 1) + H → i < n →
      (run (delayStep n) u s).bit i = (run (delayStep n) u t).bit i := by
    intro i hi hin
    rcases lt_or_ge i H with h1 | h1
    · exact run_bit_common u s t i (by omega)
    · set a := (i - H) / (H + 1) with ha
      set b := (i - H) % (H + 1) with hb
      have hab : a * (H + 1) + b = i - H := by
        rw [ha, hb, mul_comm]; exact Nat.div_add_mod _ _
      have hbH : b ≤ H := Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos H))
      have hak : a < k := (Nat.div_lt_iff_lt_mul (Nat.succ_pos H)).2 (by
        change i - H < k * (H + 1); omega)
      have h2 := congrFun (h (H - b) (by omega)) ⟨a, by omega⟩
      simp only [delayEmit, show a + 1 < k + 1 by omega, ite_true] at h2
      have h3 : i = (a * (H + 1) + H) + (H - (H - b)) := by omega
      rw [h3, hsplit _ (by omega) _ _ (by omega), hsplit _ (by omega) _ _ (by omega)]
      exact h2
  have hlast : ∀ τ ≤ H, xor (run (delayStep n) (u.take τ) s).2
      ((run (delayStep n) (u.take τ) s).bit Z) = xor (run (delayStep n) (u.take τ) t).2
        ((run (delayStep n) (u.take τ) t).bit Z) := by
    intro τ hτ
    have := congrFun (h τ (by omega)) ⟨k, by omega⟩
    simpa [delayEmit] using this
  have hpar : (run (delayStep n) u s).2 = (run (delayStep n) u t).2 := by
    have h1 := hlast H le_rfl
    rw [List.take_of_length_le hu.le, hplain Z (by omega) (by omega)] at h1
    exact xor_right_cancel' h1
  have hst : s.2 = t.2 := (run_parity_eq_iff u s t).1 hpar
  refine DelayState.ext_bit (fun i hi => ?_) hpar
  rcases lt_or_ge i (k * (H + 1) + H) with h1 | h1
  · exact hplain i h1 hi
  · have hZ' : Z = k * (H + 1) + H - 1 := by omega
    have hk' : n < k * (H + 1) + (H + 1) + H := by rwa [Nat.succ_mul] at hk
    have h2 := hlast (H - (i - Z)) (by omega)
    rw [(run_parity_eq_iff _ s t).2 hst] at h2
    have h3 := xor_left_cancel' h2
    have h4 : i = Z + (H - (H - (i - Z))) := by omega
    rw [h4, hsplit _ (by omega) _ _ (by omega), hsplit _ (by omega) _ _ (by omega)]
    exact h3

/-- **Delay and parity.** For `n ≥ 1`, `2 ^ k` core values suffice exactly when
`1 + (n - H)⁺ ≤ k * (H + 1)`. -/
theorem delay_feasible_iff {n k : ℕ} (hn : 0 < n) (G : Grid) :
    Feasible (delayStep n) (delayZero n) G (2 ^ k) ↔ 1 + (n - G.H) ≤ k * (G.H + 1) := by
  constructor
  · intro h
    have := delay_pow_le h
    rw [← pow_mul] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  · intro h
    cases k with
    | zero => omega
    | succ k =>
      have h1 := feasible_of_determined (T := delayStep n) (q₀ := delayZero n) (G := G)
        (delayStep n) (delayZero n) id
        (delayEmit n G.H (k + 1) (min (k * (G.H + 1) + G.H - 1) (n - 1))) rfl (fun _ _ => rfl)
        fun u hu s t hst => delayEmit_determined hn G.H_pos (by omega) u hu s t hst
      simpa using h1

/-- The least exponent, `⌈(1 + max (0, n - H)) / (H + 1)⌉`. -/
def kMin (n H : ℕ) : ℕ := ⌈((1 + (n - H) : ℕ) : ℚ) / ((H + 1 : ℕ) : ℚ)⌉₊

theorem kMin_le_iff (n H k : ℕ) : kMin n H ≤ k ↔ 1 + (n - H) ≤ k * (H + 1) := by
  rw [kMin, Nat.ceil_le, div_le_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

/-- **Least exponent.** -/
theorem delay_isLeast {n : ℕ} (hn : 0 < n) (G : Grid) :
    IsLeast {k | Feasible (delayStep n) (delayZero n) G (2 ^ k)} (kMin n G.H) :=
  ⟨(delay_feasible_iff hn G).2 ((kMin_le_iff _ _ _).1 le_rfl),
    fun _ hk => (kMin_le_iff _ _ _).2 ((delay_feasible_iff hn G).1 hk)⟩

/-- The greatest delay for the exponent `k`. -/
def nMax (k H : ℕ) : ℕ := k * (H + 1) + H - 1

/-- **Greatest delay.** -/
theorem delay_isGreatest {k : ℕ} (hk : 0 < k) (G : Grid) :
    IsGreatest {n | 0 < n ∧ Feasible (delayStep n) (delayZero n) G (2 ^ k)} (nMax k G.H) := by
  have hH := G.H_pos
  have hM : G.H + 1 ≤ k * (G.H + 1) := Nat.le_mul_of_pos_left _ hk
  have hpos : 0 < nMax k G.H := by unfold nMax; omega
  refine ⟨⟨hpos, (delay_feasible_iff hpos G).2 (by unfold nMax; omega)⟩, ?_⟩
  rintro n ⟨hn, h⟩
  have := (delay_feasible_iff hn G).1 h
  unfold nMax
  omega

/-- The delay after the greatest one is not feasible. -/
theorem delay_not_feasible_succ_nMax {k : ℕ} (hk : 0 < k) (G : Grid) :
    ¬Feasible (delayStep (nMax k G.H + 1)) (delayZero (nMax k G.H + 1)) G (2 ^ k) := fun h => by
  have := (delay_isGreatest hk G).2 ⟨Nat.succ_pos _, h⟩
  omega

/-! ### The grid with span `254` and factor `1 / 2` -/

theorem gridA8_delay_isLeast {n k : ℕ} (hn : 0 < n)
    (h : ∀ j, 1 + (n - 8) ≤ j * 9 ↔ k ≤ j) :
    IsLeast {k | Feasible (delayStep n) (delayZero n) gridA8 (2 ^ k)} k := by
  constructor
  · exact (delay_feasible_iff hn gridA8).2 (by rw [gridA8_H]; exact (h k).2 le_rfl)
  · intro j hj
    have := (delay_feasible_iff hn gridA8).1 hj
    rw [gridA8_H] at this
    exact (h j).1 this

/-- Delay `12` needs exactly one binary core digit. -/
theorem gridA8_delay_twelve :
    IsLeast {k | Feasible (delayStep 12) (delayZero 12) gridA8 (2 ^ k)} 1 :=
  gridA8_delay_isLeast (by norm_num) fun j => by omega

/-- Delay `16` needs exactly one binary core digit. -/
theorem gridA8_delay_sixteen :
    IsLeast {k | Feasible (delayStep 16) (delayZero 16) gridA8 (2 ^ k)} 1 :=
  gridA8_delay_isLeast (by norm_num) fun j => by omega

/-- Delay `25` needs exactly two binary core digits. -/
theorem gridA8_delay_twentyFive :
    IsLeast {k | Feasible (delayStep 25) (delayZero 25) gridA8 (2 ^ k)} 2 :=
  gridA8_delay_isLeast (by norm_num) fun j => by omega

/-- The greatest delays for one and two binary digits are `16` and `25`. -/
theorem gridA8_nMax : nMax 1 gridA8.H = 16 ∧ nMax 2 gridA8.H = 25 := by
  rw [gridA8_H]; decide

/-- Every word of length `8` maps the states of delay `17` onto `1024 > 2 ^ 9 = 512` states. -/
theorem delay_seventeen_count (u : List (Bool × Bool)) (hu : u.length = 8) :
    Nat.card (Set.range (run (delayStep 17) u)) = 1024 ∧ 2 ^ (8 + 1) = 512 ∧ 512 < 1024 := by
  rw [delay_card_range_run, hu]; decide

/-- **Control.** Two core values do not suffice for delay `17`. -/
theorem gridA8_delay_seventeen_not_two :
    ¬Feasible (delayStep 17) (delayZero 17) gridA8 2 := by
  intro h
  have := delay_pow_le h
  rw [gridA8_H] at this
  revert this; decide

/-- Every word of length `8` maps the states of delay `26` onto `524288 > 4 ^ 9 = 262144`
states. -/
theorem delay_twentySix_count (u : List (Bool × Bool)) (hu : u.length = 8) :
    Nat.card (Set.range (run (delayStep 26) u)) = 524288 ∧ 4 ^ (8 + 1) = 262144 ∧
      262144 < 524288 := by
  rw [delay_card_range_run, hu]; decide

/-- **Control.** Four core values do not suffice for delay `26`. -/
theorem gridA8_delay_twentySix_not_four :
    ¬Feasible (delayStep 26) (delayZero 26) gridA8 4 := by
  intro h
  have := delay_pow_le h
  rw [gridA8_H] at this
  revert this; decide

/-- Without dependence on the box part, delay `12` needs `32` core values. -/
theorem gridA8_delay_twelve_autonomous :
    IsLeast {K | AutFeasible (delayStep 12) (delayZero 12) gridA8 K} 32 := by
  have := autonomous_minimum gridA8 (delay_reachable 12)
  rwa [delay_classes, gridA8_H] at this

/-! ## Three core values for delay `17` -/

/-- The ternary table. The arguments are the parity and the bits at positions `9, 8, 7`. -/
def ternaryTable (p a b c : Bool) : Fin 3 :=
  match p, a, b, c with
  | false, false, false, false => 0
  | false, false, false, true => 1
  | false, false, true, false => 2
  | false, false, true, true => 0
  | false, true, false, false => 0
  | false, true, false, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 0
  | true, false, false, false => 2
  | true, false, false, true => 1
  | true, false, true, false => 1
  | true, false, true, true => 2
  | true, true, false, false => 0
  | true, true, false, true => 1
  | true, true, true, false => 1
  | true, true, true, true => 2

/-- The observed ternary symbol. -/
def ternaryEmit (s : DelayState 17) : Fin 3 := ternaryTable s.2 (s.bit 9) (s.bit 8) (s.bit 7)

/-- The number of a pair of local states and a flag. -/
def pairIndex (a b c p a' b' c' p' f : Bool) : ℕ :=
  256 * a.toNat + 128 * b.toNat + 64 * c.toNat + 32 * p.toNat + 16 * a'.toNat + 8 * b'.toNat +
    4 * c'.toNat + 2 * p'.toNat + f.toNat

/-- Certificates for the backward elimination. The binary digits of the entry `j` contain every
flagged pair that can emit equal symbols for `j` more letters and then agree at position `7`. -/
def ternaryMask : ℕ → ℕ
  | 0 => 0x80008000200020000a0008000a00080000a000a000a000a0000a0002000a000280008000200020000a0008000000020800a000a000a000a000000208000a0002
  | 1 => 0x80008000200020000b0008000e000c000080008000200020000b0003000e000280008000200020000b0008000000020c008000800020002000000308000e0002
  | 2 => 0x80008000200020000b0008000e000c000080008000200020000800000002000280008000200020000b0008000000020c00800080002000200000030800020002
  | _ => 0x80008000200020000800080002000000008000800020002000080000000200028000800020002000080008000000020000800080002000200000000800020002

theorem ternaryMask_zero : ∀ a b c p a' b' c' p' : Bool,
    ternaryTable p a b c = ternaryTable p' a' b' c' → c = c' →
      (ternaryMask 0).testBit (pairIndex a b c p a' b' c' p' true) = true := by
  decide +kernel

theorem ternaryMask_succ : ∀ j < 8, ∀ a b c p a' b' c' p' f n n' u : Bool,
    ternaryTable p a b c = ternaryTable p' a' b' c' →
      (ternaryMask j).testBit (pairIndex b c n (xor p u) b' c' n' (xor p' u)
        (f || xor c c' || xor (xor p u) (xor p' u))) = true →
      (ternaryMask (j + 1)).testBit (pairIndex a b c p a' b' c' p' f) = true := by
  decide +kernel

theorem ternaryMask_eight : ∀ a b c p a' b' c' p' : Bool,
    (ternaryMask 8).testBit (pairIndex a b c p a' b' c' p' (xor b b' || xor p p')) = false := by
  decide +kernel

/-- The number of the local states of a pair. -/
def statePair (s t : DelayState 17) (f : Bool) : ℕ :=
  pairIndex (s.bit 9) (s.bit 8) (s.bit 7) s.2 (t.bit 9) (t.bit 8) (t.bit 7) t.2 f

/-- A pair differs in the parity or at position `8`. -/
def midDiff (s t : DelayState 17) : Bool := xor (s.bit 8) (t.bit 8) || xor s.2 t.2

theorem ternary_survives (u : List (Bool × Bool)) (hu : u.length ≤ 8) (s t : DelayState 17)
    (f : Bool) (h : trace (delayStep 17) ternaryEmit u s = trace (delayStep 17) ternaryEmit u t)
    (hend : (run (delayStep 17) u s).bit 7 = (run (delayStep 17) u t).bit 7)
    (hf : f = true ∨ ∃ i ≤ u.length, midDiff (run (delayStep 17) (u.take i) s)
      (run (delayStep 17) (u.take i) t) = true) :
    (ternaryMask u.length).testBit (statePair s t (f || midDiff s t)) = true := by
  induction u generalizing s t f with
  | nil =>
    have hf' : (f || midDiff s t) = true := by
      rcases hf with rfl | ⟨i, _, hi⟩
      · rfl
      · simp only [List.take_nil, run_nil] at hi; simp [hi]
    rw [hf']
    exact ternaryMask_zero _ _ _ _ _ _ _ _ (by simpa [trace, ternaryEmit] using h) hend
  | cons z u ih =>
    simp only [List.length_cons] at hu
    simp only [trace, List.cons.injEq] at h
    have h1 := ih (by omega) (delayStep 17 z s) (delayStep 17 z t) (f || midDiff s t) h.2 hend (by
      rcases hf with rfl | ⟨i, hi, hd⟩
      · left; rfl
      · cases i with
        | zero => left; simp only [List.take_zero, run_nil] at hd; simp [hd]
        | succ i => right; exact ⟨i, by simpa using hi, by simpa using hd⟩)
    refine ternaryMask_succ u.length (by omega) _ _ _ _ _ _ _ _ _ (s.bit 6) (t.bit 6) z.2 h.1 ?_
    convert h1 using 2
    simp only [statePair, midDiff]
    rw [delayStep_bit_succ z s (i := 8) (by norm_num), delayStep_bit_succ z s (i := 7) (by norm_num),
      delayStep_bit_succ z s (i := 6) (by norm_num), delayStep_bit_succ z t (i := 8) (by norm_num),
      delayStep_bit_succ z t (i := 7) (by norm_num), delayStep_bit_succ z t (i := 6) (by norm_num)]
    simp only [delayStep, Bool.or_assoc]

/-- Nine ternary symbols and the eight letters between them determine the state. -/
theorem ternaryEmit_determined (u : List (Bool × Bool)) (hu : u.length = 8) (s t : DelayState 17)
    (h : trace (delayStep 17) ternaryEmit u s = trace (delayStep 17) ternaryEmit u t) :
    run (delayStep 17) u s = run (delayStep 17) u t := by
  have hno : ∀ i ≤ 8, midDiff (run (delayStep 17) (u.take i) s)
      (run (delayStep 17) (u.take i) t) = false := by
    intro i hi
    by_contra hcon
    have h1 := ternary_survives u hu.le s t false h (run_bit_common u s t 7 (by omega))
      (Or.inr ⟨i, by omega, by simpa using hcon⟩)
    rw [hu, Bool.false_or] at h1
    exact Bool.false_ne_true ((ternaryMask_eight _ _ _ _ _ _ _ _).symm.trans h1)
  have hsplit : ∀ τ ≤ 8, ∀ x : DelayState 17,
      (run (delayStep 17) u x).bit (8 + (8 - τ)) = (run (delayStep 17) (u.take τ) x).bit 8 := by
    intro τ hτ x
    have hl : (u.drop τ).length = 8 - τ := by rw [List.length_drop, hu]
    have := run_bit_add (u.drop τ) (run (delayStep 17) (u.take τ) x) 8 (by rw [hl]; omega)
    rwa [hl, ← run_append, List.take_append_drop] at this
  refine DelayState.ext_bit (fun i hi => ?_) ?_
  · rcases lt_or_ge i 8 with h1 | h1
    · exact run_bit_common u s t i (by omega)
    · have h2 := hno (16 - i) (by omega)
      simp only [midDiff, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h2
      have h3 : i = 8 + (8 - (16 - i)) := by omega
      rw [h3, hsplit _ (by omega), hsplit _ (by omega)]
      exact h2.1
  · have h2 := hno 8 le_rfl
    simp only [midDiff, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
      List.take_of_length_le hu.le] at h2
    exact h2.2

/-- **Delay `17`.** At horizon `8` the least number of core values is three. -/
theorem delay_seventeen_isLeast {G : Grid} (hG : G.H = 8) :
    IsLeast {K | Feasible (delayStep 17) (delayZero 17) G K} 3 := by
  constructor
  · have := feasible_of_determined (T := delayStep 17) (q₀ := delayZero 17) (G := G)
      (delayStep 17) (delayZero 17) id ternaryEmit rfl (fun _ _ => rfl)
      fun u hu s t h => ternaryEmit_determined u (hu.trans hG) s t h
    simpa using this
  · intro K hK
    have h1 := delay_pow_le hK
    rw [hG] at h1
    by_contra hlt
    have h2 : K ^ (8 + 1) ≤ 2 ^ (8 + 1) := Nat.pow_le_pow_left (by omega) _
    exact absurd (h1.trans h2) (by decide)

theorem gridA8_delay_seventeen :
    IsLeast {K | Feasible (delayStep 17) (delayZero 17) gridA8 K} 3 :=
  delay_seventeen_isLeast gridA8_H

end ContractingMemory
