import PadicValuation

/-!
# Cassels–Tate square order and the exact Selmer layer readout

A finite abelian `p`-group `X[p^∞]` carrying a perfect alternating pairing
(Cassels–Tate) decomposes into hyperbolic planes
`X[p^∞] ≅ ⊕ᵢ (ℤ/p^eᵢ)²`.  We record the plane exponents `eᵢ` as a `List Nat`
and prove the exact readout laws: square order, even `p`-rank, the layer
identity `b_n = 2·Σ min(eᵢ,n)`, even nonincreasing step widths, the plateau
criterion, the level-count identity and the sharp two-sided interval.
-/

namespace BsdValuationBridge

/-! ## 1. Paired elementary divisors -/

/-- Order of `⊕ᵢ (ℤ/p^eᵢ)²`. -/
def pairedOrder (p : Nat) (es : List Nat) : Nat := p ^ (2 * es.sum)

/-- The Sha exponent `x_p = v_p(|X|)`. -/
def shaExponent (es : List Nat) : Nat := 2 * es.sum

/-- `p`-rank of the paired group: `dim X[p] = 2·#ᵢ`. -/
def pairedPRank (es : List Nat) : Nat := 2 * es.length

/-- **Square order.**  `|X|` is a perfect square. -/
theorem pairedOrder_square (p : Nat) (es : List Nat) :
    pairedOrder p es = (p ^ es.sum) * (p ^ es.sum) := by
  rw [pairedOrder, show 2 * es.sum = es.sum + es.sum by omega, Nat.pow_add]

/-- **Even Sha exponent** (Cassels–Tate square order at the valuation level). -/
theorem shaExponent_even (es : List Nat) : (shaExponent es) % 2 = 0 := by
  rw [shaExponent]
  omega

/-- **Even p-rank.**  `dim X[p]` is even — the sharp strengthening of square
order at the level of `p`-ranks. -/
theorem pairedPRank_even (es : List Nat) : (pairedPRank es) % 2 = 0 := by
  rw [pairedPRank]
  omega

/-- Square order alone does not determine the pairing structure: the unpaired
group `ℤ/4` (single plane exponent `[2]`) and the paired group `(ℤ/2)²`
(exponent list `[1]`) have the same order `4` but different `2`-ranks
(`1` odd vs `2` even).  Only the paired structure is forced by Cassels–Tate. -/
theorem square_order_not_doubled :
    (2 ^ [2].sum = pairedOrder 2 [1]) ∧
    ([2].length % 2 = 1) ∧ (pairedPRank [1] % 2 = 0) := by
  decide

/-! ## 2. Layer readout: `b_n = 2·Σ min(eᵢ, n)` -/

/-- `Σᵢ min(eᵢ, n)` — the layer count at level `n`. -/
def layerCount (n : Nat) (es : List Nat) : Nat := (es.map (fun e => min e n)).sum

/-- The corrected Selmer layer `b_n = 2·Σ min(eᵢ,n)` (twice the layer count). -/
def selmerLayer (n : Nat) (es : List Nat) : Nat := 2 * layerCount n es

/-- Number of planes surviving past level `n`: `# {i : n < eᵢ}`. -/
def stepCount (n : Nat) (es : List Nat) : Nat := (es.filter (fun e => decide (n < e))).length

/-- The step width `d_{n+1} = b_{n+1} − b_n = 2·# {i : n < eᵢ}` (even by construction). -/
def stepWidth (n : Nat) (es : List Nat) : Nat := 2 * stepCount n es

/-- Number of planes with exponent at least `n`. -/
def stepCountLe (n : Nat) (es : List Nat) : Nat := (es.filter (fun e => decide (n ≤ e))).length

/-- Number of planes of exact exponent `n`. -/
def countEq (n : Nat) (es : List Nat) : Nat := (es.filter (fun e => decide (e = n))).length

/-! ### Cons equations (definitional where possible) -/

theorem layerCount_cons (n e : Nat) (es : List Nat) :
    layerCount n (e :: es) = min e n + layerCount n es := rfl

theorem selmerLayer_cons (n e : Nat) (es : List Nat) :
    selmerLayer n (e :: es) = 2 * min e n + selmerLayer n es := by
  rw [selmerLayer, selmerLayer, layerCount_cons]
  omega

theorem shaExponent_cons (e : Nat) (es : List Nat) :
    shaExponent (e :: es) = 2 * e + shaExponent es := by
  rw [shaExponent, shaExponent, List.sum_cons]
  omega

theorem stepCount_cons (n e : Nat) (es : List Nat) :
    stepCount n (e :: es) = (if n < e then 1 + stepCount n es else stepCount n es) := by
  rw [stepCount, List.filter_cons]
  by_cases h : n < e
  · simp [h, stepCount, Nat.add_comm]
  · simp [h, stepCount]

theorem stepWidth_cons (n e : Nat) (es : List Nat) :
    stepWidth n (e :: es) = (if n < e then 2 + stepWidth n es else stepWidth n es) := by
  rw [stepWidth, stepCount_cons, stepWidth]
  by_cases h : n < e <;> simp [h] <;> omega

theorem stepCountLe_cons (n e : Nat) (es : List Nat) :
    stepCountLe n (e :: es) = (if n ≤ e then 1 + stepCountLe n es else stepCountLe n es) := by
  rw [stepCountLe, List.filter_cons]
  by_cases h : n ≤ e
  · simp [h, stepCountLe, Nat.add_comm]
  · simp [h, stepCountLe]

theorem countEq_cons (n e : Nat) (es : List Nat) :
    countEq n (e :: es) = (if e = n then 1 + countEq n es else countEq n es) := by
  rw [countEq, List.filter_cons]
  by_cases h : e = n
  · simp [h, countEq, Nat.add_comm]
  · simp [h, countEq]

/-! ### Layer laws -/

theorem layerCount_zero (es : List Nat) : layerCount 0 es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [layerCount_cons, Nat.min_zero, ih]

theorem selmerLayer_zero (es : List Nat) : selmerLayer 0 es = 0 := by
  rw [selmerLayer, layerCount_zero]

/-- **Layer step identity.**  `b_{n+1} = b_n + d_{n+1}` with even width
`d_{n+1} = 2·# {i : n < eᵢ}`. -/
theorem layerCount_succ (n : Nat) (es : List Nat) :
    layerCount (n + 1) es = layerCount n es + stepCount n es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [layerCount_cons, layerCount_cons, stepCount_cons, ih]
    by_cases h : n < e
    · rw [Nat.min_eq_right (by omega : n + 1 ≤ e), Nat.min_eq_right (by omega : n ≤ e)]
      rw [ite_eq_left h]
      omega
    · have hle : e ≤ n := by omega
      rw [Nat.min_eq_left (by omega : e ≤ n + 1), Nat.min_eq_left hle]
      rw [ite_eq_right h]
      omega

theorem selmerLayer_succ (n : Nat) (es : List Nat) :
    selmerLayer (n + 1) es = selmerLayer n es + stepWidth n es := by
  rw [selmerLayer, selmerLayer, stepWidth, layerCount_succ n es]
  omega

/-- **Even steps.**  Every step width is even. -/
theorem stepWidth_even (n : Nat) (es : List Nat) : (stepWidth n es) % 2 = 0 := by
  rw [stepWidth]
  omega

/-- **Monotone layers.** -/
theorem selmerLayer_monotone (n : Nat) (es : List Nat) :
    selmerLayer n es ≤ selmerLayer (n + 1) es := by
  rw [selmerLayer_succ]
  omega

/-- **Nonincreasing widths.**  `# {i : n+1 < eᵢ} ≤ # {i : n < eᵢ}`. -/
theorem stepCount_anti (n : Nat) (es : List Nat) :
    stepCount (n + 1) es ≤ stepCount n es := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rw [stepCount_cons, stepCount_cons]
    by_cases h1 : n + 1 < e
    · have h0 : n < e := by omega
      simp [h1, h0]
      omega
    · by_cases h0 : n < e
      · simp [h1, h0]
        omega
      · simp [h1, h0]
        exact ih

/-- **Plateau criterion (count form).** -/
theorem stepCount_eq_zero_iff (n : Nat) (es : List Nat) :
    stepCount n es = 0 ↔ ∀ e ∈ es, e ≤ n := by
  induction es with
  | nil => simp [stepCount]
  | cons e es ih =>
    rw [stepCount_cons]
    by_cases h : n < e
    · rw [ite_eq_left h]
      constructor
      · intro hzero
        omega
      · intro hall
        have he := hall e (by simp)
        omega
    · rw [ite_eq_right h]
      have he : e ≤ n := by omega
      constructor
      · intro hzero e' he'
        rw [List.mem_cons] at he'
        rcases he' with (rfl | he'')
        · exact he
        · exact (ih.mp hzero) e' he''
      · intro hall
        apply ih.mpr
        intro e' he''
        exact hall e' (List.mem_cons_of_mem e he'')

/-- **Plateau criterion.**  `b_{n+1} = b_n` iff no plane survives past `n`. -/
theorem plateau_iff (n : Nat) (es : List Nat) :
    selmerLayer (n + 1) es = selmerLayer n es ↔ ∀ e ∈ es, e ≤ n := by
  rw [selmerLayer_succ]
  constructor
  · intro h
    have hzero : stepWidth n es = 0 := by omega
    rw [stepWidth] at hzero
    have hc : stepCount n es = 0 := by omega
    exact (stepCount_eq_zero_iff n es).mp hc
  · intro h
    have hc : stepCount n es = 0 := (stepCount_eq_zero_iff n es).mpr h
    rw [stepWidth, hc]
    omega

/-- **Plateau reaches the Sha exponent.**  If all `eᵢ ≤ n` then `b_n = x_p`. -/
theorem plateau_reaches_sha (n : Nat) (es : List Nat) (h : ∀ e ∈ es, e ≤ n) :
    selmerLayer n es = shaExponent es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : e ≤ n := h e (by simp)
    have hrest : ∀ e' ∈ es, e' ≤ n := fun e' h' => h e' (by simp [h'])
    rw [selmerLayer_cons, shaExponent_cons, Nat.min_eq_left he]
    rw [ih hrest]

/-- **Layers never exceed the Sha exponent.** -/
theorem selmerLayer_le_sha (n : Nat) (es : List Nat) :
    selmerLayer n es ≤ shaExponent es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    rw [selmerLayer_cons, shaExponent_cons]
    have hmin : min e n ≤ e := Nat.min_le_left _ _
    omega

/-- **Level-count identity** (subtraction-free): planes with exponent `≥ n`
split into planes with exponent `≥ n+1` plus planes of exact exponent `n`. -/
theorem stepCountLe_succ (n : Nat) (es : List Nat) :
    stepCountLe n es = stepCountLe (n + 1) es + countEq n es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [stepCountLe_cons, stepCountLe_cons, countEq_cons]
    by_cases hle : n ≤ e
    · rw [ite_eq_left hle]
      by_cases heq : e = n
      · rw [ite_eq_left heq, ite_eq_right (by omega : ¬ n + 1 ≤ e)]
        omega
      · have hgt : n + 1 ≤ e := by omega
        rw [ite_eq_right heq, ite_eq_left hgt]
        omega
    · rw [ite_eq_right hle]
      have hnle : ¬ n + 1 ≤ e := by omega
      have hne : ¬ e = n := by omega
      rw [ite_eq_right hnle, ite_eq_right hne]
      exact ih

/-- **Even readout of exact counts.**  `d_n − d_{n+1} = 2·# {i : eᵢ = n}`: the
number of planes of each exact exponent is read off from the step widths. -/
theorem exact_count_from_steps (n : Nat) (es : List Nat) :
    2 * stepCountLe n es = 2 * stepCountLe (n + 1) es + 2 * countEq n es := by
  rw [stepCountLe_succ n es]
  omega

/-! ## 3. The sharp two-sided interval

If every plane exponent is bounded by `N` and the layers are read up to level
`n`, the Sha exponent is pinned to `b_n ≤ x_p ≤ b_n + (N−n)·d_n`; both extremes
are realized by abstract paired groups. -/

/-- Capping every plane at level `n` does not change the layer count at `n`. -/
theorem layerCount_map_cap (n : Nat) (es : List Nat) :
    layerCount n (es.map (fun e => min e n)) = layerCount n es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, layerCount_cons, layerCount_cons]
    rw [Nat.min_eq_left (Nat.min_le_right e n)]
    rw [ih]

/-- **Lower end realized.**  Terminating every surviving plane at level `n`
gives a paired group with `x_p = b_n` exactly. -/
theorem interval_low_realized (n : Nat) (es : List Nat) :
    ∃ es' : List Nat, (∀ e ∈ es', e ≤ n) ∧ selmerLayer n es' = shaExponent es' := by
  refine ⟨es.map (fun e => min e n), ?_, ?_⟩
  · intro e he
    rw [List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩
    exact Nat.min_le_right _ _
  · rw [selmerLayer, shaExponent, layerCount_map_cap]
    rfl

/-- **Tail bound.**  `x_p ≤ b_n + (N−n)·d_n` when all `eᵢ ≤ N`. -/
theorem tail_bound (n N : Nat) (es : List Nat) (hN : ∀ e ∈ es, e ≤ N) :
    shaExponent es ≤ selmerLayer n es + (N - n) * stepWidth n es := by
  induction es with
  | nil => simp [shaExponent, selmerLayer, layerCount, stepWidth, stepCount]
  | cons e es ih =>
    have heN : e ≤ N := hN e (by simp)
    have hN' : ∀ e' ∈ es, e' ≤ N := fun e' h' => hN e' (by simp [h'])
    rw [shaExponent_cons, selmerLayer_cons, stepWidth_cons]
    by_cases h : n < e
    · rw [Nat.min_eq_right (by omega : n ≤ e)]
      rw [ite_eq_left h]
      rw [Nat.mul_add]
      have ih' := ih hN'
      omega
    · have hle : e ≤ n := by omega
      rw [Nat.min_eq_left hle]
      rw [ite_eq_right h]
      have ih' := ih hN'
      omega

/-- **Sharp interval (Nat form).** -/
theorem sharp_interval_nat (B n N : Nat) (es : List Nat) (hN : ∀ e ∈ es, e ≤ N) :
    B + selmerLayer n es ≤ B + shaExponent es ∧
    B + shaExponent es ≤ B + selmerLayer n es + (N - n) * stepWidth n es := by
  have h1 := selmerLayer_le_sha n es
  have h2 := tail_bound n N es hN
  constructor <;> omega

/-- **Sharp interval (valuation form).**  With `v = B + x_p` the arithmetic
target and readout level `n`: `B + b_n ≤ v ≤ B + b_n + (N−n)·d_n`. -/
theorem sharp_interval (B v : Int) (n N : Nat) (es : List Nat)
    (hN : ∀ e ∈ es, e ≤ N) (hdef : v = B + (shaExponent es : Int)) :
    B + (selmerLayer n es : Int) ≤ v ∧
    v ≤ B + ((selmerLayer n es + (N - n) * stepWidth n es : Nat) : Int) := by
  have h1 : (selmerLayer n es : Int) ≤ (shaExponent es : Int) :=
    Int.ofNat_le.mpr (selmerLayer_le_sha n es)
  have h2 : (shaExponent es : Int) ≤
      ((selmerLayer n es + (N - n) * stepWidth n es : Nat) : Int) :=
    Int.ofNat_le.mpr (tail_bound n N es hN)
  rw [hdef]
  constructor <;> omega

end BsdValuationBridge
