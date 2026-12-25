import HodgeParseval.Weighted

/-!
# One step of damping, potential and rotation

The step is `T v = (1 - h m) v - h S v + h K v`, with `S` self-adjoint between `0` and `ρ`
and `K` skew of size at most `β`. Nothing is assumed about `S K - K S`.

The key move is to measure `S` from the middle of its range. The step is then the sum of
`(1 - h m - h ρ / 2) v + h K v`, whose length is known exactly because `K` does no work, and
`h (ρ / 2 - S) v`, whose length is at most `h ρ / 2` times that of `v`.
-/

namespace HodgeParseval

/-- One explicit step of size `h`. -/
def step {n : Nat} (h m : Rat) (S K : Mat n) (v : Vec n) : Vec n :=
  fun i => (1 - h * m) * v i - h * act S v i + h * act K v i

/-- The class of pairs: `0 ≤ S ≤ ρ`, `K` skew, `‖K v‖ ≤ β ‖v‖`. Commutation is not assumed. -/
structure Admissible {n : Nat} (d : Vec n) (ρ β : Rat) (S K : Mat n) : Prop where
  self : WSelfAdjoint d S
  lower : ∀ v, 0 ≤ wdot d v (act S v)
  upper : ∀ v, wdot d v (act S v) ≤ ρ * wdot d v v
  skew : WSkew d K
  size : ∀ v, wdot d (act K v) (act K v) ≤ β ^ 2 * wdot d v v

theorem wdot_self_nonneg {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) (v : Vec n) :
    0 ≤ wdot d v v := sum_nonneg _ fun i => Rat.mul_nonneg (hd i) (sq_nonneg _)

/-- Squared length of a combination. -/
theorem wdot_comb_self {n : Nat} (d x y : Vec n) (a b : Rat) :
    wdot d (fun i => a * x i + b * y i) (fun i => a * x i + b * y i) =
      a ^ 2 * wdot d x x + 2 * a * b * wdot d x y + b ^ 2 * wdot d y y := by
  rw [wdot_comb, wdot_comm d _ x, wdot_comm d _ y, wdot_comb, wdot_comb, wdot_comm d y x]; grind

theorem cauchy_schwarz {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) (x y : Vec n) :
    wdot d x y * wdot d x y ≤ wdot d x x * wdot d y y := by
  have key : ∀ a b : Rat, 0 ≤ a ^ 2 * wdot d x x + 2 * a * b * wdot d x y + b ^ 2 * wdot d y y :=
    fun a b => by rw [← wdot_comb_self]; exact wdot_self_nonneg hd _
  have hY := wdot_self_nonneg hd y
  generalize wdot d x x = X at *; generalize wdot d y y = Y at *; generalize wdot d x y = Z at *
  by_cases h0 : Y = 0
  · subst h0
    have h1 := key 1 (-(X + 1) * Z)
    have h2 := key 1 0
    by_cases hZ : Z = 0
    · subst hZ; grind
    · have h3 := key 1 (-(X + 1) / Z)
      have h4 : 2 * 1 * (-(X + 1) / Z) * Z = -2 * (X + 1) := by grind
      grind
  · have h1 := key Y (-Z)
    have h2 : 0 ≤ Y * (X * Y - Z * Z) := by grind
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos (a := Y) (b := Z * Z - X * Y) (by grind) (by grind)
    grind

/-- For `0 ≤ S ≤ ρ`: `‖S v‖² ≤ ρ ⟨v, S v⟩`. -/
theorem act_sq_le {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) {ρ : Rat} (hρ : 0 ≤ ρ) {S : Mat n}
    (hS : WSelfAdjoint d S) (h0 : ∀ v, 0 ≤ wdot d v (act S v))
    (h1 : ∀ v, wdot d v (act S v) ≤ ρ * wdot d v v) (v : Vec n) :
    wdot d (act S v) (act S v) ≤ ρ * wdot d v (act S v) := by
  have key : ∀ t : Rat, 0 ≤ wdot d v (act S v) - 2 * t * wdot d (act S v) (act S v)
      + t ^ 2 * wdot d (act S v) (act S (act S v)) := fun t => by
    have h := h0 fun i => 1 * v i + (-t) * act S v i
    rw [act_comb, wdot_comb, wdot_comm d _ (act S v), wdot_comm d _ (act S (act S v)),
      wdot_comb, wdot_comb, wdot_comm d (act S (act S v)) v, hS v (act S v),
      wdot_comm d (act S v) v, wdot_comm d (act S (act S v)) (act S v)] at h
    grind
  have hb := h1 (act S v)
  have hq := wdot_self_nonneg hd (act S v)
  have ha := h0 v
  have hu := h1 v
  generalize wdot d (act S v) (act S (act S v)) = c at *
  generalize wdot d (act S v) (act S v) = b at *
  generalize wdot d v (act S v) = a at *
  by_cases hr : ρ = 0
  · subst hr; have := key 1; grind
  · have h2 := key (1 / ρ)
    have hp : 0 < ρ := by grind
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg hρ hρ) h2
    have h4 : ρ * ρ * (a - 2 * (1 / ρ) * b + (1 / ρ) ^ 2 * c) = ρ * (ρ * a) - 2 * (ρ * b) + c := by
      grind
    rw [h4] at h3
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos hp (show 0 < b - ρ * a by grind)
    grind

/-- **Exact expansion of the squared length.** The linear cross term is absent because `K` does
no work. The term `-2 h² ⟨S v, K v⟩` is what remains of the interaction. -/
theorem step_expansion {n : Nat} {d : Vec n} {S K : Mat n} (hK : WSkew d K) (h m : Rat)
    (v : Vec n) :
    wdot d (step h m S K v) (step h m S K v) =
      (1 - h * m) ^ 2 * wdot d v v - 2 * h * (1 - h * m) * wdot d v (act S v)
        + h ^ 2 * wdot d (act S v) (act S v) + h ^ 2 * wdot d (act K v) (act K v)
        - 2 * h ^ 2 * wdot d (act S v) (act K v) := by
  have e : step h m S K v = fun i => 1 * (fun i => (1 - h * m) * v i + (-h) * act S v i) i
      + h * act K v i := by
    funext i; unfold step; grind
  have z := zero_work hK v
  rw [e, wdot_comb_self, wdot_comb_self, wdot_comm d _ (act K v), wdot_comb,
    wdot_comm d (act K v) v, wdot_comm d (act K v) (act S v), z]
  grind

/-! ## The two pieces -/

/-- The first piece: `(1 - h m - h ρ / 2) v + h K v`. -/
def turning {n : Nat} (h m ρ : Rat) (K : Mat n) (v : Vec n) : Vec n :=
  fun i => (1 - h * m - h * ρ / 2) * v i + h * act K v i

/-- The second piece: `h (ρ / 2 - S) v`. -/
def centered {n : Nat} (h ρ : Rat) (S : Mat n) (v : Vec n) : Vec n :=
  fun i => (h * ρ / 2) * v i + (-h) * act S v i

theorem step_eq {n : Nat} (h m ρ : Rat) (S K : Mat n) (v : Vec n) :
    step h m S K v = fun i => 1 * turning h m ρ K v i + 1 * centered h ρ S v i := by
  funext i; unfold step turning centered; grind

theorem turning_le {n : Nat} {d : Vec n} {ρ β : Rat} {S K : Mat n}
    (hA : Admissible d ρ β S K) (h m : Rat) (v : Vec n) :
    wdot d (turning h m ρ K v) (turning h m ρ K v) ≤
      ((1 - h * m - h * ρ / 2) ^ 2 + h ^ 2 * β ^ 2) * wdot d v v := by
  unfold turning
  rw [wdot_comb_self, zero_work hA.skew]
  have h1 := hA.size v
  have := Rat.mul_nonneg (sq_nonneg h)
    (show 0 ≤ β ^ 2 * wdot d v v - wdot d (act K v) (act K v) by grind)
  grind

theorem centered_le {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) {ρ β : Rat} (hρ : 0 ≤ ρ)
    {S K : Mat n} (hA : Admissible d ρ β S K) (h : Rat) (v : Vec n) :
    wdot d (centered h ρ S v) (centered h ρ S v) ≤ (h * ρ / 2) ^ 2 * wdot d v v := by
  unfold centered
  rw [wdot_comb_self]
  have h1 := act_sq_le hd hρ hA.self hA.lower hA.upper v
  have := Rat.mul_nonneg (sq_nonneg h)
    (show 0 ≤ ρ * wdot d v (act S v) - wdot d (act S v) (act S v) by grind)
  grind

/-! ## The bounds -/

/-- **Length bound for every admissible pair, commuting or not.** Read `σ` as a bound for the
growth factor. The condition says `σ ≥ h ρ / 2 + √((1 - h m - h ρ / 2)² + h² β²)`. -/
theorem step_bound {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) {ρ β h m σ : Rat} (hρ : 0 ≤ ρ)
    (hh : 0 ≤ h) {S K : Mat n} (hA : Admissible d ρ β S K) (hσ : h * ρ / 2 ≤ σ)
    (hc : (1 - h * m - h * ρ / 2) ^ 2 + h ^ 2 * β ^ 2 ≤ (σ - h * ρ / 2) ^ 2) (v : Vec n) :
    wdot d (step h m S K v) (step h m S K v) ≤ σ ^ 2 * wdot d v v := by
  have hX := turning_le hA h m v
  have hY := centered_le hd hρ hA h v
  have hC := cauchy_schwarz hd (turning h m ρ K v) (centered h ρ S v)
  rw [step_eq h m ρ, wdot_comb_self]
  have hq := wdot_self_nonneg hd v
  have hX0 := wdot_self_nonneg hd (turning h m ρ K v)
  have hY0 := wdot_self_nonneg hd (centered h ρ S v)
  have hr : 0 ≤ h * ρ / 2 := by have := Rat.mul_nonneg hh hρ; grind
  generalize wdot d (turning h m ρ K v) (turning h m ρ K v) = X at *
  generalize wdot d (centered h ρ S v) (centered h ρ S v) = Y at *
  generalize wdot d (turning h m ρ K v) (centered h ρ S v) = Z at *
  generalize wdot d v v = q at *
  generalize (1 - h * m - h * ρ / 2) ^ 2 + h ^ 2 * β ^ 2 = p at *
  generalize h * ρ / 2 = r at *
  have hX1 : X ≤ (σ - r) ^ 2 * q := by
    have := Rat.mul_nonneg hq (show 0 ≤ (σ - r) ^ 2 - p by grind); grind
  have hs : 0 ≤ σ - r := by grind
  have hZ : Z ≤ (σ - r) * r * q := by
    apply le_of_sq_le (Rat.mul_nonneg (Rat.mul_nonneg hs hr) hq)
    have h1 := Rat.mul_nonneg hY0 (show 0 ≤ (σ - r) ^ 2 * q - X by grind)
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (sq_nonneg (σ - r)) hq)
      (show 0 ≤ r ^ 2 * q - Y by grind)
    grind
  grind

/-- **The step never lengthens a vector** when `h (m² + m ρ + β²) ≤ 2 m`. -/
theorem step_nonexpansive {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) {ρ β h m : Rat}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ h) (hm : 0 < m) {S K : Mat n} (hA : Admissible d ρ β S K)
    (hc : h * (m ^ 2 + m * ρ + β ^ 2) ≤ 2 * m) (v : Vec n) :
    wdot d (step h m S K v) (step h m S K v) ≤ wdot d v v := by
  have h2 : h * ρ / 2 ≤ 1 := by
    apply Classical.byContradiction
    intro hn
    have h3 := Rat.mul_pos hm (show 0 < h * ρ - 2 by grind)
    have h4 := Rat.mul_nonneg hh (sq_nonneg m)
    have h5 := Rat.mul_nonneg hh (sq_nonneg β)
    grind
  have := step_bound hd hρ hh hA (m := m) (σ := 1) h2 (by
    have := Rat.mul_nonneg hh (show 0 ≤ 2 * m - h * (m ^ 2 + m * ρ + β ^ 2) by grind)
    grind) v
  grind

/-- The guaranteed relative loss of squared length per step. -/
def gain (h m ρ β : Rat) : Rat :=
  2 * h * (2 * m - h * (m ^ 2 + m * ρ + β ^ 2)) / (2 - h * ρ)

/-- **Explicit rate.** For `h ρ < 2` the squared length after a step is at most `1 - gain` times
the squared length before it, with no assumption on the sign of the gain. -/
theorem step_rate {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) {ρ β h m : Rat} (hρ : 0 ≤ ρ)
    (hh : 0 ≤ h) (hr : h * ρ < 2) {S K : Mat n} (hA : Admissible d ρ β S K) (v : Vec n) :
    wdot d (step h m S K v) (step h m S K v) ≤ (1 - gain h m ρ β) * wdot d v v := by
  have hX := turning_le hA h m v
  have hY := centered_le hd hρ hA h v
  have hC := cauchy_schwarz hd (turning h m ρ K v) (centered h ρ S v)
  have hg : 1 - gain h m ρ β = h * ρ / 2 +
      ((1 - h * m - h * ρ / 2) ^ 2 + h ^ 2 * β ^ 2) / (1 - h * ρ / 2) := by
    unfold gain; grind
  rw [step_eq h m ρ, wdot_comb_self, hg]
  have hq := wdot_self_nonneg hd v
  have hX0 := wdot_self_nonneg hd (turning h m ρ K v)
  have hr0 : 0 ≤ h * ρ / 2 := by have := Rat.mul_nonneg hh hρ; grind
  have hr1 : 0 < 1 - h * ρ / 2 := by grind
  generalize wdot d (turning h m ρ K v) (turning h m ρ K v) = X at *
  generalize wdot d (centered h ρ S v) (centered h ρ S v) = Y at *
  generalize wdot d (turning h m ρ K v) (centered h ρ S v) = Z at *
  generalize wdot d v v = q at *
  generalize (1 - h * m - h * ρ / 2) ^ 2 + h ^ 2 * β ^ 2 = p at *
  generalize h * ρ / 2 = r at *
  -- `2 (1 - r) Z ≤ r X + r (1 - r)² q`
  have hZ : 2 * (1 - r) * Z ≤ r * X + r * (1 - r) ^ 2 * q := by
    apply le_of_sq_le
    · have h1 := Rat.mul_nonneg hr0 hX0
      have h2 := Rat.mul_nonneg (Rat.mul_nonneg hr0 (sq_nonneg (1 - r))) hq
      grind
    · have h1 := Rat.mul_nonneg (sq_nonneg (1 - r)) (show 0 ≤ X * Y - Z * Z by grind)
      have h2 := Rat.mul_nonneg (Rat.mul_nonneg (sq_nonneg (1 - r)) hX0)
        (show 0 ≤ r ^ 2 * q - Y by grind)
      have h3 := Rat.mul_nonneg (sq_nonneg r) (sq_nonneg (X - (1 - r) ^ 2 * q))
      grind
  have goal' : (1 - r) * (X + 2 * Z + Y) ≤ (r * (1 - r) + p) * q := by
    have h1 := Rat.mul_nonneg (Rat.le_of_lt hr1) (show 0 ≤ r ^ 2 * q - Y by grind)
    grind
  have e : (r * (1 - r) + p) * q = (1 - r) * ((r + p / (1 - r)) * q) := by grind
  rw [e] at goal'
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_pos hr1
    (show 0 < X + 2 * Z + Y - (r + p / (1 - r)) * q by grind)
  grind

/-- The gain is positive strictly inside the condition. -/
theorem gain_pos {h m ρ β : Rat} (hh : 0 < h) (hm : 0 < m)
    (hc : h * (m ^ 2 + m * ρ + β ^ 2) < 2 * m) : h * ρ < 2 ∧ 0 < gain h m ρ β := by
  have h2 : h * ρ < 2 := by
    apply Classical.byContradiction
    intro hn
    have h3 := Rat.mul_nonneg (Rat.le_of_lt hm) (show 0 ≤ h * ρ - 2 by grind)
    have h4 := Rat.mul_nonneg (Rat.le_of_lt hh) (sq_nonneg m)
    have h5 := Rat.mul_nonneg (Rat.le_of_lt hh) (sq_nonneg β)
    grind
  refine ⟨h2, ?_⟩
  unfold gain
  rw [Rat.div_def]
  refine Rat.mul_pos ?_ (Rat.inv_pos.mpr (by grind))
  have := Rat.mul_pos hh (show 0 < 2 * m - h * (m ^ 2 + m * ρ + β ^ 2) by grind)
  grind

theorem gain_le_one {h m ρ β : Rat} (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hr : h * ρ < 2) :
    gain h m ρ β ≤ 1 := by
  have hg : 1 - gain h m ρ β = h * ρ / 2 +
      ((1 - h * m - h * ρ / 2) ^ 2 + h ^ 2 * β ^ 2) * (1 - h * ρ / 2)⁻¹ := by
    unfold gain; grind
  have h1 := Rat.mul_nonneg hh hρ
  have h2 := Rat.le_of_lt (Rat.inv_pos.mpr (show 0 < 1 - h * ρ / 2 by grind))
  have h3 := sq_nonneg (1 - h * m - h * ρ / 2)
  have h4 := sq_nonneg (h * β)
  have h5 := Rat.mul_nonneg
    (show 0 ≤ (1 - h * m - h * ρ / 2) ^ 2 + h ^ 2 * β ^ 2 by grind) h2
  grind

/-- A trajectory whose potential and rotation may change at every step. -/
def Trajectory {n : Nat} (h m : Rat) (S K : Nat → Mat n) (x : Nat → Vec n) : Prop :=
  ∀ t, x (t + 1) = step h m (S t) (K t) (x t)

/-- **Geometric decay along every trajectory**, even when `S` and `K` change with time. -/
theorem trajectory_decay {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) {ρ β h m : Rat} (hρ : 0 ≤ ρ)
    (hh : 0 ≤ h) (hr : h * ρ < 2) {S K : Nat → Mat n}
    (hA : ∀ t, Admissible d ρ β (S t) (K t)) {x : Nat → Vec n} (hx : Trajectory h m S K x) :
    ∀ t, wdot d (x t) (x t) ≤ (1 - gain h m ρ β) ^ t * wdot d (x 0) (x 0)
  | 0 => by grind
  | t + 1 => by
      have ih := trajectory_decay hd hρ hh hr hA hx t
      have hg := gain_le_one (m := m) (β := β) hh hρ hr
      have h1 := step_rate hd hρ hh hr (m := m) (hA t) (x t)
      rw [hx t]
      have h2 := Rat.mul_nonneg (show 0 ≤ 1 - gain h m ρ β by grind)
        (show 0 ≤ (1 - gain h m ρ β) ^ t * wdot d (x 0) (x 0) - wdot d (x t) (x t) by grind)
      rw [Rat.pow_succ]; grind

/-! ## What commutation buys, and what a frozen step can do in the long run -/

/-- When `S` and `K` commute the cross term vanishes, and for `h ρ ≤ 2 (1 - h m)` the bound is
the one for rotation alone. -/
theorem commuting_bound {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) {ρ β h m : Rat} (hρ : 0 ≤ ρ)
    (hh : 0 ≤ h) {S K : Mat n} (hA : Admissible d ρ β S K)
    (hcomm : ∀ v, act S (act K v) = act K (act S v)) (hr : h * ρ ≤ 2 * (1 - h * m)) (v : Vec n) :
    wdot d (step h m S K v) (step h m S K v) ≤
      ((1 - h * m) ^ 2 + h ^ 2 * β ^ 2) * wdot d v v := by
  rw [step_expansion hA.skew]
  have hz : wdot d (act S v) (act K v) = 0 := by
    have h1 := hA.self v (act K v)
    have h2 := hA.skew v (act S v)
    rw [hcomm, h2, wdot_comm d (act K v)] at h1
    grind
  have h1 := act_sq_le hd hρ hA.self hA.lower hA.upper v
  have h2 := hA.size v
  have h3 := hA.lower v
  rw [hz]
  generalize wdot d (act S v) (act S v) = b at *
  generalize wdot d v (act S v) = a at *
  generalize wdot d (act K v) (act K v) = c at *
  have k1 := Rat.mul_nonneg (sq_nonneg h) (show 0 ≤ ρ * a - b by grind)
  have k2 := Rat.mul_nonneg (Rat.mul_nonneg hh h3) (show 0 ≤ 2 * (1 - h * m) - h * ρ by grind)
  have k3 := Rat.mul_nonneg (sq_nonneg h) (show 0 ≤ β ^ 2 * wdot d v v - c by grind)
  grind

/-- **Long-run factor of a frozen step.** Suppose `T x = a x - b y` and `T y = b x + a y`, so
`a² + b²` is the squared factor per step on the plane of `x, y`. Then `a` lies between
`1 - h m - h ρ` and `1 - h m`, and `b² ≤ h² β²`, with or without commutation. -/
theorem frozen_factor_le {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) {ρ β h m : Rat} (hh : 0 ≤ h)
    {S K : Mat n} (hA : Admissible d ρ β S K) {x y : Vec n} {a b : Rat}
    (hx : step h m S K x = fun i => a * x i + (-b) * y i)
    (hy : step h m S K y = fun i => b * x i + a * y i)
    (hne : 0 < wdot d x x + wdot d y y) :
    1 - h * m - h * ρ ≤ a ∧ a ≤ 1 - h * m ∧ b ^ 2 ≤ h ^ 2 * β ^ 2 := by
  have form : ∀ u v, wdot d u (step h m S K v) =
      (1 - h * m) * wdot d u v - h * wdot d u (act S v) + h * wdot d u (act K v) := fun u v => by
    have e : step h m S K v = fun i => 1 * (fun i => (1 - h * m) * v i + (-h) * act S v i) i
        + h * act K v i := by funext i; unfold step; grind
    rw [e, wdot_comb, wdot_comb]; grind
  have xx := form x x; have yy := form y y; have xy := form x y; have yx := form y x
  rw [hx, wdot_comb] at xx yx
  rw [hy, wdot_comb] at yy xy
  rw [zero_work hA.skew] at xx yy
  have c1 := wdot_comm d x y
  have c2 : wdot d y (act S x) = wdot d x (act S y) := by rw [hA.self x y, wdot_comm]
  have c3 : wdot d x (act K y) = -wdot d y (act K x) := by rw [hA.skew x y, wdot_comm]
  have lx := hA.lower x; have ly := hA.lower y
  have ux := hA.upper x; have uy := hA.upper y
  have kx := hA.size x; have ky := hA.size y
  have csx := cauchy_schwarz hd y (act K x)
  have qx := wdot_self_nonneg hd x; have qy := wdot_self_nonneg hd y
  rw [c2] at yx; rw [c3] at xy; rw [← c1] at yy yx
  generalize wdot d x x = X at *; generalize wdot d y y = Y at *
  generalize wdot d x y = Z at *
  generalize wdot d x (act S x) = sx at *; generalize wdot d y (act S y) = sy at *
  generalize wdot d x (act S y) = sxy at *; generalize wdot d y (act K x) = kk at *
  generalize wdot d (act K x) (act K x) = nx at *
  have ea : (a - (1 - h * m)) * (X + Y) = -(h * (sx + sy)) := by grind
  have eb : b * (X + Y) = -(2 * h * kk) := by grind
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction; intro hn
    have h1 := Rat.mul_pos hne (show 0 < 1 - h * m - h * ρ - a by grind)
    have h2 := Rat.mul_nonneg hh (show 0 ≤ ρ * (X + Y) - (sx + sy) by grind)
    grind
  · apply Classical.byContradiction; intro hn
    have h1 := Rat.mul_pos hne (show 0 < a - (1 - h * m) by grind)
    have h2 := Rat.mul_nonneg hh (show 0 ≤ sx + sy by grind)
    grind
  · have k1 : kk * kk ≤ β ^ 2 * (X * Y) := by
      have := Rat.mul_nonneg qy (show 0 ≤ β ^ 2 * X - nx by grind); grind
    have k2 : 4 * (X * Y) ≤ (X + Y) ^ 2 := by have := sq_nonneg (X - Y); grind
    have k3 : 4 * (kk * kk) ≤ β ^ 2 * (X + Y) ^ 2 := by
      have := Rat.mul_nonneg (sq_nonneg β) (show 0 ≤ (X + Y) ^ 2 - 4 * (X * Y) by grind); grind
    have k4 : b ^ 2 * (X + Y) ^ 2 = h ^ 2 * (4 * (kk * kk)) := by
      have : (b * (X + Y)) ^ 2 = (2 * h * kk) ^ 2 := by rw [eb]; grind
      grind
    have k5 := Rat.mul_nonneg (sq_nonneg h)
      (show 0 ≤ β ^ 2 * (X + Y) ^ 2 - 4 * (kk * kk) by grind)
    apply Classical.byContradiction; intro hn
    have := Rat.mul_pos (Rat.mul_pos hne hne) (show 0 < b ^ 2 - h ^ 2 * β ^ 2 by grind)
    grind

/-- Hence for `h ρ ≤ 2 (1 - h m)` the squared factor never exceeds the rotation-only value. -/
theorem frozen_factor_sq_le {n : Nat} {d : Vec n} (hd : ∀ i, 0 ≤ d i) {ρ β h m : Rat}
    (hh : 0 ≤ h) {S K : Mat n} (hA : Admissible d ρ β S K) {x y : Vec n} {a b : Rat}
    (hx : step h m S K x = fun i => a * x i + (-b) * y i)
    (hy : step h m S K y = fun i => b * x i + a * y i)
    (hne : 0 < wdot d x x + wdot d y y) (hr : h * ρ ≤ 2 * (1 - h * m)) :
    a ^ 2 + b ^ 2 ≤ (1 - h * m) ^ 2 + h ^ 2 * β ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := frozen_factor_le hd hh hA hx hy hne
  have := Rat.mul_nonneg (show 0 ≤ 1 - h * m - a by grind) (show 0 ≤ 1 - h * m + a by grind)
  grind

end HodgeParseval
