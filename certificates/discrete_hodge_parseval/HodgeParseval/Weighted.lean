import HodgeParseval.Decomposition

/-!
# Weighted geometry: symmetric part, skew part and zero work

Sites carry weights `d i`. Every matrix is the sum of a part that is symmetric for the
weighted product and a part that is skew for it. The skew part does no work.
-/

namespace HodgeParseval

/-- The weighted product `∑ d i u i v i`. -/
def wdot {n : Nat} (d u v : Vec n) : Rat := sum fun i => d i * (u i * v i)

def WSelfAdjoint {n : Nat} (d : Vec n) (S : Mat n) : Prop :=
  ∀ u v, wdot d u (act S v) = wdot d (act S u) v

def WSkew {n : Nat} (d : Vec n) (K : Mat n) : Prop :=
  ∀ u v, wdot d u (act K v) = -wdot d (act K u) v

theorem wdot_comm {n : Nat} (d u v : Vec n) : wdot d u v = wdot d v u :=
  sum_congr fun i => by grind

theorem wdot_comb {n : Nat} (d w u v : Vec n) (a b : Rat) :
    wdot d w (fun i => a * u i + b * v i) = a * wdot d w u + b * wdot d w v := by
  unfold wdot
  rw [← sum_mul_left, ← sum_mul_left, ← sum_add]
  exact sum_congr fun i => by grind

theorem act_comb {n : Nat} (A : Mat n) (u v : Vec n) (a b : Rat) :
    act A (fun i => a * u i + b * v i) = fun i => a * act A u i + b * act A v i := by
  funext i; unfold act
  rw [← sum_mul_left, ← sum_mul_left, ← sum_add]
  exact sum_congr fun j => by grind

theorem wdot_act {n : Nat} (d u v : Vec n) (A : Mat n) :
    wdot d u (act A v) = sum fun i => sum fun j => (d i * A i j) * (u i * v j) := by
  unfold wdot act
  exact sum_congr fun i => by
    rw [← sum_mul_left, ← sum_mul_left]; exact sum_congr fun j => by grind

/-- The coordinate vector at `k`. -/
def unit {n : Nat} (k : Fin n) : Vec n := fun i => if i = k then 1 else 0

theorem wdot_unit {n : Nat} (d : Vec n) (A : Mat n) (i j : Fin n) :
    wdot d (unit i) (act A (unit j)) = d i * A i j := by
  have h1 : act A (unit j) = fun a => A a j := by
    funext a; unfold act unit
    rw [← sum_pick j (fun k => A a k)]
    exact sum_congr fun k => by split <;> grind
  rw [h1]; unfold wdot unit
  rw [← sum_pick i (fun k => d k * A k j)]
  exact sum_congr fun k => by split <;> grind

theorem wdot_unit' {n : Nat} (d : Vec n) (A : Mat n) (i j : Fin n) :
    wdot d (act A (unit i)) (unit j) = d j * A j i := by
  rw [wdot_comm, wdot_unit]

/-- Weighted skewness means that `D K` is skew in the ordinary sense. -/
theorem wSkew_iff {n : Nat} (d : Vec n) (K : Mat n) :
    WSkew d K ↔ IsSkew fun i j => d i * K i j := by
  constructor
  · intro h i j
    have := h (unit i) (unit j)
    rwa [wdot_unit, wdot_unit'] at this
  · intro h u v
    rw [wdot_comm d (act K u) v, wdot_act, wdot_act, sum_comm, ← sum_neg]
    exact sum_congr fun i => by
      rw [← sum_neg]; exact sum_congr fun j => by have := h j i; grind

/-- Weighted self-adjointness means that `D S` is symmetric in the ordinary sense. -/
theorem wSelfAdjoint_iff {n : Nat} (d : Vec n) (S : Mat n) :
    WSelfAdjoint d S ↔ IsSymm fun i j => d i * S i j := by
  constructor
  · intro h i j
    have := h (unit i) (unit j)
    rwa [wdot_unit, wdot_unit'] at this
  · intro h u v
    rw [wdot_comm d (act S u) v, wdot_act, wdot_act, sum_comm]
    exact sum_congr fun i => sum_congr fun j => by have := h j i; grind

/-! ## Zero work -/

/-- **A weighted skew matrix does no work.** -/
theorem zero_work {n : Nat} {d : Vec n} {K : Mat n} (hK : WSkew d K) (u : Vec n) :
    wdot d u (act K u) = 0 := by
  have h1 := hK u u
  have h2 := wdot_comm d u (act K u)
  grind

theorem frob_symm_skew {n : Nat} {M G : Mat n} (hM : IsSymm M) (hG : IsSkew G) :
    frob M G = 0 := by
  have h : frob M G = -frob M G := by
    have e : frob M G = sum fun j => sum fun i => M i j * G i j := by
      unfold frob; exact sum_comm _
    have e2 : (sum fun j => sum fun i => M i j * G i j) = -frob M G := by
      unfold frob; rw [← sum_neg]
      exact sum_congr fun j => by
        rw [← sum_neg]; exact sum_congr fun i => by rw [hM i j, hG i j]; grind
    rw [← e2]; exact e
  grind

/-- Several channels at once: `n` sites, `c` channels. -/
abbrev Field (n c : Nat) := Fin n → Fin c → Rat

/-- The weighted product of two fields. -/
def fieldDot {n c : Nat} (d : Vec n) (X Y : Field n c) : Rat :=
  sum fun i => sum fun a => d i * (X i a * Y i a)

/-- The field `K X M`. -/
def sandwich {n c : Nat} (K : Mat n) (X : Field n c) (M : Mat c) : Field n c :=
  fun i a => sum fun b => (sum fun j => K i j * X j b) * M b a

/-- **Zero work with a symmetric mixing of channels.** -/
theorem zero_work_channels {n c : Nat} {d : Vec n} {K : Mat n} (hK : WSkew d K)
    (X : Field n c) {M : Mat c} (hM : IsSymm M) : fieldDot d X (sandwich K X M) = 0 := by
  have hG : IsSkew fun a b => wdot d (fun i => X i a) (act K fun j => X j b) := fun a b => by
    show wdot d _ _ = -wdot d _ _
    rw [hK, wdot_comm]
  rw [← frob_symm_skew hM hG]
  unfold fieldDot frob
  rw [sum_comm]
  refine sum_congr fun a => ?_
  have : ∀ i, d i * (X i a * sandwich K X M i a) =
      sum fun b => M a b * (d i * (X i a * act K (fun j => X j b) i)) := fun i => by
    unfold sandwich act
    rw [← sum_mul_left, ← sum_mul_left]
    exact sum_congr fun b => by rw [hM a b]; grind
  rw [sum_congr this, sum_comm]
  exact sum_congr fun b => by rw [sum_mul_left]; rfl

/-! ## The weighted split -/

/-- The adjoint for the weighted product: `D⁻¹ Tᵀ D`. -/
def wadj {n : Nat} (d : Vec n) (T : Mat n) : Mat n := fun i j => d j * T j i / d i

def wsym {n : Nat} (d : Vec n) (T : Mat n) : Mat n := fun i j => (T i j + wadj d T i j) / 2
def wskew {n : Nat} (d : Vec n) (T : Mat n) : Mat n := fun i j => (T i j - wadj d T i j) / 2

/-- The matrix product that belongs to the weighted geometry. -/
def wfrob {n : Nat} (d : Vec n) (A B : Mat n) : Rat :=
  sum fun i => sum fun j => d i / d j * (A i j * B i j)

theorem wadj_spec {n : Nat} {d : Vec n} (hd : ∀ i, d i ≠ 0) (T : Mat n) (u v : Vec n) :
    wdot d u (act T v) = wdot d (act (wadj d T) u) v := by
  rw [wdot_comm d (act (wadj d T) u) v, wdot_act, wdot_act, sum_comm]
  exact sum_congr fun i => sum_congr fun j => by
    unfold wadj; have := hd i; grind

/-- The matrix product is the trace of `A* B`. -/
theorem wfrob_eq_trace {n : Nat} (d : Vec n) (A B : Mat n) :
    wfrob d A B = sum fun j => mul (wadj d A) B j j := by
  unfold wfrob mul wadj
  rw [sum_comm]
  exact sum_congr fun j => sum_congr fun i => by grind

theorem wsplit {n : Nat} (d : Vec n) (T : Mat n) (i j : Fin n) :
    T i j = wsym d T i j + wskew d T i j := by
  unfold wsym wskew; grind

theorem wsym_selfAdjoint {n : Nat} {d : Vec n} (hd : ∀ i, d i ≠ 0) (T : Mat n) :
    WSelfAdjoint d (wsym d T) := (wSelfAdjoint_iff d _).mpr fun i j => by
  have h1 := hd i; have h2 := hd j
  unfold wsym wadj; grind

theorem wskew_skew {n : Nat} {d : Vec n} (hd : ∀ i, d i ≠ 0) (T : Mat n) :
    WSkew d (wskew d T) := (wSkew_iff d _).mpr fun i j => by
  have h1 := hd i; have h2 := hd j
  unfold wskew wadj; grind

/-- **The weighted split is unique.** -/
theorem wsplit_unique {n : Nat} {d : Vec n} (hd : ∀ i, d i ≠ 0) {T S K : Mat n}
    (hS : WSelfAdjoint d S) (hK : WSkew d K) (h : ∀ i j, T i j = S i j + K i j) (i j : Fin n) :
    S i j = wsym d T i j ∧ K i j = wskew d T i j := by
  have h1 := (wSelfAdjoint_iff d S).mp hS i j
  have h2 := (wSkew_iff d K).mp hK i j
  simp only at h1 h2
  have h3 := hd i
  unfold wsym wskew wadj
  rw [h i j, h j i]
  constructor <;> grind

/-- **The two parts are orthogonal** for the product of the weighted geometry. -/
theorem wsplit_orthogonal {n : Nat} {d : Vec n} (hd : ∀ i, d i ≠ 0) {S K : Mat n}
    (hS : WSelfAdjoint d S) (hK : WSkew d K) : wfrob d S K = 0 := by
  have h1 := (wSelfAdjoint_iff d S).mp hS
  have h2 := (wSkew_iff d K).mp hK
  have hM : IsSymm fun i j => 1 / d i * (1 / d j) * (d i * S i j) := fun i j => by
    have := h1 i j; simp only at *; rw [this]; grind
  rw [← frob_symm_skew hM h2]
  unfold wfrob frob
  exact sum_congr fun i => sum_congr fun j => by have := hd i; have := hd j; grind

theorem wsplit_pythagoras {n : Nat} {d : Vec n} (hd : ∀ i, d i ≠ 0) (T : Mat n) :
    wfrob d T T = wfrob d (wsym d T) (wsym d T) + wfrob d (wskew d T) (wskew d T) := by
  have h0 := wsplit_orthogonal hd (wsym_selfAdjoint hd T) (wskew_skew hd T)
  have e : ∀ i j, d i / d j * (T i j * T i j) =
      d i / d j * (wsym d T i j * wsym d T i j) + 2 * (d i / d j * (wsym d T i j * wskew d T i j))
        + d i / d j * (wskew d T i j * wskew d T i j) := fun i j => by
    have h := wsplit d T i j
    generalize wsym d T i j = s at *; generalize wskew d T i j = k at *
    rw [h]; grind
  unfold wfrob at *
  rw [sum_congr fun i => sum_congr fun j => e i j]
  simp only [sum_add, sum_mul_left (2 : Rat)]
  rw [h0]; grind

/-- Weighting only the rows is not enough: with weights `1, 2` the two parts then have
product `1 / 2`, not zero. -/
theorem row_weighted_product_fails :
    ∃ (d : Vec 2) (S K : Mat 2), (∀ i, 0 < d i) ∧ WSelfAdjoint d S ∧ WSkew d K ∧
      (sum fun i => sum fun j => d i * (S i j * K i j)) = 1 / 2 := by
  refine ⟨fun i => if i = 0 then 1 else 2,
    fun i j => if i = j then 0 else if i = 0 then 1 else 1 / 2,
    fun i j => if i = j then 0 else if i = 0 then 1 else -(1 / 2),
    by decide +kernel, (wSelfAdjoint_iff _ _).mpr ?_, (wSkew_iff _ _).mpr ?_, by decide +kernel⟩
  · unfold IsSymm; decide +kernel
  · unfold IsSkew; decide +kernel

/-! ## The symmetric part has a quadratic score -/

/-- The score `(1/2) ⟨x, S x⟩`. -/
def energy {n : Nat} (d : Vec n) (S : Mat n) (x : Vec n) : Rat := wdot d x (act S x) / 2

theorem energy_comb {n : Nat} {d : Vec n} {S : Mat n} (hS : WSelfAdjoint d S) (x y : Vec n)
    (t : Rat) : energy d S (fun i => 1 * x i + t * y i) =
      energy d S x + t * wdot d (act S x) y + t ^ 2 * energy d S y := by
  unfold energy
  rw [act_comb, wdot_comb, wdot_comm d _ (act S x), wdot_comm d _ (act S y),
    wdot_comb, wdot_comb, wdot_comm d (act S y) x, hS x y, wdot_comm d (act S x) x,
    wdot_comm d (act S y) y]
  grind

/-- **Exact change of the score** along a step `x - h S x`. -/
theorem energy_step {n : Nat} {d : Vec n} {S : Mat n} (hS : WSelfAdjoint d S) (x : Vec n)
    (h : Rat) : energy d S (fun i => 1 * x i + (-h) * act S x i) =
      energy d S x - h * wdot d (act S x) (act S x)
        + h ^ 2 / 2 * wdot d (act S x) (act S (act S x)) := by
  rw [energy_comb hS]; unfold energy; grind

/-- The score never rises when `h ρ ≤ 2`. -/
theorem energy_descends {n : Nat} {d : Vec n} {S : Mat n} (hd : ∀ i, 0 ≤ d i)
    (hS : WSelfAdjoint d S) {ρ h : Rat} (hh : 0 ≤ h) (hr : h * ρ ≤ 2)
    (hS1 : ∀ v, wdot d v (act S v) ≤ ρ * wdot d v v) (x : Vec n) :
    energy d S (fun i => 1 * x i + (-h) * act S x i) ≤ energy d S x := by
  rw [energy_step hS]
  have h1 := hS1 (act S x)
  have h2 : 0 ≤ wdot d (act S x) (act S x) :=
    sum_nonneg _ fun i => Rat.mul_nonneg (hd i) (sq_nonneg _)
  generalize wdot d (act S x) (act S (act S x)) = a at *
  generalize wdot d (act S x) (act S x) = b at *
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg hh hh) (show 0 ≤ ρ * b - a by grind)
  have h4 := Rat.mul_nonneg (Rat.mul_nonneg hh h2) (show 0 ≤ 2 - h * ρ by grind)
  grind

/-- All of the work of a matrix is done by its symmetric part. -/
theorem work_eq_wsym {n : Nat} {d : Vec n} (hd : ∀ i, d i ≠ 0) (T : Mat n) (u : Vec n) :
    wdot d u (act T u) = wdot d u (act (wsym d T) u) := by
  have h0 := zero_work (wskew_skew hd T) u
  have e : act T u = fun i => 1 * act (wsym d T) u i + 1 * act (wskew d T) u i := by
    funext i; unfold act
    rw [← sum_mul_left, ← sum_mul_left, ← sum_add]
    exact sum_congr fun j => by
      have h := wsplit d T i j
      generalize wsym d T i j = s at *; generalize wskew d T i j = k at *
      rw [h]; grind
  rw [e, wdot_comb, h0]; grind

end HodgeParseval
