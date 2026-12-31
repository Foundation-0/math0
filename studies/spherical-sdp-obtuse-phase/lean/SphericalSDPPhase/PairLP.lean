import SphericalSDPPhase.Gegenbauer

/-!
# Theorem 1: the pair LP attains the Welch value for every `1 ≤ k ≤ d`

Finite signed measures are lists of `(mass, atom)` pairs, integrated by `expect`.  The feasible
pair measure is the mixture, with weight `theta = (k-1)/(d-1)`, of the regular-simplex pair measure
`d δ_{-1/d}` and the cross-polytope pair measure `δ_{-1} + (2d-2) δ_0`.
-/

namespace SphericalSDP

/-! ## Finitely supported measures -/

/-- Integral of `f` against the finitely supported measure `l` of `(mass, atom)` pairs. -/
def expect {α : Type} : (l : List (Rat × α)) → (f : α → Rat) → Rat
  | [], _ => 0
  | p :: t, f => p.1 * f p.2 + expect t f

/-- Multiply every mass by `c`. -/
def scaleMeasure {α : Type} (c : Rat) (l : List (Rat × α)) : List (Rat × α) :=
  l.map fun p => (c * p.1, p.2)

theorem expect_append {α : Type} (l m : List (Rat × α)) (f : α → Rat) :
    expect (l ++ m) f = expect l f + expect m f := by
  induction l with
  | nil => simp only [List.nil_append, expect]; grind
  | cons p t ih => simp only [List.cons_append, expect, ih]; grind

theorem expect_scale {α : Type} (c : Rat) (l : List (Rat × α)) (f : α → Rat) :
    expect (scaleMeasure c l) f = c * expect l f := by
  induction l with
  | nil => simp only [scaleMeasure, List.map_nil, expect]; grind
  | cons p t ih =>
    simp only [scaleMeasure, List.map_cons, expect] at ih ⊢
    rw [ih]; grind

theorem expect_add {α : Type} (l : List (Rat × α)) (f g : α → Rat) :
    expect l (fun a => f a + g a) = expect l f + expect l g := by
  induction l with
  | nil => simp only [expect]; grind
  | cons p t ih => simp only [expect, ih]; grind

theorem expect_smul {α : Type} (l : List (Rat × α)) (c : Rat) (f : α → Rat) :
    expect l (fun a => c * f a) = c * expect l f := by
  induction l with
  | nil => simp only [expect]; grind
  | cons p t ih => simp only [expect, ih]; grind

/-- Two integrands that agree on every atom of nonzero mass have equal integrals. -/
theorem expect_congr {α : Type} (l : List (Rat × α)) (f g : α → Rat)
    (h : ∀ p ∈ l, p.1 ≠ 0 → f p.2 = g p.2) : expect l f = expect l g := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    have h1 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h2 : p.1 * f p.2 = p.1 * g p.2 := by
      by_cases h0 : p.1 = 0
      · rw [h0]; grind
      · rw [h p List.mem_cons_self h0]
    simp only [expect, h1, h2]

theorem expect_nonneg {α : Type} (l : List (Rat × α)) (f : α → Rat)
    (hw : ∀ p ∈ l, 0 ≤ p.1) (hf : ∀ p ∈ l, 0 ≤ f p.2) : 0 ≤ expect l f := by
  induction l with
  | nil => simp only [expect]; exact Rat.le_refl
  | cons p t ih =>
    have h1 := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
      (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    exact Rat.add_nonneg
      (Rat.mul_nonneg (hw p List.mem_cons_self) (hf p List.mem_cons_self)) h1

/-- A nonnegative integrand with zero integral vanishes on every atom of nonzero mass. -/
theorem expect_eq_zero {α : Type} (l : List (Rat × α)) (f : α → Rat)
    (hw : ∀ p ∈ l, 0 ≤ p.1) (hf : ∀ p ∈ l, 0 ≤ f p.2) (h : expect l f = 0) :
    ∀ p ∈ l, p.1 ≠ 0 → f p.2 = 0 := by
  induction l with
  | nil => intro p hp; cases hp
  | cons q t ih =>
    have hw' : ∀ p ∈ t, 0 ≤ p.1 := fun p hp => hw p (List.mem_cons_of_mem _ hp)
    have hf' : ∀ p ∈ t, 0 ≤ f p.2 := fun p hp => hf p (List.mem_cons_of_mem _ hp)
    have h1 := expect_nonneg t f hw' hf'
    have h2 := Rat.mul_nonneg (hw q List.mem_cons_self) (hf q List.mem_cons_self)
    simp only [expect] at h
    have h3 : q.1 * f q.2 = 0 := by grind
    have h4 : expect t f = 0 := by grind
    intro p hp hp0
    rcases List.mem_cons.mp hp with e | e
    · rw [e] at hp0 ⊢
      rcases Rat.mul_eq_zero.mp h3 with h5 | h5
      · exact absurd h5 hp0
      · exact h5
    · exact ih hw' hf' h4 p e hp0

/-! ## The mixture -/

/-- Off-diagonal pair measure of the regular simplex in `R^d` (`d+1` points). -/
def simplexPair (d : Nat) : List (Rat × Rat) := [((d : Rat), -1 / (d : Rat))]

/-- Off-diagonal pair measure of the cross-polytope in `R^d` (`2d` points). -/
def crossPair (d : Nat) : List (Rat × Rat) := [(1, -1), (2 * (d : Rat) - 2, 0)]

/-- Mixture weight. -/
def theta (d k : Nat) : Rat := ((k : Rat) - 1) / ((d : Rat) - 1)

/-- The feasible fixed-`N` pair measure, `N = d + k`. -/
def mixPair (d k : Nat) : List (Rat × Rat) :=
  scaleMeasure (1 - theta d k) (simplexPair d) ++ scaleMeasure (theta d k) (crossPair d)

theorem expect_mixPair (d k : Nat) (f : Rat → Rat) :
    expect (mixPair d k) f
      = (1 - theta d k) * expect (simplexPair d) f + theta d k * expect (crossPair d) f := by
  rw [mixPair, expect_append, expect_scale, expect_scale]

theorem theta_cleared {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    theta d k * ((d : Rat) - 1) = (k : Rat) - 1 := by
  have hd' : (2 : Rat) ≤ d := cast_le hd
  exact Rat.div_mul_cancel (by grind)

/-- (a) The mixture weights are nonnegative and sum to one. -/
theorem theta_mem_unit {d k : Nat} (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) :
    0 ≤ theta d k ∧ 0 ≤ 1 - theta d k ∧ (1 - theta d k) + theta d k = 1 := by
  have hd' : (2 : Rat) ≤ d := cast_le hd
  have hk' : (1 : Rat) ≤ k := cast_le hk
  have hkd' : (k : Rat) ≤ d := cast_le hkd
  have h := theta_cleared hd k
  refine ⟨div_nonneg (by grind) (by grind), ?_, by grind⟩
  exact nonneg_of_mul_nonneg (c := (d : Rat) - 1) (by grind) (by grind)

/-- Every mass of the mixture is nonnegative and every atom lies in `[-1, 0]`. -/
theorem mixPair_obtuse {d k : Nat} (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∀ p ∈ mixPair d k, 0 ≤ p.1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0 := by
  have hd' : (2 : Rat) ≤ d := cast_le hd
  have ht := theta_mem_unit hd hk hkd
  have hc := Rat.mul_inv_cancel (d : Rat) (by grind)
  have hi : 0 < (d : Rat)⁻¹ := Rat.inv_pos.mpr (by grind)
  have hi1 : 0 ≤ 1 - (d : Rat)⁻¹ :=
    nonneg_of_mul_nonneg (c := (d : Rat)) (by grind) (by grind)
  intro p hp
  simp only [mixPair, scaleMeasure, simplexPair, crossPair, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    Rat.div_def] at hp
  rcases hp with e | e | e <;> subst e
  · exact ⟨Rat.mul_nonneg ht.2.1 (by grind), by grind, by grind⟩
  · exact ⟨Rat.mul_nonneg ht.1 (by decide), (by decide : (-1 : Rat) ≤ -1), (by decide : (-1 : Rat) ≤ 0)⟩
  · exact ⟨Rat.mul_nonneg ht.1 (by grind), (by decide : (-1 : Rat) ≤ 0), (by decide : (0 : Rat) ≤ 0)⟩

/-- (b) Total off-diagonal mass `N - 1 = d + k - 1`. -/
theorem mixPair_mass {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    expect (mixPair d k) (fun _ => 1) = (d : Rat) + k - 1 := by
  have h := theta_cleared hd k
  rw [expect_mixPair]
  simp only [simplexPair, crossPair, expect]
  grind

/-- (c) Exact second moment. -/
theorem mixPair_second_moment {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    1 + expect (mixPair d k) (fun t => t ^ 2) = ((d : Rat) + k) / d := by
  have hd' : (2 : Rat) ≤ d := cast_le hd
  have h := theta_cleared hd k
  have hc := Rat.mul_inv_cancel (d : Rat) (by grind)
  refine (div_eq_of_eq_mul (by grind) ?_).symm
  rw [expect_mixPair]
  simp only [simplexPair, crossPair, expect, Rat.div_def]
  generalize (d : Rat)⁻¹ = i at *
  grind

/-- Welch value `W = N^2 / d` with `N = d + k`. -/
def welchValue (d k : Nat) : Rat := ((d : Rat) + k) ^ 2 / d

/-- (c') The mixture attains the Welch value of the frame potential. -/
theorem mixPair_attains_welch {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    ((d : Rat) + k) * (1 + expect (mixPair d k) (fun t => t ^ 2)) = welchValue d k := by
  rw [mixPair_second_moment hd k, welchValue]
  simp only [Rat.div_def]
  grind

/-- (d) Convex inheritance of a nonnegative linear functional. -/
theorem convex_inheritance {w fs fc : Rat} (h0 : 0 ≤ w) (h1 : 0 ≤ 1 - w) (hs : 0 ≤ fs)
    (hc : 0 ≤ fc) : 0 ≤ (1 - w) * fs + w * fc :=
  Rat.add_nonneg (Rat.mul_nonneg h1 hs) (Rat.mul_nonneg h0 hc)

/-- (d') Every LP constraint `0 ≤ f 1 + ∫ f` satisfied by both the simplex and the cross-polytope
pair measures (in particular every Gegenbauer constraint) is satisfied by the mixture. -/
theorem mixPair_inherits {d k : Nat} (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (f : Rat → Rat)
    (hs : 0 ≤ f 1 + expect (simplexPair d) f) (hc : 0 ≤ f 1 + expect (crossPair d) f) :
    0 ≤ f 1 + expect (mixPair d k) f := by
  have ht := theta_mem_unit hd hk hkd
  have h := convex_inheritance ht.1 ht.2.1 hs hc
  rw [expect_mixPair]
  grind

/-- (e) At `(d,k) = (3,2)` the mixture is
`(1/2) δ_{-1} + (3/2) δ_{-1/3} + 2 δ_0`, as a measure. -/
theorem mixPair_three_two (f : Rat → Rat) :
    expect (mixPair 3 2) f = 1 / 2 * f (-1) + 3 / 2 * f (-1 / 3) + 2 * f 0 := by
  have ht : theta 3 2 = 1 / 2 := by decide +kernel
  have h3 : ((3 : Nat) : Rat) = 3 := rfl
  rw [expect_mixPair, ht]
  simp only [simplexPair, crossPair, expect, h3]
  grind

/-! ## The integrality gap -/

/-- Frame potential of an orthogonal sum of regular simplices of dimensions `L`. -/
def blockPotential : (L : List Nat) → Rat
  | [] => 0
  | n :: t => ((n : Rat) + 1) ^ 2 / n + blockPotential t

/-- Frame potential of the balanced partition of `d = q k + rho` into `k` blocks:
`rho` blocks of dimension `q+1` and `k - rho` of dimension `q`. -/
def balancedPotential (k q rho : Rat) : Rat :=
  rho * ((q + 2) ^ 2 / (q + 1)) + (k - rho) * ((q + 1) ^ 2 / q)

/-- The integrality gap: balanced block potential minus the Welch (pair LP) value. -/
def deltaLP (d k : Nat) : Rat :=
  balancedPotential k ((d / k : Nat) : Rat) ((d % k : Nat) : Rat) - welchValue d k

theorem cast_div_mod (d k : Nat) :
    (d : Rat) = ((d / k : Nat) : Rat) * k + ((d % k : Nat) : Rat) := by
  have h : d = d / k * k + d % k := by rw [Nat.mul_comm]; exact (Nat.div_add_mod d k).symm
  have h2 : ((d : Nat) : Rat) = ((d / k * k + d % k : Nat) : Rat) := by rw [← h]
  rw [Rat.natCast_add, Rat.natCast_mul] at h2
  exact h2

/-- (f) Exact formula `Delta_LP = rho (k - rho) / (d q (q+1))`. -/
theorem deltaLP_formula {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) :
    deltaLP d k = ((d % k : Nat) : Rat) * ((k : Rat) - ((d % k : Nat) : Rat))
      / ((d : Rat) * ((d / k : Nat) : Rat) * (((d / k : Nat) : Rat) + 1)) := by
  have hq : (1 : Rat) ≤ ((d / k : Nat) : Rat) := cast_le (Nat.div_pos hkd hk)
  have hd : (1 : Rat) ≤ (d : Rat) := cast_le (Nat.le_trans hk hkd)
  have he := cast_div_mod d k
  rw [deltaLP, balancedPotential, welchValue]
  generalize ((d / k : Nat) : Rat) = q at *
  generalize ((d % k : Nat) : Rat) = p at *
  generalize (d : Rat) = D at *
  generalize (k : Rat) = K at *
  have h1 := Rat.mul_inv_cancel D (by grind)
  have h2 := Rat.mul_inv_cancel q (by grind)
  have h3 := Rat.mul_inv_cancel (q + 1) (by grind)
  have hp : 0 < D * q * (q + 1) := Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) (by grind)
  refine (div_eq_of_eq_mul (ne_of_pos hp) ?_).symm
  simp only [Rat.div_def]
  generalize D⁻¹ = i at *
  generalize q⁻¹ = j at *
  generalize (q + 1)⁻¹ = l at *
  have e : (p * ((q + 2) ^ 2 * l) + (K - p) * ((q + 1) ^ 2 * j) - (D + K) ^ 2 * i)
      * (D * q * (q + 1))
      = p * (q + 2) ^ 2 * D * q * ((q + 1) * l) + (K - p) * (q + 1) ^ 3 * D * (q * j)
        - (D + K) ^ 2 * q * (q + 1) * (D * i) := by grind
  rw [e, h1, h2, h3, he]
  grind

/-- (f') The gap is positive exactly when `k` does not divide `d`. -/
theorem deltaLP_pos_iff {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) :
    0 < deltaLP d k ↔ d % k ≠ 0 := by
  have hq : (1 : Rat) ≤ ((d / k : Nat) : Rat) := cast_le (Nat.div_pos hkd hk)
  have hd : (1 : Rat) ≤ (d : Rat) := cast_le (Nat.le_trans hk hkd)
  rw [deltaLP_formula hk hkd]
  constructor
  · intro h h0
    rw [h0] at h
    have h1 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h1, Rat.zero_mul, Rat.div_def, Rat.zero_mul] at h
    exact Rat.lt_irrefl h
  · intro h
    have h1 : (1 : Rat) ≤ ((d % k : Nat) : Rat) := cast_le (Nat.pos_of_ne_zero h)
    have h2 : ((d % k : Nat) : Rat) < k := Rat.natCast_lt_natCast.mpr (Nat.mod_lt _ hk)
    exact div_pos (Rat.mul_pos (by grind) (by grind))
      (Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) (by grind))

theorem deltaLP_pos_iff_not_dvd {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) :
    0 < deltaLP d k ↔ ¬ k ∣ d := by
  rw [deltaLP_pos_iff hk hkd, Nat.dvd_iff_mod_eq_zero]

theorem nat_adjacent (n q : Nat) : (0 : Rat) ≤ ((n : Rat) - q) * ((n : Rat) - q - 1) := by
  rcases Nat.lt_or_ge q n with h | h
  · have h1 : ((q + 1 : Nat) : Rat) ≤ n := cast_le h
    rw [Rat.natCast_add] at h1
    have h2 : ((1 : Nat) : Rat) = 1 := rfl
    exact Rat.mul_nonneg (by grind) (by grind)
  · have h1 : (n : Rat) ≤ q := cast_le h
    have h2 : 0 ≤ ((q : Rat) - n) * ((q : Rat) - n + 1) := Rat.mul_nonneg (by grind) (by grind)
    grind

/-- The balanced partition is optimal: *every* orthogonal decomposition of `R^d` into `k` blocks of
positive dimension has potential at least the balanced one, so with `balanced_is_attained` `deltaLP` is
the true gap. -/
theorem balanced_is_optimal {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) (L : List Nat)
    (hpos : ∀ n ∈ L, 1 ≤ n) (hlen : L.length = k) (hsum : L.sum = d) :
    welchValue d k + deltaLP d k ≤ blockPotential L := by
  have hq : (1 : Rat) ≤ ((d / k : Nat) : Rat) := cast_le (Nat.div_pos hkd hk)
  have he := cast_div_mod d k
  -- tangent-line bound for a single block
  have tangent : ∀ n : Nat, 1 ≤ n →
      (n : Rat) + 2 + (2 * ((d / k : Nat) : Rat) + 1 - n)
        * (((d / k : Nat) : Rat)⁻¹ * (((d / k : Nat) : Rat) + 1)⁻¹) ≤ ((n : Rat) + 1) ^ 2 / n := by
    intro n hn
    have hn' : (1 : Rat) ≤ n := cast_le hn
    have ha := nat_adjacent n (d / k)
    generalize ((d / k : Nat) : Rat) = q at *
    have h1 := Rat.mul_inv_cancel (n : Rat) (by grind)
    have h2 := Rat.mul_inv_cancel q (by grind)
    have h3 := Rat.mul_inv_cancel (q + 1) (by grind)
    have i1 : 0 < (n : Rat)⁻¹ := Rat.inv_pos.mpr (by grind)
    have i2 : 0 < q⁻¹ := Rat.inv_pos.mpr (by grind)
    have i3 : 0 < (q + 1)⁻¹ := Rat.inv_pos.mpr (by grind)
    rw [Rat.div_def]
    generalize (n : Rat) = N at *
    generalize N⁻¹ = a at *
    generalize q⁻¹ = b at *
    generalize (q + 1)⁻¹ = c at *
    have key : 0 ≤ a * (b * c) * ((N - q) * (N - q - 1)) :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt i1)
        (Rat.mul_nonneg (Rat.le_of_lt i2) (Rat.le_of_lt i3))) ha
    have e : a * (b * c) * ((N - q) * (N - q - 1))
        = a * (q * b) * ((q + 1) * c) - (2 * q + 1 - N) * (b * c) * (N * a)
          + (N * a - 1) * (N * (b * c)) := by grind
    rw [e, h1, h2, h3] at key
    have e2 : (N + 1) ^ 2 * a = N * (N * a) + 2 * (N * a) + a := by grind
    rw [e2, h1]
    grind
  -- sum it over the blocks
  have hsumall : ∀ M : List Nat, (∀ n ∈ M, 1 ≤ n) →
      (M.sum : Rat) + 2 * (M.length : Rat)
        + ((2 * ((d / k : Nat) : Rat) + 1) * (M.length : Rat) - (M.sum : Rat))
          * (((d / k : Nat) : Rat)⁻¹ * (((d / k : Nat) : Rat) + 1)⁻¹) ≤ blockPotential M := by
    intro M
    induction M with
    | nil =>
      intro _
      have h0 : ((0 : Nat) : Rat) = 0 := rfl
      simp only [List.sum_nil, List.length_nil, blockPotential, h0]
      grind
    | cons n t ih =>
      intro hM
      have h1 := ih fun m hm => hM m (List.mem_cons_of_mem _ hm)
      have h2 := tangent n (hM n List.mem_cons_self)
      have h3 : ((1 : Nat) : Rat) = 1 := rfl
      simp only [List.sum_cons, List.length_cons, blockPotential, Rat.natCast_add, h3]
      generalize ((d / k : Nat) : Rat)⁻¹ * (((d / k : Nat) : Rat) + 1)⁻¹ = c at *
      grind
  have h := hsumall L hpos
  rw [hlen, hsum] at h
  refine Rat.le_trans ?_ h
  have e : welchValue d k + deltaLP d k
      = balancedPotential k ((d / k : Nat) : Rat) ((d % k : Nat) : Rat) := by
    rw [deltaLP]; grind
  rw [e, balancedPotential]
  generalize ((d / k : Nat) : Rat) = q at *
  generalize ((d % k : Nat) : Rat) = p at *
  generalize (k : Rat) = K at *
  rw [he]
  have h2 := Rat.mul_inv_cancel q (by grind)
  have h3 := Rat.mul_inv_cancel (q + 1) (by grind)
  simp only [Rat.div_def]
  generalize q⁻¹ = b at *
  generalize (q + 1)⁻¹ = c at *
  have hbc : b * c = b - c := by grind
  have e3 : p * ((q + 2) ^ 2 * c) + (K - p) * ((q + 1) ^ 2 * b)
      = q * K + p + 2 * K + ((2 * q + 1) * K - (q * K + p)) * (b * c) := by grind
  rw [e3]
  exact Rat.le_refl

theorem blockPotential_append (L M : List Nat) :
    blockPotential (L ++ M) = blockPotential L + blockPotential M := by
  induction L with
  | nil => simp only [List.nil_append, blockPotential]; grind
  | cons n t ih => simp only [List.cons_append, blockPotential, ih]; grind

theorem blockPotential_replicate (m n : Nat) :
    blockPotential (List.replicate m n) = (m : Rat) * (((n : Rat) + 1) ^ 2 / n) := by
  have o : ((1 : Nat) : Rat) = 1 := rfl
  have z : ((0 : Nat) : Rat) = 0 := rfl
  induction m with
  | zero => rw [List.replicate_zero, blockPotential, z, Rat.zero_mul]
  | succ m ih => rw [List.replicate_succ, blockPotential, ih, Rat.natCast_add, o]; grind

/-- The optimum is attained by an actual partition: `rho` blocks of dimension `q + 1` and `k - rho`
of dimension `q` have length `k`, sum `d`, positive parts, and potential `W + Delta_LP`. -/
theorem balanced_is_attained {d k : Nat} (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∃ L : List Nat, (∀ n ∈ L, 1 ≤ n) ∧ L.length = k ∧ L.sum = d
      ∧ blockPotential L = welchValue d k + deltaLP d k := by
  have hq : 1 ≤ d / k := Nat.div_pos hkd hk
  have hm : d % k ≤ k := Nat.le_of_lt (Nat.mod_lt _ hk)
  refine ⟨List.replicate (d % k) (d / k + 1) ++ List.replicate (k - d % k) (d / k), ?_, ?_, ?_, ?_⟩
  · intro n hn
    rcases List.mem_append.mp hn with h | h
    · rw [(List.mem_replicate.mp h).2]; omega
    · rw [(List.mem_replicate.mp h).2]; exact hq
  · rw [List.length_append, List.length_replicate, List.length_replicate]; omega
  · rw [List.sum_append, List.sum_replicate_nat, List.sum_replicate_nat, Nat.mul_add, Nat.mul_one,
      Nat.sub_mul]
    have e := Nat.div_add_mod d k
    have l : d % k * (d / k) ≤ k * (d / k) := Nat.mul_le_mul_right _ hm
    omega
  · have o : ((1 : Nat) : Rat) = 1 := rfl
    have c : ((k - d % k : Nat) : Rat) = (k : Rat) - ((d % k : Nat) : Rat) := by
      have h : ((k - d % k + d % k : Nat) : Rat) = (k : Rat) := by rw [Nat.sub_add_cancel hm]
      rw [Rat.natCast_add] at h; grind
    have t : ((d / k : Nat) : Rat) + 1 + 1 = ((d / k : Nat) : Rat) + 2 := by grind
    rw [blockPotential_append, blockPotential_replicate, blockPotential_replicate, c,
      Rat.natCast_add, o, t, deltaLP, balancedPotential]
    grind

end SphericalSDP
