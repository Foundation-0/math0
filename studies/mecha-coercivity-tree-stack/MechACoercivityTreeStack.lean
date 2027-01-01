import Init

/-!
# Mechanism A and the post-order tree-stack peak

Finite `Int` bilinear forms on `Nat → Int`, cut off at a dimension, and finite
rooted trees with node weights `W` and retained port weights `R`.

Mechanism A: a skew operator supported on zones where the forcing vector
vanishes contributes nothing to `⟨b, Mv⟩` and nothing to `⟨v, Mv⟩`, so every
coercivity lower bound is unchanged. A positive zone-local exterior update
can raise the form. A positive Young payment strictly lowers the proved gap.

Post-order elimination: the live peak along a child order is
`max (W + Σ R(c), max_i (kept_i + P(c_i)))`. Ordering children by descending
`P(c) − R(c)` does not raise the peak of the supplied child list (exchange). No universal
permutation optimum or recursively optimized tree is proved. With every port weight
zero, the peak is the heaviest root-to-node path of `W`. On the balanced
unit tree of depth `d ≥ 1` that peak is `d + 1` and the full materialization
is `2^(d+1) − 1`.
-/

namespace MechACoercivityTreeStack

/-! ## Finite sums -/

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumTo, ih]

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo, ih]
    omega

theorem sumTo_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo, ih, Int.mul_add]

theorem sumTo_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

theorem sumTo_of_zero {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → f i = 0) : sumTo n f = 0 := by
  have h0 : sumTo n f = sumTo n (fun _ => 0) :=
    sumTo_congr (fun i hi => h i hi)
  simp [h0, sumTo_zero]

theorem sumTo_nonneg {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    exact Int.add_nonneg
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

theorem sumTo_pick {n i : Nat} (hi : i < n) (f : Nat → Int) :
    sumTo n (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumTo]
    by_cases h : i = n
    · rw [h]
      have hz : sumTo n (fun j => if n = j then f j else 0) = 0 := by
        apply sumTo_of_zero
        intro j hj
        simp [show ¬ n = j from by omega]
      rw [hz, Int.zero_add]
      simp
    · have hi' : i < n := by omega
      simp [h, ih hi', Int.add_zero]

/-! ## Bilinear forms -/

abbrev Mat := Nat → Nat → Int
abbrev Vec := Nat → Int

def dotN (n : Nat) (u v : Vec) : Int :=
  sumTo n (fun i => u i * v i)

def mulVec (n : Nat) (M : Mat) (v : Vec) : Vec :=
  fun i => sumTo n (fun j => M i j * v j)

def quadN (n : Nat) (M : Mat) (v : Vec) : Int :=
  dotN n v (mulVec n M v)

def sqNorm (n : Nat) (v : Vec) : Int :=
  dotN n v v

def addMat (A B : Mat) : Mat :=
  fun i j => A i j + B i j

def skewForm (n : Nat) (f : Nat → Nat → Int) : Int :=
  sumTo n (fun i => sumTo n (fun j => f i j))

theorem sqNorm_nonneg (n : Nat) (v : Vec) : 0 ≤ sqNorm n v := by
  unfold sqNorm dotN
  apply sumTo_nonneg
  intro i _
  have hsq : 0 ≤ (v i) ^ 2 := Int.sq_nonneg (v i)
  rw [Int.pow_succ, Int.pow_one] at hsq
  exact hsq

def IsSkew (n : Nat) (M : Mat) : Prop :=
  ∀ i j, i < n → j < n → M i j + M j i = 0

theorem diag_zero {n : Nat} {M : Mat} (h : IsSkew n M) {i : Nat}
    (hi : i < n) : M i i = 0 := by
  have hsum : M i i + M i i = 0 := h i i hi hi
  have h2 : (2 : Int) * M i i = 0 := by omega
  exact (Int.mul_eq_zero.mp h2).resolve_left (by decide)

theorem pair_cancel (a b x y : Int) (h : a + b = 0) :
    x * a * y + y * b * x = 0 := by
  have h1 : x * a * y = x * y * a := by
    rw [Int.mul_assoc, Int.mul_comm a y, ← Int.mul_assoc]
  have h2 : y * b * x = x * y * b := by
    rw [Int.mul_assoc, Int.mul_comm b x, ← Int.mul_assoc, Int.mul_comm y x]
  rw [h1, h2, ← Int.mul_add, h, Int.mul_zero]

theorem skewForm_succ (n : Nat) (f : Nat → Nat → Int) :
    skewForm (n + 1) f =
      skewForm n f + sumTo n (fun i => f i n) +
        sumTo n (fun j => f n j) + f n n := by
  unfold skewForm
  rw [sumTo]
  have hinner : sumTo n (fun i => sumTo (n + 1) (fun j => f i j)) =
      sumTo n (fun i => sumTo n (fun j => f i j) + f i n) := by
    apply sumTo_congr
    intro _ _
    rfl
  rw [hinner, sumTo_add, sumTo]
  omega

theorem skewForm_zero {n : Nat} {f : Nat → Nat → Int}
    (h : ∀ i j, i < n → j < n → f i j + f j i = 0) :
    skewForm n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [skewForm_succ]
    have htail : skewForm n f = 0 :=
      ih (fun i j hi hj => h i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
    have hdiag : f n n = 0 := by
      have hnn := h n n (Nat.lt_succ_self n) (Nat.lt_succ_self n)
      have h2 : (2 : Int) * f n n = 0 := by omega
      exact (Int.mul_eq_zero.mp h2).resolve_left (by decide)
    have hoff : sumTo n (fun i => f i n) + sumTo n (fun j => f n j) = 0 := by
      have hpt : sumTo n (fun i => f i n + f n i) = 0 := by
        apply sumTo_of_zero
        intro i hi
        exact h i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n)
      rw [sumTo_add] at hpt
      exact hpt
    omega

theorem quad_as_form (n : Nat) (M : Mat) (v : Vec) :
    quadN n M v = skewForm n (fun i j => v i * M i j * v j) := by
  unfold quadN dotN mulVec skewForm
  apply sumTo_congr
  intro i _
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro j _
  exact (Int.mul_assoc (v i) (M i j) (v j)).symm

/-- A skew matrix is orthogonal to every vector: `⟨v, Mv⟩ = 0`. -/
theorem skew_orthogonality {n : Nat} {M : Mat} (h : IsSkew n M) (v : Vec) :
    quadN n M v = 0 := by
  rw [quad_as_form]
  apply skewForm_zero
  intro i j hi hj
  exact pair_cancel (M i j) (M j i) (v i) (v j) (h i j hi hj)

theorem dot_add_right (n : Nat) (u v w : Vec) :
    dotN n u (fun i => v i + w i) = dotN n u v + dotN n u w := by
  unfold dotN
  rw [← sumTo_add]
  apply sumTo_congr
  intro i _
  exact Int.mul_add (u i) (v i) (w i)

theorem mulVec_add (n : Nat) (A B : Mat) (v : Vec) (i : Nat) :
    mulVec n (addMat A B) v i = mulVec n A v i + mulVec n B v i := by
  unfold mulVec addMat
  rw [← sumTo_add]
  apply sumTo_congr
  intro j _
  exact Int.add_mul (A i j) (B i j) (v j)

theorem quad_add (n : Nat) (A B : Mat) (v : Vec) :
    quadN n (addMat A B) v = quadN n A v + quadN n B v := by
  unfold quadN dotN
  rw [← sumTo_add]
  apply sumTo_congr
  intro i _
  rw [mulVec_add, Int.mul_add]

/-- Activating a skew update leaves the quadratic form exactly unchanged. -/
theorem gap_preserved {n : Nat} {A M : Mat} (hM : IsSkew n M) (v : Vec) :
    quadN n (addMat A M) v = quadN n A v := by
  rw [quad_add, skew_orthogonality hM, Int.add_zero]

theorem diag_row (n : Nat) (c : Int) (v : Vec) {i : Nat} (hi : i < n) :
    sumTo n (fun j => (if i = j then c else 0) * v j) = c * v i := by
  have hpick := sumTo_pick hi (fun j => c * v j)
  rw [← hpick]
  apply sumTo_congr
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- A scalar diagonal has quadratic form `c ‖v‖²`. -/
theorem diag_quad (n : Nat) (c : Int) (v : Vec) :
    quadN n (fun i j => if i = j then c else 0) v = c * sqNorm n v := by
  simp only [quadN, sqNorm, dotN, mulVec]
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro i hi
  rw [diag_row n c v hi]
  rw [← Int.mul_assoc, Int.mul_comm (v i) c, Int.mul_assoc]

/-- Skew activation preserves the exact diagonal coercivity gap. -/
theorem coercive_gap_exact {n : Nat} {c : Int} {M : Mat} (hM : IsSkew n M)
    (v : Vec) :
    quadN n (addMat (fun i j => if i = j then c else 0) M) v =
      c * sqNorm n v := by
  rw [quad_add, diag_quad, skew_orthogonality hM, Int.add_zero]

/-! ## Zones and support-disjoint forcing -/

def inZone (a b i : Nat) : Bool :=
  decide (a ≤ i) && decide (i < b)

def sameZone : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (a, b) :: zs, i, j =>
      (inZone a b i && inZone a b j) || sameZone zs i j

def inAny : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (a, b) :: zs, i => inZone a b i || inAny zs i

def ZoneLocal (n : Nat) (zones : List (Nat × Nat)) (M : Mat) : Prop :=
  ∀ i j, i < n → j < n → sameZone zones i j = false → M i j = 0

def VanishesZones (n : Nat) (zones : List (Nat × Nat)) (b : Vec) : Prop :=
  ∀ i, i < n → inAny zones i = true → b i = 0

def BlocksSkew (n : Nat) (zones : List (Nat × Nat)) (M : Mat) : Prop :=
  ∀ i j, i < n → j < n → sameZone zones i j = true → M i j + M j i = 0

theorem sameZone_comm (zones : List (Nat × Nat)) (i j : Nat) :
    sameZone zones i j = sameZone zones j i := by
  induction zones with
  | nil => rfl
  | cons p zs ih =>
    cases p with
    | mk a b =>
      simp only [sameZone, ih, Bool.and_comm]

theorem inAny_of_same {zones : List (Nat × Nat)} {i j : Nat}
    (h : sameZone zones i j = true) : inAny zones i = true := by
  induction zones with
  | nil => simp [sameZone] at h
  | cons p zs ih =>
    cases p with
    | mk a b =>
      simp only [sameZone, inAny] at h ⊢
      cases hAnd : inZone a b i && inZone a b j
      · simp only [hAnd, Bool.false_or] at h
        exact Bool.or_eq_true_iff.mpr (Or.inr (ih h))
      · exact Bool.or_eq_true_iff.mpr
          (Or.inl (Bool.left_eq_true_of_and_eq_true hAnd))

theorem mulVec_outside {n : Nat} {zones : List (Nat × Nat)} {M : Mat} {v : Vec}
    (hM : ZoneLocal n zones M) {i : Nat} (hi : i < n)
    (ho : inAny zones i = false) : mulVec n M v i = 0 := by
  unfold mulVec
  apply sumTo_of_zero
  intro j hj
  have hs : sameZone zones i j = false := by
    cases hs : sameZone zones i j with
    | false => rfl
    | true =>
      have hin := inAny_of_same hs
      simp [ho] at hin
  rw [hM i j hi hj hs, Int.zero_mul]

/-- Forcing supported off the active zones has zero pairing against `Mv`. -/
theorem cross_zones {n : Nat} {zones : List (Nat × Nat)} {M : Mat} {b : Vec}
    (hM : ZoneLocal n zones M) (hb : VanishesZones n zones b) (v : Vec) :
    dotN n b (mulVec n M v) = 0 := by
  unfold dotN
  apply sumTo_of_zero
  intro i hi
  cases hIn : inAny zones i with
  | true => rw [hb i hi hIn, Int.zero_mul]
  | false => rw [mulVec_outside hM hi hIn, Int.mul_zero]

theorem skew_of_zones {n : Nat} {zones : List (Nat × Nat)} {M : Mat}
    (hL : ZoneLocal n zones M) (hS : BlocksSkew n zones M) : IsSkew n M := by
  intro i j hi hj
  cases hs : sameZone zones i j with
  | true => exact hS i j hi hj hs
  | false =>
    have hji : sameZone zones j i = false := by
      rw [sameZone_comm, hs]
    rw [hL i j hi hj hs, hL j i hj hi hji]
    rfl

/-- Multi-zone deactivation: the cross term and the skew form both vanish. -/
theorem mechanismA_zones {n : Nat} {zones : List (Nat × Nat)} {M : Mat} {b : Vec}
    (hL : ZoneLocal n zones M) (hS : BlocksSkew n zones M)
    (hb : VanishesZones n zones b) (v : Vec) :
    dotN n b (mulVec n M v) = 0 ∧ quadN n M v = 0 := by
  exact ⟨cross_zones hL hb v, skew_orthogonality (skew_of_zones hL hS) v⟩

/-! ## Young payment versus an untouched gap -/

theorem young_split (α ε s : Nat) (hε : ε ≤ α) :
    (α - ε) * s + ε * s = α * s := by
  rw [← Nat.add_mul, Nat.sub_add_cancel hε]

/-- A positive payment strictly lowers the proved multiple of a positive mass. -/
theorem young_strict (α ε s : Nat) (hε : 0 < ε) (hs : 0 < s) (hle : ε ≤ α) :
    (α - ε) * s < α * s := by
  have hsplit := young_split α ε s hle
  have hmul : ε ≤ ε * s := Nat.le_mul_of_pos_right ε hs
  have hpos : 0 < ε * s := Nat.lt_of_lt_of_le hε hmul
  omega

theorem young_payment_bound (α ε s pert : Nat) (hle : ε ≤ α) (hp : pert ≤ ε * s) :
    (α - ε) * s + pert ≤ α * s := by
  have hsplit := young_split α ε s hle
  omega

/-- The half-gap `1/2` taxed by a `1/5` defect leaves `3/10`, strictly smaller. -/
theorem certificate_gap_scales (s : Nat) (hs : 0 < s) :
    (5 - 2) * s < 5 * s ∧ (5 - 2) * s = 3 * s := by
  constructor
  · exact young_strict 5 2 s (by decide) hs (by decide)
  · omega

/-! ## Support product and the dyadic shell census -/

def forceRadius : Nat := 165
def squareSide : Nat := 40960

/-- Product of two stipulated indicator functions. Their supports are disjoint
by definition; this identity is not evidence for a physical force or weight. -/
def supportProduct (radius forceR : Nat) : Nat :=
  (if radius < forceR then 1 else 0) * (if radius ≤ forceR then 0 else 1)

theorem supportProduct_zero (radius : Nat) : supportProduct radius forceRadius = 0 := by
  unfold supportProduct forceRadius
  by_cases h : radius < 165
  · have hle : radius ≤ 165 := Nat.le_of_lt h
    simp [h, hle]
  · simp [h]

theorem band_seventh : forceRadius * 2 ^ 7 = 21120 := by decide

theorem band_eighth : forceRadius * 2 ^ 8 = 42240 := by decide

theorem seven_bands :
    forceRadius * 2 ^ 7 ≤ squareSide ∧ squareSide < forceRadius * 2 ^ 8 := by
  decide

theorem outer_ratio : squareSide * 33 = 21120 * 64 := by decide

theorem side_quotient : squareSide * 33 = forceRadius * 8192 := by decide

theorem band_inside (k : Nat) (hk : k ≤ 7) :
    forceRadius * 2 ^ k ≤ squareSide := by
  have hpow : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hmul : forceRadius * 2 ^ k ≤ forceRadius * 2 ^ 7 :=
    Nat.mul_le_mul_left _ hpow
  have h7 : forceRadius * 2 ^ 7 ≤ squareSide := seven_bands.1
  exact Nat.le_trans (by simpa [band_seventh] using hmul) h7

/-! ## Concrete two-exterior-zone witness (`J = 3`) -/

theorem nat_lt_five (i : Nat) (hi : i < 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

def extZones : List (Nat × Nat) := [(1, 3), (3, 5)]
def loZone : List (Nat × Nat) := [(1, 3)]
def hiZone : List (Nat × Nat) := [(3, 5)]

def skewLo : Mat
  | 1, 2 => 4
  | 2, 1 => -4
  | _, _ => 0

def skewHi : Mat
  | 3, 4 => 7
  | 4, 3 => -7
  | _, _ => 0

def extSkew : Mat := addMat skewLo skewHi

def bForce : Vec
  | 0 => 4
  | _ => 0

def symA : Mat := fun i j => if i = j then (2 : Int) else 0

def boost : Mat
  | 2, 2 => 1
  | _, _ => 0

def e2 : Vec
  | 2 => 1
  | _ => 0

theorem zone_count_j :
    extZones.length = 2 ∧ extZones.length + 1 = 3 ∧ 2 ≤ extZones.length + 1 := by
  decide

theorem skewLo_isSkew : IsSkew 5 skewLo := by
  intro i j hi hj
  rcases nat_lt_five i hi with rfl | rfl | rfl | rfl | rfl
  <;> rcases nat_lt_five j hj with rfl | rfl | rfl | rfl | rfl
  <;> decide

theorem skewHi_isSkew : IsSkew 5 skewHi := by
  intro i j hi hj
  rcases nat_lt_five i hi with rfl | rfl | rfl | rfl | rfl
  <;> rcases nat_lt_five j hj with rfl | rfl | rfl | rfl | rfl
  <;> decide

theorem extSkew_isSkew : IsSkew 5 extSkew := by
  intro i j hi hj
  have hL := skewLo_isSkew i j hi hj
  have hH := skewHi_isSkew i j hi hj
  simp only [extSkew, addMat]
  omega

theorem skewLo_entry (i j : Nat) (hi : i < 5) (hj : j < 5) :
    skewLo i j = 0 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 := by
  rcases nat_lt_five i hi with rfl | rfl | rfl | rfl | rfl
  <;> rcases nat_lt_five j hj with rfl | rfl | rfl | rfl | rfl
  <;> decide

theorem skewHi_entry (i j : Nat) (hi : i < 5) (hj : j < 5) :
    skewHi i j = 0 ∨ i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3 := by
  rcases nat_lt_five i hi with rfl | rfl | rfl | rfl | rfl
  <;> rcases nat_lt_five j hj with rfl | rfl | rfl | rfl | rfl
  <;> decide

theorem extSkew_entry (i j : Nat) (hi : i < 5) (hj : j < 5) :
    extSkew i j = 0 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 ∨
      i = 3 ∧ j = 4 ∨ i = 4 ∧ j = 3 := by
  rcases nat_lt_five i hi with rfl | rfl | rfl | rfl | rfl
  <;> rcases nat_lt_five j hj with rfl | rfl | rfl | rfl | rfl
  <;> decide

theorem skewLo_local : ZoneLocal 5 loZone skewLo := by
  intro i j hi hj hs
  rcases skewLo_entry i j hi hj with h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h0
  · have hsame : sameZone loZone 1 2 = true := by decide
    simp [hsame] at hs
  · have hsame : sameZone loZone 2 1 = true := by decide
    simp [hsame] at hs

theorem skewHi_local : ZoneLocal 5 hiZone skewHi := by
  intro i j hi hj hs
  rcases skewHi_entry i j hi hj with h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h0
  · have hsame : sameZone hiZone 3 4 = true := by decide
    simp [hsame] at hs
  · have hsame : sameZone hiZone 4 3 = true := by decide
    simp [hsame] at hs

theorem extSkew_local : ZoneLocal 5 extZones extSkew := by
  intro i j hi hj hs
  rcases extSkew_entry i j hi hj with h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h0
  · have hsame : sameZone extZones 1 2 = true := by decide
    simp [hsame] at hs
  · have hsame : sameZone extZones 2 1 = true := by decide
    simp [hsame] at hs
  · have hsame : sameZone extZones 3 4 = true := by decide
    simp [hsame] at hs
  · have hsame : sameZone extZones 4 3 = true := by decide
    simp [hsame] at hs

theorem bForce_outside_zero (zones : List (Nat × Nat))
    (h0 : inAny zones 0 = false) : VanishesZones 5 zones bForce := by
  intro i hi hIn
  rcases nat_lt_five i hi with rfl | rfl | rfl | rfl | rfl
  · simp [h0] at hIn
  · rfl
  · rfl
  · rfl
  · rfl

theorem bForce_vanishes_ext : VanishesZones 5 extZones bForce :=
  bForce_outside_zero extZones (by decide)

theorem bForce_vanishes_lo : VanishesZones 5 loZone bForce :=
  bForce_outside_zero loZone (by decide)

theorem bForce_vanishes_hi : VanishesZones 5 hiZone bForce :=
  bForce_outside_zero hiZone (by decide)

theorem skewLo_cross (v : Vec) : dotN 5 bForce (mulVec 5 skewLo v) = 0 :=
  cross_zones skewLo_local bForce_vanishes_lo v

theorem skewHi_cross (v : Vec) : dotN 5 bForce (mulVec 5 skewHi v) = 0 :=
  cross_zones skewHi_local bForce_vanishes_hi v

theorem dot_ext_split (v : Vec) :
    dotN 5 bForce (mulVec 5 extSkew v) =
      dotN 5 bForce (mulVec 5 skewLo v) +
        dotN 5 bForce (mulVec 5 skewHi v) := by
  unfold dotN
  rw [show extSkew = addMat skewLo skewHi from rfl, ← sumTo_add]
  apply sumTo_congr
  intro _ _
  rw [mulVec_add, Int.mul_add]

/-- Two exterior zones: each forcing cross term is zero, and so is their sum. -/
theorem both_zones_cross (v : Vec) :
    dotN 5 bForce (mulVec 5 skewLo v) = 0 ∧
    dotN 5 bForce (mulVec 5 skewHi v) = 0 ∧
    dotN 5 bForce (mulVec 5 extSkew v) = 0 := by
  refine ⟨skewLo_cross v, skewHi_cross v, ?_⟩
  rw [dot_ext_split, skewLo_cross, skewHi_cross, Int.zero_add]

theorem ext_quad_zero (v : Vec) : quadN 5 extSkew v = 0 :=
  skew_orthogonality extSkew_isSkew v

theorem ext_gap_preserved (v : Vec) :
    quadN 5 (addMat symA extSkew) v = quadN 5 symA v :=
  gap_preserved extSkew_isSkew v

theorem mechanismA_witness (v : Vec) :
    dotN 5 bForce (mulVec 5 extSkew v) = 0 ∧ quadN 5 extSkew v = 0 :=
  ⟨(both_zones_cross v).2.2, ext_quad_zero v⟩

theorem skewLo_blocks : BlocksSkew 5 loZone skewLo := by
  intro i j hi hj _hs
  exact skewLo_isSkew i j hi hj

theorem skewHi_blocks : BlocksSkew 5 hiZone skewHi := by
  intro i j hi hj _hs
  exact skewHi_isSkew i j hi hj

theorem extSkew_blocks : BlocksSkew 5 extZones extSkew := by
  intro i j hi hj _hs
  exact extSkew_isSkew i j hi hj

theorem mechanismA_on_witness (v : Vec) :
    dotN 5 bForce (mulVec 5 extSkew v) = 0 ∧ quadN 5 extSkew v = 0 :=
  mechanismA_zones extSkew_local extSkew_blocks bForce_vanishes_ext v

theorem boost_entry (i j : Nat) (hi : i < 5) (hj : j < 5) :
    boost i j = 0 ∨ i = 2 ∧ j = 2 := by
  rcases nat_lt_five i hi with rfl | rfl | rfl | rfl | rfl
  <;> rcases nat_lt_five j hj with rfl | rfl | rfl | rfl | rfl
  <;> decide

theorem boost_local : ZoneLocal 5 loZone boost := by
  intro i j hi hj hs
  rcases boost_entry i j hi hj with h0 | ⟨rfl, rfl⟩
  · exact h0
  · have hsame : sameZone loZone 2 2 = true := by decide
    simp [hsame] at hs

theorem boost_cross (v : Vec) : dotN 5 bForce (mulVec 5 boost v) = 0 :=
  cross_zones boost_local bForce_vanishes_lo v

theorem sym_quad_e2 : quadN 5 symA e2 = 2 := by decide

theorem boost_quad_e2 : quadN 5 boost e2 = 1 := by decide

theorem boosted_quad_e2 : quadN 5 (addMat symA boost) e2 = 3 := by
  rw [quad_add, sym_quad_e2, boost_quad_e2]
  decide

theorem exterior_boost_strict :
    quadN 5 symA e2 < quadN 5 (addMat symA boost) e2 := by
  rw [sym_quad_e2, boosted_quad_e2]
  decide

theorem boosted_gap_still_skew (v : Vec) :
    quadN 5 (addMat (addMat symA boost) extSkew) v =
      quadN 5 (addMat symA boost) v :=
  gap_preserved extSkew_isSkew v

/-! ## Weighted post-order schedules -/

structure Job where
  pk : Nat
  rt : Nat
deriving DecidableEq, Repr

abbrev ScoreGe (a b : Job) : Prop := b.pk + a.rt ≤ a.pk + b.rt

def sumRt : List Job → Nat
  | [] => 0
  | j :: js => j.rt + sumRt js

def sumPk : List Job → Nat
  | [] => 0
  | j :: js => j.pk + sumPk js

def maxPk : List Job → Nat
  | [] => 0
  | j :: js => max j.pk (maxPk js)

def seqPeak (w : Nat) : List Job → Nat
  | [] => w
  | j :: js => max (w + j.pk) (seqPeak (w + j.rt) js)

def duringMax : Nat → List Job → Nat
  | _, [] => 0
  | w, j :: js => max (w + j.pk) (duringMax (w + j.rt) js)

theorem seqPeak_nil (w : Nat) : seqPeak w [] = w := rfl

theorem seqPeak_cons (w : Nat) (j : Job) (js : List Job) :
    seqPeak w (j :: js) = max (w + j.pk) (seqPeak (w + j.rt) js) := rfl

theorem seqPeak_ge_base (w : Nat) (jobs : List Job) : w ≤ seqPeak w jobs := by
  induction jobs generalizing w with
  | nil => exact Nat.le_refl w
  | cons j js ih =>
    unfold seqPeak
    exact Nat.le_trans (Nat.le_add_right w j.pk) (Nat.le_max_left _ _)

theorem seqPeak_split (w : Nat) (jobs : List Job) :
    seqPeak w jobs = max (duringMax w jobs) (w + sumRt jobs) := by
  induction jobs generalizing w with
  | nil =>
    unfold seqPeak duringMax sumRt
    rw [Nat.add_zero, Nat.max_eq_right (Nat.zero_le w)]
  | cons j js ih =>
    unfold seqPeak duringMax sumRt
    rw [ih (w + j.rt)]
    have hsum : (w + j.rt) + sumRt js = w + (j.rt + sumRt js) := by
      rw [Nat.add_assoc]
    rw [hsum, ← Nat.max_assoc]

theorem seqPeak_zero_ports (w : Nat) (jobs : List Job)
    (h : ∀ j ∈ jobs, j.rt = 0) : seqPeak w jobs = w + maxPk jobs := by
  induction jobs generalizing w with
  | nil =>
    unfold seqPeak maxPk
    rw [Nat.add_zero]
  | cons j js ih =>
    have hj : j.rt = 0 := h j (List.Mem.head js)
    have hjs : ∀ k ∈ js, k.rt = 0 := fun k hk => h k (List.Mem.tail j hk)
    unfold seqPeak maxPk
    rw [hj, Nat.add_zero, ih w hjs, Nat.add_max_add_left]

theorem seqPeak_le_sumPk (w : Nat) (jobs : List Job)
    (h : ∀ j ∈ jobs, j.rt ≤ j.pk) : seqPeak w jobs ≤ w + sumPk jobs := by
  induction jobs generalizing w with
  | nil =>
    unfold seqPeak sumPk
    rw [Nat.add_zero]
    exact Nat.le_refl _
  | cons j js ih =>
    have hj : j.rt ≤ j.pk := h j (List.Mem.head js)
    have hjs : ∀ k ∈ js, k.rt ≤ k.pk := fun k hk => h k (List.Mem.tail j hk)
    unfold seqPeak sumPk
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · rw [← Nat.add_assoc]
      exact Nat.le_add_right (w + j.pk) (sumPk js)
    · have ih' := ih (w + j.rt) hjs
      rw [← Nat.add_assoc]
      exact Nat.le_trans ih' (Nat.add_le_add_right (Nat.add_le_add_left hj w) (sumPk js))

theorem scoreGe_trans (a b c : Job) (hab : ScoreGe a b) (hbc : ScoreGe b c) :
    ScoreGe a c := by
  omega

theorem scoreGe_total (a b : Job) : ScoreGe a b ∨ ScoreGe b a :=
  Nat.le_total _ _

theorem seqPeak_cons_le (w : Nat) (j : Job) (js1 js2 : List Job)
    (h : seqPeak (w + j.rt) js1 ≤ seqPeak (w + j.rt) js2) :
    seqPeak w (j :: js1) ≤ seqPeak w (j :: js2) := by
  unfold seqPeak
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · exact Nat.le_max_left _ _
  · exact Nat.le_trans h (Nat.le_max_right _ _)

/-- Adjacent exchange: the higher `P − R` child first does not raise the peak. -/
theorem seqPeak_prefer (w : Nat) (a b : Job) (rest : List Job) (h : ScoreGe a b) :
    seqPeak w (a :: b :: rest) ≤ seqPeak w (b :: a :: rest) := by
  rw [seqPeak_cons, seqPeak_cons, seqPeak_cons, seqPeak_cons]
  have htail : seqPeak (w + a.rt + b.rt) rest = seqPeak (w + b.rt + a.rt) rest := by
    congr 1
    omega
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · have h1 : w + a.pk ≤ w + b.rt + a.pk := by omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  · refine Nat.max_le.mpr ⟨?_, ?_⟩
    · have h2 : w + a.rt + b.pk ≤ w + b.rt + a.pk := by omega
      exact Nat.le_trans h2 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · rw [htail]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem tie_swap_eq (w : Nat) (a b : Job) (rest : List Job)
    (h1 : ScoreGe a b) (h2 : ScoreGe b a) :
    seqPeak w (a :: b :: rest) = seqPeak w (b :: a :: rest) :=
  Nat.le_antisymm (seqPeak_prefer w a b rest h1) (seqPeak_prefer w b a rest h2)

def countLt (a : Job) : List Job → Nat
  | [] => 0
  | b :: bs => (if ScoreGe a b then 0 else 1) + countLt a bs

def invCount : List Job → Nat
  | [] => 0
  | a :: as => countLt a as + invCount as

theorem count_zero_cons (a b : Job) (bs : List Job) :
    countLt a (b :: bs) = 0 ↔ ScoreGe a b ∧ countLt a bs = 0 := by
  constructor
  · intro h
    cases Nat.decLe (b.pk + a.rt) (a.pk + b.rt) with
    | isTrue hge =>
      have h0 : countLt a bs = 0 := by
        have h' : 0 + countLt a bs = 0 := by
          simpa [countLt, ite_eq_left hge] using h
        rw [Nat.zero_add] at h'
        exact h'
      exact ⟨hge, h0⟩
    | isFalse hlt =>
      simp [countLt, ite_eq_right hlt] at h
  · rintro ⟨hge, h0⟩
    simp [countLt, ite_eq_left hge, h0]

theorem countLt_zero_mem (a : Job) (js : List Job) (h : countLt a js = 0) :
    ∀ j ∈ js, ScoreGe a j := by
  induction js with
  | nil =>
    intro j hj
    nomatch hj
  | cons b bs ih =>
    intro j hj
    have ⟨hb, hbs⟩ := (count_zero_cons a b bs).mp h
    cases hj with
    | head => exact hb
    | tail _ hj => exact ih hbs j hj

theorem countLt_zero_trans (a b : Job) (rest : List Job)
    (hab : ScoreGe a b) (hb : countLt b rest = 0) : countLt a rest = 0 := by
  induction rest with
  | nil => rfl
  | cons c cs ih =>
    have ⟨hbc, hcs⟩ := (count_zero_cons b c cs).mp hb
    exact (count_zero_cons a c cs).mpr ⟨scoreGe_trans a b c hab hbc, ih hcs⟩

theorem inv_zero_head (a b : Job) (rest : List Job)
    (hab : ScoreGe a b) (ht : invCount (b :: rest) = 0) :
    invCount (a :: b :: rest) = 0 := by
  have hcount : countLt b rest = 0 := by
    unfold invCount at ht
    omega
  have htail : invCount rest = 0 := by
    unfold invCount at ht
    omega
  have hall : countLt a (b :: rest) = 0 :=
    (count_zero_cons a b rest).mpr ⟨hab, countLt_zero_trans a b rest hab hcount⟩
  rw [show invCount (a :: b :: rest) =
      countLt a (b :: rest) + invCount (b :: rest) from rfl]
  rw [hall, ht, Nat.zero_add]

theorem sorted_desc (a : Job) (js : List Job) (h : invCount (a :: js) = 0) :
    ∀ j ∈ js, ScoreGe a j := by
  have hc : countLt a js = 0 := by
    unfold invCount at h
    omega
  exact countLt_zero_mem a js hc

theorem inv_zero_tail (a : Job) (js : List Job) (h : invCount (a :: js) = 0) :
    invCount js = 0 := by
  unfold invCount at h
  omega

/-- One bubble pass, structural on the fuel. `fuel = jobs.length` finishes the pass. -/
def bubbleFuel : Nat → List Job → List Job
  | 0, jobs => jobs
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | n + 1, a :: b :: rest =>
      if ScoreGe a b then
        a :: bubbleFuel n (b :: rest)
      else
        b :: bubbleFuel n (a :: rest)

theorem bubbleFuel_zero (jobs : List Job) : bubbleFuel 0 jobs = jobs := rfl

theorem bubbleFuel_nil (n : Nat) : bubbleFuel (n + 1) [] = [] := rfl

theorem bubbleFuel_one (n : Nat) (a : Job) : bubbleFuel (n + 1) [a] = [a] := rfl

theorem bubbleFuel_two (n : Nat) (a b : Job) (rest : List Job) :
    bubbleFuel (n + 1) (a :: b :: rest) =
      if ScoreGe a b then a :: bubbleFuel n (b :: rest)
      else b :: bubbleFuel n (a :: rest) := rfl

def bubbleOnce (jobs : List Job) : List Job :=
  bubbleFuel jobs.length jobs

theorem countLt_bubbleFuel (a : Job) (fuel : Nat) (jobs : List Job)
    (h : jobs.length ≤ fuel) :
    countLt a (bubbleFuel fuel jobs) = countLt a jobs := by
  induction fuel generalizing jobs with
  | zero =>
    cases jobs with
    | nil => rw [bubbleFuel_zero]
    | cons _ _ =>
      simp only [List.length_cons] at h ⊢
      omega
  | succ fuel ih =>
    cases jobs with
    | nil => rw [bubbleFuel_nil]
    | cons b rest =>
      cases rest with
      | nil => rw [bubbleFuel_one]
      | cons c rest2 =>
        have h1 : (c :: rest2).length ≤ fuel := by
          simp only [List.length_cons] at h ⊢
          omega
        have h2 : (b :: rest2).length ≤ fuel := by
          simp only [List.length_cons] at h ⊢
          omega
        rw [bubbleFuel_two]
        cases Nat.decLe (c.pk + b.rt) (b.pk + c.rt) with
        | isTrue hge =>
          rw [ite_eq_left hge]
          rw [show countLt a (b :: bubbleFuel fuel (c :: rest2)) =
              (if ScoreGe a b then 0 else 1) +
                countLt a (bubbleFuel fuel (c :: rest2)) from rfl]
          rw [ih (c :: rest2) h1]
          rfl
        | isFalse hlt =>
          rw [ite_eq_right hlt]
          rw [show countLt a (c :: bubbleFuel fuel (b :: rest2)) =
              (if ScoreGe a c then 0 else 1) +
                countLt a (bubbleFuel fuel (b :: rest2)) from rfl]
          rw [ih (b :: rest2) h2]
          rw [show countLt a (b :: rest2) =
              (if ScoreGe a b then 0 else 1) + countLt a rest2 from rfl]
          rw [show countLt a (b :: c :: rest2) =
              (if ScoreGe a b then 0 else 1) + countLt a (c :: rest2) from rfl]
          rw [show countLt a (c :: rest2) =
              (if ScoreGe a c then 0 else 1) + countLt a rest2 from rfl]
          exact Nat.add_left_comm _ _ _

theorem inv_bubble_le (fuel : Nat) (jobs : List Job) (h : jobs.length ≤ fuel) :
    invCount (bubbleFuel fuel jobs) ≤ invCount jobs := by
  induction fuel generalizing jobs with
  | zero =>
    cases jobs with
    | nil =>
      rw [bubbleFuel_zero]
      exact Nat.le_refl _
    | cons _ _ =>
      simp only [List.length_cons] at h ⊢
      omega
  | succ fuel ih =>
    cases jobs with
    | nil =>
      rw [bubbleFuel_nil]
      exact Nat.le_refl _
    | cons b rest =>
      cases rest with
      | nil =>
        rw [bubbleFuel_one]
        exact Nat.le_refl _
      | cons c rest2 =>
        have h1 : (c :: rest2).length ≤ fuel := by
          simp only [List.length_cons] at h ⊢
          omega
        have h2 : (b :: rest2).length ≤ fuel := by
          simp only [List.length_cons] at h ⊢
          omega
        rw [bubbleFuel_two]
        cases Nat.decLe (c.pk + b.rt) (b.pk + c.rt) with
        | isTrue hge =>
          rw [ite_eq_left hge]
          have hct := countLt_bubbleFuel b fuel (c :: rest2) h1
          have hle := ih (c :: rest2) h1
          unfold invCount
          rw [hct]
          omega
        | isFalse hlt =>
          rw [ite_eq_right hlt]
          have hge : ScoreGe c b := Nat.le_of_not_le hlt
          have hct := countLt_bubbleFuel c fuel (b :: rest2) h2
          have hle := ih (b :: rest2) h2
          have hcRest : countLt c (b :: rest2) = countLt c rest2 := by
            show (if ScoreGe c b then 0 else 1) + countLt c rest2 = countLt c rest2
            rw [ite_eq_left hge, Nat.zero_add]
          have hbCons : countLt b (c :: rest2) = 1 + countLt b rest2 := by
            show (if ScoreGe b c then 0 else 1) + countLt b rest2 = 1 + countLt b rest2
            rw [ite_eq_right hlt]
          have hInvB : invCount (b :: rest2) = countLt b rest2 + invCount rest2 := rfl
          have hInvC : invCount (c :: rest2) = countLt c rest2 + invCount rest2 := rfl
          have hLive : invCount (bubbleFuel fuel (b :: rest2)) ≤
              countLt b rest2 + invCount rest2 := by
            rw [← hInvB]; exact hle
          have hLeft : invCount (c :: bubbleFuel fuel (b :: rest2)) =
              countLt c rest2 + invCount (bubbleFuel fuel (b :: rest2)) := by
            show countLt c (bubbleFuel fuel (b :: rest2)) +
                invCount (bubbleFuel fuel (b :: rest2)) =
              countLt c rest2 + invCount (bubbleFuel fuel (b :: rest2))
            rw [hct, hcRest]
          have hRight : invCount (b :: c :: rest2) =
              1 + countLt b rest2 + (countLt c rest2 + invCount rest2) := by
            show countLt b (c :: rest2) + invCount (c :: rest2) =
              1 + countLt b rest2 + (countLt c rest2 + invCount rest2)
            rw [hbCons, hInvC]
          rw [hLeft, hRight]
          omega

theorem inv_bubble_lt (fuel : Nat) (jobs : List Job) (h : jobs.length ≤ fuel)
    (hnz : invCount jobs ≠ 0) :
    invCount (bubbleFuel fuel jobs) < invCount jobs := by
  induction fuel generalizing jobs with
  | zero =>
    cases jobs with
    | nil =>
      unfold invCount at hnz
      exact absurd rfl hnz
    | cons _ _ =>
      simp only [List.length_cons] at h ⊢
      omega
  | succ fuel ih =>
    cases jobs with
    | nil =>
      unfold invCount at hnz
      exact absurd rfl hnz
    | cons b rest =>
      cases rest with
      | nil =>
        unfold invCount countLt at hnz
        exact absurd rfl hnz
      | cons c rest2 =>
        have h1 : (c :: rest2).length ≤ fuel := by
          simp only [List.length_cons] at h ⊢
          omega
        have h2 : (b :: rest2).length ≤ fuel := by
          simp only [List.length_cons] at h ⊢
          omega
        rw [bubbleFuel_two]
        cases Nat.decLe (c.pk + b.rt) (b.pk + c.rt) with
        | isTrue hge =>
          rw [ite_eq_left hge]
          have htail : invCount (c :: rest2) ≠ 0 := by
            intro hz
            exact hnz (inv_zero_head b c rest2 hge hz)
          have hct := countLt_bubbleFuel b fuel (c :: rest2) h1
          have hlt := ih (c :: rest2) h1 htail
          unfold invCount
          rw [hct]
          omega
        | isFalse hlt =>
          rw [ite_eq_right hlt]
          have hge : ScoreGe c b := Nat.le_of_not_le hlt
          have hct := countLt_bubbleFuel c fuel (b :: rest2) h2
          have hle := inv_bubble_le fuel (b :: rest2) h2
          have hcRest : countLt c (b :: rest2) = countLt c rest2 := by
            show (if ScoreGe c b then 0 else 1) + countLt c rest2 = countLt c rest2
            rw [ite_eq_left hge, Nat.zero_add]
          have hbCons : countLt b (c :: rest2) = 1 + countLt b rest2 := by
            show (if ScoreGe b c then 0 else 1) + countLt b rest2 = 1 + countLt b rest2
            rw [ite_eq_right hlt]
          have hInvB : invCount (b :: rest2) = countLt b rest2 + invCount rest2 := rfl
          have hInvC : invCount (c :: rest2) = countLt c rest2 + invCount rest2 := rfl
          have hLive : invCount (bubbleFuel fuel (b :: rest2)) ≤
              countLt b rest2 + invCount rest2 := by
            rw [← hInvB]; exact hle
          have hLeft : invCount (c :: bubbleFuel fuel (b :: rest2)) =
              countLt c rest2 + invCount (bubbleFuel fuel (b :: rest2)) := by
            show countLt c (bubbleFuel fuel (b :: rest2)) +
                invCount (bubbleFuel fuel (b :: rest2)) =
              countLt c rest2 + invCount (bubbleFuel fuel (b :: rest2))
            rw [hct, hcRest]
          have hRight : invCount (b :: c :: rest2) =
              1 + countLt b rest2 + (countLt c rest2 + invCount rest2) := by
            show countLt b (c :: rest2) + invCount (c :: rest2) =
              1 + countLt b rest2 + (countLt c rest2 + invCount rest2)
            rw [hbCons, hInvC]
          rw [hLeft, hRight]
          omega

theorem bubbleOnce_perm_fuel (fuel : Nat) (jobs : List Job) (h : jobs.length ≤ fuel) :
    List.Perm (bubbleFuel fuel jobs) jobs := by
  induction fuel generalizing jobs with
  | zero =>
    cases jobs with
    | nil =>
      rw [bubbleFuel_zero]
    | cons _ _ =>
      simp only [List.length_cons] at h ⊢
      omega
  | succ fuel ih =>
    cases jobs with
    | nil =>
      rw [bubbleFuel_nil]
    | cons a rest =>
      cases rest with
      | nil =>
        rw [bubbleFuel_one]
      | cons b rest2 =>
        have h1 : (b :: rest2).length ≤ fuel := by
          simp only [List.length_cons] at h ⊢
          omega
        have h2 : (a :: rest2).length ≤ fuel := by
          simp only [List.length_cons] at h ⊢
          omega
        rw [bubbleFuel_two]
        cases Nat.decLe (b.pk + a.rt) (a.pk + b.rt) with
        | isTrue hge =>
          rw [ite_eq_left hge]
          exact List.Perm.cons a (ih (b :: rest2) h1)
        | isFalse hlt =>
          rw [ite_eq_right hlt]
          exact List.Perm.trans (List.Perm.cons b (ih (a :: rest2) h2))
            (List.Perm.swap a b rest2)

theorem bubbleOnce_perm (jobs : List Job) : List.Perm (bubbleOnce jobs) jobs :=
  bubbleOnce_perm_fuel jobs.length jobs (Nat.le_refl _)

theorem bubble_peak_le_fuel (w fuel : Nat) (jobs : List Job) (h : jobs.length ≤ fuel) :
    seqPeak w (bubbleFuel fuel jobs) ≤ seqPeak w jobs := by
  induction fuel generalizing w jobs with
  | zero =>
    cases jobs with
    | nil =>
      rw [bubbleFuel_zero]
      exact Nat.le_refl _
    | cons _ _ =>
      simp only [List.length_cons] at h ⊢
      omega
  | succ fuel ih =>
    cases jobs with
    | nil =>
      rw [bubbleFuel_nil]
      exact Nat.le_refl _
    | cons a rest =>
      cases rest with
      | nil =>
        rw [bubbleFuel_one]
        exact Nat.le_refl _
      | cons b rest2 =>
        have h1 : (b :: rest2).length ≤ fuel := by
          simp only [List.length_cons] at h ⊢
          omega
        have h2 : (a :: rest2).length ≤ fuel := by
          simp only [List.length_cons] at h ⊢
          omega
        rw [bubbleFuel_two]
        cases Nat.decLe (b.pk + a.rt) (a.pk + b.rt) with
        | isTrue hge =>
          rw [ite_eq_left hge]
          exact seqPeak_cons_le w a _ _ (ih (w + a.rt) (b :: rest2) h1)
        | isFalse hlt =>
          rw [ite_eq_right hlt]
          have hge : ScoreGe b a := Nat.le_of_not_le hlt
          exact Nat.le_trans
            (seqPeak_cons_le w b _ _ (ih (w + b.rt) (a :: rest2) h2))
            (seqPeak_prefer w b a rest2 hge)

theorem bubble_peak_le (w : Nat) (jobs : List Job) :
    seqPeak w (bubbleOnce jobs) ≤ seqPeak w jobs :=
  bubble_peak_le_fuel w jobs.length jobs (Nat.le_refl _)

theorem bubble_inv_le (jobs : List Job) :
    invCount (bubbleOnce jobs) ≤ invCount jobs :=
  inv_bubble_le jobs.length jobs (Nat.le_refl _)

theorem bubble_inv_lt (jobs : List Job) (hnz : invCount jobs ≠ 0) :
    invCount (bubbleOnce jobs) < invCount jobs :=
  inv_bubble_lt jobs.length jobs (Nat.le_refl _) hnz

def sortFuel : Nat → List Job → List Job
  | 0, jobs => jobs
  | n + 1, jobs => sortFuel n (bubbleOnce jobs)

def orderChildren (jobs : List Job) : List Job :=
  sortFuel (invCount jobs) jobs

theorem sortFuel_peak (fuel w : Nat) (jobs : List Job) :
    seqPeak w (sortFuel fuel jobs) ≤ seqPeak w jobs := by
  induction fuel generalizing jobs with
  | zero =>
    unfold sortFuel
    exact Nat.le_refl _
  | succ fuel ih =>
    unfold sortFuel
    exact Nat.le_trans (ih (bubbleOnce jobs)) (bubble_peak_le w jobs)

theorem sortFuel_perm (fuel : Nat) (jobs : List Job) :
    List.Perm (sortFuel fuel jobs) jobs := by
  induction fuel generalizing jobs with
  | zero =>
    unfold sortFuel
    exact List.Perm.refl jobs
  | succ fuel ih =>
    unfold sortFuel
    exact List.Perm.trans (ih (bubbleOnce jobs)) (bubbleOnce_perm jobs)

theorem sortFuel_sorted (fuel : Nat) (jobs : List Job) (h : invCount jobs ≤ fuel) :
    invCount (sortFuel fuel jobs) = 0 := by
  induction fuel generalizing jobs with
  | zero =>
    unfold sortFuel
    exact Nat.eq_zero_of_le_zero h
  | succ fuel ih =>
    unfold sortFuel
    cases Nat.decEq (invCount jobs) 0 with
    | isTrue hz =>
      have hb : invCount (bubbleOnce jobs) = 0 := by
        have hle := bubble_inv_le jobs
        omega
      exact ih (bubbleOnce jobs) (by omega)
    | isFalse hnz =>
      have hlt := bubble_inv_lt jobs hnz
      exact ih (bubbleOnce jobs) (by omega)

/-- Legacy name: descending `P − R` is a sorted permutation whose peak is no
larger than the input list’s. No comparison with every permutation is asserted. -/
theorem orderChildren_optimal (w : Nat) (jobs : List Job) :
    seqPeak w (orderChildren jobs) ≤ seqPeak w jobs ∧
      invCount (orderChildren jobs) = 0 ∧
      List.Perm (orderChildren jobs) jobs := by
  refine ⟨sortFuel_peak (invCount jobs) w jobs,
    sortFuel_sorted (invCount jobs) jobs (Nat.le_refl _),
    sortFuel_perm (invCount jobs) jobs⟩

theorem order_is_desc (jobs : List Job) (a : Job) (js : List Job)
    (h : orderChildren jobs = a :: js) : ∀ j ∈ js, ScoreGe a j := by
  have hs := (orderChildren_optimal 0 jobs).2.1
  rw [h] at hs
  exact sorted_desc a js hs

def heavy : Job := ⟨10, 1⟩
def light : Job := ⟨6, 5⟩

theorem exchange_witness :
    seqPeak 2 [heavy, light] = 12 ∧ seqPeak 2 [light, heavy] = 17 ∧
      seqPeak 2 [heavy, light] < seqPeak 2 [light, heavy] ∧
      invCount [heavy, light] = 0 ∧ invCount [light, heavy] = 1 := by
  decide

def jobH : Job := ⟨10, 1⟩
def jobM : Job := ⟨7, 3⟩
def jobL : Job := ⟨4, 4⟩

theorem three_job_sorted_peak :
    seqPeak 0 [jobH, jobM, jobL] = 10 ∧
      seqPeak 0 [jobH, jobL, jobM] = 12 ∧
      seqPeak 0 [jobM, jobH, jobL] = 13 ∧
      seqPeak 0 [jobM, jobL, jobH] = 17 ∧
      seqPeak 0 [jobL, jobH, jobM] = 14 ∧
      seqPeak 0 [jobL, jobM, jobH] = 17 := by
  decide

theorem three_job_optimal :
    seqPeak 0 (orderChildren [jobL, jobM, jobH]) = 10 ∧
      invCount (orderChildren [jobH, jobM, jobL]) = 0 := by
  decide

/-! ## Rose trees, ancestor paths, and balanced separation -/

inductive Tree where
  | leaf (w r : Nat)
  | node (w r : Nat) (cs : List Tree)

def rootW : Tree → Nat
  | .leaf _ r => r
  | .node _ r _ => r

def nodeW : Tree → Nat
  | .leaf w _ => w
  | .node w _ _ => w

mutual
def peak : Tree → Nat
  | .leaf w _ => w
  | .node w _ cs => seqPeak w (jobsOf cs)

def jobsOf : List Tree → List Job
  | [] => []
  | t :: ts => ⟨peak t, rootW t⟩ :: jobsOf ts
end

mutual
def sumW : Tree → Nat
  | .leaf w _ => w
  | .node w _ cs => w + sumWList cs

def sumWList : List Tree → Nat
  | [] => 0
  | t :: ts => sumW t + sumWList ts
end

mutual
def maxPath : Tree → Nat
  | .leaf w _ => w
  | .node w _ cs => w + maxPathList cs

def maxPathList : List Tree → Nat
  | [] => 0
  | t :: ts => max (maxPath t) (maxPathList ts)
end

mutual
def pathSpec (anc : Nat) : Tree → Nat
  | .leaf w _ => anc + w
  | .node w _ cs => pathSpecList (anc + w) cs

def pathSpecList (anc : Nat) : List Tree → Nat
  | [] => anc
  | t :: ts => max (pathSpec anc t) (pathSpecList anc ts)
end

mutual
def treeSize : Tree → Nat
  | .leaf _ _ => 1
  | .node _ _ cs => 1 + treeSizeList cs

def treeSizeList : List Tree → Nat
  | [] => 0
  | t :: ts => treeSize t + treeSizeList ts
end

mutual
def PortsZero : Tree → Prop
  | .leaf _ r => r = 0
  | .node _ r cs => r = 0 ∧ PortsZeroList cs

def PortsZeroList : List Tree → Prop
  | [] => True
  | t :: ts => PortsZero t ∧ PortsZeroList ts
end

mutual
def Wf : Tree → Prop
  | .leaf w r => r ≤ w
  | .node w r cs => r ≤ w ∧ WfList cs

def WfList : List Tree → Prop
  | [] => True
  | t :: ts => Wf t ∧ WfList ts
end

theorem treeSize_pos (t : Tree) : 1 ≤ treeSize t := by
  cases t with
  | leaf _ _ =>
    unfold treeSize
    exact Nat.le_refl _
  | node _ _ _ =>
    unfold treeSize
    exact Nat.le_add_right 1 _

theorem treeSizeList_mem (t : Tree) (ts : List Tree) (hm : t ∈ ts) :
    treeSize t ≤ treeSizeList ts := by
  induction ts with
  | nil => nomatch hm
  | cons u us ih =>
    cases hm with
    | head =>
      unfold treeSizeList
      exact Nat.le_add_right _ _
    | tail _ hm =>
      unfold treeSizeList
      exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)

theorem treeSize_lt_node (w r : Nat) (cs : List Tree) (t : Tree) (hm : t ∈ cs) :
    treeSize t < treeSize (.node w r cs) := by
  have hle := treeSizeList_mem t cs hm
  have hnode : treeSize (.node w r cs) = treeSizeList cs + 1 := by
    unfold treeSize
    exact Nat.add_comm 1 (treeSizeList cs)
  rw [hnode]
  exact Nat.lt_add_one_of_le hle

theorem ports_mem (t : Tree) (ts : List Tree) (hm : t ∈ ts) (h : PortsZeroList ts) :
    PortsZero t := by
  induction ts with
  | nil => nomatch hm
  | cons u us ih =>
    cases hm with
    | head =>
      unfold PortsZeroList at h
      exact h.1
    | tail _ hm =>
      unfold PortsZeroList at h
      exact ih hm h.2

theorem wf_mem (t : Tree) (ts : List Tree) (hm : t ∈ ts) (h : WfList ts) : Wf t := by
  induction ts with
  | nil => nomatch hm
  | cons u us ih =>
    cases hm with
    | head =>
      unfold WfList at h
      exact h.1
    | tail _ hm =>
      unfold WfList at h
      exact ih hm h.2

theorem jobs_rt_zero (ts : List Tree) (h : PortsZeroList ts) :
    ∀ j ∈ jobsOf ts, j.rt = 0 := by
  induction ts with
  | nil =>
    intro j hj
    nomatch hj
  | cons t ts ih =>
    intro j hj
    cases hj with
    | head =>
      cases t with
      | leaf _ r =>
        unfold PortsZeroList PortsZero at h
        simpa [jobsOf, rootW] using h.1
      | node _ r _ =>
        unfold PortsZeroList PortsZero at h
        simpa [jobsOf, rootW] using h.1.1
    | tail _ hj =>
      unfold PortsZeroList at h
      exact ih h.2 _ hj

theorem jobs_max_eq (ts : List Tree) (h : PortsZeroList ts)
    (ih : ∀ t ∈ ts, peak t = maxPath t) : maxPk (jobsOf ts) = maxPathList ts := by
  induction ts with
  | nil => rfl
  | cons t ts ihT =>
    unfold PortsZeroList at h
    unfold jobsOf maxPk maxPathList
    rw [ih t (List.Mem.head _), ihT h.2 (fun u hu => ih u (List.Mem.tail _ hu))]

theorem peak_eq_maxPath_fuel (n : Nat) (t : Tree) (hn : treeSize t ≤ n) (h : PortsZero t) :
    peak t = maxPath t := by
  induction n generalizing t with
  | zero =>
    have hpos := treeSize_pos t
    omega
  | succ n ih =>
    cases t with
    | leaf _ _ => rfl
    | node w _r cs =>
      unfold peak maxPath
      have hr : _r = 0 ∧ PortsZeroList cs := by simpa [PortsZero] using h
      rw [seqPeak_zero_ports w (jobsOf cs) (jobs_rt_zero cs hr.2)]
      have ihc : ∀ u ∈ cs, peak u = maxPath u := by
        intro u hu
        have hsz : treeSize u ≤ n := by
          have hlt := treeSize_lt_node w _r cs u hu
          omega
        exact ih u hsz (ports_mem u cs hu hr.2)
      rw [jobs_max_eq cs hr.2 ihc]

theorem peak_eq_maxPath (t : Tree) (h : PortsZero t) : peak t = maxPath t :=
  peak_eq_maxPath_fuel (treeSize t) t (Nat.le_refl _) h

theorem pathList_shift (anc : Nat) (ts : List Tree)
    (ih : ∀ t ∈ ts, ∀ a, pathSpec a t = a + maxPath t) :
    pathSpecList anc ts = anc + maxPathList ts := by
  induction ts generalizing anc with
  | nil =>
    unfold pathSpecList maxPathList
    rw [Nat.add_zero]
  | cons t ts ihT =>
    unfold pathSpecList maxPathList
    rw [ih t (List.Mem.head _) anc,
      ihT anc (fun u hu a => ih u (List.Mem.tail _ hu) a),
      Nat.add_max_add_left]

theorem pathSpec_shift_fuel (n anc : Nat) (t : Tree) (hn : treeSize t ≤ n) :
    pathSpec anc t = anc + maxPath t := by
  induction n generalizing anc t with
  | zero =>
    have hpos := treeSize_pos t
    omega
  | succ n ih =>
    cases t with
    | leaf w _ => rfl
    | node w r cs =>
      unfold pathSpec maxPath
      have ihc : ∀ u ∈ cs, ∀ a, pathSpec a u = a + maxPath u := by
        intro u hu a
        have hsz : treeSize u ≤ n := by
          have hlt := treeSize_lt_node w r cs u hu
          omega
        exact ih a u hsz
      rw [pathList_shift (anc + w) cs ihc, Nat.add_assoc]

theorem pathSpec_shift (anc : Nat) (t : Tree) : pathSpec anc t = anc + maxPath t :=
  pathSpec_shift_fuel (treeSize t) anc t (Nat.le_refl _)

/-- With every retained port zero, the streaming peak is the heaviest ancestor path. -/
theorem streaming_peak_eq_ancestor (t : Tree) (h : PortsZero t) :
    peak t = pathSpec 0 t := by
  rw [peak_eq_maxPath t h, pathSpec_shift 0 t, Nat.zero_add]

theorem peak_ge_weight (t : Tree) : nodeW t ≤ peak t := by
  cases t with
  | leaf _ _ =>
    unfold nodeW peak
    exact Nat.le_refl _
  | node _ _ _ =>
    unfold nodeW peak
    exact seqPeak_ge_base _ _

theorem root_le_peak (t : Tree) (h : Wf t) : rootW t ≤ peak t := by
  cases t with
  | leaf w r =>
    have hr : r ≤ w := by simpa [Wf] using h
    simpa [rootW, nodeW, peak] using hr
  | node w r cs =>
    have hr : r ≤ w := by
      unfold Wf at h
      exact h.1
    exact Nat.le_trans (by simpa [rootW, nodeW] using hr) (peak_ge_weight (.node w r cs))

theorem jobs_rt_le_pk (ts : List Tree) (h : WfList ts) :
    ∀ j ∈ jobsOf ts, j.rt ≤ j.pk := by
  induction ts with
  | nil =>
    intro j hj
    nomatch hj
  | cons t ts ih =>
    intro j hj
    cases hj with
    | head =>
      simpa [jobsOf] using root_le_peak t (by
        unfold WfList at h
        exact h.1)
    | tail _ hj =>
      unfold WfList at h
      exact ih h.2 _ hj

theorem jobs_sum_le (ts : List Tree) (ih : ∀ t ∈ ts, peak t ≤ sumW t) :
    sumPk (jobsOf ts) ≤ sumWList ts := by
  induction ts with
  | nil =>
    unfold sumPk jobsOf sumWList
    exact Nat.le_refl _
  | cons t ts ihT =>
    unfold jobsOf sumPk sumWList
    exact Nat.add_le_add (ih t (List.Mem.head _))
      (ihT (fun u hu => ih u (List.Mem.tail _ hu)))

theorem peak_le_sumW_fuel (n : Nat) (t : Tree) (hn : treeSize t ≤ n) (h : Wf t) :
    peak t ≤ sumW t := by
  induction n generalizing t with
  | zero =>
    have hpos := treeSize_pos t
    omega
  | succ n ih =>
    cases t with
    | leaf _ _ =>
      unfold peak sumW
      exact Nat.le_refl _
    | node w _r cs =>
      unfold peak sumW
      have hcs : WfList cs := by
        unfold Wf at h
        exact h.2
      have ihc : ∀ u ∈ cs, peak u ≤ sumW u := by
        intro u hu
        have hsz : treeSize u ≤ n := by
          have hlt := treeSize_lt_node w _r cs u hu
          omega
        exact ih u hsz (wf_mem u cs hu hcs)
      exact Nat.le_trans
        (seqPeak_le_sumPk w (jobsOf cs) (jobs_rt_le_pk cs hcs))
        (Nat.add_le_add_left (jobs_sum_le cs ihc) w)

theorem peak_le_sumW (t : Tree) (h : Wf t) : peak t ≤ sumW t :=
  peak_le_sumW_fuel (treeSize t) t (Nat.le_refl _) h

theorem node_child_order (w r : Nat) (cs : List Tree) :
    seqPeak w (orderChildren (jobsOf cs)) ≤ peak (.node w r cs) := by
  unfold peak
  exact (orderChildren_optimal w (jobsOf cs)).1

def bal : Nat → Tree
  | 0 => .leaf 1 0
  | d + 1 => .node 1 0 [bal d, bal d]

theorem bal_root (d : Nat) : rootW (bal d) = 0 := by
  cases d <;> rfl

theorem bal_ports (d : Nat) : PortsZero (bal d) := by
  induction d with
  | zero =>
    unfold bal PortsZero
    rfl
  | succ d ih =>
    unfold bal PortsZero PortsZeroList
    exact ⟨rfl, ih, ih, trivial⟩

theorem bal_wf (d : Nat) : Wf (bal d) := by
  induction d with
  | zero =>
    unfold bal Wf
    decide
  | succ d ih =>
    unfold bal Wf WfList
    exact ⟨by decide, ih, ih, trivial⟩

theorem jobsOf_two (t1 t2 : Tree) :
    jobsOf [t1, t2] = [⟨peak t1, rootW t1⟩, ⟨peak t2, rootW t2⟩] := by
  simp [jobsOf]

theorem seqPeak_pair_zero (w p : Nat) :
    seqPeak w [⟨p, 0⟩, ⟨p, 0⟩] = w + p := by
  rw [seqPeak_cons, seqPeak_cons, seqPeak_nil, Nat.add_zero, Nat.add_zero]
  have hinner : max (w + p) w = w + p := Nat.max_eq_left (Nat.le_add_right w p)
  rw [hinner, Nat.max_eq_left (Nat.le_refl (w + p))]

theorem bal_peak (d : Nat) : peak (bal d) = d + 1 := by
  induction d with
  | zero =>
    unfold bal peak
    rfl
  | succ d ih =>
    unfold bal peak
    rw [jobsOf_two, ih, bal_root d, Nat.add_comm (d + 1) 1]
    exact seqPeak_pair_zero 1 (d + 1)

theorem bal_sumW (d : Nat) : sumW (bal d) = 2 ^ (d + 1) - 1 := by
  induction d with
  | zero =>
    unfold bal sumW
    decide
  | succ d ih =>
    have hp : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow (d + 1) 2 (by decide)
    have htwo : 2 * 2 ^ (d + 1) = 2 ^ (d + 2) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    unfold bal sumW
    simp only [sumWList, ih, Nat.add_zero]
    have hsum : 1 + ((2 ^ (d + 1) - 1) + (2 ^ (d + 1) - 1)) =
        2 ^ (d + 1) + 2 ^ (d + 1) - 1 := by
      have h1 : 1 + (2 ^ (d + 1) - 1) = 2 ^ (d + 1) := Nat.add_sub_of_le hp
      calc
        1 + ((2 ^ (d + 1) - 1) + (2 ^ (d + 1) - 1))
          = (1 + (2 ^ (d + 1) - 1)) + (2 ^ (d + 1) - 1) := by rw [← Nat.add_assoc]
        _ = 2 ^ (d + 1) + (2 ^ (d + 1) - 1) := by rw [h1]
        _ = 2 ^ (d + 1) + 2 ^ (d + 1) - 1 := by rw [← Nat.add_sub_assoc hp]
    rw [hsum, ← Nat.two_mul, htwo]

theorem bal_maxPath (d : Nat) : maxPath (bal d) = d + 1 := by
  rw [← peak_eq_maxPath (bal d) (bal_ports d), bal_peak]

theorem two_pow_ge_add (d : Nat) : d + 2 ≤ 2 ^ (d + 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hmul : 2 * (d + 2) ≤ 2 * 2 ^ (d + 1) := Nat.mul_le_mul_left 2 ih
    have hpow : 2 * 2 ^ (d + 1) = 2 ^ (d + 2) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    have hlin : d + 3 ≤ 2 * (d + 2) := by omega
    exact Nat.le_trans hlin (Nat.le_trans hmul (Nat.le_of_eq hpow))

theorem two_pow_gt (d : Nat) (hd : 1 ≤ d) : d + 2 < 2 ^ (d + 1) := by
  cases d with
  | zero => omega
  | succ d =>
    cases d with
    | zero => decide
    | succ d =>
      have hle : (d + 1) + 2 ≤ 2 ^ ((d + 1) + 1) := two_pow_ge_add (d + 1)
      have hmul : 2 * ((d + 1) + 2) ≤ 2 * 2 ^ ((d + 1) + 1) :=
        Nat.mul_le_mul_left 2 hle
      have hpow : 2 * 2 ^ (d + 2) = 2 ^ (d + 3) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
      have hlin : d + 4 < 2 * (d + 3) := by omega
      have hmul' : 2 * (d + 3) ≤ 2 ^ (d + 3) := by
        have hrewrite : 2 * ((d + 1) + 2) = 2 * (d + 3) := rfl
        have hpow' : 2 * 2 ^ ((d + 1) + 1) = 2 ^ (d + 3) := by
          rw [show (d + 1) + 1 = d + 2 by omega, hpow]
        exact Nat.le_trans (Nat.le_of_eq hrewrite) (Nat.le_trans hmul (Nat.le_of_eq hpow'))
      exact Nat.lt_of_lt_of_le hlin hmul'

theorem bal_strict (d : Nat) (hd : 1 ≤ d) : peak (bal d) < sumW (bal d) := by
  rw [bal_peak, bal_sumW]
  have hlt : d + 2 < 2 ^ (d + 1) := two_pow_gt d hd
  have hle : d + 2 ≤ 2 ^ (d + 1) - 1 := Nat.le_sub_one_of_lt hlt
  exact (Nat.succ_le_iff).mp hle

theorem bal_gap (d : Nat) :
    sumW (bal d) - peak (bal d) = 2 ^ (d + 1) - (d + 2) := by
  rw [bal_sumW, bal_peak, Nat.sub_sub]
  omega

theorem bal_exponential (d : Nat) : 2 ^ d ≤ sumW (bal d) := by
  rw [bal_sumW]
  have h : 2 ^ d + 1 ≤ 2 ^ (d + 1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add_left (Nat.one_le_pow d 2 (by decide)) _
  exact Nat.le_sub_of_add_le h

theorem bal_separation (d : Nat) (hd : 1 ≤ d) :
    peak (bal d) < sumW (bal d) ∧ 2 ^ d ≤ sumW (bal d) ∧
      sumW (bal d) - peak (bal d) = 2 ^ (d + 1) - (d + 2) :=
  ⟨bal_strict d hd, bal_exponential d, bal_gap d⟩

def chain543 : Tree := .node 5 0 [.node 4 0 [.leaf 3 0]]

theorem chain543_ports : PortsZero chain543 := by
  unfold chain543 PortsZero PortsZeroList
  exact ⟨rfl, ⟨⟨rfl, ⟨rfl, True.intro⟩⟩, True.intro⟩⟩

theorem chain543_wf : Wf chain543 := by
  unfold chain543 Wf WfList
  exact ⟨Nat.zero_le _, ⟨⟨Nat.zero_le _, ⟨Nat.zero_le _, True.intro⟩⟩, True.intro⟩⟩

theorem chain543_peak : peak chain543 = 12 := by decide

theorem chain543_sum : sumW chain543 = 12 := by decide

theorem chain543_ancestor : pathSpec 0 chain543 = 12 := by decide

theorem chain543_saturated : peak chain543 = sumW chain543 := by
  rw [chain543_peak, chain543_sum]

theorem chain543_two_front : 5 + 4 < peak chain543 := by
  rw [chain543_peak]
  decide

theorem chain543_path_agrees : peak chain543 = pathSpec 0 chain543 :=
  streaming_peak_eq_ancestor chain543 chain543_ports

theorem materialization_bound (t : Tree) (h : Wf t) : peak t ≤ sumW t :=
  peak_le_sumW t h

end MechACoercivityTreeStack
