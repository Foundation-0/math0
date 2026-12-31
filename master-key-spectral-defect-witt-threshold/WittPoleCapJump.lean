/-
  Binary Witt translation with an independent pole cap.

  Over `F₂[x,y]` give `x^i y^j` the weight `i + 2j`. For a nonzero `P` put
    v₀(P) = least weight,  v₁(P) = v₀(P(1+x, y+x)),
    T(P)  = largest weight,  D(P) = max (i + 4j)   (the `u`-pole order).
  The region of `(g,T,D)` admitting `v₀,v₁ ≥ g`, `T(P) ≤ T`, `D(P) ≤ D` is
    4g ≤ 3T,  2g ≤ D,  8g ≤ 4T + D.
  So the least `T` is `⌈4g/3⌉` with no pole cap and `⌈7g/5⌉` with `D = T + g`.

  Part 1 proves the integer side for every `g`. Part 2 derives the lower bound for every
  `g` from the two graph-restriction stripping steps, stated as hypotheses. Part 3 builds
  `F₂[x,y]` as bit-mask rows, computes the translation, and checks the following in the
  kernel. The three generators have the claimed weights. Explicit witnesses attain both
  thresholds for `1 ≤ g ≤ 50`. Exhaustive search finds no nonzero polynomial one step
  below either threshold for `g ≤ 6`.
-/
namespace WittPoleCapJump

/-! ## Part 1. The integer region -/

/-- The admissible region. -/
def Region (g T D : Nat) : Prop := 4 * g ≤ 3 * T ∧ 2 * g ≤ D ∧ 8 * g ≤ 4 * T + D

/-- Exponent profile of `G^a H^b X^c`: weights `(v, T, D) = (3a+2b+c, 4a+3b+2c, 8a+4b+2c)`. -/
theorem region_iff_exponents (g T D : Nat) :
    Region g T D ↔ ∃ a b c : Nat, 3 * a + 2 * b + c = g ∧
      4 * a + 3 * b + 2 * c ≤ T ∧ 8 * a + 4 * b + 2 * c ≤ D := by
  unfold Region
  constructor
  · intro h
    by_cases k : 2 * T < 3 * g
    · exact ⟨3 * g - 2 * T, 3 * T - 4 * g, 0, by omega⟩
    · exact ⟨0, g / 2, g % 2, by omega⟩
  · rintro ⟨a, b, c, h⟩
    omega

/-- Finite charts only: some pole order works iff `T ≥ ⌈4g/3⌉ = (4g+2)/3`. -/
theorem finite_threshold (g T : Nat) : (∃ D, Region g T D) ↔ (4 * g + 2) / 3 ≤ T := by
  unfold Region
  constructor
  · rintro ⟨D, h⟩; omega
  · intro h; exact ⟨4 * g, by omega⟩

/-- With the pole cap `D = T + g`: admissible iff `T ≥ ⌈7g/5⌉ = (7g+4)/5`. -/
theorem pole_threshold (g T : Nat) : Region g T (T + g) ↔ (7 * g + 4) / 5 ≤ T := by
  unfold Region
  omega

/-- Both thresholds are exact minima. -/
theorem finite_threshold_min (g : Nat) :
    (∃ D, Region g ((4 * g + 2) / 3) D) ∧ ∀ T, T < (4 * g + 2) / 3 → ¬ ∃ D, Region g T D := by
  refine ⟨(finite_threshold g _).mpr (Nat.le_refl _), fun T hT h => ?_⟩
  have := (finite_threshold g T).mp h
  omega

theorem pole_threshold_min (g : Nat) :
    Region g ((7 * g + 4) / 5) ((7 * g + 4) / 5 + g) ∧
      ∀ T, T < (7 * g + 4) / 5 → ¬ Region g T (T + g) := by
  refine ⟨(pole_threshold g _).mpr (Nat.le_refl _), fun T hT h => ?_⟩
  have := (pole_threshold g T).mp h
  omega

/-- **The jump.** The pole cap never helps, it costs at least `⌊g/15⌋`, and the two
thresholds agree exactly for `g ∈ {0,1,2,4,5,7,10}`. -/
theorem jump (g : Nat) :
    (4 * g + 2) / 3 ≤ (7 * g + 4) / 5 ∧
    g / 15 ≤ (7 * g + 4) / 5 - (4 * g + 2) / 3 ∧
    ((4 * g + 2) / 3 = (7 * g + 4) / 5 ↔
      g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 4 ∨ g = 5 ∨ g = 7 ∨ g = 10) := by
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro h
    have : g < 15 := by omega
    revert h
    revert this
    revert g
    decide +kernel
  · intro h; omega

/-- Explicit exponents attaining the pole threshold: `(GH)^q`, times `1, X, H, HX, H²`
according to `g mod 5`. -/
theorem realize_pole (g : Nat) :
    ∃ a b c : Nat, 3 * a + 2 * b + c = g ∧
      4 * a + 3 * b + 2 * c = (7 * g + 4) / 5 ∧
      8 * a + 4 * b + 2 * c ≤ (7 * g + 4) / 5 + g := by
  have : g % 5 = 0 ∨ g % 5 = 1 ∨ g % 5 = 2 ∨ g % 5 = 3 ∨ g % 5 = 4 := by omega
  rcases this with h | h | h | h | h
  · exact ⟨g / 5, g / 5, 0, by omega⟩
  · exact ⟨g / 5, g / 5, 1, by omega⟩
  · exact ⟨g / 5, g / 5 + 1, 0, by omega⟩
  · exact ⟨g / 5, g / 5 + 1, 1, by omega⟩
  · exact ⟨g / 5, g / 5 + 2, 0, by omega⟩

/-- Explicit exponents attaining the finite threshold: `G^q` times `1, X, H`. -/
theorem realize_finite (g : Nat) :
    ∃ a b c : Nat, 3 * a + 2 * b + c = g ∧ 4 * a + 3 * b + 2 * c = (4 * g + 2) / 3 := by
  have : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  rcases this with h | h | h
  · exact ⟨g / 3, 0, 0, by omega⟩
  · exact ⟨g / 3, 0, 1, by omega⟩
  · exact ⟨g / 3, 1, 0, by omega⟩

/-! ## Part 2. Lower bound from graph restriction -/

/-- The two stripping steps, for a predicate `Adm g t d` meaning "some nonzero `P` has
`v₀,v₁ ≥ g`, `T(P) ≤ t`, `D(P) ≤ d`".

* `hStrip`: restriction to `y = x² + x³` has degree `≤ D(P)` and two zeros of order `≥ g`.
  So `d < 2g` forces `H ∣ P`, and `P/H` is admissible at `(g−2, t−3, d−4)`.
* `gStrip`: restrictions to `y = 0` and `y = x + x²` have degree `≤ T(P)` and orders
  `(g, ⌈g/2⌉)` and `(⌈g/2⌉, g)`. So `2t < 3g` kills both, `G ∣ P`, and `P/G` is admissible
  at `(g−3, t−4, d−8)`. -/
structure GraphRestriction (Adm : Nat → Nat → Nat → Prop) : Prop where
  hStrip : ∀ g t d, Adm g t d → d < 2 * g →
    2 ≤ g ∧ 3 ≤ t ∧ 4 ≤ d ∧ Adm (g - 2) (t - 3) (d - 4)
  gStrip : ∀ g t d, Adm g t d → 2 * t < 3 * g →
    3 ≤ g ∧ 4 ≤ t ∧ 8 ≤ d ∧ Adm (g - 3) (t - 4) (d - 8)

/-- The hypotheses are consistent: the region itself satisfies both stripping steps, so
`lower` below cannot be improved from these hypotheses alone. -/
theorem region_satisfies_restriction : GraphRestriction Region where
  hStrip g t d h hd := by unfold Region at h; omega
  gStrip g t d h ht := by unfold Region at h ⊢; omega

theorem pole_lower {Adm : Nat → Nat → Nat → Prop} (R : GraphRestriction Adm) :
    ∀ g t d, Adm g t d → 2 * g ≤ d := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro t d h
    false_or_by_contra
    rename_i hlt
    obtain ⟨h2, h3, h4, h'⟩ := R.hStrip g t d h (by omega)
    have := ih (g - 2) (by omega) _ _ h'
    omega

/-- **Lower bound for every `g`.** Any admissible `(g,t,d)` lies in the region. -/
theorem lower {Adm : Nat → Nat → Nat → Prop} (R : GraphRestriction Adm) :
    ∀ g t d, Adm g t d → Region g t d := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro t d h
    unfold Region
    have hp := pole_lower R g t d h
    by_cases k : 2 * t < 3 * g
    · obtain ⟨h3, h4, h8, h'⟩ := R.gStrip g t d h k
      have := ih (g - 3) (by omega) _ _ h'
      unfold Region at this
      omega
    · omega

/-- The pole wall: with `D(P) ≤ T(P) + g`, `T ≥ ⌈7g/5⌉`. -/
theorem pole_wall {Adm : Nat → Nat → Nat → Prop} (R : GraphRestriction Adm)
    (g t : Nat) (h : Adm g t (t + g)) : (7 * g + 4) / 5 ≤ t :=
  (pole_threshold g t).mp (lower R g t (t + g) h)

theorem finite_wall {Adm : Nat → Nat → Nat → Prop} (R : GraphRestriction Adm)
    (g t d : Nat) (h : Adm g t d) : (4 * g + 2) / 3 ≤ t :=
  (finite_threshold g t).mp ⟨d, lower R g t d h⟩

/-! ## Part 3. `F₂[x,y]` in the kernel -/

/-- A polynomial over `F₂` in `x,y`: row `j` is the bit mask (in `x`) of the coefficient
of `y^j`. -/
abbrev Poly := List Nat

/-- Carry-less product of two `x`-masks (fuel bounds the bit length). -/
def xmulF : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => if a = 0 then 0 else
      (if a % 2 = 1 then b else 0) ^^^ xmulF n (a / 2) (b <<< 1)

def xmul (a b : Nat) : Nat := xmulF 96 a b

def padd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a ^^^ b) :: padd p q

def pscale (a : Nat) : Poly → Poly
  | [] => []
  | b :: q => xmul a b :: pscale a q

def pmul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

def ppow (p : Poly) : Nat → Poly
  | 0 => [1]
  | n + 1 => pmul p (ppow p n)

/-- `x ↦ 1 + x` on an `x`-mask (Horner). -/
def subst1F : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => if m = 0 then 0 else (m % 2) ^^^ xmul 3 (subst1F n (m / 2))

def subst1 (m : Nat) : Nat := subst1F 96 m

/-- `P(x,y) ↦ P(1+x, y+x)` (Horner in `y`; `y + x` is the row list `[x, 1] = [2, 1]`). -/
def translate : Poly → Poly
  | [] => []
  | m :: rest => padd [subst1 m] (pmul [2, 1] (translate rest))

/-- Set bit positions of a mask. -/
def bitsF : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, i, m => if m = 0 then [] else
      if m % 2 = 1 then i :: bitsF n (i + 1) (m / 2) else bitsF n (i + 1) (m / 2)

def bits (m : Nat) : List Nat := bitsF 96 0 m

/-- Monomials `(i, j)` of `P`. -/
def monosAux : Nat → Poly → List (Nat × Nat)
  | _, [] => []
  | j, m :: rest => (bits m).map (fun i => (i, j)) ++ monosAux (j + 1) rest

def monos (P : Poly) : List (Nat × Nat) := monosAux 0 P

def isNonzero (P : Poly) : Bool := P.any (· != 0)

/-- `v₀(P) ≥ g`: every monomial has weight `i + 2j ≥ g`. -/
def v0ge (g : Nat) (P : Poly) : Bool := (monos P).all fun (i, j) => g ≤ i + 2 * j

def v1ge (g : Nat) (P : Poly) : Bool := v0ge g (translate P)

/-- `T(P) ≤ t`. -/
def Tle (t : Nat) (P : Poly) : Bool := (monos P).all fun (i, j) => i + 2 * j ≤ t

/-- `D(P) ≤ d`. -/
def Dle (d : Nat) (P : Poly) : Bool := (monos P).all fun (i, j) => i + 4 * j ≤ d

/-- Exact weights `(v₀, v₁, T, D)` as a decision. -/
def weightsAre (P : Poly) (v w t d : Nat) : Bool :=
  isNonzero P && v0ge v P && !v0ge (v + 1) P && v1ge w P && !v1ge (w + 1) P &&
    Tle t P && !Tle (t - 1) P && Dle d P && !Dle (d - 1) P

/-- `G = y(y + x + x²)`, `H = y + x² + x³`, `X = x(x+1)`. -/
def G : Poly := [0, 6, 1]
def H : Poly := [12, 1]
def X : Poly := [6]

/-- The generators have weights `(3,3,4,8)`, `(2,2,3,4)`, `(1,1,2,2)`. -/
theorem generator_weights :
    weightsAre G 3 3 4 8 = true ∧ weightsAre H 2 2 3 4 = true ∧ weightsAre X 1 1 2 2 = true := by
  decide +kernel

def poleWitness (g : Nat) : Poly :=
  pmul (ppow (pmul G H) (g / 5)) ([[1], X, H, pmul H X, pmul H H].getD (g % 5) [1])

def finiteWitness (g : Nat) : Poly :=
  pmul (ppow G (g / 3)) ([[1], X, H].getD (g % 3) [1])

def poleOK (g : Nat) : Bool :=
  let P := poleWitness g
  isNonzero P && v0ge g P && v1ge g P && Tle ((7 * g + 4) / 5) P &&
    Dle ((7 * g + 4) / 5 + g) P

def finiteOK (g : Nat) : Bool :=
  let P := finiteWitness g
  isNonzero P && v0ge g P && v1ge g P && Tle ((4 * g + 2) / 3) P

/-- **Checked witnesses.** For `1 ≤ g ≤ 50` the explicit polynomials attain both thresholds. -/
theorem witnesses_through_50 :
    (List.range 51).all (fun g => poleOK g && finiteOK g) = true := by
  decide +kernel

/-! ### Exhaustive non-existence below the threshold, small `g` -/

/-- Monomials of weight `≥ g`, weight `≤ t`, pole order `≤ d`. -/
def box (g t d : Nat) : List (Nat × Nat) :=
  ((List.range (t + 1)).flatMap fun i => (List.range (t / 2 + 1)).map fun j => (i, j)).filter
    fun (i, j) => g ≤ i + 2 * j && i + 2 * j ≤ t && i + 4 * j ≤ d

/-- Add the monomial `x^i y^j`. -/
def addMono : Poly → Nat × Nat → Poly
  | P, (i, j) => padd P ((List.replicate j 0) ++ [1 <<< i])

/-- The polynomial whose monomials are the entries of `B` selected by the bits of `mask`. -/
def ofMask (B : List (Nat × Nat)) (mask : Nat) : Poly :=
  ((B.zip (List.range B.length)).filter (fun (_, k) => (mask >>> k) % 2 = 1)).foldl
    (fun P (m, _) => addMono P m) []

/-- Every nonzero polynomial supported in `box g t d` has `v₁ < g`. (Its `v₀ ≥ g`, `T ≤ t`
and `D ≤ d` hold by construction of the box.) -/
def noneBelow (g t d : Nat) : Bool :=
  let B := box g t d
  (List.range (2 ^ B.length)).all fun mask => mask == 0 || !v1ge g (ofMask B mask)

/-- **Checked lower bounds for `1 ≤ g ≤ 6`.** One step below `⌈7g/5⌉` with `D = T + g`, and
one step below `⌈4g/3⌉` with no pole cap (then `D ≤ 2T` automatically), no nonzero
polynomial exists. -/
theorem none_below_threshold :
    (List.range 7).all (fun g => g == 0 ||
      (noneBelow g ((7 * g + 4) / 5 - 1) ((7 * g + 4) / 5 - 1 + g) &&
       noneBelow g ((4 * g + 2) / 3 - 1) (2 * ((4 * g + 2) / 3 - 1)))) = true := by
  decide +kernel

end WittPoleCapJump
