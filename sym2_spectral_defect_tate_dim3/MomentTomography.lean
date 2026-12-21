/-
Exact moments of the normalised symmetric-square trace `x = b_p/p`, and what a
second-moment bound cannot see of them.

Model laws are encoded by their representation-theoretic moments: the `r`-th
moment of a character is the dimension of the invariants in the `r`-th tensor
power, which is a count of walks along the Clebsch–Gordan graph.

* `SU(2)` (no complex multiplication): `Sym²` is the spin-one representation;
  invariants of `(Sym²)^{⊗r}` are walks on `{0, 1, 2, …}` that from level `j ≥ 1`
  step to `j - 1, j, j + 1` and from `0` only to `1`. These are the Riordan
  numbers `1, 0, 1, 1, 3, 6, 15`.
* The torus (split half of complex multiplication): `x = 1 + z² + z⁻²`, walks
  on `ℤ` with steps `-1, 0, 1`; central trinomial numbers `1, 1, 3, 7, 19, 51, 141`.
* The normaliser of the torus (complex multiplication over `ℚ`): half the torus
  plus half the atom `x = -1`, so `2m_r = trinomial(r) + (-1)^r`, giving
  `1, 0, 2, 3, 10, 25, 71`.

Equidistribution of Frobenius is not formalised here; these are moments of the
model laws.
-/

namespace MomentTomography

/-- Walks of length `n` from spin `j` back to `0` under `⊗ Sym²`. -/
def stWalk : Nat → Nat → Nat
  | 0, j => if j = 0 then 1 else 0
  | n + 1, 0 => stWalk n 1
  | n + 1, j + 1 => stWalk n j + stWalk n (j + 1) + stWalk n (j + 2)

/-- Walks under `⊗ V` (standard representation): steps `±1` on `{0, 1, …}`. -/
def dyck : Nat → Nat → Nat
  | 0, j => if j = 0 then 1 else 0
  | n + 1, 0 => dyck n 1
  | n + 1, j + 1 => dyck n j + dyck n (j + 2)

/-- Torus walks for `x = 1 + z² + z⁻²`. -/
def triWalk : Nat → Int → Nat
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => triWalk n (j - 1) + triWalk n j + triWalk n (j + 1)

/-- Torus walks for `Y = z + z⁻¹`. -/
def binWalk : Nat → Int → Nat
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => binWalk n (j - 1) + binWalk n (j + 1)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def catalan (j : Nat) : Nat := choose (2 * j) j / (j + 1)

/-- Non-CM moments `m_r = E[x^r]`. -/
def mNonCM (r : Nat) : Nat := stWalk r 0
/-- Moments of the torus component. -/
def mTorus (r : Nat) : Nat := triWalk r 0
/-- Twice the CM moments: `2m_r = m_r(torus) + (-1)^r`. -/
def twoMCM (r : Nat) : Int := (mTorus r : Int) + (if r % 2 = 0 then 1 else -1)

/-- `E[(Y² - 1)^r] = Σ_i (-1)^{r-i} C(r, i) E[Y^{2i}]`. -/
def binomialRoute (mY : Nat → Nat) (r : Nat) : Int :=
  ((List.range (r + 1)).map fun i =>
    (if (r - i) % 2 = 0 then 1 else -1) * (choose r i : Int) * (mY i : Int)).foldr (· + ·) 0

/-- Semicircle: `E[Y^{2j}]` is the Catalan number (walk count = formula). -/
theorem semicircle_moments :
    (List.range 7).map (fun j => dyck (2 * j) 0) = (List.range 7).map catalan ∧
    (List.range 7).map catalan = [1, 1, 2, 5, 14, 42, 132] := by
  decide

/-- Uniform circle: `E[Y^{2j}] = C(2j, j)`. -/
theorem circle_moments :
    (List.range 7).map (fun j => binWalk (2 * j) 0) = (List.range 7).map (fun j => choose (2 * j) j) := by
  decide

/-- Non-CM moments of `x`: the Riordan numbers `1, 0, 1, 1, 3, 6, 15`, and the same
values from `x = Y² - 1` and the Catalan moments of `Y`. -/
theorem nonCM_moments :
    (List.range 7).map mNonCM = [1, 0, 1, 1, 3, 6, 15] ∧
    (List.range 7).map (binomialRoute catalan) = [1, 0, 1, 1, 3, 6, 15] := by
  decide

/-- Torus moments of `x`: `1, 1, 3, 7, 19, 51, 141`, also from `x = Y² - 1`. -/
theorem torus_moments :
    (List.range 7).map mTorus = [1, 1, 3, 7, 19, 51, 141] ∧
    (List.range 7).map (binomialRoute (fun j => choose (2 * j) j)) = [1, 1, 3, 7, 19, 51, 141] := by
  decide

/-- CM moments: `2m_r = 2, 0, 4, 6, 20, 50, 142`, i.e. `m = 1, 0, 2, 3, 10, 25, 71`. -/
theorem CM_moments :
    (List.range 7).map twoMCM = [2, 0, 4, 6, 20, 50, 142] := by
  decide

/-- The CM values `(m₃, m₄) = (2, 7)` are wrong: `m₃ = 3`, `m₄ = 10`. -/
theorem CM_claim_refuted : twoMCM 3 = 2 * 3 ∧ twoMCM 4 = 2 * 10 ∧
    twoMCM 3 ≠ 2 * 2 ∧ twoMCM 4 ≠ 2 * 7 := by
  decide

/-- Second moments separate (`1` vs `2`), but so do third and fourth. -/
theorem moment_separation :
    2 * (mNonCM 2 : Int) + 2 = twoMCM 2 ∧ 2 * (mNonCM 3 : Int) + 4 = twoMCM 3 ∧
    2 * (mNonCM 4 : Int) + 14 = twoMCM 4 := by
  decide

/-! ### Exact moment-cone slices on the asymmetric box `[-1, 3]` -/

/-- Weighted sum `Σ w·x^r` of a finite law `[(w, x)]` with integer data; the true
moment is this divided by `(Σw)·den^r`. -/
def imom (l : List (Int × Int)) (r : Nat) : Int :=
  (l.map fun p => p.1 * p.2 ^ r).foldr (· + ·) 0

/-- `(δ₋₁ + δ₁)/2`: moments `(1, 0, 1, 0)`. -/
def lawSym : List (Int × Int) := [(1, -1), (1, 1)]
/-- `(9δ_{-1/3} + δ₃)/10`, atoms over `3`: moments `(1, 0, 1, 8/3)`. -/
def lawMax01 : List (Int × Int) := [(9, -1), (1, 9)]
/-- `(2δ₋₁ + δ₂)/3`: moments `(1, 0, 2, 2)`. -/
def lawMin02 : List (Int × Int) := [(2, -1), (1, 2)]
/-- `(9δ_{-2/3} + 2δ₃)/11`, atoms over `3`: moments `(1, 0, 2, 14/3)`. -/
def lawMax02 : List (Int × Int) := [(9, -2), (2, 9)]

/-- On the slice `(m₁, m₂) = (0, 1)` the third moment takes the values `0` (symmetric
law), `1` (non-CM Sato–Tate) and `8/3`; on `(0, 2)` it takes `2`, `3` (CM) and
`14/3`. All laws are supported in `[-1, 3]`. -/
theorem second_moment_blind :
    (imom lawSym 0, imom lawSym 1, imom lawSym 2, imom lawSym 3) = (2, 0, 2, 0) ∧
    (imom lawMax01 0, imom lawMax01 1, imom lawMax01 2, imom lawMax01 3) =
      (10, 0, 10 * 9, 10 * 27 * 8 / 3) ∧
    (mNonCM 1, mNonCM 2, mNonCM 3) = (0, 1, 1) ∧
    (imom lawMin02 0, imom lawMin02 1, imom lawMin02 2, imom lawMin02 3) = (3, 0, 6, 6) ∧
    (imom lawMax02 0, imom lawMax02 1, imom lawMax02 2, imom lawMax02 3) =
      (11, 0, 11 * 9 * 2, 11 * 27 * 14 / 3) ∧
    (twoMCM 1, twoMCM 2, twoMCM 3) = (0, 4, 6) ∧
    10 * 27 * 8 % 3 = 0 ∧ 11 * 27 * 14 % 3 = 0 := by
  decide

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases (Rat.le_total (a := 0) (b := x)) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-- Dual certificates, pointwise on `[-1, 3]`. -/
theorem certificates (x : Rat) (h1 : -1 ≤ x) (h2 : x ≤ 3) :
    0 ≤ x * x * x - x * x - x + 1 ∧
    0 ≤ 21 * (x * x) + 17 * x + 3 - 9 * (x * x * x) ∧
    0 ≤ x * x * x - 3 * (x * x) + 4 ∧
    0 ≤ 15 * (x * x) + 32 * x + 12 - 9 * (x * x * x) ∧
    0 ≤ -(x * x) + 2 * x + 3 := by
  have a : 0 ≤ x + 1 := by grind
  have b : 0 ≤ 3 - x := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := Rat.mul_nonneg a (rat_sq_nonneg (x - 1)); grind
  · have := Rat.mul_nonneg b (rat_sq_nonneg (3 * x + 1)); grind
  · have := Rat.mul_nonneg a (rat_sq_nonneg (x - 2)); grind
  · have := Rat.mul_nonneg b (rat_sq_nonneg (3 * x + 2)); grind
  · have := Rat.mul_nonneg a b; grind

/-- Rational moments `Σ w·x^r` of a finite law. -/
def rmom (l : List (Rat × Rat)) (r : Nat) : Rat :=
  (l.map fun p => p.1 * p.2 ^ r).foldr (· + ·) 0

/-- Integrating a cubic `c₃x³ + c₂x² + c₁x + c₀` that is nonnegative on the support. -/
theorem integrate_cubic (c3 c2 c1 c0 : Rat) (l : List (Rat × Rat))
    (hw : ∀ p ∈ l, 0 ≤ p.1)
    (hc : ∀ p ∈ l, 0 ≤ c3 * (p.2 * p.2 * p.2) + c2 * (p.2 * p.2) + c1 * p.2 + c0) :
    0 ≤ c3 * rmom l 3 + c2 * rmom l 2 + c1 * rmom l 1 + c0 * rmom l 0 := by
  induction l with
  | nil => simp [rmom]; grind
  | cons p ps ih =>
    have h1 := hw p (List.mem_cons_self ..)
    have h2 := hc p (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
      (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    have hp := Rat.mul_nonneg h1 h2
    simp only [rmom, List.map_cons, List.foldr_cons, Rat.pow_succ, Rat.pow_zero] at ih' ⊢
    grind

/-- Exact slice bounds for any finite law on `[-1, 3]` with total mass `1` and
mean `0`: if `m₂ = 1` then `0 ≤ m₃ ≤ 8/3`; if `m₂ = 2` then `2 ≤ m₃ ≤ 14/3`; and
always `m₂ ≤ 3`. -/
theorem slice_bounds (l : List (Rat × Rat)) (hw : ∀ p ∈ l, 0 ≤ p.1)
    (hs : ∀ p ∈ l, -1 ≤ p.2 ∧ p.2 ≤ 3) (h0 : rmom l 0 = 1) (h1 : rmom l 1 = 0) :
    rmom l 2 ≤ 3 ∧
    (rmom l 2 = 1 → 0 ≤ rmom l 3 ∧ 9 * rmom l 3 ≤ 24) ∧
    (rmom l 2 = 2 → 2 ≤ rmom l 3 ∧ 9 * rmom l 3 ≤ 42) := by
  have c := fun p (hp : p ∈ l) => certificates p.2 (hs p hp).1 (hs p hp).2
  have i1 := integrate_cubic 1 (-1) (-1) 1 l hw (fun p hp => by have := (c p hp).1; grind)
  have i2 := integrate_cubic (-9) 21 17 3 l hw (fun p hp => by have := (c p hp).2.1; grind)
  have i3 := integrate_cubic 1 (-3) 0 4 l hw (fun p hp => by have := (c p hp).2.2.1; grind)
  have i4 := integrate_cubic (-9) 15 32 12 l hw (fun p hp => by have := (c p hp).2.2.2.1; grind)
  have i5 := integrate_cubic 0 (-1) 2 3 l hw (fun p hp => by have := (c p hp).2.2.2.2; grind)
  rw [h0, h1] at i1 i2 i3 i4 i5
  refine ⟨by grind, fun h2 => ?_, fun h2 => ?_⟩
  · rw [h2] at i1 i2; constructor <;> grind
  · rw [h2] at i3 i4; constructor <;> grind

end MomentTomography
