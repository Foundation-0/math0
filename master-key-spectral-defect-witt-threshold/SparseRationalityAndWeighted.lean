/-
  Sparse rationality and the weighted dependence criterion.

  Rationality. A coordinate field `K/ℚ` of degree `d` has `n_q` degree-one places over `q`,
  and the mean of `n_q` is one (Burnside / Chebotarev: a transitive action has on average one
  fixed point). If `n_q ≥ α d` on a set of primes of density `δ`, then `α d δ ≤ 1`, so
  `α δ > 1/2` forces `d = 1`. We prove this in the finite Burnside model and in an abstract
  analytic form. The analytic form takes the two Euler-product comparisons as hypotheses;
  only the limit argument is proved. At `α δ = 1/2` the bound fails: `ℚ(i)` with the primes
  `q ≡ 1 (mod 4)` has `α = 1`, `δ = 1/2`, `d = 2`.

  Weighted dependence. The relation cost `4β (Σ |vᵢ| √Rᵢ)²` is written with `Rᵢ = rᵢ²` and
  `rᵢ ≥ 0`, so no square roots occur. The strict separation `‖Σ vᵢ μᵢ‖² > 4β(Σ|vᵢ| rᵢ)²`
  plugs into the master key (`SpectralDefectKey.noTorsionRelation`) as a cost that is not
  quadratic.
-/
import SpectralDefectKey

namespace SparseRationalityAndWeighted
open SpectralDefectKey

/-! ## 1. Finite Burnside model of the density bound -/

/-- A sample of Frobenius classes: `(fixed-point count, belongs to S)`. -/
abbrev Sample := List (Rat × Bool)

def sumFix : Sample → Rat
  | [] => 0
  | p :: ps => p.1 + sumFix ps

def cntS : Sample → Nat
  | [] => 0
  | p :: ps => if p.2 = true then cntS ps + 1 else cntS ps

theorem cnt_mul_le_sumFix (a : Rat) (L : Sample) (hnn : ∀ p ∈ L, 0 ≤ p.1)
    (hS : ∀ p ∈ L, p.2 = true → a ≤ p.1) : (cntS L : Rat) * a ≤ sumFix L := by
  induction L with
  | nil => simp only [cntS, sumFix]; grind
  | cons p ps ih =>
    have ih' := ih (fun q hq => hnn q (List.mem_cons_of_mem p hq))
      (fun q hq => hS q (List.mem_cons_of_mem p hq))
    have h0 := hnn p List.mem_cons_self
    by_cases hp : p.2 = true
    · have := hS p List.mem_cons_self hp
      simp only [cntS, hp, ite_true, sumFix, Rat.natCast_add]
      grind
    · simp only [cntS, hp, sumFix]
      grind

/-- **Density bound, finite model.** The mean fixed-point count is one (`Σ fix = N`). If
`fix ≥ α d` on `S` and `|S| ≥ δ N`, then `α d δ ≤ 1`. -/
theorem burnside_density (α δ : Rat) (d : Nat) (L : Sample) (hN : 0 < L.length)
    (hα : 0 ≤ α) (hnn : ∀ p ∈ L, 0 ≤ p.1) (hmean : sumFix L = (L.length : Rat))
    (hS : ∀ p ∈ L, p.2 = true → α * d ≤ p.1) (hδ : δ * L.length ≤ cntS L) :
    α * d * δ ≤ 1 := by
  have hN' : (0 : Rat) < L.length := Rat.natCast_pos.mpr hN
  have had : 0 ≤ α * d := Rat.mul_nonneg hα Rat.natCast_nonneg
  have h1 := cnt_mul_le_sumFix (α * d) L hnn hS
  have h2 := Rat.mul_le_mul_of_nonneg_left hδ had
  apply le_of_pos_mul_le hN'
  grind

/-- **Degree-one collapse.** `α δ > 1/2` and `α d δ ≤ 1` force `d = 1`. -/
theorem degree_one (α δ : Rat) (d : Nat) (hd : 1 ≤ d) (hhalf : 1 / 2 < α * δ)
    (hbound : α * d * δ ≤ 1) : d = 1 := by
  false_or_by_contra
  rename_i hne
  have h2 : (2 : Rat) ≤ d := by
    have : 2 ≤ d := by omega
    have := Rat.natCast_le_natCast.mpr this
    exact this
  have hpos : 0 ≤ α * δ := by grind
  have := Rat.mul_le_mul_of_nonneg_right h2 hpos
  grind

/-- The sparse rationality theorem in the finite model. -/
theorem sparse_rationality (α δ : Rat) (d : Nat) (L : Sample) (hd : 1 ≤ d)
    (hN : 0 < L.length) (hα : 0 ≤ α) (hnn : ∀ p ∈ L, 0 ≤ p.1)
    (hmean : sumFix L = (L.length : Rat)) (hS : ∀ p ∈ L, p.2 = true → α * d ≤ p.1)
    (hδ : δ * L.length ≤ cntS L) (hhalf : 1 / 2 < α * δ) : d = 1 :=
  degree_one α δ d hd hhalf (burnside_density α δ d L hN hα hnn hmean hS hδ)

/-! ## 2. Abstract analytic comparison -/

/-- **Scalar limit comparison.** Suppose that for every `ε > 0` there are `ℓ ≥ 1/ε` (the
divergent `log 1/(s−1)`) and `a ≥ (δ − ε) ℓ` (the prime sum over `S`) with
`α d a ≤ ℓ + C` (`log ζ_K` squeezed between the two Euler bounds). Then `α d δ ≤ 1`. -/
theorem scalar_comparison (α δ C : Rat) (d : Nat) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (h : ∀ ε : Rat, 0 < ε → ∃ a ℓ : Rat, 0 < ℓ ∧ 1 ≤ ε * ℓ ∧ (δ - ε) * ℓ ≤ a ∧
      α * d * a ≤ ℓ + C) :
    α * d * δ ≤ 1 := by
  have had : 0 ≤ α * d := Rat.mul_nonneg hα Rat.natCast_nonneg
  false_or_by_contra
  rename_i hgt
  have hγ : 0 < α * d * δ - 1 := by grind
  -- the comparison at a single ε gives `α d δ − 1 ≤ (C + α d) ε`
  have bound : ∀ ε : Rat, 0 < ε → α * d * δ - 1 ≤ (C + α * d) * ε := by
    intro ε hε
    obtain ⟨a, ℓ, hℓ, hεℓ, hlow, hup⟩ := h ε hε
    have m1 := Rat.mul_le_mul_of_nonneg_left hlow had
    have m2 := Rat.mul_le_mul_of_nonneg_left hεℓ hC
    have key : ℓ * (α * d * δ - 1) ≤ ℓ * ((C + α * d) * ε) := by grind
    exact le_of_pos_mul_le hℓ key
  have hM : 0 < 2 * (C + α * d + 1) := by grind
  have hM' : 2 * (C + α * d + 1) ≠ 0 := by grind
  have hε : 0 < (α * d * δ - 1) / (2 * (C + α * d + 1)) := by
    have := div_nonneg_of_pos (Rat.le_of_lt hγ) hM
    have hne : (α * d * δ - 1) / (2 * (C + α * d + 1)) ≠ 0 := by
      intro h0
      have : (α * d * δ - 1) = 0 := by
        have := congrArg (· * (2 * (C + α * d + 1))) h0
        grind
      grind
    exact Rat.lt_of_le_of_ne this (Ne.symm hne)
  have b := bound _ hε
  -- `(C + α d)/(2(C + α d + 1)) < 1/2`, so `γ ≤ (C + α d) ε < γ`
  have q : (C + α * d) * ((α * d * δ - 1) / (2 * (C + α * d + 1))) * (2 * (C + α * d + 1))
      = (C + α * d) * (α * d * δ - 1) := by grind
  have r : (α * d * δ - 1) * (2 * (C + α * d + 1)) ≤ (C + α * d) * (α * d * δ - 1) := by
    have := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt hM)
    grind
  have s := Rat.mul_pos hγ (show (0 : Rat) < C + α * d + 2 by grind)
  grind

/-! ## 3. The sharp boundary at one half -/

/-- Regular action of `ℤ/d` on itself: the identity fixes `d` points, the rest fix none. -/
def cyclicSample (d : Nat) : Sample := ((d : Rat), true) :: List.replicate (d - 1) (0, false)

/-- The regular cyclic model meets every hypothesis with `α = 1`, `δ = 1/d`, and the bound
`α d δ ≤ 1` is an equality. -/
theorem cyclic_boundary (d : Nat) (hd : 1 ≤ d) :
    sumFix (cyclicSample d) = ((cyclicSample d).length : Rat) ∧
    (1 / (d : Rat)) * (cyclicSample d).length ≤ cntS (cyclicSample d) ∧
    (∀ p ∈ cyclicSample d, p.2 = true → 1 * (d : Rat) ≤ p.1) ∧
    1 * (d : Rat) * (1 / (d : Rat)) = 1 := by
  have hd' : (d : Rat) ≠ 0 := by
    have : (0 : Rat) < d := Rat.natCast_pos.mpr (by omega)
    grind
  have hlen : (cyclicSample d).length = d := by simp [cyclicSample]; omega
  have hsum : ∀ n, sumFix (List.replicate n ((0 : Rat), false)) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate, sumFix, ih]; grind
  have hcnt : ∀ n, cntS (List.replicate n ((0 : Rat), false)) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate, cntS, ih]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlen]; simp only [cyclicSample, sumFix, hsum]; grind
  · rw [hlen]; simp only [cyclicSample, cntS, ite_true, hcnt]; grind
  · intro p hp hpS
    simp only [cyclicSample, List.mem_cons, List.mem_replicate] at hp
    rcases hp with hp | ⟨_, hp⟩
    · subst hp; grind
    · subst hp; simp at hpS
  · grind

/-- **The boundary is attained at `d = 2`** (`ℚ(i)`: split primes have Frobenius the
identity, inert primes the swap). All finite-model hypotheses hold with `α = 1` and
`δ = 1/2`, so `α δ = 1/2`, yet `d = 2 ≠ 1`. The strict inequality `α δ > 1/2` is needed. -/
theorem half_is_sharp :
    let L := cyclicSample 2
    sumFix L = (L.length : Rat) ∧ (1 / 2 : Rat) * L.length ≤ cntS L ∧
      (∀ p ∈ L, p.2 = true → (1 : Rat) * (2 : Nat) ≤ p.1) ∧
      (1 : Rat) * (1 / 2) = 1 / 2 ∧ (2 : Nat) ≠ 1 := by
  have := cyclic_boundary 2 (by decide)
  refine ⟨this.1, ?_, this.2.2.1, by grind, by decide⟩
  have h := this.2.1
  simp only [Rat.natCast_ofNat] at h
  exact h

/-- `S₃` on three points: fixed-point counts `3,1,1,1,0,0` have mean one (Burnside). -/
theorem s3_mean_one : (3 + 1 + 1 + 1 + 0 + 0 : Nat) = 6 ∧ (0 + 0 + 1 + 1 + 1 + 3 : Nat) / 6 = 1 := by
  decide

def isPrime (q : Nat) : Bool := 2 ≤ q && (List.range q).all fun k => k < 2 || q % k != 0

def hasSqrtMinusOne (q : Nat) : Bool := (List.range q).any fun x => (x * x + 1) % q == 0

/-- **Arithmetic check of the `ℚ(i)` splitting law below 400.** For odd primes `q < 400`,
`x² + 1` has a root mod `q` iff `q ≡ 1 (mod 4)`. There are `37` such primes among `77`. -/
theorem gaussian_split_below_400 :
    (List.range 400).all (fun q => !(isPrime q && q % 2 == 1) ||
      (hasSqrtMinusOne q == (q % 4 == 1))) = true ∧
    ((List.range 400).filter fun q => isPrime q && q % 2 == 1 && hasSqrtMinusOne q).length = 37 ∧
    ((List.range 400).filter fun q => isPrime q && q % 2 == 1).length = 77 := by
  decide +kernel

/-! ## 4. Weighted dependence separation -/

/-- Absolute value on `Rat`. -/
def qabs (x : Rat) : Rat := if x < 0 then -x else x

theorem qabs_mul_self (x : Rat) : qabs x * qabs x = x * x := by
  unfold qabs; split <;> grind

theorem qabs_nonneg (x : Rat) : 0 ≤ qabs x := by
  unfold qabs; split <;> grind

/-- `W(v) = Σ |vᵢ| rᵢ` (so that `W² = (Σ |vᵢ| √Rᵢ)²` with `Rᵢ = rᵢ²`). -/
def wsum : List Int → List Rat → Rat
  | x :: xs, r :: rs => qabs (x : Rat) * r + wsum xs rs
  | _, _ => 0

/-- `S₂(v) = Σ vᵢ² rᵢ² = Σ Rᵢ vᵢ²`. -/
def s2sum : List Int → List Rat → Rat
  | x :: xs, r :: rs => (x : Rat) * (x : Rat) * (r * r) + s2sum xs rs
  | _, _ => 0

def wterms : List Int → List Rat → List Rat
  | x :: xs, r :: rs => qabs (x : Rat) * r :: wterms xs rs
  | _, _ => []

theorem wsum_eq (v : List Int) (r : List Rat) : wsum v r = lsum (wterms v r) := by
  induction v generalizing r with
  | nil => cases r <;> rfl
  | cons x xs ih => cases r with
    | nil => rfl
    | cons r rs => simp only [wsum, wterms, lsum, ih]

theorem s2sum_eq (v : List Int) (r : List Rat) : s2sum v r = dev2 0 (wterms v r) := by
  induction v generalizing r with
  | nil => cases r <;> rfl
  | cons x xs ih => cases r with
    | nil => rfl
    | cons r rs =>
      simp only [s2sum, wterms, dev2, ih]
      have := qabs_mul_self (x : Rat)
      grind

theorem wterms_length (v : List Int) (r : List Rat) (h : v.length = r.length) :
    (wterms v r).length = v.length := by
  induction v generalizing r with
  | nil => rfl
  | cons x xs ih => cases r with
    | nil => simp at h
    | cons r rs => simp only [wterms, List.length_cons]; rw [ih rs (by simpa using h)]

/-- **Cauchy–Schwarz majorant:** `(Σ |vᵢ| rᵢ)² ≤ a Σ Rᵢ vᵢ²`. -/
theorem weighted_cauchy (v : List Int) (r : List Rat) (h : v.length = r.length) :
    wsum v r * wsum v r ≤ (v.length : Rat) * s2sum v r := by
  have := cauchy_dev 0 (wterms v r)
  rw [wterms_length v r h] at this
  rw [wsum_eq, s2sum_eq]
  grind

/-- **Strict Loewner domination `Gram ≻ 4aβ diag(Rᵢ)` implies the weighted criterion.** -/
theorem loewner_implies_weighted (β N : Rat) (v : List Int) (r : List Rat)
    (h : v.length = r.length) (hβ : 0 ≤ β)
    (hL : 4 * (v.length : Rat) * β * s2sum v r < N) :
    4 * β * (wsum v r * wsum v r) < N := by
  have cs := weighted_cauchy v r h
  have := Rat.mul_le_mul_of_nonneg_left cs (show 0 ≤ 4 * β by grind)
  grind

/-- Integer relation vectors of length `a`. -/
abbrev IntVec (a : Nat) := {v : List Int // v.length = a}

theorem map_mul_eq_replicate (n : Nat) (hn : 0 < n) :
    ∀ v : List Int, v.map (fun x => (n : Int) * x) = List.replicate v.length 0 →
      v = List.replicate v.length 0 := by
  intro v
  induction v with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, List.length_cons, List.replicate_succ, List.cons.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ih h2⟩
    rcases Int.mul_eq_zero.mp h1 with h' | h'
    · omega
    · exact h'

def intVecTF (a : Nat) : TorsionFree (IntVec a) where
  zero := ⟨List.replicate a 0, by simp⟩
  nsmul n v := ⟨v.1.map (fun x => (n : Int) * x), by simp [v.2]⟩
  torsion_free n v hn h := by
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only at h'
    have hv := v.2
    have := map_mul_eq_replicate n hn v.1 (by rw [hv]; exact h')
    rw [hv] at this
    exact this

/-- **Weighted dependence separation.** Use relation vectors `v ∈ ℤ^a`, any labels `P` and
any vectors `U v` (for example `Σ vᵢ μᵢ`). If every nonzero `v` has
`‖U v‖² > 4β (Σ|vᵢ| rᵢ)²` and every relation pays the master-key cost with this budget,
then no nonzero `v` maps to torsion. -/
theorem weighted_separation {V A : Type} (Q : QuadSpace V) (a : Nat) (r : List Rat) (β : Rat)
    (zA : A) (nsmulA : Nat → A → A) (P : IntVec a → A)
    (hP : ∀ n v, P ((intVecTF a).nsmul n v) = nsmulA n (P v))
    (U : IntVec a → V) (C : IntVec a → Rat)
    (gap : ∀ v, v ≠ (intVecTF a).zero → 4 * β * (wsum v.1 r * wsum v.1 r) < Q.nsq (U v))
    (cost : ∀ v, v ≠ (intVecTF a).zero → P v = zA → ∀ K : Nat, ∃ k : Nat, K ≤ k ∧ 0 < k ∧
      ∃ h u : Rat, ∃ z : V, 0 < h ∧ 0 < u ∧
        Q.nsq z / u + h * Q.nsq (Q.add z (Q.smul (k : Rat) (U v)))
          ≤ h * ((k : Rat) * (k : Rat) * (4 * β * (wsum v.1 r * wsum v.1 r)) + C v * k) /
              (1 + h * u))
    (v : IntVec a) (n : Nat) (hn : 0 < n) (rel : nsmulA n (P v) = zA) :
    v = (intVecTF a).zero :=
  noTorsionRelation Q (intVecTF a) zA nsmulA P hP U
    (fun v => 4 * β * (wsum v.1 r * wsum v.1 r)) C gap cost v n hn rel

/-- **The constant four.** If `N ≤ ((1+θ)/θ) M` for every `0 < θ < 1/3`, then `N ≤ 4M`.
Letting `θ ↑ 1/3` gives the coefficient `4` and no better. -/
theorem theta_limit (N M : Rat) (hM : 0 ≤ M)
    (h : ∀ θ : Rat, 0 < θ → θ < 1 / 3 → θ * N ≤ (1 + θ) * M) : N ≤ 4 * M := by
  false_or_by_contra
  rename_i hgt
  have hgt' : 4 * M < N := by grind
  have hNM : 0 < N - M := by grind
  have hNM' : N - M ≠ 0 := by grind
  -- θ halfway between `M/(N−M)` and `1/3`
  have hlow : 0 ≤ M / (N - M) := div_nonneg_of_pos hM hNM
  have hthird : M / (N - M) < 1 / 3 := by
    have : 3 * M < N - M := by grind
    have e : M / (N - M) * (N - M) = M := by grind
    false_or_by_contra
    rename_i hc
    have := Rat.mul_le_mul_of_nonneg_right (show 1 / 3 ≤ M / (N - M) by grind) (Rat.le_of_lt hNM)
    grind
  have := h ((M / (N - M) + 1 / 3) / 2) (by grind) (by grind)
  have e : M / (N - M) * (N - M) = M := by grind
  have hθ : M / (N - M) < (M / (N - M) + 1 / 3) / 2 := by grind
  have := Rat.mul_lt_mul_of_pos_right hθ hNM
  grind

theorem theta_limit_sharp (M : Rat) (hM : 0 < M) :
    ∀ θ : Rat, 0 < θ → θ < 1 / 3 → θ * (4 * M) ≤ (1 + θ) * M := by
  intro θ h0 h1
  have := Rat.mul_le_mul_of_nonneg_right (show 3 * θ ≤ 1 by grind) (Rat.le_of_lt hM)
  grind

/-- **Retained tilt.** With `m ≤ M ≤ 2m`, `2b ≤ c` and `t − cm ≤ bM − cM`, the minimizer's
gain is coupled to the width shrinkage: `t/(bM) + M/m ≤ 2`. -/
theorem retained (m M t b c : Rat) (hb : 0 < b) (hm : 0 < m) (hmM : m ≤ M) (hhalf : M ≤ 2 * m)
    (hc : 2 * b ≤ c) (ht : t - c * m ≤ b * M - c * M) :
    t / (b * M) + M / m ≤ 2 := by
  have hM : 0 < M := by grind
  have hbM : 0 < b * M := Rat.mul_pos hb hM
  have p1 := Rat.mul_le_mul_of_nonneg_right hc (show 0 ≤ M - m by grind)
  have p2 := Rat.mul_nonneg (Rat.le_of_lt hb)
    (Rat.mul_nonneg (show 0 ≤ M - m by grind) (show 0 ≤ 2 * m - M by grind))
  have ht' : t ≤ b * M - 2 * b * (M - m) := by grind
  have p3 := Rat.mul_le_mul_of_nonneg_right ht' (Rat.le_of_lt hm)
  have hbM' : b * M ≠ 0 := by grind
  have hm' : m ≠ 0 := by grind
  have hprod : 0 < b * M * m := Rat.mul_pos hbM hm
  apply le_of_pos_mul_le hprod
  have e1 : b * M * m * (t / (b * M) + M / m) = t * m + b * M * M := by grind
  rw [e1]
  grind

/-- **Pairing.** If `xᵢ + yᵢ ≤ 2` pointwise and `Σ wᵢ yᵢ ≥ 0`, the weighted averages satisfy
`X Y ≤ (Σ w)²`. Here the hypothesis is the summed form `X + Y ≤ 2S`. -/
theorem paired (X Y S : Rat) (hsum : X + Y ≤ 2 * S) (hY : 0 ≤ Y) : X * Y ≤ S * S := by
  have := Rat.mul_le_mul_of_nonneg_right (show X ≤ 2 * S - Y by grind) hY
  have := sq_nonneg (S - Y)
  grind

/-- Without the tilt the product of the two averages can reach `9/8 > 1`: equal weights,
`m/M ∈ {1/2, 1}`. -/
theorem unpaired_gap : (3 / 4 : Rat) * (3 / 2) = 9 / 8 ∧ (1 : Rat) < 9 / 8 := by
  constructor <;> grind

/-- The exact square completion at scale one, in the form used by the weighted bound. -/
theorem schur (z T h u : Rat) (hu : u ≠ 0) :
    (z * z / u + h * ((z + T) * (z + T))) * (1 + h * u)
      = h * (T * T) + ((1 + h * u) * z + h * u * T) * ((1 + h * u) * z + h * u * T) / u := by
  grind

end SparseRationalityAndWeighted
