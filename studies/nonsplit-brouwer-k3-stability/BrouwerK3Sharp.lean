/-
BrouwerK3Sharp.lean : standalone, zero imports.
gap_k(G) = e(G) + k(k+1)/2 - S_k(G), S_k = sum of the k largest Laplacian eigenvalues.

Scope of the formalisation (read this first).  Matrices and eigenvalues are NOT formalised here.
What is proved is the arithmetic and algebraic core used in REPORT_BROUWER_K3.md:
  1. cone, disjoint union, complement and hub-shift identities for the gap;
  2. the cubic of C_4 with p pendants, its value -2 at 2 - sqrt 2, its values at 0, 1, 2, 4, and
     its positivity at each rational a/b in (2 - sqrt 2, 1) once p >= 8 b^2 (that a root then lies
     below a/b is the usual continuity argument, which is not formalised);
  3. the complete induction for cographs, on an abstract inductive gap profile;
  4. the integer-spectrum lemma, and the star comparison for one-eigenvalue limits;
  5. Peer 1 cores: the sum-of-squares edge inequality, the peeling quadratic, the regular graph
     identity and its integer inequalities, and the polynomials of the two-eigenvalue limits;
  6. Round 2 cores: the arithmetic of the sharp hub lemma, its scalar optimisation, and the
     averaging step of the vertex-deletion descent.
-/
namespace BrouwerK3

/-- Twice the gap, as a function of edges `e`, index `k` and eigenvalue sum `S`. -/
def gap2 (e k S : Int) : Int := 2 * e + k * (k + 1) - 2 * S

/-- Cone: `e' = e + n`, `S' = (n + 1) + S + k`. The gap at `k + 1` equals the old gap at `k`. -/
theorem cone_shift (e k S n : Int) :
    gap2 (e + n) (k + 1) ((n + 1) + S + k) = gap2 e k S := by
  unfold gap2; grind

/-- Data of the `r`-fold cone: (vertices, edges, index, eigenvalue sum). -/
def coneIter : Nat → Int × Int × Int × Int → Int × Int × Int × Int
  | 0, x => x
  | r + 1, x =>
    let y := coneIter r x
    (y.1 + 1, y.2.1 + y.1, y.2.2.1 + 1, (y.1 + 1) + y.2.2.2 + y.2.2.1)

/-- Iterated cone shift: joining with `K_r` moves the index by `r` and preserves the gap. -/
theorem coneIter_gap (r : Nat) (n e k S : Int) :
    (coneIter r (n, e, k, S)).2.2.1 = k + r ∧
    gap2 (coneIter r (n, e, k, S)).2.1 (coneIter r (n, e, k, S)).2.2.1
      (coneIter r (n, e, k, S)).2.2.2 = gap2 e k S := by
  induction r with
  | zero => simp [coneIter]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [coneIter]; rw [h1]; omega
    · simp only [coneIter]; rw [cone_shift]; exact h2

/-- Disjoint union, with `a` eigenvalues from one side and `b` from the other. -/
theorem union_gap (e₁ e₂ a b S₁ S₂ : Int) :
    gap2 (e₁ + e₂) (a + b) (S₁ + S₂) = gap2 e₁ a S₁ + gap2 e₂ b S₂ + 2 * (a * b) := by
  unfold gap2; grind

/-- Complement: `2 e' = n(n-1) - 2 e`, `S' = (n-1-k) n - (2 e - S)`. -/
theorem compl_gap (n e e' k S : Int) (h : 2 * e' = n * (n - 1) - 2 * e) :
    gap2 e' (n - 1 - k) ((n - 1 - k) * n - (2 * e - S)) = gap2 e k S := by
  unfold gap2; grind

/-- Hub shift: `t` hubs forming a clique, `m` edges hub to rest, limit sum
`m + t(t-1) + t + (l t + s)`. The gap at `t + l` becomes the limit functional at `l`. -/
theorem hub_shift (t l m eH eU s : Int) (hU : 2 * eU = t * (t - 1)) :
    gap2 (m + eU + eH) (t + l) (m + t * (t - 1) + t + (l * t + s)) = gap2 eH l s := by
  unfold gap2; grind

/-! ### The cubic of `C_4` with `p` pendants -/

/-- Integer coefficient form of the nontrivial quotient factor. -/
def cubic (p x : Int) : Int := x * x * x - (p + 7) * (x * x) + (4 * p + 14) * x - (2 * p + 8)

theorem cubic_split (p x : Int) :
    cubic p x = (x - 1) * (x - 2) * (x - 4) - p * (x * x - 4 * x + 2) := by
  unfold cubic; grind

/-- Determinant of the 4 by 4 quotient matrix minus `x`, expanded along the last row. -/
theorem quotient_det (p x : Int) :
    (1 - x) * ((p + 2 - x) * ((2 - x) * (2 - x) - 2) - 2 * (2 - x))
      - p * ((2 - x) * (2 - x) - 2) = x * cubic p x := by
  unfold cubic; grind

theorem cubic_zero (p : Int) : cubic p 0 = -(2 * p + 8) := by unfold cubic; grind
theorem cubic_one (p : Int) : cubic p 1 = p := by unfold cubic; grind
theorem cubic_two (p : Int) : cubic p 2 = 2 * p := by unfold cubic; grind
theorem cubic_four (p : Int) : cubic p 4 = -(2 * p) := by unfold cubic; grind

/-- Twice the gap at `k = 2`: if `r₁ + r₂ + r₃ = p + 7` then the gap equals the least root. -/
theorem gap_is_least_root (p r₁ r₂ r₃ : Int) (h : r₁ + r₂ + r₃ = p + 7) :
    gap2 (p + 4) 2 (r₁ + r₂) = 2 * r₃ := by
  unfold gap2; grind

/-- If `s * s = 2` in a commutative ring, the cubic at `2 - s` is `-2`, for every `p`. -/
theorem cubic_at_alpha {R : Type} [Lean.Grind.CommRing R] (p s : R) (hs : s * s = 2) :
    (2 - s) * (2 - s) * (2 - s) - (p + 7) * ((2 - s) * (2 - s)) + (4 * p + 14) * (2 - s)
      - (2 * p + 8) = -2 := by
  grind

/-- Homogenised cubic: `b^3 * cubic p (a / b)`. -/
def cubicH (p a b : Int) : Int :=
  a * a * a - (p + 7) * (a * a * b) + (4 * p + 14) * (a * b * b) - (2 * p + 8) * (b * b * b)

theorem cubicH_split (p a b : Int) :
    cubicH p a b = p * (b * (2 * (b * b) - (2 * b - a) * (2 * b - a)))
      - (b - a) * ((2 * b - a) * (4 * b - a)) := by
  unfold cubicH; grind

/-- For every rational `a / b` in `(2 - sqrt 2, 1)` (that is `(2b - a)^2 < 2 b^2`) and every
`p >= 8 b^2`, the cubic is positive at `a / b`. Since it is negative at `0`, a root lies in
`(0, a / b)`: the gap falls below every rational above `2 - sqrt 2`. -/
theorem cubic_pos_above_alpha (p a b : Int) (ha : 0 < a) (hab : a < b)
    (h : (2 * b - a) * (2 * b - a) < 2 * (b * b)) (hp : 8 * (b * b) ≤ p) :
    0 < cubicH p a b := by
  rw [cubicH_split]
  have hb : 0 < b := by omega
  have hbb : 0 < b * b := Int.mul_pos hb hb
  have h1 : b * 1 ≤ b * (2 * (b * b) - (2 * b - a) * (2 * b - a)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 : 8 * (b * b) * b ≤ p * (b * (2 * (b * b) - (2 * b - a) * (2 * b - a))) :=
    Int.mul_le_mul hp (by omega) (by omega) (by omega)
  have h3 : (2 * b - a) * (4 * b - a) ≤ (2 * b) * (4 * b) :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have h4 : (b - a) * ((2 * b - a) * (4 * b - a)) ≤ (b - a) * ((2 * b) * (4 * b)) :=
    Int.mul_le_mul_of_nonneg_left h3 (by omega)
  have h5 : (b - a) * ((2 * b) * (4 * b)) < b * ((2 * b) * (4 * b)) :=
    Int.mul_lt_mul_of_pos_right (by omega) (Int.mul_pos (by omega) (by omega))
  have h6 : b * ((2 * b) * (4 * b)) = 8 * (b * b) * b := by grind
  omega

/-- The cubic is negative at 0 for every `p >= 0`. -/
theorem cubic_neg_at_zero (p : Int) (hp : 0 ≤ p) : cubic p 0 < 0 := by
  rw [cubic_zero]; omega

/-! ### Cographs -/

/-- Abstract gap profile of a cograph: vertices, edges, a proposition `split`
closed under the implications listed in the constructors, and the function `k ↦ gap_k` for `0 ≤ k ≤ n`.
The constructors are exactly the identities proved in the report for real spectra. -/
inductive Profile : Nat → Nat → Prop → (Nat → Int) → Prop
  | leaf (g : Nat → Int) (h0 : g 0 = 0) (h1 : g 1 = 1) : Profile 1 0 True g
  | union {n₁ n₂ e₁ e₂ : Nat} {s₁ s₂ s : Prop} {g₁ g₂ g : Nat → Int}
      (A : Profile n₁ e₁ s₁ g₁) (B : Profile n₂ e₂ s₂ g₂)
      (z₁ : g₁ 0 = e₁) (z₂ : g₂ 0 = e₂)
      (hs₁ : s₁ → e₂ = 0 → s) (hs₂ : s₂ → e₁ = 0 → s)
      (hg : ∀ k, k ≤ n₁ + n₂ → ∃ a b, a ≤ n₁ ∧ b ≤ n₂ ∧ a + b = k ∧
        g k = g₁ a + g₂ b + ((a * b : Nat) : Int)) :
      Profile (n₁ + n₂) (e₁ + e₂) s g
  | compl {n e e' : Nat} {s s' : Prop} {g g' : Nat → Int}
      (A : Profile n e s g) (hs : s → s')
      (hn : 1 ≤ g' n)
      (hg : ∀ k, k < n → g' k = g (n - 1 - k)) : Profile n e' s' g'

theorem cograph_nonneg {n e : Nat} {s : Prop} {g : Nat → Int} (P : Profile n e s g) :
    ∀ k, k ≤ n → 0 ≤ g k := by
  induction P with
  | leaf g h0 h1 =>
    intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with h | h <;> subst h <;> omega
  | union A B z₁ z₂ hs₁ hs₂ hg ihA ihB =>
    intro k hk
    obtain ⟨a, b, ha, hb, _, h⟩ := hg k hk
    have := ihA a ha
    have := ihB b hb
    omega
  | @compl n e e' s s' g g' A hs hn hg ih =>
    intro k hk
    by_cases h : k < n
    · rw [hg k h]; exact ih _ (by omega)
    · have : k = n := by omega
      subst this; omega

/-- Every non-split cograph profile has gap at least 1 at every index `0 ≤ k ≤ n`. -/
theorem cograph_gap_ge_one {n e : Nat} {s : Prop} {g : Nat → Int} (P : Profile n e s g) :
    ¬ s → ∀ k, k ≤ n → 1 ≤ g k := by
  induction P with
  | leaf g h0 h1 => intro hs; exact absurd trivial hs
  | @union n₁ n₂ e₁ e₂ s₁ s₂ s g₁ g₂ g A B z₁ z₂ hs₁ hs₂ hg ihA ihB =>
    intro hs k hk
    obtain ⟨a, b, ha, hb, _, h⟩ := hg k hk
    have hA := cograph_nonneg A a ha
    have hB := cograph_nonneg B b hb
    by_cases ha0 : a = 0
    · subst ha0
      by_cases he : e₁ = 0
      · have := ihB (fun q => hs (hs₂ q he)) b hb
        omega
      · omega
    · by_cases hb0 : b = 0
      · subst hb0
        by_cases he : e₂ = 0
        · have := ihA (fun q => hs (hs₁ q he)) a ha
          omega
        · omega
      · have : 0 < a * b := Nat.mul_pos (by omega) (by omega)
        omega
  | @compl n e e' s s' g g' A hs hn hg ih =>
    intro hs' k hk
    by_cases h : k < n
    · rw [hg k h]; exact ih (fun q => hs' (hs q)) _ (by omega)
    · have : k = n := by omega
      subst this; exact hn

/-- Integer spectrum: twice the gap is even, so a nonzero nonnegative gap is at least 1. -/
theorem integer_gap (e k S : Int) (h0 : 0 ≤ gap2 e k S) (h1 : gap2 e k S ≠ 0) :
    2 ≤ gap2 e k S := by
  have hk : k * (k + 1) % 2 = 0 := by
    have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases h with h | h <;> simp [Int.mul_emod, Int.add_emod, h]
  unfold gap2 at *; omega

/-- Sharpness: `2K_2` has `e = 2`, `S_1 = 2`, hence gap 1; `K_r` joined to it keeps gap 1. -/
theorem cograph_sharp (r : Nat) :
    gap2 (coneIter r (4, 2, 1, 2)).2.1 (coneIter r (4, 2, 1, 2)).2.2.1
      (coneIter r (4, 2, 1, 2)).2.2.2 = 2 := by
  rw [(coneIter_gap r 4 2 1 2).2]; decide

/-! ### One-eigenvalue limits on stars -/

/-- `L(K_{1,s})` with the centre entry lowered by 1 has quotient polynomial `x^2 - s x - 1`. -/
theorem star_quotient (s x : Int) : (s - 1 - x) * (1 - x) - s = x * x - s * x - 1 := by grind

/-- With `r * r = 2`, that polynomial at `s - 1 + r` equals `(s - 2)(r - 1)`:
zero at `s = 2`, so the limit gap `s + 1 - x` is exactly `2 - r` for the path `P_3`. -/
theorem star_at_alpha {R : Type} [Lean.Grind.CommRing R] (s r : R) (hr : r * r = 2) :
    (s - 1 + r) * (s - 1 + r) - s * (s - 1 + r) - 1 = (s - 2) * (r - 1) := by
  grind

/-! ### Peer 1: sum-of-squares edge inequality -/

/-- Pointwise identity behind `gap_k >= -k^(3/2)`; `al = 1/t`, `be = 1/(1-t)`. -/
theorem sos_identity {R : Type} [Lean.Grind.CommRing R] (al be t a b c : R)
    (h1 : al * t = 1) (h2 : be * (1 - t) = 1) :
    al * a * b + be * (c * c) - (a + b - 2 * c - 1)
      = al * ((a - t) * (b - t)) + be * ((c + (1 - t)) * (c + (1 - t))) := by
  grind

/-- The case `t = 2/3`, with common denominator `N`. -/
theorem sos_two_thirds (a b c N : Int) :
    9 * (a * b) + 18 * (c * c) - 6 * (N * (a + b - 2 * c - N))
      = (3 * a - 2 * N) * (3 * b - 2 * N) + 2 * ((3 * c + N) * (3 * c + N)) := by
  grind

theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Both weights at least `2/3`: the excess of the edge is at most `(3/2) a b + 3 c^2`. -/
theorem sos_edge_bound (a b c N : Int) (ha : 2 * N ≤ 3 * a) (hb : 2 * N ≤ 3 * b) :
    6 * (N * (a + b - 2 * c - N)) ≤ 9 * (a * b) + 18 * (c * c) := by
  have h := sos_two_thirds a b c N
  have h1 : 0 ≤ (3 * a - 2 * N) * (3 * b - 2 * N) := Int.mul_nonneg (by omega) (by omega)
  have h2 := sq_nonneg' (3 * c + N)
  omega

/-- Both weights at most `2/3`: the same bound. -/
theorem sos_edge_bound' (a b c N : Int) (ha : 3 * a ≤ 2 * N) (hb : 3 * b ≤ 2 * N) :
    6 * (N * (a + b - 2 * c - N)) ≤ 9 * (a * b) + 18 * (c * c) := by
  have h := sos_two_thirds a b c N
  have h1 : 0 ≤ (3 * a - 2 * N) * (3 * b - 2 * N) :=
    Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h2 := sq_nonneg' (3 * c + N)
  omega

/-- The peeling quadratic: at a root of `y^2 + (d - C) y - d`, the left side is `C - 1`. -/
theorem peel_quadratic (d C y : Int) :
    (y - 1) * (y + d - C + 1) = (y * y + (d - C) * y - d) + (C - 1) := by grind

/-! ### Peer 1: regular graphs -/

/-- Twice `e + k(k+1)/2 - k d` for a `d`-regular graph on `n` vertices. -/
theorem regular_identity (n d k : Int) :
    n * d + k * (k + 1) - 2 * (k * d) = (k - d) * (k - d) + d * (n - d) + k := by grind

/-- `d = x + 3`, `n - d = x + y + 4`, `k = d`. The square of `d(n-d) + k - 2` dominates
`4 k d (n-d)`, so the regular bound is at least 1. -/
theorem regular_k_eq_d (x y : Nat) :
    4 * ((x + 3) * ((x + 3) * (x + y + 4)))
      ≤ (x * x + x * y + 8 * x + 3 * y + 13) * (x * x + x * y + 8 * x + 3 * y + 13) := by
  exact Nat.le.intro (k := 25 + 42 * y + 9 * y * y + 76 * x + 50 * x * y + 6 * x * y * y + 50 * x * x + 18 * x * x * y + 1 * x * x * y * y + 12 * x * x * x + 2 * x * x * x * y + 1 * x * x * x * x) (by grind)

/-- Same parameters, `k = d + 1`: here `(k-d)^2 + d(n-d) + k - 2 = d(n-d+1)`. -/
theorem regular_k_eq_succ (x y : Nat) :
    4 * ((x + 4) * ((x + 3) * (x + y + 4)))
      ≤ ((x + 3) * (x + y + 5)) * ((x + 3) * (x + y + 5)) := by
  exact Nat.le.intro (k := 33 + 42 * y + 9 * y * y + 80 * x + 50 * x * y + 6 * x * y * y + 50 * x * x + 18 * x * x * y + 1 * x * x * y * y + 12 * x * x * x + 2 * x * x * x * y + 1 * x * x * x * x) (by grind)

/-- Same parameters, `k = d - 1`. -/
theorem regular_k_eq_pred (x y : Nat) :
    4 * ((x + 2) * ((x + 3) * (x + y + 4)))
      ≤ (x * x + x * y + 8 * x + 3 * y + 13) * (x * x + x * y + 8 * x + 3 * y + 13) := by
  exact Nat.le.intro (k := 73 + 54 * y + 9 * y * y + 104 * x + 54 * x * y + 6 * x * y * y + 54 * x * x + 18 * x * x * y + 1 * x * x * y * y + 12 * x * x * x + 2 * x * x * x * y + 1 * x * x * x * x) (by grind)

/-- Pentagon: `x^2 - 5x + 5` vanishes at `(5 + r)/2`, `r^2 = 5`, a double eigenvalue of `C_5`;
so `S_2 = 5 + r` and twice the gap is `2 (3 - r)`. -/
theorem pentagon {R : Type} [Lean.Grind.CommRing R] (r x : R) (hr : r * r = 5)
    (hx : 2 * x = 5 + r) :
    4 * (x * x - 5 * x + 5) = 0 ∧ 2 * 5 + 2 * 3 - 2 * (2 * x) = 2 * (3 - r) := by
  constructor <;> grind

/-! ### Peer 1: two-eigenvalue limits on split graphs -/

/-- Quartic of `H(a,0,c)` with `Delta = e_v`: at a root `r` of `x^2 - (c+2)x + c` it equals
`r - (c+2)`, which localises the second eigenvalue. -/
theorem limit_quartic_at_root {R : Type} [Lean.Grind.CommRing R] (a c r : R)
    (h : r * r - (c + 2) * r + c = 0) :
    (r - (c + 2) - a) * (r * (r * r - (c + 2) * r + c)) + (r - (c + 2)) = r - (c + 2) := by
  grind

/-- At `c = 2` the quadratic is `x^2 - 4x + 2`, with least root `2 - sqrt 2`. -/
theorem limit_extremal_root {R : Type} [Lean.Grind.CommRing R] (s : R) (hs : s * s = 2) :
    (2 - s) * (2 - s) - (2 + 2) * (2 - s) + 2 = 0 := by grind

/-- Double star quartic at `1 - sqrt 2` with `a = b = 1` equals `sqrt 2 - 1`. -/
theorem double_star_at {R : Type} [Lean.Grind.CommRing R] (s x : R) (hs : s * s = 2)
    (hx : x = 1 - s) :
    (x * x - 3 * x + 1) * (x * x - 2 * x) - (x - 1) * (x - 1) = s - 1 := by
  subst hx; grind

/-! ### Round 2: sharp hub lemma and vertex-deletion descent -/

/-- Edge and index bookkeeping of the sharp hub lemma: removing a vertex of degree `D`,
with main eigenvalue term `D + 1` and the shift `k - 1` of the remaining `k - 1` values. -/
theorem sharp_hub_shift (eR D k s : Int) :
    gap2 (eR + D) k ((D + 1) + ((k - 1) + s)) = gap2 eR (k - 1) s := by
  unfold gap2; grind

/-- The same with an error term `err` in the eigenvalue sum. -/
theorem sharp_hub_error (eR D k s S err : Int) (h : S ≤ (D + 1) + ((k - 1) + s) + err) :
    gap2 eR (k - 1) s - 2 * err ≤ gap2 (eR + D) k S := by
  have := sharp_hub_shift eR D k s
  unfold gap2 at *; omega

/-- Scalar optimisation: `2 g s - m s^2 <= g^2 / m`, multiplied by `m`. -/
theorem hub_scalar (g m s : Int) : m * (2 * (g * s) - m * (s * s)) ≤ g * g := by
  have h := sq_nonneg' (g - m * s)
  have e : (g - m * s) * (g - m * s) = g * g - m * (2 * (g * s) - m * (s * s)) := by grind
  omega

/-- Star vector `(D, -1, ..., -1)` on a vertex of degree `D` and its neighbours, `t` boundary edges:
hub term `D^3`, cross terms `2 D^2`, neighbourhood term `D + t`; squared norm `D (D + 1)`. -/
theorem star_rayleigh (D t : Int) :
    D * D * D + 2 * (D * D) + (D + t) = (D * (D + 1)) * (D + 1) + t := by grind

/-- Averaging step of the descent. If the values over `n` deletions sum to at least `(n-2) x`,
not all of them satisfy `n * v < (n-2) x`. -/
theorem descent_step (x : Int) (l : List Int) (hl : l ≠ [])
    (h : ((l.length : Int) - 2) * x ≤ l.sum) :
    ∃ v, v ∈ l ∧ ((l.length : Int) - 2) * x ≤ l.length * v := by
  have mx : ∀ l : List Int, l ≠ [] → ∃ v, v ∈ l ∧ ∀ w, w ∈ l → w ≤ v := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      by_cases ht : t = []
      · subst ht; exact ⟨a, by simp, by simp⟩
      · obtain ⟨v, hv, hw⟩ := ih ht
        by_cases hav : a ≤ v
        · refine ⟨v, by simp [hv], ?_⟩
          intro w h'
          rcases List.mem_cons.mp h' with h' | h'
          · omega
          · exact hw w h'
        · refine ⟨a, by simp, ?_⟩
          intro w h'
          rcases List.mem_cons.mp h' with h' | h'
          · omega
          · have := hw w h'; omega
  obtain ⟨v, hv, hw⟩ := mx l hl
  refine ⟨v, hv, ?_⟩
  have le : ∀ l : List Int, (∀ w, w ∈ l → w ≤ v) → l.sum ≤ l.length * v := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h'
      have h1 := h' a (by simp)
      have h2 := ih (fun w q => h' w (by simp [q]))
      have e : ((a :: t).length : Int) * v = t.length * v + v := by
        simp only [List.length_cons]; grind
      rw [e, List.sum_cons]; omega
  have := le l hw
  omega

/-! ### Axiom audit
The exact subset of the standard axioms depends on the toolchain version, so no expected text is pinned. -/

#print axioms cone_shift
#print axioms coneIter_gap
#print axioms union_gap
#print axioms compl_gap
#print axioms hub_shift
#print axioms cubic_split
#print axioms quotient_det
#print axioms cubic_zero
#print axioms cubic_one
#print axioms cubic_two
#print axioms cubic_four
#print axioms gap_is_least_root
#print axioms cubic_at_alpha
#print axioms cubicH_split
#print axioms cubic_pos_above_alpha
#print axioms cubic_neg_at_zero
#print axioms cograph_nonneg
#print axioms cograph_gap_ge_one
#print axioms integer_gap
#print axioms cograph_sharp
#print axioms star_quotient
#print axioms star_at_alpha
#print axioms sos_identity
#print axioms sos_two_thirds
#print axioms sq_nonneg'
#print axioms sos_edge_bound
#print axioms sos_edge_bound'
#print axioms peel_quadratic
#print axioms regular_identity
#print axioms regular_k_eq_d
#print axioms regular_k_eq_succ
#print axioms regular_k_eq_pred
#print axioms pentagon
#print axioms limit_quartic_at_root
#print axioms limit_extremal_root
#print axioms double_star_at
#print axioms sharp_hub_shift
#print axioms sharp_hub_error
#print axioms hub_scalar
#print axioms star_rayleigh
#print axioms descent_step

end BrouwerK3
