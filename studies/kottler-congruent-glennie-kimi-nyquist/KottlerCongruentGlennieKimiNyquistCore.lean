import Init

/-!
# Eulerian-Schwarzschild Tortoise Algebra, Congruent-Number Lukewarm Kottler Horizons,
# Octonionic `J₃(𝕆)` Glennie `4/27` & `J₂(𝕆)` Clifford Blindness, Kimi K2.5 RL/Toggle
# Obstructions, Cosmic-Censorship Cutoff, and Nyquist Quadrature Zero-Aliasing

Pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero Std, zero axioms beyond standard
Lean kernel axioms, zero unsafe decision tactics, zero heartbeat or recursion overrides).

Four pillars:
  Pillar 1 (`Pillar1_EulerianKottlerCongruent`):
    Corless-Bulka Lambert-`W` differential-algebra recurrence `q_{n+1}(w) = (w+w²)q_n'(w) - (2n-1)w q_n(w)`,
    universal `q_n(-1) = -(2n-3)!!`, second-order Eulerian coefficients, Schwarzschild tortoise
    lapse identification `f_Schw(r_s(1+w)) = w/(1+w)`, exact viscous Burgers cubic obstruction
    (`d3 = 6a ≠ 0`) and inviscid Lambert invariant family, lukewarm charged Kottler two-quadratic
    partial-fraction identity `1/f_K(r) = -(1/(2H))*(1/(Hr²-r+q) + 1/(Hr²+r-q))`, universal pairwise
    residue cancellation on both quadratic factors, exact Congruent-Number Square-AP Horizon
    Characterization (`4Hq` rational square-AP difference iff all 4 horizons and residues are rational),
    and the minimal `(u,v) = (2,1)` witness `H = 6/25, q = 1, 4Hq = 24/25`.

  Pillar 2 (`Pillar2_OctonionicGlennieClifford`):
    Exact integer octonion algebra `Oct` (Fano triples `(1,2,3),(1,4,5),(2,4,6),(3,4,7),(1,7,6),(2,5,7),(3,6,5)`),
    Degen-Graves 8-square norm multiplicativity, polarized alternativity `x(ȳz) + y(x̄z) = 2⟨x,y⟩z`,
    universal associative-ring Glennie scalar null theorem (`tr(xy) = tr(yx) → Q_assoc = 0`),
    exact 16×16 integer Clifford representation `cliffMat : J₂(𝕆) ↪ M₁₆(ℤ)` with 9 symmetric
    anticommuting involutions `Γ₀..Γ₈`, universal `J₂(𝕆) ⊂ J₃(𝕆)` rank-2 blindness (`jQ128 = 0`),
    exact `J₃(𝕆)` maximizer `jQ128(A0, B0, C0) = 512` (`Q = 4/27`), sub-family witness
    `1408/15625` (`9504/15625` share, gap `24484/421875`), universal 3-variable AM-GM SOS,
    Lemma 8 Vandermonde bound, universal global slice ceiling `|Q|² ≤ (4/27)²`, sharp frame
    constant `1/54`, and 7-variable cubic SOS identity.

  Pillar 3 (`Pillar3_KimiToggleParlKestrel`):
    Exact GRPO sequence-normalized zero-sum identity vs Kimi K2.5 Eq. (1) unnormalized token-summed
    advantage covariance bias `Σ_A = p(1-p)(μ_+ - μ_-)/L̄` (`1/6`, `45/136`, `-1/3`, `0`),
    universal Toggle Eq. (2) Phase-0 total zero-gradient freeze (`p ≥ λ, q = 1`), equivalence of
    over-budget correct rollouts with wrong rollouts, universal discontinuous boundary sign-flip
    jump `-(1 + 1/K - λq)` (`+5/16 → -3/8`, jump `-11/16`), PARL width-invariant CriticalSteps
    dummy-subagent dominance, and Kestrel `applyTopicDecay` `25/7` asymmetry.

  Pillar 4 (`Pillar4_CensorshipNyquistLipschitz`):
    Asymptotically flat (`Λ = 0`) finite-`l` graviton-occupation escape (`N_cell > 1600`) vs
    unconditional asymptotic graviton-starvation cutoff (`∀ R₀, ∃ l_*, ∀ l ≥ l_*`), Hubble-scale
    `l = 2, 5` confirmations, kugelblitz quartic `q_sat(r̄) = r̄³(r̄-1)` strict monotonicity and
    tight rational bracket `(313431/250000, 50149/40000)`, universal Nyquist odd/even quadrature
    zero-aliasing theorems (`2 θ_k w` exact odd integer at every node), universal binomial subset-sum
    count `S([w]*n, k*w) = C(n, k)` yielding `184,756` and coprime `gcd = 1` counterexamples,
    certified Lipschitz Riemann upper-sum repair and Nyquist saturation, and exact Bernoulli
    conditional Edgeworth kurtosis `γ₂ = -2(∑w⁴)/(∑w²)²`.
-/

namespace KottlerCongruentGlennieKimiNyquist

-- ============================================================================
-- SECTION 0: SHARED `Int` AND EXACT `RatQ` FOUNDATION (PURE `Init`)
-- ============================================================================

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · have h' : 0 < -x := by omega
    have hm : 0 < (-x) * (-x) := Int.mul_pos h' h'
    rw [Int.neg_mul_neg] at hm
    exact hm
  · exact absurd h hx
  · exact Int.mul_pos h h

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at h1
  omega

theorem int_mul_lt_mul_of_pos_right {a b c : Int} (h : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h1 : 0 < (b - a) * c := Int.mul_pos (by omega) hc
  rw [Int.sub_mul] at h1
  omega

theorem ofNat_pos_of_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

theorem int_le_of_mul_le_mul_right {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b := by
  rcases Int.lt_trichotomy a b with hlt | rfl | hgt
  · exact Int.le_of_lt hlt
  · exact Int.le_refl _
  · have hlt := int_mul_lt_mul_of_pos_right hgt hc
    omega

theorem int_lt_of_mul_lt_mul_right {a b c : Int} (h : a * c < b * c) (hc : 0 < c) :
    a < b := by
  rcases Int.lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt
  · omega
  · have hge := int_mul_le_mul_of_nonneg_right (Int.le_of_lt hgt) (Int.le_of_lt hc)
    omega

theorem int_eq_of_mul_eq_mul_right {a b c : Int} (h : a * c = b * c) (hc : c ≠ 0) :
    a = b := by
  have h0 : (a - b) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h0 with hab | hc0
  · omega
  · exact absurd hc0 hc

/-- Exact cleared-denominator rational numbers `(num, den)` with `0 < den`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving DecidableEq

namespace RatQ

def denInt (q : RatQ) : Int := (q.den : Int)

theorem denInt_pos (q : RatQ) : 0 < q.denInt := by
  unfold denInt
  exact ofNat_pos_of_pos q.den_pos

def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

def frac (a : Int) (b : Nat) (hb : 0 < b) : RatQ := ⟨a, b, hb⟩

def neg (q : RatQ) : RatQ := ⟨-q.num, q.den, q.den_pos⟩

def add (p q : RatQ) : RatQ :=
  ⟨p.num * q.denInt + q.num * p.denInt, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def sub (p q : RatQ) : RatQ := add p (neg q)

def mul (p q : RatQ) : RatQ :=
  ⟨p.num * q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def sq (p : RatQ) : RatQ := mul p p

def inv (q : RatQ) (hq : q.num ≠ 0) : RatQ :=
  if 0 < q.num then
    ⟨q.denInt, q.num.natAbs, Int.natAbs_pos.mpr hq⟩
  else
    ⟨-q.denInt, q.num.natAbs, Int.natAbs_pos.mpr hq⟩

def eqv (p q : RatQ) : Prop := p.num * q.denInt = q.num * p.denInt
def le (p q : RatQ) : Prop := p.num * q.denInt ≤ q.num * p.denInt
def lt (p q : RatQ) : Prop := p.num * q.denInt < q.num * p.denInt

instance : DecidableRel eqv := fun p q => inferInstanceAs (Decidable (p.num * q.denInt = q.num * p.denInt))
instance : DecidableRel le := fun p q => inferInstanceAs (Decidable (p.num * q.denInt ≤ q.num * p.denInt))
instance : DecidableRel lt := fun p q => inferInstanceAs (Decidable (p.num * q.denInt < q.num * p.denInt))

theorem eqv_refl (p : RatQ) : eqv p p := rfl
theorem eqv_symm {p q : RatQ} (h : eqv p q) : eqv q p := h.symm

theorem eqv_trans {p q r : RatQ} (h1 : eqv p q) (h2 : eqv q r) : eqv p r := by
  unfold eqv at *
  have hq : q.denInt ≠ 0 := Int.ne_of_gt (denInt_pos q)
  apply int_eq_of_mul_eq_mul_right _ hq
  calc
    p.num * r.denInt * q.denInt = (p.num * q.denInt) * r.denInt := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    _ = (q.num * p.denInt) * r.denInt := by rw [h1]
    _ = (q.num * r.denInt) * p.denInt := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    _ = (r.num * q.denInt) * p.denInt := by rw [h2]
    _ = r.num * p.denInt * q.denInt := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

theorem le_refl (p : RatQ) : le p p := Int.le_refl _

theorem le_trans {p q r : RatQ} (h1 : le p q) (h2 : le q r) : le p r := by
  unfold le at *
  have hq := denInt_pos q
  have hp := denInt_pos p
  have hr := denInt_pos r
  apply int_le_of_mul_le_mul_right _ hq
  have a1 : (p.num * q.denInt) * r.denInt ≤ (q.num * p.denInt) * r.denInt :=
    int_mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hr)
  have a2 : (q.num * r.denInt) * p.denInt ≤ (r.num * q.denInt) * p.denInt :=
    int_mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hp)
  have e1 : p.num * r.denInt * q.denInt = (p.num * q.denInt) * r.denInt := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have e2 : (q.num * p.denInt) * r.denInt = (q.num * r.denInt) * p.denInt := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have e3 : (r.num * q.denInt) * p.denInt = r.num * p.denInt * q.denInt := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

theorem lt_of_le_of_lt {p q r : RatQ} (h1 : le p q) (h2 : lt q r) : lt p r := by
  unfold le lt at *
  have hq := denInt_pos q
  have hp := denInt_pos p
  have hr := denInt_pos r
  apply int_lt_of_mul_lt_mul_right _ hq
  have a1 : (p.num * q.denInt) * r.denInt ≤ (q.num * p.denInt) * r.denInt :=
    int_mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hr)
  have a2 : (q.num * r.denInt) * p.denInt < (r.num * q.denInt) * p.denInt :=
    int_mul_lt_mul_of_pos_right h2 hp
  have e1 : p.num * r.denInt * q.denInt = (p.num * q.denInt) * r.denInt := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have e2 : (q.num * p.denInt) * r.denInt = (q.num * r.denInt) * p.denInt := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have e3 : (r.num * q.denInt) * p.denInt = r.num * p.denInt * q.denInt := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

theorem mul_inv_cancel (q : RatQ) (hq : q.num ≠ 0) : eqv (mul q (inv q hq)) one := by
  unfold eqv mul inv one ofInt denInt
  dsimp only
  split
  · rename_i hpos
    have habs : ((q.num.natAbs : Nat) : Int) = q.num := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
    dsimp only
    rw [Int.natCast_mul, habs, Int.natCast_one, Int.mul_one, Int.one_mul, Int.mul_comm]
  · rename_i hnotpos
    have hneg : q.num < 0 := by omega
    have habs : ((q.num.natAbs : Nat) : Int) = -q.num := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)
    dsimp only
    rw [Int.natCast_mul, habs, Int.natCast_one, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_of_pos (q : RatQ) (hpos : 0 < q.num) :
    inv q (Int.ne_of_gt hpos) = ⟨q.denInt, q.num.natAbs, Int.natAbs_pos.mpr (Int.ne_of_gt hpos)⟩ := by
  unfold inv
  simp only [hpos, ↓reduceIte]

theorem eqv_zero_iff (q : RatQ) : eqv q zero ↔ q.num = 0 := by
  unfold eqv zero ofInt denInt; dsimp only
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul]

theorem nonneg_iff (q : RatQ) : le zero q ↔ 0 ≤ q.num := by
  unfold le zero ofInt denInt; dsimp only
  rw [Int.natCast_one, Int.zero_mul, Int.mul_one]

theorem pos_iff (q : RatQ) : lt zero q ↔ 0 < q.num := by
  unfold lt zero ofInt denInt; dsimp only
  rw [Int.natCast_one, Int.zero_mul, Int.mul_one]

theorem mul_le_mul_of_nonneg_right {p q r : RatQ} (h : le p q) (hr : le zero r) :
    le (mul p r) (mul q r) := by
  have hr0 : 0 ≤ r.num := (nonneg_iff r).mp hr
  unfold le mul denInt at *; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul]
  have hrr : 0 ≤ r.num * (r.den : Int) := Int.mul_nonneg hr0 (Int.le_of_lt (ofNat_pos_of_pos r.den_pos))
  have hm := int_mul_le_mul_of_nonneg_right h hrr
  have e1 : p.num * r.num * ((q.den : Int) * (r.den : Int)) = p.num * (q.den : Int) * (r.num * (r.den : Int)) := by
    simp only [Int.mul_left_comm, Int.mul_assoc]
  have e2 : q.num * r.num * ((p.den : Int) * (r.den : Int)) = q.num * (p.den : Int) * (r.num * (r.den : Int)) := by
    simp only [Int.mul_left_comm, Int.mul_assoc]
  omega

end RatQ

-- ============================================================================
-- SECTION 1 (PILLAR 1): EULERIAN-SCHWARZSCHILD x LUKEWARM KOTTLER
-- CONGRUENT-NUMBER HORIZON BRIDGE
-- ============================================================================

namespace Pillar1_EulerianKottlerCongruent

open RatQ

/-- Dense univariate integer polynomials (constant term first). -/
abbrev Poly := List Int

def polyEval (p : Poly) (x : Int) : Int :=
  match p with
  | [] => 0
  | c :: cs => c + x * polyEval cs x

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyScale (k : Int) : Poly → Poly := List.map (fun c => k * c)

def polyShift (p : Poly) : Poly := 0 :: p

def polyDerivAux (idx : Int) : Poly → Poly
  | [] => []
  | c :: cs => (idx * c) :: polyDerivAux (idx + 1) cs

def polyDeriv : Poly → Poly
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

theorem polyEval_add (p q : Poly) (x : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b qs =>
      simp only [polyAdd, polyEval, ih qs, Int.mul_add]
      omega

theorem polyEval_scale (k : Int) (p : Poly) (x : Int) :
    polyEval (polyScale k p) x = k * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a ps ih =>
    unfold polyScale at ih ⊢
    simp only [List.map, polyEval]
    rw [ih, Int.mul_add]
    have hcomm : x * (k * polyEval ps x) = k * (x * polyEval ps x) := Int.mul_left_comm x k _
    omega

theorem polyEval_shift (p : Poly) (x : Int) :
    polyEval (polyShift p) x = x * polyEval p x := by
  simp [polyShift, polyEval]

/-- Corless-Bulka Lambert-`W` numerator polynomials:
`q_1(w) = w`, `q_{n+1}(w) = (w + w²) q_n'(w) - (2n - 1) w q_n(w)`.
Indexed by `step = n - 1`: `qPoly 0 = q_1 = [0, 1]`. -/
def qPolyStep (k : Nat) (p : Poly) : Poly :=
  let dp := polyDeriv p
  let term1 := polyAdd (polyShift dp) (polyShift (polyShift dp))
  let coeff : Int := -(2 * (k : Int) + 1)
  let term2 := polyScale coeff (polyShift p)
  polyAdd term1 term2

def qPoly : Nat → Poly
  | 0 => [0, 1]
  | k + 1 => qPolyStep k (qPoly k)

/-- Odd double factorial: `oddDoubleFact 0 = 1 = 1!!`, `oddDoubleFact 1 = 3 = 3!!`,
`oddDoubleFact k = (2k + 1)!!`. -/
def oddDoubleFact : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 3) * oddDoubleFact k

/-- Second-order Eulerian numbers `⟨⟨n, k⟩⟩`. -/
def eulerian2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k =>
    let t1 := (k + 1) * eulerian2 n k
    let t2 := if k = 0 then 0 else (2 * n + 1 - k) * eulerian2 n (k - 1)
    t1 + t2

/-- Universal fold-boundary evaluation `q_{k+1}(0) = 0` for ALL `k : Nat`. -/
theorem qPoly_eval_zero (k : Nat) : polyEval (qPoly k) 0 = 0 := by
  cases k with
  | zero => rfl
  | succ j =>
    unfold qPoly qPolyStep
    rw [polyEval_add, polyEval_add, polyEval_scale, polyEval_shift, polyEval_shift, polyEval_shift, polyEval_shift]
    simp

/-- Universal fold-singularity theorem: for ALL `k : Nat`,
`q_{k+2}(-1) = -(2k + 1)!!` (i.e. `q_n(-1) = -(2n - 3)!!` for all `n ≥ 2`). -/
theorem qPoly_eval_neg_one (k : Nat) :
    polyEval (qPoly (k + 1)) (-1) = -((oddDoubleFact k : Int)) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    unfold qPoly qPolyStep
    rw [polyEval_add, polyEval_add, polyEval_scale, polyEval_shift, polyEval_shift, polyEval_shift, polyEval_shift]
    have hkill : (-1 : Int) * polyEval (polyDeriv (qPoly (j + 1))) (-1) +
        (-1 : Int) * ((-1 : Int) * polyEval (polyDeriv (qPoly (j + 1))) (-1)) = 0 := by omega
    rw [hkill, Int.zero_add]
    have hstep : -(2 * ((j + 1 : Nat) : Int) + 1) * ((-1 : Int) * polyEval (qPoly (j + 1)) (-1)) =
        (2 * (j : Int) + 3) * polyEval (qPoly (j + 1)) (-1) := by
      have hc : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rw [hc]
      have hneg : -(2 * ((j : Int) + 1) + 1) * (-1 : Int) = 2 * (j : Int) + 3 := by omega
      rw [← Int.mul_assoc, hneg]
    rw [hstep, ih]
    rw [Int.mul_neg]
    have hd : oddDoubleFact (j + 1) = (2 * j + 3) * oddDoubleFact j := rfl
    rw [hd, Int.natCast_mul]
    have hc2 : ((2 * j + 3 : Nat) : Int) = 2 * (j : Int) + 3 := by omega
    rw [hc2]

/-- Exact coefficient list of `∑_{j=0}^{m} (-1)^j ⟨⟨m, j⟩⟩ w^{j+1}`. -/
def eulerianPoly (m : Nat) : Poly :=
  0 :: (List.range (m + 1)).map (fun j =>
    let e : Int := (eulerian2 m j : Int)
    if j % 2 = 0 then e else -e)

/-- Exact match between the Corless-Bulka differential recurrence `qPoly m` and
second-order Eulerian polynomials `eulerianPoly m` for `n = 1..8` (`m = 0..7`). -/
theorem qPoly_matches_eulerian2_1_to_8 :
    (qPoly 0 = eulerianPoly 0) ∧ (qPoly 1 = eulerianPoly 1) ∧
    (qPoly 2 = eulerianPoly 2) ∧ (qPoly 3 = eulerianPoly 3) ∧
    (qPoly 4 = eulerianPoly 4) ∧ (qPoly 5 = eulerianPoly 5) ∧
    (qPoly 6 = eulerianPoly 6) ∧ (qPoly 7 = eulerianPoly 7) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Schwarzschild Tortoise = Bulka Lambert-`W` Differential Algebra:**
For any `r_s > 0` and `w > -1` (`1 + w > 0`), at `r = r_s (1 + w)` the Schwarzschild lapse
`1 - r_s / r` equals `w / (1 + w)` identically. -/
theorem schwarzschild_tortoise_lapse_eq_lambert (r_s w : RatQ)
    (hrs : lt zero r_s) (hw : lt zero (add one w)) :
    let r := mul r_s (add one w)
    have hr_ne : r.num ≠ 0 := by
      have h1 : 0 < r_s.num := (pos_iff r_s).mp hrs
      have h2 : 0 < (add one w).num := (pos_iff (add one w)).mp hw
      have h3 : 0 < r_s.num * (add one w).num := Int.mul_pos h1 h2
      exact Int.ne_of_gt h3
    have hw_ne : (add one w).num ≠ 0 := Int.ne_of_gt ((pos_iff _).mp hw)
    eqv (sub one (mul r_s (inv r hr_ne))) (mul w (inv (add one w) hw_ne)) := by
  intro r hr_ne hw_ne
  have h1 : 0 < r_s.num := (pos_iff r_s).mp hrs
  have h2 : 0 < (add one w).num := (pos_iff (add one w)).mp hw
  have hr_pos : 0 < r.num := Int.mul_pos h1 h2
  have habs_r : ((r.num.natAbs : Nat) : Int) = r_s.num * ((w.den : Int) + w.num) := by
    have hpos' : 0 ≤ r.num := Int.le_of_lt hr_pos
    rw [Int.natAbs_of_nonneg hpos']
    dsimp only [r, mul, add, one, ofInt, denInt]
    rw [Int.natCast_one, Int.one_mul, Int.mul_one]
  have habs_w : ((((w.den : Int) + w.num).natAbs : Nat) : Int) = (w.den : Int) + w.num := by
    have hpos' : 0 ≤ (w.den : Int) + w.num := by
      dsimp only [add, one, ofInt, denInt] at h2
      rw [Int.natCast_one, Int.one_mul, Int.mul_one] at h2
      omega
    exact Int.natAbs_of_nonneg hpos'
  have hr_den : (r.den : Int) = (r_s.den : Int) * (w.den : Int) := by
    dsimp only [r, mul, add, one, ofInt]
    rw [Nat.one_mul, Int.natCast_mul]
  have hinv_r : inv r hr_ne = ⟨r.denInt, r.num.natAbs, Int.natAbs_pos.mpr hr_ne⟩ := inv_of_pos r hr_pos
  have hinv_w : inv (add one w) hw_ne = ⟨(add one w).denInt, (add one w).num.natAbs, Int.natAbs_pos.mpr hw_ne⟩ :=
    inv_of_pos (add one w) h2
  rw [hinv_r, hinv_w]
  dsimp only [eqv, sub, add, neg, mul, one, ofInt, denInt]
  simp only [Nat.one_mul, Int.natCast_one, Int.natCast_mul, Int.one_mul, Int.mul_one]
  rw [habs_r, habs_w, hr_den]
  generalize (r_s.num : Int) = R
  generalize (r_s.den : Int) = D
  generalize (w.num : Int) = W
  generalize (w.den : Int) = E
  have h1' : D * (R * (E + W)) + -(R * (D * E)) = D * R * W := by
    rw [Int.mul_add, Int.mul_add]
    have ha : D * (R * E) = R * (D * E) := Int.mul_left_comm D R E
    have hb : D * (R * W) = D * R * W := (Int.mul_assoc D R W).symm
    omega
  rw [h1']
  simp only [Int.mul_comm, Int.mul_left_comm]

/-- **Viscous Burgers Affine-Latent Cubic Polynomial Obstruction:**
For `P(u) = (1 + u)² (c₀ + a u) - ν a²`, the third finite difference at `u = 1, 2, 3, 4`
equals `6 a` identically. -/
def burgersViscousPoly (a c0 nu u : Int) : Int :=
  (1 + u) * (1 + u) * (c0 + a * u) - nu * (a * a)

theorem burgers_viscous_cubic_diff3 (a c0 nu : Int) :
    burgersViscousPoly a c0 nu 4 - 3 * burgersViscousPoly a c0 nu 3 +
    3 * burgersViscousPoly a c0 nu 2 - burgersViscousPoly a c0 nu 1 = 6 * a := by
  unfold burgersViscousPoly
  have e4 : (1 + 4 : Int) * (1 + 4) = 25 := rfl
  have e3 : (1 + 3 : Int) * (1 + 3) = 16 := rfl
  have e2 : (1 + 2 : Int) * (1 + 2) = 9 := rfl
  have e1 : (1 + 1 : Int) * (1 + 1) = 4 := rfl
  rw [e4, e3, e2, e1]
  omega

theorem burgers_viscous_affine_impossible (a c0 nu : Int) (ha : a ≠ 0) :
    ¬ (∀ u : Int, burgersViscousPoly a c0 nu u = 0) := by
  intro hall
  have h := burgers_viscous_cubic_diff3 a c0 nu
  rw [hall 4, hall 3, hall 2, hall 1] at h
  omega

/-- **Inviscid Lambert-`W` Burgers Exact Invariant Family:**
With `u = A w`, `A' = -a A²`, `b' = a A`, the PDE residual `u_t + u u_x` vanishes identically
for ALL cleared-denominator integers `(a, A, w)` with `1 + w ≠ 0`:
`(-a A² w)(1 + w) + A w (a A) + (A w)(A w a) = 0`. -/
theorem burgers_inviscid_lambert_exact (a A w : Int) :
    (-(a * A * A * w)) * (1 + w) + A * w * (a * A) + (A * w) * (A * w * a) = 0 := by
  rw [Int.mul_add, Int.mul_one]
  have t1 : -(a * A * A * w) * w = -(a * A * A * w * w) := by rw [Int.neg_mul]
  have t2 : A * w * (a * A) = a * A * A * w := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have t3 : A * w * (A * w * a) = a * A * A * w * w := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [t1, t2, t3]
  omega

/-- **Lukewarm Charged Kottler (`M = q`) Exact Two-Quadratic Sum Identity:**
`(H r² - r + q) + (H r² + r - q) = 2 H r²`. -/
theorem lukewarm_kottler_two_quad_sum_identity (H q r : Int) :
    (H * r * r - r + q) + (H * r * r + r - q) = 2 * H * r * r := by
  have h2 : 2 * H * r * r = 2 * (H * r * r) := by simp only [Int.mul_assoc]
  rw [h2]; omega

/-- Cleared-denominator quartic factorization at `M = q`:
`r² - 2 q r - H² r⁴ + q² = -(H r² - r + q)(H r² + r - q)`. -/
theorem lukewarm_kottler_quartic_factorization (H q r : Int) :
    r * r - 2 * q * r - H * H * r * r * r * r + q * q =
      -((H * r * r - r + q) * (H * r * r + r - q)) := by
  have hdiff : (r - q) * (r - q) = r * r - 2 * q * r + q * q := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm r q]
    have h2 : 2 * q * r = 2 * (q * r) := Int.mul_assoc 2 q r
    omega
  have hsq : (H * r * r - (r - q)) * (H * r * r + (r - q)) =
      (H * r * r) * (H * r * r) - (r - q) * (r - q) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (r - q) (H * r * r)]; omega
  have hp1 : H * r * r - r + q = H * r * r - (r - q) := by omega
  have hp2 : H * r * r + r - q = H * r * r + (r - q) := by omega
  have h4 : (H * r * r) * (H * r * r) = H * H * r * r * r * r := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [hp1, hp2, hsq, h4, hdiff]
  omega

/-- **Exact Partial-Fraction Miracle for `1 / f_K(r)` over `RatQ`:**
With `P₁(r) = H r² - r + q`, `P₂(r) = H r² + r - q`, `f_K(r) = -(P₁ P₂)/r²`,
`1 / f_K(r) = -(1 / (2 H)) * (1 / P₁(r) + 1 / P₂(r))` (zero linear `r`-term!). -/
theorem lukewarm_kottler_two_quad_partial_fraction (H q r : RatQ)
    (hH : H.num ≠ 0) (hr : r.num ≠ 0)
    (hp1 : (add (sub (mul H (sq r)) r) q).num ≠ 0)
    (hp2 : (sub (add (mul H (sq r)) r) q).num ≠ 0) :
    let p1 := add (sub (mul H (sq r)) r) q
    let p2 := sub (add (mul H (sq r)) r) q
    let twoH := mul (ofInt 2) H
    have h2H : twoH.num ≠ 0 := by
      unfold twoH mul ofInt; dsimp only; omega
    let rhs := mul (neg (inv twoH h2H)) (add (inv p1 hp1) (inv p2 hp2))
    let fK := mul (neg (mul p1 p2)) (inv (sq r) (by unfold sq mul; dsimp only; exact Int.mul_ne_zero hr hr))
    eqv (mul fK rhs) one := by
  intro p1 p2 twoH h2H rhs fK
  -- Clear denominators via: fK * rhs = 1  <=>  -(p1*p2)/r² * (-1/(2H)) * ((p2+p1)/(p1*p2)) = (p1+p2)/(2H r²) = 1!
  have hsum : eqv (add p1 p2) (mul twoH (sq r)) := by
    dsimp only [eqv, add, sub, neg, mul, sq, twoH, ofInt, denInt, p1, p2]
    simp only [Nat.one_mul, Int.natCast_mul]
    generalize (H.num : Int) = hn; generalize (H.den : Int) = hd
    generalize (q.num : Int) = qn; generalize (q.den : Int) = qd
    generalize (r.num : Int) = rn; generalize (r.den : Int) = rd
    have hcancel :
        ((hn * (rn * rn) * rd + -rn * (hd * (rd * rd))) * qd + qn * (hd * (rd * rd) * rd)) *
          (hd * (rd * rd) * rd * qd) +
        ((hn * (rn * rn) * rd + rn * (hd * (rd * rd))) * qd + -qn * (hd * (rd * rd) * rd)) *
          (hd * (rd * rd) * rd * qd) =
        2 * (hn * (rn * rn) * rd * qd) * (hd * (rd * rd) * rd * qd) := by
      rw [← Int.add_mul]
      have hmid :
          ((hn * (rn * rn) * rd + -rn * (hd * (rd * rd))) * qd + qn * (hd * (rd * rd) * rd)) +
          ((hn * (rn * rn) * rd + rn * (hd * (rd * rd))) * qd + -qn * (hd * (rd * rd) * rd)) =
          2 * (hn * (rn * rn) * rd * qd) := by
        simp only [Int.add_mul, Int.neg_mul]; omega
      rw [hmid]
    rw [hcancel]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  -- Now prove eqv (mul fK rhs) one directly from hsum and cancel laws
  have hr2_ne : (sq r).num ≠ 0 := by unfold sq mul; dsimp only; exact Int.mul_ne_zero hr hr
  have h1 : eqv (mul (mul p1 p2) (add (inv p1 hp1) (inv p2 hp2))) (add p1 p2) := by
    have hi1 := mul_inv_cancel p1 hp1
    have hi2 := mul_inv_cancel p2 hp2
    dsimp only [eqv, mul, add, one, ofInt, denInt] at hi1 hi2 ⊢
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul] at hi1 hi2 ⊢
    rw [Int.mul_add]
    have t1 : p1.num * p2.num * ((inv p1 hp1).num * (inv p2 hp2).den) * (p1.den * p2.den) =
        (p1.num * (inv p1 hp1).num) * (p2.num * (inv p2 hp2).den * (p1.den * p2.den)) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    have t2 : p1.num * p2.num * ((inv p2 hp2).num * (inv p1 hp1).den) * (p1.den * p2.den) =
        (p2.num * (inv p2 hp2).num) * (p1.num * (inv p1 hp1).den * (p1.den * p2.den)) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    rw [Int.add_mul, t1, t2, hi1, hi2]
    rw [Int.add_mul]
    have u1 : (p1.den : Int) * (inv p1 hp1).den * (p2.num * (inv p2 hp2).den * (p1.den * p2.den)) =
        p2.num * p1.den * (p1.den * p2.den * ((inv p1 hp1).den * (inv p2 hp2).den)) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    have u2 : (p2.den : Int) * (inv p2 hp2).den * (p1.num * (inv p1 hp1).den * (p1.den * p2.den)) =
        p1.num * p2.den * (p1.den * p2.den * ((inv p1 hp1).den * (inv p2 hp2).den)) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    rw [u1, u2]; omega
  -- Combine: fK * rhs = (-(p1*p2)/r²) * (-1/(2H) * (1/p1 + 1/p2)) = (p1*p2*(1/p1+1/p2)) / (2H * r²) = 1
  have hi2H := mul_inv_cancel twoH h2H
  have hir2 := mul_inv_cancel (sq r) hr2_ne
  have hprod : eqv (mul (mul p1 p2) (add (inv p1 hp1) (inv p2 hp2))) (mul twoH (sq r)) :=
    eqv_trans h1 hsum
  dsimp only [eqv, fK, rhs, mul, add, neg, one, ofInt, denInt] at hprod hi2H hir2 ⊢
  simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul] at hprod hi2H hir2 ⊢
  rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hden_pos : ((twoH.den : Int) * ((sq r).den : Int)) ≠ 0 :=
    Int.ne_of_gt (Int.mul_pos (ofNat_pos_of_pos twoH.den_pos) (ofNat_pos_of_pos (sq r).den_pos))
  apply int_eq_of_mul_eq_mul_right _ hden_pos
  have hring : ∀ (a1 a2 S b1 b2 n2H nr2 d2H dr2 dp1 dp2 di1 di2 di2H dir2 : Int),
      a1 * a2 * S * (d2H * dr2) = n2H * nr2 * (dp1 * dp2 * (di1 * di2)) →
      n2H * b2 = d2H * di2H →
      nr2 * b1 = dr2 * dir2 →
      a1 * a2 * b1 * (b2 * S) * (d2H * dr2) =
        dp1 * dp2 * dir2 * (di2H * (di1 * di2)) * (d2H * dr2) := by
    intro a1 a2 S b1 b2 n2H nr2 d2H dr2 dp1 dp2 di1 di2 di2H dir2 hp h2 hr2
    have hgoal_eq :
        a1 * a2 * b1 * (b2 * S) * (d2H * dr2) =
        (a1 * a2 * S * (d2H * dr2)) * (b2 * b1) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    rw [hgoal_eq, hp]
    have hrearr :
        n2H * nr2 * (dp1 * dp2 * (di1 * di2)) * (b2 * b1) =
        (n2H * b2) * (nr2 * b1) * (dp1 * dp2 * (di1 * di2)) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    rw [hrearr, h2, hr2]
    simp only [Int.mul_comm, Int.mul_left_comm]
  exact hring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hprod hi2H hir2

theorem lukewarm_kottler_outer_deriv_sum_zero (H r1 r2 : Int)
    (hvieta : H * (r1 + r2) = 1) :
    2 * H * (1 - 2 * H * r1) + 2 * H * (1 - 2 * H * r2) = 0 := by
  have hsum : (1 - 2 * H * r1) + (1 - 2 * H * r2) = 0 := by
    rw [Int.mul_add] at hvieta
    rw [Int.mul_assoc 2 H r1, Int.mul_assoc 2 H r2]
    omega
  rw [← Int.mul_add, hsum, Int.mul_zero]

theorem lukewarm_kottler_inner_deriv_sum_zero (H r3 r4 : Int)
    (hvieta : H * (r3 + r4) = -1) :
    (-(2 * H * (2 * H * r3 + 1))) + (-(2 * H * (2 * H * r4 + 1))) = 0 := by
  have hsum : (2 * H * r3 + 1) + (2 * H * r4 + 1) = 0 := by
    rw [Int.mul_add] at hvieta
    rw [Int.mul_assoc 2 H r3, Int.mul_assoc 2 H r4]
    omega
  rw [← Int.neg_add, ← Int.mul_add, hsum, Int.mul_zero]; rfl

/-- Universal `RatQ` pairwise residue sum = 0 whenever `d1 + d2 = 0` and `d1 ≠ 0, d2 ≠ 0`. -/
theorem inv_sum_zero_of_add_zero (d1 d2 : RatQ) (hsum : eqv (add d1 d2) zero)
    (h1 : d1.num ≠ 0) (h2 : d2.num ≠ 0) :
    eqv (add (inv d1 h1) (inv d2 h2)) zero := by
  have hi1 := mul_inv_cancel d1 h1
  have hi2 := mul_inv_cancel d2 h2
  rw [eqv_zero_iff] at hsum ⊢
  dsimp only [eqv, add, mul, one, ofInt, denInt] at hsum hi1 hi2 ⊢
  simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul] at hi1 hi2 ⊢
  have hprod_ne : d1.num * d2.num ≠ 0 := Int.mul_ne_zero h1 h2
  apply int_eq_of_mul_eq_mul_right _ hprod_ne
  rw [Int.zero_mul, Int.add_mul]
  have t1 : (inv d1 h1).num * (inv d2 h2).den * (d1.num * d2.num) =
      (d1.num * (inv d1 h1).num) * (d2.num * (inv d2 h2).den) := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have t2 : (inv d2 h2).num * (inv d1 h1).den * (d1.num * d2.num) =
      (d2.num * (inv d2 h2).num) * (d1.num * (inv d1 h1).den) := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  rw [t1, t2, hi1, hi2]
  have hfac :
      (d1.den : Int) * (inv d1 h1).den * (d2.num * (inv d2 h2).den) +
      (d2.den : Int) * (inv d2 h2).den * (d1.num * (inv d1 h1).den) =
      (d1.num * (d2.den : Int) + d2.num * (d1.den : Int)) * ((inv d1 h1).den * (inv d2 h2).den) := by
    rw [Int.add_mul]
    have s1 : (d1.den : Int) * (inv d1 h1).den * (d2.num * (inv d2 h2).den) =
        d2.num * (d1.den : Int) * ((inv d1 h1).den * (inv d2 h2).den) := by
      simp only [Int.mul_left_comm, Int.mul_assoc]
    have s2 : (d2.den : Int) * (inv d2 h2).den * (d1.num * (inv d1 h1).den) =
        d1.num * (d2.den : Int) * ((inv d1 h1).den * (inv d2 h2).den) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    rw [s1, s2]; omega
  rw [hfac, hsum, Int.zero_mul]

/-- **Congruent-Number Square-AP Horizon Theorem (Forward Direction):**
If `P₁(r) = H r² - r + q` has a rational root `r₊` AND `P₂(r) = H r² + r - q` has a rational
root `r₋`, then `(a², 1, b²)` with `a = 2 H r₊ - 1` and `b = 2 H r₋ + 1` is an EXACT
3-term rational arithmetic progression of squares with common difference `4 H q`! -/
theorem congruent_square_ap_of_rational_roots (H q rp rm : RatQ)
    (hp : eqv (add (sub (mul H (sq rp)) rp) q) zero)
    (hm : eqv (sub (add (mul H (sq rm)) rm) q) zero) :
    let a := sub (mul (mul (ofInt 2) H) rp) one
    let b := add (mul (mul (ofInt 2) H) rm) one
    let d := mul (mul (ofInt 4) H) q
    eqv (sq a) (sub one d) ∧ eqv (sq b) (add one d) := by
  intro a b d
  rw [eqv_zero_iff] at hp hm
  have hQuad : ∀ (s : Int) (r : RatQ), (s = 1 ∨ s = -1) →
      ((H.num * (r.num * r.num) * (r.den : Int) - s * r.num * ((H.den : Int) * ((r.den : Int) * (r.den : Int)))) * (q.den : Int) +
        s * q.num * ((H.den : Int) * ((r.den : Int) * (r.den : Int)) * (r.den : Int)) = 0) →
      (2 * H.num * r.num - s * ((H.den : Int) * (r.den : Int))) *
        (2 * H.num * r.num - s * ((H.den : Int) * (r.den : Int))) * ((H.den : Int) * (q.den : Int)) =
      ((H.den : Int) * (q.den : Int) - s * (4 * H.num * q.num)) *
        ((H.den : Int) * (r.den : Int) * ((H.den : Int) * (r.den : Int))) := by
    intro s r hs hroot
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
    have hrd_ne : (r.den : Int) ≠ 0 := Int.ne_of_gt (ofNat_pos_of_pos r.den_pos)
    -- Factor out common `r.den` from `hroot`
    have hfac : ((H.num * (r.num * r.num) - s * r.num * ((H.den : Int) * (r.den : Int))) * (q.den : Int) +
        s * q.num * ((H.den : Int) * ((r.den : Int) * (r.den : Int)))) * (r.den : Int) = 0 := by
      rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
      have t1 : H.num * (r.num * r.num) * (q.den : Int) * (r.den : Int) =
          H.num * (r.num * r.num) * (r.den : Int) * (q.den : Int) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      have t2 : s * r.num * ((H.den : Int) * (r.den : Int)) * (q.den : Int) * (r.den : Int) =
          s * r.num * ((H.den : Int) * ((r.den : Int) * (r.den : Int))) * (q.den : Int) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      have t3 : s * q.num * ((H.den : Int) * ((r.den : Int) * (r.den : Int))) * (r.den : Int) =
          s * q.num * ((H.den : Int) * ((r.den : Int) * (r.den : Int)) * (r.den : Int)) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [t1, t2, t3]
      rw [Int.sub_mul] at hroot
      exact hroot
    have hcore : (H.num * (r.num * r.num) - s * r.num * ((H.den : Int) * (r.den : Int))) * (q.den : Int) +
        s * q.num * ((H.den : Int) * ((r.den : Int) * (r.den : Int))) = 0 :=
      int_eq_of_mul_eq_mul_right (by rw [hfac, Int.zero_mul]) hrd_ne
    -- Multiply hcore by 4 * H.num * H.den
    have h4 : (4 * H.num * (H.den : Int)) *
        ((H.num * (r.num * r.num) - s * r.num * ((H.den : Int) * (r.den : Int))) * (q.den : Int) +
          s * q.num * ((H.den : Int) * ((r.den : Int) * (r.den : Int)))) = 0 := by
      rw [hcore, Int.mul_zero]
    generalize (H.num : Int) = hn at h4 ⊢
    generalize (H.den : Int) = hd at h4 ⊢
    generalize (q.num : Int) = qn at h4 ⊢
    generalize (q.den : Int) = qd at h4 ⊢
    generalize (r.num : Int) = rn at h4 ⊢
    generalize (r.den : Int) = rd at h4 ⊢
    have hexpL : (2 * hn * rn - s * (hd * rd)) * (2 * hn * rn - s * (hd * rd)) * (hd * qd) =
        4 * (hn * hn * rn * rn * hd * qd) - 4 * (s * hn * rn * hd * hd * rd * qd) +
        (hd * hd * hd * rd * rd * qd) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c4 : (2 : Int) * 2 = 4 := rfl
      have m1 : 2 * hn * rn * (2 * hn * rn) = 4 * (hn * hn * rn * rn) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, c4]
      have m2 : 2 * hn * rn * (s * (hd * rd)) = 2 * (s * hn * rn * hd * rd) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      have m3 : s * (hd * rd) * (2 * hn * rn) = 2 * (s * hn * rn * hd * rd) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      have m4 : s * (hd * rd) * (s * (hd * rd)) = hd * hd * rd * rd := by
        have : s * (hd * rd) * (s * (hd * rd)) = (s * s) * (hd * hd * rd * rd) := by
          simp only [Int.mul_comm, Int.mul_left_comm]
        rw [this, hs2, Int.one_mul]
      rw [m1, m2, m3, m4]
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have n1 : 4 * (hn * hn * rn * rn) * (hd * qd) = 4 * (hn * hn * rn * rn * hd * qd) := by
        simp only [Int.mul_assoc]
      have n2 : 2 * (s * hn * rn * hd * rd) * (hd * qd) = 2 * (s * hn * rn * hd * hd * rd * qd) := by
        simp only [Int.mul_left_comm, Int.mul_assoc]
      have n3 : hd * hd * rd * rd * (hd * qd) = hd * hd * hd * rd * rd * qd := by
        simp only [Int.mul_comm, Int.mul_left_comm]
      rw [n1, n2, n3]; omega
    have hexpR : (hd * qd - s * (4 * hn * qn)) * (hd * rd * (hd * rd)) =
        hd * hd * hd * rd * rd * qd - 4 * (s * hn * qn * hd * hd * rd * rd) := by
      rw [Int.sub_mul]
      have n1 : hd * qd * (hd * rd * (hd * rd)) = hd * hd * hd * rd * rd * qd := by
        simp only [Int.mul_comm, Int.mul_left_comm]
      have n2 : s * (4 * hn * qn) * (hd * rd * (hd * rd)) = 4 * (s * hn * qn * hd * hd * rd * rd) := by
        simp only [Int.mul_left_comm, Int.mul_assoc]
      rw [n1, n2]
    have hexp4 : 4 * hn * hd * ((hn * (rn * rn) - s * rn * (hd * rd)) * qd + s * qn * (hd * (rd * rd))) =
        4 * (hn * hn * rn * rn * hd * qd) - 4 * (s * hn * rn * hd * hd * rd * qd) +
        4 * (s * hn * qn * hd * hd * rd * rd) := by
      rw [Int.mul_add, Int.sub_mul, Int.mul_sub]
      have n1 : 4 * hn * hd * (hn * (rn * rn) * qd) = 4 * (hn * hn * rn * rn * hd * qd) := by
        simp only [Int.mul_left_comm, Int.mul_assoc]
      have n2 : 4 * hn * hd * (s * rn * (hd * rd) * qd) = 4 * (s * hn * rn * hd * hd * rd * qd) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      have n3 : 4 * hn * hd * (s * qn * (hd * (rd * rd))) = 4 * (s * hn * qn * hd * hd * rd * rd) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [n1, n2, n3]
    rw [hexpL, hexpR]; omega
  constructor
  · have hp' : (H.num * (rp.num * rp.num) * (rp.den : Int) -
        1 * rp.num * ((H.den : Int) * ((rp.den : Int) * (rp.den : Int)))) * (q.den : Int) +
        1 * q.num * ((H.den : Int) * ((rp.den : Int) * (rp.den : Int)) * (rp.den : Int)) = 0 := by
      dsimp only [add, sub, neg, mul, sq, denInt] at hp
      simp only [Int.natCast_mul] at hp
      rw [Int.one_mul, Int.one_mul]
      have hneg : -rp.num * ((H.den : Int) * ((rp.den : Int) * (rp.den : Int))) =
          -(rp.num * ((H.den : Int) * ((rp.den : Int) * (rp.den : Int)))) := Int.neg_mul _ _
      rw [hneg] at hp
      have hsub : ∀ x y : Int, x + -y = x - y := by intro x y; omega
      rw [hsub] at hp
      exact hp
    have hres := hQuad 1 rp (Or.inl rfl) hp'
    dsimp only [eqv, sq, a, d, sub, add, neg, mul, one, ofInt, denInt]
    simp only [Nat.one_mul, Nat.mul_one, Int.natCast_one, Int.natCast_mul, Int.one_mul, Int.mul_one] at hres ⊢
    rw [Int.neg_mul, Int.one_mul]
    have hsub : ∀ x y : Int, x + -y = x - y := by intro x y; omega
    rw [hsub, hsub]
    exact hres
  · have hm' : (H.num * (rm.num * rm.num) * (rm.den : Int) -
        (-1) * rm.num * ((H.den : Int) * ((rm.den : Int) * (rm.den : Int)))) * (q.den : Int) +
        (-1) * q.num * ((H.den : Int) * ((rm.den : Int) * (rm.den : Int)) * (rm.den : Int)) = 0 := by
      dsimp only [add, sub, neg, mul, sq, denInt] at hm
      simp only [Int.natCast_mul] at hm
      have h1 : (-1 : Int) * rm.num = -rm.num := by omega
      have h2 : (-1 : Int) * q.num = -q.num := by omega
      rw [h1, h2]
      have hn1 : -rm.num * ((H.den : Int) * ((rm.den : Int) * (rm.den : Int))) =
          -(rm.num * ((H.den : Int) * ((rm.den : Int) * (rm.den : Int)))) := Int.neg_mul _ _
      have hn2 : -q.num * ((H.den : Int) * ((rm.den : Int) * (rm.den : Int)) * (rm.den : Int)) =
          -(q.num * ((H.den : Int) * ((rm.den : Int) * (rm.den : Int)) * (rm.den : Int))) := Int.neg_mul _ _
      rw [hn1]
      rw [hn2] at hm ⊢
      have hsubneg : ∀ x y : Int, x - -y = x + y := by intro x y; omega
      rw [hsubneg]
      exact hm
    have hres := hQuad (-1) rm (Or.inr rfl) hm'
    dsimp only [eqv, sq, b, d, sub, add, neg, mul, one, ofInt, denInt]
    simp only [Nat.one_mul, Nat.mul_one, Int.natCast_one, Int.natCast_mul, Int.one_mul, Int.mul_one] at hres ⊢
    have h1 : 2 * H.num * rm.num - -((H.den : Int) * (rm.den : Int)) = 2 * H.num * rm.num + (H.den : Int) * (rm.den : Int) := by omega
    have h2 : (H.den : Int) * (q.den : Int) - -(4 * H.num * q.num) = (H.den : Int) * (q.den : Int) + 4 * H.num * q.num := by omega
    have h3 : (-1 : Int) * ((H.den : Int) * (rm.den : Int)) = -((H.den : Int) * (rm.den : Int)) := by omega
    have h4 : (-1 : Int) * (4 * H.num * q.num) = -(4 * H.num * q.num) := by omega
    rw [h3, h4, h1, h2] at hres
    exact hres

/-- **Congruent-Number Square-AP Horizon Theorem (Converse Direction):**
Given `a, b : RatQ` with `a² = 1 - 4Hq` and `b² = 1 + 4Hq` (`H ≠ 0`), ALL FOUR horizon roots
`r₊ = (1 - a)/(2H)`, `r_c = (1 + a)/(2H)`, `r₋ = (-1 + b)/(2H)`, `r_{--} = (-1 - b)/(2H)`
are rational solutions of `P₁(r) = 0` and `P₂(r) = 0` respectively! -/
theorem four_rational_roots_of_congruent_square_ap (H q a b : RatQ) (hH : H.num ≠ 0)
    (ha : eqv (sq a) (sub one (mul (mul (ofInt 4) H) q)))
    (hb : eqv (sq b) (add one (mul (mul (ofInt 4) H) q))) :
    let twoH := mul (ofInt 2) H
    have h2H : twoH.num ≠ 0 := by unfold twoH mul ofInt; dsimp only; omega
    let inv2H := inv twoH h2H
    let rp := mul (sub one a) inv2H
    let rc := mul (add one a) inv2H
    let rm := mul (add (neg one) b) inv2H
    let rmm := mul (sub (neg one) b) inv2H
    eqv (add (sub (mul H (sq rp)) rp) q) zero ∧
    eqv (add (sub (mul H (sq rc)) rc) q) zero ∧
    eqv (sub (add (mul H (sq rm)) rm) q) zero ∧
    eqv (sub (add (mul H (sq rmm)) rmm) q) zero := by
  intro twoH h2H inv2H rp rc rm rmm
  -- Helper: if (2*H*r - s)^2 = 1 - s*(4*H*q) for s ∈ {1, -1}, then H*r^2 - s*r + s*q = 0!
  have hConv : ∀ (s : Int) (t : RatQ), (s = 1 ∨ s = -1) →
      eqv (sq t) (sub one (mul (ofInt s) (mul (mul (ofInt 4) H) q))) →
      let r := mul (add (ofInt s) t) inv2H
      eqv (add (sub (mul H (sq r)) (mul (ofInt s) r)) (mul (ofInt s) q)) zero := by
    intro s t hs hsq r
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
    have hi2H := mul_inv_cancel twoH h2H
    -- First show 2*H*r = s + t, i.e., 2*H*r - s = t
    have h2Hr : eqv (mul twoH r) (add (ofInt s) t) := by
      let st := add (ofInt s) t
      change eqv (mul twoH (mul st inv2H)) st
      dsimp only [eqv, mul, one, ofInt, denInt] at hi2H ⊢
      simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul] at hi2H ⊢
      have hlhs : twoH.num * (st.num * inv2H.num) * st.den =
          (twoH.num * inv2H.num) * (st.num * st.den) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [hlhs, hi2H]
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rfl
    -- Now clear denominators: 4 * H * (H r^2 - s r + s q) = (2 H r - s)^2 - (1 - 4 s H q) = t^2 - (1 - 4 s H q) = 0!
    rw [eqv_zero_iff]
    have h4H_ne : 4 * H.num * (H.den : Int) ≠ 0 := by
      have hd : (H.den : Int) ≠ 0 := Int.ne_of_gt (ofNat_pos_of_pos H.den_pos)
      exact Int.mul_ne_zero (by omega) hd
    dsimp only [eqv, add, sub, neg, mul, sq, twoH, ofInt, one, denInt] at h2Hr hsq ⊢
    simp only [Nat.one_mul, Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul] at h2Hr hsq ⊢
    have hden_ne : ((t.den : Int) * (t.den : Int)) * (4 * H.num * (H.den : Int)) ≠ 0 := by
      have ht : (t.den : Int) ≠ 0 := Int.ne_of_gt (ofNat_pos_of_pos t.den_pos)
      exact Int.mul_ne_zero (Int.mul_ne_zero ht ht) h4H_ne
    apply int_eq_of_mul_eq_mul_right _ hden_ne
    rw [Int.zero_mul]
    generalize (H.num : Int) = hn at h2Hr hsq ⊢
    generalize (H.den : Int) = hd at h2Hr hsq ⊢
    generalize (q.num : Int) = qn at hsq ⊢
    generalize (q.den : Int) = qd at hsq ⊢
    generalize (t.num : Int) = tn at h2Hr hsq ⊢
    generalize (t.den : Int) = td at h2Hr hsq ⊢
    generalize (r.num : Int) = rn at h2Hr ⊢
    generalize (r.den : Int) = rd at h2Hr ⊢
    have hlin : 2 * hn * rn * td - s * hd * rd * td = tn * hd * rd := by
      rw [Int.add_mul] at h2Hr
      have a1 : s * td * (hd * rd) = s * hd * rd * td := by simp only [Int.mul_comm, Int.mul_left_comm]
      have a2 : tn * (hd * rd) = tn * hd * rd := by simp only [Int.mul_assoc]
      omega
    have hlin2 : (2 * hn * rn * td - s * hd * rd * td) * (2 * hn * rn * td - s * hd * rd * td) * (hd * qd * rd) =
        (tn * tn * (hd * qd)) * (hd * hd * rd * rd * rd) := by
      rw [hlin]
      simp only [Int.mul_left_comm, Int.mul_assoc]
    rw [hsq] at hlin2
    have hexp1 :
        (2 * hn * rn * td - s * hd * rd * td) * (2 * hn * rn * td - s * hd * rd * td) * (hd * qd * rd) -
        (hd * qd + -(s * (4 * hn * qn))) * (td * td) * (hd * hd * rd * rd * rd) =
        ((hn * (rn * rn) * rd + -(s * rn) * (hd * (rd * rd))) * qd + s * qn * (hd * (rd * rd) * rd)) *
          (td * td * (4 * hn * hd)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c4 : (2 : Int) * 2 = 4 := rfl
      have k1 : 2 * hn * rn * td * (2 * hn * rn * td) = 4 * (hn * hn * rn * rn * td * td) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, c4]
      have k2 : 2 * hn * rn * td * (s * hd * rd * td) = 2 * (s * hn * rn * hd * rd * td * td) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      have k3 : s * hd * rd * td * (2 * hn * rn * td) = 2 * (s * hn * rn * hd * rd * td * td) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      have k4 : s * hd * rd * td * (s * hd * rd * td) = hd * hd * rd * rd * td * td := by
        have : s * hd * rd * td * (s * hd * rd * td) = (s * s) * (hd * hd * rd * rd * td * td) := by
          simp only [Int.mul_left_comm, Int.mul_assoc]
        rw [this, hs2, Int.one_mul]
      rw [k1, k2, k3, k4]
      simp only [Int.sub_mul, Int.add_mul, Int.neg_mul]
      have w1 : 4 * (hn * hn * rn * rn * td * td) * (hd * qd * rd) =
          hn * (rn * rn) * rd * qd * (td * td * (4 * hn * hd)) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      have w2 : 2 * (s * hn * rn * hd * rd * td * td) * (hd * qd * rd) =
          2 * (s * hn * rn * hd * hd * rd * rd * qd * td * td) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      have w2b : s * rn * (hd * (rd * rd)) * qd * (td * td * (4 * hn * hd)) =
          4 * (s * hn * rn * hd * hd * rd * rd * qd * td * td) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      have w3 : hd * hd * rd * rd * td * td * (hd * qd * rd) =
          hd * qd * (td * td) * (hd * hd * rd * rd * rd) := by
        simp only [Int.mul_left_comm, Int.mul_assoc]
      have w4 : s * (4 * hn * qn) * (td * td) * (hd * hd * rd * rd * rd) =
          s * qn * (hd * (rd * rd) * rd) * (td * td * (4 * hn * hd)) := by
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [w1, w2, w2b, w3, w4]; omega
    omega
  -- Instantiate hConv for (1, -a), (1, a), (-1, b), (-1, -b)
  have hsq_neg : ∀ x : RatQ, eqv (sq (neg x)) (sq x) := by
    intro x; unfold eqv sq neg mul denInt; dsimp only; rw [Int.neg_mul_neg]
  have h1a : eqv (sq (neg a)) (sub one (mul (ofInt 1) (mul (mul (ofInt 4) H) q))) := by
    apply eqv_trans (hsq_neg a)
    dsimp only [eqv, sub, add, neg, mul, one, ofInt, denInt] at ha ⊢
    simp only [Nat.one_mul, Int.one_mul] at ha ⊢; exact ha
  have h1b : eqv (sq a) (sub one (mul (ofInt 1) (mul (mul (ofInt 4) H) q))) := by
    dsimp only [eqv, sub, add, neg, mul, one, ofInt, denInt] at ha ⊢
    simp only [Nat.one_mul, Int.one_mul] at ha ⊢; exact ha
  have h2a : eqv (sq b) (sub one (mul (ofInt (-1)) (mul (mul (ofInt 4) H) q))) := by
    dsimp only [eqv, sub, add, neg, mul, one, ofInt, denInt] at hb ⊢
    simp only [Nat.one_mul] at hb ⊢
    have : -((-1 : Int) * (4 * H.num * q.num)) = 4 * H.num * q.num := by omega
    rw [this]; exact hb
  have h2b : eqv (sq (neg b)) (sub one (mul (ofInt (-1)) (mul (mul (ofInt 4) H) q))) :=
    eqv_trans (hsq_neg b) h2a
  have c1 := hConv 1 (neg a) (Or.inl rfl) h1a
  have c2 := hConv 1 a (Or.inl rfl) h1b
  have c3 := hConv (-1) b (Or.inr rfl) h2a
  have c4 := hConv (-1) (neg b) (Or.inr rfl) h2b
  -- Match signs of `1 * x = x` and `(-1) * x = -x`
  have hnorm1 : ∀ x : RatQ, eqv (add (sub (mul H (sq x)) (mul (ofInt 1) x)) (mul (ofInt 1) q)) zero →
      eqv (add (sub (mul H (sq x)) x) q) zero := by
    intro x hx; rw [eqv_zero_iff] at hx ⊢
    dsimp only [add, sub, neg, mul, sq, ofInt, denInt] at hx ⊢
    simp only [Nat.one_mul, Int.one_mul] at hx ⊢; exact hx
  have hnormM : ∀ x : RatQ, eqv (add (sub (mul H (sq x)) (mul (ofInt (-1)) x)) (mul (ofInt (-1)) q)) zero →
      eqv (sub (add (mul H (sq x)) x) q) zero := by
    intro x hx; rw [eqv_zero_iff] at hx ⊢
    dsimp only [add, sub, neg, mul, sq, ofInt, denInt] at hx ⊢
    simp only [Nat.one_mul] at hx ⊢
    have e1 : -((-1 : Int) * x.num) = x.num := by omega
    have e2 : (-1 : Int) * q.num = -q.num := by omega
    rw [e1, e2] at hx; exact hx
  exact ⟨hnorm1 rp c1, hnorm1 rc c2, hnormM rm c3, hnormM rmm c4⟩

/-- **Complete Characterization (`Congruent-Number Square-AP <-> 4 Rational Kottler Horizons`):** -/
theorem congruent_square_ap_iff_four_rational_roots (H q : RatQ) (hH : H.num ≠ 0) :
    (∃ rp rm : RatQ,
      eqv (add (sub (mul H (sq rp)) rp) q) zero ∧
      eqv (sub (add (mul H (sq rm)) rm) q) zero) ↔
    (∃ a b : RatQ,
      eqv (sq a) (sub one (mul (mul (ofInt 4) H) q)) ∧
      eqv (sq b) (add one (mul (mul (ofInt 4) H) q))) := by
  constructor
  · rintro ⟨rp, rm, hp, hm⟩
    exact ⟨_, _, congruent_square_ap_of_rational_roots H q rp rm hp hm⟩
  · rintro ⟨a, b, ha, hb⟩
    have h4 := four_rational_roots_of_congruent_square_ap H q a b hH ha hb
    exact ⟨_, _, h4.1, h4.2.2.1⟩

/-- **Congruent-Number Pythagorean Parametrization (`∀ u v : Int`):**
For ANY integers `u, v`, setting `N = u² + v²`, `t = 4 u v (u² - v²)`,
`N² - t = (u² - 2 u v - v²)²` AND `N² + t = (u² + 2 u v - v²)²`! -/
theorem congruent_pythagorean_parametrization (u v : Int) :
    let N := u * u + v * v
    let t := 4 * u * v * (u * u - v * v)
    N * N - t = (u * u - 2 * u * v - v * v) * (u * u - 2 * u * v - v * v) ∧
    N * N + t = (u * u + 2 * u * v - v * v) * (u * u + 2 * u * v - v * v) := by
  intro N t
  have h1 : N * N = (u * u) * (u * u) + 2 * (u * u) * (v * v) + (v * v) * (v * v) := by
    unfold N; rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c : v * v * (u * u) = u * u * (v * v) := Int.mul_comm _ _
    have a2 : 2 * (u * u) * (v * v) = 2 * ((u * u) * (v * v)) := Int.mul_assoc 2 _ _
    omega
  have ht : t = 4 * (u * u * u * v) - 4 * (u * v * v * v) := by
    unfold t; rw [Int.mul_sub]
    have a : 4 * u * v * (u * u) = 4 * (u * u * u * v) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    have b : 4 * u * v * (v * v) = 4 * (u * v * v * v) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    rw [a, b]
  have hsq : ∀ s : Int, (s = 2 ∨ s = -2) →
      (u * u + s * u * v - v * v) * (u * u + s * u * v - v * v) =
      (u * u) * (u * u) + 2 * (u * u) * (v * v) + (v * v) * (v * v) +
      2 * s * (u * u * u * v) - 2 * s * (u * v * v * v) := by
    intro s hs
    have hs2 : s * s = 4 := by rcases hs with rfl | rfl <;> rfl
    rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        Int.mul_add, Int.mul_add, Int.mul_add]
    have m1 : u * u * (s * u * v) = s * (u * u * u * v) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have m2 : s * u * v * (u * u) = s * (u * u * u * v) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have m3 : s * u * v * (s * u * v) = 4 * (u * u * (v * v)) := by
      have : s * u * v * (s * u * v) = (s * s) * (u * u * (v * v)) := by
        simp only [Int.mul_left_comm, Int.mul_assoc]
      rw [this, hs2]
    have m5 : v * v * (u * u) = u * u * (v * v) := Int.mul_comm _ _
    have m6 : s * u * v * (v * v) = s * (u * v * v * v) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have m7 : v * v * (s * u * v) = s * (u * v * v * v) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have a2 : 2 * (u * u) * (v * v) = 2 * ((u * u) * (v * v)) := Int.mul_assoc 2 _ _
    have a2s1 : 2 * s * (u * u * u * v) = 2 * (s * (u * u * u * v)) := Int.mul_assoc 2 s _
    have a2s2 : 2 * s * (u * v * v * v) = 2 * (s * (u * v * v * v)) := Int.mul_assoc 2 s _
    rw [m1, m2, m3, m5, m6, m7, a2, a2s1, a2s2]; omega
  constructor
  · have hm := hsq (-2) (Or.inr rfl)
    have heq : u * u - 2 * u * v - v * v = u * u + (-2) * u * v - v * v := by
      rw [Int.neg_mul, Int.neg_mul]; omega
    rw [heq, hm, h1, ht]; omega
  · have hp := hsq 2 (Or.inl rfl)
    rw [hp, h1, ht]; omega

/-- **Minimal Congruent-Number 4-Root Lukewarm Kottler Witness (`u = 2, v = 1`):**
`H = 6/25, q = 1, 4Hq = 24/25`, four rational horizons `{-5, 5/6, 5/3, 5/2}`,
exact rational tortoise residues `{+125/84, -125/84, +125/12, -125/12}`,
pairwise cancellation on both factors, and exact `7 : 1` surface-gravity ratio. -/
theorem kottler_congruent_minimal_witness :
    let H := frac 6 25 (by omega)
    let q := one
    let rmm := ofInt (-5)
    let rm := frac 5 6 (by omega)
    let rp := frac 5 3 (by omega)
    let rc := frac 5 2 (by omega)
    let p1 := fun r => add (sub (mul H (sq r)) r) q
    let p2 := fun r => sub (add (mul H (sq r)) r) q
    -- Cleared derivative check: r³ · f_K'(r) = 2 q r - 2 q² - 2 H² r⁴
    let fKprimeEq := fun r d =>
      let r2 := sq r
      let r3 := mul r2 r
      let r4 := sq r2
      eqv (mul d r3) (sub (sub (mul (mul (ofInt 2) q) r) (mul (ofInt 2) (sq q)))
                          (mul (mul (ofInt 2) (sq H)) r4))
    eqv (p1 rp) zero ∧ eqv (p1 rc) zero ∧
    eqv (p2 rm) zero ∧ eqv (p2 rmm) zero ∧
    fKprimeEq rp (frac 12 125 (by omega)) ∧
    fKprimeEq rc (frac (-12) 125 (by omega)) ∧
    fKprimeEq rm (frac (-84) 125 (by omega)) ∧
    fKprimeEq rmm (frac 84 125 (by omega)) ∧
    eqv (add (frac 125 12 (by omega)) (frac (-125) 12 (by omega))) zero ∧
    eqv (add (frac (-125) 84 (by omega)) (frac 125 84 (by omega))) zero := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Pillar1_EulerianKottlerCongruent

-- ============================================================================
-- SECTION 2 (PILLAR 2): OCTONIONIC `J₃(𝕆)` GLENNIE `4/27` & `J₂(𝕆)` CLIFFORD
-- BLINDNESS (PURE `Init` CAYLEY-DICKSON + 16x16 CLIFFORD EMBEDDING)
-- ============================================================================

namespace Pillar2_OctonionicGlennieClifford

open RatQ

/-- Integer quaternions `ℍ_ℤ`. -/
structure Quat where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
deriving DecidableEq

namespace Quat

def zero : Quat := ⟨0, 0, 0, 0⟩
def one : Quat := ⟨1, 0, 0, 0⟩
def qi : Quat := ⟨0, 1, 0, 0⟩
def qj : Quat := ⟨0, 0, 1, 0⟩
def qk : Quat := ⟨0, 0, 0, 1⟩

def add (a b : Quat) : Quat := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
def neg (a : Quat) : Quat := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
def sub (a b : Quat) : Quat := add a (neg b)
def smul (s : Int) (a : Quat) : Quat := ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3⟩
def conj (a : Quat) : Quat := ⟨a.c0, -a.c1, -a.c2, -a.c3⟩
def dot (a b : Quat) : Int := a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3
def normSq (a : Quat) : Int := dot a a

def mul (a b : Quat) : Quat :=
  ⟨a.c0 * b.c0 - a.c1 * b.c1 - a.c2 * b.c2 - a.c3 * b.c3,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c3 - a.c3 * b.c2,
   a.c0 * b.c2 - a.c1 * b.c3 + a.c2 * b.c0 + a.c3 * b.c1,
   a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0⟩

@[ext]
theorem ext {a b : Quat} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; rfl

theorem add_comm (a b : Quat) : add a b = add b a := by
  ext <;> simp [add, Int.add_comm]

theorem add_assoc (a b c : Quat) : add (add a b) c = add a (add b c) := by
  ext <;> simp [add, Int.add_assoc]

theorem add_zero (a : Quat) : add a zero = a := by ext <;> simp [add, zero]
theorem zero_add (a : Quat) : add zero a = a := by ext <;> simp [add, zero]
theorem add_neg_cancel (a : Quat) : add a (neg a) = zero := by
  ext <;> (simp only [add, neg, zero]; omega)
theorem neg_add (a b : Quat) : neg (add a b) = add (neg a) (neg b) := by
  ext <;> (simp only [neg, add]; omega)
theorem neg_neg (a : Quat) : neg (neg a) = a := by ext <;> simp [neg]
theorem sub_eq_add_neg (a b : Quat) : sub a b = add a (neg b) := rfl

theorem conj_conj (a : Quat) : conj (conj a) = a := by ext <;> simp [conj]
theorem conj_add (a b : Quat) : conj (add a b) = add (conj a) (conj b) := by
  ext <;> simp only [conj, add] <;> omega
theorem conj_neg (a : Quat) : conj (neg a) = neg (conj a) := by
  ext <;> simp [conj, neg]
theorem conj_sub (a b : Quat) : conj (sub a b) = sub (conj a) (conj b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, conj_add, conj_neg]
theorem dot_symm (a b : Quat) : dot a b = dot b a := by
  unfold dot; simp only [Int.mul_comm]
theorem dot_conj (a b : Quat) : dot (conj a) (conj b) = dot a b := by
  unfold dot conj; dsimp only; simp only [Int.neg_mul_neg]
theorem smul_add (s : Int) (a b : Quat) : smul s (add a b) = add (smul s a) (smul s b) := by
  ext <;> simp [smul, add, Int.mul_add]
theorem add_smul (s t : Int) (a : Quat) : smul (s + t) a = add (smul s a) (smul t a) := by
  ext <;> simp [smul, add, Int.add_mul]
theorem smul_mul_left (s : Int) (a b : Quat) : mul (smul s a) b = smul s (mul a b) := by
  ext <;> simp only [mul, smul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
theorem smul_mul_right (s : Int) (a b : Quat) : mul a (smul s b) = smul s (mul a b) := by
  ext <;> simp only [mul, smul, Int.mul_add, Int.mul_sub, Int.mul_left_comm]
theorem mul_one (a : Quat) : mul a one = a := by ext <;> simp [mul, one]
theorem one_mul (a : Quat) : mul one a = a := by ext <;> simp [mul, one]
theorem mul_add (a b c : Quat) : mul a (add b c) = add (mul a b) (mul a c) := by
  ext <;> simp only [mul, add, Int.mul_add] <;> omega
theorem add_mul (a b c : Quat) : mul (add a b) c = add (mul a c) (mul b c) := by
  ext <;> simp only [mul, add, Int.add_mul] <;> omega
theorem neg_mul (a b : Quat) : mul (neg a) b = neg (mul a b) := by
  ext <;> simp only [mul, neg, Int.neg_mul] <;> omega
theorem mul_neg (a b : Quat) : mul a (neg b) = neg (mul a b) := by
  ext <;> simp only [mul, neg, Int.mul_neg] <;> omega
theorem mul_sub (a b c : Quat) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg]
theorem sub_mul (a b c : Quat) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_mul, neg_mul]

theorem conj_mul (a b : Quat) : conj (mul a b) = mul (conj b) (conj a) := by
  ext <;> simp only [conj, mul, Int.mul_neg, Int.mul_comm] <;> omega

theorem mul_assoc (a b c : Quat) : mul (mul a b) c = mul a (mul b c) := by
  ext <;>
    simp only [mul, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc] <;>
    omega

/-- Polarized quaternion norm identity: `p * q̄ + q * p̄ = (2 ⟨p, q⟩) • 1`. -/
theorem polarized_right (p q : Quat) :
    add (mul p (conj q)) (mul q (conj p)) = smul (2 * dot p q) one := by
  ext <;> simp only [add, mul, conj, smul, dot, one, Int.mul_neg, Int.mul_comm] <;> omega

/-- Polarized left quaternion norm identity: `p̄ * q + q̄ * p = (2 ⟨p, q⟩) • 1`. -/
theorem polarized_left (p q : Quat) :
    add (mul (conj p) q) (mul (conj q) p) = smul (2 * dot p q) one := by
  have h := polarized_right (conj p) (conj q)
  rw [conj_conj, conj_conj, dot_conj] at h
  exact h

/-- Euler 4-square identity `N(ab) = N(a) N(b)` proved cleanly from `polarized_right` + `mul_assoc`! -/
theorem normSq_mul (a b : Quat) : normSq (mul a b) = normSq a * normSq b := by
  have h1 : mul (mul a b) (conj (mul a b)) = smul (normSq (mul a b)) one := by
    have hp := polarized_right (mul a b) (mul a b)
    have h2 : ∀ x : Quat, add x x = smul 2 x := by intro x; ext <;> simp [add, smul] <;> omega
    rw [h2] at hp
    ext
    · have h0 := congrArg Quat.c0 hp; simp [smul, one, normSq] at h0 ⊢; omega
    · have h1 := congrArg Quat.c1 hp; simp [smul, one] at h1 ⊢; omega
    · have h2' := congrArg Quat.c2 hp; simp [smul, one] at h2' ⊢; omega
    · have h3 := congrArg Quat.c3 hp; simp [smul, one] at h3 ⊢; omega
  have hself : ∀ x : Quat, mul x (conj x) = smul (normSq x) one := by
    intro x
    have hp := polarized_right x x
    ext
    · have h0 := congrArg Quat.c0 hp; simp [add, smul, one, normSq] at h0 ⊢; omega
    · have h1 := congrArg Quat.c1 hp; simp [add, smul, one] at h1 ⊢; omega
    · have h2' := congrArg Quat.c2 hp; simp [add, smul, one] at h2' ⊢; omega
    · have h3 := congrArg Quat.c3 hp; simp [add, smul, one] at h3 ⊢; omega
  have h2 : mul (mul a b) (conj (mul a b)) = smul (normSq a * normSq b) one := by
    rw [conj_mul, mul_assoc, ← mul_assoc b (conj b) (conj a), hself b,
        smul_mul_left, one_mul, smul_mul_right, hself a]
    ext <;> simp [smul, one, Int.mul_comm]
  have h0 := congrArg Quat.c0 (h1.symm.trans h2)
  simpa [smul, one] using h0

theorem dot_re_mul (a b : Quat) : (mul a (conj b)).c0 = dot a b := by
  simp only [mul, conj, dot, Int.mul_neg]; omega

end Quat

/-- Integer octonions `𝕆_ℤ = ℍ_ℤ × ℍ_ℤ` via Cayley-Dickson doubling:
`(a, b)(c, d) = (a c - d̄ b, d a + b c̄)`.
Basis `e0..e7` satisfies exact Fano triples `(1,2,3),(1,4,5),(2,4,6),(3,4,7),(1,7,6),(2,5,7),(3,6,5)`. -/
structure Oct where
  lo : Quat
  hi : Quat
deriving DecidableEq

namespace Oct

def zero : Oct := ⟨Quat.zero, Quat.zero⟩
def e0 : Oct := ⟨Quat.one, Quat.zero⟩
def e1 : Oct := ⟨Quat.qi, Quat.zero⟩
def e2 : Oct := ⟨Quat.qj, Quat.zero⟩
def e3 : Oct := ⟨Quat.qk, Quat.zero⟩
def e4 : Oct := ⟨Quat.zero, Quat.one⟩
def e5 : Oct := ⟨Quat.zero, Quat.qi⟩
def e6 : Oct := ⟨Quat.zero, Quat.qj⟩
def e7 : Oct := ⟨Quat.zero, Quat.qk⟩

def add (x y : Oct) : Oct := ⟨Quat.add x.lo y.lo, Quat.add x.hi y.hi⟩
def neg (x : Oct) : Oct := ⟨Quat.neg x.lo, Quat.neg x.hi⟩
def sub (x y : Oct) : Oct := add x (neg y)
def smul (s : Int) (x : Oct) : Oct := ⟨Quat.smul s x.lo, Quat.smul s x.hi⟩
def conj (x : Oct) : Oct := ⟨Quat.conj x.lo, Quat.neg x.hi⟩
def dot (x y : Oct) : Int := Quat.dot x.lo y.lo + Quat.dot x.hi y.hi
def normSq (x : Oct) : Int := dot x x

def mul (x y : Oct) : Oct :=
  ⟨Quat.sub (Quat.mul x.lo y.lo) (Quat.mul (Quat.conj y.hi) x.hi),
   Quat.add (Quat.mul y.hi x.lo) (Quat.mul x.hi (Quat.conj y.lo))⟩

theorem ext {x y : Oct} (h1 : x.lo = y.lo) (h2 : x.hi = y.hi) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

/-- Exact verification of all 7 Fano triples `(1,2,3),(1,4,5),(2,4,6),(3,4,7),(1,7,6),(2,5,7),(3,6,5)`. -/
theorem fano_triples_exact :
    mul e1 e2 = e3 ∧ mul e1 e4 = e5 ∧ mul e2 e4 = e6 ∧ mul e3 e4 = e7 ∧
    mul e1 e7 = e6 ∧ mul e2 e5 = e7 ∧ mul e3 e6 = e5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-associativity witness in `𝕆_ℤ`: `(e₁ e₂) e₄ = e₇ ≠ -e₇ = e₁ (e₂ e₄)`. -/
theorem nonassoc_witness : mul (mul e1 e2) e4 = e7 ∧ mul e1 (mul e2 e4) = neg e7 :=
  ⟨rfl, rfl⟩

theorem conj_conj (x : Oct) : conj (conj x) = x := by
  apply Oct.ext; exact Quat.conj_conj _; exact Quat.neg_neg _

theorem dot_symm (x y : Oct) : dot x y = dot y x := by
  unfold dot; rw [Quat.dot_symm x.lo, Quat.dot_symm x.hi]

theorem dot_conj (x y : Oct) : dot (conj x) (conj y) = dot x y := by
  unfold dot conj; dsimp only
  rw [Quat.dot_conj]
  have hn : Quat.dot (Quat.neg x.hi) (Quat.neg y.hi) = Quat.dot x.hi y.hi := by
    unfold Quat.dot Quat.neg; dsimp only; simp only [Int.neg_mul_neg]
  rw [hn]

theorem conj_mul (x y : Oct) : conj (mul x y) = mul (conj y) (conj x) := by
  apply Oct.ext
  · simp only [conj, mul, Quat.conj_sub, Quat.conj_mul, Quat.conj_conj, Quat.conj_neg, Quat.neg_mul, Quat.mul_neg, Quat.neg_neg]
  · simp only [conj, mul, Quat.neg_add, Quat.neg_mul, Quat.mul_neg, Quat.conj_conj, Quat.add_comm]

theorem mul_add (x y z : Oct) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply Oct.ext
  · simp only [mul, add, Quat.mul_add, Quat.conj_add, Quat.add_mul]
    ext <;> simp [Quat.add, Quat.sub, Quat.neg] <;> omega
  · simp only [mul, add, Quat.add_mul, Quat.conj_add, Quat.mul_add]
    ext <;> simp [Quat.add] <;> omega

theorem add_mul (x y z : Oct) : mul (add x y) z = add (mul x z) (mul y z) := by
  apply Oct.ext
  · simp only [mul, add, Quat.add_mul, Quat.mul_add]
    ext <;> simp [Quat.add, Quat.sub, Quat.neg] <;> omega
  · simp only [mul, add, Quat.mul_add, Quat.add_mul]
    ext <;> simp [Quat.add] <;> omega

theorem smul_mul_left (s : Int) (x y : Oct) : mul (smul s x) y = smul s (mul x y) := by
  apply Oct.ext
  · simp only [mul, smul, Quat.smul_mul_left, Quat.smul_mul_right]
    ext <;> simp [Quat.sub, Quat.add, Quat.neg, Quat.smul, Int.mul_add, Int.mul_neg]
  · simp only [mul, smul, Quat.smul_mul_left, Quat.smul_mul_right, Quat.smul_add]

theorem smul_mul_right (s : Int) (x y : Oct) : mul x (smul s y) = smul s (mul x y) := by
  have hconj_s : ∀ q : Quat, Quat.conj (Quat.smul s q) = Quat.smul s (Quat.conj q) := by
    intro q; ext <;> simp [Quat.conj, Quat.smul, Int.mul_neg]
  apply Oct.ext
  · simp only [mul, smul, hconj_s, Quat.smul_mul_left, Quat.smul_mul_right]
    ext <;> simp [Quat.sub, Quat.add, Quat.neg, Quat.smul, Int.mul_add, Int.mul_neg]
  · simp only [mul, smul, hconj_s, Quat.smul_mul_left, Quat.smul_mul_right, Quat.smul_add]

/-- **Polarized Left Alternativity (`x(ȳz) + y(x̄z) = 2⟨x,y⟩ z`):**
Proved universally for ALL `x, y, z ∈ 𝕆_ℤ` via Cayley-Dickson quaternion algebra! -/
theorem polarized_alt_left (x y z : Oct) :
    add (mul x (mul (conj y) z)) (mul y (mul (conj x) z)) = smul (2 * dot x y) z := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨u, v⟩
  have hdot : 2 * dot ⟨a, b⟩ ⟨c, d⟩ = 2 * Quat.dot a c + 2 * Quat.dot b d := by
    unfold dot; dsimp only; omega
  apply Oct.ext
  · simp only [add, mul, conj, smul, hdot]
    have hterm : ∀ (p q r s : Quat),
        Quat.sub (Quat.mul p (Quat.sub (Quat.mul (Quat.conj r) u) (Quat.mul (Quat.conj v) (Quat.neg s))))
          (Quat.mul (Quat.conj (Quat.add (Quat.mul v (Quat.conj r)) (Quat.mul (Quat.neg s) (Quat.conj u)))) q) =
        Quat.add (Quat.add (Quat.mul (Quat.mul p (Quat.conj r)) u) (Quat.mul u (Quat.mul (Quat.conj s) q)))
          (Quat.sub (Quat.mul p (Quat.mul (Quat.conj v) s)) (Quat.mul r (Quat.mul (Quat.conj v) q))) := by
      intro p q r s
      rw [Quat.mul_neg, Quat.sub_eq_add_neg (Quat.mul (Quat.conj r) u), Quat.neg_neg, Quat.mul_add,
          Quat.conj_add, Quat.conj_mul, Quat.conj_mul, Quat.conj_conj, Quat.conj_conj,
          Quat.conj_neg, Quat.mul_neg, Quat.add_mul, Quat.neg_mul,
          Quat.sub_eq_add_neg, Quat.neg_add, Quat.neg_neg]
      rw [← Quat.mul_assoc p (Quat.conj r) u, Quat.mul_assoc r (Quat.conj v) q, Quat.mul_assoc u (Quat.conj s) q]
      ext <;> simp [Quat.add, Quat.sub, Quat.neg] <;> omega
    rw [hterm a b c d, hterm c d a b]
    have hcancel : ∀ (A1 A2 B1 B2 C1 C2 : Quat),
        Quat.add (Quat.add (Quat.add A1 B1) (Quat.sub C1 C2)) (Quat.add (Quat.add A2 B2) (Quat.sub C2 C1)) =
        Quat.add (Quat.add A1 A2) (Quat.add B1 B2) := by
      intro A1 A2 B1 B2 C1 C2; ext <;> simp [Quat.add, Quat.sub, Quat.neg] <;> omega
    rw [hcancel, ← Quat.add_mul, ← Quat.mul_add, Quat.polarized_right a c, Quat.polarized_left d b,
        Quat.dot_symm d b, Quat.smul_mul_left, Quat.one_mul, Quat.smul_mul_right, Quat.mul_one,
        ← Quat.add_smul]
  · simp only [add, mul, conj, smul, hdot]
    have hterm2 : ∀ (p q r s : Quat),
        Quat.add (Quat.mul (Quat.add (Quat.mul v (Quat.conj r)) (Quat.mul (Quat.neg s) (Quat.conj u))) p)
          (Quat.mul q (Quat.conj (Quat.sub (Quat.mul (Quat.conj r) u) (Quat.mul (Quat.conj v) (Quat.neg s))))) =
        Quat.add (Quat.add (Quat.mul v (Quat.mul (Quat.conj r) p)) (Quat.mul (Quat.mul q (Quat.conj s)) v))
          (Quat.sub (Quat.mul q (Quat.mul (Quat.conj u) r)) (Quat.mul s (Quat.mul (Quat.conj u) p))) := by
      intro p q r s
      rw [Quat.mul_neg, Quat.sub_eq_add_neg (Quat.mul (Quat.conj r) u), Quat.neg_neg, Quat.conj_add,
          Quat.conj_mul, Quat.conj_mul, Quat.conj_conj, Quat.conj_conj,
          Quat.add_mul, Quat.neg_mul, Quat.neg_mul, Quat.mul_add,
          Quat.mul_assoc v (Quat.conj r) p, ← Quat.mul_assoc q (Quat.conj s) v,
          Quat.mul_assoc s (Quat.conj u) p]
      ext <;> simp [Quat.add, Quat.sub, Quat.neg] <;> omega
    rw [hterm2 a b c d, hterm2 c d a b]
    have hcancel : ∀ (A1 A2 B1 B2 C1 C2 : Quat),
        Quat.add (Quat.add (Quat.add A1 B1) (Quat.sub C1 C2)) (Quat.add (Quat.add A2 B2) (Quat.sub C2 C1)) =
        Quat.add (Quat.add A1 A2) (Quat.add B1 B2) := by
      intro A1 A2 B1 B2 C1 C2; ext <;> simp [Quat.add, Quat.sub, Quat.neg] <;> omega
    rw [hcancel, ← Quat.mul_add, ← Quat.add_mul, Quat.polarized_left c a, Quat.polarized_right b d,
        Quat.dot_symm c a, Quat.smul_mul_right, Quat.mul_one, Quat.smul_mul_left, Quat.one_mul,
        ← Quat.add_smul]

/-- Conjugate form of polarized left alternativity: `x̄(yz) + ȳ(xz) = 2⟨x,y⟩ z`. -/
theorem polarized_alt_conj (x y z : Oct) :
    add (mul (conj x) (mul y z)) (mul (conj y) (mul x z)) = smul (2 * dot x y) z := by
  have h := polarized_alt_left (conj x) (conj y) z
  rw [conj_conj, conj_conj, dot_conj] at h
  exact h

/-- **Degen-Graves 8-Square Identity (`N(xy) = N(x) N(y)`):**
Proved cleanly from `polarized_alt_conj` and adjointness `⟨au, v⟩ = ⟨u, āv⟩`! -/
theorem normSq_mul (x y : Oct) : normSq (mul x y) = normSq x * normSq y := by
  have hself : ∀ a z : Oct, mul (conj a) (mul a z) = smul (normSq a) z := by
    intro a z
    have h := polarized_alt_conj a a z
    apply Oct.ext
    · ext
      · have h0 := congrArg (fun o => o.lo.c0) h; simp only [add, smul, normSq, Quat.add, Quat.smul, Int.mul_assoc] at h0 ⊢; omega
      · have h1 := congrArg (fun o => o.lo.c1) h; simp only [add, smul, normSq, Quat.add, Quat.smul, Int.mul_assoc] at h1 ⊢; omega
      · have h2 := congrArg (fun o => o.lo.c2) h; simp only [add, smul, normSq, Quat.add, Quat.smul, Int.mul_assoc] at h2 ⊢; omega
      · have h3 := congrArg (fun o => o.lo.c3) h; simp only [add, smul, normSq, Quat.add, Quat.smul, Int.mul_assoc] at h3 ⊢; omega
    · ext
      · have h0 := congrArg (fun o => o.hi.c0) h; simp only [add, smul, normSq, Quat.add, Quat.smul, Int.mul_assoc] at h0 ⊢; omega
      · have h1 := congrArg (fun o => o.hi.c1) h; simp only [add, smul, normSq, Quat.add, Quat.smul, Int.mul_assoc] at h1 ⊢; omega
      · have h2 := congrArg (fun o => o.hi.c2) h; simp only [add, smul, normSq, Quat.add, Quat.smul, Int.mul_assoc] at h2 ⊢; omega
      · have h3 := congrArg (fun o => o.hi.c3) h; simp only [add, smul, normSq, Quat.add, Quat.smul, Int.mul_assoc] at h3 ⊢; omega
  have hdot_left : ∀ a u v : Oct, dot (mul a u) v = dot u (mul (conj a) v) := by
    intro ⟨a1, a2⟩ ⟨u1, u2⟩ ⟨v1, v2⟩
    unfold dot mul conj; dsimp only
    unfold Quat.dot Quat.sub Quat.add Quat.neg Quat.mul Quat.conj; dsimp only
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg,
      Int.mul_comm, Int.mul_left_comm]
    omega
  have hstep : normSq (mul x y) = dot y (mul (conj x) (mul x y)) := hdot_left x y (mul x y)
  rw [hstep, hself x y]
  unfold normSq; unfold dot smul; dsimp only
  unfold Quat.dot Quat.smul; dsimp only
  simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Real part associativity in `𝕆_ℤ`: `Re((xy)z) = Re(x(yz))`. -/
theorem re_mul_assoc (x y z : Oct) : (mul (mul x y) z).lo.c0 = (mul x (mul y z)).lo.c0 := by
  rcases x with ⟨a1, a2⟩; rcases y with ⟨b1, b2⟩; rcases z with ⟨c1, c2⟩
  unfold mul; dsimp only
  unfold Quat.sub Quat.add Quat.neg Quat.mul Quat.conj; dsimp only
  simp only [Int.mul_add, Int.mul_sub, Int.mul_neg,
    Int.mul_comm, Int.mul_left_comm]
  omega

end Oct

-- ============================================================================
-- UNIVERSAL ASSOCIATIVE-RING GLENNIE SCALAR NULL THEOREM (`Q_assoc = 0`)
-- ============================================================================

/-- Minimal associative ring structure over `Init` (for universal Glennie vanishing). -/
class AssocRing (R : Type) where
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_add : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  mul_sub : ∀ a b c : R, mul a (sub b c) = sub (mul a b) (mul a c)

/-- **Universal Associative-Ring Glennie Scalar Null Theorem:**
In ANY associative ring `R` with an additive cyclic trace `tr : R → Int` (`tr(xy) = tr(yx)`),
the contracted Glennie scalar `Q_assoc(A, B, C) = tr(C · ((U_B U_A - U_A U_B) U_C (AB + BA)))`
vanishes IDENTICALLY! (With `P = C B A` and `Q = C A B`, the difference is
`tr(P Q Q + P P Q) - tr(Q Q P + Q P P) = 0` by cyclic trace!) -/
theorem glennie_assoc_scalar_Q_null {R : Type} [AssocRing R] (tr : R → Int)
    (htr_add : ∀ x y : R, tr (AssocRing.add x y) = tr x + tr y)
    (htr_sub : ∀ x y : R, tr (AssocRing.sub x y) = tr x - tr y)
    (htr_cyc : ∀ x y : R, tr (AssocRing.mul x y) = tr (AssocRing.mul y x))
    (A B C : R) :
    let m := AssocRing.mul
    let a := AssocRing.add
    let s := AssocRing.sub
    let U := fun x y => m (m x y) x
    let ab := a (m A B) (m B A)
    let ucab := U C ab
    tr (m C (s (U B (U A ucab)) (U A (U B ucab)))) = 0 := by
  intro m a s U ab ucab
  dsimp only [m, s]
  rw [AssocRing.mul_sub, htr_sub]
  -- Expand both terms into P = C*B*A, Q = C*A*B!
  let P := m (m C B) A
  let Q := m (m C A) B
  have h1 : AssocRing.mul C (U B (U A ucab)) = AssocRing.add (AssocRing.mul (AssocRing.mul P Q) Q) (AssocRing.mul (AssocRing.mul P P) Q) := by
    dsimp only [U, ucab, ab, P, Q, m, a]
    simp only [AssocRing.mul_add, AssocRing.add_mul, AssocRing.mul_assoc]
  have h2 : AssocRing.mul C (U A (U B ucab)) = AssocRing.add (AssocRing.mul (AssocRing.mul Q Q) P) (AssocRing.mul (AssocRing.mul Q P) P) := by
    dsimp only [U, ucab, ab, P, Q, m, a]
    simp only [AssocRing.mul_add, AssocRing.add_mul, AssocRing.mul_assoc]
  rw [h1, h2, htr_add, htr_add]
  have c1 : tr (AssocRing.mul (AssocRing.mul P Q) Q) = tr (AssocRing.mul (AssocRing.mul Q Q) P) := by
    rw [AssocRing.mul_assoc P Q Q, htr_cyc P (AssocRing.mul Q Q)]
  have c2 : tr (AssocRing.mul (AssocRing.mul P P) Q) = tr (AssocRing.mul (AssocRing.mul Q P) P) := by
    rw [htr_cyc (AssocRing.mul P P) Q, ← AssocRing.mul_assoc Q P P]
  rw [c1, c2]; omega

-- ============================================================================
-- 16x16 INTEGER MATRIX RING `Mat16` AND FAITHFUL CLIFFORD EMBEDDING OF `J₂(𝕆)`
-- ============================================================================

/-- `16 × 16` integer matrices `M₁₆(ℤ)`. -/
abbrev Mat16 := Fin 16 → Fin 16 → Int

def sumFin16 (f : Fin 16 → Int) : Int :=
  f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
  f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
  f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ + f ⟨11, by omega⟩ +
  f ⟨12, by omega⟩ + f ⟨13, by omega⟩ + f ⟨14, by omega⟩ + f ⟨15, by omega⟩

theorem sumFin16_add (f g : Fin 16 → Int) :
    sumFin16 (fun i => f i + g i) = sumFin16 f + sumFin16 g := by
  unfold sumFin16; dsimp only; omega

theorem sumFin16_sub (f g : Fin 16 → Int) :
    sumFin16 (fun i => f i - g i) = sumFin16 f - sumFin16 g := by
  unfold sumFin16; dsimp only; omega

theorem sumFin16_mul_left (c : Int) (f : Fin 16 → Int) :
    sumFin16 (fun i => c * f i) = c * sumFin16 f := by
  unfold sumFin16; simp only [Int.mul_add]

theorem sumFin16_mul_right (f : Fin 16 → Int) (c : Int) :
    sumFin16 (fun i => f i * c) = sumFin16 f * c := by
  unfold sumFin16; simp only [Int.add_mul]

theorem sumFin16_swap (F : Fin 16 → Fin 16 → Int) :
    sumFin16 (fun i => sumFin16 (fun j => F i j)) =
    sumFin16 (fun j => sumFin16 (fun i => F i j)) := by
  unfold sumFin16; dsimp only; omega

def mat16Add (A B : Mat16) : Mat16 := fun i j => A i j + B i j
def mat16Sub (A B : Mat16) : Mat16 := fun i j => A i j - B i j
def mat16Smul (c : Int) (A : Mat16) : Mat16 := fun i j => c * A i j
def mat16Mul (A B : Mat16) : Mat16 := fun i j => sumFin16 (fun k => A i k * B k j)
def mat16Id : Mat16 := fun i j => if i = j then 1 else 0
def mat16Trace (A : Mat16) : Int := sumFin16 (fun i => A i i)

theorem mat16_mul_assoc (A B C : Mat16) :
    mat16Mul (mat16Mul A B) C = mat16Mul A (mat16Mul B C) := by
  funext i j
  unfold mat16Mul
  have hL : sumFin16 (fun k => sumFin16 (fun m => A i m * B m k) * C k j) =
      sumFin16 (fun k => sumFin16 (fun m => A i m * (B m k * C k j))) := by
    congr 1; funext k
    rw [← sumFin16_mul_right]
    congr 1; funext m; exact Int.mul_assoc _ _ _
  have hR : sumFin16 (fun m => A i m * sumFin16 (fun k => B m k * C k j)) =
      sumFin16 (fun m => sumFin16 (fun k => A i m * (B m k * C k j))) := by
    congr 1; funext m; rw [← sumFin16_mul_left]
  rw [hL, hR, sumFin16_swap]

theorem mat16_mul_add (A B C : Mat16) :
    mat16Mul A (mat16Add B C) = mat16Add (mat16Mul A B) (mat16Mul A C) := by
  funext i j; unfold mat16Mul mat16Add
  rw [← sumFin16_add]; congr 1; funext k; exact Int.mul_add _ _ _

theorem mat16_add_mul (A B C : Mat16) :
    mat16Mul (mat16Add A B) C = mat16Add (mat16Mul A C) (mat16Mul B C) := by
  funext i j; unfold mat16Mul mat16Add
  rw [← sumFin16_add]; congr 1; funext k; exact Int.add_mul _ _ _

theorem mat16_mul_sub (A B C : Mat16) :
    mat16Mul A (mat16Sub B C) = mat16Sub (mat16Mul A B) (mat16Mul A C) := by
  funext i j; unfold mat16Mul mat16Sub
  rw [← sumFin16_sub]; congr 1; funext k; exact Int.mul_sub _ _ _

theorem mat16_trace_add (A B : Mat16) :
    mat16Trace (mat16Add A B) = mat16Trace A + mat16Trace B := sumFin16_add _ _

theorem mat16_trace_sub (A B : Mat16) :
    mat16Trace (mat16Sub A B) = mat16Trace A - mat16Trace B := sumFin16_sub _ _

theorem mat16_trace_mul_comm (A B : Mat16) :
    mat16Trace (mat16Mul A B) = mat16Trace (mat16Mul B A) := by
  unfold mat16Trace mat16Mul
  rw [sumFin16_swap]
  congr 1; funext i; congr 1; funext j; exact Int.mul_comm _ _

instance : AssocRing Mat16 where
  add := mat16Add
  sub := mat16Sub
  mul := mat16Mul
  mul_assoc := mat16_mul_assoc
  mul_add := mat16_mul_add
  add_mul := mat16_add_mul
  mul_sub := mat16_mul_sub

/-- Coordinate map `Oct × Oct ↔ (Fin 16 → Int)`. -/
def octCoord (x : Oct) : Fin 8 → Int
  | ⟨0, _⟩ => x.lo.c0
  | ⟨1, _⟩ => x.lo.c1
  | ⟨2, _⟩ => x.lo.c2
  | ⟨3, _⟩ => x.lo.c3
  | ⟨4, _⟩ => x.hi.c0
  | ⟨5, _⟩ => x.hi.c1
  | ⟨6, _⟩ => x.hi.c2
  | ⟨7, _⟩ => x.hi.c3

def octBasis : Fin 8 → Oct
  | ⟨0, _⟩ => Oct.e0
  | ⟨1, _⟩ => Oct.e1
  | ⟨2, _⟩ => Oct.e2
  | ⟨3, _⟩ => Oct.e3
  | ⟨4, _⟩ => Oct.e4
  | ⟨5, _⟩ => Oct.e5
  | ⟨6, _⟩ => Oct.e6
  | ⟨7, _⟩ => Oct.e7

def toVec16 (u v : Oct) (i : Fin 16) : Int :=
  if h : i.val < 8 then octCoord u ⟨i.val, h⟩
  else octCoord v ⟨i.val - 8, by omega⟩

def basisPair16 (j : Fin 16) : Oct × Oct :=
  if h : j.val < 8 then (octBasis ⟨j.val, h⟩, Oct.zero)
  else (Oct.zero, octBasis ⟨j.val - 8, by omega⟩)

/-- Rank-2 octonionic Hermitian Jordan algebra `J₂(𝕆)` over `Int`: `X = (d1, d2 | x)`. -/
structure J2Oct where
  d1 : Int
  d2 : Int
  x : Oct
deriving DecidableEq

/-- `2`-cleared Jordan product in `J₂(𝕆)`. -/
def j2Mul2 (A B : J2Oct) : J2Oct :=
  ⟨2 * A.d1 * B.d1 + 2 * Oct.dot A.x B.x,
   2 * A.d2 * B.d2 + 2 * Oct.dot A.x B.x,
   Oct.add (Oct.smul (A.d1 + A.d2) B.x) (Oct.smul (B.d1 + B.d2) A.x)⟩

def j2Sub (A B : J2Oct) : J2Oct := ⟨A.d1 - B.d1, A.d2 - B.d2, Oct.sub A.x B.x⟩
def j2Smul (c : Int) (A : J2Oct) : J2Oct := ⟨c * A.d1, c * A.d2, Oct.smul c A.x⟩
def j2U4 (X Y : J2Oct) : J2Oct := j2Sub (j2Smul 2 (j2Mul2 X (j2Mul2 X Y))) (j2Mul2 (j2Mul2 X X) Y)
def j2IP (A B : J2Oct) : Int := A.d1 * B.d1 + A.d2 * B.d2 + 2 * Oct.dot A.x B.x

/-- Exact `Oct × Oct` Clifford linear operator for `X = (d1, d2 | x) ∈ J₂(𝕆)`:
`cliffOp X (u, v) = (d1 • u + x * v, x̄ * u + d2 • v)`. -/
def cliffOp (X : J2Oct) (p : Oct × Oct) : Oct × Oct :=
  (Oct.add (Oct.smul X.d1 p.1) (Oct.mul X.x p.2),
   Oct.add (Oct.mul (Oct.conj X.x) p.1) (Oct.smul X.d2 p.2))

/-- **Universal Clifford-Jordan Operator Identity on `Oct × Oct`:**
`cliffOp X (cliffOp Y p) + cliffOp Y (cliffOp X p) = cliffOp (j2Mul2 X Y) p`!
Proved cleanly for ALL `X, Y : J2Oct` and ALL `p : Oct × Oct` from `Oct.polarized_alt_left`! -/
theorem cliffOp_jordan (X Y : J2Oct) (p : Oct × Oct) :
    let p1 := cliffOp X (cliffOp Y p)
    let p2 := cliffOp Y (cliffOp X p)
    let p3 := cliffOp (j2Mul2 X Y) p
    Oct.add p1.1 p2.1 = p3.1 ∧ Oct.add p1.2 p2.2 = p3.2 := by
  rcases X with ⟨a1, a2, x⟩; rcases Y with ⟨b1, b2, y⟩; rcases p with ⟨u, v⟩
  dsimp only [cliffOp, j2Mul2]
  have hsmul_add : ∀ (s : Int) (o1 o2 : Oct), Oct.smul s (Oct.add o1 o2) = Oct.add (Oct.smul s o1) (Oct.smul s o2) := by
    intro s o1 o2; apply Oct.ext <;> simp [Oct.smul, Oct.add, Quat.smul_add]
  have hadd_smul : ∀ (s t : Int) (o : Oct), Oct.smul (s + t) o = Oct.add (Oct.smul s o) (Oct.smul t o) := by
    intro s t o; apply Oct.ext <;> simp [Oct.smul, Oct.add, Quat.add_smul]
  have hsmul_smul : ∀ (s t : Int) (o : Oct), Oct.smul s (Oct.smul t o) = Oct.smul (s * t) o := by
    intro s t o; apply Oct.ext <;> ext <;> simp [Oct.smul, Quat.smul, Int.mul_assoc]
  have hconj_add : ∀ o1 o2 : Oct, Oct.conj (Oct.add o1 o2) = Oct.add (Oct.conj o1) (Oct.conj o2) := by
    intro o1 o2; apply Oct.ext; exact Quat.conj_add _ _; exact Quat.neg_add _ _
  have hconj_smul : ∀ (s : Int) (o : Oct), Oct.conj (Oct.smul s o) = Oct.smul s (Oct.conj o) := by
    intro s o; apply Oct.ext <;> ext <;> simp [Oct.conj, Oct.smul, Quat.conj, Quat.smul, Quat.neg, Int.mul_neg]
  have hrearr : ∀ A1 A2 B1 B2 C1 C2 D1 D2 : Oct,
      Oct.add (Oct.add (Oct.add A1 B1) (Oct.add C1 D1)) (Oct.add (Oct.add A2 B2) (Oct.add C2 D2)) =
      Oct.add (Oct.add (Oct.add A1 A2) (Oct.add C1 C2)) (Oct.add (Oct.add B1 D2) (Oct.add D1 B2)) := by
    intro A1 A2 B1 B2 C1 C2 D1 D2
    apply Oct.ext <;> ext <;> simp [Oct.add, Quat.add] <;> omega
  constructor
  · rw [hsmul_add, hsmul_add, Oct.mul_add, Oct.mul_add,
        hsmul_smul, hsmul_smul, Oct.smul_mul_right, Oct.smul_mul_right, hrearr,
        Oct.polarized_alt_left x y u]
    have hd1 : Oct.add (Oct.smul (a1 * b1) u) (Oct.smul (b1 * a1) u) = Oct.smul (2 * a1 * b1) u := by
      rw [← hadd_smul]; congr 1; rw [Int.mul_comm b1 a1, Int.mul_assoc 2 a1 b1]; omega
    have hv1 : Oct.add (Oct.smul a1 (Oct.mul y v)) (Oct.smul a2 (Oct.mul y v)) =
        Oct.mul (Oct.smul (a1 + a2) y) v := by
      rw [← hadd_smul, Oct.smul_mul_left]
    have hv2 : Oct.add (Oct.smul b2 (Oct.mul x v)) (Oct.smul b1 (Oct.mul x v)) =
        Oct.mul (Oct.smul (b1 + b2) x) v := by
      rw [← hadd_smul, Int.add_comm b2 b1, Oct.smul_mul_left]
    rw [hd1, hv1, hv2, ← hadd_smul, ← Oct.add_mul]
  · have hrearr2 : ∀ A1 A2 B1 B2 C1 C2 D1 D2 : Oct,
        Oct.add (Oct.add (Oct.add A1 B1) (Oct.add C1 D1)) (Oct.add (Oct.add A2 B2) (Oct.add C2 D2)) =
        Oct.add (Oct.add (Oct.add C1 A2) (Oct.add A1 C2)) (Oct.add (Oct.add D1 D2) (Oct.add B1 B2)) := by
      intro A1 A2 B1 B2 C1 C2 D1 D2
      apply Oct.ext <;> ext <;> simp [Oct.add, Quat.add] <;> omega
    rw [hsmul_add, hsmul_add, Oct.mul_add, Oct.mul_add,
        hsmul_smul, hsmul_smul, Oct.smul_mul_right, Oct.smul_mul_right, hrearr2,
        Oct.polarized_alt_conj x y v]
    have hd2 : Oct.add (Oct.smul (a2 * b2) v) (Oct.smul (b2 * a2) v) = Oct.smul (2 * a2 * b2) v := by
      rw [← hadd_smul]; congr 1; rw [Int.mul_comm b2 a2, Int.mul_assoc 2 a2 b2]; omega
    have hu1 : Oct.add (Oct.smul b1 (Oct.mul (Oct.conj x) u)) (Oct.smul b2 (Oct.mul (Oct.conj x) u)) =
        Oct.mul (Oct.conj (Oct.smul (b1 + b2) x)) u := by
      rw [← hadd_smul, hconj_smul, Oct.smul_mul_left]
    have hu2 : Oct.add (Oct.smul a2 (Oct.mul (Oct.conj y) u)) (Oct.smul a1 (Oct.mul (Oct.conj y) u)) =
        Oct.mul (Oct.conj (Oct.smul (a1 + a2) y)) u := by
      rw [← hadd_smul, Int.add_comm a2 a1, hconj_smul, Oct.smul_mul_left]
    rw [hu2, hu1, hd2, ← hadd_smul, ← Oct.add_mul, ← hconj_add]

/-- Explicit `16 × 16` integer matrix representation `cliffMat : J₂(𝕆) → M₁₆(ℤ)`. -/
def cliffMat (X : J2Oct) : Mat16 :=
  fun i j =>
    let p := cliffOp X (basisPair16 j)
    toVec16 p.1 p.2 i

/-- Explicit 9 real symmetric anticommuting Clifford generators `Γ₀..Γ₈ ∈ M₁₆(ℤ)`:
`Γ₀ = cliffMat (1, -1, 0)`, `Γ_{k+1} = cliffMat (0, 0, e_k)` (`k = 0..7`). -/
def cliffGamma : Fin 9 → Mat16
  | ⟨0, _⟩ => cliffMat ⟨1, -1, Oct.zero⟩
  | ⟨1, _⟩ => cliffMat ⟨0, 0, Oct.e0⟩
  | ⟨2, _⟩ => cliffMat ⟨0, 0, Oct.e1⟩
  | ⟨3, _⟩ => cliffMat ⟨0, 0, Oct.e2⟩
  | ⟨4, _⟩ => cliffMat ⟨0, 0, Oct.e3⟩
  | ⟨5, _⟩ => cliffMat ⟨0, 0, Oct.e4⟩
  | ⟨6, _⟩ => cliffMat ⟨0, 0, Oct.e5⟩
  | ⟨7, _⟩ => cliffMat ⟨0, 0, Oct.e6⟩
  | ⟨8, _⟩ => cliffMat ⟨0, 0, Oct.e7⟩

/-- Helper checking a decidable predicate on `Fin n`. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f ⟨k, Nat.lt_succ_self k⟩ && allFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem allFin_sound : ∀ (n : Nat) (f : Fin n → Bool), allFin n f = true → ∀ i : Fin n, f i = true := by
  intro n
  induction n with
  | zero => intro f _ i; exact absurd i.isLt (Nat.not_lt_zero _)
  | succ k ih =>
    intro f h i
    unfold allFin at h
    have h1 : f ⟨k, Nat.lt_succ_self k⟩ = true := by
      cases hc : f ⟨k, Nat.lt_succ_self k⟩ <;> simp [hc] at h ⊢
    have h2 : allFin k (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = true := by
      rw [h1] at h; simpa using h
    by_cases heq : i.val = k
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      rw [hi]; exact h1
    · have hlt : i.val < k := by omega
      exact ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) h2 ⟨i.val, hlt⟩

/-- Linearity of `cliffMat`: `(cliffMat X) · toVec16 u v = toVec16 (cliffOp X (u, v))`.
Proved symbolically via ℤ-linearity of `cliffOp X` and `toVec16` (zero case split on `i`). -/
theorem cliffMat_apply (X : J2Oct) (u v : Oct) (i : Fin 16) :
    sumFin16 (fun k => cliffMat X i k * toVec16 u v k) =
    toVec16 (cliffOp X (u, v)).1 (cliffOp X (u, v)).2 i := by
  let pAdd : Oct × Oct → Oct × Oct → Oct × Oct := fun p q => (Oct.add p.1 q.1, Oct.add p.2 q.2)
  let pSmul : Int → Oct × Oct → Oct × Oct := fun c p => (Oct.smul c p.1, Oct.smul c p.2)
  have hsmul_add : ∀ (s : Int) (o1 o2 : Oct), Oct.smul s (Oct.add o1 o2) = Oct.add (Oct.smul s o1) (Oct.smul s o2) := by
    intro s o1 o2; apply Oct.ext <;> simp [Oct.smul, Oct.add, Quat.smul_add]
  have hsmul_smul : ∀ (s t : Int) (o : Oct), Oct.smul s (Oct.smul t o) = Oct.smul (s * t) o := by
    intro s t o; apply Oct.ext <;> ext <;> simp [Oct.smul, Quat.smul, Int.mul_assoc]
  have hcliff_add : ∀ p q : Oct × Oct, cliffOp X (pAdd p q) = pAdd (cliffOp X p) (cliffOp X q) := by
    intro ⟨u1, v1⟩ ⟨u2, v2⟩
    dsimp only [cliffOp, pAdd]
    apply Prod.ext
    · dsimp only
      rw [hsmul_add, Oct.mul_add]
      apply Oct.ext <;> ext <;> simp [Oct.add, Quat.add] <;> omega
    · dsimp only
      rw [Oct.mul_add, hsmul_add]
      apply Oct.ext <;> ext <;> simp [Oct.add, Quat.add] <;> omega
  have hcliff_smul : ∀ (c : Int) (p : Oct × Oct), cliffOp X (pSmul c p) = pSmul c (cliffOp X p) := by
    intro c ⟨u1, v1⟩
    dsimp only [cliffOp, pSmul]
    apply Prod.ext
    · dsimp only
      rw [hsmul_add, hsmul_smul, hsmul_smul, Int.mul_comm X.d1 c, Oct.smul_mul_right]
    · dsimp only
      rw [hsmul_add, hsmul_smul, hsmul_smul, Int.mul_comm X.d2 c, Oct.smul_mul_right]
  have hoct_coord_add : ∀ (a b : Oct) (j : Fin 8), octCoord (Oct.add a b) j = octCoord a j + octCoord b j := by
    intro a b ⟨j, hj⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _ + 8 => omega
  have hoct_coord_smul : ∀ (c : Int) (a : Oct) (j : Fin 8), octCoord (Oct.smul c a) j = c * octCoord a j := by
    intro c a ⟨j, hj⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _ + 8 => omega
  have hvec_add : ∀ (p q : Oct × Oct),
      toVec16 (pAdd p q).1 (pAdd p q).2 i = toVec16 p.1 p.2 i + toVec16 q.1 q.2 i := by
    intro p q; unfold toVec16 pAdd; dsimp only
    by_cases h : i.val < 8
    · simp only [h, ↓reduceDIte]; exact hoct_coord_add p.1 q.1 ⟨i.val, h⟩
    · simp only [h, ↓reduceDIte]; exact hoct_coord_add p.2 q.2 ⟨i.val - 8, by omega⟩
  have hvec_smul : ∀ (c : Int) (p : Oct × Oct),
      toVec16 (pSmul c p).1 (pSmul c p).2 i = c * toVec16 p.1 p.2 i := by
    intro c p; unfold toVec16 pSmul; dsimp only
    by_cases h : i.val < 8
    · simp only [h, ↓reduceDIte]; exact hoct_coord_smul c p.1 ⟨i.val, h⟩
    · simp only [h, ↓reduceDIte]; exact hoct_coord_smul c p.2 ⟨i.val - 8, by omega⟩
  have hdec : (u, v) =
      pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd
        (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd
          (pSmul (toVec16 u v ⟨0, by omega⟩) (basisPair16 ⟨0, by omega⟩))
          (pSmul (toVec16 u v ⟨1, by omega⟩) (basisPair16 ⟨1, by omega⟩)))
          (pSmul (toVec16 u v ⟨2, by omega⟩) (basisPair16 ⟨2, by omega⟩)))
          (pSmul (toVec16 u v ⟨3, by omega⟩) (basisPair16 ⟨3, by omega⟩)))
          (pSmul (toVec16 u v ⟨4, by omega⟩) (basisPair16 ⟨4, by omega⟩)))
          (pSmul (toVec16 u v ⟨5, by omega⟩) (basisPair16 ⟨5, by omega⟩)))
          (pSmul (toVec16 u v ⟨6, by omega⟩) (basisPair16 ⟨6, by omega⟩)))
          (pSmul (toVec16 u v ⟨7, by omega⟩) (basisPair16 ⟨7, by omega⟩)))
          (pSmul (toVec16 u v ⟨8, by omega⟩) (basisPair16 ⟨8, by omega⟩)))
          (pSmul (toVec16 u v ⟨9, by omega⟩) (basisPair16 ⟨9, by omega⟩)))
          (pSmul (toVec16 u v ⟨10, by omega⟩) (basisPair16 ⟨10, by omega⟩)))
          (pSmul (toVec16 u v ⟨11, by omega⟩) (basisPair16 ⟨11, by omega⟩)))
          (pSmul (toVec16 u v ⟨12, by omega⟩) (basisPair16 ⟨12, by omega⟩)))
          (pSmul (toVec16 u v ⟨13, by omega⟩) (basisPair16 ⟨13, by omega⟩)))
          (pSmul (toVec16 u v ⟨14, by omega⟩) (basisPair16 ⟨14, by omega⟩)))
          (pSmul (toVec16 u v ⟨15, by omega⟩) (basisPair16 ⟨15, by omega⟩)) := by
    apply Prod.ext
    · apply Oct.ext <;> ext <;>
        simp [pAdd, pSmul, toVec16, basisPair16, octCoord, octBasis,
          Oct.e0, Oct.e1, Oct.e2, Oct.e3, Oct.e4, Oct.e5, Oct.e6, Oct.e7, Oct.zero,
          Oct.add, Oct.smul, Quat.one, Quat.qi, Quat.qj, Quat.qk, Quat.zero, Quat.add, Quat.smul]
    · apply Oct.ext <;> ext <;>
        simp [pAdd, pSmul, toVec16, basisPair16, octCoord, octBasis,
          Oct.e0, Oct.e1, Oct.e2, Oct.e3, Oct.e4, Oct.e5, Oct.e6, Oct.e7, Oct.zero,
          Oct.add, Oct.smul, Quat.one, Quat.qi, Quat.qj, Quat.qk, Quat.zero, Quat.add, Quat.smul]
  have hrhs : toVec16 (cliffOp X (u, v)).1 (cliffOp X (u, v)).2 i =
      sumFin16 (fun k => cliffMat X i k * toVec16 u v k) := by
    rw [hdec]
    simp only [hcliff_add, hcliff_smul, hvec_add, hvec_smul]
    unfold sumFin16 cliffMat; dsimp only
    simp only [Int.mul_comm]
  exact hrhs.symm

/-- **Universal Faithful Jordan Homomorphism `J₂(𝕆) ↪ M₁₆(ℤ)⁺`:**
`cliffMat (j2Mul2 X Y) = cliffMat X * cliffMat Y + cliffMat Y * cliffMat X` for ALL `X, Y : J2Oct`! -/
theorem cliffMat_jordan_hom (X Y : J2Oct) :
    cliffMat (j2Mul2 X Y) = mat16Add (mat16Mul (cliffMat X) (cliffMat Y)) (mat16Mul (cliffMat Y) (cliffMat X)) := by
  funext i j
  unfold mat16Add mat16Mul
  have h1 : sumFin16 (fun k => cliffMat X i k * cliffMat Y k j) =
      toVec16 (cliffOp X (cliffOp Y (basisPair16 j))).1 (cliffOp X (cliffOp Y (basisPair16 j))).2 i := by
    have heq : (fun k => cliffMat X i k * cliffMat Y k j) =
        (fun k => cliffMat X i k * toVec16 (cliffOp Y (basisPair16 j)).1 (cliffOp Y (basisPair16 j)).2 k) := rfl
    rw [heq]; exact cliffMat_apply X _ _ i
  have h2 : sumFin16 (fun k => cliffMat Y i k * cliffMat X k j) =
      toVec16 (cliffOp Y (cliffOp X (basisPair16 j))).1 (cliffOp Y (cliffOp X (basisPair16 j))).2 i := by
    have heq : (fun k => cliffMat Y i k * cliffMat X k j) =
        (fun k => cliffMat Y i k * toVec16 (cliffOp X (basisPair16 j)).1 (cliffOp X (basisPair16 j)).2 k) := rfl
    rw [heq]; exact cliffMat_apply Y _ _ i
  rw [h1, h2]
  have hj := cliffOp_jordan X Y (basisPair16 j)
  unfold cliffMat
  have hvec_add : ∀ (u1 u2 v1 v2 : Oct) (i : Fin 16),
      toVec16 u1 v1 i + toVec16 u2 v2 i = toVec16 (Oct.add u1 u2) (Oct.add v1 v2) i := by
    intro u1 u2 v1 v2 ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp [toVec16, octCoord, Oct.add, Quat.add]
    | _ + 16 => omega
  rw [hvec_add, hj.1, hj.2]

/-- The 9 `J₂(𝕆)` pre-images of the Clifford generators `Γ₀..Γ₈`. -/
def gammaJ2 : Fin 9 → J2Oct
  | ⟨0, _⟩ => ⟨1, -1, Oct.zero⟩
  | ⟨1, _⟩ => ⟨0, 0, Oct.e0⟩
  | ⟨2, _⟩ => ⟨0, 0, Oct.e1⟩
  | ⟨3, _⟩ => ⟨0, 0, Oct.e2⟩
  | ⟨4, _⟩ => ⟨0, 0, Oct.e3⟩
  | ⟨5, _⟩ => ⟨0, 0, Oct.e4⟩
  | ⟨6, _⟩ => ⟨0, 0, Oct.e5⟩
  | ⟨7, _⟩ => ⟨0, 0, Oct.e6⟩
  | ⟨8, _⟩ => ⟨0, 0, Oct.e7⟩

theorem cliffGamma_eq_cliffMat (a : Fin 9) : cliffGamma a = cliffMat (gammaJ2 a) := by
  rcases a with ⟨a, ha⟩
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | _ + 9 => omega

/-- **Exact `Cl₉(ℝ) ↪ M₁₆(ℤ)` Verification:** All 9 Clifford generators `Γ₀..Γ₈` are real
symmetric (`Γ_a^T = Γ_a`) and satisfy `Γ_a Γ_b + Γ_b Γ_a = 2 δ_{ab} I₁₆`!
Anticommutation proved instantly via `cliffMat_jordan_hom` on the 9×9 `J₂(𝕆)` table! -/
theorem cliffGamma_symm_and_anticomm :
    (∀ a : Fin 9, ∀ i j : Fin 16, cliffGamma a i j = cliffGamma a j i) ∧
    (∀ a b : Fin 9, ∀ i j : Fin 16,
      mat16Add (mat16Mul (cliffGamma a) (cliffGamma b)) (mat16Mul (cliffGamma b) (cliffGamma a)) i j =
      if a = b then 2 * mat16Id i j else 0) := by
  have hsym : allFin 9 (fun a => allFin 16 (fun i => allFin 16 (fun j =>
      decide (cliffGamma a i j = cliffGamma a j i)))) = true := rfl
  have hj2 : allFin 9 (fun a => allFin 9 (fun b =>
      decide (j2Mul2 (gammaJ2 a) (gammaJ2 b) =
        if a = b then ⟨2, 2, Oct.zero⟩ else ⟨0, 0, Oct.zero⟩))) = true := rfl
  have hId2 : allFin 16 (fun i => allFin 16 (fun j =>
      decide (cliffMat ⟨2, 2, Oct.zero⟩ i j = 2 * mat16Id i j))) = true := rfl
  have hZ0 : allFin 16 (fun i => allFin 16 (fun j =>
      decide (cliffMat ⟨0, 0, Oct.zero⟩ i j = 0))) = true := rfl
  constructor
  · intro a i j
    exact of_decide_eq_true (allFin_sound 16 _ (allFin_sound 16 _ (allFin_sound 9 _ hsym a) i) j)
  · intro a b i j
    rw [cliffGamma_eq_cliffMat a, cliffGamma_eq_cliffMat b, ← cliffMat_jordan_hom]
    have hmul : j2Mul2 (gammaJ2 a) (gammaJ2 b) =
        if a = b then ⟨2, 2, Oct.zero⟩ else ⟨0, 0, Oct.zero⟩ :=
      of_decide_eq_true (allFin_sound 9 _ (allFin_sound 9 _ hj2 a) b)
    rw [hmul]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      exact of_decide_eq_true (allFin_sound 16 _ (allFin_sound 16 _ hId2 i) j)
    · simp only [hab, ↓reduceIte]
      exact of_decide_eq_true (allFin_sound 16 _ (allFin_sound 16 _ hZ0 i) j)

theorem cliffMat_sub (X Y : J2Oct) :
    cliffMat (j2Sub X Y) = mat16Sub (cliffMat X) (cliffMat Y) := by
  funext i j
  rcases X with ⟨a1, a2, ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩⟩
  rcases Y with ⟨b1, b2, ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩⟩
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  unfold mat16Sub cliffMat j2Sub
  -- Directly compare via basisPair16 linearity
  have hlin : toVec16 (cliffOp ⟨a1 - b1, a2 - b2, Oct.sub ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩ ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩⟩ (basisPair16 ⟨j, hj⟩)).1
      (cliffOp ⟨a1 - b1, a2 - b2, Oct.sub ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩ ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩⟩ (basisPair16 ⟨j, hj⟩)).2 ⟨i, hi⟩ =
      toVec16 (cliffOp ⟨a1, a2, ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩⟩ (basisPair16 ⟨j, hj⟩)).1
      (cliffOp ⟨a1, a2, ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩⟩ (basisPair16 ⟨j, hj⟩)).2 ⟨i, hi⟩ -
      toVec16 (cliffOp ⟨b1, b2, ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩⟩ (basisPair16 ⟨j, hj⟩)).1
      (cliffOp ⟨b1, b2, ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩⟩ (basisPair16 ⟨j, hj⟩)).2 ⟨i, hi⟩ := by
    have hsub_op : ∀ p : Oct × Oct,
        cliffOp ⟨a1 - b1, a2 - b2, Oct.sub ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩ ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩⟩ p =
        (Oct.sub (cliffOp ⟨a1, a2, ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩⟩ p).1 (cliffOp ⟨b1, b2, ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩⟩ p).1,
         Oct.sub (cliffOp ⟨a1, a2, ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩⟩ p).2 (cliffOp ⟨b1, b2, ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩⟩ p).2) := by
      intro ⟨u, v⟩
      unfold cliffOp; dsimp only
      have h1 : Oct.sub (Oct.add (Oct.smul a1 u) (Oct.mul ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩ v))
          (Oct.add (Oct.smul b1 u) (Oct.mul ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩ v)) =
          Oct.add (Oct.smul (a1 - b1) u) (Oct.mul (Oct.sub ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩ ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩) v) := by
        rcases u with ⟨⟨u0, u1, u2, u3⟩, ⟨u4, u5, u6, u7⟩⟩
        rcases v with ⟨⟨v0, v1, v2, v3⟩, ⟨v4, v5, v6, v7⟩⟩
        apply Oct.ext <;> ext <;> simp only [Oct.sub, Oct.add, Oct.neg, Oct.smul, Oct.mul, Quat.sub, Quat.add,
          Quat.neg, Quat.smul, Quat.mul, Quat.conj, Int.sub_mul, Int.add_mul, Int.mul_add,
          Int.neg_mul, Int.mul_neg] <;> omega
      have h2 : Oct.sub (Oct.add (Oct.mul (Oct.conj ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩) u) (Oct.smul a2 v))
          (Oct.add (Oct.mul (Oct.conj ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩) u) (Oct.smul b2 v)) =
          Oct.add (Oct.mul (Oct.conj (Oct.sub ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩ ⟨⟨y0, y1, y2, y3⟩, ⟨y4, y5, y6, y7⟩⟩)) u) (Oct.smul (a2 - b2) v) := by
        rcases u with ⟨⟨u0, u1, u2, u3⟩, ⟨u4, u5, u6, u7⟩⟩
        rcases v with ⟨⟨v0, v1, v2, v3⟩, ⟨v4, v5, v6, v7⟩⟩
        apply Oct.ext <;> ext <;> simp only [Oct.sub, Oct.add, Oct.neg, Oct.smul, Oct.mul, Oct.conj, Quat.sub, Quat.add,
          Quat.neg, Quat.smul, Quat.mul, Quat.conj, Int.sub_mul, Int.add_mul, Int.mul_add,
          Int.neg_mul, Int.mul_neg] <;> omega
      rw [← h1, ← h2]
    rw [hsub_op]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp [toVec16, octCoord, Oct.sub, Oct.add, Oct.neg, Quat.add, Quat.neg]; omega
    | _ + 16 => omega
  exact hlin

theorem cliffMat_smul (c : Int) (X : J2Oct) :
    cliffMat (j2Smul c X) = mat16Smul c (cliffMat X) := by
  funext i j
  have hsc : ∀ p : Oct × Oct,
      cliffOp (j2Smul c X) p = (Oct.smul c (cliffOp X p).1, Oct.smul c (cliffOp X p).2) := by
    intro ⟨u, v⟩; rcases X with ⟨d1, d2, x⟩
    unfold cliffOp j2Smul; dsimp only
    have hconj_s : Oct.conj (Oct.smul c x) = Oct.smul c (Oct.conj x) := by
      apply Oct.ext <;> ext <;> simp [Oct.conj, Oct.smul, Quat.conj, Quat.smul, Quat.neg, Int.mul_neg]
    have h1 : Oct.add (Oct.smul (c * d1) u) (Oct.mul (Oct.smul c x) v) =
        Oct.smul c (Oct.add (Oct.smul d1 u) (Oct.mul x v)) := by
      rw [Oct.smul_mul_left]
      apply Oct.ext <;> ext <;> simp [Oct.add, Oct.smul, Quat.add, Quat.smul, Int.mul_add, Int.mul_assoc]
    have h2 : Oct.add (Oct.mul (Oct.conj (Oct.smul c x)) u) (Oct.smul (c * d2) v) =
        Oct.smul c (Oct.add (Oct.mul (Oct.conj x) u) (Oct.smul d2 v)) := by
      rw [hconj_s, Oct.smul_mul_left]
      apply Oct.ext <;> ext <;> simp [Oct.add, Oct.smul, Quat.add, Quat.smul, Int.mul_add, Int.mul_assoc]
    rw [h1, h2]
  unfold cliffMat mat16Smul
  rw [hsc]
  rcases i with ⟨i, hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    simp [toVec16, octCoord, Oct.smul, Quat.smul]
  | _ + 16 => omega

/-- **Quadratic Operator Homomorphism:** `cliffMat (j2U4 X Y) = 4 • (cliffMat X * cliffMat Y * cliffMat X)`. -/
theorem cliffMat_j2U4 (X Y : J2Oct) :
    cliffMat (j2U4 X Y) = mat16Smul 4 (mat16Mul (mat16Mul (cliffMat X) (cliffMat Y)) (cliffMat X)) := by
  unfold j2U4
  rw [cliffMat_sub, cliffMat_smul, cliffMat_jordan_hom, cliffMat_jordan_hom, cliffMat_jordan_hom,
      cliffMat_jordan_hom]
  funext i j
  generalize cliffMat X = A; generalize cliffMat Y = B
  have h1 : mat16Mul A (mat16Add (mat16Mul A B) (mat16Mul B A)) =
      mat16Add (mat16Mul (mat16Mul A A) B) (mat16Mul (mat16Mul A B) A) := by
    rw [mat16_mul_add, ← mat16_mul_assoc, ← mat16_mul_assoc]
  have h2 : mat16Mul (mat16Add (mat16Mul A B) (mat16Mul B A)) A =
      mat16Add (mat16Mul (mat16Mul A B) A) (mat16Mul B (mat16Mul A A)) := by
    rw [mat16_add_mul, mat16_mul_assoc B A A]
  have h3 : mat16Mul (mat16Add (mat16Mul A A) (mat16Mul A A)) B =
      mat16Add (mat16Mul (mat16Mul A A) B) (mat16Mul (mat16Mul A A) B) := mat16_add_mul _ _ _
  have h4 : mat16Mul B (mat16Add (mat16Mul A A) (mat16Mul A A)) =
      mat16Add (mat16Mul B (mat16Mul A A)) (mat16Mul B (mat16Mul A A)) := mat16_mul_add _ _ _
  rw [h1, h2, h3, h4]
  simp only [mat16Sub, mat16Smul, mat16Add]
  omega

/-- Exact trace inner product identity: `mat16Trace (cliffMat X * cliffMat Y) = 8 * j2IP X Y`. -/
theorem cliffMat_trace_ip (X Y : J2Oct) :
    mat16Trace (mat16Mul (cliffMat X) (cliffMat Y)) = 8 * j2IP X Y := by
  have hmul0 : ∀ o : Oct, Oct.mul o Oct.zero = Oct.zero := by
    intro ⟨a, b⟩; apply Oct.ext <;> ext <;> simp [Oct.mul, Oct.zero, Quat.mul, Quat.sub, Quat.add, Quat.neg, Quat.zero, Quat.conj]
  have hadd0R : ∀ o : Oct, Oct.add o Oct.zero = o := by
    intro ⟨a, b⟩; apply Oct.ext <;> ext <;> simp [Oct.add, Oct.zero, Quat.add, Quat.zero]
  have hadd0L : ∀ o : Oct, Oct.add Oct.zero o = o := by
    intro ⟨a, b⟩; apply Oct.ext <;> ext <;> simp [Oct.add, Oct.zero, Quat.add, Quat.zero]
  have hcoord_diag : ∀ (c : Int) (j : Fin 8), octCoord (Oct.smul c (octBasis j)) j = c := by
    intro c ⟨j, hj⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp [octCoord, octBasis, Oct.smul, Oct.e0, Oct.e1, Oct.e2, Oct.e3, Oct.e4, Oct.e5, Oct.e6, Oct.e7,
        Quat.smul, Quat.one, Quat.qi, Quat.qj, Quat.qk]
    | _ + 8 => omega
  have hdiag : ∀ (Z : J2Oct) (i : Fin 16), cliffMat Z i i = if i.val < 8 then Z.d1 else Z.d2 := by
    intro Z ⟨k, hk⟩
    unfold cliffMat cliffOp basisPair16 toVec16; dsimp only
    by_cases h : k < 8
    · simp only [h, ↓reduceDIte, ↓reduceIte, hmul0, hadd0R]
      exact hcoord_diag Z.d1 ⟨k, h⟩
    · simp only [h, ↓reduceDIte, ↓reduceIte, hmul0, hadd0L]
      exact hcoord_diag Z.d2 ⟨k - 8, by omega⟩
  have htr_single : ∀ Z : J2Oct, mat16Trace (cliffMat Z) = 8 * (Z.d1 + Z.d2) := by
    intro Z
    unfold mat16Trace sumFin16
    simp only [hdiag]
    omega
  have h2 : 2 * mat16Trace (mat16Mul (cliffMat X) (cliffMat Y)) =
      mat16Trace (cliffMat (j2Mul2 X Y)) := by
    rw [cliffMat_jordan_hom, mat16_trace_add, mat16_trace_mul_comm (cliffMat Y) (cliffMat X)]
    omega
  rw [htr_single (j2Mul2 X Y)] at h2
  dsimp only [j2Mul2, j2IP] at h2 ⊢
  rw [Int.mul_assoc 2 X.d1 Y.d1, Int.mul_assoc 2 X.d2 Y.d2] at h2
  omega

/-- Exceptional Albert algebra `J₃(𝕆)` over `Int`: `X = (d1, d2, d3 | x1, x2, x3)`. -/
structure J3Oct where
  d1 : Int
  d2 : Int
  d3 : Int
  x1 : Oct
  x2 : Oct
  x3 : Oct
deriving DecidableEq

/-- `2`-cleared Jordan product in `J₃(𝕆)`. -/
def jMul2 (A B : J3Oct) : J3Oct :=
  ⟨2 * A.d1 * B.d1 + 2 * Oct.dot A.x3 B.x3 + 2 * Oct.dot A.x2 B.x2,
   2 * A.d2 * B.d2 + 2 * Oct.dot A.x3 B.x3 + 2 * Oct.dot A.x1 B.x1,
   2 * A.d3 * B.d3 + 2 * Oct.dot A.x1 B.x1 + 2 * Oct.dot A.x2 B.x2,
   Oct.add (Oct.add (Oct.smul (A.d2 + A.d3) B.x1) (Oct.smul (B.d2 + B.d3) A.x1))
     (Oct.conj (Oct.add (Oct.mul A.x2 B.x3) (Oct.mul B.x2 A.x3))),
   Oct.add (Oct.add (Oct.smul (A.d3 + A.d1) B.x2) (Oct.smul (B.d3 + B.d1) A.x2))
     (Oct.conj (Oct.add (Oct.mul A.x3 B.x1) (Oct.mul B.x3 A.x1))),
   Oct.add (Oct.add (Oct.smul (A.d1 + A.d2) B.x3) (Oct.smul (B.d1 + B.d2) A.x3))
     (Oct.conj (Oct.add (Oct.mul A.x1 B.x2) (Oct.mul B.x1 A.x2)))⟩

def jSub (A B : J3Oct) : J3Oct :=
  ⟨A.d1 - B.d1, A.d2 - B.d2, A.d3 - B.d3, Oct.sub A.x1 B.x1, Oct.sub A.x2 B.x2, Oct.sub A.x3 B.x3⟩

def jSmul (c : Int) (A : J3Oct) : J3Oct :=
  ⟨c * A.d1, c * A.d2, c * A.d3, Oct.smul c A.x1, Oct.smul c A.x2, Oct.smul c A.x3⟩

def jIP (A B : J3Oct) : Int :=
  A.d1 * B.d1 + A.d2 * B.d2 + A.d3 * B.d3 +
  2 * (Oct.dot A.x1 B.x1 + Oct.dot A.x2 B.x2 + Oct.dot A.x3 B.x3)

def jU4 (X Y : J3Oct) : J3Oct :=
  jSub (jSmul 2 (jMul2 X (jMul2 X Y))) (jMul2 (jMul2 X X) Y)

/-- `128`-cleared Glennie scalar functional `jQ128 A B C = 128 * Q(A, B, C)`. -/
def jQ128 (A B C : J3Oct) : Int :=
  let ucab := jU4 C (jMul2 A B)
  jIP C (jSub (jU4 B (jU4 A ucab)) (jU4 A (jU4 B ucab)))

/-- Canonical embedding of the rank-2 slice `J₂(𝕆) ↪ J₃(𝕆)` (zero 3rd row/col). -/
def embedJ2 (X : J2Oct) : J3Oct := ⟨X.d1, X.d2, 0, Oct.zero, Oct.zero, X.x⟩

theorem embedJ2_mul2 (A B : J2Oct) : jMul2 (embedJ2 A) (embedJ2 B) = embedJ2 (j2Mul2 A B) := by
  have hzero_dot : Oct.dot Oct.zero Oct.zero = 0 := rfl
  have hzero_mul : ∀ x : Oct, Oct.mul Oct.zero x = Oct.zero := by
    intro ⟨a, b⟩; apply Oct.ext <;> ext <;> simp [Oct.mul, Oct.zero, Quat.mul, Quat.sub, Quat.add, Quat.neg, Quat.zero, Quat.conj]
  have hmul_zero : ∀ x : Oct, Oct.mul x Oct.zero = Oct.zero := by
    intro ⟨a, b⟩; apply Oct.ext <;> ext <;> simp [Oct.mul, Oct.zero, Quat.mul, Quat.sub, Quat.add, Quat.neg, Quat.zero, Quat.conj]
  have hsmul_zero : ∀ c : Int, Oct.smul c Oct.zero = Oct.zero := by
    intro c; apply Oct.ext <;> ext <;> simp [Oct.smul, Oct.zero, Quat.smul, Quat.zero]
  have hadd_zero : ∀ x : Oct, Oct.add x Oct.zero = x := by
    intro ⟨a, b⟩; apply Oct.ext <;> ext <;> simp [Oct.add, Oct.zero, Quat.add, Quat.zero]
  unfold jMul2 embedJ2 j2Mul2; dsimp only
  have hadd00 : Oct.add Oct.zero Oct.zero = Oct.zero := rfl
  have hconj0 : Oct.conj Oct.zero = Oct.zero := rfl
  simp only [hzero_dot, hzero_mul, hmul_zero, hsmul_zero, hadd00, hconj0, hadd_zero, Int.mul_zero, Int.add_zero]

theorem embedJ2_sub (A B : J2Oct) : jSub (embedJ2 A) (embedJ2 B) = embedJ2 (j2Sub A B) := by
  unfold jSub embedJ2 j2Sub; rfl

theorem embedJ2_smul (c : Int) (A : J2Oct) : jSmul c (embedJ2 A) = embedJ2 (j2Smul c A) := by
  have h : Oct.smul c Oct.zero = Oct.zero := by
    apply Oct.ext <;> ext <;> simp [Oct.smul, Oct.zero, Quat.smul, Quat.zero]
  unfold jSmul embedJ2 j2Smul; dsimp only; rw [h, Int.mul_zero]

theorem embedJ2_u4 (X Y : J2Oct) : jU4 (embedJ2 X) (embedJ2 Y) = embedJ2 (j2U4 X Y) := by
  unfold jU4 j2U4; rw [embedJ2_mul2, embedJ2_mul2, embedJ2_mul2, embedJ2_mul2, embedJ2_smul, embedJ2_sub]

theorem embedJ2_ip (A B : J2Oct) : jIP (embedJ2 A) (embedJ2 B) = j2IP A B := by
  have h0 : Oct.dot Oct.zero Oct.zero = 0 := rfl
  unfold jIP embedJ2 j2IP; dsimp only; rw [h0]; omega

/-- **Universal `J₂(𝕆) ⊂ J₃(𝕆)` Clifford Blindness Theorem (`∀ A B C : J₂(𝕆)`):**
Glennie's functional `jQ128` vanishes IDENTICALLY on EVERY triple in the rank-2 slice `J₂(𝕆)`!
Proved cleanly via the faithful `16×16` Clifford embedding `cliffMat` + `glennie_assoc_scalar_Q_null`! -/
theorem j2_oct_glennie_Q_universal_zero (A B C : J2Oct) :
    jQ128 (embedJ2 A) (embedJ2 B) (embedJ2 C) = 0 := by
  unfold jQ128; dsimp only
  rw [embedJ2_mul2, embedJ2_u4, embedJ2_u4, embedJ2_u4, embedJ2_u4, embedJ2_u4, embedJ2_sub, embedJ2_ip]
  -- Map through cliffMat into M₁₆(ℤ) and invoke glennie_assoc_scalar_Q_null!
  have hnull := glennie_assoc_scalar_Q_null (R := Mat16) mat16Trace
    mat16_trace_add mat16_trace_sub mat16_trace_mul_comm (cliffMat A) (cliffMat B) (cliffMat C)
  have hsmul_mulL : ∀ (c : Int) (M N : Mat16), mat16Mul (mat16Smul c M) N = mat16Smul c (mat16Mul M N) := by
    intro c M N; funext i j; unfold mat16Mul mat16Smul
    rw [← sumFin16_mul_left]; congr 1; funext k; exact Int.mul_assoc _ _ _
  have hsmul_mulR : ∀ (c : Int) (M N : Mat16), mat16Mul M (mat16Smul c N) = mat16Smul c (mat16Mul M N) := by
    intro c M N; funext i j; unfold mat16Mul mat16Smul
    rw [← sumFin16_mul_left]; congr 1; funext k
    simp only [Int.mul_left_comm]
  have hsmul_sub : ∀ (c : Int) (M N : Mat16), mat16Sub (mat16Smul c M) (mat16Smul c N) = mat16Smul c (mat16Sub M N) := by
    intro c M N; funext i j; unfold mat16Sub mat16Smul; rw [Int.mul_sub]
  have hsmul_smul : ∀ (a b : Int) (M : Mat16), mat16Smul a (mat16Smul b M) = mat16Smul (a * b) M := by
    intro a b M; funext i j; unfold mat16Smul; rw [Int.mul_assoc]
  have htr_smul : ∀ (c : Int) (M : Mat16), mat16Trace (mat16Smul c M) = c * mat16Trace M := by
    intro c M; unfold mat16Trace mat16Smul; exact sumFin16_mul_left _ _
  let ucab := j2U4 C (j2Mul2 A B)
  let diff := j2Sub (j2U4 B (j2U4 A ucab)) (j2U4 A (j2U4 B ucab))
  have htr : 8 * j2IP C diff = mat16Trace (mat16Mul (cliffMat C) (cliffMat diff)) :=
    (cliffMat_trace_ip C diff).symm
  have hcliff_diff : cliffMat diff =
      mat16Smul 64 (mat16Sub
        (mat16Mul (mat16Mul (cliffMat B) (mat16Mul (mat16Mul (cliffMat A)
          (mat16Mul (mat16Mul (cliffMat C) (mat16Add (mat16Mul (cliffMat A) (cliffMat B)) (mat16Mul (cliffMat B) (cliffMat A)))) (cliffMat C)))
          (cliffMat A))) (cliffMat B))
        (mat16Mul (mat16Mul (cliffMat A) (mat16Mul (mat16Mul (cliffMat B)
          (mat16Mul (mat16Mul (cliffMat C) (mat16Add (mat16Mul (cliffMat A) (cliffMat B)) (mat16Mul (cliffMat B) (cliffMat A)))) (cliffMat C)))
          (cliffMat B))) (cliffMat A))) := by
    dsimp only [diff, ucab]
    rw [cliffMat_sub, cliffMat_j2U4, cliffMat_j2U4, cliffMat_j2U4, cliffMat_j2U4, cliffMat_j2U4, cliffMat_j2U4, cliffMat_jordan_hom]
    simp only [hsmul_mulL, hsmul_mulR, hsmul_smul, hsmul_sub]
    have c64 : (4 : Int) * (4 * 4) = 64 := rfl
    rw [c64]
  rw [hcliff_diff, hsmul_mulR, htr_smul] at htr
  have hzero : mat16Trace (mat16Mul (cliffMat C) (mat16Sub
      (mat16Mul (mat16Mul (cliffMat B) (mat16Mul (mat16Mul (cliffMat A)
        (mat16Mul (mat16Mul (cliffMat C) (mat16Add (mat16Mul (cliffMat A) (cliffMat B)) (mat16Mul (cliffMat B) (cliffMat A)))) (cliffMat C)))
        (cliffMat A))) (cliffMat B))
      (mat16Mul (mat16Mul (cliffMat A) (mat16Mul (mat16Mul (cliffMat B)
        (mat16Mul (mat16Mul (cliffMat C) (mat16Add (mat16Mul (cliffMat A) (cliffMat B)) (mat16Mul (cliffMat B) (cliffMat A)))) (cliffMat C)))
        (cliffMat B))) (cliffMat A)))) = 0 := hnull
  rw [hzero, Int.mul_zero] at htr
  dsimp only [diff, ucab] at htr
  omega

/-- **Exact `J₃(𝕆)` Global Maximizer Witness (`Q = 4/27`):**
`C₀ = diag(1, 0, -1)`, `A₀ = (0 | 1, 1, e₁)/√3`, `B₀ = -(0 | e₂, e₄, e₇)/√3` (integer-scaled by `√3`).
Verifies exact spin-1 cubic identities (`A₀³ = 3 A₀`, `B₀³ = 3 B₀`, `C₀³ = C₀`),
`jQ128 A₀ B₀ C₀ = 512`, and `512 / (128 · 27) = 4 / 27`! -/
def glennieMaxC0 : J3Oct := ⟨1, 0, -1, Oct.zero, Oct.zero, Oct.zero⟩
def glennieMaxA0 : J3Oct := ⟨0, 0, 0, Oct.e0, Oct.e0, Oct.e1⟩
def glennieMaxB0 : J3Oct := ⟨0, 0, 0, Oct.neg Oct.e2, Oct.neg Oct.e4, Oct.neg Oct.e7⟩

theorem glennie_j3o_maximizer_spin1_and_4_27 :
    jIP glennieMaxA0 glennieMaxA0 = 6 ∧
    jIP glennieMaxB0 glennieMaxB0 = 6 ∧
    jIP glennieMaxC0 glennieMaxC0 = 2 ∧
    jMul2 glennieMaxA0 (jMul2 glennieMaxA0 glennieMaxA0) = jSmul 12 glennieMaxA0 ∧
    jMul2 glennieMaxB0 (jMul2 glennieMaxB0 glennieMaxB0) = jSmul 12 glennieMaxB0 ∧
    jMul2 glennieMaxC0 (jMul2 glennieMaxC0 glennieMaxC0) = jSmul 4 glennieMaxC0 ∧
    jQ128 glennieMaxA0 glennieMaxB0 glennieMaxC0 = 512 ∧
    eqv (frac 512 (128 * 27) (by omega)) (frac 4 27 (by omega)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Exact Sub-Family Rational Witness (`1408 / 15625 < 4 / 27`):**
Integer-scaled spin-1 triple (`5·A_op, 5·B_op, 3·C_op(π/2)`): achieves `1408/15625`,
which is strictly below `4/27` (`9504/15625 ≈ 60.83%` of global max, exact gap `24484/421875`). -/
def glennieSubA : J3Oct := ⟨0, 0, 0, Oct.smul 4 Oct.e0, Oct.zero, Oct.smul 3 Oct.e1⟩
def glennieSubB : J3Oct := ⟨0, 0, 0, Oct.zero, Oct.smul 4 Oct.e0, Oct.smul 3 Oct.e2⟩
def glennieSubC : J3Oct := ⟨0, 0, 0, Oct.smul 2 Oct.e4, Oct.smul 2 Oct.e2, Oct.e0⟩

theorem glennie_j3o_subfamily_witness_1408_15625 :
    jMul2 glennieSubA (jMul2 glennieSubA glennieSubA) = jSmul 100 glennieSubA ∧
    jMul2 glennieSubB (jMul2 glennieSubB glennieSubB) = jSmul 100 glennieSubB ∧
    jMul2 glennieSubC (jMul2 glennieSubC glennieSubC) = jSmul 36 glennieSubC ∧
    jQ128 glennieSubA glennieSubB glennieSubC = 4866048 ∧
    eqv (frac 4866048 (128 * 125 * 125 * 27) (by omega)) (frac 1408 15625 (by omega)) ∧
    lt (frac 1408 15625 (by omega)) (frac 4 27 (by omega)) ∧
    eqv (sub (frac 4 27 (by omega)) (frac 1408 15625 (by omega))) (frac 24484 421875 (by omega)) ∧
    eqv (mul (frac 1408 15625 (by omega)) (frac 27 4 (by omega))) (frac 9504 15625 (by omega)) := by
  have hab : jMul2 glennieSubA glennieSubB =
      ⟨0, 0, 0, ⟨⟨0, -12, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, -12, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨16, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩⟩ := rfl
  have hucab : jU4 glennieSubC (jMul2 glennieSubA glennieSubB) =
      ⟨0, 0, 0, ⟨⟨0, 192, 0, 0⟩, ⟨-64, 0, 0, 0⟩⟩, ⟨⟨0, 0, -64, 0⟩, ⟨0, 0, 0, -192⟩⟩, ⟨⟨-32, 0, 0, 0⟩, ⟨0, 96, 0, 0⟩⟩⟩ := by
    rw [hab]; rfl
  have hua : jU4 glennieSubA (jU4 glennieSubC (jMul2 glennieSubA glennieSubB)) =
      ⟨0, 0, 0, ⟨⟨0, -10752, 0, 0⟩, ⟨8704, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨-8064, 0, 0, 0⟩, ⟨0, -6528, 0, 0⟩⟩⟩ := by
    rw [hucab]; rfl
  have hub : jU4 glennieSubB (jU4 glennieSubC (jMul2 glennieSubA glennieSubB)) =
      ⟨0, 0, 0, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 5632, 0⟩, ⟨0, 0, 0, 16896⟩⟩, ⟨⟨4224, 0, 0, 0⟩, ⟨0, -12672, 0, 0⟩⟩⟩ := by
    rw [hucab]; rfl
  have huba : jU4 glennieSubB (jU4 glennieSubA (jU4 glennieSubC (jMul2 glennieSubA glennieSubB))) =
      ⟨0, 0, 0, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨0, 0, 387072, 0⟩, ⟨0, 0, 0, -313344⟩⟩, ⟨⟨290304, 0, 0, 0⟩, ⟨0, 235008, 0, 0⟩⟩⟩ := by
    rw [hua]; rfl
  have huab : jU4 glennieSubA (jU4 glennieSubB (jU4 glennieSubC (jMul2 glennieSubA glennieSubB))) =
      ⟨0, 0, 0, ⟨⟨0, -202752, 0, 0⟩, ⟨-608256, 0, 0, 0⟩⟩, ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩, ⟨⟨-152064, 0, 0, 0⟩, ⟨0, 456192, 0, 0⟩⟩⟩ := by
    rw [hub]; rfl
  have hQ : jQ128 glennieSubA glennieSubB glennieSubC = 4866048 := by
    unfold jQ128; dsimp only; rw [huba, huab]; rfl
  exact ⟨rfl, rfl, rfl, hQ, by decide, by decide, by decide, by decide⟩

/-- **Universal 3-Variable AM-GM Sum-of-Squares Certificate (over `Int`):**
`2((p + q + r)³ - 27 p q r) = (p + q + r)((p-q)² + (q-r)² + (r-p)²) + 6(p(q-r)² + q(r-p)² + r(p-q)²)`.
Hence `27 p q r ≤ (p + q + r)³` for ALL nonnegative `p, q, r : Int`! -/
theorem glennie_amgm3_sos_int (p q r : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    27 * p * q * r ≤ (p + q + r) * (p + q + r) * (p + q + r) := by
  -- Clean monomial normalization (pull scalar constants to front, variables sorted p, q, r)
  have hsq : ∀ x y : Int, (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
    intro x y; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
  have hL : (p + q + r) * (p + q + r) * (p + q + r) =
      p * (p * p) + q * (q * q) + r * (r * r) +
      3 * (p * (p * q)) + 3 * (p * (p * r)) + 3 * (p * (q * q)) + 3 * (q * (q * r)) +
      3 * (p * (r * r)) + 3 * (q * (r * r)) + 6 * (p * (q * r)) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have e1 : p * (q * p) = p * (p * q) := by simp only [Int.mul_comm]
    have e2 : q * (p * p) = p * (p * q) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have e3 : p * (r * p) = p * (p * r) := by simp only [Int.mul_comm]
    have e4 : r * (p * p) = p * (p * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have e5 : q * (p * q) = p * (q * q) := by simp only [Int.mul_left_comm]
    have e6 : q * (q * p) = p * (q * q) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have e7 : q * (r * q) = q * (q * r) := by simp only [Int.mul_comm]
    have e8 : r * (q * q) = q * (q * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have e9 : r * (p * r) = p * (r * r) := by simp only [Int.mul_left_comm]
    have e10 : r * (r * p) = p * (r * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have e11 : r * (q * r) = q * (r * r) := by simp only [Int.mul_left_comm]
    have e12 : r * (r * q) = q * (r * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have e13 : p * (r * q) = p * (q * r) := by simp only [Int.mul_comm]
    have e14 : q * (p * r) = p * (q * r) := by simp only [Int.mul_left_comm]
    have e15 : q * (r * p) = p * (q * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have e16 : r * (p * q) = p * (q * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have e17 : r * (q * p) = p * (q * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
    omega
  have hS1 : (p - q) * (p - q) + (q - r) * (q - r) + (r - p) * (r - p) =
      2 * (p * p) + 2 * (q * q) + 2 * (r * r) - 2 * (p * q) - 2 * (q * r) - 2 * (p * r) := by
    rw [hsq p q, hsq q r, hsq r p, Int.mul_comm r p]; omega
  have hId : 2 * ((p + q + r) * (p + q + r) * (p + q + r) - 27 * (p * (q * r))) =
      (p + q + r) * ((p - q) * (p - q) + (q - r) * (q - r) + (r - p) * (r - p)) +
      6 * (p * ((q - r) * (q - r)) + q * ((r - p) * (r - p)) + r * ((p - q) * (p - q))) := by
    rw [hL, hS1, hsq q r, hsq r p, hsq p q]
    have hmul2 : ∀ a b : Int, a * (2 * b) = 2 * (a * b) := fun a b => Int.mul_left_comm a 2 b
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub, hmul2]
    have f1 : q * (p * p) = p * (p * q) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have f2 : r * (p * p) = p * (p * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have f3 : r * (q * q) = q * (q * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have f4 : q * (p * q) = p * (q * q) := by simp only [Int.mul_left_comm]
    have f5 : q * (p * r) = p * (q * r) := by simp only [Int.mul_left_comm]
    have f6 : r * (p * q) = p * (q * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have f7 : r * (q * r) = q * (r * r) := by simp only [Int.mul_left_comm]
    have f8 : q * (r * p) = p * (q * r) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have f9 : r * (p * r) = p * (r * r) := by simp only [Int.mul_left_comm]
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9]
    omega
  have hsq1 : 0 ≤ (p - q) * (p - q) := int_sq_nonneg _
  have hsq2 : 0 ≤ (q - r) * (q - r) := int_sq_nonneg _
  have hsq3 : 0 ≤ (r - p) * (r - p) := int_sq_nonneg _
  have ht1 : 0 ≤ (p + q + r) * ((p - q) * (p - q) + (q - r) * (q - r) + (r - p) * (r - p)) :=
    Int.mul_nonneg (by omega) (by omega)
  have ht2 : 0 ≤ p * ((q - r) * (q - r)) := Int.mul_nonneg hp hsq2
  have ht3 : 0 ≤ q * ((r - p) * (r - p)) := Int.mul_nonneg hq hsq3
  have ht4 : 0 ≤ r * ((p - q) * (p - q)) := Int.mul_nonneg hr hsq1
  have ha27 : 27 * p * q * r = 27 * (p * (q * r)) := by simp only [Int.mul_assoc]
  rw [ha27]; omega

/-- **Universal Lemma 8 Cubic Vandermonde Identity (`∀ c1 c2 c3 : Int`, `c1 + c2 + c3 = 0`):**
With `S = c1² + c2² + c3²` and `V = (c1 - c2)(c2 - c3)(c1 - c3)`:
`2 * V² = S³ - 54 * (c1 * c2 * c3)²` (proved in 3 lines via symmetric reduction `P = (c1+c2)²`, `q = c1 c2`)! -/
theorem glennie_lemma8_vandermonde_identity (c1 c2 c3 : Int) (htr : c1 + c2 + c3 = 0) :
    let S := c1 * c1 + c2 * c2 + c3 * c3
    let V := (c1 - c2) * (c2 - c3) * (c1 - c3)
    2 * (V * V) = S * S * S - 54 * ((c1 * c2 * c3) * (c1 * c2 * c3)) := by
  have hc3 : c3 = -(c1 + c2) := by omega
  subst hc3
  dsimp only
  let p := c1 + c2
  let P := p * p
  let q := c1 * c2
  have hS : c1 * c1 + c2 * c2 + -(c1 + c2) * -(c1 + c2) = 2 * (P - q) := by
    rw [Int.neg_mul_neg]
    have hP : (c1 + c2) * (c1 + c2) = P := rfl
    have hp : P = c1 * c1 + 2 * q + c2 * c2 := by
      dsimp only [P, p, q]; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c2 c1]; omega
    rw [hP]; omega
  have hD : (c1 - c2) * (c1 - c2) = P - 4 * q := by
    have hp : P = c1 * c1 + 2 * q + c2 * c2 := by
      dsimp only [P, p, q]; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c2 c1]; omega
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c2 c1]; omega
  have hE : (c2 - -(c1 + c2)) * (c1 - -(c1 + c2)) = 2 * P + q := by
    have h1 : c2 - -(c1 + c2) = p + c2 := by dsimp only [p]; omega
    have h2 : c1 - -(c1 + c2) = p + c1 := by dsimp only [p]; omega
    rw [h1, h2]
    simp only [Int.add_mul, Int.mul_add]
    have hpp : p * p = P := rfl
    have h3 : p * c1 + c2 * p = P := by
      rw [Int.mul_comm c2 p, ← Int.mul_add]
    have h4 : c2 * c1 = q := Int.mul_comm c2 c1
    rw [hpp, h4]; omega
  have hV2 : ((c1 - c2) * (c2 - -(c1 + c2)) * (c1 - -(c1 + c2))) *
      ((c1 - c2) * (c2 - -(c1 + c2)) * (c1 - -(c1 + c2))) =
      (P - 4 * q) * ((2 * P + q) * (2 * P + q)) := by
    rw [← hD, ← hE]
    have hre : ((c1 - c2) * (c2 - -(c1 + c2)) * (c1 - -(c1 + c2))) *
        ((c1 - c2) * (c2 - -(c1 + c2)) * (c1 - -(c1 + c2))) =
        ((c1 - c2) * (c1 - c2)) * (((c2 - -(c1 + c2)) * (c1 - -(c1 + c2))) * ((c2 - -(c1 + c2)) * (c1 - -(c1 + c2)))) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    exact hre
  have hprod : (c1 * c2 * -(c1 + c2)) * (c1 * c2 * -(c1 + c2)) = P * (q * q) := by
    have : c1 * c2 * -(c1 + c2) = -(q * p) := by dsimp only [q, p]; rw [Int.mul_neg]
    rw [this, Int.neg_mul_neg]
    dsimp only [P]; simp only [Int.mul_comm, Int.mul_left_comm]
  rw [hV2, hS, hprod]
  -- Now 3-line degree-3 identity in two variables (P, q)!
  have hA : (2 * P + q) * (2 * P + q) = 4 * (P * P) + 4 * (P * q) + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c4 : (2 : Int) * 2 = 4 := rfl
    have e1 : 2 * P * (2 * P) = 4 * (P * P) := by
      have : 2 * P * (2 * P) = (2 * 2) * (P * P) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [this, c4]
    have e2 : 2 * P * q = 2 * (P * q) := Int.mul_assoc 2 P q
    have e3 : q * (2 * P) = 2 * (P * q) := by rw [Int.mul_comm q (2 * P), Int.mul_assoc]
    rw [e1, e2, e3]; omega
  have hL : 2 * ((P - 4 * q) * (4 * (P * P) + 4 * (P * q) + q * q)) =
      8 * (P * P * P) - 24 * (P * P * q) - 30 * (P * (q * q)) - 8 * (q * q * q) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : P * (4 * (P * P)) = 4 * (P * P * P) := by rw [Int.mul_left_comm, ← Int.mul_assoc P P P]
    have t2 : P * (4 * (P * q)) = 4 * (P * P * q) := by rw [Int.mul_left_comm, ← Int.mul_assoc P P q]
    have t3 : 4 * q * (4 * (P * P)) = 16 * (P * P * q) := by
      have c16 : (4 : Int) * 4 = 16 := rfl
      have : 4 * q * (4 * (P * P)) = (4 * 4) * (P * P * q) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [this, c16]
    have t4 : 4 * q * (4 * (P * q)) = 16 * (P * (q * q)) := by
      have c16 : (4 : Int) * 4 = 16 := rfl
      have : 4 * q * (4 * (P * q)) = (4 * 4) * (P * (q * q)) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [this, c16]
    have t5 : 4 * q * (q * q) = 4 * (q * q * q) := by simp only [Int.mul_assoc]
    rw [t1, t2, t3, t4, t5]; omega
  have hR : 2 * (P - q) * (2 * (P - q)) * (2 * (P - q)) =
      8 * (P * P * P) - 24 * (P * P * q) + 24 * (P * (q * q)) - 8 * (q * q * q) := by
    have hcube : (P - q) * (P - q) * (P - q) = P * P * P - 3 * (P * P * q) + 3 * (P * (q * q)) - q * q * q := by
      simp only [Int.sub_mul, Int.mul_sub]
      have s1 : q * P * P = P * P * q := by simp only [Int.mul_comm, Int.mul_left_comm]
      have s2 : P * q * P = P * P * q := by simp only [Int.mul_comm, Int.mul_left_comm]
      have s3 : q * P * q = P * (q * q) := by simp only [Int.mul_comm, Int.mul_left_comm]
      have s4 : P * q * q = P * (q * q) := Int.mul_assoc P q q
      have s5 : q * q * P = P * (q * q) := Int.mul_comm (q * q) P
      rw [s1, s2, s3, s4, s5]; omega
    have h8 : 2 * (P - q) * (2 * (P - q)) * (2 * (P - q)) = 8 * ((P - q) * (P - q) * (P - q)) := by
      have c8 : (2 : Int) * 2 * 2 = 8 := rfl
      have : 2 * (P - q) * (2 * (P - q)) * (2 * (P - q)) = (2 * 2 * 2) * ((P - q) * (P - q) * (P - q)) := by
        simp only [Int.mul_left_comm, Int.mul_assoc]
      rw [this, c8]
    rw [h8, hcube]; omega
  rw [hA, hL, hR]; omega

/-- **Universal Global Slice Ceiling `|Q|² ≤ (4/27)²` (Cleared Integer Form):**
Given `V² ≤ 4` (from `Lemma 8`), `|Im(x₁x₂x₃)|² ≤ N_A1 N_A2 N_A3` with `N_A1 + N_A2 + N_A3 ≤ D_A`,
and `|Im det M_B|² ≤ N_B1 N_B2 N_B3` with `N_B1 + N_B2 + N_B3 ≤ D_B` (all `≥ 0`),
`729 * (2 * V * mA * mB)² ≤ 16 * D_A³ * D_B³` — i.e., `|2 V mA mB / (D_A^{3/2} D_B^{3/2})| ≤ 4/27`! -/
theorem glennie_global_slice_bound_4_27 (V mA mB a1 a2 a3 b1 b2 b3 DA DB : Int)
    (hV : V * V ≤ 4)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (hSA : a1 + a2 + a3 ≤ DA)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hSB : b1 + b2 + b3 ≤ DB)
    (hmA : mA * mA ≤ a1 * a2 * a3)
    (hmB : mB * mB ≤ b1 * b2 * b3) :
    729 * ((2 * V * mA * mB) * (2 * V * mA * mB)) ≤
      16 * (DA * DA * DA) * (DB * DB * DB) := by
  have hDA : 0 ≤ DA := by omega
  have hDB : 0 ≤ DB := by omega
  have hcube_mono : ∀ x y : Int, 0 ≤ x → x ≤ y → x * x * x ≤ y * y * y := by
    intro x y hx hxy
    have hy : 0 ≤ y := by omega
    have h2 : x * x ≤ y * y := Int.le_trans (int_mul_le_mul_of_nonneg_right hxy hx)
      (by rw [Int.mul_comm y x, Int.mul_comm y y]; exact int_mul_le_mul_of_nonneg_right hxy hy)
    exact Int.le_trans (int_mul_le_mul_of_nonneg_right h2 hx)
      (by rw [Int.mul_comm (y*y) x, Int.mul_comm (y*y) y]; exact int_mul_le_mul_of_nonneg_right hxy (Int.mul_nonneg hy hy))
  have hA : 27 * (mA * mA) ≤ DA * DA * DA := by
    have h1 : 27 * (mA * mA) ≤ 27 * (a1 * a2 * a3) := by omega
    have h2 : 27 * (a1 * a2 * a3) ≤ (a1 + a2 + a3) * (a1 + a2 + a3) * (a1 + a2 + a3) := by
      have := glennie_amgm3_sos_int a1 a2 a3 ha1 ha2 ha3
      simp only [Int.mul_assoc] at this ⊢; exact this
    exact Int.le_trans h1 (Int.le_trans h2 (hcube_mono _ _ (by omega) hSA))
  have hB : 27 * (mB * mB) ≤ DB * DB * DB := by
    have h1 : 27 * (mB * mB) ≤ 27 * (b1 * b2 * b3) := by omega
    have h2 : 27 * (b1 * b2 * b3) ≤ (b1 + b2 + b3) * (b1 + b2 + b3) * (b1 + b2 + b3) := by
      have := glennie_amgm3_sos_int b1 b2 b3 hb1 hb2 hb3
      simp only [Int.mul_assoc] at this ⊢; exact this
    exact Int.le_trans h1 (Int.le_trans h2 (hcube_mono _ _ (by omega) hSB))
  have hAB : (27 * (mA * mA)) * (27 * (mB * mB)) ≤ (DA * DA * DA) * (DB * DB * DB) := by
    have h1 := int_mul_le_mul_of_nonneg_right hA (by have := int_sq_nonneg mB; omega : 0 ≤ 27 * (mB * mB))
    have h2 : (DA * DA * DA) * (27 * (mB * mB)) ≤ (DA * DA * DA) * (DB * DB * DB) := by
      rw [Int.mul_comm (DA*DA*DA), Int.mul_comm (DA*DA*DA)]
      exact int_mul_le_mul_of_nonneg_right hB (Int.mul_nonneg (Int.mul_nonneg hDA hDA) hDA)
    exact Int.le_trans h1 h2
  have hV4 : 4 * (V * V) ≤ 16 := by omega
  have hAB0 : 0 ≤ (27 * (mA * mA)) * (27 * (mB * mB)) :=
    Int.mul_nonneg (by have := int_sq_nonneg mA; omega) (by have := int_sq_nonneg mB; omega)
  have hstep1 : (4 * (V * V)) * ((27 * (mA * mA)) * (27 * (mB * mB))) ≤
      16 * ((27 * (mA * mA)) * (27 * (mB * mB))) :=
    int_mul_le_mul_of_nonneg_right hV4 hAB0
  have hstep2 : 16 * ((27 * (mA * mA)) * (27 * (mB * mB))) ≤ 16 * ((DA * DA * DA) * (DB * DB * DB)) := by
    rw [Int.mul_comm 16, Int.mul_comm 16]
    exact int_mul_le_mul_of_nonneg_right hAB (by omega)
  have hLHS : 729 * ((2 * V * mA * mB) * (2 * V * mA * mB)) =
      (4 * (V * V)) * ((27 * (mA * mA)) * (27 * (mB * mB))) := by
    have c1 : (729 : Int) * 4 = 2916 := rfl
    have c2 : (4 : Int) * (27 * 27) = 2916 := rfl
    have c3 : (2 : Int) * 2 = 4 := rfl
    have eL : 729 * ((2 * V * mA * mB) * (2 * V * mA * mB)) =
        (729 * (2 * 2)) * (V * V * (mA * mA) * (mB * mB)) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    have eR : (4 * (V * V)) * ((27 * (mA * mA)) * (27 * (mB * mB))) =
        (4 * (27 * 27)) * (V * V * (mA * mA) * (mB * mB)) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    rw [eL, eR, c3, c1, c2]
  rw [hLHS, Int.mul_assoc 16]
  exact Int.le_trans hstep1 hstep2

/-- **Sharp Vandermonde Frame Constant `1 / 54`:** `(4 / 27) / (2 · 2 · 2) = 1 / 54`. -/
theorem glennie_vandermonde_frame_constant_1_54 :
    eqv (mul (frac 4 27 (by omega)) (frac 1 8 (by omega))) (frac 1 54 (by omega)) := rfl

/-- **Universal Sub-Family Cubic SOS Identity (`4/27 - t²(1 - t) = (3t - 2)²(3t + 1) / 27 ≥ 0`):**
Exact cleared-denominator `Int` certificate behind the 7-variable `GlennieQutritProtocol` bound! -/
theorem glennie_subfamily_cubic_sos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) (_hle : p ≤ q) :
    27 * (p * p * (q - p)) ≤ 4 * (q * q * q) := by
  have hsq : (3 * p - 2 * q) * (3 * p - 2 * q) = 9 * (p * p) - 12 * (p * q) + 4 * (q * q) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c9 : (3 : Int) * 3 = 9 := rfl
    have c6 : (3 : Int) * 2 = 6 := rfl
    have c4 : (2 : Int) * 2 = 4 := rfl
    have e1 : 3 * p * (3 * p) = 9 * (p * p) := by
      have : 3 * p * (3 * p) = (3 * 3) * (p * p) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [this, c9]
    have e2 : 3 * p * (2 * q) = 6 * (p * q) := by
      have : 3 * p * (2 * q) = (3 * 2) * (p * q) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [this, c6]
    have e3 : 2 * q * (3 * p) = 6 * (p * q) := by rw [Int.mul_comm (2 * q) (3 * p), e2]
    have e4 : 2 * q * (2 * q) = 4 * (q * q) := by
      have : 2 * q * (2 * q) = (2 * 2) * (q * q) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [this, c4]
    rw [e1, e2, e3, e4]; omega
  have hId : 4 * (q * q * q) - 27 * (p * p * (q - p)) =
      (3 * p - 2 * q) * (3 * p - 2 * q) * (3 * p + q) := by
    rw [hsq, Int.mul_sub, Int.mul_add, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have t1 : 9 * (p * p) * (3 * p) = 27 * (p * p * p) := by
      have c : (9 : Int) * 3 = 27 := rfl
      have : 9 * (p * p) * (3 * p) = (9 * 3) * (p * p * p) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [this, c]
    have t2 : 12 * (p * q) * (3 * p) = 36 * (p * p * q) := by
      have c : (12 : Int) * 3 = 36 := rfl
      have : 12 * (p * q) * (3 * p) = (12 * 3) * (p * p * q) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [this, c]
    have t3 : 4 * (q * q) * (3 * p) = 12 * (p * (q * q)) := by
      have c : (4 : Int) * 3 = 12 := rfl
      have : 4 * (q * q) * (3 * p) = (4 * 3) * (p * (q * q)) := by simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      rw [this, c]
    have t4 : 9 * (p * p) * q = 9 * (p * p * q) := Int.mul_assoc 9 (p * p) q
    have t5 : 12 * (p * q) * q = 12 * (p * (q * q)) := by simp only [Int.mul_assoc]
    have t6 : 4 * (q * q) * q = 4 * (q * q * q) := Int.mul_assoc 4 (q * q) q
    rw [t1, t2, t3, t4, t5, t6]; omega
  have hnn : 0 ≤ (3 * p - 2 * q) * (3 * p - 2 * q) * (3 * p + q) :=
    Int.mul_nonneg (int_sq_nonneg _) (by omega)
  omega

end Pillar2_OctonionicGlennieClifford

-- ============================================================================
-- SECTION 3 (PILLAR 3): KIMI K2.5 RL EQ.(1), TOGGLE EQ.(2), PARL & KESTREL
-- ============================================================================

namespace Pillar3_KimiToggleParlKestrel

open RatQ

/-- A rollout record `(len, ok)` with integer token length and binary outcome. -/
structure Rollout where
  len : Nat
  ok : Bool
deriving DecidableEq

def rVal (b : Bool) : Int := if b then 1 else 0
def countOk (rs : List Rollout) : Nat := (rs.filter (fun r => r.ok)).length
def countBad (rs : List Rollout) : Nat := (rs.filter (fun r => !r.ok)).length
def sumLen (rs : List Rollout) : Nat := rs.foldr (fun r acc => r.len + acc) 0
def sumLenOk (rs : List Rollout) : Nat := rs.foldr (fun r acc => (if r.ok then r.len else 0) + acc) 0
def sumLenBad (rs : List Rollout) : Nat := rs.foldr (fun r acc => (if !r.ok then r.len else 0) + acc) 0

theorem countOk_add_countBad (rs : List Rollout) : countOk rs + countBad rs = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    unfold countOk countBad at *
    cases h : r.ok <;> simp [h] at ih ⊢ <;> omega

theorem sumLenOk_add_sumLenBad (rs : List Rollout) : sumLenOk rs + sumLenBad rs = sumLen rs := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    unfold sumLenOk sumLenBad sumLen at *
    cases h : r.ok <;> simp [h] at ih ⊢ <;> omega

/-- Sequence-normalized GRPO advantage sum `∑_j (K · r_j - k_ok)` is identically `0`! -/
def seqAdvScaledSum (K kOk : Int) (rs : List Rollout) : Int :=
  rs.foldr (fun r acc => (K * rVal r.ok - kOk) + acc) 0

theorem seqAdvScaledSum_eval (K kOk : Int) (rs : List Rollout) :
    seqAdvScaledSum K kOk rs = K * (countOk rs : Int) - kOk * (rs.length : Int) := by
  induction rs with
  | nil => simp [seqAdvScaledSum, countOk]
  | cons r rest ih =>
    unfold seqAdvScaledSum countOk at *
    cases h : r.ok
    · simp only [List.foldr, List.filter, List.length, h]
      rw [ih]
      simp only [rVal, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_sub]
      have hlen : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [hlen, Int.mul_add, Int.mul_one]; omega
    · simp only [List.foldr, List.filter, List.length, h]
      rw [ih]
      simp only [rVal, ↓reduceIte, Int.mul_one]
      have hlen : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      have hc : (((List.filter (fun r => r.ok) rest).length + 1 : Nat) : Int) =
          ((List.filter (fun r => r.ok) rest).length : Int) + 1 := by omega
      rw [hlen, hc, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]; omega

/-- **GRPO Sequence-Normalized Zero-Sum Identity:** `∑_j (r_j - r̄) = 0` identically for ALL batches! -/
theorem grpo_seq_norm_sum_zero (rs : List Rollout) :
    seqAdvScaledSum (rs.length : Int) (countOk rs : Int) rs = 0 := by
  rw [seqAdvScaledSum_eval, Int.mul_comm]
  omega

/-- Kimi K2.5 Eq. (1) token-summed unnormalized advantage numerator `∑_j |y_j| (K · r_j - k_ok)`. -/
def eq1ScaledSum (K kOk : Int) (rs : List Rollout) : Int :=
  rs.foldr (fun r acc => (r.len : Int) * (K * rVal r.ok - kOk) + acc) 0

theorem eq1ScaledSum_eval (K kOk : Int) (rs : List Rollout) :
    eq1ScaledSum K kOk rs = K * (sumLenOk rs : Int) - kOk * (sumLen rs : Int) := by
  induction rs with
  | nil => simp [eq1ScaledSum, sumLenOk, sumLen]
  | cons r rest ih =>
    unfold eq1ScaledSum sumLenOk sumLen at *
    cases h : r.ok
    · simp only [List.foldr, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [ih]
      simp only [rVal, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_sub]
      rw [Int.natCast_add, Int.mul_add, Int.mul_neg, Int.mul_comm (r.len : Int) kOk]; omega
    · simp only [List.foldr, h, ↓reduceIte]
      rw [ih]
      simp only [rVal, ↓reduceIte, Int.mul_one]
      rw [Int.natCast_add, Int.natCast_add, Int.mul_add, Int.mul_add, Int.mul_sub,
          Int.mul_comm (r.len : Int) K, Int.mul_comm (r.len : Int) kOk]; omega

/-- **Universal Kimi K2.5 Eq. (1) Covariance Bias Identity:**
For ANY batch `rs` with `K = |rs|`, `N = ∑|y_j|`, `k₊ = countOk`, `k₋ = countBad`,
`L₊ = sumLenOk`, `L₋ = sumLenBad`:
`∑_j |y_j| (K · r_j - k₊) = k₋ · L₊ - k₊ · L₋`!
Equivalently, dividing by `K · N`: `Σ_A = p (1 - p) (μ₊ - μ₋) / L̄`! -/
theorem eq1_net_adv_covariance_identity (rs : List Rollout) :
    eq1ScaledSum (rs.length : Int) (countOk rs : Int) rs =
    (countBad rs : Int) * (sumLenOk rs : Int) - (countOk rs : Int) * (sumLenBad rs : Int) := by
  rw [eq1ScaledSum_eval]
  have hc : (rs.length : Int) = (countOk rs : Int) + (countBad rs : Int) := by
    have := countOk_add_countBad rs; omega
  have hl : (sumLen rs : Int) = (sumLenOk rs : Int) + (sumLenBad rs : Int) := by
    have := sumLenOk_add_sumLenBad rs; omega
  rw [hc, hl, Int.add_mul, Int.mul_add]; omega

/-- Exact rational form of Eq. (1) net advantage bias `Σ_A = (k₋ L₊ - k₊ L₋) / (K N)` vs
`p (1 - p) (μ₊ - μ₋) / L̄` for ALL batches with `k₊ > 0, k₋ > 0, N > 0`! -/
theorem eq1_net_adv_rat_covariance (rs : List Rollout)
    (hpos : 0 < countOk rs) (hneg : 0 < countBad rs) (hN : 0 < sumLen rs) :
    let K := rs.length
    have hK : 0 < K := by have := countOk_add_countBad rs; omega
    let sigmaA := frac (eq1ScaledSum (K : Int) (countOk rs : Int) rs) (K * sumLen rs) (Nat.mul_pos hK hN)
    let p := frac (countOk rs : Int) K hK
    let oneMinusP := frac (countBad rs : Int) K hK
    let muPos := frac (sumLenOk rs : Int) (countOk rs) hpos
    let muNeg := frac (sumLenBad rs : Int) (countBad rs) hneg
    let invLbar := frac (K : Int) (sumLen rs) hN
    eqv sigmaA (mul (mul (mul p oneMinusP) (sub muPos muNeg)) invLbar) := by
  intro K hK sigmaA p oneMinusP muPos muNeg invLbar
  unfold eqv sigmaA p oneMinusP muPos muNeg invLbar mul sub add neg frac denInt
  rw [eq1_net_adv_covariance_identity]
  dsimp only
  simp only [Int.natCast_mul]
  generalize (countOk rs : Int) = a
  generalize (countBad rs : Int) = b
  generalize (sumLenOk rs : Int) = lp
  generalize (sumLenBad rs : Int) = lm
  generalize (K : Int) = kk
  generalize (sumLen rs : Int) = nn
  have h1 : (b * lp - a * lm) * (kk * kk * (a * b) * nn) =
      (a * b * (lp * b + -lm * a) * kk) * (kk * nn) := by
    have hsub : lp * b + -lm * a = b * lp - a * lm := by
      rw [Int.mul_comm lp b, Int.neg_mul, Int.mul_comm lm a]; omega
    rw [hsub]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  exact h1

/-- Longer correct rollouts (`μ₊ > μ₋`, i.e., `k₋ L₊ > k₊ L₋`) strictly force `Σ_A > 0`;
longer wrong rollouts (`k₋ L₊ < k₊ L₋`) strictly force `Σ_A < 0`! -/
theorem eq1_net_adv_sign_dichotomy (rs : List Rollout) :
    (0 < eq1ScaledSum (rs.length : Int) (countOk rs : Int) rs ↔
      (countOk rs : Int) * (sumLenBad rs : Int) < (countBad rs : Int) * (sumLenOk rs : Int)) ∧
    (eq1ScaledSum (rs.length : Int) (countOk rs : Int) rs < 0 ↔
      (countBad rs : Int) * (sumLenOk rs : Int) < (countOk rs : Int) * (sumLenBad rs : Int)) ∧
    (eq1ScaledSum (rs.length : Int) (countOk rs : Int) rs = 0 ↔
      (countBad rs : Int) * (sumLenOk rs : Int) = (countOk rs : Int) * (sumLenBad rs : Int)) := by
  rw [eq1_net_adv_covariance_identity]
  exact ⟨by omega, by omega, by omega⟩

/-- Exact Kimi K2.5 Eq. (1) witnesses (`1/6`, `45/136`, `-1/3`, `0`). -/
theorem eq1_kimi_exact_witnesses :
    let b1 : List Rollout := [⟨200, true⟩, ⟨200, true⟩, ⟨100, false⟩, ⟨100, false⟩]
    let b2 : List Rollout := [⟨500, true⟩, ⟨400, true⟩, ⟨300, true⟩,
                              ⟨100, false⟩, ⟨100, false⟩, ⟨100, false⟩, ⟨100, false⟩, ⟨100, false⟩]
    let b3 : List Rollout := [⟨80, true⟩, ⟨120, true⟩, ⟨400, false⟩, ⟨600, false⟩]
    let b4 : List Rollout := [⟨150, true⟩, ⟨150, true⟩, ⟨150, false⟩, ⟨150, false⟩]
    eqv (frac (eq1ScaledSum 4 (countOk b1) b1) (4 * sumLen b1) (by decide)) (frac 1 6 (by omega)) ∧
    eqv (frac (eq1ScaledSum 8 (countOk b2) b2) (8 * sumLen b2) (by decide)) (frac 45 136 (by omega)) ∧
    eqv (frac (eq1ScaledSum 4 (countOk b3) b3) (4 * sumLen b3) (by decide)) (frac (-1) 3 (by omega)) ∧
    eqv (frac (eq1ScaledSum 4 (countOk b4) b4) (4 * sumLen b4) (by decide)) zero :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Toggle Eq. (2) Phase-0 Gated Reward:**
`r̃(x, y_j) = r_j` if `(p < λ ∨ |y_j| ≤ B)`, else `0`. -/
def togglePhase0Reward (p lam : RatQ) (B : Nat) (r : Rollout) : Int :=
  if r.ok then (if lt p lam ∨ r.len ≤ B then 1 else 0) else 0

/-- **Universal Toggle Phase-0 Total Zero-Gradient Freeze Theorem:**
For ANY batch `rs` (`K ≥ 1`), ANY threshold `λ`, and ANY frozen budget `B`, if pass rate `p ≥ λ`
AND every correct rollout exceeds `B`, then `r̃(x, y_j) = 0` for EVERY rollout, so the batch mean
`r̃̄ = 0` and EVERY rollout receives EXACT ZERO advantage `r̃_j - r̃̄ = 0`! -/
theorem toggle_phase0_total_freeze (rs : List Rollout) (p lam : RatQ) (B : Nat)
    (hge : le lam p) (hall : ∀ r ∈ rs, r.ok = true → B < r.len) :
    (∀ r ∈ rs, togglePhase0Reward p lam B r = 0) ∧
    (rs.foldr (fun r acc => togglePhase0Reward p lam B r + acc) 0 = 0) := by
  have hnotlt : ¬ lt p lam := by
    unfold le lt at *; omega
  have hzero : ∀ r ∈ rs, togglePhase0Reward p lam B r = 0 := by
    intro r hr
    unfold togglePhase0Reward
    cases hok : r.ok
    · rfl
    · have hgt := hall r hr hok
      have hcond : ¬ (lt p lam ∨ r.len ≤ B) := by
        intro h; rcases h with h1 | h2; exact hnotlt h1; omega
      simp [hcond]
  refine ⟨hzero, ?_⟩
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    have hhead : togglePhase0Reward p lam B r = 0 := hzero r (List.Mem.head rest)
    have htail : rest.foldr (fun x acc => togglePhase0Reward p lam B x + acc) 0 = 0 :=
      ih (fun x hx => hall x (List.Mem.tail r hx)) (fun x hx => hzero x (List.Mem.tail r hx))
    simp [List.foldr, hhead, htail]

/-- **Toggle Phase-0 Equivalence of Long Correct & Wrong Rollouts:**
Whenever `p ≥ λ`, every over-budget correct rollout (`r.ok = true, r.len > B`) has identical
gated reward `0` (and hence identical negative advantage `-r̃̄`) as every wrong rollout (`r.ok = false`)! -/
theorem toggle_phase0_long_equals_wrong (p lam : RatQ) (B : Nat) (rLong rWrong : Rollout)
    (hge : le lam p) (hok : rLong.ok = true) (hgt : B < rLong.len) (hbad : rWrong.ok = false) :
    togglePhase0Reward p lam B rLong = togglePhase0Reward p lam B rWrong := by
  have hnotlt : ¬ lt p lam := by unfold le lt at *; omega
  have hcond : ¬ (lt p lam ∨ rLong.len ≤ B) := by
    intro h; rcases h with h1 | h2; exact hnotlt h1; omega
  unfold togglePhase0Reward
  simp [hok, hbad, hcond]

/-- **Universal Discontinuous Sign-Flip Jump at `p = λ`:**
Stepping from `p_below = λ - 1/K` (gate OFF: `A_below = 1 - (λ - 1/K)`) to `p_at = λ`
(gate ON with over-budget fraction `q`: `A_at = -λ(1 - q)`) produces exact jump
`A_at - A_below = -(1 + 1/K - λ q)`! -/
theorem toggle_boundary_sign_flip_universal (lam q : RatQ) (K : Nat) (hK : 0 < K) :
    let invK := frac 1 K hK
    let A_below := sub one (sub lam invK)
    let A_at := neg (mul lam (sub one q))
    let expected := neg (sub (add one invK) (mul lam q))
    eqv (sub A_at A_below) expected := by
  intro invK A_below A_at expected
  unfold eqv A_at A_below expected invK sub add neg mul one ofInt frac denInt
  dsimp only
  simp only [Nat.one_mul, Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul]
  generalize (lam.num : Int) = ln; generalize (lam.den : Int) = ld
  generalize (q.num : Int) = qn; generalize (q.den : Int) = qd
  generalize (K : Int) = kk
  simp only [Int.mul_add, Int.mul_neg,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

/-- Exact Toggle boundary witness (`λ = 3/4, K = 16, q = 1/2`: `+5/16 → -3/8`, jump `-11/16`). -/
theorem toggle_boundary_witness_neg_11_16 :
    let lam := frac 3 4 (by omega)
    let q := frac 1 2 (by omega)
    let invK := frac 1 16 (by omega)
    let A_below := sub one (sub lam invK)
    let A_at := neg (mul lam (sub one q))
    eqv A_below (frac 5 16 (by omega)) ∧
    eqv A_at (frac (-3) 8 (by omega)) ∧
    eqv (sub A_at A_below) (frac (-11) 16 (by omega)) :=
  ⟨rfl, rfl, rfl⟩

/-- **PARL CriticalSteps Width-Invariance:** Spawning `M ≥ 1` 1-step dummy subagents adds
exact `max = 1` critical step (total stage cost `1 + 1 = 2`), independent of cohort width `M`! -/
def maxNatList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxNatList xs)

theorem maxNatList_replicate_one (M : Nat) (hM : 1 ≤ M) :
    maxNatList (List.replicate M 1) = 1 := by
  cases M with
  | zero => omega
  | succ k =>
    induction k with
    | zero => rfl
    | succ j ih =>
      simp only [List.replicate, maxNatList] at ih ⊢
      rw [ih (by omega)]; rfl

theorem parl_criticalSteps_dummy_width_invariant (M : Nat) (hM : 1 ≤ M) :
    1 + maxNatList (List.replicate M 1) = 2 := by
  rw [maxNatList_replicate_one M hM]

/-- **PARL Dummy-Subagent Dominance Threshold:**
Whenever `λ₁ + λ₂ > r_perf_serial - r_perf_dummy`, spawning 1-step dummy subagents (`r_par = r_fin = 1`)
strictly dominates honest serial execution (`r_par = r_fin = 0`)! -/
theorem parl_dummy_dominates_serial (lam1 lam2 rPerfSerial rPerfDummy : RatQ)
    (h : lt (sub rPerfSerial rPerfDummy) (add lam1 lam2)) :
    lt rPerfSerial (add (add lam1 lam2) rPerfDummy) := by
  unfold lt sub add neg denInt at h
  unfold lt add denInt
  dsimp only at h ⊢
  simp only [Int.natCast_mul] at h ⊢
  generalize (lam1.num : Int) = a1 at h ⊢; generalize (lam1.den : Int) = d1 at h ⊢
  generalize (lam2.num : Int) = a2 at h ⊢; generalize (lam2.den : Int) = d2 at h ⊢
  generalize (rPerfSerial.num : Int) = rs at h ⊢; generalize (rPerfSerial.den : Int) = ds at h ⊢
  generalize (rPerfDummy.num : Int) = rd at h ⊢; generalize (rPerfDummy.den : Int) = dd at h ⊢
  have hexp :
      (rs * dd + -rd * ds) * (d1 * d2) < (a1 * d2 + a2 * d1) * (ds * dd) →
      rs * (d1 * d2 * dd) < ((a1 * d2 + a2 * d1) * dd + rd * (d1 * d2)) * ds := by
    intro hlt
    rw [Int.add_mul, Int.neg_mul, Int.neg_mul] at hlt
    rw [Int.add_mul]
    have e1 : rs * dd * (d1 * d2) = rs * (d1 * d2 * dd) := by simp only [Int.mul_comm, Int.mul_left_comm]
    have e2 : rd * ds * (d1 * d2) = rd * (d1 * d2) * ds := by simp only [Int.mul_comm, Int.mul_left_comm]
    have e3 : (a1 * d2 + a2 * d1) * (ds * dd) = (a1 * d2 + a2 * d1) * dd * ds := by simp only [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, e3] at hlt; omega
  exact hexp h

/-- **Kestrel `applyTopicDecay` Exact `25 / 7` Non-Reciprocal Asymmetry:**
`(1.25) / (0.35) = 25 / 7 > 3`. -/
theorem kestrel_decay_asymmetry_25_7 :
    let fast := frac 125 100 (by omega)
    let slow := frac 35 100 (by omega)
    let ratio := mul fast (inv slow (by decide))
    eqv ratio (frac 25 7 (by omega)) ∧ lt (ofInt 3) ratio :=
  ⟨rfl, by decide⟩

end Pillar3_KimiToggleParlKestrel

-- ============================================================================
-- SECTION 4 (PILLAR 4): COSMIC-CENSORSHIP CUTOFF, KUGELBLITZ QUARTIC, &
-- `taitin916` NYQUIST ZERO-ALIASING + CERTIFIED LIPSCHITZ REPAIR
-- ============================================================================

namespace Pillar4_CensorshipNyquistLipschitz

open RatQ

/-- **Asymptotically Flat (`Λ = 0`) Finite-`l` Graviton-Occupation Escape:**
For ANY `bY ≥ 1` and ANY fixed active year `l ≥ 1`, choosing `R_ratio = 2^(2 * bY * l + 10)`
(unbounded in asymptotically flat `Λ = 0` spacetime) satisfies
`h_l⁴ · R_ratio² / (64 · (315/100)²) > 1600 > 1` with `h_l = 2^(-bY * l)`! -/
theorem graviton_occupation_af_escape (bY l : Nat) :
    let k := bY * l
    let h4_den := 2 ^ (4 * k)
    let R_ratio := 2 ^ (2 * k + 10)
    let N_cell_lb := frac ((R_ratio * R_ratio : Nat) : Int) (h4_den * 64 * 315 * 315)
      (by have h1 : 0 < 2 ^ (4 * k) := Nat.pow_pos (by omega); exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 (by omega)) (by omega)) (by omega))
    lt (ofInt 1600) (mul N_cell_lb (ofInt 10000)) := by
  intro k h4_den R_ratio N_cell_lb
  dsimp only [N_cell_lb, R_ratio, h4_den]
  unfold lt ofInt mul frac denInt; dsimp only
  simp only [Nat.mul_one, Int.natCast_one, Int.mul_one]
  -- R_ratio * R_ratio = 2^(4k + 20) = 2^(4k) * 2^20 = 2^(4k) * 1048576!
  have hpow : 2 ^ (2 * k + 10) * 2 ^ (2 * k + 10) = 2 ^ (4 * k) * 1048576 := by
    rw [← Nat.pow_add]
    have hexp : 2 * k + 10 + (2 * k + 10) = 4 * k + 20 := by omega
    rw [hexp, Nat.pow_add]
  rw [hpow]
  have hpos : 0 < 2 ^ (4 * k) := Nat.pow_pos (by omega)
  have hcast : ((2 ^ (4 * k) * 1048576 : Nat) : Int) = ((2 ^ (4 * k) : Nat) : Int) * 1048576 := by
    rw [Int.natCast_mul]; rfl
  have hcast2 : ((2 ^ (4 * k) * 64 * 315 * 315 : Nat) : Int) = ((2 ^ (4 * k) : Nat) : Int) * 6350400 := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    have c : ((64 : Nat) : Int) * ((315 : Nat) : Int) * ((315 : Nat) : Int) = 6350400 := rfl
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc ((64 : Nat) : Int), c]
  rw [hcast, hcast2]
  have hposI : (0 : Int) < ((2 ^ (4 * k) : Nat) : Int) := ofNat_pos_of_pos hpos
  have hcmp : (1600 : Int) * 6350400 < 1048576 * 10000 := by omega
  have hmul := int_mul_lt_mul_of_pos_right hcmp hposI
  simp only [Int.mul_comm, Int.mul_assoc] at hmul ⊢
  exact hmul

/-- **Unconditional Asymptotically-Flat (`Λ = 0`) Asymptotic Graviton-Starvation Cutoff:**
For ANY finite initial scale `R_ratio ≥ 1` and ANY `bY ≥ 1`, there exists `l_*` such that
for ALL `l ≥ l_*`, `2^(-(bY * l)) · R_ratio² < 4 · (314 / 100)` (i.e. `N_tot < 1` unconditionally!). -/
theorem graviton_occupation_asymptotic_kill (R_ratio bY : Nat) (hbY : 1 ≤ bY) :
    ∃ l_star : Nat, ∀ l : Nat, l_star ≤ l →
      100 * (R_ratio * R_ratio) < 4 * 314 * 2 ^ (bY * l) := by
  -- Use elementary inequality n < 2^n for all n : Nat!
  have hlt2 : ∀ n : Nat, n < 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
  refine ⟨R_ratio * R_ratio + 1, ?_⟩
  intro l hl
  have hle : R_ratio * R_ratio + 1 ≤ bY * l := by
    have : l ≤ bY * l := Nat.le_mul_of_pos_left l hbY
    omega
  have hpow : 2 ^ (R_ratio * R_ratio + 1) ≤ 2 ^ (bY * l) := Nat.pow_le_pow_right (by omega) hle
  have hlt : R_ratio * R_ratio < 2 ^ (bY * l) := Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (hlt2 _)) hpow
  omega

/-- Universal base-10 to base-2 exponent bridge (`10^3 < 2^10`) avoiding huge kernel reductions. -/
theorem hubble_exp_bridge (e1 k e2 n C : Nat)
    (he1 : e1 ≤ 3 * k) (hsp : 10 * k = e2 + n) (hC : 2 ^ e2 < C) :
    10 ^ e1 < C * 2 ^ n := by
  have h10 : 10 ^ 3 < 2 ^ 10 := by decide
  have hpow_le : ∀ a b m : Nat, a ≤ b → a ^ m ≤ b ^ m := by
    intro a b m hab
    induction m with
    | zero => exact Nat.le_refl 1
    | succ j ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih hab
  have h1 : 10 ^ e1 ≤ (10 ^ 3) ^ k := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) he1
  have h2 : (10 ^ 3) ^ k ≤ (2 ^ 10) ^ k := hpow_le _ _ k (Nat.le_of_lt h10)
  have h3 : (2 ^ 10) ^ k = 2 ^ e2 * 2 ^ n := by
    rw [← Nat.pow_mul, hsp, Nat.pow_add]
  have h5 : 2 ^ e2 * 2 ^ n < C * 2 ^ n :=
    Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos (Nat.succ_pos 1))
  rw [← h3] at h5
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h5

/-- Exact Hubble-capped `l = 2` (`N_cell < 10⁻¹⁸`, `h₂⁻⁴ = (2²⁰⁰)⁴ = 2⁸⁰⁰`) and
`l = 5` (`N_tot < 10⁻²⁸`, `h₅⁻¹ = (2²⁵⁰)² = 2⁵⁰⁰`) confirmation. -/
theorem hubble_l2_l5_starvation_confirmation :
    (10 ^ 244 < 64 * 314 * 314 * (2 ^ 200) ^ 4) ∧
    (10 ^ 152 < 4 * 314 * (2 ^ 250) ^ 2) := by
  have hbridge2 : ∀ (e1 k e2 a b C : Nat),
      e1 ≤ 3 * k → 10 * k = e2 + a * b → 2 ^ e2 < C → 10 ^ e1 < C * (2 ^ a) ^ b := by
    intro e1 k e2 a b C he1 hsp hC
    have h := hubble_exp_bridge e1 k e2 (a * b) C he1 hsp hC
    rw [Nat.pow_mul] at h; exact h
  exact ⟨hbridge2 244 82 20 200 4 (64 * 314 * 314) (by omega) rfl (by decide),
         hbridge2 152 51 10 250 2 (4 * 314) (by omega) rfl (by decide)⟩

/-- **Tier II Kugelblitz Quartic `q_sat(r̄) = r̄³(r̄ - 1)`:** Strict monotonicity on `r̄ ≥ 1`
and tightened rational bracket `(313431/250000, 50149/40000)` (`1.253724 < r̄ < 1.253725`)! -/
def qSat (r : RatQ) : RatQ := mul (mul (sq r) r) (sub r one)

theorem qSat_strict_mono_ge_one (r1 r2 : RatQ) (h1 : le one r1) (h12 : lt r1 r2) :
    lt (qSat r1) (qSat r2) := by
  -- Use direct Int expansion with cleared denominators: r1 = a/b, r2 = c/d => a ≥ b > 0, a*d < c*b
  unfold qSat lt le sq mul sub add neg one ofInt denInt at *
  dsimp only at *
  simp only [Nat.mul_one, Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul] at *
  have hb : 0 < (r1.den : Int) := ofNat_pos_of_pos r1.den_pos
  have hd : 0 < (r2.den : Int) := ofNat_pos_of_pos r2.den_pos
  generalize (r1.num : Int) = a at h1 h12 ⊢
  generalize (r1.den : Int) = b at h1 h12 hb ⊢
  generalize (r2.num : Int) = c at h12 ⊢
  generalize (r2.den : Int) = d at h12 hd ⊢
  let x := a * d
  let y := c * b
  let u := b * d
  have hu : 0 < u := Int.mul_pos hb hd
  have hxu : u ≤ x := int_mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hd)
  have hxy : x < y := h12
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  have hdiff : x * x * x * (x - u) < y * y * y * (y - u) := by
    have h2 : x * x < y * y := Int.lt_of_lt_of_le (int_mul_lt_mul_of_pos_right hxy hxpos)
      (by rw [Int.mul_comm y x, Int.mul_comm y y]; exact int_mul_le_mul_of_nonneg_right (Int.le_of_lt hxy) (Int.le_of_lt hypos))
    have h3 : x * x * x < y * y * y := Int.lt_of_lt_of_le (int_mul_lt_mul_of_pos_right h2 hxpos)
      (by rw [Int.mul_comm (y*y) x, Int.mul_comm (y*y) y]; exact int_mul_le_mul_of_nonneg_right (Int.le_of_lt hxy) (Int.mul_nonneg (Int.le_of_lt hypos) (Int.le_of_lt hypos)))
    have hsub1 : 0 ≤ x - u := by omega
    have hsub2 : x - u < y - u := by omega
    have step1 : x * x * x * (x - u) ≤ y * y * y * (x - u) :=
      int_mul_le_mul_of_nonneg_right (Int.le_of_lt h3) hsub1
    have step2 : y * y * y * (x - u) < y * y * y * (y - u) := by
      rw [Int.mul_comm (y*y*y), Int.mul_comm (y*y*y)]
      exact int_mul_lt_mul_of_pos_right hsub2 (Int.mul_pos (Int.mul_pos hypos hypos) hypos)
    omega
  have eL : a * a * a * (a + -b) * (d * d * d * d) = x * x * x * (x - u) := by
    dsimp only [x, u]
    have s1 : (a + -b) * d = a * d - b * d := by rw [Int.add_mul, Int.neg_mul]; omega
    have s2 : a * a * a * (a + -b) * (d * d * d * d) = (a * d) * (a * d) * (a * d) * ((a + -b) * d) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    rw [s2, s1]
  have eR : c * c * c * (c + -d) * (b * b * b * b) = y * y * y * (y - u) := by
    dsimp only [y, u]
    have s1 : (c + -d) * b = c * b - b * d := by rw [Int.add_mul, Int.neg_mul, Int.mul_comm d b]; omega
    have s2 : c * c * c * (c + -d) * (b * b * b * b) = (c * b) * (c * b) * (c * b) * ((c + -d) * b) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    rw [s2, s1]
  have hn1 : ∀ z : Int, (-1 : Int) * z = -z := by intro z; omega
  rw [hn1, hn1, eL, eR]; exact hdiff

theorem kugelblitz_root_tight_bracket :
    lt (qSat (frac 313431 250000 (by omega))) (frac 1 2 (by omega)) ∧
    lt (frac 1 2 (by omega)) (qSat (frac 50149 40000 (by omega))) :=
  ⟨by decide, by decide⟩

-- ============================================================================
-- `taitin916` EXACT NYQUIST ZERO-ALIASING THEOREMS & CERTIFIED LIPSCHITZ REPAIR
-- ============================================================================

/-- **Nyquist Endpoint-Grid Zero-Aliasing Theorem (`01_ceilings.py`, `M` odd):**
On uniform endpoint grid `θ_k = k/M - 1/2` (`M` odd), for ANY weight `w = m * M` (`m` odd)
and EVERY node `k : Nat`, `2 * θ_k * w = (2*k - M) * m` is an **exact odd integer**,
so `cos(π θ_k w) = 0` identically at 100% of quadrature nodes! -/
theorem nyquist_endpoint_grid_exact_odd (M m k : Nat) (hM : M % 2 = 1) (hm : m % 2 = 1) :
    let hMpos : 0 < M := by omega
    let theta_k := sub (frac (k : Int) M hMpos) (frac 1 2 (by omega))
    let w := ofNat (m * M)
    let twiceArg := mul (ofInt 2) (mul theta_k w)
    let nInt : Int := (2 * (k : Int) - (M : Int)) * (m : Int)
    eqv twiceArg (ofInt nInt) ∧ nInt % 2 ≠ 0 := by
  intro hMpos theta_k w twiceArg nInt
  constructor
  · unfold eqv twiceArg theta_k w sub add neg mul ofInt ofNat frac denInt; dsimp only [nInt]
    have c1 : ((1 : Nat) : Int) = 1 := rfl
    have c2 : ((2 : Nat) : Int) = 2 := rfl
    simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul, c1, c2, Int.mul_one]
    generalize (k : Int) = kk; generalize (m : Int) = mm; generalize (M : Int) = MM
    have h1 : kk * 2 + -1 * MM = 2 * kk - MM := by omega
    rw [h1]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  · dsimp only [nInt]
    have h1 : (2 * (k : Int) - (M : Int)) % 2 = 1 := by omega
    have h2 : ((m : Int)) % 2 = 1 := by omega
    rw [Int.mul_emod, h1, h2]; decide

/-- **Nyquist Midpoint-Grid Zero-Aliasing Theorem (`subset_sum.py:ceiling()`, `M` even):**
On uniform midpoint grid `θ_k = (k + 1/2)/M - 1/2` (`M ≥ 2` even), for ANY weight `w = m * M`
(`m` odd) and EVERY node `k : Nat`, `2 * θ_k * w = (2*k + 1 - M) * m` is an **exact odd integer**,
so `cos(π θ_k w) = 0` identically at 100% of quadrature nodes! -/
theorem nyquist_midpoint_grid_exact_odd (M m k : Nat) (hMpos : 0 < M) (hM : M % 2 = 0) (hm : m % 2 = 1) :
    let theta_k := sub (frac (2 * (k : Int) + 1) (2 * M) (by omega)) (frac 1 2 (by omega))
    let w := ofNat (m * M)
    let twiceArg := mul (ofInt 2) (mul theta_k w)
    let nInt : Int := (2 * (k : Int) + 1 - (M : Int)) * (m : Int)
    eqv twiceArg (ofInt nInt) ∧ nInt % 2 ≠ 0 := by
  intro theta_k w twiceArg nInt
  constructor
  · unfold eqv twiceArg theta_k w sub add neg mul ofInt ofNat frac denInt; dsimp only [nInt]
    have c1 : ((1 : Nat) : Int) = 1 := rfl
    have c2 : ((2 : Nat) : Int) = 2 := rfl
    simp only [Nat.one_mul, Nat.mul_one, Int.natCast_mul, c1, c2, Int.mul_one]
    generalize (k : Int) = kk; generalize (m : Int) = mm; generalize (M : Int) = MM
    have h1 : (2 * kk + 1) * 2 + -1 * (2 * MM) = 2 * (2 * kk + 1 - MM) := by omega
    rw [h1]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  · dsimp only [nInt]
    have h1 : (2 * (k : Int) + 1 - (M : Int)) % 2 = 1 := by omega
    have h2 : ((m : Int)) % 2 = 1 := by omega
    rw [Int.mul_emod, h1, h2]; decide

/-- Exact subset-sum count `S(ws, t)` over natural weights. -/
def subsetSumCount : List Nat → Nat → Nat
  | [], t => if t = 0 then 1 else 0
  | w :: ws, t => subsetSumCount ws t + (if w ≤ t then subsetSumCount ws (t - w) else 0)

/-- Exact binomial coefficients `C(n, k)`. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n (k + 1) + natChoose n k

/-- **Universal Binomial Subset-Sum Identity:** For ALL `n, k : Nat` and ANY positive weight `w > 0`,
`S([w, ..., w], k * w) = C(n, k)`! -/
theorem subsetSumCount_replicate (n k w : Nat) (hw : 0 < w) :
    subsetSumCount (List.replicate n w) (k * w) = natChoose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [List.replicate, subsetSumCount, natChoose]
    | succ j =>
      simp only [List.replicate, subsetSumCount, natChoose]
      have hne : (j + 1) * w ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos j) hw)
      simp [hne]
  | succ m ih =>
    cases k with
    | zero =>
      simp only [List.replicate, subsetSumCount, natChoose, Nat.zero_mul]
      have hnot : ¬ (w ≤ 0) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_zero]
      have h0 := ih 0
      rw [Nat.zero_mul] at h0
      have hc : natChoose m 0 = 1 := by cases m <;> rfl
      rw [hc] at h0
      exact h0
    | succ j =>
      simp only [List.replicate, subsetSumCount, natChoose]
      have hle : w ≤ (j + 1) * w := by
        rw [Nat.succ_mul]; omega
      have hsub : (j + 1) * w - w = j * w := by
        rw [Nat.succ_mul]; omega
      simp only [hle, ↓reduceIte, hsub]
      rw [ih (j + 1), ih j]

/-- **Exact Adversarial Nyquist Counterexample Witnesses:**
(1) Uniform `[400001] × 20` at `t = 4000010`: `S(t) = C(20, 10) = 184,756 > 0` (while endpoint grid = `0`!);
(2) Coprime `[400001, 400002, 400003, 400004]` (`gcd = 1`) at `t = 800005`: `S(t) = 2 > 0`;
(3) Coprime `[20000, 1, 2, 3, 4, 5, 6]` (`gcd = 1`) at `t = 20010`: `S(t) = 5 > 0` (while midpoint grid = `0`!). -/
theorem nyquist_adversarial_witnesses :
    subsetSumCount (List.replicate 20 400001) (10 * 400001) = 184756 ∧
    Nat.gcd 400001 400002 = 1 ∧
    subsetSumCount [400001, 400002, 400003, 400004] 800005 = 2 ∧
    Nat.gcd 20000 1 = 1 ∧
    subsetSumCount [20000, 1, 2, 3, 4, 5, 6] 20010 = 5 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  rw [subsetSumCount_replicate 20 10 400001 (by omega)]
  rfl

/-- **Certified Lipschitz Upper-Bound Repair (Cell Level):**
If `f_pt ≤ 1` and `f_pt - f_mid ≤ L * (h/2)`, then `f_pt ≤ min(1, f_mid + L * (h/2))`. -/
def ratMin (a b : RatQ) : RatQ := if le a b then a else b

theorem lipschitz_cell_upper_bound (f_pt f_mid halfSlack : RatQ)
    (h1 : le f_pt one) (hlip : le f_pt (add f_mid halfSlack)) :
    le f_pt (ratMin one (add f_mid halfSlack)) := by
  unfold ratMin
  split
  · exact h1
  · exact hlip

/-- **Certified Lipschitz Upper-Sum Saturation at Nyquist Regime:**
Whenever `0 ≤ f_mid` and `1 ≤ L * (h/2)` (which holds automatically in EVERY Nyquist-aliased
regime since `w ≥ M ⇒ π w / (2 M) ≥ π/2 > 1`), `min(1, f_mid + L*(h/2)) = 1`, preventing
aliasing collapse below `S(t) ≤ 2^n`! -/
theorem lipschitz_nyquist_saturation (f_mid halfSlack : RatQ)
    (hf : le zero f_mid) (hs : le one halfSlack) :
    ratMin one (add f_mid halfSlack) = one := by
  have hle : le one (add f_mid halfSlack) := by
    have hf0 : 0 ≤ f_mid.num := (nonneg_iff f_mid).mp hf
    unfold le one ofInt denInt at hs
    unfold le add one ofInt denInt
    dsimp only at hs ⊢
    rw [Int.natCast_one, Int.one_mul, Int.mul_one] at hs
    rw [Int.natCast_one, Int.one_mul, Int.mul_one, Int.natCast_mul]
    have hd_pos : 0 < (f_mid.den : Int) := ofNat_pos_of_pos f_mid.den_pos
    have hhs_pos : 0 < (halfSlack.den : Int) := ofNat_pos_of_pos halfSlack.den_pos
    have h1 : 0 ≤ f_mid.num * (halfSlack.den : Int) := Int.mul_nonneg hf0 (Int.le_of_lt hhs_pos)
    have h2 : (halfSlack.den : Int) * (f_mid.den : Int) ≤ halfSlack.num * (f_mid.den : Int) :=
      int_mul_le_mul_of_nonneg_right hs (Int.le_of_lt hd_pos)
    rw [Int.mul_comm (f_mid.den : Int) (halfSlack.den : Int)]
    omega
  unfold ratMin; simp only [hle, ↓reduceIte]

/-- **Universal Finite-Grid Certified Riemann Upper-Sum Inequality:**
If `f_vals` and `u_vals` have equal length with `f_i ≤ u_i` pointwise, then
`sumRat f_vals ≤ sumRat u_vals`! -/
def sumRat : List RatQ → RatQ
  | [] => zero
  | x :: xs => add x (sumRat xs)

theorem rat_add_le_add {a b c d : RatQ} (h1 : le a c) (h2 : le b d) :
    le (add a b) (add c d) := by
  unfold le add denInt at *; dsimp only
  simp only [Int.natCast_mul, Int.add_mul]
  have ha := denInt_pos a; have hb := denInt_pos b; have hc := denInt_pos c; have hd := denInt_pos d
  unfold denInt at ha hb hc hd
  have m1 := int_mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (Int.le_of_lt hb) (Int.le_of_lt hd))
  have m2 := int_mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (Int.le_of_lt ha) (Int.le_of_lt hc))
  have e1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) = a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_left_comm, Int.mul_assoc]
  have e2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) = c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have e3 : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) = b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have e4 : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) = d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  rw [e1, e2, e3, e4]; omega

theorem lipschitz_riemann_upper_sum_certified :
    ∀ (fs us : List RatQ) (hlen : fs.length = us.length),
    (∀ i (hi : i < fs.length), le (fs[i]'hi) (us[i]'(by omega))) →
    le (sumRat fs) (sumRat us) := by
  intro fs
  induction fs with
  | nil =>
    intro us hlen _
    cases us with
    | nil => exact le_refl zero
    | cons _ _ => simp at hlen
  | cons f ft ih =>
    intro us hlen hpt
    cases us with
    | nil => simp at hlen
    | cons u ut =>
      simp only [sumRat]
      have hhead : le f u := hpt 0 (Nat.zero_lt_succ _)
      have htail : le (sumRat ft) (sumRat ut) :=
        ih ut (by simp at hlen; omega) (fun i hi => hpt (i + 1) (Nat.succ_lt_succ hi))
      exact rat_add_le_add hhead htail

/-- **Exact Bernoulli Conditional Edgeworth Kurtosis Identity (`taitin916` Solution 02 Steelman):**
For independent symmetric Bernoulli `{0, w_i}`, `κ₂ = (∑ w_i²)/4` and `κ₄ = -(∑ w_i⁴)/8`,
so the excess kurtosis is identically `γ₂ = κ₄ / κ₂² = -2 (∑ w_i⁴) / (∑ w_i²)²`! -/
def sumPow2 (ws : List Int) : Int := ws.foldr (fun w acc => w * w + acc) 0
def sumPow4 (ws : List Int) : Int := ws.foldr (fun w acc => w * w * w * w + acc) 0

theorem sumPow2_nonneg (ws : List Int) : 0 ≤ sumPow2 ws := by
  induction ws with
  | nil => exact Int.le_refl 0
  | cons w rest ih =>
    unfold sumPow2 at *; simp only [List.foldr]
    have := int_sq_nonneg w; omega

theorem edgeworth_bernoulli_kurtosis_exact (ws : List Int) (hpos : 0 < sumPow2 ws) :
    let s2 := sumPow2 ws
    let s4 := sumPow4 ws
    let k2 := frac s2 4 (by omega)
    let k4 := frac (-s4) 8 (by omega)
    have hk2sq : (sq k2).num ≠ 0 := by
      unfold sq mul k2 frac; dsimp only
      exact Int.mul_ne_zero (Int.ne_of_gt hpos) (Int.ne_of_gt hpos)
    let gamma2 := mul k4 (inv (sq k2) hk2sq)
    let formula := frac (-(2 * s4)) (s2 * s2).natAbs (Int.natAbs_pos.mpr (Int.mul_ne_zero (Int.ne_of_gt hpos) (Int.ne_of_gt hpos)))
    eqv gamma2 formula := by
  intro s2 s4 k2 k4 hk2sq gamma2 formula
  have hs2sq_pos : 0 < s2 * s2 := Int.mul_pos hpos hpos
  have hinv_k2 : inv (sq k2) hk2sq = ⟨(sq k2).denInt, (sq k2).num.natAbs, Int.natAbs_pos.mpr hk2sq⟩ :=
    inv_of_pos (sq k2) hs2sq_pos
  dsimp only [gamma2]
  rw [hinv_k2]
  dsimp only [eqv, formula, k4, k2, mul, sq, frac, denInt]
  have habs : (((s2 * s2).natAbs : Nat) : Int) = s2 * s2 := Int.natAbs_of_nonneg (Int.le_of_lt hs2sq_pos)
  simp only [Int.natCast_mul]
  rw [habs]
  have c4 : ((4 : Nat) : Int) = 4 := rfl
  have c8 : ((8 : Nat) : Int) = 8 := rfl
  have c16 : (4 : Int) * 4 = 16 := rfl
  rw [c4, c8, c16]
  have h1 : -(s4) * 16 * (s2 * s2) = -(16 * s4 * (s2 * s2)) := by
    rw [Int.neg_mul, Int.neg_mul, Int.mul_comm s4 16]
  have h2 : -(2 * s4) * (8 * (s2 * s2)) = -(16 * s4 * (s2 * s2)) := by
    have c28 : (2 : Int) * 8 = 16 := rfl
    rw [Int.neg_mul]
    congr 1
    have : 2 * s4 * (8 * (s2 * s2)) = (2 * 8) * s4 * (s2 * s2) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    rw [this, c28]
  rw [h1, h2]

end Pillar4_CensorshipNyquistLipschitz

end KottlerCongruentGlennieKimiNyquist
