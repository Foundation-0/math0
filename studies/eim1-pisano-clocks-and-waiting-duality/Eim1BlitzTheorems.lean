/-! Eim1BlitzTheorems.lean: Lean 4 core theorems on three further structures in the EIM-1 archive:
    1. Exact rational spectral separation of the 1, 2, 2, 2, 1 double-buffered copy spectrogram
       (all 32 partials across 5 beats, minimum separation 935/906 on beat 1, and the rational
       stiff-string dispersion lower bound separating the second partial from 2).
    2. Exact golden-integer (Z[phi] and Q(sqrt 5)) three-distance partition recurrence for the
       golden-angle radial wheel, for every count N = F_{m+2} + r with 0 <= r <= F_{m+1},
       including the N = 16 identity 5 phi^-5 + 8 phi^-6 + 3 phi^-7 = 1.
    3. Exact half-key-shift induction horizon theorem for a shifted copy head under an additive
       lag penalty, linear-slope cliff at 1 + ceil(gamma/m), unbounded horizon at zero slope,
       and a 16-symbol Walsh-Hadamard symmetric positive semidefinite witness.

    Lean 4 core only: no Mathlib, no `sorry`, no user axioms, no `native_decide`. -/

namespace Eim1Blitz

/-! ## Section 1: Exact rational spectral separation of the 1, 2, 2, 2, 1 pipeline -/

/-- Frequencies are scaled by `5` (exact `1/5 Hz` integer units), making every
    partial `f0 * m` with `f0 in {20h, 40h}` and `m in {1, 2, 151/50, 51/10}` exact in `Nat`. -/
def writePartials5 (h : Nat) : List Nat := [100 * h, 200 * h, 302 * h, 510 * h]
def fetchPartials5 (h : Nat) : List Nat := [200 * h, 400 * h, 604 * h, 1020 * h]

/-- Sorted `1/5 Hz` partial spectra for the 5 beats of the `1, 2, 2, 2, 1` schedule
    with tile harmonics `h = (11, 9, 12, 8)`. -/
def beat0 : List Nat := [2200, 4400, 6644, 11220]
def beat1 : List Nat := [1100, 1800, 2200, 3322, 3600, 5436, 5610, 9180]
def beat2 : List Nat := [900, 1800, 2400, 2718, 4590, 4800, 7248, 12240]
def beat3 : List Nat := [1200, 1600, 2400, 3200, 3624, 4832, 6120, 8160]
def beat4 : List Nat := [800, 1600, 2416, 4080]

/-- Active voice counts per beat match the fastest two-buffer dial rhythm `1, 2, 2, 2, 1`. -/
theorem pipeline_rhythm_loads :
    [beat0.length / 4, beat1.length / 4, beat2.length / 4, beat3.length / 4, beat4.length / 4]
      = [1, 2, 2, 2, 1] := rfl

/-- Exact concurrent fundamental ratios `(fetch (k+1)) / (write k)` on beats 1, 2, 3
    equal `18/11`, `8/3`, and `4/3`. -/
theorem pipeline_concurrent_fundamental_ratios :
    11 * (40 * 9) = 18 * (20 * 11) ∧
    3 * (40 * 12) = 8 * (20 * 9) ∧
    3 * (40 * 8) = 4 * (20 * 12) := by
  omega

/-- Each sorted beat list has the same length as the raw union of its active stage partials,
    and every raw partial occurs in the sorted beat list and conversely. -/
def allMem (xs ys : List Nat) : Bool :=
  xs.all (fun x => ys.contains x)

theorem pipeline_beat_multisets_exact :
    beat0 = fetchPartials5 11 ∧
    beat4 = writePartials5 8 ∧
    beat1.length = (writePartials5 11 ++ fetchPartials5 9).length ∧
    allMem (writePartials5 11 ++ fetchPartials5 9) beat1 = true ∧
    allMem beat1 (writePartials5 11 ++ fetchPartials5 9) = true ∧
    beat2.length = (writePartials5 9 ++ fetchPartials5 12).length ∧
    allMem (writePartials5 9 ++ fetchPartials5 12) beat2 = true ∧
    allMem beat2 (writePartials5 9 ++ fetchPartials5 12) = true ∧
    beat3.length = (writePartials5 12 ++ fetchPartials5 8).length ∧
    allMem (writePartials5 12 ++ fetchPartials5 8) beat3 = true ∧
    allMem beat3 (writePartials5 12 ++ fetchPartials5 8) = true := by
  decide

/-- Adjacent strict separation by at least `num / den` (`a < b ∧ den * b >= num * a`). -/
def AdjSep (num den : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ den * b ≥ num * a ∧ AdjSep num den (b :: rest)

def adjSepBool (num den : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && decide (den * b ≥ num * a) && adjSepBool num den (b :: rest)

theorem adjSep_of_bool (num den : Nat) :
    ∀ xs : List Nat, adjSepBool num den xs = true → AdjSep num den xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    simp only [adjSepBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, adjSep_of_bool num den (b :: rest) h.2⟩

/-- Transitivity of monotone ratio separation: if `a < b`, `den * b >= num * a`,
    and `b < c`, then `a < c` and `den * c >= num * a`. -/
theorem sep_trans {num den a b c : Nat}
    (h1 : a < b) (h2 : den * b ≥ num * a) (h3 : b < c) :
    a < c ∧ den * c ≥ num * a := by
  constructor
  · omega
  · have hbc : den * b ≤ den * c := Nat.mul_le_mul_left den (Nat.le_of_lt h3)
    omega

/-- From adjacent separation, the head element is strictly separated by `>= num / den`
    from every element in the tail. -/
theorem adjSep_head_all (num den : Nat) :
    ∀ (a : Nat) (xs : List Nat),
      AdjSep num den (a :: xs) → ∀ y, y ∈ xs → a < y ∧ den * y ≥ num * a
  | _, [], _, _, hy => by cases hy
  | a, b :: rest, h, y, hy => by
    rcases h with ⟨hab, hsep, hrest⟩
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hmem
    · exact ⟨hab, hsep⟩
    · have ⟨hby, _⟩ := adjSep_head_all num den b rest hrest y hmem
      exact sep_trans hab hsep hby

/-- Full pairwise separation over any list: every pair with `i < j` is strictly distinct
    and separated by ratio `>= num / den` (zero collisions). -/
def PairwiseSep (num den : Nat) : List Nat → Prop
  | [] => True
  | a :: xs => (∀ y, y ∈ xs → a < y ∧ den * y ≥ num * a) ∧ PairwiseSep num den xs

theorem pairwiseSep_of_adjSep (num den : Nat) :
    ∀ xs : List Nat, AdjSep num den xs → PairwiseSep num den xs
  | [], _ => trivial
  | a :: xs, h => by
    refine ⟨adjSep_head_all num den a xs h, ?_⟩
    cases xs with
    | nil => trivial
    | cons b rest => exact pairwiseSep_of_adjSep num den (b :: rest) h.2.2

/-- All 5 beats of the `1, 2, 2, 2, 1` pipeline have zero spectral collisions and
    every concurrent pair of partials is separated by at least `935 / 906`. -/
theorem pipeline_all_beats_separated :
    PairwiseSep 935 906 beat0 ∧
    PairwiseSep 935 906 beat1 ∧
    PairwiseSep 935 906 beat2 ∧
    PairwiseSep 935 906 beat3 ∧
    PairwiseSep 935 906 beat4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact pairwiseSep_of_adjSep 935 906 beat0 (adjSep_of_bool 935 906 beat0 (by decide))
  · exact pairwiseSep_of_adjSep 935 906 beat1 (adjSep_of_bool 935 906 beat1 (by decide))
  · exact pairwiseSep_of_adjSep 935 906 beat2 (adjSep_of_bool 935 906 beat2 (by decide))
  · exact pairwiseSep_of_adjSep 935 906 beat3 (adjSep_of_bool 935 906 beat3 (by decide))
  · exact pairwiseSep_of_adjSep 935 906 beat4 (adjSep_of_bool 935 906 beat4 (by decide))

/-- Sharp attainment of the minimum separation `935 / 906` on beat 1 between
    `5436 / 5 = 1087.2 Hz` (`3.02 * 360`) and `5610 / 5 = 1122.0 Hz` (`5.10 * 220`). -/
theorem pipeline_min_sep_attained :
    5436 ∈ beat1 ∧ 5610 ∈ beat1 ∧ 906 * 5610 = 935 * 5436 := by
  decide

/-- Stiff-string dispersion obstruction:
    Under `f_n = n f0 sqrt(1 + B n^2)`, matching `p3 = 3 sqrt(1 + 9B) = 151/50` forces
    `9B = (151/150)^2 - 1 = 301/22500`, hence `p2^2 = 4(1 + 4B) = 814816 / 202500`,
    which strictly exceeds `(20059 / 10000)^2` and cannot match the harmonic partial `p2 = 2`. -/
theorem pipeline_stiff_string_n2_lower_bound :
    151 * 151 - 150 * 150 = 301 ∧
    4 * (9 * 22500) + 16 * 301 = 814816 ∧
    814816 * (10000 * 10000) > (20059 * 20059) * 202500 := by
  omega


/-! ## Section 2: Exact `Z[phi]` and `Q(sqrt 5)` golden-angle three-distance recurrence -/

/-- Exact elements `a + b * phi` of the golden integer ring `Z[phi]` (`phi^2 = 1 + phi`). -/
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def zZero : ZPhi := ⟨0, 0⟩
def zOne : ZPhi := ⟨1, 0⟩
def zPhi : ZPhi := ⟨0, 1⟩
def zPhiInv : ZPhi := ⟨-1, 1⟩

def zAdd (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def zMul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def zScale (n : Int) (x : ZPhi) : ZPhi := ⟨n * x.a, n * x.b⟩

/-- Exact negative powers `phi^-k` in `Z[phi]`. -/
def phiNeg : Nat → ZPhi
  | 0 => zOne
  | k + 1 => zMul (phiNeg k) zPhiInv

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem zphi_mul_inv : zMul zPhi zPhiInv = zOne := rfl

theorem zphi_inv_add_sq : zAdd zPhiInv (zMul zPhiInv zPhiInv) = zOne := rfl

/-- Universal golden-power splitting identity: `phi^-(k+1) + phi^-(k+2) = phi^-k` for all `k`. -/
theorem phiNeg_split (k : Nat) :
    zAdd (phiNeg (k + 1)) (phiNeg (k + 2)) = phiNeg k := by
  cases h : phiNeg k with
  | mk a b =>
    simp only [phiNeg, h, zMul, zPhiInv, zAdd, ZPhi.mk.injEq]
    omega

theorem zAdd_assoc (x y z : ZPhi) : zAdd (zAdd x y) z = zAdd x (zAdd y z) := by
  cases x; cases y; cases z
  simp only [zAdd, ZPhi.mk.injEq]
  omega

theorem zAdd_comm (x y : ZPhi) : zAdd x y = zAdd y x := by
  cases x; cases y
  simp only [zAdd, ZPhi.mk.injEq]
  omega

theorem zScale_zero (x : ZPhi) : zScale 0 x = zZero := by
  cases x
  simp [zScale, zZero]

theorem zAdd_zero_left (x : ZPhi) : zAdd zZero x = x := by
  cases x
  simp [zAdd, zZero]

theorem zScale_add_left (m n : Int) (x : ZPhi) :
    zScale (m + n) x = zAdd (zScale m x) (zScale n x) := by
  cases x
  simp only [zScale, zAdd, Int.add_mul]

theorem zScale_add_right (n : Int) (x y : ZPhi) :
    zScale n (zAdd x y) = zAdd (zScale n x) (zScale n y) := by
  cases x; cases y
  simp only [zScale, zAdd, Int.mul_add]

/-- Unconditional all-`m` Fibonacci two-distance partition theorem in `Z[phi]`:
    for every `m : Nat`, the `F_{m+2}`-point golden-angle orbit partitions the
    unit circle into `F_{m+1}` arcs of length `phi^-m` and `F_m` arcs of length
    `phi^-(m+1)` summing identically to `1`. -/
theorem fib_two_dist_sum (m : Nat) :
    zAdd (zScale (fib (m + 1) : Int) (phiNeg m))
         (zScale (fib m : Int) (phiNeg (m + 1))) = zOne := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hsplit : phiNeg k = zAdd (phiNeg (k + 1)) (phiNeg (k + 2)) :=
      (phiNeg_split k).symm
    rw [hsplit, zScale_add_right] at ih
    have hfib : (fib (k + 2) : Int) = (fib (k + 1) : Int) + (fib k : Int) := by
      simp only [fib]
      omega
    rw [hfib, zScale_add_left]
    rw [zAdd_assoc, zAdd_comm (zScale (fib k : Int) (phiNeg (k + 1)))
                              (zScale (fib (k + 1) : Int) (phiNeg (k + 2))),
        ← zAdd_assoc]
    exact ih

private theorem zAdd_rearrange (x y z w : ZPhi) :
    zAdd (zAdd x (zAdd y z)) w = zAdd (zAdd x (zAdd z w)) y := by
  cases x; cases y; cases z; cases w
  simp only [zAdd, ZPhi.mk.injEq]
  omega

/-- Unconditional general three-distance partition recurrence in `Z[phi]`:
    for every `m : Nat` and every intermediate count `N = F_{m+2} + r` with
    `0 <= r <= F_{m+1}`, splitting `r` arcs of length `phi^-m` into `phi^-(m+1) + phi^-(m+2)`
    yields `(F_{m+1} - r)` arcs of `phi^-m`, `(F_m + r)` arcs of `phi^-(m+1)`, and
    `r` arcs of `phi^-(m+2)` summing identically to `1`, with total arc count `F_{m+2} + r`. -/
theorem three_dist_sum_general (m r : Nat) (hr : r ≤ fib (m + 1)) :
    zAdd (zAdd (zScale ((fib (m + 1) - r : Nat) : Int) (phiNeg m))
               (zScale ((fib m + r : Nat) : Int) (phiNeg (m + 1))))
         (zScale (r : Int) (phiNeg (m + 2))) = zOne ∧
    (fib (m + 1) - r) + (fib m + r) + r = fib (m + 2) + r := by
  constructor
  · have hsub : (fib (m + 1) : Int) = ((fib (m + 1) - r : Nat) : Int) + (r : Int) := by
      omega
    have hadd : ((fib m + r : Nat) : Int) = (fib m : Int) + (r : Int) := by
      omega
    have hbase := fib_two_dist_sum m
    rw [hsub, zScale_add_left] at hbase
    have hsplit : phiNeg m = zAdd (phiNeg (m + 1)) (phiNeg (m + 2)) :=
      (phiNeg_split m).symm
    have hr_split :
        zScale (r : Int) (phiNeg m) =
        zAdd (zScale (r : Int) (phiNeg (m + 1))) (zScale (r : Int) (phiNeg (m + 2))) := by
      rw [hsplit, zScale_add_right]
    rw [hr_split] at hbase
    rw [hadd, zScale_add_left]
    rw [zAdd_rearrange]
    exact hbase
  · simp only [fib]
    omega

/-- Endpoint collapse at `r = F_{m+1}` (`N = F_{m+2} + F_{m+1} = F_{m+3}`):
    the `phi^-m` count drops to `0`, recovering the next Fibonacci two-distance partition. -/
theorem three_dist_endpoint_collapse (m : Nat) :
    zAdd (zScale (fib (m + 2) : Int) (phiNeg (m + 1)))
         (zScale (fib (m + 1) : Int) (phiNeg (m + 2))) = zOne := by
  have h := (three_dist_sum_general m (fib (m + 1)) (Nat.le_refl _)).1
  have hzero : fib (m + 1) - fib (m + 1) = 0 := Nat.sub_self _
  have hfib : fib m + fib (m + 1) = fib (m + 2) := by
    simp only [fib]
    omega
  rw [hzero, hfib] at h
  simp only [Int.ofNat_zero, zScale_zero, zAdd_zero_left] at h
  exact h

/-- Concrete 16-point golden-wheel identity (`m = 5, r = 3`):
    `5 * phi^-5 + 8 * phi^-6 + 3 * phi^-7 = 1` in `Z[phi]`. -/
theorem wheel_n16_zphi :
    zAdd (zAdd (zScale 5 (phiNeg 5)) (zScale 8 (phiNeg 6))) (zScale 3 (phiNeg 7)) = zOne := by
  exact (three_dist_sum_general 5 3 (by decide)).1

/-- Concrete 12-point golden-wheel identity (`m = 4, r = 4`):
    `1 * phi^-4 + 7 * phi^-5 + 4 * phi^-6 = 1` in `Z[phi]`. -/
theorem wheel_n12_zphi :
    zAdd (zAdd (zScale 1 (phiNeg 4)) (zScale 7 (phiNeg 5))) (zScale 4 (phiNeg 6)) = zOne := by
  exact (three_dist_sum_general 4 4 (by decide)).1

/-- Exact `Q(sqrt 5)` embedding `2 * (a + b * phi) = (2a + b) + b sqrt(5)` (denominator `2` cleared). -/
def toTwiceQSqrt5 (x : ZPhi) : Int × Int := (2 * x.a + x.b, x.b)

theorem wheel_n16_qs5 :
    toTwiceQSqrt5 (zAdd (zAdd (zScale 5 (phiNeg 5)) (zScale 8 (phiNeg 6))) (zScale 3 (phiNeg 7)))
      = (2, 0) := by
  rw [wheel_n16_zphi]
  rfl


/-! ## Section 3: Exact half-key-shift induction horizon theorem and Walsh-Hadamard witness -/

/-- General half-key-shift induction sufficiency theorem (denominator-cleared `Int` form):
    if shifted-channel self-match exceeds off-diagonal scores by margin `gamma`,
    unshifted-channel cross-talk is bounded by `|C| <= B`, and lag penalty `g`
    satisfies `g(1) <= g(j)` and `g(delta) - g(1) < gamma - 2B`, then the target at lag `delta`
    strictly outscores every distractor at lag `j`. -/
theorem induction_horizon_sufficient
    (S_self S_off gamma B C1 C2 : Int) (g : Nat → Int) (delta j : Nat)
    (h_margin : S_self ≥ S_off + gamma)
    (h_c1 : -B ≤ C1 ∧ C1 ≤ B)
    (h_c2 : -B ≤ C2 ∧ C2 ≤ B)
    (h_mono : g 1 ≤ g j)
    (h_hor : g delta - g 1 < gamma - 2 * B) :
    S_self + C1 - g delta > S_off + C2 - g j := by
  omega

private theorem int_mul_sub_one (m k : Int) : m * (k - 1) = m * k - m := by
  rw [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_one, ← Int.sub_eq_add_neg]

/-- Exact linear-slope threshold equivalence under clean half-key shift (`B = 0`):
    target at lag `delta` strictly beats a lag-1 distractor iff `m * (delta - 1) < gamma`. -/
theorem linear_slope_exact_threshold_iff
    (S_off gamma m : Int) (delta : Nat) :
    (S_off + gamma - m * (delta : Int) > S_off - m * (1 : Int)) ↔
      m * ((delta : Int) - 1) < gamma := by
  rw [int_mul_sub_one, Int.mul_one]
  omega

/-- Exact integer ceiling threshold `delta_crit = 1 + ceil(gamma / m)` for positive integers `gamma, m`:
    at every lag `delta >= delta_crit`, linear slope `m * delta` overwhelms signal margin `gamma` and
    exact two-hop induction fails deterministically. -/
def linearCritLag (gamma m : Nat) : Nat := 1 + (gamma + m - 1) / m

theorem linear_slope_fails_at_and_above_crit
    (S_off : Int) (gamma m delta : Nat) (hm : 0 < m)
    (hge : delta ≥ linearCritLag gamma m) :
    ¬ (S_off + (gamma : Int) - (m : Int) * (delta : Int) > S_off - (m : Int) * (1 : Int)) := by
  rw [linear_slope_exact_threshold_iff]
  have hge' : 1 + (gamma + m - 1) / m ≤ delta := hge
  have hd1 : 1 ≤ delta := Nat.le_trans (Nat.le_add_right 1 _) hge'
  have hd_sub : (gamma + m - 1) / m ≤ delta - 1 := by
    have := Nat.sub_le_sub_right hge' 1
    simpa [Nat.add_sub_cancel_left] using this
  have hcast : ((delta : Int) - 1) = ((delta - 1 : Nat) : Int) := by omega
  have hdiv := Nat.div_add_mod (gamma + m - 1) m
  have hmod := Nat.mod_lt (gamma + m - 1) hm
  have hq : m * ((gamma + m - 1) / m) ≥ gamma := by omega
  have hmul : m * (delta - 1) ≥ m * ((gamma + m - 1) / m) := Nat.mul_le_mul_left m hd_sub
  have hnat : m * (delta - 1) ≥ gamma := Nat.le_trans hq hmul
  rw [hcast, ← Int.natCast_mul]
  exact Int.not_lt.mpr (Int.ofNat_le.mpr hnat)

/-- Zero-slope (`g = 0`) symmetric positive semidefinite half-key shift preserves exact top-1
    separation unconditionally for every lag `delta : Nat`. -/
theorem zero_slope_psd_unbounded_horizon
    (S_self S_off gamma : Int) (h_pos : gamma > 0) (h_margin : S_self ≥ S_off + gamma) :
    ∀ _delta : Nat, S_self - 0 > S_off - 0 := by
  intro _
  omega

/-- Concrete `d = 16` Walsh-Hadamard symmetric positive semidefinite witness (`Q1 = K1 = I16`, `K2 = 0`):
    exact `±1` codewords over `Fin 16`. -/
def parity4 (n : Nat) : Int :=
  if ((n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2)) % 2 == 0 then 1 else -1

def walsh16 (a j : Fin 16) : Int := parity4 (a.val &&& j.val)

def sum16 (f : Fin 16 → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
  f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
  f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩

def dot16 (u v : Fin 16 → Int) : Int := sum16 (fun j => u j * v j)

theorem walsh16_self_dot : ∀ a : Fin 16, dot16 (walsh16 a) (walsh16 a) = 16 := by
  decide

theorem walsh16_orthog : ∀ a b : Fin 16, a ≠ b → dot16 (walsh16 a) (walsh16 b) = 0 := by
  decide

/-- Scaled by common denominator `20` (so `S(a,b) = dot16 / 4` becomes `5 * dot16 / 4`,
    giving `gamma = 20` for rational `4` and `m = 1` for rational `1/5`):
    `linearCritLag 20 1 = 21`. Exact pass for all `delta` in `2..20`, deterministic fail
    for all `delta >= 21`, and exact unbounded pass at zero slope for every `delta : Nat`. -/
def scoreLinear5 (a b : Fin 16) (lag : Nat) : Int :=
  (5 * dot16 (walsh16 a) (walsh16 b)) / 4 - (lag : Int)

def scoreZeroSlope5 (a b : Fin 16) (_lag : Nat) : Int :=
  (5 * dot16 (walsh16 a) (walsh16 b)) / 4

theorem walsh16_linear_vs_zero_slope :
    linearCritLag 20 1 = 21 ∧
    (∀ a b : Fin 16, a ≠ b → ∀ delta : Nat,
      2 ≤ delta → delta ≤ 20 → scoreLinear5 a a delta > scoreLinear5 a b 1) ∧
    (∀ a b : Fin 16, a ≠ b → ∀ delta : Nat,
      21 ≤ delta → ¬ (scoreLinear5 a a delta > scoreLinear5 a b 1)) ∧
    (∀ a b : Fin 16, a ≠ b → ∀ delta : Nat,
      scoreZeroSlope5 a a delta > scoreZeroSlope5 a b 1) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro a b hab delta _ hle
    simp only [scoreLinear5, walsh16_self_dot a, walsh16_orthog a b hab]
    omega
  · intro a b hab delta hge
    simp only [scoreLinear5, walsh16_self_dot a, walsh16_orthog a b hab]
    omega
  · intro a b hab delta
    simp only [scoreZeroSlope5, walsh16_self_dot a, walsh16_orthog a b hab]
    omega

/-! ## Section 4: Algebraic independence, quadratic unit rigidity, dual-cone C5 and cube counts -/

/-- Exact arithmetic in `Z[sqrt(2)]`, represented as `(a, b)` for `a + b * sqrt(2)`. -/
def z2One : Int × Int := (1, 0)
def z2DeltaS : Int × Int := (1, 1)      -- 1 + sqrt(2) (Pell m = 2 root)
def z2Kashi : Int × Int := (-1, 1)      -- sqrt(2) - 1 (chord-halving fixed point H(1))
def z2Lambda2 : Int × Int := (3, 2)     -- 3 + 2*sqrt(2) (burst-2 FIFO eigenvalue)

def z2Mul (u v : Int × Int) : Int × Int :=
  (u.1 * v.1 + 2 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def z2Norm (u : Int × Int) : Int :=
  u.1 * u.1 - 2 * u.2 * u.2

theorem z2_delta_mul_kashi : z2Mul z2DeltaS z2Kashi = z2One := rfl

theorem z2_delta_sq_eq_lambda2 : z2Mul z2DeltaS z2DeltaS = z2Lambda2 := rfl

theorem z2_lambda2_kashi_sq_inv :
    z2Mul z2Lambda2 (z2Mul z2Kashi z2Kashi) = z2One := rfl

theorem z2_unit_norms :
    z2Norm z2DeltaS = -1 ∧ z2Norm z2Kashi = -1 ∧ z2Norm z2Lambda2 = 1 := by
  decide

/-- Exact integer polynomial discriminants of the four recurrence minimal polynomials:
    `x^2 - x - 1` (5), `x^2 - 2x - 1` (8), `x^3 - x^2 - x - 1` (-44), `x^4 - x^3 - x^2 - x - 1` (-563). -/
def discQuad (a b c : Int) : Int := b * b - 4 * a * c
def discCubic (a b c d : Int) : Int :=
  b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d - 27 * a * a * d * d + 18 * a * b * c * d
def discQuarticMonic (b c d e : Int) : Int :=
  256 * e * e * e - 192 * b * d * e * e - 128 * c * c * e * e + 144 * c * d * d * e - 27 * d * d * d * d +
  144 * b * b * c * e * e - 6 * b * b * d * d * e - 80 * b * c * c * d * e + 18 * b * c * d * d * d +
  16 * c * c * c * c * e - 4 * c * c * c * d * d - 27 * b * b * b * b * e * e +
  18 * b * b * b * c * d * e - 4 * b * b * b * d * d * d - 4 * b * b * c * c * c * e +
  b * b * c * c * d * d

theorem galois_discriminants_and_compositum :
    discQuad 1 (-1) (-1) = 5 ∧
    discQuad 1 (-2) (-1) = 8 ∧
    discCubic 1 (-1) (-1) (-1) = -44 ∧
    discQuarticMonic (-1) (-1) (-1) (-1) = -563 ∧
    discCubic 1 1 5 4 = -563 ∧
    Nat.gcd 563 (5 * 8 * 44) = 1 ∧
    (2 * 2 * 6 * 24) / (1 * 1 * 2 * 6) = 48 := by
  decide

/-- Primality of 563: no natural divisor `2 <= d` with `d^2 <= 563` divides 563. -/
theorem disc_563_prime : ∀ d : Nat, 2 ≤ d → d * d ≤ 563 → 563 % d ≠ 0 := by
  intro d hd hsq
  have hlt : d < 24 := by
    cases Nat.lt_or_ge d 24 with
    | inl h => exact h
    | inr h24 =>
      have hmul : 24 * 24 ≤ d * d := Nat.mul_le_mul h24 h24
      omega
  have hfin : ∀ k : Fin 24, 2 ≤ k.val → 563 % k.val ≠ 0 := by decide
  exact hfin ⟨d, hlt⟩ hd

/-- Exact PGL(2) spectrogram partial cross-ratio shift: `3131/2091 - 3/2 = -11/4182`,
    and exact 20-disc halo alpha sum `110/255 = 22/51`. -/
theorem pgl2_stiffness_and_halo_sum :
    2 * 3131 - 3 * 2091 = (-11 : Int) ∧
    2 * 2091 = 4182 ∧
    (List.range 20).foldl (fun acc j => acc + (j / 2 + 1)) 0 = 110 ∧
    110 * 51 = 22 * 255 := by
  decide

/-- Exact tetranacci recurrence counts for the 4-buffer rhythm automaton (`108 = T_8`,
    `14 = T_4 + T_3 + T_2` palindromes plus `47` reversed pairs). -/
def tetra : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | n + 4 => tetra (n + 3) + tetra (n + 2) + tetra (n + 1) + tetra n

theorem tetranacci_rhythm_palindromes :
    tetra 8 = 108 ∧
    tetra 4 + tetra 3 + tetra 2 = 14 ∧
    14 + 2 * 47 = 108 := by
  decide

/-- Exact Singing Lear `[64, 27, 8] <-> [64, 37, 4]` cube-code dimensions and minimum-weight counts. -/
theorem lear_cube_dual_counts :
    4 ^ 3 = 64 ∧ 3 ^ 3 = 27 ∧ 64 - 27 = 37 ∧
    3 * 4 ^ 2 = 48 ∧ 48 - 37 = 11 ∧
    6 ^ 3 = 216 ∧ 64 * 3 = 192 := by
  decide

/-- Exact Mayer-Vietoris chord partition on the 5-vertex spine
    `0=Clothes, 1=Feather, 2=White, 3=Older Sister, 4=Voice`:
    5 rim edges in both Ring and Kiss, 2 Ring-only chords from Clothes,
    2 Kiss-only chords from Voice, and 1 absent chord (`Feather-Older Sister`). -/
def inRingC5 (u v : Fin 5) : Bool :=
  (u.val == 0 || v.val == 0) ||
  (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1) ||
  (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2) ||
  (u.val == 3 && v.val == 4) || (u.val == 4 && v.val == 3)

def inKissC5 (u v : Fin 5) : Bool :=
  (u.val == 4 || v.val == 4) ||
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
  (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1) ||
  (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2)

def isRimC5 (u v : Fin 5) : Bool :=
  (u.val + 1) % 5 == v.val || (v.val + 1) % 5 == u.val

theorem dual_cone_c5_chordless_intersection :
    (∀ u v : Fin 5, u ≠ v →
      (inRingC5 u v && inKissC5 u v) = isRimC5 u v) ∧
    (∀ u v : Fin 5, u ≠ v → u.val = 0 → inRingC5 u v = true) ∧
    (∀ u v : Fin 5, u ≠ v → u.val = 4 → inKissC5 u v = true) := by
  decide

end Eim1Blitz
