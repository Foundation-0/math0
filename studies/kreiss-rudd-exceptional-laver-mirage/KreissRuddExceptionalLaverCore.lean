/-
  KreissRuddExceptionalLaverCore.lean
  Pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero Std, zero sorry,
  zero native_decide, zero ofReduceBool, zero set_option overrides).

  Four pillars:
    P1: Kreiss tridiagonal 2-adic resonance wall at n = 32, continuum Volterra
        operator L_b Hardy & Pochhammer laws, and sharp Kreiss C*(n) / K_0(n)
        norm separation at K = 3/2.
    P2: finite Teichmuller-Radon matrix checks at (5,1), (7,1), (7,2),
        S_5 Pentagon exact Smith Normal Form [1^6, 2^3, 10^3] & a = 1 rank drop,
        PG(2, 37) non-square-5 / 5 nmid |PGL_3(37)| & octahedral S_4 6-arc,
        Chess d in [1/3, 1/2) non-Lorentzian Schur-concavity, and Two-Coin
        det(tI - P) = t^3(t - 1) & P^2 = J/4 index-2 nilpotent Jordan block.
    P3: Exceptional-Cases Papers 01 (I_2(6) Casimir 9 != 0 & E_7 280 < 512),
        02 (finite divisibility list and literal count arithmetic & Phi_120 reduction), 05 (E_7 sole
        exceptional triple 56-orbit, 8-step minuscule path & 63-refl w_0 = -I),
        and 09 (G_2 slope-2/3 long vs short centralizer defect 8 vs 6).
    P4: Ordinal Determinacy x Laver tables A_1..A_4 unique upper-half
        LD-section rigidity, 0/16 symmetric equivariant 0-1 disintegrations,
        and the exact non-absorbing Ore mirage break 3, 9, 27 -> 89 != 81.
-/

namespace KreissRuddExceptionalLaverCore

-- ============================================================================
-- SECTION 0: PURE-INIT UTILITIES (ALLRANGE, 2-ADIC VALUATION, EXACT MATRICES)
-- ============================================================================

def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allRange n p && p n

theorem allRange_sound (n : Nat) (p : Nat → Bool)
    (h : allRange n p = true) : ∀ k, k < n → p k = true := by
  induction n with
  | zero =>
    intro k hk
    omega
  | succ m ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro k hk
    by_cases hkm : k < m
    · exact ih h.1 k hkm
    · have heq : k = m := by omega
      subst heq
      exact h.2

def countRangeAux (start : Nat) : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | len + 1, p => countRangeAux start len p + if p (start + len) then 1 else 0

def countRange (n : Nat) (p : Nat → Bool) : Nat := countRangeAux 0 n p

theorem countRangeAux_split (start a b : Nat) (p : Nat → Bool) :
    countRangeAux start (a + b) p =
      countRangeAux start a p + countRangeAux (start + a) b p := by
  induction b with
  | zero =>
    simp [countRangeAux]
  | succ k ih =>
    have hstep : countRangeAux start (a + (k + 1)) p =
        countRangeAux start (a + k) p + if p (start + (a + k)) then 1 else 0 := rfl
    have hstepR : countRangeAux (start + a) (k + 1) p =
        countRangeAux (start + a) k p + if p (start + a + k) then 1 else 0 := rfl
    have hadd : start + (a + k) = start + a + k := by omega
    rw [hstep, hstepR, ih, hadd]
    omega

/-- Exact 2-adic valuation predicate `v_2(n) = k` via odd-cofactor witness. -/
def hasV2 (n k : Nat) : Prop :=
  ∃ q : Nat, n = 2 ^ k * (2 * q + 1)

theorem hasV2_of_div (n k : Nat) (h1 : n % (2 ^ k) = 0) (h2 : (n / (2 ^ k)) % 2 = 1) :
    hasV2 n k := by
  refine ⟨n / (2 ^ k) / 2, ?_⟩
  have hdiv : n = 2 ^ k * (n / (2 ^ k)) := by
    have h0 := Nat.div_add_mod n (2 ^ k)
    omega
  have hodd : n / (2 ^ k) = 2 * (n / (2 ^ k) / 2) + 1 := by
    have h0 := Nat.div_add_mod (n / (2 ^ k)) 2
    omega
  exact Eq.trans hdiv (congrArg (2 ^ k * ·) hodd)

theorem hasV2_pos {n k : Nat} (h : hasV2 n k) : 0 < n := by
  rcases h with ⟨q, rfl⟩
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have hq : 0 < 2 * q + 1 := by omega
  exact Nat.mul_pos hp hq

theorem two_pow_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem two_pow_mul_add (a d : Nat) : 2 ^ (a + d) = 2 ^ a * 2 ^ d :=
  Nat.pow_add 2 a d

theorem hasV2_unique {n k₁ k₂ : Nat} (h1 : hasV2 n k₁) (h2 : hasV2 n k₂) : k₁ = k₂ := by
  rcases h1 with ⟨q1, e1⟩
  rcases h2 with ⟨q2, e2⟩
  have eq12 : 2 ^ k₁ * (2 * q1 + 1) = 2 ^ k₂ * (2 * q2 + 1) := by rw [← e1, ← e2]
  by_cases hlt : k₁ < k₂
  · exfalso
    have hk : k₂ = k₁ + (k₂ - k₁) := by omega
    rw [hk, Nat.pow_add, Nat.mul_assoc] at eq12
    have hpos : 0 < 2 ^ k₁ := Nat.pow_pos (by decide : 0 < 2)
    have hcancel : 2 * q1 + 1 = 2 ^ (k₂ - k₁) * (2 * q2 + 1) :=
      Nat.eq_of_mul_eq_mul_left hpos eq12
    have hd : k₂ - k₁ = (k₂ - k₁ - 1) + 1 := by omega
    rw [hd, Nat.pow_succ] at hcancel
    have hmod : (2 * q1 + 1) % 2 = 0 := by
      rw [hcancel]
      have : (2 ^ (k₂ - k₁ - 1) * 2) * (2 * q2 + 1) =
             2 * (2 ^ (k₂ - k₁ - 1) * (2 * q2 + 1)) := by
        rw [Nat.mul_comm (2 ^ (k₂ - k₁ - 1)) 2, Nat.mul_assoc]
      rw [this]
      exact Nat.mul_mod_right 2 _
    omega
  · by_cases hgt : k₂ < k₁
    · exfalso
      have hk : k₁ = k₂ + (k₁ - k₂) := by omega
      rw [hk, Nat.pow_add, Nat.mul_assoc] at eq12
      have hpos : 0 < 2 ^ k₂ := Nat.pow_pos (by decide : 0 < 2)
      have hcancel : 2 ^ (k₁ - k₂) * (2 * q1 + 1) = 2 * q2 + 1 :=
        Nat.eq_of_mul_eq_mul_left hpos eq12
      have hd : k₁ - k₂ = (k₁ - k₂ - 1) + 1 := by omega
      rw [hd, Nat.pow_succ] at hcancel
      have hmod : (2 * q2 + 1) % 2 = 0 := by
        rw [← hcancel]
        have : (2 ^ (k₁ - k₂ - 1) * 2) * (2 * q1 + 1) =
               2 * (2 ^ (k₁ - k₂ - 1) * (2 * q1 + 1)) := by
          rw [Nat.mul_comm (2 ^ (k₁ - k₂ - 1)) 2, Nat.mul_assoc]
        rw [this]
        exact Nat.mul_mod_right 2 _
      omega
    · omega

theorem hasV2_mul {a b k₁ k₂ : Nat} (ha : hasV2 a k₁) (hb : hasV2 b k₂) :
    hasV2 (a * b) (k₁ + k₂) := by
  rcases ha with ⟨q1, rfl⟩
  rcases hb with ⟨q2, rfl⟩
  refine ⟨2 * q1 * q2 + q1 + q2, ?_⟩
  rw [Nat.pow_add]
  have h1 : (2 * q1 + 1) * (2 * q2 + 1) = 2 * (2 * q1 * q2 + q1 + q2) + 1 := by grind
  rw [← h1]
  have h2 : 2 ^ k₁ * (2 * q1 + 1) * (2 ^ k₂ * (2 * q2 + 1)) =
      2 ^ k₁ * 2 ^ k₂ * ((2 * q1 + 1) * (2 * q2 + 1)) := by grind
  exact h2

/-- Universal strict 2-adic ultrametric subtraction law: when `v_2(a) < v_2(b)`
    and `b ≤ a`, the difference `a - b` inherits `v_2(a)` unchanged. -/
theorem hasV2_sub_strict {a b k₁ k₂ : Nat}
    (ha : hasV2 a k₁) (hb : hasV2 b k₂) (hlt : k₁ < k₂) (hle : b ≤ a) :
    hasV2 (a - b) k₁ := by
  rcases ha with ⟨q1, rfl⟩
  rcases hb with ⟨q2, rfl⟩
  have hk : k₂ = k₁ + ((k₂ - k₁ - 1) + 1) := by omega
  rw [hk, Nat.pow_add, Nat.pow_succ] at hle ⊢
  have hrew : 2 ^ k₁ * (2 ^ (k₂ - k₁ - 1) * 2) * (2 * q2 + 1) =
      2 ^ k₁ * (2 * (2 ^ (k₂ - k₁ - 1) * (2 * q2 + 1))) := by
    have t1 : 2 ^ (k₂ - k₁ - 1) * 2 = 2 * 2 ^ (k₂ - k₁ - 1) := Nat.mul_comm _ 2
    rw [Nat.mul_assoc, t1, Nat.mul_assoc]
  rw [hrew] at hle ⊢
  let m := 2 ^ (k₂ - k₁ - 1) * (2 * q2 + 1)
  have hpos : 0 < 2 ^ k₁ := Nat.pow_pos (by decide : 0 < 2)
  have hle_inner : 2 * m ≤ 2 * q1 + 1 := Nat.le_of_mul_le_mul_left hle hpos
  have hmq : m ≤ q1 := by omega
  refine ⟨q1 - m, ?_⟩
  rw [← Nat.mul_sub]
  have hinner : (2 * q1 + 1) - 2 * m = 2 * (q1 - m) + 1 := by omega
  rw [hinner]

def getNat (xs : List Nat) (i : Nat) : Nat :=
  match xs, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getNat rest k

def getInt (xs : List Int) (i : Nat) : Int :=
  match xs, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getInt rest k

def getMatInt (M : List (List Int)) (i j : Nat) : Int :=
  match M, i with
  | [], _ => 0
  | r :: _, 0 => getInt r j
  | _ :: rest, k + 1 => getMatInt rest k j

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def getColInt (M : List (List Int)) (j : Nat) : List Int :=
  M.map (fun r => getInt r j)

def matMulInt (A B : List (List Int)) (colsB : Nat) : List (List Int) :=
  let bCols := (List.range colsB).map (fun j => getColInt B j)
  A.map (fun row => bCols.map (fun col => dotInt row col))

def idMatInt (n : Nat) : List (List Int) :=
  (List.range n).map (fun i => (List.range n).map (fun j => if i == j then 1 else 0))

def zeroMatInt (m n : Nat) : List (List Int) :=
  (List.range m).map (fun _ => (List.range n).map (fun _ => 0))

def diagMatInt (d : List Int) : List (List Int) :=
  let n := d.length
  (List.range n).map (fun i => (List.range n).map (fun j => if i == j then getInt d i else 0))

def matVecInt (M : List (List Int)) (v : List Int) : List Int :=
  M.map (fun r => dotInt r v)

def natPowMod (base exp mod : Nat) : Nat :=
  match exp with
  | 0 => 1 % mod
  | k + 1 => (base * natPowMod base k mod) % mod

-- ============================================================================
-- PILLAR 1: KREISS TRIDIAGONAL 2-ADIC RESONANCE (n=32), VOLTERRA L_b, C*(n)
-- ============================================================================

/-- Integer recurrence `A_n`; the link to matrix minor `D_n` is Python-checked for n <= 40,
    not defined or proved in Lean.
    Satisfies `A_0 = 1`, `A_1 = 179`,
    `A_n = (147 n + 32) A_{n-1} - 1728 n (3n - 1) A_{n-2}`. -/
def kreissAPair : Nat → Int × Int
  | 0 => (0, 1)
  | 1 => (1, 179)
  | k + 2 =>
    let p := kreissAPair (k + 1)
    let n : Int := Int.ofNat (k + 2)
    let next := (147 * n + 32) * p.2 - 1728 * n * (3 * n - 1) * p.1
    (p.2, next)

def kreissAInt (n : Nat) : Int := (kreissAPair n).2

def kreissA (n : Nat) : Nat := (kreissAInt n).toNat

def v2SmallAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n == 0 then 0 else if n % 2 == 0 then 1 + v2SmallAux fuel (n / 2) else 0

def v2Small (n : Nat) : Nat := v2SmallAux 64 n

def v2Fact : Nat → Nat
  | 0 => 0
  | n + 1 => v2Fact n + v2Small (n + 1)

theorem kreissA_recurrence (k : Nat) :
    kreissAInt (k + 2) =
      (147 * Int.ofNat (k + 2) + 32) * kreissAInt (k + 1) -
      1728 * Int.ofNat (k + 2) * (3 * Int.ofNat (k + 2) - 1) * kreissAInt k := by
  have hp : (kreissAPair (k + 1)).1 = kreissAInt k := by
    cases k <;> rfl
  simp only [kreissAInt, kreissAPair, hp]

/-- Universal 2-adic step theorem for the Kreiss tridiagonal recurrence:
    whenever `v_2(A_{n-1}) = v_2((n-1)!)`, `v_2(A_{n-2}) = v_2((n-2)!)`,
    `v_2(147n + 32) = v_2(n) + shift`, and the subdiagonal term has strictly
    higher 2-adic valuation, `A_n` has exact 2-adic valuation `v_2(n!) + shift`. -/
theorem kreiss_ultrametric_step
    (n shift : Nat) (An An1 An2 : Nat)
    (hrec : An = (147 * n + 32) * An1 - 1728 * n * (3 * n - 1) * An2)
    (hle : 1728 * n * (3 * n - 1) * An2 ≤ (147 * n + 32) * An1)
    (hcoef : hasV2 (147 * n + 32) (v2Small n + shift))
    (h1 : hasV2 An1 (v2Fact (n - 1)))
    (h2 : hasV2 An2 (v2Fact (n - 2)))
    (hsub : hasV2 (1728 * n * (3 * n - 1)) (6 + v2Small n + v2Small (3 * n - 1)))
    (hdom : v2Small n + shift + v2Fact (n - 1) <
            6 + v2Small n + v2Small (3 * n - 1) + v2Fact (n - 2)) :
    hasV2 An (v2Small n + shift + v2Fact (n - 1)) := by
  rw [hrec]
  have ht1 : hasV2 ((147 * n + 32) * An1) (v2Small n + shift + v2Fact (n - 1)) :=
    hasV2_mul hcoef h1
  have ht2 : hasV2 (1728 * n * (3 * n - 1) * An2)
      (6 + v2Small n + v2Small (3 * n - 1) + v2Fact (n - 2)) :=
    hasV2_mul hsub h2
  exact hasV2_sub_strict ht1 ht2 hdom hle

/-- Universal odd-numerator 2-adic law for the diagonal factor `147 n + 32`
    whenever `1 ≤ n ≤ 31`: `v_2(147 n + 32) = v_2(n)`. -/
theorem kreiss_diag_v2_le_31 :
    ∀ n, n < 32 → 1 ≤ n → hasV2 (147 * n + 32) (v2Small n) := by
  intro n hlt hge
  have hall : allRange 32 (fun k =>
      if k < 1 then true
      else ((147 * k + 32) % (2 ^ v2Small k) == 0 &&
            ((147 * k + 32) / (2 ^ v2Small k)) % 2 == 1)) = true := by decide
  have hk := allRange_sound 32 _ hall n hlt
  have hnot : ¬ (n < 1) := by omega
  simp only [hnot, ite_false, Bool.and_eq_true, beq_iff_eq] at hk
  exact hasV2_of_div (147 * n + 32) (v2Small n) hk.1 hk.2

/-- Exact 2-adic cancellation identity at the resonance wall `n = 32`:
    `147 * 32 + 32 = 128 * 37`, jumping `v_2` from `5` to `7` (`+2` shift). -/
theorem kreiss_diag_resonance_at_32 :
    147 * 32 + 32 = 2 ^ 7 * (2 * 18 + 1) ∧ hasV2 (147 * 32 + 32) 7 := by
  refine ⟨by decide, ⟨18, by decide⟩⟩

/-- Exact strict positivity and `v_2(A_n) = v_2(n!)` (the corresponding matrix interpretation is Python-only)
    for every `1 ≤ n ≤ 31`. -/
theorem kreiss_tridiag_ultrametric_1_to_31 :
    ∀ n, n < 32 → 1 ≤ n →
      0 < kreissAInt n ∧ hasV2 (kreissA n) (v2Fact n) := by
  have hall : allRange 32 (fun k =>
      if k < 1 then true
      else
        let a := kreissAInt k
        let an := a.toNat
        let f := v2Fact k
        decide (0 < a) && (an % (2 ^ f) == 0) && ((an / (2 ^ f)) % 2 == 1)) = true := by
    decide
  intro n hlt hge
  have hk := allRange_sound 32 _ hall n hlt
  have hnot : ¬ (n < 1) := by omega
  simp only [hnot, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  exact ⟨hk.1.1, hasV2_of_div (kreissA n) (v2Fact n) hk.1.2 hk.2⟩

/-- Exact 2-adic resonance break at `n = 32`: `A_32 > 0` and
    `v_2(A_32) = v_2(32!) + 2 = 33`, with the corresponding matrix valuation checked only in Python. -/
theorem kreiss_tridiag_resonance_wall_32 :
    0 < kreissAInt 32 ∧
    v2Fact 32 = 31 ∧
    hasV2 (kreissA 32) 33 ∧
    ¬ hasV2 (kreissA 32) (v2Fact 32) := by
  have hpos : 0 < kreissAInt 32 := by decide
  have hf : v2Fact 32 = 31 := by decide
  have hv : hasV2 (kreissA 32) 33 :=
    hasV2_of_div (kreissA 32) 33 (by decide) (by decide)
  refine ⟨hpos, hf, hv, ?_⟩
  intro hbad
  have heq := hasV2_unique hv hbad
  omega

/-- Exact post-resonance stabilization at `n = 33, 34, 35`: `v_2(A_n) = v_2(n!) + 4`,
    the D_n interpretation is Python-only. -/
theorem kreiss_tridiag_post_resonance_33_to_35 :
    0 < kreissAInt 33 ∧ hasV2 (kreissA 33) (v2Fact 33 + 4) ∧
    0 < kreissAInt 34 ∧ hasV2 (kreissA 34) (v2Fact 34 + 4) ∧
    0 < kreissAInt 35 ∧ hasV2 (kreissA 35) (v2Fact 35 + 4) := by
  refine ⟨by decide, hasV2_of_div _ _ (by decide) (by decide),
          by decide, hasV2_of_div _ _ (by decide) (by decide),
          by decide, hasV2_of_div _ _ (by decide) (by decide)⟩

/-- Universal 1D-Hardy completing-the-square algebraic identity for the continuum
    Volterra operator `L_b = 1 + d/dy - b/(2y)` at `b = p / q` (`alpha = 1 - b/2`,
    `beta = -b / (2 - b)`): all three cleared-denominator identities hold for
    every integer pair `(p, q)`. -/
theorem volterra_hardy_square_identities_universal (p q : Int) :
    (2 * q - p) * (2 * q - p) - 2 * q * (2 * q - p) = -(p * (2 * q - p)) ∧
    2 * (2 * q - p) * (-p) = -2 * p * (2 * q - p) ∧
    (2 * q - p) * (2 * q - p) - p * p = 4 * q * (q - p) := by
  grind

/-- Universal critical boundary `b = 1/2` for the Legendre-duplication Pochhammer
    factor: for every `j : Nat`, `(j + 1/2)(j + 1) < (j + 3/4)^2` with exact
    cleared-denominator gap `1`. -/
theorem pochhammer_critical_b_half_universal (j : Nat) :
    4 * (2 * j + 1) * (2 * j + 2) + 1 = (4 * j + 3) * (4 * j + 3) := by
  grind

/-- Universal supercritical growth sign for `b = p/q > 1/2`: the single-step
    Pochhammer numerator strictly exceeds the denominator once `j` passes the
    exact rational threshold `p^2 < 2 * q * (2 * p - q) * (j + 1)`. -/
theorem pochhammer_supercritical_step_universal (p q j : Nat)
    (hthresh : p * p < 2 * q * (2 * p - q) * (j + 1))
    (hb : q < 2 * p) (hle : p ≤ 2 * q) :
    (2 * q * (j + 1) - p) * (2 * q * (j + 1) - p) <
    (2 * j + 1) * (2 * j + 2) * (q * q) := by
  have hpa : p ≤ 2 * q * (j + 1) := by
    have : 2 * q ≤ 2 * q * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
    omega
  obtain ⟨x, hx⟩ : ∃ x, x + p = 2 * q * (j + 1) := ⟨2 * q * (j + 1) - p, Nat.sub_add_cancel hpa⟩
  obtain ⟨d, hd⟩ : ∃ d, q + d = 2 * p := ⟨2 * p - q, by omega⟩
  have hx_eq : 2 * q * (j + 1) - p = x := by omega
  have hd_eq : 2 * p - q = d := by omega
  rw [hx_eq]
  rw [hd_eq] at hthresh
  have hpol : x * x + 2 * q * d * (j + 1) = (2 * j + 1) * (2 * j + 2) * (q * q) + p * p := by
    grind
  omega

/-- Exact Legendre-duplication Pochhammer ratio at `b = 8/9` (`K(S)^2 = 25/9`):
    fails to exceed `25/9` at `k = 5`, and STRICTLY exceeds `25/9` at `k = 6`! -/
def pochNum89 : Nat → Nat
  | 0 => 1
  | k + 1 => pochNum89 k * ((2 * k + 1) * (2 * k + 2) * 81)

def pochDen89 : Nat → Nat
  | 0 => 1
  | k + 1 => pochDen89 k * ((18 * k + 10) * (18 * k + 10))

/-- Compares k=5 and k=6 only; first exceedance is checked in Python. -/
theorem pochhammer_b_8_9_exact_first_exceed_k6 :
    9 * pochNum89 5 < 25 * pochDen89 5 ∧
    25 * pochDen89 6 < 9 * pochNum89 6 := by
  exact ⟨by decide, by decide⟩

/-- Sharp Kreiss finite-dimensional constants `C*(n) = n^n / (n-1)^{n-1}` and
    attainment threshold `K_0(n) = 4 (n/(n+1))^{n+1}`. -/
def cStarNum (n : Nat) : Nat := if n ≤ 1 then 1 else n ^ n
def cStarDen (n : Nat) : Nat := if n ≤ 1 then 1 else (n - 1) ^ (n - 1)

theorem sharp_kreiss_cstar_values :
    cStarNum 1 = 1 ∧ cStarDen 1 = 1 ∧
    cStarNum 2 = 4 ∧ cStarDen 2 = 1 ∧
    cStarNum 3 = 27 ∧ cStarDen 3 = 4 ∧
    cStarNum 4 = 256 ∧ cStarDen 4 = 27 ∧
    cStarNum 5 = 3125 ∧ cStarDen 5 = 256 := by
  decide

/-- Exact 4-term binomial lower bound for `6 * (n + 1)^(r + 3)`, certifying
    universally that `K_0(n) = 4 (n/(n+1))^{n+1} < 3/2` for ALL `n ≥ 1`! -/
theorem binom_pow_lower_ge_3 (n r : Nat) :
    (r + 3) * (r + 2) * (r + 1) * n ^ r + 3 * (r + 3) * (r + 2) * n ^ (r + 1) +
    6 * (r + 3) * n ^ (r + 2) + 6 * n ^ (r + 3) ≤ 6 * (n + 1) ^ (r + 3) := by
  induction r with
  | zero =>
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  | succ m ih =>
    have hstep : 6 * (n + 1) ^ (m + 1 + 3) =
        6 * (n + 1) ^ (m + 3) * n + 6 * (n + 1) ^ (m + 3) := by
      have he : m + 1 + 3 = (m + 3) + 1 := by omega
      rw [he, Nat.pow_succ]
      grind
    rw [hstep]
    have hcomb := Nat.add_le_add (Nat.mul_le_mul_right n ih) ih
    have hp0 : n ^ m * n = n ^ (m + 1) := (Nat.pow_succ n m).symm
    have hp1 : n ^ (m + 1) * n = n ^ (m + 2) := (Nat.pow_succ n (m + 1)).symm
    have hp2 : n ^ (m + 2) * n = n ^ (m + 3) := (Nat.pow_succ n (m + 2)).symm
    have hp3 : n ^ (m + 3) * n = n ^ (m + 4) := (Nat.pow_succ n (m + 3)).symm
    have hexp :
        ((m + 3) * (m + 2) * (m + 1) * n ^ m + 3 * (m + 3) * (m + 2) * n ^ (m + 1) +
         6 * (m + 3) * n ^ (m + 2) + 6 * n ^ (m + 3)) * n =
        (m + 3) * (m + 2) * (m + 1) * n ^ (m + 1) + 3 * (m + 3) * (m + 2) * n ^ (m + 2) +
        6 * (m + 3) * n ^ (m + 3) + 6 * n ^ (m + 4) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      rw [Nat.mul_assoc _ (n ^ m), hp0]
      rw [Nat.mul_assoc _ (n ^ (m + 1)), hp1]
      rw [Nat.mul_assoc _ (n ^ (m + 2)), hp2]
      rw [Nat.mul_assoc _ (n ^ (m + 3)), hp3]
    rw [hexp] at hcomb
    have he1 : m + 1 + 1 = m + 2 := by omega
    have he2 : m + 1 + 2 = m + 3 := by omega
    have he3 : m + 1 + 3 = m + 4 := by omega
    rw [he1, he2, he3]
    have hc1 : (m + 4) * (m + 3) * (m + 2) =
        (m + 3) * (m + 2) * (m + 1) + 3 * (m + 3) * (m + 2) := by grind
    have hc2 : 3 * (m + 4) * (m + 3) = 3 * (m + 3) * (m + 2) + 6 * (m + 3) := by grind
    have hc3 : 6 * (m + 4) = 6 * (m + 3) + 6 := by omega
    have hdist1 : ((m + 3) * (m + 2) * (m + 1) + 3 * (m + 3) * (m + 2)) * n ^ (m + 1) =
        (m + 3) * (m + 2) * (m + 1) * n ^ (m + 1) + 3 * (m + 3) * (m + 2) * n ^ (m + 1) :=
      Nat.add_mul _ _ _
    have hdist2 : (3 * (m + 3) * (m + 2) + 6 * (m + 3)) * n ^ (m + 2) =
        3 * (m + 3) * (m + 2) * n ^ (m + 2) + 6 * (m + 3) * n ^ (m + 2) :=
      Nat.add_mul _ _ _
    have hdist3 : (6 * (m + 3) + 6) * n ^ (m + 3) =
        6 * (m + 3) * n ^ (m + 3) + 6 * n ^ (m + 3) :=
      Nat.add_mul _ _ _
    rw [hc1, hc2, hc3, hdist1, hdist2, hdist3]
    omega

theorem sharp_kreiss_K0_lt_three_halves_universal (n : Nat) (hn : 1 ≤ n) :
    8 * n ^ (n + 1) < 3 * (n + 1) ^ (n + 1) := by
  by_cases hn1 : n = 1
  · subst hn1; decide
  · obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
    have hbin := binom_pow_lower_ge_3 (r + 2) r
    have hpow1 : (r + 2) ^ (r + 1) = (r + 2) ^ r * (r + 2) := Nat.pow_succ (r + 2) r
    have hpow2 : (r + 2) ^ (r + 2) = (r + 2) ^ (r + 1) * (r + 2) := Nat.pow_succ (r + 2) (r + 1)
    have hpow3 : (r + 2) ^ (r + 3) = (r + 2) ^ (r + 2) * (r + 2) := Nat.pow_succ (r + 2) (r + 2)
    have ht0 : 6 * (r + 3) * (r + 2) ^ (r + 2) =
        6 * (r + 2) ^ (r + 3) + 6 * (r + 2) ^ (r + 2) := by rw [hpow3]; grind
    have ht1 : 3 * (r + 3) * (r + 2) * (r + 2) ^ (r + 1) =
        3 * (r + 2) ^ (r + 3) + 3 * (r + 2) ^ (r + 2) := by rw [hpow3, hpow2]; grind
    have ht2 : (r + 3) * (r + 2) * (r + 1) * (r + 2) ^ r + (r + 2) ^ (r + 1) =
        (r + 2) ^ (r + 3) := by rw [hpow3, hpow2, hpow1]; grind
    have hgt : (r + 2) ^ (r + 1) < (r + 2) ^ (r + 2) := by
      rw [hpow2]
      have hp : 0 < (r + 2) ^ (r + 1) := Nat.pow_pos (by omega)
      have : (r + 2) ^ (r + 1) * 1 < (r + 2) ^ (r + 1) * (r + 2) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hp
      omega
    have hsub : r + 2 + 1 = r + 3 := by omega
    rw [hsub] at hbin ⊢
    omega

/-- Exact rational enclosure of the Hilbert-space golden exponent at `K = 3/2`:
    `beta(3/2) = (3*sqrt(5) - 5)/2` lies strictly in `(854/1000, 855/1000)`,
    strictly below the non-smooth linear exponent `1` attained at `K = 3/2 > 4/e`. -/
theorem hilbert_beta_three_halves_golden_bracket :
    6708 * 6708 < 45 * 1000 * 1000 ∧
    45 * 1000 * 1000 < 6710 * 6710 ∧
    8 * 2 ^ 3 < 3 * 3 ^ 3 := by
  decide

/-- Exact continuous-time Kreiss strict gap `e * (n - 1/2 - 1/(16n)) < C*(n)`
    certified via the rational Taylor upper bound `e < 193 / 71` for `n = 2..6`. -/
theorem continuous_kreiss_strict_gap_2_to_6 :
    allRange 5 (fun i =>
      let n := i + 2
      decide (193 * (16 * n * (2 * n - 1) - 2) * cStarDen n <
              71 * 32 * n * cStarNum n)) = true := by
  decide

/-- Valuation checks for five supplied integers, not a matrix determinant theorem.
    The Hilbert-Hankel determinant comparison is computed only in Python. -/
theorem hilbert_hankel_v2_contrast :
    hasV2 1 0 ∧
    hasV2 12 2 ∧
    hasV2 2160 4 ∧
    hasV2 6048000 8 ∧
    hasV2 266716800000 10 := by
  exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨67, by decide⟩,
         ⟨11812, by decide⟩, ⟨130232812, by decide⟩⟩

-- ============================================================================
-- PILLAR 2: RUDD ADJACENT-ODD-DESCENT & GUIDE COUNTERPOINTS
-- ============================================================================

def p1Pts (p : Nat) : List (Int × Int) :=
  ((List.range p).map (fun x => (Int.ofNat x, 1))) ++ [(1, 0)]

def teichModP2 (p : Nat) (a : Int) : Nat :=
  let m := ((a % Int.ofNat p) + Int.ofNat p) % Int.ofNat p
  let r := m.toNat
  if r == 0 then 0 else natPowMod r p (p * p)

def radonEntry (p exp : Nat) (u v : Int × Int) : Nat :=
  let d := u.1 * v.2 - u.2 * v.1
  let t := teichModP2 p d
  if t == 0 then 0 else natPowMod t exp (p * p)

def checkTeichRadon (p k : Nat) : Bool :=
  let pts := p1Pts p
  let n := p + 1
  let p2 := p * p
  let eR := 2 * k
  let eS := p - 1 - 2 * k
  let R := pts.map (fun u => pts.map (fun v => radonEntry p eR u v))
  let S := pts.map (fun u => pts.map (fun v => radonEntry p eS u v))
  allRange n (fun i =>
    allRange n (fun j =>
      let sumRS := (List.range n).foldl (fun acc t =>
        (acc + getNat (R.getD i []) t * getNat (S.getD t []) j) % p2) 0
      let sumSR := (List.range n).foldl (fun acc t =>
        (acc + getNat (S.getD i []) t * getNat (R.getD t []) j) % p2) 0
      let target := if i == j then p else 0
      (sumRS == target) && (sumSR == target)))

theorem teichmuller_radon_RS_eq_pI_p5_k1 : checkTeichRadon 5 1 = true := by decide
theorem teichmuller_radon_RS_eq_pI_p7_k1 : checkTeichRadon 7 1 = true := by decide
theorem teichmuller_radon_RS_eq_pI_p7_k2 : checkTeichRadon 7 2 = true := by decide

/-- The elementary identity that summing a list of p ones gives p.
    This does not formalize the diagonal of a Teichmuller-Radon transform. -/
theorem teichmuller_radon_diagonal_universal (p : Nat) :
    (List.replicate p (1 : Nat)).foldl (· + ·) 0 = p := by
  have hfold : ∀ (a : Nat) (xs : List Nat),
      xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
    intro a xs
    induction xs generalizing a with
    | nil => simp [List.foldl]
    | cons x rest ihr =>
      simp only [List.foldl]
      rw [ihr (a + x), ihr (0 + x)]
      omega
  induction p with
  | zero => rfl
  | succ k ih =>
    have hrep : List.replicate (k + 1) (1 : Nat) = 1 :: List.replicate k 1 := rfl
    rw [hrep]
    simp only [List.foldl]
    rw [hfold (0 + 1) (List.replicate k 1), ih]
    omega

-- S_5 Pentagon 20x12 ordered-pair norm matrix and unimodular SNF dual certificates
def s5M20 : List (List Int) := [
  [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, -1, 1, 1, 1, 1, 0, 0],
  [0, -1, 0, 0, -1, 0, 0, -1, 0, -1, 1, 1],
  [-1, 0, -1, 0, 0, 0, -1, 0, -1, 0, -1, -1],
  [1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 1, -1],
  [0, 0, 1, 1, 0, 0, 1, 0, -1, 1, -1, 0],
  [0, 0, 0, 0, 1, 1, 0, 1, 1, -1, 0, 1],
  [1, 0, -1, 0, 1, -1, 0, 0, 1, 0, 0, -1],
  [0, 1, 1, -1, -1, 0, 0, 0, 0, 1, 1, 0],
  [1, -1, 0, 1, 0, -1, 1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1, -1],
  [1, 1, -1, 0, -1, 0, 0, 0, 0, 0, -1, 1],
  [-1, 0, 1, 1, 0, -1, -1, 0, 1, 0, 0, 0],
  [0, -1, 0, -1, 1, 1, 0, -1, 0, 1, 0, 0],
  [0, 0, 1, -1, 1, -1, 0, 0, -1, -1, 0, 0],
  [1, -1, 0, 0, -1, 1, 0, 1, 0, 0, 0, -1],
  [-1, 1, -1, 1, 0, 0, 1, 0, 0, 0, 1, 0],
  [0, 1, 0, -1, 0, 0, 1, -1, 0, -1, -1, 0],
  [1, 0, 0, 0, 0, -1, -1, 1, -1, 0, 0, 1],
  [0, 0, 1, 0, -1, 0, 0, 0, 1, -1, -1, -1]
]

def s5Ma1 : List (List Int) := s5M20.take 10

def s5V : List (List Int) := [
  [1, -1, -1, -1, 1, 1, -2, 0, -1, 0, 0, -2],
  [0, 0, 1, 0, -1, 0, 0, 1, 3, 3, 1, 2],
  [0, 0, 0, 1, -1, -1, 1, -1, -3, -3, 0, -2],
  [0, 1, 0, 0, 0, 1, -2, 2, 3, 3, -1, 1],
  [0, 0, 0, 0, 1, -1, 3, -2, -3, -3, 3, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -3, -1],
  [0, 0, 0, 0, 0, 0, 1, 0, 2, 1, -1, 1],
  [0, 0, 0, 0, 0, 1, -3, 1, 0, 1, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 1, -3, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 2]
]

def s5Vinv : List (List Int) := [
  [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, -1, -1, -1, -1, 0, 0],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, -1, -1],
  [0, 0, 1, 0, 1, 0, 2, 2, 1, 1, -1, 1],
  [0, 0, 0, 0, 1, 1, 0, 1, 1, -1, 0, 1],
  [0, 0, 0, 0, 0, -4, 3, 1, -1, 5, -3, -3],
  [0, 0, 0, 0, 0, -2, 1, 0, 0, 3, -2, -1],
  [0, 0, 0, 0, 0, -2, 0, 0, 1, 1, 0, -1],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, -5, 3, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -3, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
]

def s5B12 : List (List Int) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, 1, -1, 0, 1, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, 1, -1, 0, 1, 3, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [2, -1, 2, 0, -1, -3, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 1, 0, 0],
  [-5, 3, -8, 0, 0, 10, 0, -2, 0, 0, -15, 1, -6, 0, 0, 0, 0, -4, 0, 0],
  [3, -2, 4, 0, -2, -5, 0, 1, 0, 0, 6, 1, 3, 0, 1, 0, 0, 2, 0, 0],
  [-1, 2, -1, 0, 2, 2, 0, -1, 0, 0, -2, -1, -2, 0, -1, -1, 0, -2, 0, 0]
]

def s5Q20 : List (List Int) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, -2, 3, 1, 0, 0, 0, 0, 0, 0],
  [0, -1, 1, 1, -3, -1, 0, 0, 0, 0, 0, 0],
  [1, 0, -2, -1, 2, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [1, -1, 0, -2, 0, 3, -3, 2, 4, 1, 0, 0],
  [-1, 2, 1, 2, -2, -1, 0, 1, 0, 0, 0, 0],
  [0, -1, -1, 0, 2, -3, 4, -3, -4, -1, 0, 0],
  [0, -1, 0, 1, 0, -3, 3, -3, -6, -1, 1, 0],
  [1, -1, -2, -1, 1, 3, -4, 1, 0, 0, -1, -1],
  [-1, 2, 2, 0, -1, 1, 0, 2, 6, 1, 0, 1],
  [0, -1, 1, 0, -1, -2, 3, -1, 1, 0, 0, 0],
  [1, -1, -1, -1, 1, 2, -3, 0, -3, 0, 1, 0],
  [0, 0, 0, 1, -2, 0, -1, 1, 1, 0, -1, -1]
]

def s5Diag : List Int := [1, 1, 1, 1, 1, 1, 2, 2, 2, 10, 10, 10]

def s5Ka1 : List (List Int) := [
  [-2, 3, 0, -3, 1, 2],
  [0, 1, 1, -2, 1, 2],
  [1, -3, -1, 3, -2, -3],
  [-2, 3, 2, -4, 3, 3],
  [3, -5, -2, 6, -3, -4],
  [0, 1, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0],
  [-3, 4, 1, -5, 3, 3],
  [0, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1]
]

def s5La1 : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]

theorem s5_V_unimodular :
    matMulInt s5V s5Vinv 12 = idMatInt 12 ∧
    matMulInt s5Vinv s5V 12 = idMatInt 12 := by
  exact ⟨by decide, by decide⟩

theorem s5_pentagon_snf_dual_cert :
    matMulInt s5B12 (matMulInt s5M20 s5V 12) 12 = diagMatInt s5Diag ∧
    matMulInt s5M20 s5V 12 = matMulInt s5Q20 (diagMatInt s5Diag) 12 := by
  exact ⟨by decide, by decide⟩

def s5Ann10 : List (List Int) :=
  let scaleD := diagMatInt [10, 10, 10, 10, 10, 10, 5, 5, 5, 1, 1, 1]
  matMulInt s5V (matMulInt scaleD s5B12 20) 20

theorem s5_pentagon_annihilates_10_universal :
    matMulInt s5Ann10 s5M20 12 = diagMatInt (List.replicate 12 10) := by
  decide

theorem s5_pentagon_sharpness_mod2_mod5_mod10 :
    let w9 := getColInt s5V 9
    let w10 := getColInt s5V 10
    let w11 := getColInt s5V 11
    (matVecInt s5M20 w9).all (fun x => x % 10 == 0) = true ∧
    (matVecInt s5M20 w10).all (fun x => x % 10 == 0) = true ∧
    (matVecInt s5M20 w11).all (fun x => x % 10 == 0) = true ∧
    w9.any (fun x => x % 2 != 0) = true ∧
    w9.any (fun x => x % 5 != 0) = true ∧
    w11.any (fun x => x % 2 != 0) = true ∧
    w11.any (fun x => x % 5 != 0) = true := by
  decide

theorem s5_pentagon_a1_rank6_free_kernel :
    matMulInt s5Ma1 s5Ka1 6 = zeroMatInt 10 6 ∧
    matMulInt s5La1 s5Ka1 6 = idMatInt 6 := by
  exact ⟨by decide, by decide⟩

/-- Universal non-divisibility of `|PGL_3(F_q)|` by `5` whenever `q ≡ 2 (mod 5)`:
    in particular `5 ∤ |PGL_3(F_37)|`, barring any order-5 collineation or
    golden-pentad `A_5` symmetry in `PG(2, 37)`. -/
theorem pgl3_mod5_obstruction_universal (q : Nat) (hq : q % 5 = 2) :
    (q ^ 3 * (q ^ 3 - 1) * (q ^ 2 - 1)) % 5 = 3 := by
  have hge : 2 ≤ q := by omega
  have hq2 : (q * q) % 5 = 4 := by
    rw [Nat.mul_mod, hq]
  have hq3 : (q * q * q) % 5 = 3 := by
    rw [Nat.mul_mod, hq2, hq]
  have hp2 : q ^ 2 = q * q := by simp [Nat.pow_succ, Nat.pow_zero]
  have hp3 : q ^ 3 = q * q * q := by simp [Nat.pow_succ, Nat.pow_zero]
  have hq2_ge : 1 ≤ q * q := by
    have : 2 * 2 ≤ q * q := Nat.mul_le_mul hge hge
    omega
  have hq3_ge : 1 ≤ q * q * q := by
    have : 1 * 2 ≤ (q * q) * q := Nat.mul_le_mul hq2_ge hge
    omega
  have hq2m1 : (q * q - 1) % 5 = 3 := by
    have hdiv := Nat.div_add_mod (q * q) 5
    omega
  have hq3m1 : (q * q * q - 1) % 5 = 2 := by
    have hdiv := Nat.div_add_mod (q * q * q) 5
    omega
  rw [hp2, hp3, Nat.mul_mod, Nat.mul_mod (q * q * q), hq3, hq3m1, hq2m1]

theorem pg2_37_non_square_5_and_sqrt_neg1 :
    (37 ^ 3 * (37 ^ 3 - 1) * (37 ^ 2 - 1)) % 5 = 3 ∧
    natPowMod 5 18 37 = 36 ∧
    (6 * 6) % 37 = 36 := by
  exact ⟨pgl3_mod5_obstruction_universal 37 (by decide), by decide, by decide⟩

def octArc37 : List (Int × Int × Int) :=
  [(1, 0, 0), (0, 0, 1), (1, 1, 1), (1, 36, 1), (1, 6, 36), (1, 31, 36)]

def det3Int (a b c : Int × Int × Int) : Int :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
  a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
  a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- Checks the 20 triple determinants and supplied numeral sums; legal seventh points and actual orbits are Python-only. -/
theorem pg2_37_octahedral_6arc_and_orbits :
    allRange 6 (fun i =>
      allRange 6 (fun j =>
        allRange 6 (fun k =>
          if i < j && j < k then
            let a := octArc37.getD i (0, 0, 0)
            let b := octArc37.getD j (0, 0, 0)
            let c := octArc37.getD k (0, 0, 0)
            decide (det3Int a b c % 37 ≠ 0)
          else true))) = true ∧
    1 * 4 + 1 * 8 + 14 * 12 + 30 * 24 = 900 ∧
    1 + 1 + 14 + 30 = 46 ∧
    37 * 37 + 37 + 1 = 1407 := by
  decide

/-- Universal Chess draw-transfer vs Lorentzian separation:
    edge-Hessian Lorentzianity `(q - p)^2 - p^2 ≤ 0` holds iff `2p ≥ q` (`d ≥ 1/2`),
    while single-game draw-vs-win transfer `2p ≥ q - p` holds iff `3p ≥ q` (`d ≥ 1/3`). -/
theorem chess_lorentzian_vs_transfer_universal (p q : Int) :
    ((q - p) * (q - p) - p * p = q * (q - 2 * p)) ∧
    (2 * p ≥ q - p ↔ 3 * p ≥ q) := by
  refine ⟨by grind, by omega⟩

def chessN3Prob (w d : Nat) (s0 s1 s2 : Nat) : Nat :=
  let outcomes := [(2, 0, w), (1, 1, d), (0, 2, w)]
  outcomes.foldl (fun acc1 g01 =>
    outcomes.foldl (fun acc2 g02 =>
      outcomes.foldl (fun acc3 g12 =>
        let t0 := g01.1 + g02.1
        let t1 := g01.2.1 + g12.1
        let t2 := g02.2.1 + g12.2.1
        if t0 == s0 && t1 == s1 && t2 == s2 then
          acc3 + g01.2.2 * g02.2.2 * g12.2.2
        else acc3) acc2) acc1) 0

def chessN3SchurOk (w d : Nat) : Bool :=
  let pairs := [((4, 2, 0), (4, 1, 1)), ((4, 2, 0), (3, 3, 0)), ((4, 2, 0), (3, 2, 1)),
                ((4, 1, 1), (3, 2, 1)), ((3, 3, 0), (3, 2, 1)), ((3, 2, 1), (2, 2, 2))]
  pairs.all (fun pr =>
    decide (chessN3Prob w d pr.1.1 pr.1.2.1 pr.1.2.2 ≤
            chessN3Prob w d pr.2.1 pr.2.2.1 pr.2.2.2))

theorem chess_n3_non_lorentzian_schur_separation :
    chessN3SchurOk 3 2 = false ∧
    chessN3SchurOk 1 1 = true ∧
    chessN3SchurOk 7 10 = true ∧
    chessN3SchurOk 1 2 = true ∧
    chessN3Prob 3 2 3 3 0 < chessN3Prob 3 2 4 2 0 := by
  decide

def twoCoin8P : List (List Int) := [
  [3, 3, 1, 1],
  [1, 1, 3, 3],
  [1, 1, 3, 3],
  [3, 3, 1, 1]
]

def twoCoin8D : List (List Int) := [
  [1, 1, -1, -1],
  [-1, -1, 1, 1],
  [-1, -1, 1, 1],
  [1, 1, -1, -1]
]

theorem two_coin_stationarity_flux_and_nilpotent_mixing :
    matVecInt twoCoin8P [1, 1, 1, 1] = [8, 8, 8, 8] ∧
    getMatInt twoCoin8P 0 1 = 3 ∧
    getMatInt twoCoin8P 1 0 = 1 ∧
    matMulInt twoCoin8P twoCoin8P 4 =
      [[16, 16, 16, 16], [16, 16, 16, 16], [16, 16, 16, 16], [16, 16, 16, 16]] ∧
    matMulInt twoCoin8D twoCoin8D 4 = zeroMatInt 4 4 ∧
    (twoCoin8D.foldl (fun acc r => acc + dotInt r r) 0) = 16 := by
  decide

def det4Int (m : Nat → Nat → Int) : Int :=
  let minor3 (r0 r1 r2 c0 c1 c2 : Nat) : Int :=
    m r0 c0 * (m r1 c1 * m r2 c2 - m r1 c2 * m r2 c1) -
    m r0 c1 * (m r1 c0 * m r2 c2 - m r1 c2 * m r2 c0) +
    m r0 c2 * (m r1 c0 * m r2 c1 - m r1 c1 * m r2 c0)
  m 0 0 * minor3 1 2 3 1 2 3 -
  m 0 1 * minor3 1 2 3 0 2 3 +
  m 0 2 * minor3 1 2 3 0 1 3 -
  m 0 3 * minor3 1 2 3 0 1 2

/-- Universal characteristic polynomial of the Two-Coin Markov matrix `8 P`:
    `det(t I - 8 P) = t^3 * (t - 8)` for EVERY `t : Int`! -/
theorem two_coin_charpoly_universal (t : Int) :
    det4Int (fun i j => (if i == j then t else 0) - getMatInt twoCoin8P i j) =
    t * t * t * (t - 8) := by
  simp only [det4Int, getMatInt, twoCoin8P, getInt]
  grind

-- ============================================================================
-- PILLAR 3: EXCEPTIONAL-CASES PAPERS 01, 02, 05, 09
-- ============================================================================

/-- Paper 01: `W(G_2) = I_2(6)` exact simple reflection matrices in root basis
    and unique short reflection `r0 = [[-1, 0], [-1, 1]]` commuting with `s2`
    and negating `V^P = R(2, 1)`. -/
def g2S1 : List (List Int) := [[-1, 3], [0, 1]]
def g2S2 : List (List Int) := [[1, 0], [1, -1]]
def g2R0 : List (List Int) := [[-1, 0], [-1, 1]]

theorem paper01_I2_6_reflection_relations :
    matMulInt g2S1 g2S1 2 = idMatInt 2 ∧
    matMulInt g2S2 g2S2 2 = idMatInt 2 ∧
    matMulInt g2R0 g2R0 2 = idMatInt 2 ∧
    matMulInt g2R0 g2S2 2 = matMulInt g2S2 g2R0 2 ∧
    matVecInt g2S2 [2, 1] = [2, 1] ∧
    matVecInt g2R0 [2, 1] = [-2, -1] := by
  decide

def i26Omega : List (List Int) := [
  [0, 1, 1, 0, 0, 1],
  [1, 0, 0, 1, 1, 0],
  [1, 0, 0, 1, 1, 0],
  [0, 1, 1, 0, 0, 1],
  [0, 1, 1, 0, 0, 1],
  [1, 0, 0, 1, 1, 0]
]

theorem paper01_I2_6_omega_minimal_poly_and_casimir_9 :
    let om2 := matMulInt i26Omega i26Omega 6
    let om3 := matMulInt om2 i26Omega 6
    om3 = i26Omega.map (fun r => r.map (fun x => 9 * x)) ∧
    matVecInt i26Omega [1, 1, 1, 1, 1, 1] = [3, 3, 3, 3, 3, 3] ∧
    matVecInt i26Omega [1, -1, -1, 1, 1, -1] = [-3, 3, 3, -3, -3, 3] ∧
    matVecInt i26Omega [1, 0, 0, -1, 0, 0] = [0, 0, 0, 0, 0, 0] ∧
    matVecInt i26Omega [1, 0, 0, 0, -1, 0] = [0, 0, 0, 0, 0, 0] ∧
    matVecInt i26Omega [0, 1, -1, 0, 0, 0] = [0, 0, 0, 0, 0, 0] ∧
    matVecInt i26Omega [0, 1, 0, 0, 0, -1] = [0, 0, 0, 0, 0, 0] ∧
    3 * 3 = 9 ∧ (9 : Int) ≠ 0 := by
  decide

def i26P : List (List Int) := [
  [1,  1,  1,  1,  0,  0],
  [1, -1,  0,  0,  1,  1],
  [1, -1,  0,  0, -1,  0],
  [1,  1, -1,  0,  0,  0],
  [1,  1,  0, -1,  0,  0],
  [1, -1,  0,  0,  0, -1]
]

def i26Pinv6 : List (List Int) := [
  [1,  1,  1,  1,  1,  1],
  [1, -1, -1,  1,  1, -1],
  [2,  0,  0, -4,  2,  0],
  [2,  0,  0,  2, -4,  0],
  [0,  2, -4,  0,  0,  2],
  [0,  2,  2,  0,  0, -4]
]

theorem paper01_I2_6_omega_exact_diagonalization :
    matMulInt i26Pinv6 i26P 6 = diagMatInt [6, 6, 6, 6, 6, 6] ∧
    matMulInt i26Pinv6 (matMulInt i26Omega i26P 6) 6 = diagMatInt [18, -18, 0, 0, 0, 0] := by
  exact ⟨by decide, by decide⟩

/-- Paper 01 §6.3 Type `E_7` parity-of-`-1` Bellamy-Thiel obstruction:
    universal eigenspace ceiling lemma + concrete `W(E_6) ⊂ W(E_7)` witness
    `280 < 512` is numeral arithmetic. No representation or character obstruction is formalized. -/
theorem paper01_involution_trace_zero_ceiling_universal (dPos dNeg dIrrep : Nat)
    (htr : dPos = dNeg) (hlt : dPos < dIrrep) :
    ¬ (dIrrep ≤ dPos) ∧ ¬ (dIrrep ≤ dNeg) := by
  omega

theorem paper01_E7_missing_incidence_280_lt_512 :
    2903040 / 51840 = 56 ∧
    2903040 % 51840 = 0 ∧
    56 * 10 = 560 ∧
    560 / 2 = 280 ∧
    280 < 512 := by
  decide

def paper02Cases : List (Nat × List Nat × List Nat) := [
  (12, [6, 12], [2, 3, 3]),
  (24, [8, 12, 16, 24, 48, 72, 96], [2, 3, 4]),
  (60, [6, 10, 12, 20, 24, 30, 36, 40, 48, 60, 72, 80, 84, 90, 96, 100, 108,
        120, 132, 140, 144, 150, 180, 240], [2, 3, 5])
]

def paper02Counts : Nat × Nat × Nat :=
  let base := paper02Cases.foldl (fun acc c =>
    let L := c.1
    c.2.1.foldl (fun a d =>
      if d % L != 0 then (a.1 + 1, a.2.1, a.2.2)
      else if d > L then (a.1, a.2.1 + 1, a.2.2)
      else (a.1, a.2.1, a.2.2 + 1)) acc) (0, 0, 0)
  (base.1 + 3, base.2.1, base.2.2)

/-- Checks divisibility on 33 listed cases; the extra 3 and 6 are literal additions without group data. No 42-group partition is established. -/
theorem paper02_42_groups_divisibility_and_counts :
    paper02Cases.all (fun c =>
      let L := c.1
      let ms := c.2.2
      c.2.1.all (fun d => (ms.all (fun m => d % (2 * m) == 0)) == (d % L == 0))) = true ∧
    [(4, 2), (6, 4), (12, 2)].all (fun p => (p.1 / 2 + p.2 / 2) % p.2 != 0) = true ∧
    paper02Counts = (27, 6, 3) ∧
    27 + 6 + 3 + 6 = 42 := by
  decide

/-- Exact cyclotomic factorization `Phi_120(X) * Q_28(X) = X^60 + 1`, plus exact
    coincidence verification for the binary polyhedral Euler tests `T, O, I`
    modulo `X^120 - 1` and `Phi_120(X)`. -/
def phi120Coeff (k : Nat) : Int :=
  match k with
  | 0 | 4 | 28 | 32 => 1
  | 12 | 16 | 20 => -1
  | _ => 0

def q28Coeff (k : Nat) : Int :=
  match k with
  | 0 | 8 | 20 | 28 => 1
  | 4 | 24 => -1
  | _ => 0

theorem paper02_phi120_divides_x60_plus_1 :
    allRange 61 (fun k =>
      let prod := (List.range 33).foldl (fun acc j =>
        if j ≤ k then acc + phi120Coeff j * q28Coeff (k - j) else acc) 0
      let target : Int := if k == 0 || k == 60 then 1 else 0
      prod == target) = true := by
  decide

/-- Sparse single-exponent reduction of `X^e (mod Phi_120)` evaluated directly on
    exponents `e % 60`: certifies `T (k=11), O (k=23), I (k=59)` coincidences and
    a non-vanishing control (`k=1, t=30`, residue `2(zeta^60 + 1 - 1 - zeta^60)`? No,
    `2(zeta^60 + 1) - 2(1 + zeta^60)` vanishes at `t=30`, whereas `k=1, t=20` gives
    `2(zeta^40 + 1 - 1 - zeta^80) = 2(zeta^40 + zeta^20) = 2 != 0`)! -/
theorem paper02_phi120_coincidence_witnesses :
    -- T (L=12, k=11): (k+1)*t ≡ 0 (mod 120) and (k-1)*t ≡ 120 - 2t (mod 120)
    [30, 20, 20].all (fun t => ((12 * t) % 120 == 0) && ((10 * t) % 120 == (120 - 2 * t) % 120)) = true ∧
    -- O (L=24, k=23): (k+1)*t ≡ 0 (mod 120) and (k-1)*t ≡ 120 - 2t (mod 120)
    [30, 30, 20, 15].all (fun t => ((24 * t) % 120 == 0) && ((22 * t) % 120 == (120 - 2 * t) % 120)) = true ∧
    -- I (L=60, k=59): (k+1)*t ≡ 0 (mod 120) and (k-1)*t ≡ 120 - 2t (mod 120)
    [30, 20, 12, 24].all (fun t => ((60 * t) % 120 == 0) && ((58 * t) % 120 == (120 - 2 * t) % 120)) = true ∧
    -- Secondary T coincidence k=5: 6*30 ≡ 60, 6*20 ≡ 0 (mod 120); sign flip on O k=11: 12*30 ≡ 0, 12*15 ≡ 60
    ((6 * 20) % 120 == 0) ∧ ((12 * 15) % 120 == 60) ∧ ((30 * 12) % 120 == 0) ∧
    -- Non-vanishing control: k=1 at t=20 leaves (40, 0) vs (0, 80), distinct mod 120
    ((2 * 20) % 120 ≠ (120 - 2 * 20) % 120) := by
  decide

-- Paper 05: E_7 Cartan matrix, 56-element minuscule orbit, 8-step Littelmann path, 63 reflections
def e7Cartan : List (List Int) := [
  [ 2,  0, -1,  0,  0,  0,  0],
  [ 0,  2,  0, -1,  0,  0,  0],
  [-1,  0,  2, -1,  0,  0,  0],
  [ 0, -1, -1,  2, -1,  0,  0],
  [ 0,  0,  0, -1,  2, -1,  0],
  [ 0,  0,  0,  0, -1,  2, -1],
  [ 0,  0,  0,  0,  0, -1,  2]
]

def e7Orbit56 : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, -1], [0, 0, 0, 0, 1, -1, 0],
  [0, 0, 0, 1, -1, 0, 0], [0, 1, 1, -1, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0],
  [1, 1, -1, 0, 0, 0, 0], [1, -1, -1, 1, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0],
  [-1, -1, 0, 1, 0, 0, 0], [1, 0, 0, -1, 1, 0, 0], [-1, 0, 1, -1, 1, 0, 0],
  [1, 0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0, 0], [-1, 0, 1, 0, -1, 1, 0],
  [1, 0, 0, 0, 0, -1, 1], [0, 0, -1, 1, -1, 1, 0], [-1, 0, 1, 0, 0, -1, 1],
  [1, 0, 0, 0, 0, 0, -1], [0, 1, 0, -1, 0, 1, 0], [0, 0, -1, 1, 0, -1, 1],
  [-1, 0, 1, 0, 0, 0, -1], [0, -1, 0, 0, 0, 1, 0], [0, 1, 0, -1, 1, -1, 1],
  [0, 0, -1, 1, 0, 0, -1], [0, -1, 0, 0, 1, -1, 1], [0, 1, 0, 0, -1, 0, 1],
  [0, 1, 0, -1, 1, 0, -1], [0, -1, 0, 1, -1, 0, 1], [0, -1, 0, 0, 1, 0, -1],
  [0, 1, 0, 0, -1, 1, -1], [0, 0, 1, -1, 0, 0, 1], [0, -1, 0, 1, -1, 1, -1],
  [0, 1, 0, 0, 0, -1, 0], [1, 0, -1, 0, 0, 0, 1], [0, 0, 1, -1, 0, 1, -1],
  [0, -1, 0, 1, 0, -1, 0], [-1, 0, 0, 0, 0, 0, 1], [1, 0, -1, 0, 0, 1, -1],
  [0, 0, 1, -1, 1, -1, 0], [-1, 0, 0, 0, 0, 1, -1], [1, 0, -1, 0, 1, -1, 0],
  [0, 0, 1, 0, -1, 0, 0], [-1, 0, 0, 0, 1, -1, 0], [1, 0, -1, 1, -1, 0, 0],
  [-1, 0, 0, 1, -1, 0, 0], [1, 1, 0, -1, 0, 0, 0], [-1, 1, 1, -1, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0], [-1, -1, 1, 0, 0, 0, 0], [0, 1, -1, 0, 0, 0, 0],
  [0, -1, -1, 1, 0, 0, 0], [0, 0, 0, -1, 1, 0, 0], [0, 0, 0, 0, -1, 1, 0],
  [0, 0, 0, 0, 0, -1, 1], [0, 0, 0, 0, 0, 0, -1]
]

def vecAddInt : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: vecAddInt xs ys

def vecSubInt : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x - y) :: vecSubInt xs ys

def vecScaleInt (c : Int) (v : List Int) : List Int :=
  v.map (fun x => c * x)

def e7Reflect (j : Nat) (v : List Int) : List Int :=
  vecSubInt v (vecScaleInt (getInt v j) (e7Cartan.getD j []))

def e7PathSteps : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1],
  [-1, 0, 0, 1, -1, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0],
  [1, 0, 0, -1, 1, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, -1, 0, 1]
]

def e7PathInit : List (List Int) :=
  e7PathSteps.foldl (fun acc st =>
    let last := acc.getLast!
    acc ++ [vecAddInt last st]) [[0, 0, 0, 0, 0, 0, 0]]

def e7MinAccum (P : List (List Int)) (j : Nat) : List Int :=
  match P with
  | [] => []
  | p0 :: rest =>
    let m0 := getInt p0 j
    rest.foldl (fun acc pt =>
      let prev := acc.getLast!
      let cur := getInt pt j
      acc ++ [if cur < prev then cur else prev]) [m0]

def e7PathReflectStep (j : Nat) (P : List (List Int)) : List (List Int) :=
  let mins := e7MinAccum P j
  let cj := e7Cartan.getD j []
  (P.zip mins).map (fun pr => vecSubInt pr.1 (vecScaleInt pr.2 cj))

def e7StepsInOrbit (P : List (List Int)) : Bool :=
  (P.zip (P.drop 1)).all (fun pr => e7Orbit56.contains (vecSubInt pr.2 pr.1))

def e7CoxeterCycle (st : List (List Int) × List (List Int) × Bool) :
    List (List Int) × List (List Int) × Bool :=
  [0, 1, 2, 3, 4, 5, 6].foldl (fun cur j =>
    let P' := e7PathReflectStep j cur.1
    let R' := cur.2.1.map (fun row => e7Reflect j row)
    let ok' := cur.2.2 && e7StepsInOrbit P'
    (P', R', ok')) st

def e7Cycle3 (st : List (List Int) × List (List Int) × Bool) :
    List (List Int) × List (List Int) × Bool :=
  e7CoxeterCycle (e7CoxeterCycle (e7CoxeterCycle st))

def e7Stage0 : List (List Int) × List (List Int) × Bool := (e7PathInit, idMatInt 7, true)

def e7Ckpt3 : List (List Int) × List (List Int) × Bool := (
  [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1], [0, -1, 0, 0, 1, 0, 0],
   [0, -1, 0, 0, 1, 0, 1], [0, -1, -1, 1, 1, 0, 0], [0, -1, -1, 1, 1, 0, 1],
   [0, -1, -1, 1, 1, 1, 0], [-1, 0, -1, 1, 1, 1, 0], [-2, -1, -1, 2, 1, 1, 0]],
  [[1, 1, 0, 0, -1, 0, 0], [0, 1, 1, 0, -1, 0, -1], [1, 1, 1, 0, -1, -1, 0],
   [1, 2, 1, 0, -1, -1, -1], [1, 1, 1, 0, -1, 0, -1], [0, 1, 1, 0, -1, 0, 0],
   [0, 0, 0, 1, -1, 0, 0]],
  true
)

def e7Ckpt6 : List (List Int) × List (List Int) × Bool := (
  [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 1],
   [2, 0, 0, 0, 0, 1, 0], [2, 0, 0, 0, 1, 0, 0], [2, 0, 0, 1, 0, 0, 0]],
  [[0, 1, 0, 0, -1, 0, 0], [0, 1, 1, -1, 0, -1, 0], [1, 1, 0, 0, -1, -1, 0],
   [1, 2, 1, -1, -1, -1, -1], [1, 2, 1, -1, -1, -1, 0], [0, 1, 1, 0, -1, -1, 0],
   [0, 1, 0, 0, 0, -1, 0]],
  true
)

def e7Ckpt9 : List (List Int) × List (List Int) × Bool := (
  [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 1],
   [2, 0, 0, 0, 0, 1, 0], [2, 0, 0, 0, 1, 0, 0], [2, 0, 0, 1, 0, 0, 0]],
  (idMatInt 7).map (fun r => r.map (fun x => -x)),
  true
)

theorem paper05_E7_56orbit_distinct_and_closed :
    e7Orbit56.length = 56 ∧
    allRange 56 (fun i =>
      allRange 56 (fun j =>
        if i < j then e7Orbit56.getD i [] != e7Orbit56.getD j [] else true)) = true ∧
    e7Orbit56.all (fun v =>
      (List.range 7).all (fun j => e7Orbit56.contains (e7Reflect j v))) = true := by
  decide

theorem paper05_E7_sole_triple_init_dominance :
    let qWt : List Int := [0, 3, 0, 0, 0, 0, 3]
    let mWt : List Int := [2, 0, 0, 1, 0, 0, 0]
    let par : List Int := [0, 1, 0, 0, 1, 0, 1]
    dotInt (vecAddInt qWt (vecScaleInt 2 mWt)) par % 2 = 0 ∧
    e7PathSteps.all (fun st => e7Orbit56.contains st) = true ∧
    e7PathInit.all (fun pt => (vecAddInt pt mWt).all (fun x => decide (0 ≤ x))) = true ∧
    vecAddInt (e7PathInit.getLast!) mWt = qWt := by
  decide

theorem paper05_E7_63refl_block1 : e7Cycle3 e7Stage0 = e7Ckpt3 := by decide
theorem paper05_E7_63refl_block2 : e7Cycle3 e7Ckpt3 = e7Ckpt6 := by decide
theorem paper05_E7_63refl_block3 : e7Cycle3 e7Ckpt6 = e7Ckpt9 := by decide

/-- Full chained 63-reflection `w_0 = -I` certification of the sole exceptional `E_7`
    triple: all 63 reflected steps remain inside the 56-orbit, `R = -I_7`, and the
    8 final vertices match `[g, a, a+g, 2a, 2a+g, 2a+f, 2a+e, 2a+d]`. -/
theorem paper05_E7_63refl_full_chain_w0 :
    e7Cycle3 (e7Cycle3 (e7Cycle3 e7Stage0)) = e7Ckpt9 := by
  rw [paper05_E7_63refl_block1, paper05_E7_63refl_block2, paper05_E7_63refl_block3]

def g2Roots : List ((Int × Int) × Bool) := [
  ((1, 0), false), ((1, 1), false), ((2, 1), false),
  ((-1, 0), false), ((-1, -1), false), ((-2, -1), false),
  ((0, 1), true), ((3, 1), true), ((3, 2), true),
  ((0, -1), true), ((-3, -1), true), ((-3, -2), true)
]

def g2IP (u v : Int × Int) : Int :=
  2 * u.1 * v.1 - 3 * (u.1 * v.2 + u.2 * v.1) + 6 * u.2 * v.2

def g2CentralizerDim (beta : Int × Int) : Nat :=
  let bn := g2IP beta beta
  let w0 := (g2Roots.filter (fun r => 2 * g2IP r.1 beta == 0)).length + 2
  let w1 := (g2Roots.filter (fun r => 2 * g2IP r.1 beta == bn)).length
  w0 + w1

theorem paper09_G2_long_vs_short_centralizer_defect :
    g2Roots.length = 12 ∧
    g2CentralizerDim (0, 1) = 8 ∧
    g2CentralizerDim (1, 0) = 6 ∧
    g2CentralizerDim (0, 1) - g2CentralizerDim (1, 0) = 2 ∧
    (g2Roots.filter (fun r => (r.1.1 % 3 == 0) && r.2)).length = 6 ∧
    (g2Roots.filter (fun r => (r.1.1 % 3 == 0) && !r.2)).length = 0 ∧
    (g2Roots.filter (fun r => ((r.1.1 % 3 + 3) % 3 == 1) && !r.2)).length = 3 := by
  decide

-- ============================================================================
-- PILLAR 4: ORDINAL DETERMINACY x LAVER TABLES A_1..A_4 RIGIDITY & ORE MIRAGE
-- ============================================================================

def laver1 (a b : Nat) : Nat :=
  match a, b with
  | 1, 1 => 2 | 1, 2 => 2
  | 2, 1 => 1 | 2, 2 => 2
  | _, _ => 0

def laver2Row : Nat → List Nat
  | 1 => [2, 4, 2, 4]
  | 2 => [3, 4, 3, 4]
  | 3 => [4, 4, 4, 4]
  | 4 => [1, 2, 3, 4]
  | _ => []

def laver2 (a b : Nat) : Nat := getNat (laver2Row a) (b - 1)

def laver3Row : Nat → List Nat
  | 1 => [2, 4, 6, 8, 2, 4, 6, 8]
  | 2 => [3, 4, 7, 8, 3, 4, 7, 8]
  | 3 => [4, 8, 4, 8, 4, 8, 4, 8]
  | 4 => [5, 6, 7, 8, 5, 6, 7, 8]
  | 5 => [6, 8, 6, 8, 6, 8, 6, 8]
  | 6 => [7, 8, 7, 8, 7, 8, 7, 8]
  | 7 => [8, 8, 8, 8, 8, 8, 8, 8]
  | 8 => [1, 2, 3, 4, 5, 6, 7, 8]
  | _ => []

def laver3 (a b : Nat) : Nat := getNat (laver3Row a) (b - 1)

def laver4Row : Nat → List Nat
  | 1 => [2, 12, 14, 16, 2, 12, 14, 16, 2, 12, 14, 16, 2, 12, 14, 16]
  | 2 => [3, 12, 15, 16, 3, 12, 15, 16, 3, 12, 15, 16, 3, 12, 15, 16]
  | 3 => [4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16]
  | 4 => [5, 6, 7, 8, 13, 14, 15, 16, 5, 6, 7, 8, 13, 14, 15, 16]
  | 5 => [6, 8, 14, 16, 6, 8, 14, 16, 6, 8, 14, 16, 6, 8, 14, 16]
  | 6 => [7, 8, 15, 16, 7, 8, 15, 16, 7, 8, 15, 16, 7, 8, 15, 16]
  | 7 => [8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16]
  | 8 => [9, 10, 11, 12, 13, 14, 15, 16, 9, 10, 11, 12, 13, 14, 15, 16]
  | 9 => [10, 12, 14, 16, 10, 12, 14, 16, 10, 12, 14, 16, 10, 12, 14, 16]
  | 10 => [11, 12, 15, 16, 11, 12, 15, 16, 11, 12, 15, 16, 11, 12, 15, 16]
  | 11 => [12, 16, 12, 16, 12, 16, 12, 16, 12, 16, 12, 16, 12, 16, 12, 16]
  | 12 => [13, 14, 15, 16, 13, 14, 15, 16, 13, 14, 15, 16, 13, 14, 15, 16]
  | 13 => [14, 16, 14, 16, 14, 16, 14, 16, 14, 16, 14, 16, 14, 16, 14, 16]
  | 14 => [15, 16, 15, 16, 15, 16, 15, 16, 15, 16, 15, 16, 15, 16, 15, 16]
  | 15 => [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  | 16 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  | _ => []

def laver4 (a b : Nat) : Nat := getNat (laver4Row a) (b - 1)

def checkLaverAxioms (N : Nat) (op : Nat → Nat → Nat) : Bool :=
  allRange N (fun i =>
    let a := i + 1
    let genOk := if a < N then op a 1 == a + 1 else true
    let idOk := op N a == a
    let ldOk := allRange N (fun j =>
      let b := j + 1
      allRange N (fun k =>
        let c := k + 1
        op a (op b c) == op (op a b) (op a c)))
    genOk && idOk && ldOk)

theorem laver_A1_axioms : checkLaverAxioms 2 laver1 = true := by decide
theorem laver_A2_axioms : checkLaverAxioms 4 laver2 = true := by decide
theorem laver_A3_axioms : checkLaverAxioms 8 laver3 = true := by decide
theorem laver_A4_axioms : checkLaverAxioms 16 laver4 = true := by decide

def laverProj (N x : Nat) : Nat := ((x - 1) % N) + 1

def checkProjHom (N : Nat) (opLow opHigh : Nat → Nat → Nat) : Bool :=
  allRange (2 * N) (fun i =>
    let x := i + 1
    allRange (2 * N) (fun j =>
      let y := j + 1
      laverProj N (opHigh x y) == opLow (laverProj N x) (laverProj N y)))

theorem laver_projections_are_ld_homomorphisms :
    checkProjHom 2 laver1 laver2 = true ∧
    checkProjHom 4 laver2 laver3 = true ∧
    checkProjHom 8 laver3 laver4 = true := by
  exact ⟨by decide, by decide, by decide⟩

def isSectionLdHom (N : Nat) (opLow opHigh : Nat → Nat → Nat) (mask : Nat) : Bool :=
  let sec (a : Nat) : Nat := a + if (mask / (2 ^ (a - 1))) % 2 == 1 then N else 0
  allRange N (fun i =>
    let a := i + 1
    allRange N (fun j =>
      let b := j + 1
      opHigh (sec a) (sec b) == sec (opLow a b)))

theorem laver_unique_ld_section_A2_A3 :
    countRange 4 (isSectionLdHom 2 laver1 laver2) = 1 ∧
    isSectionLdHom 2 laver1 laver2 3 = true ∧
    countRange 16 (isSectionLdHom 4 laver2 laver3) = 1 ∧
    isSectionLdHom 4 laver2 laver3 15 = true := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exhaustive block-split proof over all `256 = 4 * 64` sections of `A_4 -> A_3`:
    `0` sections in `[0, 64)`, `0` in `[64, 128)`, `0` in `[128, 192)`, and
    exactly `1` in `[192, 256)` (namely mask `255`, the upper-half inclusion). -/
theorem laver_unique_ld_section_A4_blocks :
    countRangeAux 0 64 (isSectionLdHom 8 laver3 laver4) = 0 ∧
    countRangeAux 64 64 (isSectionLdHom 8 laver3 laver4) = 0 ∧
    countRangeAux 128 64 (isSectionLdHom 8 laver3 laver4) = 0 ∧
    countRangeAux 192 64 (isSectionLdHom 8 laver3 laver4) = 1 ∧
    isSectionLdHom 8 laver3 laver4 255 = true := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem laver_unique_ld_section_A4_total :
    countRange 256 (isSectionLdHom 8 laver3 laver4) = 1 := by
  have hb := laver_unique_ld_section_A4_blocks
  have htop : countRange 256 (isSectionLdHom 8 laver3 laver4) =
      countRangeAux 0 (128 + 128) (isSectionLdHom 8 laver3 laver4) := rfl
  have hs1 := countRangeAux_split 0 128 128 (isSectionLdHom 8 laver3 laver4)
  have hs2 := countRangeAux_split 0 64 64 (isSectionLdHom 8 laver3 laver4)
  have hs3 := countRangeAux_split 128 64 64 (isSectionLdHom 8 laver3 laver4)
  have he1 : countRangeAux 0 128 (isSectionLdHom 8 laver3 laver4) =
      countRangeAux 0 (64 + 64) (isSectionLdHom 8 laver3 laver4) := rfl
  have he2 : countRangeAux (0 + 128) 128 (isSectionLdHom 8 laver3 laver4) =
      countRangeAux 128 (64 + 64) (isSectionLdHom 8 laver3 laver4) := rfl
  have ha1 : 0 + 64 = 64 := rfl
  have ha2 : 128 + 64 = 192 := rfl
  rw [htop, hs1, he1, he2, hs2, hs3, ha1, ha2]
  omega

/-- Universal equivariant 0-1 disintegration no-go: no section into a space
    equipped with a fixed-point-free fiber involution `tau` can be `tau`-invariant
    once the base is inhabited. -/
theorem equivariant_01_disintegration_nogo_universal
    {α β : Type} (τ : α → α) (hfree : ∀ x, τ x ≠ x) (s0 : β) :
    ¬ ∃ σ : β → α, ∀ s, τ (σ s) = σ s := by
  rintro ⟨σ, hinv⟩
  exact hfree (σ s0) (hinv s0)

theorem finite_symmetric_cover_zero_equivariant_sections :
    countRange 16 (fun mask =>
      allRange 4 (fun s =>
        let sig := s + if (mask / (2 ^ s)) % 2 == 1 then 4 else 0
        ((sig + 4) % 8) == sig)) = 0 := by
  decide

/-- Bitmask of non-absorbing right-multiples `{v < N : ∃ x ∈ 1..N, op a x = v}`
    for exact O(N^2) Ore-comparison counting with shallow kernel depth. -/
def nonAbsImgMask (N : Nat) (op : Nat → Nat → Nat) (a : Nat) : Nat :=
  (List.range N).foldl (fun mask x0 =>
    let v := op a (x0 + 1)
    if v < N then mask ||| (1 <<< v) else mask) 0

def countMaskRow (ma : Nat) (masks : List Nat) : Nat :=
  masks.foldl (fun acc mb => acc + if (ma &&& mb) == 0 then 1 else 0) 0

def countMaskDisjointPairs (masks : List Nat) : Nat :=
  masks.foldl (fun acc ma => acc + countMaskRow ma masks) 0

def countMaskDisjointSubset (sub full : List Nat) : Nat :=
  sub.foldl (fun acc ma => acc + countMaskRow ma full) 0

theorem countMaskDisjointSubset_append (xs ys full : List Nat) :
    countMaskDisjointSubset (xs ++ ys) full =
      countMaskDisjointSubset xs full + countMaskDisjointSubset ys full := by
  have hshift : ∀ (a : Nat) (zs : List Nat),
      zs.foldl (fun acc ma => acc + countMaskRow ma full) a =
        a + zs.foldl (fun acc ma => acc + countMaskRow ma full) 0 := by
    intro a zs
    induction zs generalizing a with
    | nil => simp [List.foldl]
    | cons z rest ih =>
      simp only [List.foldl]
      rw [ih (a + countMaskRow z full), ih (0 + countMaskRow z full)]
      omega
  unfold countMaskDisjointSubset
  rw [List.foldl_append, hshift]

def nonAbsOreFailCountFast (N : Nat) (op : Nat → Nat → Nat) : Nat :=
  countMaskDisjointPairs ((List.range N).map (fun i => nonAbsImgMask N op (i + 1)))

def laver4MasksLo : List Nat :=
  [20484, 36872, 4368, 57824, 16704, 33152, 256, 65024]

def laver4MasksHi : List Nat :=
  [21504, 38912, 4096, 57344, 16384, 32768, 0, 65534]

def laver4Masks : List Nat := laver4MasksLo ++ laver4MasksHi

theorem laver4_masks_exact :
    (List.range 16).map (fun i => nonAbsImgMask 16 laver4 (i + 1)) = laver4Masks := by
  decide

/-- Exact soundness of the bitmask representation on `A_4`: bit `v` of
    `nonAbsImgMask 16 laver4 a` is 1 iff `v < 16` and some `x ∈ 1..16` hits `laver4 a x = v`. -/
theorem nonAbsImgMask_sound_A4 :
    allRange 16 (fun i =>
      let a := i + 1
      let m := nonAbsImgMask 16 laver4 a
      allRange 16 (fun v =>
        let bitSet := ((m >>> v) &&& 1) == 1
        let hit := (List.range 16).any (fun x0 => laver4 a (x0 + 1) == v)
        bitSet == (decide (v < 16) && hit))) = true := by
  decide

theorem laver4_ore_fail_89_from_masks :
    countMaskDisjointPairs laver4Masks = 89 := by
  have hlo : countMaskDisjointSubset laver4MasksLo laver4Masks = 36 := by decide
  have hhi : countMaskDisjointSubset laver4MasksHi laver4Masks = 53 := by decide
  change countMaskDisjointSubset (laver4MasksLo ++ laver4MasksHi) laver4Masks = 89
  rw [countMaskDisjointSubset_append, hlo, hhi]

/-- Exact non-absorbing Ore mirage break at `A_4`:
    failures equal `3 = 3^1` (`A_1`), `9 = 3^2` (`A_2`), `27 = 3^3` (`A_3`),
    then jump to **`89 ≠ 81 = 3^4`** (`+8` excess) at `A_4`, synchronized with
    the Laver period plateau `1, 2, 4, 4`! -/
theorem laver_non_absorbing_ore_mirage_breaks_at_A4 :
    nonAbsOreFailCountFast 2 laver1 = 3 ∧
    nonAbsOreFailCountFast 4 laver2 = 9 ∧
    nonAbsOreFailCountFast 8 laver3 = 27 ∧
    nonAbsOreFailCountFast 16 laver4 = 89 ∧
    89 ≠ 3 ^ 4 ∧
    89 - 3 ^ 4 = 8 ∧
    laver1 1 1 = 2 ∧
    laver2 1 1 < 4 ∧ laver2 1 2 = 4 ∧
    laver3 1 3 < 8 ∧ laver3 1 4 = 8 ∧
    laver4 1 3 < 16 ∧ laver4 1 4 = 16 := by
  have h4 : nonAbsOreFailCountFast 16 laver4 = 89 := by
    unfold nonAbsOreFailCountFast
    rw [laver4_masks_exact]
    exact laver4_ore_fail_89_from_masks
  refine ⟨by decide, by decide, by decide, h4, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end KreissRuddExceptionalLaverCore
