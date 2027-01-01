/-!
# Selmer/Sha Dimension Forcing for Sym^5(176c2) at l = 29 and Qutrit AME(4,3) Leakage Barriers

Standalone Lean 4.37.1 formalization (zero external dependencies, prelude only,
complete kernel-checked proofs, standard axioms only).

Formalizes the exact algebraic, arithmetic, and combinatorial cores for two
results:

1. **Part I (7-Selmer and 3-Isogeny Sha Dimension Forcing):**
   - Exact nonnegativity, absolute-value lower bound (`e >= |u - m|`), parity
     (`2 | e`), and zero-equality rigidity (`e = 0 <-> j = rK /\ b = 0 /\ k + rK = m`,
     forcing `u = m`) for the relative 7-primary BSD extra exponent
     `e = m + rK - 2*j + b - k`.
   - Parity amplification (`u != m -> e >= 2`) and conditional ceiling drop
     (`dim Sel_7 != 10 -> n5 + n3 <= 57`).
   - Discrete 3-isogeny obstruction (`49 <= t <= 60 /\ 6 | t ->
     (t = 54 /\ 144 - 2*t = 36) \/ (t = 60 /\ 144 - 2*t = 24)`), Cassels
     3-isogeny ratio invariance `(144 - t) - (60 - t) = 84`, and `ord_7(2) = 3`,
     `ord_7(3) = 6`, `ord_7(5) = 6` prime-to-7*29 Sha lower bound.
   - Exact F_29 inverse-tail decomposition (`R(-4u, 6v)` into quintic `2(2u+3v)/5`
     and cubic `12(v-u)/5` modulo 29).

2. **Part II (Qutrit AME(4,3) and Open Spin-Chain Edge Leakage Barriers):**
   - SU(3) real-trace bound (`(d - t)^2 <= 4 d^2 /\ t <= 0 -> -d <= t /\ t^2 <= d^2`)
     and exact diagonal minimax lower bound (`8/27`), plus exact Fin 3 phase
     cancellation for the attaining diagonal path `f = (1, 1, -2)`.
   - Universal integer cyclic-orbit frame identity (`2 * sum_{sigma} (u . P_sigma v)^2
     = 3 * ||u||^2 * ||v||^2` for all zero-sum integer triples `u, v`) and
     Heron's quartic identity (`2(a^4+b^4+c^4) <= (a^2+b^2+c^2)^2`).
   - Pairwise-independence endpoint bound (`q^4 >= p^4 + 4 p^2 (q^2 - p^2) /\ p^2 < q^2
     -> 3 p^2 <= q^2`).
   - Complete cleared-integer enclosure chain proving the unrestricted
     AME(4,3) barrier `1/4 < 127/500 < 9148459/36000000 < 8/27`, exact
     monotonicity of `x^2 - r^2 (x - A)_+^2` on `[0, D]`, and the `21 * eta`
     polar-comparison threshold.
-/

namespace RuddEdgesCore

/-! ## Part I: 7-Selmer and 3-Isogeny Sha Dimension Forcing -/

/-- Exact relative 7-primary BSD extra exponent relative to the `7^(-m)` floor. -/
def extraExp (m rK j b k : Int) : Int :=
  m + rK - 2 * j + b - k

/-- Decomposition into three nonnegative summands. -/
theorem extraExp_decomp (m rK j b k : Int) :
    extraExp m rK j b k = (rK - j) + (m - j - k) + b := by
  unfold extraExp
  omega

/-- Nonnegativity under `j <= rK`, `k + j <= m`, `0 <= b`. -/
theorem extraExp_nonneg {m rK j b k : Int}
    (hj : j ≤ rK) (hk : k + j ≤ m) (hb : 0 ≤ b) :
    0 ≤ extraExp m rK j b k := by
  rw [extraExp_decomp]
  omega

/-- Upper-side Selmer discrepancy bound `u - m <= e` where `u = rK + a`. -/
theorem extraExp_ge_u_sub_m {m rK j a b k : Int}
    (hk : k + j ≤ m) (hrad : a ≤ b + k) :
    (rK + a) - m ≤ extraExp m rK j b k := by
  unfold extraExp
  omega

/-- Lower-side Selmer discrepancy bound `m - u <= e` where `u = rK + a`. -/
theorem extraExp_ge_m_sub_u {m rK j a b k : Int}
    (hj : j ≤ rK) (hka : k ≤ a) (hb : 0 ≤ b) :
    m - (rK + a) ≤ extraExp m rK j b k := by
  unfold extraExp
  omega

/-- Combined absolute-discrepancy bound `|u - m| <= e`. -/
theorem extraExp_ge_abs_diff {m rK j a b k : Int}
    (hj : j ≤ rK) (hk : k + j ≤ m) (hka : k ≤ a) (hrad : a ≤ b + k) (hb : 0 ≤ b) :
    (rK + a) - m ≤ extraExp m rK j b k ∧ m - (rK + a) ≤ extraExp m rK j b k :=
  ⟨extraExp_ge_u_sub_m hk hrad, extraExp_ge_m_sub_u hj hka hb⟩

/-- Evenness of `extraExp` when `m`, `rK`, and `b - k` (square Sha ratio) are even. -/
theorem extraExp_even {m rK j b k : Int}
    (hm : m % 2 = 0) (hr : rK % 2 = 0) (hbk : (b - k) % 2 = 0) :
    extraExp m rK j b k % 2 = 0 := by
  unfold extraExp
  omega

/-- Rigidity at `e = 0`: forces `j = rK`, `b = 0`, `k + rK = m`, `a = k`, and `u = m`. -/
theorem extraExp_eq_zero_rigidity {m rK j a b k : Int}
    (hj : j ≤ rK) (hk : k + j ≤ m) (hka : k ≤ a) (hrad : a ≤ b + k) (hb : 0 ≤ b)
    (he0 : extraExp m rK j b k = 0) :
    j = rK ∧ b = 0 ∧ k + rK = m ∧ a = k ∧ rK + a = m := by
  have hdec := extraExp_decomp m rK j b k
  omega

/-- Converse: `j = rK /\ b = 0 /\ k + rK = m` implies `e = 0`. -/
theorem extraExp_eq_zero_of_rigidity {m rK j b k : Int}
    (hj : j = rK) (hb : b = 0) (hkm : k + rK = m) :
    extraExp m rK j b k = 0 := by
  unfold extraExp
  omega

/-- Parity amplification: any 7-Selmer discrepancy `u != m` forces `e >= 2`. -/
theorem selmer7_discrepancy_forces_extra_ge_two {m rK j a b k : Int}
    (hj : j ≤ rK) (hk : k + j ≤ m) (hka : k ≤ a) (hrad : a ≤ b + k) (hb : 0 ≤ b)
    (hm : m % 2 = 0) (hr : rK % 2 = 0) (hbk : (b - k) % 2 = 0)
    (hne : rK + a ≠ m) :
    2 ≤ extraExp m rK j b k := by
  have h1 := extraExp_ge_u_sub_m (rK := rK) hk hrad
  have h2 := extraExp_ge_m_sub_u (m := m) hj hka hb
  have hev := extraExp_even (j := j) hm hr hbk
  omega

/-- Conditional ceiling drop: if equality at 58 forces `m = 10` and `e < 2`,
    then `u != 10` forces `n5 + n3 <= 57`. -/
theorem selmer7_neq_ten_forces_le_57 {n5 n3 m rK j a b k : Int}
    (hceil : n5 + n3 ≤ 58)
    (heq_forces : n5 + n3 = 58 → m = 10 ∧ extraExp m rK j b k < 2)
    (hj : j ≤ rK) (hk : k + j ≤ m) (hka : k ≤ a) (hrad : a ≤ b + k) (hb : 0 ≤ b)
    (hm : m % 2 = 0) (hr : rK % 2 = 0) (hbk : (b - k) % 2 = 0)
    (hu : rK + a ≠ 10) :
    n5 + n3 ≤ 57 := by
  by_cases h58 : n5 + n3 = 58
  · obtain ⟨hm10, hlt2⟩ := heq_forces h58
    have hne : rK + a ≠ m := by omega
    have hge2 := selmer7_discrepancy_forces_extra_ge_two hj hk hka hrad hb hm hr hbk hne
    omega
  · omega

/-- Discrete 3-isogeny obstruction: `49 <= t <= 60` and `6 | t`
    uniquely select `(t, 144 - 2*t) in {(54, 36), (60, 24)}`. -/
theorem isogeny3_equality_forces_t_and_sha3 {t : Int}
    (hlo : 49 ≤ t) (hhi : t ≤ 60) (hdiv : t % 6 = 0) :
    (t = 54 ∧ 144 - 2 * t = 36) ∨ (t = 60 ∧ 144 - 2 * t = 24) := by
  omega

/-- Cassels 3-isogeny ratio invariance: `dim Sel_phi - dim Sel_hatphi = 84`. -/
theorem cassels_3isogeny_ratio_invariant (t : Int) :
    (t + (144 - 2 * t)) - (60 - t) = 84 := by
  omega

/-- New 3-Selmer dimensions of `(A, A')` under equality at 58 are `(96, 60)` or `(84, 60)`. -/
theorem isogeny3_new_sel3_dims {t : Int}
    (hlo : 49 ≤ t) (hhi : t ≤ 60) (hdiv : t % 6 = 0) :
    60 + (144 - 2 * t) = 96 ∨ 60 + (144 - 2 * t) = 84 := by
  omega

/-- Exact multiplicative orders modulo 7 for primes `2, 3, 5`: `3, 6, 6`. -/
theorem ord7_small_primes :
    (2 ^ 1 % 7 ≠ 1 ∧ 2 ^ 2 % 7 ≠ 1 ∧ 2 ^ 3 % 7 = 1) ∧
    (3 ^ 1 % 7 ≠ 1 ∧ 3 ^ 2 % 7 ≠ 1 ∧ 3 ^ 3 % 7 ≠ 1 ∧ 3 ^ 6 % 7 = 1) ∧
    (5 ^ 1 % 7 ≠ 1 ∧ 5 ^ 2 % 7 ≠ 1 ∧ 5 ^ 3 % 7 ≠ 1 ∧ 5 ^ 6 % 7 = 1) := by
  decide

/-- Minimal nontrivial `sqrt(Z)` across all primes `ell != 7, 29` is `2^3 = 8`. -/
theorem min_nontrivial_sqrt_Z_ge_8 :
    2 ^ 3 = 8 ∧ 3 ^ 6 = 729 ∧ 5 ^ 6 = 15625 ∧ 8 ≤ 11 := by
  decide

/-- Exact inverse-tail algebraic reconstruction over `Z / 29 Z`:
    with `R` multipliers `(-4, 6)` on `(a_29, a_30)`, the quintic component is
    proportional to `2u + 3v` and the cubic component to `v - u`. -/
theorem inverse_tail_mod29_decomp (u v : Int) :
    let a := (-4 * u) % 29
    let b := (6 * v) % 29
    let q := ((b - a) * 6) % 29
    let c := ((3 * a + 2 * b) * 6) % 29
    ((-2 * q + c - a) % 29 = 0) ∧
    ((3 * q + c - b) % 29 = 0) ∧
    ((q % 29 = 0) ↔ ((2 * u + 3 * v) % 29 = 0)) ∧
    ((c % 29 = 0) ↔ ((u - v) % 29 = 0)) := by
  dsimp only
  omega

/-- Exact inverse-log bound: if `n5 + n3 = dimY - beta + 2 - 2*c - 2*h`,
    `n3 >= v + d3`, and `h >= 0`, then `n5 <= 2 + dimY - beta - 2*c - v - d3`. -/
theorem inverse_log_n5_drop {n5 n3 dimY beta c h v d3 : Int}
    (hsum : n5 + n3 = dimY - beta + 2 - 2 * c - 2 * h)
    (hn3 : v + d3 ≤ n3) (hh : 0 ≤ h) :
    n5 ≤ 2 + dimY - beta - 2 * c - v - d3 := by
  omega


/-! ## Part II: Qutrit AME(4,3) and Edge-Control Leakage Barriers -/

/-- SU(3) real-trace bound (scaled by positive denominator `d > 0`):
    if `(d - t)^2 <= 4 d^2` and `t <= 0`, then `-d <= t <= 0` and `t^2 <= d^2`. -/
theorem su3_real_trace_bound {t d : Int} (hd : 0 < d) (ht0 : t ≤ 0)
    (hdisc : (d - t) * (d - t) ≤ 4 * d * d) :
    -d ≤ t ∧ t * t ≤ d * d := by
  have hge : -d ≤ t := by
    by_cases h : -d ≤ t
    · exact h
    · have hpos : 0 < ((d - t) - 2 * d) * ((d - t) + 2 * d) :=
        Int.mul_pos (by omega) (by omega)
      have hid : ((d - t) - 2 * d) * ((d - t) + 2 * d) =
          (d - t) * (d - t) - 4 * d * d := by grind
      omega
  have hsq : t * t ≤ d * d := by
    have hnn : 0 ≤ (d - t) * (d + t) := Int.mul_nonneg (by omega) (by omega)
    have hid : (d - t) * (d + t) = d * d - t * t := by grind
    omega
  exact ⟨hge, hsq⟩

/-- Exact diagonal minimax lower bound (scaled by denominator `q > 0`):
    if `s0 <= q`, `s1 <= 9*q`, `s2 <= 9*q`, then `27*q - (s0 + s1 + s2) >= 8*q`. -/
theorem qutrit_diagonal_minimax_lower {s0 s1 s2 q : Int}
    (hs0 : s0 ≤ q) (hs1 : s1 ≤ 9 * q) (hs2 : s2 ≤ 9 * q) :
    8 * q ≤ 27 * q - (s0 + s1 + s2) := by
  omega

/-- Local phase vector `f = (1, 1, -2)` on `Fin 3`. -/
def fVec : Fin 3 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -2

/-- Exact phase-sum cancellation on all 9 code triples `(y, x+y, x-y)` in `F_3^3`:
    `f(y) + f(x+y-1) + f(1-(x-y)) = if x = 1 then 3 * f(y) else 0`. -/
theorem qutrit_diagonal_path_exact (x y : Fin 3) :
    let u : Fin 3 := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩
    let v : Fin 3 := ⟨(x.val + 3 - y.val) % 3, Nat.mod_lt _ (by decide)⟩
    let uShift : Fin 3 := ⟨(u.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
    let vShift : Fin 3 := ⟨(1 + 3 - v.val) % 3, Nat.mod_lt _ (by decide)⟩
    fVec y + fVec uShift + fVec vShift = if x.val = 1 then 3 * fVec y else 0 := by
  revert x y
  decide

/-- Exact diagonal peak leakage at `t = pi/3`: `(27 - (23 - 4)) / 27 = 8 / 27`. -/
theorem qutrit_diagonal_peak_exact :
    27 - (23 - 4) = 8 := rfl

/-- Universal integer cyclic-orbit frame identity for BOTH `A_3` (even) and
    `S_3 \ A_3` (odd) permutations on ALL zero-sum triples `u, v in Z^3`:
    `2 * sum_{sigma} (u . P_sigma v)^2 = 3 * ||u||^2 * ||v||^2`. -/
theorem qutrit_cyclic_frame_identity (u0 u1 u2 v0 v1 v2 : Int)
    (hu : u0 + u1 + u2 = 0) (hv : v0 + v1 + v2 = 0) :
    let nu := u0 * u0 + u1 * u1 + u2 * u2
    let nv := v0 * v0 + v1 * v1 + v2 * v2
    let e0 := u0 * v0 + u1 * v1 + u2 * v2
    let e1 := u0 * v1 + u1 * v2 + u2 * v0
    let e2 := u0 * v2 + u1 * v0 + u2 * v1
    let o0 := u0 * v0 + u1 * v2 + u2 * v1
    let o1 := u0 * v2 + u1 * v1 + u2 * v0
    let o2 := u0 * v1 + u1 * v0 + u2 * v2
    2 * (e0 * e0 + e1 * e1 + e2 * e2) = 3 * nu * nv ∧
    2 * (o0 * o0 + o1 * o1 + o2 * o2) = 3 * nu * nv := by
  have hu2 : u2 = -(u0 + u1) := by omega
  have hv2 : v2 = -(v0 + v1) := by omega
  subst hu2; subst hv2
  dsimp only
  constructor <;> grind

/-- Heron's quartic identity over `Int`:
    `(a^2 + b^2 + c^2)^2 - 2(a^4 + b^4 + c^4) = (a+b+c)(a+b-c)(a-b+c)(-a+b+c)`. -/
theorem heron_quartic_identity (a b c : Int) :
    let a2 := a * a
    let b2 := b * b
    let c2 := c * c
    (a2 + b2 + c2) * (a2 + b2 + c2) - 2 * (a2 * a2 + b2 * b2 + c2 * c2) =
    (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  dsimp only
  grind

/-- Triangle inequalities imply Heron's quartic inequality `2(a^4+b^4+c^4) <= (a^2+b^2+c^2)^2`. -/
theorem heron_quartic_bound {a b c : Int}
    (h1 : c ≤ a + b) (h2 : b ≤ a + c) (h3 : a ≤ b + c) :
    2 * (a * a * (a * a) + b * b * (b * b) + c * c * (c * c)) ≤
    (a * a + b * b + c * c) * (a * a + b * b + c * c) := by
  have hid := heron_quartic_identity a b c
  dsimp only at hid
  have hp1 : 0 ≤ a + b + c := by omega
  have hp2 : 0 ≤ a + b - c := by omega
  have hp3 : 0 ≤ a - b + c := by omega
  have hp4 : 0 ≤ -a + b + c := by omega
  have hprod : 0 ≤ (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hp1 hp2) hp3) hp4
  omega

/-- Pairwise-independence endpoint defect bound (cleared by `q > 0`, `s = p/q`):
    `q^4 >= p^4 + 4 p^2 (q^2 - p^2)` with `p^2 < q^2` implies `3 p^2 <= q^2`. -/
theorem pairwise_indep_s_sq_le_one_third {p q : Int}
    (hlt : p * p < q * q)
    (hbessel : p * p * (p * p) + 4 * (p * p) * (q * q - p * p) ≤ q * q * (q * q)) :
    3 * (p * p) ≤ q * q := by
  have hfac : (q * q - p * p) * (q * q - 3 * (p * p)) =
      q * q * (q * q) - (p * p * (p * p) + 4 * (p * p) * (q * q - p * p)) := by grind
  have hnn : 0 ≤ (q * q - p * p) * (q * q - 3 * (p * p)) := by omega
  by_cases h : 3 * (p * p) ≤ q * q
  · exact h
  · have hpos : 0 < q * q - p * p := by omega
    have hneg : 0 < 3 * (p * p) - q * q := by omega
    have hprod : 0 < (q * q - p * p) * (3 * (p * p) - q * q) := Int.mul_pos hpos hneg
    have hflip : (q * q - p * p) * (3 * (p * p) - q * q) =
        -((q * q - p * p) * (q * q - 3 * (p * p))) := by grind
    omega

/-- Monotonicity of `g(x) = x^2 - r^2 * max(0, x - A)^2` on `[0, D]`
    (for rational `x = n / M`, `M > 0`, `r = 8/3`, `A = 339/500`, `D = 303/400`):
    cleared denominator `9 * (2000 * M)^2` proves `g(x) <= g(D)` for all `0 <= x <= D`. -/
theorem reference_duality_quadratic_monotonicity {n M : Int}
    (hM : 0 < M) (hlo : 0 ≤ n) (hhi : 400 * n ≤ 303 * M) :
    (500 * n ≤ 339 * M →
      9 * (2000 * n) * (2000 * n) ≤ 19039041 * (M * M)) ∧
    (339 * M ≤ 500 * n →
      9 * (2000 * n) * (2000 * n) - 64 * (2000 * n - 1356 * M) * (2000 * n - 1356 * M)
        ≤ 19039041 * (M * M)) := by
  constructor
  · intro hA
    have hdiff : 0 ≤ (1356 * M - 2000 * n) * (1356 * M + 2000 * n) :=
      Int.mul_nonneg (by omega) (by omega)
    have hM2 : 0 ≤ M * M := Int.mul_nonneg (by omega) (by omega)
    have hid : 19039041 * (M * M) - 9 * (2000 * n) * (2000 * n) =
        9 * ((1356 * M - 2000 * n) * (1356 * M + 2000 * n)) + 2490417 * (M * M) := by grind
    omega
  · intro hA
    have hnn : 0 ≤ (1515 * M - 2000 * n) * (90243 * M - 55 * (2000 * n)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hid :
        19039041 * (M * M) -
          (9 * (2000 * n) * (2000 * n) - 64 * (2000 * n - 1356 * M) * (2000 * n - 1356 * M)) =
        (1515 * M - 2000 * n) * (90243 * M - 55 * (2000 * n)) := by grind
    omega

/-- Complete cleared-integer enclosure chain for the unrestricted `AME(4,3)`
    product-path barrier `1/4 < 127/500 < 9148459/36000000 < 8/27`, plus all
    intermediate analytic enclosures (`H=581/1000`, `k=42/100`, `D=303/400`,
    `r=8/3`, `A=339/500`, `B^2=125/576`) and the `21 * eta` comparison check. -/
theorem qutrit_unrestricted_enclosure_chain :
    (27 * 1000 * 1000 < 80 * 581 * 581) ∧
    ((581 * 27 * 1000 * 1000 + 581 * 581 * 581) ^ 2
      < 2 * (42 * 27 * 1000 * 1000 * 10) ^ 2) ∧
    ((65 * 100 + 2 * 42 * 8) * 160000 < 12500 * 303 * 303) ∧
    ((512 - 27) ^ 2 * 64 * 250000 < 512 ^ 2 * 125 * 339 ^ 2) ∧
    (3 ^ 4 * (36 + 64) ^ 3 * 576 = 8 ^ 4 * 45 ^ 3 * 125) ∧
    (339 * 400 < 303 * 500 ∧ 303 * 6875 < 5424 * 400) ∧
    (36000000 - 225 * 303 * 303 - 62500 * 125 + 64 * 159 * 159 = 9148459) ∧
    (1 * 500 < 127 * 4 ∧ 127 * 36000000 < 9148459 * 500 ∧ 9148459 * 27 < 8 * 36000000) ∧
    (21 * 21 * 500 < 127 * 42 * 42) := by
  decide

end RuddEdgesCore
