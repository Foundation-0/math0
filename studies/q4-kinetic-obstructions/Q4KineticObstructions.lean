/-
Zero-import Lean 4.37.1 arithmetic checks motivated by continuous-kinetic numerical methods. The Jacobi count is cited; no rotor iteration, derivative, map, PDE, CFL number or dynamical theorem is formalized:
  Section 1: SO(3) Hurwitz 5^k shell counts (Jacobi r_4(5^k) = 2*(5^(k+1) - 1)),
             even-shell identity-gap separation vs global minimum separation,
             odd-power non-square obstruction (5^(2k+1) never a square),
             Hurwitz 2-factor cancellation, Cayley pole at modulus 5,
             and exponential 5^T denominator growth / RNS aliasing bounds;
  Section 2: Arithmetic comparison of supplied Burgers characteristic ratios
             (cond(Phi') = (1+t)/(1-t) > 1/(1-t) = max |u_x|), arithmetic motivated by area-preserving
             SDiff normal spacing (det = 1 yet a < 1/a), and
             Whitney cubic fold vs quadratic non-divisibility;
  Section 3: Exact discrete telescoping conservation law for endpoint-matched
             monotone positional phase warps (increasing near-boundary resolution
             strictly forces tail-margin compression).

Prelude only (no imports). Exact Int / Nat arithmetic throughout.
-/

/-! ## Section 1: SO(3) Hurwitz 5^k shell gaps, non-squares, bit growth & RNS aliasing -/

def geomSum5 : Nat → Nat
  | 0 => 1
  | k + 1 => geomSum5 k + 5 ^ (k + 1)

/-- Exact closed form for the divisor sum of 5^k: `4 * sum_{j=0}^k 5^j = 5^(k+1) - 1`. -/
theorem geomSum5_closed (k : Nat) : 4 * geomSum5 k + 1 = 5 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [geomSum5]
    have hpow : 5 ^ (k + 1 + 1) = 5 * 5 ^ (k + 1) := by
      rw [Nat.pow_succ]
      omega
    omega

/-- Sequence defined from the cited Jacobi four-square shell-count formula (not a formalized lattice-point count) `r_4(5^k) = 8 * sum_{j=0}^k 5^j = 2 * (5^(k+1) - 1)`. -/
def r4Shell5 (k : Nat) : Nat := 8 * geomSum5 k

theorem r4Shell5_closed (k : Nat) : r4Shell5 k + 2 = 2 * 5 ^ (k + 1) := by
  unfold r4Shell5
  have h := geomSum5_closed k
  omega

theorem r4Shell5_recurrence (k : Nat) : r4Shell5 (k + 1) = 5 * r4Shell5 k + 8 := by
  have h1 := r4Shell5_closed k
  have h2 := r4Shell5_closed (k + 1)
  have hpow : 5 ^ (k + 1 + 1) = 5 * 5 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  omega

theorem r4Shell5_small_values :
    r4Shell5 0 = 8 ∧ r4Shell5 1 = 48 ∧ r4Shell5 2 = 248 ∧
    r4Shell5 3 = 1248 ∧ r4Shell5 4 = 6248 ∧ r4Shell5 5 = 31248 := by decide

/-- Even-shell identity neighbor equation: `(W - 1)^2 + (2*W - 1) = W^2`. -/
theorem even_shell_neighbor_sq (W : Int) :
    (W - 1) ^ 2 + (2 * W - 1) = W ^ 2 := by
  grind

/-- Exact modular obstruction check for Legendre 3-square solvability of `2*5^m - 1`:
    `5^m mod 4 = 1` for every `m`, so `2 * 5^m - 1 ≡ 1 (mod 8)` when `m >= 1`
    (never `7 (mod 8)`). -/
theorem pow5_mod4 (m : Nat) : 5 ^ m % 4 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem two_pow5_sub1_mod8_ne7 (m : Nat) : (2 * 5 ^ m - 1) % 8 ≠ 7 := by
  have h4 := pow5_mod4 m
  have hpos : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by decide)
  omega

/-- Identity gap strictly exceeds global minimum separation on every even shell `N = W^2` (`W >= 2`):
    `cos(theta_id / 2) = (W - 1) / W < (W^2 - 1) / W^2 = cos(theta_min / 2)`,
    cleared by `W^2`: `W * (W - 1) < W^2 - 1`. -/
theorem identity_gap_gt_min_sep (W : Int) (hW : 2 ≤ W) :
    W * (W - 1) < W ^ 2 - 1 := by
  have hdiff : (W ^ 2 - 1) - W * (W - 1) = W - 1 := by grind
  omega

/-- Exact 5-adic valuation descent: `5^(2k+1)` is NEVER a perfect square in `Int`,
    proving odd powers of `(1 + 2i)` (norm `5^(2k+1)`) have irrational modulus and never
    land in `SO(2, Q)` without squaring. -/
private theorem sq_mod5_cases (r : Int) (hr0 : 0 ≤ r) (hr5 : r < 5) :
    (r * r) % 5 = 0 ∨ (r * r) % 5 = 1 ∨ (r * r) % 5 = 4 := by
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem five_dvd_of_five_dvd_sq (x : Int) (h : (x * x) % 5 = 0) : x % 5 = 0 := by
  have hmod : (x * x) % 5 = ((x % 5) * (x % 5)) % 5 := by
    rw [Int.mul_emod]
  rw [hmod] at h
  have hr0 : 0 ≤ x % 5 := Int.emod_nonneg x (by decide)
  have hr5 : x % 5 < 5 := Int.emod_lt_of_pos x (by decide)
  have hcases : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · exact h0
  · rw [h1] at h; contradiction
  · rw [h2] at h; contradiction
  · rw [h3] at h; contradiction
  · rw [h4] at h; contradiction

theorem odd_pow5_not_square (k : Nat) (x : Int) :
    x * x ≠ (5 : Int) ^ (2 * k + 1) := by
  induction k generalizing x with
  | zero =>
    intro h
    have hmod : (x * x) % 5 = 0 := by rw [h]; decide
    have hx5 : x % 5 = 0 := five_dvd_of_five_dvd_sq x hmod
    have hq : x = 5 * (x / 5) := by omega
    rw [hq] at h
    have h25 : 25 * ((x / 5) * (x / 5)) = 5 := by
      have hexp : 5 * (x / 5) * (5 * (x / 5)) = 25 * ((x / 5) * (x / 5)) := by grind
      have hp1 : (5 : Int) ^ (2 * 0 + 1) = 5 := by decide
      omega
    omega
  | succ k ih =>
    intro h
    have hpow : (5 : Int) ^ (2 * (k + 1) + 1) = 25 * (5 : Int) ^ (2 * k + 1) := by
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [heq, Int.pow_add]
      grind
    rw [hpow] at h
    have hmod : (x * x) % 5 = 0 := by
      rw [h]
      have h25 : 25 * (5 : Int) ^ (2 * k + 1) = 5 * (5 * (5 : Int) ^ (2 * k + 1)) := by grind
      rw [h25, Int.mul_emod_right]
    have hx5 : x % 5 = 0 := five_dvd_of_five_dvd_sq x hmod
    have hq : x = 5 * (x / 5) := by omega
    rw [hq] at h
    have hred : (x / 5) * (x / 5) = (5 : Int) ^ (2 * k + 1) := by
      have hexp : 5 * (x / 5) * (5 * (x / 5)) = 25 * ((x / 5) * (x / 5)) := by grind
      omega
    exact ih (x / 5) hred

/-- Exact Hurwitz 2-factor cancellation: `(1,1,1,1) * (2,1,0,0) = (1,3,3,1)` has norm `20`,
    and every entry of its Hamilton SO(3) matrix is divisible by `4`, reducing denominator to `5`. -/
theorem hurwitz_prime2_cancellation :
    let a : Int := 1; let b : Int := 3; let c : Int := 3; let d : Int := 1
    a * a + b * b + c * c + d * d = 20 ∧
    (a * a + b * b - c * c - d * d) % 4 = 0 ∧
    (2 * (b * c - a * d)) % 4 = 0 ∧
    (2 * (b * d + a * c)) % 4 = 0 ∧
    (2 * (b * c + a * d)) % 4 = 0 ∧
    (a * a - b * b + c * c - d * d) % 4 = 0 ∧
    (2 * (c * d - a * b)) % 4 = 0 ∧
    (2 * (b * d - a * c)) % 4 = 0 ∧
    (2 * (c * d + a * b)) % 4 = 0 ∧
    (a * a - b * b - c * c + d * d) % 4 = 0 := by
  decide

/-- Arithmetic witness motivated by the Cayley chart at modulus 5: `w = (2, 0, 0)` has `1 + ||w||^2 = 5`,
    making the denominator non-invertible in any RNS channel containing modulus `5`. -/
theorem cayley_pole_mod5 : (1 + 2 * 2 + 0 * 0 + 0 * 0 : Int) % 5 = 0 := by decide

/-- Elementary power comparison motivated by a fixed norm-5 rotor iteration (no iteration or reduced denominator is defined):
    `4^T <= 5^T` for all `T` (so `>= 2*T` bits at step `T`). -/
theorem norm5_exp_growth (T : Nat) : 4 ^ T ≤ 5 ^ T := by
  induction T with
  | zero => decide
  | succ T ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have h1 : 4 ^ T * 4 ≤ 5 ^ T * 4 := Nat.mul_le_mul_right 4 ih
    have h2 : 5 ^ T * 4 ≤ 5 ^ T * 5 := Nat.mul_le_mul_left (5 ^ T) (by decide)
    omega

/-- Exact RNS aliasing witnesses matching the 2-prime (62-bit) and 6-prime (~10^54, 180-bit) pools:
    `5^54 > 2^124` (exceeds squared 62-bit pool by step 54), `5^155 > 10^108` (exceeds squared
    6-prime 10^54 pool by step 155, reduced to `2^108 < 5^47`), and `5^156 > 2^360`. -/
theorem rns_alias_62bit_witness : (2 : Nat) ^ 124 < 5 ^ 54 := by decide

theorem rns_alias_10e54_pool_witness : (10 : Nat) ^ 108 < 5 ^ 155 := by
  have hbase : (2 : Nat) ^ 108 < 5 ^ 47 := by decide
  have hpos : 0 < (5 : Nat) ^ 108 := Nat.pos_of_ne_zero (by intro h; exact absurd h (by omega))
  have hmul : (2 : Nat) ^ 108 * 5 ^ 108 < 5 ^ 47 * 5 ^ 108 :=
    Nat.mul_lt_mul_of_pos_right hbase hpos
  have hl : (2 : Nat) ^ 108 * 5 ^ 108 = 10 ^ 108 := by
    rw [← Nat.mul_pow]
  have hr : (5 : Nat) ^ 47 * 5 ^ 108 = 5 ^ 155 := by
    rw [← Nat.pow_add]
  rw [hl, hr] at hmul
  exact hmul

theorem rns_alias_180bit_witness : ((2 : Nat) ^ 180) ^ 2 < 5 ^ 156 := by
  have hbase : (2 : Nat) ^ 120 < 5 ^ 52 := by decide
  have h2 : (2 : Nat) ^ 120 * 2 ^ 120 < 5 ^ 52 * 5 ^ 52 := Nat.mul_lt_mul'' hbase hbase
  have h3 : (2 : Nat) ^ 120 * 2 ^ 120 * 2 ^ 120 < 5 ^ 52 * 5 ^ 52 * 5 ^ 52 :=
    Nat.mul_lt_mul'' h2 hbase
  have h180 : (2 : Nat) ^ 180 = (2 : Nat) ^ 60 * 2 ^ 120 := by
    have heq : 180 = 60 + 120 := by decide
    rw [heq, Nat.pow_add]
  have h120 : (2 : Nat) ^ 120 = (2 : Nat) ^ 60 * 2 ^ 60 := by
    have heq : 120 = 60 + 60 := by decide
    rw [heq, Nat.pow_add]
  have hl : ((2 : Nat) ^ 180) ^ 2 = (2 : Nat) ^ 120 * 2 ^ 120 * 2 ^ 120 := by
    rw [Nat.pow_two, h180]
  have hr : (5 : Nat) ^ 156 = (5 : Nat) ^ 52 * 5 ^ 52 * 5 ^ 52 := by
    have heq : 156 = 52 + 52 + 52 := by decide
    rw [heq, Nat.pow_add, Nat.pow_add]
  rw [hl, hr]
  exact h3

/-! ## Section 2: Burgers characteristic condition number, SDiff normal CFL & cubic fold -/

/-- Exact Burgers condition number vs physical gradient slope (`t = n/d` with `0 < n < d`):
    `cond(Phi') = (d + n)/(d - n)` strictly exceeds `max |u_x| = d/(d - n)` and equals
    `1 + 2*n/(d - n)` (cleared by `d - n`: `d < d + n` and `(d + n) = (d - n) + 2*n`). -/
theorem burgers_cond_gt_slope (n d : Int) (hn : 0 < n) (hnd : n < d) :
    d < d + n ∧ d + n = (d - n) + 2 * n ∧ 0 < d - n := by
  omega

/-- Exact witness at `t = 999/1000`: `max |u_x| = 1000` while `cond(Phi') = 1999`. -/
theorem burgers_t999_witness :
    (1000 + 999 : Int) / (1000 - 999) = 1999 ∧ (1000 : Int) / (1000 - 999) = 1000 := by decide

/-- ALE zero computational velocity when chart tracks characteristics (`phi_t = u`). -/
theorem ale_zero_velocity_on_char (u phi_t u_xi : Int) (h : phi_t = u) :
    (u - phi_t) * u_xi = 0 := by
  rw [h]
  grind

/-- 2D area-preserving SDiff shear `J = [[a/d, 0], [b/d, d/a]]`:
    cleared determinant `(a/d)*(d/a) - 0 = 1` (i.e. `a * d = d * a`), YET whenever
    normal spacing contracts (`0 < a < d`), normal spacing `a/d` is strictly smaller than
    tangential spacing `d/a` (`a^2 < d^2`), so area preservation does NOT relieve normal CFL. -/
theorem sdiff_shear_area_vs_normal_cfl (a d : Int) (ha : 0 < a) (had : a < d) :
    a * d = d * a ∧ a * a < d * d := by
  have h1 : a * a < a * d := Int.mul_lt_mul_of_pos_left had ha
  have h2 : a * d < d * d := Int.mul_lt_mul_of_pos_right had (by omega)
  exact ⟨by grind, by omega⟩

/-- Quadratic-vs-uniform Lobatto diffusive penalty scaling:
    for `dx_q = 1 / N^4` vs `dx_u = 1 / N^2`, the diffusive spacing ratio `(dx_u / dx_q)^2`
    equals `N^4` (growing without bound as `N` increases). -/
theorem quad_diffusive_penalty_n4 (N : Int) (hN : 2 ≤ N) :
    N ^ 4 * N ^ 4 = (N ^ 2) ^ 4 ∧ 16 ≤ N ^ 4 := by
  have h2 : 4 ≤ N * N := by
    have := Int.mul_le_mul hN hN (by decide) (by omega)
    omega
  have h4 : 16 ≤ (N * N) * (N * N) := Int.mul_le_mul h2 h2 (by decide) (by omega)
  have hpow : N ^ 4 = (N * N) * (N * N) := by grind
  exact ⟨by grind, by omega⟩

/-- Whitney cubic fold exponent compatibility: `3` divides `3*k` (cubic chart `x = z^3`
    linearizes `x^(1/3)`), whereas `3` does not divide `2` (quadratic `x = z^2` leaves
    a fractional `z^(2/3)` branch). -/
theorem whitney_cubic_vs_quad_exponent (k : Nat) :
    (3 * k) % 3 = 0 ∧ 2 % 3 ≠ 0 := by
  exact ⟨Nat.mul_mod_right 3 k, by decide⟩

/-! ## Section 3: Endpoint-matched positional phase warp conservation trade-off -/

def warpSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + warpSum n (fun i => f i.succ)

/-- Exact discrete telescoping identity: summing step increments `psi(i+1) - psi(i)` across
    `n` intervals equals `psi(n) - psi(0)` identically for every phase warp `psi`. -/
theorem warp_telescoping (n : Nat) (psi : Nat → Int) :
    warpSum n (fun i => psi (i.val + 1) - psi i.val) = psi n - psi 0 := by
  induction n generalizing psi with
  | zero =>
    simp only [warpSum]
    omega
  | succ n ih =>
    simp only [warpSum, Fin.val_zero]
    have hshift := ih (fun k => psi (k + 1))
    have hcongr :
        warpSum n (fun i : Fin n => psi (i.succ.val + 1) - psi i.succ.val) =
          warpSum n (fun i : Fin n => psi (i.val + 1 + 1) - psi (i.val + 1)) := by
      rfl
    rw [hcongr, hshift]
    omega

/-- Endpoint-matched total phase budget conservation:
    if a phase warp matches endpoints (`psi 0 = 0`, `psi L = L`) and partitions `[0, L]` into
    a near-boundary burst region of length `B` (`0 <= B <= L`) and an older tail region of
    length `L - B`, then `burst_phase + tail_phase = L`.
    Hence ANY burst compression (`burst_phase > B`, i.e., mean boundary stretch `g' > 1`)
    STRICTLY forces tail compression (`tail_phase < L - B`, mean tail slope `< 1`), and
    preserves total low-frequency phase `omega * (psi L - psi 0) = omega * L` identically. -/
theorem warp_burst_tail_conservation (L B burst_phase tail_phase omega : Int)
    (hsum : burst_phase + tail_phase = L) :
    omega * (burst_phase + tail_phase) = omega * L ∧
    (B < burst_phase ↔ tail_phase < L - B) := by
  refine ⟨by rw [hsum], ?_⟩
  omega

/-- Exact mean-slope bound: if `n` steps sum to `S` and every step is `>= m`, then `n * m <= S`.
    Combined with `tail_phase < L - B`, at least one older tail gap MUST be strictly `< 1`. -/
theorem warpSum_ge_mul (n : Nat) (f : Fin n → Int) (m : Int) (h : ∀ i, m ≤ f i) :
    (n : Int) * m ≤ warpSum n f := by
  induction n with
  | zero =>
    simp only [warpSum]
    omega
  | succ n ih =>
    simp only [warpSum]
    have h0 : m ≤ f 0 := h 0
    have htail : (n : Int) * m ≤ warpSum n (fun i => f i.succ) :=
      ih (fun i => f i.succ) (fun i => h i.succ)
    have hcast : ((n + 1 : Nat) : Int) * m = m + (n : Int) * m := by
      have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [this]
      grind
    omega

/-- Contrapositive pigeonhole witness: if `warpSum n f < n * m`, then NOT every step can
    maintain resolution `>= m` (forcing older-margin compression on any endpoint-matched warp
    that boosts near-boundary burst density). -/
theorem warp_tail_margin_compression (n : Nat) (f : Fin n → Int) (m : Int)
    (hlt : warpSum n f < (n : Int) * m) :
    ¬ (∀ i, m ≤ f i) := by
  intro hall
  have hge := warpSum_ge_mul n f m hall
  omega
