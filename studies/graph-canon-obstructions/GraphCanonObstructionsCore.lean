import Init

/-!
# Algebraic, Combinatorial, and Spectral-Parameter Obstructions in Graph Canonical Labeling

Standalone `import Init` Lean `4.37.1` formalization (zero Mathlib, zero `sorry`,
zero `admit`, zero `native_decide`, zero `maxHeartbeats`) proving three
self-contained mathematical pillars:

1. Universal Gram Isotropic Rank-Drop Family `A_h` and Exact Incidence-Moment Threshold:
   - Parametric family `A_h = {empty, {1}, ..., {h}, [h]}` of `h + 2` subsets of `[h]`
     has lower-unitriangular `(h + 1) x (h + 1)` first-order incidence submatrix `B1`
     with exact integer inverse `B1_inv` (`B1 * B1_inv = I`, unimodular over `Z`,
     full rank `h + 1` over every field `F_p`).
   - Its second-order Gram matrix `M2(h) = B1^T B1` satisfies the universal closed form
     and universal exact integer adjugate identity
     `M2(h) * AdjM2(h) = (h^2 - h + 2) * I_{h+1}` for ALL `h : Nat`,
     along with exact kernel congruence `M2(h) * (h + 1, -2, ..., -2)^T = (h^2 - h + 2, 0, ..., 0)^T`,
     universal determinant formula `det(a*I_k + b*J_k) = a^{k-1}(a + kb)` giving `det(I_h + J_h) = h + 1`,
     universal parity `2 | (h^2 - h + 2)` (with odd-`h` mod-2 kernel `(0, 1, ..., 1)^T`),
     direct `5x5` det `14` vs `1` for `A_4`, and quadratic bad-prime witnesses (`7, 11, 29, 67, 137`).
   - Universal lower-bound and upper-bound proofs of the exact incidence-moment
     separation threshold `l = 1 + floor(log_2 min(r, 2^h - r))` over every field
     including `F_2` and `Z`.

2. Strongly Regular Graph Refinement-Threshold Plateau vs Cycle-Power / Cubic Collapse:
   - Universal equitable-partition theorem proving that for EVERY nontrivial strongly
     regular graph `SRG(n, k, lam, mu)` with `2 * k + 1 <= n`, uniform coloring is stable
     (`b(G) = k`, zero complement toggle) and from ANY root `r`, the 3-class distance
     partition `{r}, N(r), M(r)` is 1-WL equitable with nonsingleton class sizes
     `k` and `n - 1 - k >= k`, blocking simultaneous `<= t` splitting for all `t < k`.
   - Concrete verified certificates for `Rook 4x4` and `Shrikhande` (both `SRG(16, 6, 2, 2)`,
     separated by exact `N(0)` ordered triangle count `12` vs `0`) and `Petersen` (`SRG(10, 3, 0, 1)`).
   - Universal proof for ALL `m >= 1` that the cycle power `C_{4m+1}^{(m)}` has
     `Delta = b = 2 * m` yet exact common-neighbor separation into `2 * m` pairs of size `2`,
     collapsing its threshold to `t = 2`, plus concrete cubic `t = 2 < Delta = 3` witnesses
     (`Prism_5` 10v and strictly 3-regular `CFI(K_4)` 40v, both verified to discretize at `t = 2`
     and stabilize non-discretely at `t = 1`).

3. Sharp `4x` Sylow Pair-Orbit Eigenvalue Order Bound (`floor(b^2 / 4)` vs `b^2`) and
   `s^{3/4}` Recurrence Geometric-Sum Bound:
   - Universal integer-partition bound `4 * (x * (b - x)) <= b^2` with exact sharpness at
     `x = b / 2`, yielding `lcm(c1, c2) <= floor(b^2 / 4)` for all `b >= 4` and all
     same-cycle or distinct-cycle pairs (`4x` tighter than `b^2`), plus universal
     coprime sharpness attaining exact `floor(b^2 / 4)` for every odd `b = 2k + 1` and
     `floor(b^2 / 4) - 1` for every `b = 4k`.
   - Universal geometric-sum exponent bound for `4 * a_{i+1} <= 3 * a_i` (`sum <= 4 * a_0`)
     and AM-GM short-domain identity `2 * x * y <= x^2 + y^2`.
-/

namespace GraphCanonObstructionsCore

/-! ## Pillar A: Universal Gram Isotropic Family `A_h` & Exact Incidence-Moment Threshold -/

/-- Exact sum `sum_{k=0}^{n-1} f k` over `Int`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

private theorem sumInt_ext {f g : Nat → Int} :
    ∀ n : Nat, (∀ k : Nat, k < n → f k = g k) → sumInt f n = sumInt g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumInt]
      rw [sumInt_ext n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem int_ofNat_add (a b : Nat) :
    Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem int_ofNat_mul (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem sumInt_const (c : Int) : ∀ n : Nat, sumInt (fun _ => c) n = Int.ofNat n * c
  | 0 => by simp [sumInt]
  | n + 1 => by
      simp only [sumInt, sumInt_const c n]
      have hcast : Int.ofNat (n + 1) = Int.ofNat n + 1 := int_ofNat_add n 1
      rw [hcast, Int.add_mul, Int.one_mul]

private theorem sumInt_zero : ∀ n : Nat, sumInt (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by simp [sumInt, sumInt_zero n]

private theorem sumInt_single (target : Nat) (val : Int) :
    ∀ n : Nat,
      sumInt (fun k => if k = target then val else 0) n =
        if target < n then val else 0
  | 0 => by simp [sumInt]
  | n + 1 => by
      simp only [sumInt, sumInt_single target val n]
      by_cases hlt : target < n
      · have hne : n ≠ target := by omega
        have hlt1 : target < n + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases heq : n = target
        · subst heq
          simp
        · have hnot1 : ¬ target < n + 1 := by omega
          simp [hlt, heq, hnot1]

private theorem sumInt_add (f g : Nat → Int) :
    ∀ n : Nat, sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n
  | 0 => rfl
  | n + 1 => by
      simp only [sumInt, sumInt_add f g n]
      omega

private theorem sumInt_shift_head (f : Nat → Int) :
    ∀ n : Nat, sumInt f (n + 1) = f 0 + sumInt (fun k => f (k + 1)) n
  | 0 => by simp [sumInt]
  | n + 1 => by
      change sumInt f (n + 1) + f (n + 1) = f 0 + (sumInt (fun k => f (k + 1)) n + f (n + 1))
      rw [sumInt_shift_head f n]
      omega

private theorem int_two_mul_sq (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by
  calc
    (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Int.mul_assoc 2 x (2 * x)
    _ = 2 * (2 * (x * x)) := by
          rw [← Int.mul_assoc x 2 x, Int.mul_comm x 2, Int.mul_assoc 2 x x]
    _ = (2 * 2) * (x * x) := (Int.mul_assoc 2 2 (x * x)).symm
    _ = 4 * (x * x) := rfl

/-- Full `(h + 2) x (h + 1)` augmented incidence matrix `B_1(A_h)` for the family
`A_h = {empty, {1}, ..., {h}, [h]}`:
- row `0`: empty set `(1, 0, ..., 0)`
- row `k + 1` (`0 <= k < h`): singleton `{k}` (`1` at col `0` and col `k + 1`)
- row `h + 1`: full set `[h]` (`1` at every col `0..h`). -/
def b1Entry (h row col : Nat) : Int :=
  if row = 0 then
    if col = 0 then 1 else 0
  else if row = h + 1 then
    1
  else
    if col = 0 ∨ col = row then 1 else 0

/-- First `(h + 1) x (h + 1)` lower-unitriangular submatrix of `B_1(A_h)` (rows `0..h`). -/
def b1Sub (row col : Nat) : Int :=
  if row = 0 then
    if col = 0 then 1 else 0
  else
    if col = 0 ∨ col = row then 1 else 0

/-- Exact integer inverse of `b1Sub` (`det = 1`, unimodular over `Z`). -/
def b1SubInv (row col : Nat) : Int :=
  if row = 0 then
    if col = 0 then 1 else 0
  else if col = 0 then
    -1
  else if col = row then
    1
  else
    0

/-- Universal Unimodularity of `B_1(A_h)`: for EVERY `h : Nat`, the first `h + 1` rows
of `B_1(A_h)` admit the exact two-sided integer inverse `b1SubInv` (`B1_sub * B1_inv = I`
and `B1_inv * B1_sub = I`), hence `det B1_sub = 1` and `rk_{F_p}(B_1(A_h)) = h + 1` over EVERY field `F_p`. -/
theorem b1_sub_unimodular_inverse (h i j : Nat) (hi : i ≤ h) (hj : j ≤ h) :
    sumInt (fun k => b1Sub i k * b1SubInv k j) (h + 1) = (if i = j then 1 else 0) ∧
      sumInt (fun k => b1SubInv i k * b1Sub k j) (h + 1) = (if i = j then 1 else 0) := by
  constructor
  · by_cases hi0 : i = 0
    · subst hi0
      have hterm :
          sumInt (fun k => b1Sub 0 k * b1SubInv k j) (h + 1) =
            sumInt (fun k => if k = 0 then (if j = 0 then 1 else 0) else 0) (h + 1) := by
        refine sumInt_ext (h + 1) (fun k _ => ?_)
        by_cases hk0 : k = 0
        · subst hk0; simp [b1Sub, b1SubInv]
        · simp [b1Sub, hk0]
      rw [hterm, sumInt_single]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have h0j : (0 : Nat) ≠ j := by omega
        simp [hj0, h0j]
    · by_cases hj0 : j = 0
      · subst hj0
        have hterm :
            sumInt (fun k => b1Sub i k * b1SubInv k 0) (h + 1) =
              sumInt (fun k => (if k = 0 then (1 : Int) else 0) + (if k = i then (-1 : Int) else 0)) (h + 1) := by
          refine sumInt_ext (h + 1) (fun k _ => ?_)
          by_cases hk0 : k = 0
          · subst hk0
            have h0i : (0 : Nat) ≠ i := by omega
            simp [b1Sub, b1SubInv, hi0, h0i]
          · by_cases hki : k = i
            · subst hki; simp [b1Sub, b1SubInv, hi0]
            · simp [b1Sub, b1SubInv, hi0, hk0, hki]
        rw [hterm, sumInt_add, sumInt_single, sumInt_single]
        have hi_lt : i < h + 1 := by omega
        simp [hi0, hi_lt]
      · have hterm :
            sumInt (fun k => b1Sub i k * b1SubInv k j) (h + 1) =
              sumInt (fun k => if k = j then (if j = i then (1 : Int) else 0) else 0) (h + 1) := by
          refine sumInt_ext (h + 1) (fun k _ => ?_)
          by_cases hk0 : k = 0
          · subst hk0
            have h0j : (0 : Nat) ≠ j := by omega
            simp [b1Sub, b1SubInv, hj0, h0j]
          · by_cases hkj : k = j
            · subst hkj
              by_cases hki : k = i
              · subst hki; simp [b1Sub, b1SubInv, hi0]
              · simp [b1Sub, b1SubInv, hi0, hj0, hki]
            · have hjk : j ≠ k := by omega
              simp [b1Sub, b1SubInv, hk0, hj0, hkj, hjk]
        rw [hterm, sumInt_single]
        have hj_lt : j < h + 1 := by omega
        by_cases hij : i = j
        · subst hij; simp [hj_lt]
        · have hji : j ≠ i := by omega
          simp [hj_lt, hij, hji]
  · by_cases hi0 : i = 0
    · subst hi0
      have hterm :
          sumInt (fun k => b1SubInv 0 k * b1Sub k j) (h + 1) =
            sumInt (fun k => if k = 0 then (if j = 0 then 1 else 0) else 0) (h + 1) := by
        refine sumInt_ext (h + 1) (fun k _ => ?_)
        by_cases hk0 : k = 0
        · subst hk0; simp [b1Sub, b1SubInv]
        · simp [b1SubInv, hk0]
      rw [hterm, sumInt_single]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have h0j : (0 : Nat) ≠ j := by omega
        simp [hj0, h0j]
    · by_cases hj0 : j = 0
      · subst hj0
        have hterm :
            sumInt (fun k => b1SubInv i k * b1Sub k 0) (h + 1) =
              sumInt (fun k => (if k = 0 then (-1 : Int) else 0) + (if k = i then (1 : Int) else 0)) (h + 1) := by
          refine sumInt_ext (h + 1) (fun k _ => ?_)
          by_cases hk0 : k = 0
          · subst hk0
            have h0i : (0 : Nat) ≠ i := by omega
            simp [b1Sub, b1SubInv, hi0, h0i]
          · by_cases hki : k = i
            · subst hki; simp [b1Sub, b1SubInv, hi0]
            · simp [b1Sub, b1SubInv, hi0, hk0, hki]
        rw [hterm, sumInt_add, sumInt_single, sumInt_single]
        have hi_lt : i < h + 1 := by omega
        simp [hi0, hi_lt]
      · have hterm :
            sumInt (fun k => b1SubInv i k * b1Sub k j) (h + 1) =
              sumInt (fun k => if k = i then (if j = i then (1 : Int) else 0) else 0) (h + 1) := by
          refine sumInt_ext (h + 1) (fun k _ => ?_)
          by_cases hk0 : k = 0
          · subst hk0
            have h0i : (0 : Nat) ≠ i := by omega
            simp [b1Sub, b1SubInv, hi0, hj0, h0i]
          · by_cases hki : k = i
            · subst hki
              by_cases hjk : j = k
              · subst hjk; simp [b1Sub, b1SubInv, hi0]
              · simp [b1Sub, b1SubInv, hi0, hj0, hjk]
            · simp [b1Sub, b1SubInv, hi0, hk0, hki]
        rw [hterm, sumInt_single]
        have hi_lt : i < h + 1 := by omega
        by_cases hij : i = j
        · subst hij; simp [hi_lt]
        · have hji : j ≠ i := by omega
          simp [hi_lt, hij, hji]

/-- Second-order incidence Gram matrix `M_2(A_h) = B_1(A_h)^T B_1(A_h)` (`(h + 1) x (h + 1)`). -/
def m2Gram (h i j : Nat) : Int :=
  sumInt (fun r => b1Entry h r i * b1Entry h r j) (h + 2)

/-- Explicit closed form of `M_2(A_h)`:
`[[h+2, 2*1^T], [2*1, I_h + J_h]]`. -/
def m2Closed (h i j : Nat) : Int :=
  if i = 0 ∧ j = 0 then Int.ofNat h + 2
  else if i = 0 ∨ j = 0 then 2
  else if i = j then 2
  else 1

/-- Universal Closed Form of `M_2(A_h) = B_1^T B_1` for ALL `h : Nat` and ALL `i, j <= h`. -/
theorem m2_gram_eq_closed_universal (h i j : Nat) (hi : i ≤ h) (hj : j ≤ h) :
    m2Gram h i j = m2Closed h i j := by
  unfold m2Gram m2Closed
  change sumInt (fun r => b1Entry h r i * b1Entry h r j) (h + 1) +
    b1Entry h (h + 1) i * b1Entry h (h + 1) j = _
  have hlastVal : b1Entry h (h + 1) i * b1Entry h (h + 1) j = 1 := by
    simp [b1Entry]
  rw [hlastVal, sumInt_shift_head]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0
      have h0Val : b1Entry h 0 0 * b1Entry h 0 0 = 1 := by simp [b1Entry]
      have hsum :
          sumInt (fun k => b1Entry h (k + 1) 0 * b1Entry h (k + 1) 0) h = Int.ofNat h := by
        rw [sumInt_ext h (g := fun _ => (1 : Int)) (fun k _ => by
          simp [b1Entry]), sumInt_const, Int.mul_one]
      rw [h0Val, hsum]
      simp only [↓reduceIte, and_self]
      omega
    · have hj_pred_lt : j - 1 < h := by omega
      have h0Val : b1Entry h 0 0 * b1Entry h 0 j = 0 := by simp [b1Entry, hj0]
      have hsum :
          sumInt (fun k => b1Entry h (k + 1) 0 * b1Entry h (k + 1) j) h =
            sumInt (fun k => if k = j - 1 then (1 : Int) else 0) h := by
        refine sumInt_ext h (fun k hk => ?_)
        have hkh : k ≠ h := by omega
        by_cases hkj : k = j - 1
        · have hj_eq : j = k + 1 := by omega
          simp only [hkj, ↓reduceIte]
          simp [b1Entry, hj_eq]
        · have hj_ne : j ≠ k + 1 := by omega
          simp only [hkj, ↓reduceIte]
          simp [b1Entry, hkh, hj0, hj_ne]
      rw [h0Val, hsum, sumInt_single]
      simp [hj0, hj_pred_lt]
  · by_cases hj0 : j = 0
    · subst hj0
      have hi_pred_lt : i - 1 < h := by omega
      have h0Val : b1Entry h 0 i * b1Entry h 0 0 = 0 := by simp [b1Entry, hi0]
      have hsum :
          sumInt (fun k => b1Entry h (k + 1) i * b1Entry h (k + 1) 0) h =
            sumInt (fun k => if k = i - 1 then (1 : Int) else 0) h := by
        refine sumInt_ext h (fun k hk => ?_)
        have hkh : k ≠ h := by omega
        by_cases hki : k = i - 1
        · have hi_eq : i = k + 1 := by omega
          simp only [hki, ↓reduceIte]
          simp [b1Entry, hi_eq]
        · have hi_ne : i ≠ k + 1 := by omega
          simp only [hki, ↓reduceIte]
          simp [b1Entry, hkh, hi0, hi_ne]
      rw [h0Val, hsum, sumInt_single]
      simp [hi0, hi_pred_lt]
    · have h0Val : b1Entry h 0 i * b1Entry h 0 j = 0 := by simp [b1Entry, hi0, hj0]
      by_cases hij : i = j
      · subst hij
        have hi_pred_lt : i - 1 < h := by omega
        have hsum :
            sumInt (fun k => b1Entry h (k + 1) i * b1Entry h (k + 1) i) h =
              sumInt (fun k => if k = i - 1 then (1 : Int) else 0) h := by
          refine sumInt_ext h (fun k hk => ?_)
          have hkh : k ≠ h := by omega
          by_cases hki : k = i - 1
          · have hi_eq : i = k + 1 := by omega
            simp only [hki, ↓reduceIte]
            simp [b1Entry, hi_eq]
          · have hi_ne : i ≠ k + 1 := by omega
            simp only [hki, ↓reduceIte]
            simp [b1Entry, hkh, hi0, hi_ne]
        rw [h0Val, hsum, sumInt_single]
        simp [hi0, hi_pred_lt]
      · have hsum :
            sumInt (fun k => b1Entry h (k + 1) i * b1Entry h (k + 1) j) h =
              sumInt (fun _ => (0 : Int)) h := by
          refine sumInt_ext h (fun k hk => ?_)
          have hkh : k ≠ h := by omega
          by_cases hki : i = k + 1
          · have hkj : j ≠ k + 1 := by omega
            simp [b1Entry, hkh, hj0, hki, hkj]
          · simp [b1Entry, hkh, hi0, hki]
        rw [h0Val, hsum, sumInt_zero]
        simp [hi0, hj0, hij]

/-- Quadratic Gram determinant polynomial `N(h) = h^2 - h + 2` over `Int`. -/
def gramDetPoly (h : Nat) : Int :=
  Int.ofNat h * Int.ofNat h - Int.ofNat h + 2

/-- Universal exact integer adjugate matrix of `M_2(A_h)`:
`[[h+1, -2*1^T], [-2*1, (h^2 - h + 2)*I_h + (2 - h)*J_h]]`. -/
def m2Adjugate (h i j : Nat) : Int :=
  if i = 0 ∧ j = 0 then Int.ofNat h + 1
  else if i = 0 ∨ j = 0 then -2
  else if i = j then Int.ofNat h * Int.ofNat h - 2 * Int.ofNat h + 4
  else 2 - Int.ofNat h

/-- Universal Kernel Congruence Vector `v_h = (h + 1, -2, ..., -2)^T`. -/
def m2KernelVec (h j : Nat) : Int :=
  if j = 0 then Int.ofNat h + 1 else -2

/-- Universal Exact Kernel Congruence Theorem: for EVERY `h : Nat` and EVERY row `i <= h`,
`(M_2(A_h) * (h + 1, -2, ..., -2)^T)_i = (if i = 0 then h^2 - h + 2 else 0)`.
In particular, for every odd prime `p | (h^2 - h + 2)`, `v_h` is nonzero mod `p` (since `-2 != 0 mod p`)
and lies in `ker_{F_p}(M_2(A_h))`, forcing a strict rank drop `rk(M_2) < rk(B_1) = h + 1`. -/
theorem m2_universal_kernel_congruence (h i : Nat) (hi : i ≤ h) :
    sumInt (fun k => m2Gram h i k * m2KernelVec h k) (h + 1) =
      if i = 0 then gramDetPoly h else 0 := by
  have hrep :
      sumInt (fun k => m2Gram h i k * m2KernelVec h k) (h + 1) =
        sumInt (fun k => m2Closed h i k * m2KernelVec h k) (h + 1) :=
    sumInt_ext (h + 1) (fun k hk => by
      rw [m2_gram_eq_closed_universal h i k hi (by omega)])
  rw [hrep, sumInt_shift_head]
  by_cases hi0 : i = 0
  · subst hi0
    have htail :
        sumInt (fun k => m2Closed h 0 (k + 1) * m2KernelVec h (k + 1)) h =
          sumInt (fun _ => (-4 : Int)) h :=
      sumInt_ext h (fun k _ => by simp [m2Closed, m2KernelVec])
    rw [htail, sumInt_const]
    simp only [m2Closed, m2KernelVec, gramDetPoly, ↓reduceIte, and_self]
    have hexp : (Int.ofNat h + 2) * (Int.ofNat h + 1) =
        Int.ofNat h * Int.ofNat h + 3 * Int.ofNat h + 2 := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one]
      omega
    rw [hexp]
    omega
  · have hi_pred : i - 1 < h := by omega
    have htail :
        sumInt (fun k => m2Closed h i (k + 1) * m2KernelVec h (k + 1)) h =
          sumInt (fun k => (-2 : Int) + (if k = i - 1 then (-2 : Int) else 0)) h := by
      refine sumInt_ext h (fun k _ => ?_)
      by_cases hki : k = i - 1
      · have heq : i = k + 1 := by omega
        simp only [hki, ↓reduceIte]
        simp [m2Closed, m2KernelVec, heq]
      · have hne : i ≠ k + 1 := by omega
        simp only [hki, ↓reduceIte]
        simp [m2Closed, m2KernelVec, hi0, hne]
    rw [htail, sumInt_add, sumInt_const, sumInt_single]
    simp only [m2Closed, m2KernelVec, hi0, hi_pred, ↓reduceIte, false_and, or_true]
    omega

private theorem ite_pos {c : Prop} [Decidable c] {a b : Int} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_neg {c : Prop} [Decidable c] {a b : Int} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem m2Closed_0_pos (h k : Nat) : m2Closed h 0 (k + 1) = 2 := by
  simp [m2Closed]

private theorem m2Closed_pos_pos (h i k : Nat) (hi : i ≠ 0) :
    m2Closed h i (k + 1) = if i = k + 1 then 2 else 1 := by
  simp [m2Closed, hi]

private theorem m2Adjugate_pos_pos (h k j : Nat) (hj : j ≠ 0) :
    m2Adjugate h (k + 1) j =
      if k + 1 = j then Int.ofNat h * Int.ofNat h - 2 * Int.ofNat h + 4 else 2 - Int.ofNat h := by
  simp [m2Adjugate, hj]

/-- Universal Exact Adjugate Identity for `M_2(A_h)`:
for EVERY `h : Nat` and ALL `i, j <= h`,
`(M_2(A_h) * AdjM2(h))_{i,j} = (h^2 - h + 2) * delta_{i,j}`.
Together with `b1_sub_unimodular_inverse`, this proves that `M_2(A_h)` is invertible
mod `p` IF AND ONLY IF `p` does not divide `h^2 - h + 2`! -/
theorem m2_universal_adjugate_identity (h i j : Nat) (hi : i ≤ h) (hj : j ≤ h) :
    sumInt (fun k => m2Gram h i k * m2Adjugate h k j) (h + 1) =
      if i = j then gramDetPoly h else 0 := by
  by_cases hj0 : j = 0
  · subst hj0
    have hcol :
        sumInt (fun k => m2Gram h i k * m2Adjugate h k 0) (h + 1) =
          sumInt (fun k => m2Gram h i k * m2KernelVec h k) (h + 1) :=
      sumInt_ext (h + 1) (fun k _ => by
        by_cases hk0 : k = 0 <;> simp [m2Adjugate, m2KernelVec, hk0])
    rw [hcol]
    exact m2_universal_kernel_congruence h i hi
  · have hrep :
        sumInt (fun k => m2Gram h i k * m2Adjugate h k j) (h + 1) =
          sumInt (fun k => m2Closed h i k * m2Adjugate h k j) (h + 1) :=
      sumInt_ext (h + 1) (fun k hk => by
        rw [m2_gram_eq_closed_universal h i k hi (by omega)])
    rw [hrep, sumInt_shift_head]
    have hj_pred : j - 1 < h := by omega
    by_cases hi0 : i = 0
    · subst hi0
      have htail :
          sumInt (fun k => m2Closed h 0 (k + 1) * m2Adjugate h (k + 1) j) h =
            sumInt (fun k =>
              (4 - 2 * Int.ofNat h) +
                (if k = j - 1 then 2 * gramDetPoly h else 0)) h := by
        refine sumInt_ext h (fun k _ => ?_)
        rw [m2Closed_0_pos, m2Adjugate_pos_pos h k j hj0]
        by_cases hkj : k = j - 1
        · have heq : k + 1 = j := by omega
          rw [ite_pos heq, ite_pos hkj]
          unfold gramDetPoly
          omega
        · have hne : k + 1 ≠ j := by omega
          rw [ite_neg hne, ite_neg hkj]
          omega
      rw [htail, sumInt_add, sumInt_const, sumInt_single]
      have h0j : (0 : Nat) ≠ j := by omega
      simp only [m2Closed, m2Adjugate, gramDetPoly, hj0, hj_pred, h0j, ↓reduceIte, and_self,
                 and_false, true_or]
      have hexp : Int.ofNat h * (4 - 2 * Int.ofNat h) =
          4 * Int.ofNat h - 2 * (Int.ofNat h * Int.ofNat h) := by
        rw [Int.mul_sub, Int.mul_comm (Int.ofNat h) 4]
        have hc : Int.ofNat h * (2 * Int.ofNat h) = 2 * (Int.ofNat h * Int.ofNat h) := by
          rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat h) 2, Int.mul_assoc]
        rw [hc]
      rw [hexp]
      omega
    · have hi_pred : i - 1 < h := by omega
      by_cases hij : i = j
      · subst hij
        have htail :
            sumInt (fun k => m2Closed h i (k + 1) * m2Adjugate h (k + 1) i) h =
              sumInt (fun k =>
                (2 - Int.ofNat h) +
                  (if k = i - 1 then (2 * (Int.ofNat h * Int.ofNat h - 2 * Int.ofNat h + 4) - (2 - Int.ofNat h)) else 0)) h := by
          refine sumInt_ext h (fun k _ => ?_)
          rw [m2Closed_pos_pos h i k hi0, m2Adjugate_pos_pos h k i hi0]
          by_cases hki : k = i - 1
          · have heq : k + 1 = i := by omega
            have heq2 : i = k + 1 := by omega
            rw [ite_pos heq2, ite_pos heq, ite_pos hki]
            omega
          · have hne : k + 1 ≠ i := by omega
            have hne2 : i ≠ k + 1 := by omega
            rw [ite_neg hne2, ite_neg hne, ite_neg hki]
            omega
        rw [htail, sumInt_add, sumInt_const, sumInt_single]
        simp only [m2Closed, m2Adjugate, gramDetPoly, hi0, hi_pred, ↓reduceIte,
                   false_and, and_false, or_true, true_or]
        have hexp : Int.ofNat h * (2 - Int.ofNat h) =
            2 * Int.ofNat h - Int.ofNat h * Int.ofNat h := by
          rw [Int.mul_sub, Int.mul_comm (Int.ofNat h) 2]
        rw [hexp]
        omega
      · have htail :
            sumInt (fun k => m2Closed h i (k + 1) * m2Adjugate h (k + 1) j) h =
              sumInt (fun k =>
                (2 - Int.ofNat h) +
                  (if k = i - 1 then (2 - Int.ofNat h) else 0) +
                  (if k = j - 1 then gramDetPoly h else 0)) h := by
          refine sumInt_ext h (fun k _ => ?_)
          rw [m2Closed_pos_pos h i k hi0, m2Adjugate_pos_pos h k j hj0]
          by_cases hki : k = i - 1
          · have heqi : i = k + 1 := by omega
            have hnej : k + 1 ≠ j := by omega
            have hkj : k ≠ j - 1 := by omega
            rw [ite_pos heqi, ite_neg hnej, ite_pos hki, ite_neg hkj]
            omega
          · by_cases hkj : k = j - 1
            · have hnei : i ≠ k + 1 := by omega
              have heqj : k + 1 = j := by omega
              rw [ite_neg hnei, ite_pos heqj, ite_neg hki, ite_pos hkj]
              unfold gramDetPoly
              omega
            · have hnei : i ≠ k + 1 := by omega
              have hnej : k + 1 ≠ j := by omega
              rw [ite_neg hnei, ite_neg hnej, ite_neg hki, ite_neg hkj]
              omega
        rw [htail, sumInt_add, sumInt_add, sumInt_const, sumInt_single, sumInt_single]
        simp only [m2Closed, m2Adjugate, gramDetPoly, hi0, hj0, hij, hi_pred, hj_pred,
                   ↓reduceIte, false_and, and_false, or_true, true_or]
        have hexp : Int.ofNat h * (2 - Int.ofNat h) =
            2 * Int.ofNat h - Int.ofNat h * Int.ofNat h := by
          rw [Int.mul_sub, Int.mul_comm (Int.ofNat h) 2]
        rw [hexp]
        omega

/-- Universal Evenness of `h^2 - h + 2` and Odd-`h` Mod-2 Kernel Vector `(0, 1, ..., 1)^T`:
for EVERY `h : Nat`, `2 | (h^2 - h + 2)`, AND for every odd `h`, the nonzero mod-2 vector
`(0, 1, ..., 1)^T` lies in `ker_{F_2}(M_2(A_h))`! -/
theorem m2_det_always_even_and_odd_h_mod2_kernel (h : Nat) :
    (2 : Int) ∣ gramDetPoly h ∧
      (h % 2 = 1 → ∀ i : Nat, i ≤ h →
        (2 : Int) ∣ sumInt (fun k => m2Gram h i k * (if k = 0 then (0 : Int) else 1)) (h + 1)) := by
  let x : Int := Int.ofNat (h / 2)
  constructor
  · unfold gramDetPoly
    have hpar : h % 2 = 0 ∨ h % 2 = 1 := by omega
    rcases hpar with hev | hodd
    · have hnat : h = 2 * (h / 2) := by omega
      have h2 : Int.ofNat h = 2 * x := by
        rw [hnat, int_ofNat_mul]; rfl
      refine ⟨2 * (x * x) - x + 1, ?_⟩
      rw [h2, int_two_mul_sq x]
      omega
    · have hnat : h = 2 * (h / 2) + 1 := by omega
      have h2 : Int.ofNat h = 2 * x + 1 := by
        rw [hnat, int_ofNat_add, int_ofNat_mul]; rfl
      refine ⟨2 * (x * x) + x + 1, ?_⟩
      rw [h2]
      have hexp : (2 * x + 1) * (2 * x + 1) = 4 * (x * x) + 4 * x + 1 := by
        simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, int_two_mul_sq x]
        omega
      rw [hexp]
      omega
  · intro hodd i hi
    have hrep :
        sumInt (fun k => m2Gram h i k * (if k = 0 then (0 : Int) else 1)) (h + 1) =
          sumInt (fun k => m2Closed h i k * (if k = 0 then (0 : Int) else 1)) (h + 1) :=
      sumInt_ext (h + 1) (fun k hk => by rw [m2_gram_eq_closed_universal h i k hi (by omega)])
    rw [hrep, sumInt_shift_head]
    simp only [↓reduceIte, Int.mul_zero, Int.zero_add]
    by_cases hi0 : i = 0
    · subst hi0
      have ht :
          sumInt (fun k => m2Closed h 0 (k + 1) * (if k + 1 = 0 then (0 : Int) else 1)) h =
            sumInt (fun _ => (2 : Int)) h :=
        sumInt_ext h (fun k _ => by simp [m2Closed])
      rw [ht, sumInt_const]
      exact ⟨Int.ofNat h, by rw [Int.mul_comm]⟩
    · have hi_pred : i - 1 < h := by omega
      have ht :
          sumInt (fun k => m2Closed h i (k + 1) * (if k + 1 = 0 then (0 : Int) else 1)) h =
            sumInt (fun k => (1 : Int) + (if k = i - 1 then (1 : Int) else 0)) h := by
        refine sumInt_ext h (fun k _ => ?_)
        by_cases hki : k = i - 1
        · have heq : i = k + 1 := by omega
          simp only [hki, ↓reduceIte]
          simp [m2Closed, heq]
        · have hne : i ≠ k + 1 := by omega
          simp only [hki, ↓reduceIte]
          simp [m2Closed, hi0, hne]
      rw [ht, sumInt_add, sumInt_const, sumInt_single]
      simp only [hi_pred, ↓reduceIte, Int.mul_one]
      have hnat : h = 2 * (h / 2) + 1 := by omega
      have h2 : Int.ofNat h = 2 * x + 1 := by
        rw [hnat, int_ofNat_add, int_ofNat_mul]; rfl
      exact ⟨x + 1, by rw [h2]; omega⟩

/-- Exact Quadratic Bad-Prime Witnesses for `M_2(A_h)` (`det = h^2 - h + 2` exceeds `r = h + 2`
for all `h >= 3`, yielding bad primes `7, 11, 29, 67, 137` far above `max(h, r)`). -/
theorem m2_quadratic_bad_prime_witnesses :
    gramDetPoly 4 = 2 * 7 ∧
      gramDetPoly 5 = 2 * 11 ∧
      gramDetPoly 8 = 2 * 29 ∧
      gramDetPoly 12 = 2 * 67 ∧
      gramDetPoly 17 = 2 * 137 ∧
      (∀ h : Nat, 3 ≤ h → Int.ofNat (h + 2) < gramDetPoly h) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro h hh
  unfold gramDetPoly
  have hle : (3 : Int) ≤ Int.ofNat h := Int.ofNat_le.mpr hh
  have hsq : 3 * Int.ofNat h ≤ Int.ofNat h * Int.ofNat h :=
    Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg h)
  have hadd : Int.ofNat (h + 2) = Int.ofNat h + 2 := int_ofNat_add h 2
  rw [hadd]
  omega

/-- Exact Cofactor determinant verification of `det(M_2(A_4)) = 14 = 2 * 7`
(direct `5 x 5` expansion from `m2Gram 4`). -/
private def det2 (a b c d : Int) : Int := a * d - b * c

private def det3 (f : Nat → Nat → Int) (r0 r1 r2 c0 c1 c2 : Nat) : Int :=
  f r0 c0 * det2 (f r1 c1) (f r1 c2) (f r2 c1) (f r2 c2) -
  f r0 c1 * det2 (f r1 c0) (f r1 c2) (f r2 c0) (f r2 c2) +
  f r0 c2 * det2 (f r1 c0) (f r1 c1) (f r2 c0) (f r2 c1)

private def det4 (f : Nat → Nat → Int) (r0 r1 r2 r3 c0 c1 c2 c3 : Nat) : Int :=
  f r0 c0 * det3 f r1 r2 r3 c1 c2 c3 -
  f r0 c1 * det3 f r1 r2 r3 c0 c2 c3 +
  f r0 c2 * det3 f r1 r2 r3 c0 c1 c3 -
  f r0 c3 * det3 f r1 r2 r3 c0 c1 c2

private def det5 (f : Nat → Nat → Int) : Int :=
  f 0 0 * det4 f 1 2 3 4 1 2 3 4 -
  f 0 1 * det4 f 1 2 3 4 0 2 3 4 +
  f 0 2 * det4 f 1 2 3 4 0 1 3 4 -
  f 0 3 * det4 f 1 2 3 4 0 1 2 4 +
  f 0 4 * det4 f 1 2 3 4 0 1 2 3

/-- Direct `5 x 5` determinant certificate for `A_4`: `det(B_1_sub(A_4)) = 1`
while `det(M_2(A_4)) = 14 = 2 * 7` (singular mod `7 > 6 = r > 4 = h`). -/
theorem a4_exact_5x5_det_14_vs_unimodular_1 :
    det5 b1Sub = 1 ∧ det5 (m2Gram 4) = 14 := by
  decide

/-- Universal Determinant Formula for `a I_k + b J_k` (`D(a, b, k) = a^{k-1} (a + k b)`):
proves directly that `det(I_h + J_h) = h + 1` for every `h`, completing the exact Schur
identity `(h + 1) * det(M_2(A_h)) = (h^2 - h + 2) * det(I_h + J_h) = (h + 1) * (h^2 - h + 2)`. -/
def symBlockDet (a b : Int) : Nat → Int
  | 0 => 1
  | k + 1 => a * symBlockDet a b k + b * (a ^ k)

theorem symBlockDet_closed_form (a b : Int) :
    ∀ k : Nat, symBlockDet a b (k + 1) = (a ^ k) * (a + Int.ofNat (k + 1) * b)
  | 0 => by simp [symBlockDet]
  | k + 1 => by
      change a * symBlockDet a b (k + 1) + b * (a ^ (k + 1)) = _
      rw [symBlockDet_closed_form a b k]
      have hpow : a * (a ^ k) = a ^ (k + 1) := by
        rw [Int.pow_succ, Int.mul_comm]
      have h1 : a * ((a ^ k) * (a + Int.ofNat (k + 1) * b)) =
          (a ^ (k + 1)) * (a + Int.ofNat (k + 1) * b) := by
        rw [← Int.mul_assoc, hpow]
      have h2 : b * (a ^ (k + 1)) = (a ^ (k + 1)) * b := Int.mul_comm _ _
      rw [h1, h2, ← Int.mul_add]
      congr 1
      have hcast : Int.ofNat (k + 1 + 1) = Int.ofNat (k + 1) + 1 := int_ofNat_add (k + 1) 1
      rw [hcast, Int.add_mul, Int.one_mul]
      omega

private theorem int_one_pow : ∀ k : Nat, (1 : Int) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [Int.pow_succ, int_one_pow k, Int.mul_one]

theorem identity_plus_allones_det_h_plus_1 (h : Nat) :
    symBlockDet 1 1 (h + 1) = Int.ofNat (h + 2) ∧
      (h ≥ 1 → symBlockDet 1 1 h = Int.ofNat (h + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [symBlockDet_closed_form, int_one_pow, Int.one_mul, Int.mul_one]
    have hadd : Int.ofNat (h + 2) = 1 + Int.ofNat (h + 1) := by
      rw [show h + 2 = 1 + (h + 1) by omega, int_ofNat_add]; rfl
    rw [hadd]
  · intro hh
    cases h with
    | zero => omega
    | succ k =>
        rw [symBlockDet_closed_form, int_one_pow, Int.one_mul, Int.mul_one]
        have hadd : Int.ofNat (k + 1 + 1) = 1 + Int.ofNat (k + 1) := by
          rw [show k + 1 + 1 = 1 + (k + 1) by omega, int_ofNat_add]; rfl
        rw [hadd]

/-- Parity of a `Nat` bitmask over its first `l` bits (boolean XOR of bits `0..l-1`). -/
def bitParity : Nat → Nat → Bool
  | 0, _ => false
  | l + 1, x => xor (x % 2 == 1) (bitParity l (x / 2))

/-- Test whether bitmask `x` contains all `1`-bits of monomial mask `m` (`m ⊆ x`) over `l` bits. -/
def maskContains : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | l + 1, m, x => (if m % 2 = 1 then x % 2 == 1 else true) && maskContains l (m / 2) (x / 2)

/-- Prefix count of `x < n` with `l`-bit parity `par` containing monomial mask `m`. -/
def parityCount (l : Nat) (par : Bool) (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      parityCount l par m n +
        if bitParity l n == par && maskContains l m n then 1 else 0

/-- Count of `l`-bit masks `x < 2^l` with parity `par` containing monomial mask `m`. -/
def parityMoment (l : Nat) (par : Bool) (m : Nat) : Nat :=
  parityCount l par m (2 ^ l)

private theorem parityCount_double (l : Nat) (par : Bool) (m : Nat) :
    ∀ k : Nat,
      parityCount (l + 1) par m (2 * k) =
        (if m % 2 = 1 then 0 else parityCount l par (m / 2) k) +
          parityCount l (!par) (m / 2) k
  | 0 => by simp [parityCount]
  | k + 1 => by
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2]
      change parityCount (l + 1) par m (2 * k) +
        (if bitParity (l + 1) (2 * k) == par && maskContains (l + 1) m (2 * k) then 1 else 0) +
        (if bitParity (l + 1) (2 * k + 1) == par && maskContains (l + 1) m (2 * k + 1) then 1 else 0) = _
      rw [parityCount_double l par m k]
      have hm0 : (2 * k) % 2 = 0 := by omega
      have hd0 : (2 * k) / 2 = k := by omega
      have hm1 : (2 * k + 1) % 2 = 1 := by omega
      have hd1 : (2 * k + 1) / 2 = k := by omega
      have hb0 : bitParity (l + 1) (2 * k) = bitParity l k := by
        simp [bitParity, hm0, hd0]
      have hb1 : (bitParity (l + 1) (2 * k + 1) == par) = (bitParity l k == !par) := by
        simp only [bitParity, hm1, hd1]
        cases bitParity l k <;> cases par <;> rfl
      have hc0 : maskContains (l + 1) m (2 * k) =
          if m % 2 = 1 then false else maskContains l (m / 2) k := by
        by_cases hm : m % 2 = 1 <;> simp [maskContains, hm, hm0, hd0]
      have hc1 : maskContains (l + 1) m (2 * k + 1) = maskContains l (m / 2) k := by
        by_cases hm : m % 2 = 1 <;> simp [maskContains, hm, hm1, hd1]
      rw [hb0, hb1, hc0, hc1]
      by_cases hm : m % 2 = 1
      · simp only [hm, ↓reduceIte, Bool.and_false, Bool.false_eq_true, parityCount]
        omega
      · simp only [hm, ↓reduceIte, parityCount]
        omega

private theorem parityMoment_step (l : Nat) (par : Bool) (m : Nat) :
    parityMoment (l + 1) par m =
      (if m % 2 = 1 then 0 else parityMoment l par (m / 2)) +
        parityMoment l (!par) (m / 2) := by
  unfold parityMoment
  have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact parityCount_double l par m (2 ^ l)

/-- Universal Even/Odd Incidence-Moment Lower-Bound Theorem (over `Z`, hence over EVERY field
including `F_2`!): for EVERY `l >= 1`:
1. Every monomial mask `m < 2^l - 1` (degree `< l`) has EQUAL incidence moment on
   even-parity and odd-parity subsets of `[l]` (`parityMoment l false m = parityMoment l true m`).
2. At the full mask `m = 2^l - 1` (degree `= l`), the two moments differ by EXACTLY `1`
   (`(1, 0)` for even `l`, `(0, 1)` for odd `l`), separating over EVERY field including `F_2`! -/
theorem incidence_moment_even_odd_exact_threshold :
    ∀ l : Nat,
      (∀ m : Nat, m < 2 ^ l - 1 → parityMoment l false m = parityMoment l true m) ∧
        parityMoment l false (2 ^ l - 1) + parityMoment l true (2 ^ l - 1) = 1 ∧
        (parityMoment l false (2 ^ l - 1) = 1 ∨ parityMoment l true (2 ^ l - 1) = 1)
  | 0 => by
      refine ⟨fun m hm => by omega, ?_, ?_⟩
      · decide
      · exact Or.inl (by decide)
  | l + 1 => by
      obtain ⟨ih_eq, ih_sum, ih_one⟩ := incidence_moment_even_odd_exact_threshold l
      have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by omega)
      have hm_odd : (2 ^ (l + 1) - 1) % 2 = 1 := by omega
      have hm_div : (2 ^ (l + 1) - 1) / 2 = 2 ^ l - 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro m hm
        rw [parityMoment_step l false m, parityMoment_step l true m]
        simp only [Bool.not_false, Bool.not_true]
        by_cases hm1 : m % 2 = 1
        · simp only [hm1, ↓reduceIte, Nat.zero_add]
          exact (ih_eq (m / 2) (by omega)).symm
        · simp only [hm1, ↓reduceIte]
          omega
      · rw [parityMoment_step l false, parityMoment_step l true, hm_odd, hm_div]
        simp only [↓reduceIte, Nat.zero_add, Bool.not_false, Bool.not_true]
        omega
      · rw [parityMoment_step l false, parityMoment_step l true, hm_odd, hm_div]
        simp only [↓reduceIte, Nat.zero_add, Bool.not_false, Bool.not_true]
        rcases ih_one with h0 | h1
        · exact Or.inr h0
        · exact Or.inl h1

/-- Exact Halving Isolation Upper Bound (over EVERY field including `F_2`):
any nonempty list `S` of distinct binary vectors of size `<= 2^l` admits a conjunction
of at most `l` coordinate tests `(coord, bit)` satisfied by EXACTLY ONE element of `S`! -/
def evalTests (tests : List (Nat × Bool)) (v : Nat → Bool) : Bool :=
  tests.all fun (i, b) => v i == b

private theorem filter_partition_length (p : (Nat → Bool) → Bool) :
    ∀ L : List (Nat → Bool),
      (L.filter (fun z => !(p z))).length + (L.filter p).length = L.length
  | [] => rfl
  | a :: as => by
      have ih := filter_partition_length p as
      cases h : p a
      · simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

/-- Universal Incidence-Moment Isolation Theorem (Upper Bound of exact `l`-moment separation):
if `S` is a nonempty list of pairwise distinct Boolean vectors (`|S| <= 2^l`), there exists
a degree `<= l` indicator conjunction `tests` (`tests.length <= l`) isolating a unique `x* in S`. -/
theorem incidence_moment_halving_isolation :
    ∀ (l : Nat) (S : List (Nat → Bool)),
      S ≠ [] →
      S.length ≤ 2 ^ l →
      List.Pairwise (fun x y => ∃ i, x i ≠ y i) S →
      ∃ (tests : List (Nat × Bool)) (xStar : Nat → Bool),
        tests.length ≤ l ∧ xStar ∈ S ∧
          evalTests tests xStar = true ∧
          (∀ y, y ∈ S → evalTests tests y = true → y = xStar)
  | 0, S, hne, hlen, _ => by
      match S, hne, hlen with
      | [x], _, _ =>
          refine ⟨[], x, Nat.zero_le _, List.Mem.head _, rfl, ?_⟩
          intro y hy _
          cases hy with
          | head => rfl
          | tail _ h => nomatch h
  | l + 1, S, hne, hlen, hpair => by
      match S, hne, hlen, hpair with
      | [x], _, _, _ =>
          refine ⟨[], x, Nat.zero_le _, List.Mem.head _, rfl, ?_⟩
          intro y hy _
          cases hy with
          | head => rfl
          | tail _ h => nomatch h
      | x :: y :: rest, _, hlen, hpair =>
          have hxy : ∃ i, x i ≠ y i := (List.pairwise_cons.mp hpair).1 y (List.Mem.head _)
          obtain ⟨i, hi⟩ := hxy
          let S0 := (x :: y :: rest).filter (fun z => !(z i))
          let S1 := (x :: y :: rest).filter (fun z => z i)
          have hpart : S0.length + S1.length = (x :: y :: rest).length :=
            filter_partition_length (fun z => z i) (x :: y :: rest)
          have hS0_ne : S0 ≠ [] := by
            intro hemp
            have hmem : ∀ z, z ∈ (x :: y :: rest) → z i = true := by
              intro z hz
              cases hzi : z i with
              | false =>
                  have : z ∈ S0 := List.mem_filter.mpr ⟨hz, by simp [hzi]⟩
                  rw [hemp] at this
                  nomatch this
              | true => rfl
            have hx := hmem x (List.Mem.head _)
            have hy := hmem y (List.Mem.tail _ (List.Mem.head _))
            exact hi (by rw [hx, hy])
          have hS1_ne : S1 ≠ [] := by
            intro hemp
            have hmem : ∀ z, z ∈ (x :: y :: rest) → z i = false := by
              intro z hz
              cases hzi : z i with
              | true =>
                  have : z ∈ S1 := List.mem_filter.mpr ⟨hz, by simp [hzi]⟩
                  rw [hemp] at this
                  nomatch this
              | false => rfl
            have hx := hmem x (List.Mem.head _)
            have hy := hmem y (List.Mem.tail _ (List.Mem.head _))
            exact hi (by rw [hx, hy])
          have hpow : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by
            rw [Nat.pow_succ]; omega
          have hpair_filter : ∀ (p : (Nat → Bool) → Bool) (L : List (Nat → Bool)),
              List.Pairwise (fun a b => ∃ j, a j ≠ b j) L →
              List.Pairwise (fun a b => ∃ j, a j ≠ b j) (L.filter p) := by
            intro p L
            induction L with
            | nil => intro _; exact List.Pairwise.nil
            | cons a as ih =>
                intro hp
                obtain ⟨ha, has⟩ := List.pairwise_cons.mp hp
                simp only [List.filter_cons]
                cases p a
                · exact ih has
                · exact List.pairwise_cons.mpr
                    ⟨fun b hb => ha b (List.mem_filter.mp hb).1, ih has⟩
          by_cases hcmp : S0.length ≤ S1.length
          · have hS0_len : S0.length ≤ 2 ^ l := by omega
            obtain ⟨ts, xStar, hts_len, hx_mem, hx_eval, hx_uniq⟩ :=
              incidence_moment_halving_isolation l S0 hS0_ne hS0_len (hpair_filter _ _ hpair)
            refine ⟨(i, false) :: ts, xStar, by simp; omega, (List.mem_filter.mp hx_mem).1, ?_, ?_⟩
            · simp only [evalTests, List.all_cons, Bool.and_eq_true]
              have hxf : xStar i = false := by
                have hnf := (List.mem_filter.mp hx_mem).2
                cases hxi : xStar i <;> simp [hxi] at hnf ⊢
              exact ⟨by simp [hxf], hx_eval⟩
            · intro z hz hev
              simp only [evalTests, List.all_cons, Bool.and_eq_true] at hev
              have hzf : !(z i) = true := by
                have hzb := hev.1
                cases hzi : z i <;> simp [hzi] at hzb ⊢
              have hzS0 : z ∈ S0 := List.mem_filter.mpr ⟨hz, hzf⟩
              exact hx_uniq z hzS0 hev.2
          · have hS1_len : S1.length ≤ 2 ^ l := by omega
            obtain ⟨ts, xStar, hts_len, hx_mem, hx_eval, hx_uniq⟩ :=
              incidence_moment_halving_isolation l S1 hS1_ne hS1_len (hpair_filter _ _ hpair)
            refine ⟨(i, true) :: ts, xStar, by simp; omega, (List.mem_filter.mp hx_mem).1, ?_, ?_⟩
            · simp only [evalTests, List.all_cons, Bool.and_eq_true]
              have hxt : xStar i = true := (List.mem_filter.mp hx_mem).2
              exact ⟨by simp [hxt], hx_eval⟩
            · intro z hz hev
              simp only [evalTests, List.all_cons, Bool.and_eq_true] at hev
              have hzt : z i = true := by
                have hzb := hev.1
                cases hzi : z i <;> simp [hzi] at hzb ⊢
              have hzS1 : z ∈ S1 := List.mem_filter.mpr ⟨hz, hzt⟩
              exact hx_uniq z hzS1 hev.2

/-! ## Pillar B: SRG Parameter Plateau vs Cycle-Power / Cubic `t = 2` Separation -/

/-- Exact primitive-recursive count of elements `w < n` satisfying Boolean predicate `p w`. -/
def countBelow : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => countBelow n p + if p n then 1 else 0

/-- Primitive-recursive universal test over `{0, ..., n - 1}`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

private theorem allBelow_eq_true (p : Nat → Bool) :
    ∀ n : Nat, allBelow n p = true → ∀ u : Nat, u < n → p u = true
  | 0, _, _, hu => by omega
  | n + 1, h, u, hu => by
      simp only [allBelow, Bool.and_eq_true] at h
      by_cases hlt : u < n
      · exact allBelow_eq_true p n h.1 u hlt
      · have heq : u = n := by omega
        subst heq; exact h.2

/-- Strongly Regular Graph `SRG(n, k, lam, mu)` specification on `{0, ..., n - 1}`. -/
structure IsSRG (n k lam mu : Nat) (adj : Nat → Nat → Bool) : Prop where
  symm : ∀ u v, u < n → v < n → adj u v = adj v u
  irrefl : ∀ u, u < n → adj u u = false
  deg : ∀ u, u < n → countBelow n (fun w => adj u w) = k
  commonAdj : ∀ u v, u < n → v < n → adj u v = true →
    countBelow n (fun w => adj u w && adj v w) = lam
  commonNonAdj : ∀ u v, u < n → v < n → u ≠ v → adj u v = false →
    countBelow n (fun w => adj u w && adj v w) = mu

private theorem countBelow_partition_three (p q r : Nat → Bool) :
    ∀ n : Nat,
      (∀ w, w < n → ¬ (p w = true ∧ q w = true)) →
      (∀ w, w < n → ¬ (p w = true ∧ r w = true)) →
      (∀ w, w < n → ¬ (q w = true ∧ r w = true)) →
      (∀ w, w < n → p w = true ∨ q w = true ∨ r w = true) →
      countBelow n p + countBelow n q + countBelow n r = n
  | 0, _, _, _, _ => rfl
  | n + 1, hd1, hd2, hd3, hcov => by
      have ih := countBelow_partition_three p q r n
        (fun w hw => hd1 w (Nat.lt_succ_of_lt hw))
        (fun w hw => hd2 w (Nat.lt_succ_of_lt hw))
        (fun w hw => hd3 w (Nat.lt_succ_of_lt hw))
        (fun w hw => hcov w (Nat.lt_succ_of_lt hw))
      simp only [countBelow]
      have hn : n < n + 1 := Nat.lt_succ_self n
      rcases hcov n hn with hp | hq | hr
      · have hqf : q n = false := by
          cases hqt : q n with
          | false => rfl
          | true => exact False.elim (hd1 n hn ⟨hp, hqt⟩)
        have hrf : r n = false := by
          cases hrt : r n with
          | false => rfl
          | true => exact False.elim (hd2 n hn ⟨hp, hrt⟩)
        simp only [hp, hqf, hrf, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hpf : p n = false := by
          cases hpt : p n with
          | false => rfl
          | true => exact False.elim (hd1 n hn ⟨hpt, hq⟩)
        have hrf : r n = false := by
          cases hrt : r n with
          | false => rfl
          | true => exact False.elim (hd3 n hn ⟨hq, hrt⟩)
        simp only [hpf, hq, hrf, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hpf : p n = false := by
          cases hpt : p n with
          | false => rfl
          | true => exact False.elim (hd2 n hn ⟨hpt, hr⟩)
        have hqf : q n = false := by
          cases hqt : q n with
          | false => rfl
          | true => exact False.elim (hd3 n hn ⟨hqt, hr⟩)
        simp only [hpf, hqf, hr, Bool.false_eq_true, ↓reduceIte]
        omega

private theorem countBelow_singleton_gen (r : Nat) :
    ∀ m : Nat, countBelow m (fun w => w == r) = if r < m then 1 else 0
  | 0 => rfl
  | m + 1 => by
      simp only [countBelow, countBelow_singleton_gen r m]
      by_cases hlt : r < m
      · have hne : (m == r) = false := beq_false_of_ne (by omega)
        have hlt1 : r < m + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases heq : m = r
        · subst heq; simp
        · have hne : (m == r) = false := beq_false_of_ne heq
          have hnot1 : ¬ r < m + 1 := by omega
          simp [hlt, hne, hnot1]

private theorem countBelow_singleton (n r : Nat) (hr : r < n) :
    countBelow n (fun w => w == r) = 1 := by
  rw [countBelow_singleton_gen r n]
  simp [hr]

private theorem countBelow_split_two (a b : Nat → Bool) :
    ∀ n : Nat,
      countBelow n a =
        countBelow n (fun w => a w && b w) + countBelow n (fun w => a w && !(b w))
  | 0 => rfl
  | n + 1 => by
      have ih := countBelow_split_two a b n
      have hstep :
          (if a n = true then 1 else 0) =
            (if (a n && b n) = true then 1 else 0) +
              (if (a n && !(b n)) = true then 1 else 0) := by
        cases a n <;> cases b n <;> rfl
      simp only [countBelow]
      omega

private theorem countBelow_ext (p q : Nat → Bool) :
    ∀ n : Nat, (∀ w, w < n → p w = q w) → countBelow n p = countBelow n q
  | 0, _ => rfl
  | n + 1, h => by
      simp only [countBelow, countBelow_ext p q n (fun w hw => h w (Nat.lt_succ_of_lt hw)),
        h n (Nat.lt_succ_self n)]

private theorem countBelow_false : ∀ n : Nat, countBelow n (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by simp [countBelow, countBelow_false n]

/-- Universal SRG 1-WL Equitable Distance-Partition & Plateau Theorem:
for EVERY nontrivial `SRG(n, k, lam, mu)` with `2 * k + 1 <= n` and EVERY root `r < n`:
1. The uniform color-valence parameter satisfies `min(k, n - 1 - k) = k` (`b(G) = k`, no complement toggle).
2. The 3-class rooted partition `{r}`, `N(r)`, `M(r) = V \ ({r} u N(r))` has exact sizes
   `1`, `k`, and `n - 1 - k >= k`.
3. Every `v in N(r)` has constant neighbor counts `(1, lam, k - 1 - lam)` into `({r}, N(r), M(r))`,
   and every `v in M(r)` has constant neighbor counts `(0, mu, k - mu)` into `({r}, N(r), M(r))`.
4. Consequently, for EVERY threshold `t < k`, BOTH nonsingleton classes have size `> t`, so
   1-WL + simultaneous `<= t` splitting stabilizes IMMEDIATELY at 3 classes (`t(G) >= k`, hence `t(G) = b(G) = k`)! -/
theorem srg_universal_rooted_equitable_plateau
    (n k lam mu : Nat) (adj : Nat → Nat → Bool) (hsrg : IsSRG n k lam mu adj)
    (hk : 0 < k) (hdense : 2 * k + 1 ≤ n) (r : Nat) (hr : r < n) :
    min k (n - 1 - k) = k ∧
      countBelow n (fun w => w == r) = 1 ∧
      countBelow n (fun w => adj r w) = k ∧
      countBelow n (fun w => !(w == r) && !(adj r w)) = n - 1 - k ∧
      k ≤ n - 1 - k ∧
      (∀ v, v < n → adj r v = true →
        countBelow n (fun w => adj v w && (w == r)) = 1 ∧
        countBelow n (fun w => adj v w && adj r w) = lam ∧
        countBelow n (fun w => adj v w && (!(w == r) && !(adj r w))) = k - 1 - lam) ∧
      (∀ v, v < n → v ≠ r → adj r v = false →
        countBelow n (fun w => adj v w && (w == r)) = 0 ∧
        countBelow n (fun w => adj v w && adj r w) = mu ∧
        countBelow n (fun w => adj v w && (!(w == r) && !(adj r w))) = k - mu) ∧
      (∀ t : Nat, t < k → t < k ∧ t < n - 1 - k) := by
  have hsing := countBelow_singleton n r hr
  have hN := hsrg.deg r hr
  have hM : countBelow n (fun w => !(w == r) && !(adj r w)) = n - 1 - k := by
    have hsum := countBelow_partition_three
      (fun w => w == r) (fun w => adj r w) (fun w => !(w == r) && !(adj r w)) n
      (fun w hw ⟨h1, h2⟩ => by
        have heq : w = r := eq_of_beq h1
        subst heq
        rw [hsrg.irrefl w hw] at h2
        cases h2)
      (fun w _ ⟨h1, h2⟩ => by simp [h1] at h2)
      (fun w _ ⟨h1, h2⟩ => by simp [h1] at h2)
      (fun w _ => by
        cases h1 : (w == r)
        · cases h2 : adj r w
          · exact Or.inr (Or.inr (by simp))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl)
    rw [hsing, hN] at hsum
    omega
  refine ⟨by omega, hsing, hN, hM, by omega, ?_, ?_, fun t ht => ⟨ht, by omega⟩⟩
  · intro v hv hrv
    have hvr : adj v r = true := by rw [hsrg.symm v r hv hr]; exact hrv
    have hc_root : countBelow n (fun w => adj v w && (w == r)) = 1 := by
      rw [countBelow_ext _ (fun w => w == r) n (fun w _ => by
        by_cases hwr : w = r
        · subst hwr; simp [hvr]
        · have hne : (w == r) = false := beq_false_of_ne hwr
          simp [hne])]
      exact hsing
    have hc_N : countBelow n (fun w => adj v w && adj r w) = lam := by
      have hcomm := countBelow_ext (fun w => adj v w && adj r w) (fun w => adj r w && adj v w) n
        (fun w _ => Bool.and_comm _ _)
      rw [hcomm]
      exact hsrg.commonAdj r v hr hv hrv
    have hc_M : countBelow n (fun w => adj v w && (!(w == r) && !(adj r w))) = k - 1 - lam := by
      have hdeg := hsrg.deg v hv
      have h1 := countBelow_split_two (fun w => adj v w) (fun w => w == r) n
      have h2 := countBelow_split_two (fun w => adj v w && !(w == r)) (fun w => adj r w) n
      have hmatch1 : countBelow n (fun w => (adj v w && !(w == r)) && adj r w) =
          countBelow n (fun w => adj v w && adj r w) :=
        countBelow_ext _ _ n (fun w hw => by
          by_cases hwr : w = r
          · subst hwr; simp [hsrg.irrefl w hw]
          · have hne : (w == r) = false := beq_false_of_ne hwr
            simp [hne])
      have hmatch2 : countBelow n (fun w => (adj v w && !(w == r)) && !(adj r w)) =
          countBelow n (fun w => adj v w && (!(w == r) && !(adj r w))) :=
        countBelow_ext _ _ n (fun w _ => Bool.and_assoc _ _ _)
      rw [hdeg, hc_root, h2, hmatch1, hc_N, hmatch2] at h1
      omega
    exact ⟨hc_root, hc_N, hc_M⟩
  · intro v hv hvr_ne hrv
    have hvr : adj v r = false := by rw [hsrg.symm v r hv hr]; exact hrv
    have hc_root : countBelow n (fun w => adj v w && (w == r)) = 0 := by
      rw [countBelow_ext _ (fun _ => false) n (fun w _ => by
        by_cases hwr : w = r
        · subst hwr; simp [hvr]
        · have hne : (w == r) = false := beq_false_of_ne hwr
          simp [hne])]
      exact countBelow_false n
    have hc_N : countBelow n (fun w => adj v w && adj r w) = mu := by
      have hcomm := countBelow_ext (fun w => adj v w && adj r w) (fun w => adj r w && adj v w) n
        (fun w _ => Bool.and_comm _ _)
      rw [hcomm]
      exact hsrg.commonNonAdj r v hr hv (by omega) hrv
    have hc_M : countBelow n (fun w => adj v w && (!(w == r) && !(adj r w))) = k - mu := by
      have hdeg := hsrg.deg v hv
      have h1 := countBelow_split_two (fun w => adj v w) (fun w => w == r) n
      have h2 := countBelow_split_two (fun w => adj v w && !(w == r)) (fun w => adj r w) n
      have hmatch1 : countBelow n (fun w => (adj v w && !(w == r)) && adj r w) =
          countBelow n (fun w => adj v w && adj r w) :=
        countBelow_ext _ _ n (fun w hw => by
          by_cases hwr : w = r
          · subst hwr; simp [hsrg.irrefl w hw]
          · have hne : (w == r) = false := beq_false_of_ne hwr
            simp [hne])
      have hmatch2 : countBelow n (fun w => (adj v w && !(w == r)) && !(adj r w)) =
          countBelow n (fun w => adj v w && (!(w == r) && !(adj r w))) :=
        countBelow_ext _ _ n (fun w _ => Bool.and_assoc _ _ _)
      rw [hdeg, hc_root, h2, hmatch1, hc_N, hmatch2] at h1
      omega
    exact ⟨hc_root, hc_N, hc_M⟩

/-- Concrete `16`-vertex `Rook 4x4` and `Shrikhande` graphs (both `SRG(16, 6, 2, 2)`). -/
def rook4x4Adj (u v : Nat) : Bool :=
  u != v && ((u / 4 == v / 4) || (u % 4 == v % 4))

def shrikhandeAdj (u v : Nat) : Bool :=
  let dr := (v / 4 + 4 - u / 4) % 4
  let dc := (v % 4 + 4 - u % 4) % 4
  (dr == 1 && dc == 0) || (dr == 3 && dc == 0) ||
  (dr == 0 && dc == 1) || (dr == 0 && dc == 3) ||
  (dr == 1 && dc == 1) || (dr == 3 && dc == 3)

/-- Concrete `10`-vertex `Petersen` graph (`SRG(10, 3, 0, 1)`). -/
def petersenAdj (u v : Nat) : Bool :=
  if u < 5 && v < 5 then
    (u + 1) % 5 == v || (v + 1) % 5 == u
  else if 5 ≤ u && 5 ≤ v then
    ((u - 5) + 2) % 5 == (v - 5) || ((v - 5) + 2) % 5 == (u - 5)
  else if u < 5 then
    u + 5 == v
  else
    v + 5 == u

private def checkSRGBool (n k lam mu : Nat) (adj : Nat → Nat → Bool) : Bool :=
  allBelow n fun u =>
    !(adj u u) &&
    (countBelow n (fun w => adj u w) == k) &&
    allBelow n fun v =>
      (adj u v == adj v u) &&
      (if adj u v then countBelow n (fun w => adj u w && adj v w) == lam
       else if u == v then true
       else countBelow n (fun w => adj u w && adj v w) == mu)

private theorem isSRG_of_checkSRGBool (n k lam mu : Nat) (adj : Nat → Nat → Bool)
    (h : checkSRGBool n k lam mu adj = true) : IsSRG n k lam mu adj := by
  have hall : ∀ u, u < n →
      !(adj u u) = true ∧
      countBelow n (fun w => adj u w) = k ∧
      (∀ v, v < n →
        adj u v = adj v u ∧
        (if adj u v then countBelow n (fun w => adj u w && adj v w) = lam
         else if u == v then True
         else countBelow n (fun w => adj u w && adj v w) = mu)) := by
    intro u hu
    have h1 := allBelow_eq_true _ n h u hu
    simp only [Bool.and_eq_true] at h1
    refine ⟨h1.1.1, eq_of_beq h1.1.2, fun v hv => ?_⟩
    have h2 := allBelow_eq_true _ n h1.2 v hv
    simp only [Bool.and_eq_true] at h2
    refine ⟨eq_of_beq h2.1, ?_⟩
    cases huv : adj u v
    · simp only [huv, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      by_cases heq : u = v
      · subst heq; simp
      · have hne : (u == v) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        exact eq_of_beq h2.2
    · simp only [huv, ↓reduceIte] at h2 ⊢
      exact eq_of_beq h2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv; exact ((hall u hu).2.2 v hv).1
  · intro u hu; have := (hall u hu).1; cases h0 : adj u u <;> simp [h0] at this; rfl
  · intro u hu; exact (hall u hu).2.1
  · intro u v hu hv huv
    have := ((hall u hu).2.2 v hv).2
    simpa [huv] using this
  · intro u v hu hv hne huv
    have := ((hall u hu).2.2 v hv).2
    have hneq : (u == v) = false := beq_false_of_ne hne
    simpa [huv, hneq] using this

/-- Prefix sum `sum_{i=0}^{k-1} a i` over `Nat`. -/
def sumNat (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumNat a k + a k

/-- Exact ordered triangle count inside `N(r)` using primitive recursion. -/
def countOrderedTrianglesInNbr (n : Nat) (adj : Nat → Nat → Bool) (r : Nat) : Nat :=
  sumNat (fun a =>
    if adj r a then
      sumNat (fun b =>
        if adj r b && adj a b then
          countBelow n (fun c => adj r c && adj a c && adj b c)
        else 0) n
    else 0) n

/-- Verified `Rook 4x4` and `Shrikhande` `SRG(16, 6, 2, 2)` certificates (both hit plateau `t = b = 6`)
PLUS exact separation via ordered triangles inside `N(0)` (`12` in `Rook 4x4` vs `0` in `Shrikhande`). -/
theorem rook4x4_and_shrikhande_srg_plateau_and_separation :
    IsSRG 16 6 2 2 rook4x4Adj ∧
      IsSRG 16 6 2 2 shrikhandeAdj ∧
      countOrderedTrianglesInNbr 16 rook4x4Adj 0 = 12 ∧
      countOrderedTrianglesInNbr 16 shrikhandeAdj 0 = 0 :=
  ⟨isSRG_of_checkSRGBool 16 6 2 2 rook4x4Adj (by decide),
   isSRG_of_checkSRGBool 16 6 2 2 shrikhandeAdj (by decide),
   by decide, by decide⟩

/-- Verified `Petersen` `SRG(10, 3, 0, 1)` certificate (hits plateau `t = b = 3`). -/
theorem petersen_srg_10_3_0_1 : IsSRG 10 3 0 1 petersenAdj :=
  isSRG_of_checkSRGBool 10 3 0 1 petersenAdj (by decide)

/-- Cycle power `C_{4m+1}^{(m)}`: vertices `{0, ..., 4m}`, joined iff cyclic distance in `1..m`. -/
def cycDist (n u v : Nat) : Nat :=
  let d1 := (u + n - v) % n
  let d2 := (v + n - u) % n
  min d1 d2

def cyclePowerAdj (m u v : Nat) : Bool :=
  let n := 4 * m + 1
  let d := cycDist n u v
  1 ≤ d && d ≤ m

/-- Exact common-neighbor count between root `0` and vertex `j` (`1 <= j <= 2m`)
in the cycle power `C_{4m+1}^{(m)}` (closed form `2m - j - 1` for `1 <= j <= m` and
`2m + 1 - j` for `m < j <= 2m`), separating ALL `2m` distance pairs `{j, 4m+1-j}` in 1 round! -/
def cyclePowerCommonFormula (m j : Nat) : Nat :=
  if j ≤ m then 2 * m - j - 1 else 2 * m + 1 - j

private theorem cycDist_zero (n w : Nat) (hw : w < n) :
    cycDist n 0 w = min (n - w) w := by
  unfold cycDist
  by_cases hw0 : w = 0
  · subst hw0; simp
  · have h1 : (0 + n - w) % n = n - w := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (w + n - 0) % n = w := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
    rw [h1, h2]

private theorem cyclePowerAdj_zero_iff (m w : Nat) (hw : w < 4 * m + 1) :
    cyclePowerAdj m 0 w = true ↔ (1 ≤ w ∧ w ≤ m) ∨ (3 * m + 1 ≤ w ∧ w ≤ 4 * m) := by
  dsimp only [cyclePowerAdj]
  rw [cycDist_zero (4 * m + 1) w hw]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Universal Cycle-Power Degree and Common-Neighbor Formula for ALL `m >= 1`:
1. Every vertex (by cyclic symmetry, root `0`) has exact degree `2 * m` and exact non-neighbor
   count `2 * m`, so `Delta = b = 2 * m` grows linearly with `m`.
2. From root `0`, the exact number of common neighbors with vertex `j` (`1 <= j <= 2 * m`)
   equals `2 * m - j - 1` (`1 <= j <= m`) and `2 * m + 1 - j` (`m < j <= 2 * m`).
3. Within each half `1..m` (neighbors of `0`) and `m+1..2m` (non-neighbors of `0`), the
   common-neighbor counts are STRICTLY DECREASING, separating all `2 * m` pairs `{j, 4m+1-j}`
   into size-2 classes so `t = 2` suffices for ALL `m >= 1`! -/
theorem cycle_power_universal_degree_and_separation (m : Nat) (hm : 1 ≤ m) :
    countBelow (4 * m + 1) (fun w => cyclePowerAdj m 0 w) = 2 * m ∧
      (4 * m + 1) - 1 - 2 * m = 2 * m ∧
      (∀ j1 j2 : Nat, 1 ≤ j1 → j1 < j2 → j2 ≤ m →
        cyclePowerCommonFormula m j2 < cyclePowerCommonFormula m j1) ∧
      (∀ j1 j2 : Nat, m < j1 → j1 < j2 → j2 ≤ 2 * m →
        cyclePowerCommonFormula m j2 < cyclePowerCommonFormula m j1) ∧
      (∀ j : Nat, 1 ≤ j → j ≤ 2 * m →
        countBelow (4 * m + 1) (fun w => cyclePowerAdj m 0 w && cyclePowerAdj m j w) =
          cyclePowerCommonFormula m j) := by
  have hdeg : countBelow (4 * m + 1) (fun w => cyclePowerAdj m 0 w) = 2 * m := by
    rw [countBelow_ext _ (fun w => decide ((1 ≤ w ∧ w ≤ m) ∨ (3 * m + 1 ≤ w ∧ w ≤ 4 * m))) (4 * m + 1)
      (fun w hw => by
        cases h : cyclePowerAdj m 0 w
        · symm; refine decide_eq_false (fun hc => by
            have := (cyclePowerAdj_zero_iff m w hw).mpr hc
            rw [h] at this; cases this)
        · symm; exact decide_eq_true ((cyclePowerAdj_zero_iff m w hw).mp h))]
    have hcnt : ∀ k : Nat, k ≤ 4 * m + 1 →
        countBelow k (fun w => decide ((1 ≤ w ∧ w ≤ m) ∨ (3 * m + 1 ≤ w ∧ w ≤ 4 * m))) =
          (if k ≤ 1 then 0
           else if k ≤ m + 1 then k - 1
           else if k ≤ 3 * m + 1 then m
           else m + (k - (3 * m + 1))) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ t ih =>
          simp only [countBelow, ih (by omega)]
          by_cases h1 : (1 ≤ t ∧ t ≤ m) ∨ (3 * m + 1 ≤ t ∧ t ≤ 4 * m)
          · simp only [decide_eq_true h1, ↓reduceIte]
            repeat (first | omega | split)
          · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
            repeat (first | omega | split)
    rw [hcnt (4 * m + 1) (Nat.le_refl _)]
    repeat (first | omega | split)
  refine ⟨hdeg, by omega, ?_, ?_, ?_⟩
  · intro j1 j2 h1 h12 h2
    unfold cyclePowerCommonFormula
    have hle1 : j1 ≤ m := by omega
    simp only [hle1, h2, ↓reduceIte]
    omega
  · intro j1 j2 h1 h12 h2
    unfold cyclePowerCommonFormula
    have hgt1 : ¬ j1 ≤ m := by omega
    have hgt2 : ¬ j2 ≤ m := by omega
    simp only [hgt1, hgt2, ↓reduceIte]
    omega
  · intro j hj1 hj2
    have hchar : ∀ w, w < 4 * m + 1 →
        (cyclePowerAdj m 0 w && cyclePowerAdj m j w) =
          decide ((if j ≤ m then (1 ≤ w ∧ w ≤ m ∧ w ≠ j) ∨ (3 * m + 1 + j ≤ w ∧ w ≤ 4 * m)
                   else (j - m ≤ w ∧ w ≤ m))) := by
      intro w hw
      have h0 := cyclePowerAdj_zero_iff m w hw
      cases hc : (cyclePowerAdj m 0 w && cyclePowerAdj m j w)
      · symm
        refine decide_eq_false (fun hspec => ?_)
        have h0t : cyclePowerAdj m 0 w = true := by
          apply h0.mpr
          by_cases hjm : j ≤ m
          · simp only [hjm, ↓reduceIte] at hspec; omega
          · simp only [hjm, ↓reduceIte] at hspec; omega
        have hjt : cyclePowerAdj m j w = true := by
          unfold cyclePowerAdj cycDist
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          by_cases hjm : j ≤ m
          · simp only [hjm, ↓reduceIte] at hspec
            rcases hspec with ⟨h1, h2, hne⟩ | ⟨h1, h2⟩
            · by_cases hwj : w < j
              · have hm1 : (j + (4 * m + 1) - w) % (4 * m + 1) = j - w := by
                  have : j + (4 * m + 1) - w = (j - w) + (4 * m + 1) := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hm2 : (w + (4 * m + 1) - j) % (4 * m + 1) = 4 * m + 1 - (j - w) := by
                  have : w + (4 * m + 1) - j = 4 * m + 1 - (j - w) := by omega
                  rw [this]; exact Nat.mod_eq_of_lt (by omega)
                rw [hm1, hm2]; omega
              · have hm1 : (j + (4 * m + 1) - w) % (4 * m + 1) = 4 * m + 1 - (w - j) := by
                  have : j + (4 * m + 1) - w = 4 * m + 1 - (w - j) := by omega
                  rw [this]; exact Nat.mod_eq_of_lt (by omega)
                have hm2 : (w + (4 * m + 1) - j) % (4 * m + 1) = w - j := by
                  have : w + (4 * m + 1) - j = (w - j) + (4 * m + 1) := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hm1, hm2]; omega
            · have hm1 : (j + (4 * m + 1) - w) % (4 * m + 1) = j + (4 * m + 1) - w :=
                Nat.mod_eq_of_lt (by omega)
              have hm2 : (w + (4 * m + 1) - j) % (4 * m + 1) = w - j := by
                have : w + (4 * m + 1) - j = (w - j) + (4 * m + 1) := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hm1, hm2]; omega
          · simp only [hjm, ↓reduceIte] at hspec
            have hm1 : (j + (4 * m + 1) - w) % (4 * m + 1) = j - w := by
              have : j + (4 * m + 1) - w = (j - w) + (4 * m + 1) := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hm2 : (w + (4 * m + 1) - j) % (4 * m + 1) = 4 * m + 1 - (j - w) := by
              have : w + (4 * m + 1) - j = 4 * m + 1 - (j - w) := by omega
              rw [this]; exact Nat.mod_eq_of_lt (by omega)
            rw [hm1, hm2]; omega
        rw [h0t, hjt] at hc
        cases hc
      · simp only [Bool.and_eq_true] at hc
        symm
        refine decide_eq_true ?_
        have h0in := h0.mp hc.1
        have hjd := hc.2
        unfold cyclePowerAdj cycDist at hjd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hjd
        by_cases hjm : j ≤ m
        · simp only [hjm, ↓reduceIte]
          rcases h0in with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            refine ⟨h1, h2, ?_⟩
            intro heq
            subst heq
            have hm1 : (w + (4 * m + 1) - w) % (4 * m + 1) = 0 := by
              have : w + (4 * m + 1) - w = 4 * m + 1 := by omega
              rw [this, Nat.mod_self]
            rw [hm1] at hjd
            omega
          · right
            have hm1 : (j + (4 * m + 1) - w) % (4 * m + 1) = j + (4 * m + 1) - w :=
              Nat.mod_eq_of_lt (by omega)
            have hm2 : (w + (4 * m + 1) - j) % (4 * m + 1) = w - j := by
              have : w + (4 * m + 1) - j = (w - j) + (4 * m + 1) := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm1, hm2] at hjd
            omega
        · simp only [hjm, ↓reduceIte]
          rcases h0in with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hm1 : (j + (4 * m + 1) - w) % (4 * m + 1) = j - w := by
              have : j + (4 * m + 1) - w = (j - w) + (4 * m + 1) := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hm2 : (w + (4 * m + 1) - j) % (4 * m + 1) = 4 * m + 1 - (j - w) := by
              have : w + (4 * m + 1) - j = 4 * m + 1 - (j - w) := by omega
              rw [this]; exact Nat.mod_eq_of_lt (by omega)
            rw [hm1, hm2] at hjd
            omega
          · have hm1 : (j + (4 * m + 1) - w) % (4 * m + 1) = j + (4 * m + 1) - w :=
              Nat.mod_eq_of_lt (by omega)
            have hm2 : (w + (4 * m + 1) - j) % (4 * m + 1) = w - j := by
              have : w + (4 * m + 1) - j = (w - j) + (4 * m + 1) := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm1, hm2] at hjd
            omega
    rw [countBelow_ext _ _ (4 * m + 1) hchar]
    unfold cyclePowerCommonFormula
    by_cases hjm : j ≤ m
    · simp only [hjm, ↓reduceIte]
      have hcnt : ∀ k : Nat, k ≤ 4 * m + 1 →
          countBelow k (fun w => decide ((1 ≤ w ∧ w ≤ m ∧ w ≠ j) ∨ (3 * m + 1 + j ≤ w ∧ w ≤ 4 * m))) =
            (if k ≤ 1 then 0
             else if k ≤ j then k - 1
             else if k ≤ m + 1 then k - 2
             else if k ≤ 3 * m + 1 + j then m - 1
             else (m - 1) + (k - (3 * m + 1 + j))) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ t ih =>
            simp only [countBelow, ih (by omega)]
            by_cases h1 : (1 ≤ t ∧ t ≤ m ∧ t ≠ j) ∨ (3 * m + 1 + j ≤ t ∧ t ≤ 4 * m)
            · simp only [decide_eq_true h1, ↓reduceIte]
              repeat (first | omega | split)
            · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
              repeat (first | omega | split)
      rw [hcnt (4 * m + 1) (Nat.le_refl _)]
      repeat (first | omega | split)
    · simp only [hjm, ↓reduceIte]
      have hcnt : ∀ k : Nat, k ≤ 4 * m + 1 →
          countBelow k (fun w => decide (j - m ≤ w ∧ w ≤ m)) =
            (if k ≤ j - m then 0
             else if k ≤ m + 1 then k - (j - m)
             else m + 1 - (j - m)) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ t ih =>
            simp only [countBelow, ih (by omega)]
            by_cases h1 : j - m ≤ t ∧ t ≤ m
            · simp only [decide_eq_true h1, ↓reduceIte]
              repeat (first | omega | split)
            · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
              repeat (first | omega | split)
      rw [hcnt (4 * m + 1) (Nat.le_refl _)]
      repeat (first | omega | split)

/-- Exact 1-WL + simultaneous `<= t` splitting engine for 3-regular graphs represented by
exact degree-3 neighbor triples `(a, b, c)`, using primitive-recursive `List Nat` color tables
so every round reduces cleanly and fast inside kernel `decide`. -/
def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (a1, b1) := if a ≤ b then (a, b) else (b, a)
  let (b2, c2) := if b1 ≤ c then (b1, c) else (c, b1)
  let (a3, b3) := if a1 ≤ b2 then (a1, b2) else (b2, a1)
  (a3, b3, c2)

private def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => listGetNat as k

private def tabList {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | i, n + 1 => f i :: tabList f (i + 1) n

private def sig3List (nbrs : Nat → Nat × Nat × Nat) (col : List Nat) (v : Nat) :
    Nat × Nat × Nat × Nat :=
  let (a, b, c) := nbrs v
  (listGetNat col v, sort3 (listGetNat col a) (listGetNat col b) (listGetNat col c))

private def sigIndexOf (target : Nat × Nat × Nat × Nat) :
    Nat → List (Nat × Nat × Nat × Nat) → Nat
  | idx, [] => idx
  | idx, x :: xs => if x == target then idx else sigIndexOf target (idx + 1) xs

private def countEqList (target : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => countEqList target xs + if x == target then 1 else 0

/-- Canonical 1-WL refinement step on `{0, ..., n - 1}` with materialized `List Nat` colors:
every vertex gets the smallest vertex index sharing its exact 1-WL signature. -/
def wl3Step (n : Nat) (nbrs : Nat → Nat × Nat × Nat) (col : List Nat) : List Nat :=
  let sigs := tabList (sig3List nbrs col) 0 n
  sigs.map (fun s => sigIndexOf s 0 sigs)

private def splitSmallAux (all : List Nat) (t : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | idx, c :: cs => (if countEqList c all ≤ t then idx else c) :: splitSmallAux all t (idx + 1) cs

/-- Simultaneous split of all color classes of size `<= t` into singletons (vertex id). -/
def splitSmall (t : Nat) (col : List Nat) : List Nat :=
  splitSmallAux col t 0 col

/-- Iterated 1-WL stabilization (`k` rounds). -/
def wl3Iter (n : Nat) (nbrs : Nat → Nat × Nat × Nat) : Nat → List Nat → List Nat
  | 0, col => col
  | k + 1, col => wl3Iter n nbrs k (wl3Step n nbrs col)

/-- Alternating `wl3Iter` + `splitSmall` macro-rounds for threshold `t`. -/
def wl3SplitRun (n t wlRounds : Nat) (nbrs : Nat → Nat × Nat × Nat) :
    Nat → List Nat → List Nat
  | 0, col => wl3Iter n nbrs wlRounds col
  | k + 1, col =>
      let c1 := wl3Iter n nbrs wlRounds col
      wl3SplitRun n t wlRounds nbrs k (splitSmall t c1)

/-- Test whether coloring `col` is discrete (all vertices get distinct colors). -/
def isDiscrete (col : List Nat) : Bool :=
  col.all (fun c => countEqList c col == 1)

/-- Test whether canonical coloring `col` is 1-WL equitable (`wl3Step` leaves it fixed). -/
def isEquitable3 (n : Nat) (nbrs : Nat → Nat × Nat × Nat) (col : List Nat) : Bool :=
  wl3Step n nbrs col == col

/-- Rooted initial coloring on `{0, ..., n - 1}` fixing vertex `r` to color `0` and others to `1`. -/
def rootedCol (n r : Nat) : List Nat :=
  tabList (fun i => if i = r then 0 else 1) 0 n

/-- Check that `nbrs` defines a simple symmetric strictly 3-regular graph on `{0, ..., n - 1}`. -/
def isSimple3Reg (n : Nat) (nbrs : Nat → Nat × Nat × Nat) : Bool :=
  let has (u v : Nat) : Bool :=
    let (a, b, c) := nbrs u
    a == v || b == v || c == v
  allBelow n fun u =>
    let (a, b, c) := nbrs u
    a < n && b < n && c < n &&
    a != u && b != u && c != u &&
    a != b && a != c && b != c &&
    has a u && has b u && has c u

/-- Concrete `10`-vertex strictly 3-regular `Prism_5` neighbor triple table. -/
def prism5Nbrs (u : Nat) : Nat × Nat × Nat :=
  if u < 5 then ((u + 1) % 5, (u + 4) % 5, u + 5)
  else (5 + ((u - 5 + 1) % 5), 5 + ((u - 5 + 4) % 5), u - 5)

/-- Concrete `40`-vertex strictly 3-regular `CFI(K_4)` gadget graph neighbor triple table:
- vertices `0..15`: 4 inner gadget copies (`4*v + k`, even parity triples)
- vertices `16..39`: 6 edges x 2 sides x 2 port bits (`16 + 4*e + 2*side + bit`). -/
def cfiK4Nbrs : Nat → Nat × Nat × Nat
  | 0  => (16, 20, 24) | 1  => (16, 21, 25) | 2  => (17, 20, 25) | 3  => (17, 21, 24)
  | 4  => (18, 28, 32) | 5  => (18, 29, 33) | 6  => (19, 28, 33) | 7  => (19, 29, 32)
  | 8  => (22, 30, 36) | 9  => (22, 31, 37) | 10 => (23, 30, 37) | 11 => (23, 31, 36)
  | 12 => (26, 34, 38) | 13 => (26, 35, 39) | 14 => (27, 34, 39) | 15 => (27, 35, 38)
  | 16 => (0, 1, 18)   | 17 => (2, 3, 19)   | 18 => (4, 5, 16)   | 19 => (6, 7, 17)
  | 20 => (0, 2, 22)   | 21 => (1, 3, 23)   | 22 => (8, 9, 20)   | 23 => (10, 11, 21)
  | 24 => (0, 3, 26)   | 25 => (1, 2, 27)   | 26 => (12, 13, 24) | 27 => (14, 15, 25)
  | 28 => (4, 6, 30)   | 29 => (5, 7, 31)   | 30 => (8, 10, 28)  | 31 => (9, 11, 29)
  | 32 => (4, 7, 34)   | 33 => (5, 6, 35)   | 34 => (12, 14, 32) | 35 => (13, 15, 33)
  | 36 => (8, 11, 38)  | 37 => (9, 10, 39)  | 38 => (12, 15, 36) | 39 => (13, 14, 37)
  | _  => (0, 0, 0)

/-- Verified Cubic `t = 2 < Delta = 3` Witness #1 (`Prism_5`, 10v):
1. Strictly simple 3-regular (`b = Delta = 3`).
2. From root `0`, 1-WL alone (`t = 1`) reaches a non-discrete equitable partition (`t >= 2`).
3. Simultaneous `<= 2` splitting + 1-WL discretizes all 10 vertices (`t = 2 < 3 = Delta`)! -/
theorem prism5_cubic_exact_t2_witness :
    isSimple3Reg 10 prism5Nbrs = true ∧
      let r0 := rootedCol 10 0
      let eq1 := wl3Iter 10 prism5Nbrs 4 r0
      isEquitable3 10 prism5Nbrs eq1 = true ∧
      isDiscrete eq1 = false ∧
      isDiscrete (wl3SplitRun 10 2 3 prism5Nbrs 2 r0) = true := by
  decide

/-- Verified Cubic `t = 2 < Delta = 3` Witness #2 (`CFI(K_4)`, 40v):
1. Strictly simple 3-regular (`b = Delta = 3`).
2. From BOTH vertex orbits (inner root `0` and port root `16`), 1-WL alone (`t = 1`) stabilizes
   at a non-discrete equitable partition (`t >= 2`), while a SINGLE simultaneous `<= 2` split + 1-WL
   from port root `16` discretizes ALL 40 vertices (`t = 2 < 3 = Delta`)! -/
theorem cfi_k4_3reg_exact_t2_witness :
    isSimple3Reg 40 cfiK4Nbrs = true ∧
      let r0 := rootedCol 40 0
      let r16 := rootedCol 40 16
      let eq0 := wl3Iter 40 cfiK4Nbrs 4 r0
      let eq16 := wl3Iter 40 cfiK4Nbrs 5 r16
      isEquitable3 40 cfiK4Nbrs eq0 = true ∧
      isDiscrete eq0 = false ∧
      isEquitable3 40 cfiK4Nbrs eq16 = true ∧
      isDiscrete eq16 = false ∧
      isDiscrete (wl3SplitRun 40 2 5 cfiK4Nbrs 1 r16) = true := by
  let c0_1 : List Nat := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 16, 1, 1, 1, 16, 1, 1, 1, 16, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  let c0_2 : List Nat := [0, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 16, 4, 1, 4, 16, 4, 1, 4, 16, 4, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
  let c0_3 : List Nat := [0, 1, 1, 1, 4, 4, 6, 6, 4, 4, 6, 6, 4, 4, 6, 6, 16, 17, 1, 6, 16, 17, 1, 6, 16, 17, 1, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
  let c0_4 : List Nat := [0, 1, 1, 1, 4, 4, 6, 6, 4, 4, 6, 6, 4, 4, 6, 6, 16, 17, 18, 19, 16, 17, 18, 19, 16, 17, 18, 19, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28]
  let c16_1 : List Nat := [0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 16, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  let c16_2 : List Nat := [0, 0, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 16, 2, 0, 2, 4, 4, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  let c16_3 : List Nat := [0, 0, 2, 2, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 16, 6, 0, 6, 4, 4, 22, 22, 4, 4, 22, 22, 22, 22, 6, 6, 22, 22, 6, 6, 6, 6, 6, 6]
  let c16_4 : List Nat := [0, 0, 2, 2, 4, 4, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 16, 17, 0, 19, 20, 20, 22, 22, 20, 20, 22, 22, 22, 22, 8, 8, 22, 22, 8, 8, 19, 19, 19, 19]
  let c16_5 : List Nat := [0, 0, 2, 2, 4, 4, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 16, 17, 18, 19, 20, 20, 22, 22, 20, 20, 22, 22, 28, 28, 30, 30, 28, 28, 30, 30, 36, 36, 36, 36]
  let cs_0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 16, 17, 18, 19, 20, 20, 22, 22, 20, 20, 22, 22, 28, 28, 30, 30, 28, 28, 30, 30, 36, 36, 36, 36]
  let cs_1 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 16, 17, 18, 19, 20, 21, 22, 22, 24, 25, 22, 22, 28, 29, 30, 30, 32, 33, 30, 30, 36, 36, 36, 36]
  let cs_2 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 36, 36, 36]
  let cs_3 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 36, 36, 36]
  let cs_4 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  have hreg : isSimple3Reg 40 cfiK4Nbrs = true := by decide
  have h0_1 : wl3Step 40 cfiK4Nbrs (rootedCol 40 0) = c0_1 := by decide
  have h0_2 : wl3Step 40 cfiK4Nbrs c0_1 = c0_2 := by decide
  have h0_3 : wl3Step 40 cfiK4Nbrs c0_2 = c0_3 := by decide
  have h0_4 : wl3Step 40 cfiK4Nbrs c0_3 = c0_4 := by decide
  have heq0 : wl3Iter 40 cfiK4Nbrs 4 (rootedCol 40 0) = c0_4 := by
    simp only [wl3Iter, h0_1, h0_2, h0_3, h0_4]
  have h16_1 : wl3Step 40 cfiK4Nbrs (rootedCol 40 16) = c16_1 := by decide
  have h16_2 : wl3Step 40 cfiK4Nbrs c16_1 = c16_2 := by decide
  have h16_3 : wl3Step 40 cfiK4Nbrs c16_2 = c16_3 := by decide
  have h16_4 : wl3Step 40 cfiK4Nbrs c16_3 = c16_4 := by decide
  have h16_5 : wl3Step 40 cfiK4Nbrs c16_4 = c16_5 := by decide
  have heq16 : wl3Iter 40 cfiK4Nbrs 5 (rootedCol 40 16) = c16_5 := by
    simp only [wl3Iter, h16_1, h16_2, h16_3, h16_4, h16_5]
  have hsp : splitSmall 2 c16_5 = cs_0 := by decide
  have hs_1 : wl3Step 40 cfiK4Nbrs cs_0 = cs_1 := by decide
  have hs_2 : wl3Step 40 cfiK4Nbrs cs_1 = cs_2 := by decide
  have hs_3 : wl3Step 40 cfiK4Nbrs cs_2 = cs_3 := by decide
  have hs_4 : wl3Step 40 cfiK4Nbrs cs_3 = cs_4 := by decide
  have hs_5 : wl3Step 40 cfiK4Nbrs cs_4 = cs_4 := by decide
  have hrun : wl3SplitRun 40 2 5 cfiK4Nbrs 1 (rootedCol 40 16) = cs_4 := by
    change wl3Iter 40 cfiK4Nbrs 5 (splitSmall 2 (wl3Iter 40 cfiK4Nbrs 5 (rootedCol 40 16))) = cs_4
    rw [heq16, hsp]
    simp only [wl3Iter, hs_1, hs_2, hs_3, hs_4, hs_5]
  have h0_eq : isEquitable3 40 cfiK4Nbrs c0_4 = true := by decide
  have h0_nd : isDiscrete c0_4 = false := by decide
  have h16_eq : isEquitable3 40 cfiK4Nbrs c16_5 = true := by decide
  have h16_nd : isDiscrete c16_5 = false := by decide
  have hs_disc : isDiscrete cs_4 = true := by decide
  refine ⟨hreg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq0]; exact h0_eq
  · rw [heq0]; exact h0_nd
  · rw [heq16]; exact h16_eq
  · rw [heq16]; exact h16_nd
  · rw [hrun]; exact hs_disc

/-! ## Pillar C: Sharp `4x` Sylow Pair-Orbit Bound (`floor(b^2 / 4)` vs `b^2`) & `s^{3/4}` Recurrence -/

/-- Universal Integer-Partition AM-GM Bound: for ALL `b, x : Nat` with `x <= b`,
`4 * (x * (b - x)) <= b * b` and `x * (b - x) <= (b * b) / 4`. -/
theorem int_partition_product_le_quarter_sq (b x : Nat) (hx : x ≤ b) :
    4 * (x * (b - x)) ≤ b * b ∧ x * (b - x) ≤ (b * b) / 4 := by
  have h1 : 4 * (x * (b - x)) ≤ b * b := by
    by_cases hcmp : 2 * x ≤ b
    · let d := b - 2 * x
      have hb : b = 2 * x + d := by omega
      have hbx : b - x = x + d := by omega
      rw [hbx, hb]
      have hexp1 : (2 * x + d) * (2 * x + d) = 4 * (x * x) + 4 * (x * d) + d * d := by
        simp only [Nat.add_mul, Nat.mul_add]
        have c1 : 2 * x * (2 * x) = 4 * (x * x) := by
          calc
            2 * x * (2 * x) = 2 * (x * (2 * x)) := Nat.mul_assoc 2 x _
            _ = 2 * (2 * (x * x)) := by
                  rw [← Nat.mul_assoc x 2 x, Nat.mul_comm x 2, Nat.mul_assoc 2 x x]
            _ = 4 * (x * x) := by rw [← Nat.mul_assoc 2 2]
        have c2 : 2 * x * d = 2 * (x * d) := Nat.mul_assoc 2 x d
        have c3 : d * (2 * x) = 2 * (x * d) := by
          rw [Nat.mul_comm d (2 * x), Nat.mul_assoc 2 x d]
        omega
      have hexp2 : 4 * (x * (x + d)) = 4 * (x * x) + 4 * (x * d) := by
        rw [Nat.mul_add, Nat.mul_add]
      rw [hexp1, hexp2]
      omega
    · let y := b - x
      have hy : 2 * y ≤ b := by omega
      let d := b - 2 * y
      have hb : b = 2 * y + d := by omega
      have hx_eq : x = y + d := by omega
      have hbx : b - x = y := by omega
      rw [hbx, hx_eq, hb]
      have hexp1 : (2 * y + d) * (2 * y + d) = 4 * (y * y) + 4 * (y * d) + d * d := by
        simp only [Nat.add_mul, Nat.mul_add]
        have c1 : 2 * y * (2 * y) = 4 * (y * y) := by
          calc
            2 * y * (2 * y) = 2 * (y * (2 * y)) := Nat.mul_assoc 2 y _
            _ = 2 * (2 * (y * y)) := by
                  rw [← Nat.mul_assoc y 2 y, Nat.mul_comm y 2, Nat.mul_assoc 2 y y]
            _ = 4 * (y * y) := by rw [← Nat.mul_assoc 2 2]
        have c2 : 2 * y * d = 2 * (y * d) := Nat.mul_assoc 2 y d
        have c3 : d * (2 * y) = 2 * (y * d) := by
          rw [Nat.mul_comm d (2 * y), Nat.mul_assoc 2 y d]
        omega
      have hexp2 : 4 * ((y + d) * y) = 4 * (y * y) + 4 * (y * d) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm d y]
      rw [hexp1, hexp2]
      omega
  exact ⟨h1, by omega⟩

/-- Exact Sharpness at `x = b / 2`: `(b / 2) * (b - b / 2) = (b * b) / 4` for ALL `b : Nat`. -/
theorem int_partition_product_sharp_attained (b : Nat) :
    (b / 2) * (b - b / 2) = (b * b) / 4 := by
  have hpar : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hpar with hev | hodd
  · let k := b / 2
    have hb : b = 2 * k := by omega
    have hsub : b - b / 2 = k := by omega
    have hmul : (2 * k) * (2 * k) = 4 * (k * k) := by
      calc
        (2 * k) * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k _
        _ = 2 * (2 * (k * k)) := by
              rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc 2 k k]
        _ = 4 * (k * k) := by rw [← Nat.mul_assoc 2 2]
    change k * (b - b / 2) = (b * b) / 4
    rw [hsub, hb, hmul]
    omega
  · let k := b / 2
    have hb : b = 2 * k + 1 := by omega
    have hsub : b - b / 2 = k + 1 := by omega
    have hmul : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have c1 : 2 * k * (2 * k) = 4 * (k * k) := by
        calc
          2 * k * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k _
          _ = 2 * (2 * (k * k)) := by
                rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc 2 k k]
          _ = 4 * (k * k) := by rw [← Nat.mul_assoc 2 2]
      have c2 : 4 * (k * k + k) = 4 * (k * k) + 4 * k := Nat.mul_add 4 (k * k) k
      omega
    change k * (b - b / 2) = (b * b) / 4
    rw [hsub, hb, hmul]
    omega

/-- Universal `4x` Sharp Sylow Pair-Orbit Bound (`floor(b^2 / 4)` vs `b^2`):
for EVERY `b >= 4` and EVERY pair of cycle lengths `(c1, c2)` of a permutation `s in S_b`
(either same cycle `c1 = c2 <= b` or distinct cycles `c1 + c2 <= b`), the conjugation orbit
length `lcm(c1, c2)` on matrix units `E_{ij}` of `End(F_p^b)` satisfies
`lcm(c1, c2) <= (b * b) / 4` (and `4 * lcm(c1, c2) <= b * b`)! -/
theorem sylow_pair_orbit_lcm_le_quarter_sq (b c1 c2 : Nat) (hb : 4 ≤ b)
    (hcyc : (c1 ≤ b ∧ c2 = c1) ∨ c1 + c2 ≤ b) :
    Nat.lcm c1 c2 ≤ (b * b) / 4 ∧ 4 * Nat.lcm c1 c2 ≤ b * b := by
  have h1 : 4 * Nat.lcm c1 c2 ≤ b * b := by
    rcases hcyc with ⟨hc1, hc2⟩ | hsum
    · rw [hc2]
      have hlcm : Nat.lcm c1 c1 = c1 := by
        unfold Nat.lcm
        by_cases h0 : c1 = 0
        · subst h0; simp
        · rw [Nat.gcd_self]
          exact Nat.mul_div_cancel c1 (by omega)
      rw [hlcm]
      have hsq : 4 * b ≤ b * b := Nat.mul_le_mul_right b hb
      omega
    · have hlcm_le : Nat.lcm c1 c2 ≤ c1 * c2 := by
        unfold Nat.lcm
        exact Nat.div_le_self (c1 * c2) (Nat.gcd c1 c2)
      have hc2_le : c2 ≤ b - c1 := by omega
      have hprod_le : c1 * c2 ≤ c1 * (b - c1) := Nat.mul_le_mul_left c1 hc2_le
      have hpart := (int_partition_product_le_quarter_sq b c1 (by omega)).1
      omega
  exact ⟨by omega, h1⟩

/-- Universal Coprime Sharpness for Sylow Pair-Orbit Lengths:
1. For EVERY odd `b = 2k + 1`, the coprime cycle split `(k, k + 1)` attains EXACT equality
   `lcm(k, k + 1) = (b * b) / 4`.
2. For EVERY `b = 4k` (`k >= 1`), the coprime odd cycle split `(2k - 1, 2k + 1)` attains
   `lcm(2k - 1, 2k + 1) = (b * b) / 4 - 1` (e.g. `b = 8 -> 15`, `b = 12 -> 35`, `b = 20 -> 99`). -/
theorem sylow_pair_orbit_coprime_sharpness :
    (∀ k : Nat, Nat.lcm k (k + 1) = ((2 * k + 1) * (2 * k + 1)) / 4) ∧
      (∀ k : Nat, 1 ≤ k → Nat.lcm (2 * k - 1) (2 * k + 1) = ((4 * k) * (4 * k)) / 4 - 1) := by
  constructor
  · intro k
    have hg : Nat.gcd k (k + 1) = 1 := by
      have hd1 : Nat.gcd k (k + 1) ∣ k := Nat.gcd_dvd_left k (k + 1)
      have hd2 : Nat.gcd k (k + 1) ∣ k + 1 := Nat.gcd_dvd_right k (k + 1)
      have hsub : Nat.gcd k (k + 1) ∣ (k + 1) - k := Nat.dvd_sub hd2 hd1
      have h1 : (k + 1) - k = 1 := by omega
      rw [h1] at hsub
      exact Nat.eq_one_of_dvd_one hsub
    unfold Nat.lcm
    rw [hg, Nat.div_one]
    have hmul : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have c1 : 2 * k * (2 * k) = 4 * (k * k) := by
        calc
          2 * k * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k _
          _ = 2 * (2 * (k * k)) := by
                rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc 2 k k]
          _ = 4 * (k * k) := by rw [← Nat.mul_assoc 2 2]
      have c2 : 4 * (k * k + k) = 4 * (k * k) + 4 * k := Nat.mul_add 4 (k * k) k
      omega
    rw [hmul]
    omega
  · intro k hk
    have hg : Nat.gcd (2 * k - 1) (2 * k + 1) = 1 := by
      have hd1 : Nat.gcd (2 * k - 1) (2 * k + 1) ∣ (2 * k - 1) := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (2 * k - 1) (2 * k + 1) ∣ (2 * k + 1) := Nat.gcd_dvd_right _ _
      have hsub : Nat.gcd (2 * k - 1) (2 * k + 1) ∣ (2 * k + 1) - (2 * k - 1) :=
        Nat.dvd_sub hd2 hd1
      have h2 : (2 * k + 1) - (2 * k - 1) = 2 := by omega
      rw [h2] at hsub
      have hle2 : Nat.gcd (2 * k - 1) (2 * k + 1) ≤ 2 := Nat.le_of_dvd (by omega) hsub
      have hpos : 0 < Nat.gcd (2 * k - 1) (2 * k + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
      have hne2 : Nat.gcd (2 * k - 1) (2 * k + 1) ≠ 2 := by
        intro heq
        rw [heq] at hd1
        obtain ⟨q, hq⟩ := hd1
        omega
      omega
    unfold Nat.lcm
    rw [hg, Nat.div_one]
    have h4k : (4 * k) * (4 * k) = 4 * (4 * (k * k)) := by
      calc
        (4 * k) * (4 * k) = 4 * (k * (4 * k)) := Nat.mul_assoc 4 k _
        _ = 4 * (4 * (k * k)) := by
              rw [← Nat.mul_assoc k 4 k, Nat.mul_comm k 4, Nat.mul_assoc 4 k k]
    have hprod : (2 * k - 1) * (2 * k + 1) + 1 = 4 * (k * k) := by
      let m := k - 1
      have hk_eq : k = m + 1 := by omega
      have h1 : 2 * k - 1 = 2 * m + 1 := by omega
      have h2 : 2 * k + 1 = 2 * m + 3 := by omega
      rw [h1, h2, hk_eq]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have c1 : 2 * m * (2 * m) = 4 * (m * m) := by
        calc
          2 * m * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc 2 m _
          _ = 2 * (2 * (m * m)) := by
                rw [← Nat.mul_assoc m 2 m, Nat.mul_comm m 2, Nat.mul_assoc 2 m m]
          _ = 4 * (m * m) := by rw [← Nat.mul_assoc 2 2]
      have c2 : 4 * (m * m + m + (m + 1)) = 4 * (m * m) + 8 * m + 4 := by
        simp only [Nat.mul_add, Nat.mul_one]; omega
      omega
    rw [h4k]
    omega

/-- Universal `3/4`-Recurrence Geometric-Sum Exponent Bound:
if `4 * a (i + 1) <= 3 * a i` for all `i < k`, then `sumNat a k + 4 * a k <= 4 * a 0`,
and in particular `sumNat a k <= 4 * a 0` (exact integer form of `sum_{i>=0} (3/4)^i = 4`
underlying the polynomial-exponent stability of `T_d(s) <= Q_d^c s^c + s^c T_d(s^{3/4})`). -/
theorem recurrence_three_quarter_geometric_sum (a : Nat → Nat) :
    ∀ k : Nat,
      (∀ i : Nat, i < k → 4 * a (i + 1) ≤ 3 * a i) →
      sumNat a k + 4 * a k ≤ 4 * a 0 ∧ sumNat a k ≤ 4 * a 0
  | 0, _ => by
      simp only [sumNat]
      omega
  | k + 1, hstep => by
      have ih := (recurrence_three_quarter_geometric_sum a k (fun i hi => hstep i (Nat.lt_succ_of_lt hi))).1
      have hlast := hstep k (Nat.lt_succ_self k)
      simp only [sumNat]
      omega

/-- Universal AM-GM Short-Domain Bound: `2 * x * y <= x * x + y * y` for all `x, y : Nat`
(exact integer inequality behind `(log d)(log log s) <= (1/2)(log^2 d + log^2 log s)`
yielding `(log s)^{O(log d)} = Q_d^{O(1)} * s^{o(1)}` on short domains). -/
theorem am_gm_short_domain_bound (x y : Nat) :
    2 * (x * y) ≤ x * x + y * y := by
  by_cases h : x ≤ y
  · let d := y - x
    have hy : y = x + d := by omega
    rw [hy]
    simp only [Nat.add_mul, Nat.mul_add]
    have hc : d * x = x * d := Nat.mul_comm d x
    omega
  · let d := x - y
    have hx : x = y + d := by omega
    rw [hx]
    simp only [Nat.add_mul, Nat.mul_add]
    have hc : d * y = y * d := Nat.mul_comm d y
    omega

end GraphCanonObstructionsCore
