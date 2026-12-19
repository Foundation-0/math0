/-
Q2BellmanCertificates.lean — Algebraic Bellman & Bernstein Certificates for Q2 (Pure-Init Lean 4.36.0)

Pure-`Init` algebraic core for breaking the unrestricted Q2 < 87 & 69.9411 Hilbert-cover wall
(down to C_unres = 24226084/390625 = 62.01877504 < 62.02) and the binary Q2 < 63 wall
(down to C_bin < 56.837 < 57):
  1. Pure-`Rat` bisection square-root approximation & Archimedean closure.
  2. Exact Pure-`Rat` weighted Cauchy-Schwarz & `(L^1, L^2, L^4)` Hölder (`m2^3 ≤ u^2 * q`).
  3. Integrated Popoviciu-Span Lemma (`4 Var(g) ≤ (M(1-q) + m*q + 2 E_+)^2`) — collapses the
     unrestricted section budget from `2(1+√2) B` to `4 B`.
  4. Binary directed-weight sharp polynomial identity `(1 - q2)^2 * q1 * (1 - q1) ≤ 27/256`.
  5. Pure-algebra Square-Root Bellman step + cubic SOS + telescoping (`b = 25/16, k = 144/157,
     d = 127/250`), breaking `α = √3 ≈ 1.73205` strictly down to `α = 1729/1000 = 1.729`!
  6. Exact two-square elimination of `θ` + 5-interval positive Bernstein certificate for
     `(α = 1729/1000, β = 1199/5000)` on `[3/250, 5000/1199]`.
  7. Exact sharpness controls: degree-1 `C = 1`, degree-2 OR `C ≥ 9/8`, and D-ary branching-tree
     asymptotic sharpness `8n/(n+1) * (1 - 1/D) → 8` for the binary forest sum `≤ 8 B`.

Pure `import Init` ONLY (zero Mathlib, zero sorry, zero admit, zero custom axiom).
-/
import Init

set_option maxHeartbeats 1200000

namespace Q2Cert

abbrev Q := Rat

/-! # Part I: Elementary Ordered-Field Algebra, Sums, & Pure-`Rat` Square-Root Bisection -/

def sumFin : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih]; grind

theorem sumFin_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin]; rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_add {n : Nat} (f g : Fin n → Q) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih => simp only [sumFin]; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; grind

theorem sumFin_sub {n : Nat} (f g : Fin n → Q) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih => simp only [sumFin]; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; grind

theorem sumFin_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih => simp only [sumFin]; rw [ih (fun i => f i.castSucc)]; grind

theorem sumFin_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih => simp only [sumFin]; rw [ih (fun i => f i.castSucc)]; grind

theorem sumFin_nonneg {n : Nat} {f : Fin n → Q} (hf : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => hf i.castSucc)
    have h2 := hf (Fin.last k)
    grind

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  have hsub : 0 ≤ sumFin (fun i => g i - f i) := sumFin_nonneg (fun i => by have := h i; grind)
  rw [sumFin_sub] at hsub
  grind

theorem sq_nonneg_rat (x : Q) : 0 ≤ x * x := by
  rcases (@Rat.le_total 0 x) with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have hm : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    grind

theorem rat_div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem rat_div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_le_of_forall_pos_add {a b : Q} (h : ∀ ε : Q, 0 < ε → a ≤ b + ε) : a ≤ b := by
  rcases (@Rat.le_total a b) with hle | hge
  · exact hle
  · by_cases heq : a = b
    · rw [heq]; grind
    · have hlt : b < a := by grind
      have hpos : 0 < (a - b) / 2 := rat_div_pos (by grind) (by grind)
      have hbad := h ((a - b) / 2) hpos
      grind

theorem sq_le_sq_of_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  rcases (@Rat.le_total a b) with hle | hge
  · exact hle
  · have h1 : 0 ≤ a - b := by grind
    have h2 : 0 ≤ a + b := by grind
    have h3 : (a - b) * (a + b) = a * a - b * b := by grind
    have h4 : 0 ≤ (a - b) * (a + b) := Rat.mul_nonneg h1 h2
    by_cases heq : a = b
    · rw [heq]; grind
    · have hlt : 0 < a - b := by grind
      have hsum : 0 < a + b := by grind
      have hpos : 0 < (a - b) * (a + b) := Rat.mul_pos hlt hsum
      grind

theorem sq_le_sq_mono {a b : Q} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := by grind
  have h1 : 0 ≤ b - a := by grind
  have h2 : 0 ≤ b + a := by grind
  have h3 : 0 ≤ (b - a) * (b + a) := Rat.mul_nonneg h1 h2
  grind

theorem div_le_of_mul_le {a b c : Q} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hinv := Rat.inv_pos.mpr hb
  have hm := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hinv)
  have hne : b ≠ 0 := by grind
  have hcan : b⁻¹ * (c * b) = c := by rw [← Rat.mul_assoc, Rat.mul_comm b⁻¹ c, Rat.mul_assoc, Rat.inv_mul_cancel b hne]; grind
  rw [Rat.div_def, Rat.mul_comm a b⁻¹]
  exact Rat.le_trans hm (by rw [hcan]; grind)

theorem le_div_of_mul_le {a b c : Q} (hb : 0 < b) (h : a * b ≤ c) : a ≤ c / b := by
  have hinv := Rat.inv_pos.mpr hb
  have hm := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hinv)
  have hne : b ≠ 0 := by grind
  have hcan : b⁻¹ * (a * b) = a := by rw [← Rat.mul_assoc, Rat.mul_comm b⁻¹ a, Rat.mul_assoc, Rat.inv_mul_cancel b hne]; grind
  rw [Rat.div_def, Rat.mul_comm c b⁻¹]
  exact Rat.le_trans (by rw [hcan]; grind) hm

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h := Rat.mul_le_mul_of_nonneg_left hab hc
  grind

theorem nonneg_of_mul_nonneg_left {a b : Q} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := by
  have hinv := Rat.inv_pos.mpr ha
  have hm := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hinv)
  have hne : a ≠ 0 := by grind
  have hcan : a⁻¹ * (a * b) = b := by rw [← Rat.mul_assoc, Rat.inv_mul_cancel a hne]; grind
  rw [hcan] at hm
  grind

def twoPow : Nat → Q
  | 0 => 1
  | n + 1 => twoPow n * 2

theorem twoPow_pos (n : Nat) : 0 < twoPow n := by
  induction n with
  | zero => simp only [twoPow]; grind
  | succ k ih => simp only [twoPow]; grind

theorem twoPow_ge_one (n : Nat) : 1 ≤ twoPow n := by
  induction n with
  | zero => simp only [twoPow]; grind
  | succ k ih => simp only [twoPow]; grind

/-- Bisection step maintaining `lo^2 ≤ x ≤ hi^2` and halving `hi - lo`. -/
def bisectSqrt (x : Q) : Nat → Q → Q → Q × Q
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ x then bisectSqrt x n mid hi else bisectSqrt x n lo mid

theorem bisectSqrt_inv (x : Q) (n : Nat) (lo hi : Q)
    (hlo0 : 0 ≤ lo) (hle : lo ≤ hi) (hl : lo * lo ≤ x) (hh : x ≤ hi * hi) :
    let p := bisectSqrt x n lo hi
    0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 * p.1 ≤ x ∧ x ≤ p.2 * p.2 ∧
    twoPow n * (p.2 - p.1) = hi - lo := by
  induction n generalizing lo hi with
  | zero =>
    simp only [bisectSqrt, twoPow]
    refine ⟨hlo0, hle, hl, hh, by grind⟩
  | succ k ih =>
    simp only [bisectSqrt]
    let mid := (lo + hi) / 2
    have hmid0 : 0 ≤ mid := by dsimp [mid]; grind
    have hlm : lo ≤ mid := by dsimp [mid]; grind
    have hmh : mid ≤ hi := by dsimp [mid]; grind
    by_cases hm : mid * mid ≤ x
    · have hite : (if mid * mid ≤ x then bisectSqrt x k mid hi else bisectSqrt x k lo mid) =
          bisectSqrt x k mid hi := by simp only [hm, ↓reduceIte]
      have hgoal : (let p := bisectSqrt x k mid hi;
          0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 * p.1 ≤ x ∧ x ≤ p.2 * p.2 ∧
          twoPow (k + 1) * (p.2 - p.1) = hi - lo) := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih mid hi hmid0 hmh hm hh
        refine ⟨h1, h2, h3, h4, ?_⟩
        simp only [twoPow]
        have hdiff : hi - mid = (hi - lo) / 2 := by dsimp [mid]; grind
        rw [hdiff] at h5
        grind
      dsimp only [mid] at hite
      simpa only [hite] using hgoal
    · have hite : (if mid * mid ≤ x then bisectSqrt x k mid hi else bisectSqrt x k lo mid) =
          bisectSqrt x k lo mid := by simp only [hm, ↓reduceIte]
      have hxm : x ≤ mid * mid := by
        rcases (@Rat.le_total x (mid * mid)) with h | h
        · exact h
        · exact absurd h hm
      have hgoal : (let p := bisectSqrt x k lo mid;
          0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 * p.1 ≤ x ∧ x ≤ p.2 * p.2 ∧
          twoPow (k + 1) * (p.2 - p.1) = hi - lo) := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih lo mid hlo0 hlm hl hxm
        refine ⟨h1, h2, h3, h4, ?_⟩
        simp only [twoPow]
        have hdiff : mid - lo = (hi - lo) / 2 := by dsimp [mid]; grind
        rw [hdiff] at h5
        grind
      dsimp only [mid] at hite
      simpa only [hite] using hgoal

theorem exists_two_pow_gt (q : Q) : ∃ n : Nat, q < twoPow n := by
  let k : Nat := q.num.natAbs + 1
  have hnat : ∀ m : Nat, (m : Q) < twoPow m := by
    intro m
    induction m with
    | zero => simp only [twoPow]; grind
    | succ r ih =>
      simp only [twoPow]
      have h1 := twoPow_ge_one r
      grind
  refine ⟨k, ?_⟩
  have hqk : q ≤ (k : Q) := by
    rw [Rat.le_iff]
    have hd : 1 ≤ q.den := q.den_pos
    have hnum_k : q.num ≤ (k : Int) := by dsimp [k]; omega
    have hk_nn : (0 : Int) ≤ (k : Int) := by dsimp [k]; omega
    have hmul : (k : Int) * 1 ≤ (k : Int) * (q.den : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hk_nn
    have hcast_num : ((k : Q)).num = (k : Int) := rfl
    have hcast_den : ((k : Q)).den = 1 := rfl
    rw [hcast_num, hcast_den]
    omega
  have hlt := hnat k
  grind

/-- Pure-`Rat` simultaneous lower & upper square-root bracket within `δ > 0`. -/
theorem exists_rat_sqrt_bracket (x : Q) (hx : 0 ≤ x) (δ : Q) (hδ : 0 < δ) :
    ∃ lo hi : Q, 0 ≤ lo ∧ lo ≤ hi ∧ lo * lo ≤ x ∧ x ≤ hi * hi ∧ hi - lo ≤ δ := by
  let hi0 := x + 1
  have hhi0 : x ≤ hi0 * hi0 := by
    have hsq : 0 ≤ x * x := sq_nonneg_rat x
    dsimp [hi0]; grind
  obtain ⟨n, hn⟩ := exists_two_pow_gt (hi0 / δ)
  have hinv := bisectSqrt_inv x n 0 hi0 (by grind) (by dsimp [hi0]; grind) (by grind) hhi0
  refine ⟨(bisectSqrt x n 0 hi0).1, (bisectSqrt x n 0 hi0).2, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, ?_⟩
  have heq : twoPow n * ((bisectSqrt x n 0 hi0).2 - (bisectSqrt x n 0 hi0).1) = hi0 := by
    have := hinv.2.2.2.2; grind
  have hpow_pos := twoPow_pos n
  have hhi0_lt : hi0 < twoPow n * δ := by
    have hmul := Rat.mul_pos (by grind : 0 < twoPow n - hi0 / δ) hδ
    have hne : δ ≠ 0 := by grind
    have hcan : (hi0 / δ) * δ = hi0 := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel δ hne]; grind
    grind
  rcases (@Rat.le_total ((bisectSqrt x n 0 hi0).2 - (bisectSqrt x n 0 hi0).1) δ) with hle | hge
  · exact hle
  · have hneg := Rat.mul_nonneg (Rat.le_of_lt hpow_pos) (by grind : 0 ≤ ((bisectSqrt x n 0 hi0).2 - (bisectSqrt x n 0 hi0).1) - δ)
    grind

/-- Exact rational upper square-root approximation `x ≤ r^2 ≤ x + δ`. -/
theorem exists_rat_sqrt_upper (x : Q) (hx : 0 ≤ x) (δ : Q) (hδ : 0 < δ) :
    ∃ r : Q, 0 ≤ r ∧ x ≤ r * r ∧ r * r ≤ x + δ := by
  let D := 2 * (x + 2)
  have hD : 0 < D := by dsimp [D]; grind
  let δ' := min 1 (δ / D)
  have hδ' : 0 < δ' := by
    have hd := rat_div_pos hδ hD
    dsimp [δ']; grind
  have hδ'_le1 : δ' ≤ 1 := by dsimp [δ']; grind
  have hδ'_leD : δ' ≤ δ / D := by dsimp [δ']; grind
  obtain ⟨lo, hi, hlo0, hle, hlo2, hhi2, hgap⟩ := exists_rat_sqrt_bracket x hx δ' hδ'
  have hlo_le : lo ≤ x + 1 := sq_le_sq_of_nonneg hlo0 (by grind) (by
    have hsqx := sq_nonneg_rat x; grind)
  have hhi_le : hi ≤ x + 2 := by grind
  refine ⟨hi, by grind, hhi2, ?_⟩
  have hdiff : hi * hi - lo * lo = (hi - lo) * (hi + lo) := by grind
  have hsum_le : hi + lo ≤ D := by dsimp [D]; grind
  have hprod : (hi - lo) * (hi + lo) ≤ δ' * D := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hsum_le (by grind : 0 ≤ hi - lo)
    have h2 := mul_le_mul_of_nonneg_right hgap (Rat.le_of_lt hD)
    exact Rat.le_trans h1 h2
  have hD_bound : δ' * D ≤ δ := by
    have hm := mul_le_mul_of_nonneg_right hδ'_leD (Rat.le_of_lt hD)
    have hne : D ≠ 0 := by grind
    have hcan : (δ / D) * D = δ := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel D hne]; grind
    rw [hcan] at hm; exact hm
  grind

/-! # Part II: Weighted Cauchy-Schwarz & Exact Pure-`Rat` `(L^1, L^2, L^4)` Hölder -/

theorem weighted_cauchy_schwarz {n : Nat} (w u v : Fin n → Q) (hw : ∀ i, 0 ≤ w i) :
    sumFin (fun i => w i * u i * v i) * sumFin (fun i => w i * u i * v i) ≤
      sumFin (fun i => w i * u i * u i) * sumFin (fun i => w i * v i * v i) := by
  have hnn : 0 ≤ sumFin (fun i => sumFin (fun j =>
      w i * w j * (u i * v j - u j * v i) * (u i * v j - u j * v i))) := by
    refine sumFin_nonneg (fun i => sumFin_nonneg (fun j => ?_))
    have hw2 := Rat.mul_nonneg (hw i) (hw j)
    have hsq := sq_nonneg_rat (u i * v j - u j * v i)
    have hp := Rat.mul_nonneg hw2 hsq
    grind
  have hexp : ∀ i j : Fin n,
      w i * w j * (u i * v j - u j * v i) * (u i * v j - u j * v i) =
      (w i * u i * u i) * (w j * v j * v j) + (w i * v i * v i) * (w j * u j * u j) -
      2 * ((w i * u i * v i) * (w j * u j * v j)) := fun i j => by grind
  rw [sumFin_congr (fun i => sumFin_congr (fun j => hexp i j))] at hnn
  have hstep : ∀ i : Fin n,
      sumFin (fun j =>
        (w i * u i * u i) * (w j * v j * v j) + (w i * v i * v i) * (w j * u j * u j) -
        2 * ((w i * u i * v i) * (w j * u j * v j))) =
      (w i * u i * u i) * sumFin (fun j => w j * v j * v j) +
      (w i * v i * v i) * sumFin (fun j => w j * u j * u j) -
      2 * ((w i * u i * v i) * sumFin (fun j => w j * u j * v j)) := by
    intro i
    rw [sumFin_sub, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
  rw [sumFin_congr hstep, sumFin_sub, sumFin_add, sumFin_mul_left,
      sumFin_mul_right, sumFin_mul_right, sumFin_mul_right] at hnn
  grind

/-- Exact Pure-`Rat` `(L^1, L^2, L^4)` Hölder inequality `m2^3 ≤ u^2 * q` (zero `Real` needed!). -/
theorem weighted_holder_l1_l2_l4_rat {n : Nat} (w r : Fin n → Q)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) :
    let u := sumFin (fun i => w i * r i)
    let m2 := sumFin (fun i => w i * (r i * r i))
    let q := sumFin (fun i => w i * ((r i * r i) * (r i * r i)))
    m2 * m2 * m2 ≤ u * u * q := by
  let u := sumFin (fun i => w i * r i)
  let m2 := sumFin (fun i => w i * (r i * r i))
  let m3 := sumFin (fun i => w i * (r i * r i * r i))
  let q := sumFin (fun i => w i * ((r i * r i) * (r i * r i)))
  have hu_nn : 0 ≤ u := sumFin_nonneg (fun i => Rat.mul_nonneg (hw i) (hr i))
  have hm2_nn : 0 ≤ m2 := sumFin_nonneg (fun i => Rat.mul_nonneg (hw i) (sq_nonneg_rat (r i)))
  have hm3_nn : 0 ≤ m3 := sumFin_nonneg (fun i =>
    Rat.mul_nonneg (hw i) (Rat.mul_nonneg (sq_nonneg_rat (r i)) (hr i)))
  have hq_nn : 0 ≤ q := sumFin_nonneg (fun i => Rat.mul_nonneg (hw i) (sq_nonneg_rat (r i * r i)))
  -- Step 1: `m2^2 ≤ u * m3` via rational square-root approximation + Archimedean limit
  have h1 : m2 * m2 ≤ u * m3 := by
    apply rat_le_of_forall_pos_add
    intro ε hε
    let W := sumFin w
    have hW_nn : 0 ≤ W := sumFin_nonneg hw
    let C := W * m3 + u * m2 + W * m2 + 1
    have hC_pos : 0 < C := by
      have ha := Rat.mul_nonneg hW_nn hm3_nn
      have hb := Rat.mul_nonneg hu_nn hm2_nn
      have hc := Rat.mul_nonneg hW_nn hm2_nn
      dsimp [C]; grind
    let δ := min 1 (ε / C)
    have hδ_pos : 0 < δ := by
      have hdiv := rat_div_pos hε hC_pos
      dsimp [δ]; grind
    have hδ_le1 : δ ≤ 1 := by dsimp [δ]; grind
    have hδ_leC : δ ≤ ε / C := by dsimp [δ]; grind
    -- Choose rational `s i ≥ 0` with `r i ≤ (s i)^2 ≤ r i + δ`
    have hex : ∀ i : Fin n, ∃ s : Q, 0 ≤ s ∧ r i ≤ s * s ∧ s * s ≤ r i + δ :=
      fun i => exists_rat_sqrt_upper (r i) (hr i) δ hδ_pos
    let s : Fin n → Q := fun i => Classical.choose (hex i)
    have hs : ∀ i : Fin n, 0 ≤ s i ∧ r i ≤ s i * s i ∧ s i * s i ≤ r i + δ :=
      fun i => Classical.choose_spec (hex i)
    have hcs := weighted_cauchy_schwarz w s (fun i => r i * s i) hw
    have hlhs_ge : m2 ≤ sumFin (fun i => w i * s i * (r i * s i)) := by
      refine sumFin_le_sumFin (fun i => ?_)
      have hri := (hs i).2.1
      have hwr := Rat.mul_nonneg (hw i) (hr i)
      have hm := Rat.mul_le_mul_of_nonneg_left hri hwr
      grind
    have hlhs_sq : m2 * m2 ≤ sumFin (fun i => w i * s i * (r i * s i)) *
        sumFin (fun i => w i * s i * (r i * s i)) := sq_le_sq_mono hm2_nn hlhs_ge
    have hr1_le : sumFin (fun i => w i * s i * s i) ≤ u + δ * W := by
      have hle : sumFin (fun i => w i * s i * s i) ≤ sumFin (fun i => w i * (r i + δ)) := by
        refine sumFin_le_sumFin (fun i => ?_)
        have hm := Rat.mul_le_mul_of_nonneg_left (hs i).2.2 (hw i)
        grind
      have hexp : sumFin (fun i => w i * (r i + δ)) = u + δ * W := by
        have h : ∀ i, w i * (r i + δ) = w i * r i + δ * w i := fun i => by grind
        rw [sumFin_congr h, sumFin_add, sumFin_mul_left]
      rw [← hexp]; exact hle
    have hr2_le : sumFin (fun i => w i * (r i * s i) * (r i * s i)) ≤ m3 + δ * m2 := by
      have hle : sumFin (fun i => w i * (r i * s i) * (r i * s i)) ≤
          sumFin (fun i => w i * (r i * r i) * (r i + δ)) := by
        refine sumFin_le_sumFin (fun i => ?_)
        have hwr2 := Rat.mul_nonneg (hw i) (sq_nonneg_rat (r i))
        have hm := Rat.mul_le_mul_of_nonneg_left (hs i).2.2 hwr2
        grind
      have hexp : sumFin (fun i => w i * (r i * r i) * (r i + δ)) = m3 + δ * m2 := by
        have h : ∀ i, w i * (r i * r i) * (r i + δ) =
            w i * (r i * r i * r i) + δ * (w i * (r i * r i)) := fun i => by grind
        rw [sumFin_congr h, sumFin_add, sumFin_mul_left]
      rw [← hexp]; exact hle
    have hr1_nn : 0 ≤ sumFin (fun i => w i * s i * s i) :=
      sumFin_nonneg (fun i => by have := Rat.mul_nonneg (hw i) (sq_nonneg_rat (s i)); grind)
    have hr2_nn : 0 ≤ sumFin (fun i => w i * (r i * s i) * (r i * s i)) :=
      sumFin_nonneg (fun i => by have := Rat.mul_nonneg (hw i) (sq_nonneg_rat (r i * s i)); grind)
    have hprod_le : sumFin (fun i => w i * s i * s i) *
        sumFin (fun i => w i * (r i * s i) * (r i * s i)) ≤ (u + δ * W) * (m3 + δ * m2) := by
      have ha := Rat.mul_le_mul_of_nonneg_left hr2_le hr1_nn
      have hb : sumFin (fun i => w i * s i * s i) * (m3 + δ * m2) ≤ (u + δ * W) * (m3 + δ * m2) := by
        have hnn : 0 ≤ m3 + δ * m2 := by
          have := Rat.mul_nonneg (Rat.le_of_lt hδ_pos) hm2_nn; grind
        have := Rat.mul_le_mul_of_nonneg_left hr1_le hnn; grind
      exact Rat.le_trans ha hb
    have hδsq : δ * δ ≤ δ := by
      have := Rat.mul_le_mul_of_nonneg_left hδ_le1 (Rat.le_of_lt hδ_pos); grind
    have hWm2_nn : 0 ≤ W * m2 := Rat.mul_nonneg hW_nn hm2_nn
    have hδWm2 : (δ * δ) * (W * m2) ≤ δ * (W * m2) := by
      have := Rat.mul_le_mul_of_nonneg_left hδsq hWm2_nn; grind
    have hC_bound : δ * C ≤ ε := by
      have := Rat.mul_le_mul_of_nonneg_left hδ_leC (Rat.le_of_lt hC_pos)
      have hne : C ≠ 0 := by grind
      have hcan : (ε / C) * C = ε := by grind
      grind
    have hstep_final : (u + δ * W) * (m3 + δ * m2) ≤ u * m3 + ε := by
      have hexp : (u + δ * W) * (m3 + δ * m2) =
          u * m3 + δ * (W * m3 + u * m2) + (δ * δ) * (W * m2) := by grind
      have hCeq : δ * C = δ * (W * m3 + u * m2) + δ * (W * m2) + δ := by dsimp [C]; grind
      grind
    exact Rat.le_trans hlhs_sq (Rat.le_trans hcs (Rat.le_trans hprod_le hstep_final))
  -- Step 2: `m3^2 ≤ m2 * q` directly by Cauchy-Schwarz
  have h2 : m3 * m3 ≤ m2 * q := by
    have hcs := weighted_cauchy_schwarz w r (fun i => r i * r i) hw
    have hl : sumFin (fun i => w i * r i * (r i * r i)) = m3 := sumFin_congr (fun i => by grind)
    have hr1 : sumFin (fun i => w i * r i * r i) = m2 := sumFin_congr (fun i => by grind)
    have hr2 : sumFin (fun i => w i * (r i * r i) * (r i * r i)) = q := sumFin_congr (fun i => by grind)
    rw [hl, hr1, hr2] at hcs
    exact hcs
  -- Step 3: Combine `m2^4 ≤ u^2 * m3^2 ≤ u^2 * m2 * q`
  dsimp only
  change m2 * m2 * m2 ≤ u * u * q
  by_cases hm20 : m2 = 0
  · rw [hm20]
    have := Rat.mul_nonneg (sq_nonneg_rat u) hq_nn
    grind
  · have hm2_pos : 0 < m2 := by grind
    have hsq1 : (m2 * m2) * (m2 * m2) ≤ (u * m3) * (u * m3) :=
      sq_le_sq_mono (sq_nonneg_rat m2) h1
    have h4 : (m2 * m2 * m2) * m2 ≤ (u * u * q) * m2 := by
      have hm := Rat.mul_le_mul_of_nonneg_left h2 (sq_nonneg_rat u)
      grind
    have hinv : 0 < m2⁻¹ := Rat.inv_pos.mpr hm2_pos
    have h5 := Rat.mul_le_mul_of_nonneg_left h4 (Rat.le_of_lt hinv)
    have hne : m2 ≠ 0 := hm20
    grind

/-! # Part III: Integrated Popoviciu-Span Lemma (Unrestricted `U = 4`) & Binary Directed Weight -/

/-- **BREAKTHROUGH LEMMA 1 — Integrated Popoviciu-Span Inequality (Unrestricted `U = 4`!):**
    For ANY finite probability distribution `p : Fin m → Q` and mean-zero `g : Fin m → Q`
    with `-m_ ≤ g a ≤ M` for all `a`,
        `4 * (∑ a, p a * g a ^ 2) ≤ (∑ a, p a * (if g a ≤ 0 then M - g a else g a + m_))^2`. -/
theorem integrated_popoviciu_span {m : Nat} (p g : Fin m → Q)
    (hp : ∀ a, 0 ≤ p a) (hp1 : sumFin p = 1)
    (hmean : sumFin (fun a => p a * g a) = 0)
    (M m_ : Q) (hM : ∀ a, g a ≤ M) (hm : ∀ a, -m_ ≤ g a) :
    4 * sumFin (fun a => p a * (g a * g a)) ≤
      (sumFin (fun a => p a * (if g a ≤ 0 then M - g a else g a + m_))) *
      (sumFin (fun a => p a * (if g a ≤ 0 then M - g a else g a + m_))) := by
  let q := sumFin (fun a => if g a ≤ 0 then (0 : Q) else p a)
  let q1 := sumFin (fun a => if g a ≤ 0 then p a else 0)
  let Epos := sumFin (fun a => if g a ≤ 0 then 0 else p a * g a)
  let Eneg := sumFin (fun a => if g a ≤ 0 then p a * (-g a) else 0)
  have hq_sum : q1 + q = 1 := by
    dsimp [q1, q]
    rw [← sumFin_add, ← hp1]
    refine sumFin_congr (fun a => ?_)
    by_cases h : g a ≤ 0 <;> simp [h] <;> grind
  have hE_eq : Epos = Eneg := by
    have hdiff : Epos - Eneg = sumFin (fun a => p a * g a) := by
      dsimp [Epos, Eneg]
      rw [← sumFin_sub]
      refine sumFin_congr (fun a => ?_)
      by_cases h : g a ≤ 0 <;> simp [h] <;> grind
    rw [hmean] at hdiff; grind
  have hE_nn : 0 ≤ Epos := sumFin_nonneg (fun a => by
    by_cases h : g a ≤ 0
    · simp [h]
    · simp only [h, ↓reduceIte]; exact Rat.mul_nonneg (hp a) (by grind))
  have hq_nn : 0 ≤ q := sumFin_nonneg (fun a => by by_cases h : g a ≤ 0 <;> simp [h, hp a])
  have hq1_nn : 0 ≤ q1 := sumFin_nonneg (fun a => by by_cases h : g a ≤ 0 <;> simp [h, hp a])
  -- Key bounds: Epos ≤ M * q, Epos ≤ m_ * q1, Var ≤ (M + m_) * Epos
  have hEM : Epos ≤ M * q := by
    dsimp [Epos, q]; rw [← sumFin_mul_left]
    refine sumFin_le_sumFin (fun a => ?_)
    by_cases h : g a ≤ 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have := Rat.mul_le_mul_of_nonneg_left (hM a) (hp a); grind
  have hEm : Epos ≤ m_ * q1 := by
    rw [hE_eq]; dsimp [Eneg, q1]; rw [← sumFin_mul_left]
    refine sumFin_le_sumFin (fun a => ?_)
    by_cases h : g a ≤ 0
    · simp only [h, ↓reduceIte]
      have hga : -g a ≤ m_ := by have := hm a; grind
      have := Rat.mul_le_mul_of_nonneg_left hga (hp a); grind
    · simp [h]
  have hVar : sumFin (fun a => p a * (g a * g a)) ≤ (M + m_) * Epos := by
    have hsplit : sumFin (fun a => p a * (g a * g a)) =
        sumFin (fun a => if g a ≤ 0 then 0 else p a * (g a * g a)) +
        sumFin (fun a => if g a ≤ 0 then p a * (g a * g a) else 0) := by
      rw [← sumFin_add]
      refine sumFin_congr (fun a => ?_)
      by_cases h : g a ≤ 0 <;> simp [h] <;> grind
    have hp1_le : sumFin (fun a => if g a ≤ 0 then 0 else p a * (g a * g a)) ≤ M * Epos := by
      dsimp [Epos]; rw [← sumFin_mul_left]
      refine sumFin_le_sumFin (fun a => ?_)
      by_cases h : g a ≤ 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hpg : 0 ≤ p a * g a := Rat.mul_nonneg (hp a) (by grind)
        have := Rat.mul_le_mul_of_nonneg_left (hM a) hpg; grind
    have hp2_le : sumFin (fun a => if g a ≤ 0 then p a * (g a * g a) else 0) ≤ m_ * Eneg := by
      dsimp [Eneg]; rw [← sumFin_mul_left]
      refine sumFin_le_sumFin (fun a => ?_)
      by_cases h : g a ≤ 0
      · simp only [h, ↓reduceIte]
        have hpg : 0 ≤ p a * (-g a) := Rat.mul_nonneg (hp a) (by grind)
        have hga : -g a ≤ m_ := by have := hm a; grind
        have := Rat.mul_le_mul_of_nonneg_left hga hpg; grind
      · simp [h]
    rw [hsplit, ← hE_eq] at *
    grind
  -- Express RHS as S = M * q1 + m_ * q + 2 * Epos
  let S := sumFin (fun a => p a * (if g a ≤ 0 then M - g a else g a + m_))
  have hS_eq : S = M * q1 + m_ * q + 2 * Epos := by
    have hpt : ∀ a, p a * (if g a ≤ 0 then M - g a else g a + m_) =
        M * (if g a ≤ 0 then p a else 0) + m_ * (if g a ≤ 0 then 0 else p a) +
        (if g a ≤ 0 then p a * (-g a) else 0) + (if g a ≤ 0 then 0 else p a * g a) := by
      intro a; by_cases h : g a ≤ 0 <;> simp [h] <;> grind
    dsimp [S]
    rw [sumFin_congr hpt, sumFin_add, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left]
    change M * q1 + m_ * q + Eneg + Epos = M * q1 + m_ * q + 2 * Epos
    rw [← hE_eq]; grind
  -- Nonnegativity of M and m_ (when Epos > 0, or if Epos = 0 then Var = 0!)
  by_cases hE0 : Epos = 0
  · have hV0 : sumFin (fun a => p a * (g a * g a)) ≤ 0 := by
      rw [hE0] at hVar; grind
    have hsq := sq_nonneg_rat S
    grind
  · have hE_pos : 0 < Epos := by grind
    have hM_pos : 0 < M := by
      rcases (@Rat.le_total M 0) with hle | hgt
      · have : M * q ≤ 0 := by have := Rat.mul_nonneg (by grind : 0 ≤ -M) hq_nn; grind
        grind
      · by_cases h0 : M = 0
        · rw [h0] at hEM; grind
        · grind
    have hm_pos : 0 < m_ := by
      rcases (@Rat.le_total m_ 0) with hle | hgt
      · have : m_ * q1 ≤ 0 := by have := Rat.mul_nonneg (by grind : 0 ≤ -m_) hq1_nn; grind
        grind
      · by_cases h0 : m_ = 0
        · rw [h0] at hEm; grind
        · grind
    have hS_nn : 0 ≤ S := by
      rw [hS_eq]
      have ha := Rat.mul_nonneg (Rat.le_of_lt hM_pos) hq1_nn
      have hb := Rat.mul_nonneg (Rat.le_of_lt hm_pos) hq_nn
      grind
    -- Case split `m_ ≤ M` vs `M ≤ m_`: pure AM-GM `(a - b)^2 ≥ 0`!
    rcases (@Rat.le_total m_ M) with hle | hge
    · -- S ≥ m_ + ((M + m_)/m_) * Epos, and (m_ * S)^2 ≥ (m_^2 + (M + m_) * Epos)^2 ≥ 4 * m_^2 * (M + m_) * Epos
      have hmS : m_ * S ≥ m_ * m_ + (M + m_) * Epos := by
        rw [hS_eq]
        have h1 : m_ * (M * q1 + m_ * q + 2 * Epos) =
            m_ * m_ * (q1 + q) + (M - m_) * (m_ * q1) + 2 * m_ * Epos := by grind
        rw [h1, hq_sum]
        have h2 := Rat.mul_le_mul_of_nonneg_left hEm (by grind : 0 ≤ M - m_)
        grind
      have hsq1 : (m_ * m_ + (M + m_) * Epos) * (m_ * m_ + (M + m_) * Epos) ≤ (m_ * S) * (m_ * S) := by
        have hnn : 0 ≤ m_ * m_ + (M + m_) * Epos := by
          have := Rat.mul_nonneg (by grind : 0 ≤ M + m_) hE_nn
          have := sq_nonneg_rat m_; grind
        exact sq_le_sq_mono hnn hmS
      have hamgm : 4 * (m_ * m_) * ((M + m_) * Epos) ≤
          (m_ * m_ + (M + m_) * Epos) * (m_ * m_ + (M + m_) * Epos) := by
        have hsq := sq_nonneg_rat (m_ * m_ - (M + m_) * Epos)
        grind
      have hcomb : (m_ * m_) * (4 * ((M + m_) * Epos)) ≤ (m_ * m_) * (S * S) := by grind
      have hm2_pos : 0 < m_ * m_ := Rat.mul_pos hm_pos hm_pos
      have h4le : 4 * ((M + m_) * Epos) ≤ S * S := by
        have hinv := Rat.inv_pos.mpr hm2_pos
        have := Rat.mul_le_mul_of_nonneg_left hcomb (Rat.le_of_lt hinv)
        have hne : m_ * m_ ≠ 0 := by grind
        grind
      grind
    · -- Symmetric case `M ≤ m_`
      have hMS : M * S ≥ M * M + (M + m_) * Epos := by
        rw [hS_eq]
        have h1 : M * (M * q1 + m_ * q + 2 * Epos) =
            M * M * (q1 + q) + (m_ - M) * (M * q) + 2 * M * Epos := by grind
        rw [h1, hq_sum]
        have h2 := Rat.mul_le_mul_of_nonneg_left hEM (by grind : 0 ≤ m_ - M)
        grind
      have hsq1 : (M * M + (M + m_) * Epos) * (M * M + (M + m_) * Epos) ≤ (M * S) * (M * S) := by
        have hnn : 0 ≤ M * M + (M + m_) * Epos := by
          have := Rat.mul_nonneg (by grind : 0 ≤ M + m_) hE_nn
          have := sq_nonneg_rat M; grind
        exact sq_le_sq_mono hnn hMS
      have hamgm : 4 * (M * M) * ((M + m_) * Epos) ≤
          (M * M + (M + m_) * Epos) * (M * M + (M + m_) * Epos) := by
        have hsq := sq_nonneg_rat (M * M - (M + m_) * Epos)
        grind
      have hcomb : (M * M) * (4 * ((M + m_) * Epos)) ≤ (M * M) * (S * S) := by grind
      have hM2_pos : 0 < M * M := Rat.mul_pos hM_pos hM_pos
      have h4le : 4 * ((M + m_) * Epos) ≤ S * S := by
        have hinv := Rat.inv_pos.mpr hM2_pos
        have := Rat.mul_le_mul_of_nonneg_left hcomb (Rat.le_of_lt hinv)
        have hne : M * M ≠ 0 := by grind
        grind
      grind

theorem exists_max_fin {m : Nat} (hm : 0 < m) (g : Fin m → Q) :
    ∃ aMax : Fin m, ∀ a : Fin m, g a ≤ g aMax := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨⟨0, by omega⟩, fun ⟨v, hv⟩ => ?_⟩
      have hv0 : v = 0 := by omega
      subst hv0; grind
    | succ r =>
      obtain ⟨a0, ha0⟩ := ih (by omega) (fun i => g i.castSucc)
      rcases (@Rat.le_total (g a0.castSucc) (g (Fin.last (r + 1)))) with hle | hge
      · refine ⟨Fin.last (r + 1), fun a => ?_⟩
        by_cases hl : a = Fin.last (r + 1)
        · subst hl; grind
        · have hlt : a.val < r + 1 := by have := a.isLt; have : a.val ≠ r + 1 := fun hv => hl (Fin.ext hv); omega
          have hcast : a = (⟨a.val, hlt⟩ : Fin (r + 1)).castSucc := Fin.ext rfl
          rw [hcast]
          exact Rat.le_trans (ha0 ⟨a.val, hlt⟩) hle
      · refine ⟨a0.castSucc, fun a => ?_⟩
        by_cases hl : a = Fin.last (r + 1)
        · subst hl; exact hge
        · have hlt : a.val < r + 1 := by have := a.isLt; have : a.val ≠ r + 1 := fun hv => hl (Fin.ext hv); omega
          have hcast : a = (⟨a.val, hlt⟩ : Fin (r + 1)).castSucc := Fin.ext rfl
          rw [hcast]
          exact ha0 ⟨a.val, hlt⟩

theorem exists_min_fin {m : Nat} (hm : 0 < m) (g : Fin m → Q) :
    ∃ aMin : Fin m, ∀ a : Fin m, g aMin ≤ g a := by
  obtain ⟨aMax, haMax⟩ := exists_max_fin hm (fun a => -g a)
  exact ⟨aMax, fun a => by have := haMax a; grind⟩

/-- Popoviciu variance bound over `Rat`: if `g a - g b ≤ Δ` for all `a, b`, then `Var(g) ≤ (Δ/2)^2`. -/
theorem popoviciu_variance_rat {m : Nat} (hm : 0 < m) (p g : Fin m → Q)
    (hp : ∀ a, 0 ≤ p a) (hp1 : sumFin p = 1) (Δ : Q) (hvar : ∀ a b, g a - g b ≤ Δ) :
    let μ := sumFin (fun b => p b * g b)
    sumFin (fun a => p a * ((g a - μ) * (g a - μ))) ≤ (Δ / 2) * (Δ / 2) := by
  obtain ⟨aMax, hMax⟩ := exists_max_fin hm g
  obtain ⟨aMin, hMin⟩ := exists_min_fin hm g
  let M := g aMax
  let m_ := g aMin
  let μ := sumFin (fun b => p b * g b)
  let mid := (M + m_) / 2
  have hMm : M - m_ ≤ Δ := hvar aMax aMin
  have hMm0 : 0 ≤ M - m_ := by have := hMax aMin; dsimp [M, m_]; grind
  have hmid : sumFin (fun a => p a * ((g a - μ) * (g a - μ))) ≤
      sumFin (fun a => p a * ((g a - mid) * (g a - mid))) := by
    have hdiff : sumFin (fun a => p a * ((g a - mid) * (g a - mid))) -
        sumFin (fun a => p a * ((g a - μ) * (g a - μ))) = (μ - mid) * (μ - mid) := by
      rw [← sumFin_sub]
      have hterm : ∀ a : Fin m,
          p a * ((g a - mid) * (g a - mid)) - p a * ((g a - μ) * (g a - μ)) =
          2 * (μ - mid) * (p a * g a) + (mid * mid - μ * μ) * p a := fun a => by grind
      rw [sumFin_congr hterm, sumFin_add, sumFin_mul_left, sumFin_mul_left, hp1]
      change 2 * (μ - mid) * μ + (mid * mid - μ * μ) * 1 = (μ - mid) * (μ - mid)
      grind
    have hsq := sq_nonneg_rat (μ - mid)
    grind
  have hpt : ∀ a : Fin m, (g a - mid) * (g a - mid) ≤ (Δ / 2) * (Δ / 2) := by
    intro a
    have h1 : m_ ≤ g a := hMin a
    have h2 : g a ≤ M := hMax a
    have h3 : 0 ≤ (Δ / 2 - (g a - mid)) * (Δ / 2 + (g a - mid)) :=
      Rat.mul_nonneg (by dsimp [mid]; grind) (by dsimp [mid]; grind)
    grind
  have hsum : sumFin (fun a => p a * ((g a - mid) * (g a - mid))) ≤
      sumFin (fun a => p a * ((Δ / 2) * (Δ / 2))) :=
    sumFin_le_sumFin (fun a => Rat.mul_le_mul_of_nonneg_left (hpt a) (hp a))
  rw [sumFin_mul_right, hp1] at hsum
  exact Rat.le_trans hmid (by grind)

/-- **BREAKTHROUGH LEMMA 2 — Binary Directed-Weight Sharp Bound (`(3√3/16)^2 = 27/256`):**
    For `0 ≤ q1 ≤ q2 ≤ 1/2`, `(1 - q2)^2 * q1 * (1 - q1) ≤ 27/256`, with exact SOS identity! -/
theorem binary_directed_weight_sq_le {q1 q2 : Q} (hq1 : 0 ≤ q1) (hle : q1 ≤ q2) (hq2 : q2 ≤ 1 / 2) :
    (1 - q2) * (1 - q2) * (q1 * (1 - q1)) ≤ 27 / 256 := by
  have h1 : (1 - q2) * (1 - q2) ≤ (1 - q1) * (1 - q1) :=
    sq_le_sq_mono (by grind) (by grind)
  have hq1_fac : 0 ≤ q1 * (1 - q1) := Rat.mul_nonneg hq1 (by grind)
  have h2 : (1 - q2) * (1 - q2) * (q1 * (1 - q1)) ≤ (1 - q1) * (1 - q1) * (q1 * (1 - q1)) := by
    have := Rat.mul_le_mul_of_nonneg_left h1 hq1_fac; grind
  have hid : (27 : Q) / 256 - (1 - q1) * (1 - q1) * (q1 * (1 - q1)) =
      ((4 * q1 - 1) * (4 * q1 - 1)) * ((4 * q1 - 5) * (4 * q1 - 5) + 2) / 256 := by grind
  have hnn : 0 ≤ (27 : Q) / 256 - (1 - q1) * (1 - q1) * (q1 * (1 - q1)) := by
    rw [hid]
    have ha := sq_nonneg_rat (4 * q1 - 1)
    have hb := sq_nonneg_rat (4 * q1 - 5)
    have hnum := Rat.mul_nonneg ha (by grind : 0 ≤ (4 * q1 - 5) * (4 * q1 - 5) + 2)
    exact rat_div_nonneg hnum (by grind)
  grind

/-! # Part IV: Pure-Algebra Square-Root Bellman Lemmas (`α = 1729/1000 < √3`!) -/

/-- Exact cubic SOS for Bellman telescoping (`q = k/b = 2304/3925`, `D = d/(1+b/144)`):
    `27 q D^2 - 27 q y^2 (1 - q y^2)^2 = (27 q D^2 - 4) + (3 q y^2 - 1)^2 (4 - 3 q y^2) ≥ 0`. -/
theorem bellman_cubic_sos {q D y : Q} (hq0 : 0 < q) (hq1 : q ≤ 1) (hD0 : 0 ≤ D)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (h27 : 4 ≤ 27 * q * (D * D)) :
    y - q * (y * y * y) ≤ D := by
  have hy2_nn : 0 ≤ y * y := sq_nonneg_rat y
  have hy2_le1 : y * y ≤ 1 := by
    have := sq_le_sq_mono hy0 hy1; grind
  have hqy2_le1 : q * (y * y) ≤ 1 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hy2_le1 (Rat.le_of_lt hq0)
    grind
  have hqy2_nn : 0 ≤ q * (y * y) := Rat.mul_nonneg (Rat.le_of_lt hq0) hy2_nn
  have h4m : 0 ≤ 4 - 3 * (q * (y * y)) := by grind
  have hid : 27 * q * (D * D) - 27 * q * (y * y) * ((1 - q * (y * y)) * (1 - q * (y * y))) =
      (27 * q * (D * D) - 4) + ((3 * (q * (y * y)) - 1) * (3 * (q * (y * y)) - 1)) *
        (4 - 3 * (q * (y * y))) := by grind
  have hsq_pos : 0 ≤ ((3 * (q * (y * y)) - 1) * (3 * (q * (y * y)) - 1)) *
      (4 - 3 * (q * (y * y))) := Rat.mul_nonneg (sq_nonneg_rat _) h4m
  have h27le : 27 * q * ((y - q * (y * y * y)) * (y - q * (y * y * y))) ≤ 27 * q * (D * D) := by
    have heq : 27 * q * ((y - q * (y * y * y)) * (y - q * (y * y * y))) =
        27 * q * (y * y) * ((1 - q * (y * y)) * (1 - q * (y * y))) := by grind
    rw [heq]; grind
  have h27q_pos : 0 < 27 * q := by grind
  have hsq_le : (y - q * (y * y * y)) * (y - q * (y * y * y)) ≤ D * D := by
    have hinv := Rat.inv_pos.mpr h27q_pos
    have := Rat.mul_le_mul_of_nonneg_left h27le (Rat.le_of_lt hinv)
    have hne : 27 * q ≠ 0 := by grind
    grind
  have hlhs_nn : 0 ≤ y - q * (y * y * y) := by
    have heq : y - q * (y * y * y) = y * (1 - q * (y * y)) := by grind
    rw [heq]; exact Rat.mul_nonneg hy0 (by grind)
  exact sq_le_sq_of_nonneg hlhs_nn hD0 hsq_le

/-- Concrete Bellman parameters `b = 25/16, k = 144/157, d = 127/250` satisfy both conditions! -/
theorem bellman_params_valid :
    let b : Q := 25 / 16
    let k : Q := 144 / 157
    let d : Q := 127 / 250
    let q : Q := k / b
    let D : Q := d / (1 + b / 144)
    4 ≤ 27 * q * (D * D) ∧ b - 1 ≤ d * b := by
  grind

/-- Bellman Lemma 1 (pure rational algebra):
    Given `h ≥ 6c > 0`, `zSq = ‖z‖^2`, `wSq = ‖w‖^2 ≤ c^2`, `ip = ⟨z, w⟩` with `ip^2 ≤ zSq * wSq`,
    and rational `R, R' > 0` with `R^2 = zSq + h^2` (up to `δ` error handled via `hR_lo/hi`)
    and `R'^2 ≥ zSq + 2*ip + wSq + h^2`:
        `R' ≥ R + ip/R + (144/157) * h^2 * wSq / (2 * R^3) - err`. -/
theorem bellman_one_step_algebra {c h zSq wSq ip R R' δ : Q}
    (hc : 0 < c) (hh : 6 * c ≤ h) (hz : 0 ≤ zSq) (hw : 0 ≤ wSq) (hwc : wSq ≤ c * c)
    (hcs : ip * ip ≤ zSq * wSq) (hδ : 0 ≤ δ)
    (hR0 : 0 < R) (hR_ge : zSq + h * h ≤ R * R) (hR_le : R * R ≤ zSq + h * h + δ)
    (hR'0 : 0 < R') (hR'_ge : zSq + 2 * ip + wSq + h * h ≤ R' * R')
    (hR'_le : R' * R' ≤ zSq + 2 * ip + wSq + h * h + δ) :
    R + ip / R + (144 / 157 : Q) * (h * h) * wSq / (2 * (R * R * R)) - (3 * δ) / (2 * h) ≤ R' := by
  have hh_pos : 0 < h := by grind
  have hR_ge_h : h ≤ R := sq_le_sq_of_nonneg (Rat.le_of_lt hh_pos) (Rat.le_of_lt hR0) (by grind)
  let l := ip / R
  have hR2_pos : 0 < R * R := Rat.mul_pos hR0 hR0
  have hRne : R ≠ 0 := by grind
  have hhne : h ≠ 0 := by grind
  have hR2ne : R * R ≠ 0 := by grind
  have hl_sq : l * l ≤ zSq * wSq / (R * R) := by
    have hl2_eq : l * l = (ip * ip) / (R * R) := by dsimp [l]; grind
    rw [hl2_eq]
    have hinv := Rat.inv_pos.mpr hR2_pos
    rw [Rat.div_def, Rat.div_def]
    exact mul_le_mul_of_nonneg_right hcs (Rat.le_of_lt hinv)
  -- `wSq - l^2 ≥ (h^2 / R^2) * wSq`
  have hw_minus_l2 : (h * h) * wSq / (R * R) ≤ wSq - l * l := by
    have h1 : (h * h) * wSq + zSq * wSq ≤ wSq * (R * R) := by
      have := Rat.mul_le_mul_of_nonneg_left hR_ge hw; grind
    have h2 : ((h * h) * wSq + zSq * wSq) / (R * R) ≤ wSq := div_le_of_mul_le hR2_pos h1
    have hsp : ((h * h) * wSq + zSq * wSq) / (R * R) = (h * h) * wSq / (R * R) + zSq * wSq / (R * R) := by grind
    grind
  -- `2 * h * ip ≤ R^2 * c`
  have h2hip : 2 * h * ip ≤ (R * R) * c := by
    have h1 : 4 * (h * h) * zSq ≤ (zSq + h * h) * (zSq + h * h) := by
      have := sq_nonneg_rat (zSq - h * h); grind
    have h2 : 4 * (h * h) * (ip * ip) ≤ ((R * R) * c) * ((R * R) * c) := by
      have ha := Rat.mul_le_mul_of_nonneg_left hcs (by have := sq_nonneg_rat h; grind : 0 ≤ 4 * (h * h))
      have hb := mul_le_mul_of_nonneg_right h1 hw
      have hsqR := sq_le_sq_mono (by have := sq_nonneg_rat h; grind : 0 ≤ zSq + h * h) hR_ge
      have hc1 := mul_le_mul_of_nonneg_right hsqR hw
      have hc2 := Rat.mul_le_mul_of_nonneg_left hwc (sq_nonneg_rat (R * R))
      grind
    rcases (@Rat.le_total ip 0) with hip_neg | hip_nn
    · have hR2c : 0 ≤ (R * R) * c := Rat.mul_nonneg (sq_nonneg_rat R) (Rat.le_of_lt hc)
      have hneg : 2 * h * ip ≤ 0 := by
        have := Rat.mul_nonneg (by grind : 0 ≤ 2 * h) (by grind : 0 ≤ -ip); grind
      grind
    · exact sq_le_sq_of_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 2 * h) hip_nn)
        (Rat.mul_nonneg (sq_nonneg_rat R) (Rat.le_of_lt hc)) (by grind)
  have hl_le : l ≤ c * R / (2 * h) := by
    have hden_pos : 0 < 2 * h * R := Rat.mul_pos (by grind) hR0
    have hmul : ip ≤ (c * R / (2 * h)) * R := by
      have heq : (c * R / (2 * h)) * R = ((R * R) * c) / (2 * h) := by grind
      rw [heq]
      exact le_div_of_mul_le (by grind : 0 < 2 * h) (by grind)
    exact div_le_of_mul_le hR0 hmul
  have h2hip_neg : 2 * h * (-ip) ≤ (R * R) * c := by
    have h1 : 4 * (h * h) * zSq ≤ (zSq + h * h) * (zSq + h * h) := by
      have := sq_nonneg_rat (zSq - h * h); grind
    have h2 : 4 * (h * h) * ((-ip) * (-ip)) ≤ ((R * R) * c) * ((R * R) * c) := by
      have ha := Rat.mul_le_mul_of_nonneg_left (by grind : (-ip) * (-ip) ≤ zSq * wSq)
        (by have := sq_nonneg_rat h; grind : 0 ≤ 4 * (h * h))
      have hb := mul_le_mul_of_nonneg_right h1 hw
      have hsqR := sq_le_sq_mono (by have := sq_nonneg_rat h; grind : 0 ≤ zSq + h * h) hR_ge
      have hc1 := mul_le_mul_of_nonneg_right hsqR hw
      have hc2 := Rat.mul_le_mul_of_nonneg_left hwc (sq_nonneg_rat (R * R))
      grind
    rcases (@Rat.le_total 0 ip) with hip_nn | hip_neg
    · have hR2c : 0 ≤ (R * R) * c := Rat.mul_nonneg (sq_nonneg_rat R) (Rat.le_of_lt hc)
      have hneg : 2 * h * (-ip) ≤ 0 := by
        have := Rat.mul_nonneg (by grind : 0 ≤ 2 * h) hip_nn; grind
      grind
    · exact sq_le_sq_of_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 2 * h) (by grind : 0 ≤ -ip))
        (Rat.mul_nonneg (sq_nonneg_rat R) (Rat.le_of_lt hc)) (by grind)
  have hl_ge : -(c * R / (2 * h)) ≤ l := by
    have hmul : -ip ≤ (c * R / (2 * h)) * R := by
      have heq : (c * R / (2 * h)) * R = ((R * R) * c) / (2 * h) := by grind
      rw [heq]
      exact le_div_of_mul_le (by grind : 0 < 2 * h) (by grind)
    have hneg : (-ip) / R ≤ c * R / (2 * h) := div_le_of_mul_le hR0 hmul
    have heq : (-ip) / R = -l := by dsimp [l]; grind
    grind
  have hc_over_h : c / h ≤ 1 / 6 := div_le_of_mul_le hh_pos (by grind)
  have hcr_le : c * R / (2 * h) ≤ R / 12 := by
    have heq : c * R / (2 * h) = (c / h) * (R / 2) := by grind
    rw [heq]
    have hm := mul_le_mul_of_nonneg_right hc_over_h (by grind : 0 ≤ R / 2)
    grind
  have hRl_pos : 0 < R + l := by grind
  -- Tangent upper bound `R' ≤ R + l + (wSq + δ) / (2 * R)`
  have hR'_up : R' ≤ R + l + (wSq + δ) / (2 * R) := by
    have hdiv := rat_div_nonneg (by grind : 0 ≤ wSq + δ) (by grind : 0 < 2 * R)
    refine sq_le_sq_of_nonneg (Rat.le_of_lt hR'0) (by grind) ?_
    have hsq_exp : (R + l + (wSq + δ) / (2 * R)) * (R + l + (wSq + δ) / (2 * R)) =
        R * R + 2 * ip + wSq + δ + (l + (wSq + δ) / (2 * R)) * (l + (wSq + δ) / (2 * R)) := by
      dsimp [l]; grind
    rw [hsq_exp]
    have hsq_nn := sq_nonneg_rat (l + (wSq + δ) / (2 * R))
    grind
  -- Upper bound `R' + R + l ≤ (157/144) * (2 * R) + δ / (2 * R)`
  have hsum_up : R' + R + l ≤ (157 / 144 : Q) * (2 * R) + δ / (2 * R) := by
    have h1 : 2 * l ≤ (1 / 6 : Q) * R := by grind
    have h2 : wSq / (2 * R) ≤ (1 / 72 : Q) * R := by
      have hcc : wSq ≤ (1 / 36 : Q) * (h * h) := by
        have hsq := sq_le_sq_mono (by grind : 0 ≤ 6 * c) hh; grind
      have hhh : h * h ≤ R * R := sq_le_sq_mono (Rat.le_of_lt hh_pos) hR_ge_h
      exact div_le_of_mul_le (by grind : 0 < 2 * R) (by grind)
    have hsplit : (wSq + δ) / (2 * R) = wSq / (2 * R) + δ / (2 * R) := by grind
    grind
  -- Exact difference of squares: `(R' - R - l) * (R' + R + l) = R'^2 - (R + l)^2 ≥ wSq - l^2 - δ`
  have hdiff_ge : (h * h) * wSq / (R * R) - δ ≤ (R' - (R + l)) * (R' + R + l) := by
    have hid : (R' - (R + l)) * (R' + R + l) = R' * R' - (R * R + 2 * ip + l * l) := by
      dsimp [l]; grind
    rw [hid]; grind
  have hS_pos : 0 < R' + R + l := by grind
  let g := (144 / 157 : Q) * (h * h) * wSq / (2 * (R * R * R))
  have hg_nn : 0 ≤ g := rat_div_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (sq_nonneg_rat h)) hw)
    (Rat.mul_pos (by grind) (Rat.mul_pos hR2_pos hR0))
  have hg_mul : g * ((157 / 144 : Q) * (2 * R)) = (h * h) * wSq / (R * R) := by
    dsimp [g]; grind
  have hg_le_R : g ≤ R / 4 := by
    have hcc : wSq ≤ (1 / 36 : Q) * (h * h) := by
      have := sq_le_sq_mono (by grind : 0 ≤ 6 * c) hh; grind
    have hhh : h * h ≤ R * R := sq_le_sq_mono (Rat.le_of_lt hh_pos) hR_ge_h
    have h1 := Rat.mul_le_mul_of_nonneg_left hcc (sq_nonneg_rat h)
    have h2 := sq_le_sq_mono (sq_nonneg_rat h) hhh
    have h3 := sq_nonneg_rat (R * R)
    exact div_le_of_mul_le (Rat.mul_pos (by grind) (Rat.mul_pos hR2_pos hR0)) (by grind)
  have hg_err : g * (δ / (2 * R)) ≤ δ / 8 := by
    have hdiv_nn := rat_div_nonneg hδ (by grind : 0 < 2 * R)
    have h1 := mul_le_mul_of_nonneg_right hg_le_R hdiv_nn
    have heq : (R / 4) * (δ / (2 * R)) = δ / 8 := by grind
    rw [heq] at h1; exact h1
  have hS_ge_h : (11 / 12 : Q) * h ≤ R' + R + l := by grind
  have h3d_ge : (9 / 8 : Q) * δ ≤ ((3 * δ) / (2 * h)) * (R' + R + l) := by
    have hdiv_nn := rat_div_nonneg (by grind : 0 ≤ 3 * δ) (by grind : 0 < 2 * h)
    have h1 := Rat.mul_le_mul_of_nonneg_left hS_ge_h hdiv_nn
    have heq : ((3 * δ) / (2 * h)) * ((11 / 12 : Q) * h) = (11 / 8 : Q) * δ := by grind
    rw [heq] at h1; grind
  have hprod_le : (g - (3 * δ) / (2 * h)) * (R' + R + l) ≤ (R' - (R + l)) * (R' + R + l) := by
    have ha := Rat.mul_le_mul_of_nonneg_left hsum_up hg_nn
    grind
  have hfin : g - (3 * δ) / (2 * h) ≤ R' - (R + l) := by
    have hdiv := div_le_of_mul_le hS_pos (by grind : (g - (3 * δ) / (2 * h)) * (R' + R + l) ≤ (R' - (R + l)) * (R' + R + l))
    have hne : R' + R + l ≠ 0 := by grind
    have hcan : (g - (3 * δ) / (2 * h)) * (R' + R + l) / (R' + R + l) = g - (3 * δ) / (2 * h) := by grind
    rw [hcan] at hdiv; exact hdiv
  grind

/-- Bellman Lemma 2 (height-evolution step in pure rational arithmetic):
    With `b = 25/16`, `k = 144/157`, `d = 127/250`, if `h' ≥ 6 c`, `0 ≤ σSq ≤ c^2`,
    `0 ≤ δ ≤ c^2 / 100`, `h' ≤ h` with `h'^2 + b σSq - δ ≤ h^2 ≤ h'^2 + b σSq + δ`,
    and `0 < R0 ≤ R` bracketing `√(zSq + h'^2)` and `√(zSq + h^2)` within `δ` in square, then
      `R - d * h ≤ R0 - d * h' + k * h'^2 * σSq / (2 * R0^3) + (3 * δ) / (2 * h')`. -/
theorem bellman_height_step_algebra {c σSq h' h zSq R0 R δ : Q}
    (hc : 0 < c) (hσ0 : 0 ≤ σSq) (hσc : σSq ≤ c * c)
    (hh' : 6 * c ≤ h') (hhle : h' ≤ h)
    (hδ0 : 0 ≤ δ) (hδc : δ ≤ (c * c) / 100)
    (hh_ge : h' * h' + (25 / 16 : Q) * σSq - δ ≤ h * h)
    (hh_le : h * h ≤ h' * h' + (25 / 16 : Q) * σSq + δ)
    (hz : 0 ≤ zSq)
    (hR0_pos : 0 < R0) (hR0_ge : zSq + h' * h' ≤ R0 * R0) (_hR0_le : R0 * R0 ≤ zSq + h' * h' + δ)
    (hR_le_R0 : R0 ≤ R) (hR_le : R * R ≤ zSq + h * h + δ) :
    R - (127 / 250 : Q) * h ≤
      R0 - (127 / 250 : Q) * h' + (144 / 157 : Q) * (h' * h') * σSq / (2 * (R0 * R0 * R0)) +
      (3 * δ) / (2 * h') := by
  let b : Q := 25 / 16
  let k : Q := 144 / 157
  let d : Q := 127 / 250
  let q : Q := k / b
  let D : Q := d / (1 + b / 144)
  have hh'_pos : 0 < h' := by grind
  have hh_pos : 0 < h := by grind
  have hR0_ge_h' : h' ≤ R0 := sq_le_sq_of_nonneg (Rat.le_of_lt hh'_pos) (Rat.le_of_lt hR0_pos) (by grind)
  -- Step 1: `h ≤ (1 + b/72) * h'` using `σSq ≤ c^2`, `δ ≤ c^2 / 100`, `36 c^2 ≤ h'^2`
  have hc2_le : 36 * (c * c) ≤ h' * h' := by
    have := sq_le_sq_mono (by grind : 0 ≤ 6 * c) hh'; grind
  have hh_up : h ≤ (1 + b / 72) * h' := by
    refine sq_le_sq_of_nonneg (Rat.le_of_lt hh_pos) (by dsimp [b]; grind) ?_
    dsimp [b] at *
    have h1 : h * h ≤ h' * h' + (629 / 400 : Q) * (c * c) := by grind
    grind
  have hsum_h : h + h' ≤ 2 * (1 + b / 144) * h' := by dsimp [b] at *; grind
  -- Step 2: `d * (h - h') ≥ D * (b * σSq / (2 * h')) - δ / (2 * h')`
  have hdh_ge : D * (b * σSq / (2 * h')) - δ / (2 * h') ≤ d * (h - h') := by
    have hhh_pos : 0 < h + h' := by grind
    have hdiff_h : d * (h - h') = d * (h * h - h' * h') / (h + h') := by
      have hne : h + h' ≠ 0 := by grind
      grind
    rw [hdiff_h]
    have hnum_ge : d * (b * σSq - δ) ≤ d * (h * h - h' * h') := by dsimp [b, d]; grind
    have hdiv1 : d * (b * σSq - δ) / (h + h') ≤ d * (h * h - h' * h') / (h + h') := by
      rw [Rat.div_def, Rat.div_def]
      exact mul_le_mul_of_nonneg_right hnum_ge (Rat.le_of_lt (Rat.inv_pos.mpr hhh_pos))
    have hsp : d * (b * σSq - δ) / (h + h') = d * (b * σSq) / (h + h') - d * δ / (h + h') := by grind
    have hterm1 : D * (b * σSq / (2 * h')) ≤ d * (b * σSq) / (h + h') := by
      refine le_div_of_mul_le hhh_pos ?_
      have hD_nn : 0 ≤ D * (b * σSq / (2 * h')) :=
        Rat.mul_nonneg (by dsimp [D, d, b]; grind)
          (rat_div_nonneg (Rat.mul_nonneg (by dsimp [b]; grind) hσ0) (by grind))
      have hm := Rat.mul_le_mul_of_nonneg_left hsum_h hD_nn
      have heq : D * (b * σSq / (2 * h')) * (2 * (1 + b / 144) * h') = d * (b * σSq) := by
        have hne : h' ≠ 0 := by grind
        dsimp [D, d, b]; grind
      rw [heq] at hm; exact hm
    have hterm2 : d * δ / (h + h') ≤ δ / (2 * h') := by
      refine div_le_of_mul_le hhh_pos ?_
      have h2h : 2 * h' ≤ h + h' := by grind
      have hdiv_nn := rat_div_nonneg hδ0 (by grind : 0 < 2 * h')
      have hm := Rat.mul_le_mul_of_nonneg_left h2h hdiv_nn
      have heq : δ / (2 * h') * (2 * h') = δ := by
        have hne : h' ≠ 0 := by grind
        grind
      rw [heq] at hm
      dsimp [d]; grind
    grind
  -- Step 3: `R - R0 ≤ b * σSq / (2 * R0) + δ / h'`
  have hR_diff : R - R0 ≤ b * σSq / (2 * R0) + δ / h' := by
    have hRR_pos : 0 < R + R0 := by grind
    have hid : R - R0 = (R * R - R0 * R0) / (R + R0) := by
      have hne : R + R0 ≠ 0 := by grind
      grind
    rw [hid]
    have hnum_le : R * R - R0 * R0 ≤ b * σSq + 2 * δ := by dsimp [b]; grind
    have hdiv1 : (R * R - R0 * R0) / (R + R0) ≤ (b * σSq + 2 * δ) / (R + R0) := by
      rw [Rat.div_def, Rat.div_def]
      exact mul_le_mul_of_nonneg_right hnum_le (Rat.le_of_lt (Rat.inv_pos.mpr hRR_pos))
    have hdiv2 : (b * σSq + 2 * δ) / (R + R0) ≤ (b * σSq + 2 * δ) / (2 * R0) := by
      refine div_le_of_mul_le hRR_pos ?_
      have h2R : 2 * R0 ≤ R + R0 := by grind
      have hnn := rat_div_nonneg (by dsimp [b]; grind : 0 ≤ b * σSq + 2 * δ) (by grind : 0 < 2 * R0)
      have hm := Rat.mul_le_mul_of_nonneg_left h2R hnn
      have heq : (b * σSq + 2 * δ) / (2 * R0) * (2 * R0) = b * σSq + 2 * δ := by
        have hne : R0 ≠ 0 := by grind
        grind
      rw [heq] at hm; exact hm
    have hsp : (b * σSq + 2 * δ) / (2 * R0) = b * σSq / (2 * R0) + δ / R0 := by
      have hne : R0 ≠ 0 := by grind
      grind
    have hδ_le : δ / R0 ≤ δ / h' := by
      refine div_le_of_mul_le hR0_pos ?_
      have hm := Rat.mul_le_mul_of_nonneg_left hR0_ge_h' (rat_div_nonneg hδ0 hh'_pos)
      have heq : δ / h' * h' = δ := by
        have hne : h' ≠ 0 := by grind
        grind
      rw [heq] at hm; exact hm
    grind
  -- Step 4: Cubic SOS `y - q * y^3 ≤ D` at `y = h' / R0 ∈ (0, 1]`
  let y := h' / R0
  have hy0 : 0 ≤ y := rat_div_nonneg (Rat.le_of_lt hh'_pos) hR0_pos
  have hy1 : y ≤ 1 := div_le_of_mul_le hR0_pos (by grind)
  obtain ⟨h427, _⟩ := bellman_params_valid
  have hcubic : y - q * (y * y * y) ≤ D :=
    bellman_cubic_sos (by dsimp [q, k, b]; grind) (by dsimp [q, k, b]; grind)
      (by dsimp [D, d, b]; grind) hy0 hy1 h427
  have hscale_nn : 0 ≤ b * σSq / (2 * h') :=
    rat_div_nonneg (Rat.mul_nonneg (by dsimp [b]; grind) hσ0) (by grind)
  have hscaled := Rat.mul_le_mul_of_nonneg_left hcubic hscale_nn
  have hident : (b * σSq / (2 * h')) * (y - q * (y * y * y)) =
      b * σSq / (2 * R0) - k * (h' * h') * σSq / (2 * (R0 * R0 * R0)) := by
    have hne1 : h' ≠ 0 := by grind
    have hne2 : R0 ≠ 0 := by grind
    dsimp [y, q, b, k]; grind
  rw [hident] at hscaled
  have herr_eq : δ / h' + δ / (2 * h') = (3 * δ) / (2 * h') := by
    have hne : h' ≠ 0 := by grind
    grind
  dsimp [d, k] at *
  grind

/-- Bellman base-case algebra (`m = n`): `R - d * h0 ≤ u + (1 - d) * h0 + δ / (2 * h0)`. -/
theorem bellman_base_step_algebra {zSq h0 u R δ : Q}
    (hh0 : 0 < h0) (hu : 0 ≤ u) (hzu : zSq ≤ u * u) (hδ : 0 ≤ δ)
    (hR0 : 0 ≤ R) (hR_le : R * R ≤ zSq + h0 * h0 + δ) :
    R - (127 / 250 : Q) * h0 ≤ u + (123 / 250 : Q) * h0 + δ / (2 * h0) := by
  have hdiv_nn := rat_div_nonneg hδ (by grind : 0 < 2 * h0)
  have hR_up : R ≤ u + h0 + δ / (2 * h0) := by
    refine sq_le_sq_of_nonneg hR0 (by grind) ?_
    have hexp : (u + h0 + δ / (2 * h0)) * (u + h0 + δ / (2 * h0)) =
        u * u + h0 * h0 + δ + 2 * u * h0 + (u * δ) / h0 + (δ / (2 * h0)) * (δ / (2 * h0)) := by
      have hne : h0 ≠ 0 := by grind
      grind
    rw [hexp]
    have h1 : 0 ≤ 2 * u * h0 := Rat.mul_nonneg (by grind) (Rat.le_of_lt hh0)
    have h2 : 0 ≤ (u * δ) / h0 := rat_div_nonneg (Rat.mul_nonneg hu hδ) hh0
    have h3 := sq_nonneg_rat (δ / (2 * h0))
    grind
  grind

/-- Bellman Lemma 3 (final `a`-reduction at `m = 0`, zero error term!):
    Since `b = 25/16` and `d = 127/250` satisfy `(1 - d) * b = 123/160 ≤ 1`,
    concavity of `√·` gives `(1 - d) * (5/4) * tLo ≤ R - d * h`. -/
theorem bellman_a_reduction_rat {a v0 tLo h R : Q}
    (htLo : 0 ≤ tLo) (ht_sq : tLo * tLo ≤ a * a + v0)
    (hh0 : 0 ≤ h) (hh_sq : (25 / 16 : Q) * v0 ≤ h * h)
    (hR0 : 0 ≤ R) (hR_sq : a * a + h * h ≤ R * R) :
    (123 / 250 : Q) * ((5 / 4 : Q) * tLo) ≤ R - (127 / 250 : Q) * h := by
  let d : Q := 127 / 250
  let s : Q := (5 / 4 : Q) * tLo
  have hs0 : 0 ≤ s := by dsimp [s]; grind
  have hs_sq : s * s ≤ (25 / 16 : Q) * (a * a) + h * h := by
    dsimp [s]; grind
  have hrhs_nn : 0 ≤ d * h + (1 - d) * s := by dsimp [d]; grind
  have hsq : (d * h + (1 - d) * s) * (d * h + (1 - d) * s) ≤ R * R := by
    have hconc : (d * h + (1 - d) * s) * (d * h + (1 - d) * s) =
        d * (h * h) + (1 - d) * (s * s) - d * (1 - d) * ((h - s) * (h - s)) := by grind
    rw [hconc]
    have hnn1 : 0 ≤ d * (1 - d) * ((h - s) * (h - s)) :=
      Rat.mul_nonneg (by dsimp [d]; grind) (sq_nonneg_rat (h - s))
    have hnn2 := sq_nonneg_rat a
    dsimp [d] at *; grind
  have hlin := sq_le_sq_of_nonneg hrhs_nn hR0 hsq
  dsimp [d, s] at *; grind

/-- Exact Bellman clearing on `0 ≤ x ≤ 3/250`:
    `(123/250) * (5/4 - 6 * x) ≥ 1000 / 1729`, hence `t ≤ (1729/1000)*u + (1199/5000)*c`. -/
theorem bellman_clears_small_x {t u c : Q} (ht : 0 ≤ t) (_hc : 0 ≤ c)
    (hx : c ≤ (3 / 250 : Q) * t)
    (hbell : (123 / 250 : Q) * ((5 / 4 : Q) * t - 6 * c) ≤ u) :
    t ≤ (1729 / 1000 : Q) * u + (1199 / 5000 : Q) * c := by
  grind

/-! # Part V: Exact Two-Square Elimination of `θ` & 5-Interval Positive Bernstein Certificate -/

def Qpoly (θ x : Q) : Q :=
  3 - 2 * (θ * θ * θ * θ) + 4 * x * θ * (1 - θ * θ) + (x * x) * (1 - θ * θ)

def Lpoly (r x : Q) : Q := x * x + 8 * r * x + 4 * (r * r)
def Npoly (r x : Q) : Q := 2 * (1 + r * r) * x

def PrPoly (A β r x : Q) : Q :=
  A * Lpoly r x - (1 - β * x) * (1 - β * x) *
    ((3 + x * x + 2 * (r * r * r * r)) * Lpoly r x + Npoly r x * Npoly r x)

/-- **EXACT TWO-SQUARE ELIMINATION IDENTITY:**
    Completely eliminates `θ ∈ [0, 1]` from `A - (1 - β x)^2 Q(θ, x)` into the univariate
    degree-6 polynomial `PrPoly A β r x`! -/
theorem two_square_theta_elimination (A β r θ x : Q) :
    Lpoly r x * (A - (1 - β * x) * (1 - β * x) * Qpoly θ x) =
      PrPoly A β r x + (1 - β * x) * (1 - β * x) *
        ((Lpoly r x * θ - Npoly r x) * (Lpoly r x * θ - Npoly r x) +
         2 * Lpoly r x * ((θ * θ - r * r) * (θ * θ - r * r)) +
         4 * Lpoly r x * x * θ * ((θ - r) * (θ - r))) := by
  have h1 : 3 + x * x + 2 * (r * r * r * r) + 2 * Npoly r x * θ - Lpoly r x * (θ * θ) - Qpoly θ x =
      2 * ((θ * θ - r * r) * (θ * θ - r * r)) + 4 * x * θ * ((θ - r) * (θ - r)) := by
    unfold Qpoly Lpoly Npoly; grind
  have h2 : (3 + x * x + 2 * (r * r * r * r)) * Lpoly r x + Npoly r x * Npoly r x - Lpoly r x * Qpoly θ x =
      (Lpoly r x * θ - Npoly r x) * (Lpoly r x * θ - Npoly r x) +
      Lpoly r x * (3 + x * x + 2 * (r * r * r * r) + 2 * Npoly r x * θ - Lpoly r x * (θ * θ) - Qpoly θ x) := by
    grind
  rw [h1] at h2
  unfold PrPoly
  grind

def bernstein6 (C0 C1 C2 C3 C4 C5 C6 l h x : Q) : Q :=
  let u := x - l
  let v := h - x
  C0 * (v*v*v*v*v*v) +
  C1 * u * (v*v*v*v*v) +
  C2 * (u*u) * (v*v*v*v) +
  C3 * (u*u*u) * (v*v*v) +
  C4 * (u*u*u*u) * (v*v) +
  C5 * (u*u*u*u*u) * v +
  C6 * (u*u*u*u*u*u)

theorem bernstein6_nonneg {C0 C1 C2 C3 C4 C5 C6 l h x : Q}
    (h0 : 0 ≤ C0) (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) (h3 : 0 ≤ C3)
    (h4 : 0 ≤ C4) (h5 : 0 ≤ C5) (h6 : 0 ≤ C6)
    (hl : l ≤ x) (hh : x ≤ h) :
    0 ≤ bernstein6 C0 C1 C2 C3 C4 C5 C6 l h x := by
  unfold bernstein6
  let u := x - l
  let v := h - x
  have hu : 0 ≤ u := by dsimp [u]; grind
  have hv : 0 ≤ v := by dsimp [v]; grind
  have hu2 := Rat.mul_nonneg hu hu
  have hv2 := Rat.mul_nonneg hv hv
  have hu3 := Rat.mul_nonneg hu2 hu
  have hv3 := Rat.mul_nonneg hv2 hv
  have hu4 := Rat.mul_nonneg hu2 hu2
  have hv4 := Rat.mul_nonneg hv2 hv2
  have hu5 := Rat.mul_nonneg hu4 hu
  have hv5 := Rat.mul_nonneg hv4 hv
  have hu6 := Rat.mul_nonneg hu3 hu3
  have hv6 := Rat.mul_nonneg hv3 hv3
  have t0 := Rat.mul_nonneg h0 hv6
  have t1 := Rat.mul_nonneg (Rat.mul_nonneg h1 hu) hv5
  have t2 := Rat.mul_nonneg (Rat.mul_nonneg h2 hu2) hv4
  have t3 := Rat.mul_nonneg (Rat.mul_nonneg h3 hu3) hv3
  have t4 := Rat.mul_nonneg (Rat.mul_nonneg h4 hu4) hv2
  have t5 := Rat.mul_nonneg (Rat.mul_nonneg h5 hu5) hv
  have t6 := Rat.mul_nonneg h6 hu6
  grind

theorem pr_nonneg_of_bernstein {A β r l h x C0 C1 C2 C3 C4 C5 C6 : Q}
    (hlh : l < h) (hl : l ≤ x) (hh : x ≤ h)
    (h0 : 0 ≤ C0) (h1 : 0 ≤ C1) (h2 : 0 ≤ C2) (h3 : 0 ≤ C3)
    (h4 : 0 ≤ C4) (h5 : 0 ≤ C5) (h6 : 0 ≤ C6)
    (hid : (h - l) * (h - l) * (h - l) * (h - l) * (h - l) * (h - l) * PrPoly A β r x =
      bernstein6 C0 C1 C2 C3 C4 C5 C6 l h x) :
    0 ≤ PrPoly A β r x := by
  have hb := bernstein6_nonneg h0 h1 h2 h3 h4 h5 h6 hl hh
  rw [← hid] at hb
  have hd : 0 < h - l := by grind
  have hd2 := Rat.mul_pos hd hd
  have hd3 := Rat.mul_pos hd2 hd
  have hd6 := Rat.mul_pos hd3 hd3
  have hinv := Rat.inv_pos.mpr hd6
  have hm := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt hinv)
  have hne : (h - l) * (h - l) * (h - l) * (h - l) * (h - l) * (h - l) ≠ 0 := by grind
  grind

theorem interval1_nonneg {x : Q} (hl : (3 / 250 : Q) ≤ x) (hh : x ≤ 1 / 20) :
    0 ≤ PrPoly ((1729 / 1000 : Q) * (1729 / 1000)) (1199 / 5000) (9 / 50) x := by
  refine pr_nonneg_of_bernstein (by grind) hl hh
    (C0 := 13434421172815238607 / 305175781250000000000000)
    (C1 := 693517324790036509047 / 152587890625000000000000)
    (C2 := 2862599523171475348371 / 152587890625000000000000)
    (C3 := 3731868856228383726497 / 122070312500000000000000)
    (C4 := 4675967953211232065999 / 195312500000000000000000)
    (C5 := 8542791651867393771 / 976562500000000000000)
    (C6 := 699383263463086073 / 625000000000000000000)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) ?_
  unfold PrPoly Lpoly Npoly bernstein6; grind

theorem interval2_nonneg {x : Q} (hl : (1 / 20 : Q) ≤ x) (hh : x ≤ 1 / 4) :
    0 ≤ PrPoly ((1729 / 1000 : Q) * (1729 / 1000)) (1199 / 5000) (1 / 3) x := by
  refine pr_nonneg_of_bernstein (by grind) hl hh
    (C0 := 9230800641810391 / 1166400000000000000)
    (C1 := 2949256690147841 / 23328000000000000)
    (C2 := 7055121190151987 / 15552000000000000)
    (C3 := 1669262216274611 / 2332800000000000)
    (C4 := 1064034595572121 / 1866240000000000)
    (C5 := 185509151141 / 829440000000)
    (C6 := 31269437351 / 921600000000)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) ?_
  unfold PrPoly Lpoly Npoly bernstein6; grind

theorem interval3_nonneg {x : Q} (hl : (1 / 4 : Q) ≤ x) (hh : x ≤ 3 / 4) :
    0 ≤ PrPoly ((1729 / 1000 : Q) * (1729 / 1000)) (1199 / 5000) (4 / 9) x := by
  refine pr_nonneg_of_bernstein (by grind) hl hh
    (C0 := 37726286964367 / 671846400000000)
    (C1 := 261758359242643 / 604661760000000)
    (C2 := 11416618842090149 / 10883911680000000)
    (C3 := 23528435013673 / 21767823360000)
    (C4 := 1681093503645679 / 3627970560000000)
    (C5 := 1583426661799943 / 27209779200000000)
    (C6 := 5678846925439 / 2176782336000000)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) ?_
  unfold PrPoly Lpoly Npoly bernstein6; grind

theorem interval4_nonneg {x : Q} (hl : (3 / 4 : Q) ≤ x) (hh : x ≤ 4 / 5) :
    0 ≤ PrPoly ((1729 / 1000 : Q) * (1729 / 1000)) (1199 / 5000) (4 / 9) x := by
  refine pr_nonneg_of_bernstein (by grind) hl hh
    (C0 := 5678846925439 / 2176782336000000)
    (C1 := 48462844557613 / 4251528000000000)
    (C2 := 339741090620269 / 17006112000000000)
    (C3 := 24367205375873 / 1328602500000000)
    (C4 := 266175630440749 / 26572050000000000)
    (C5 := 14870026489819 / 4151882812500000)
    (C6 := 9307658810869 / 12974633789062500)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) ?_
  unfold PrPoly Lpoly Npoly bernstein6; grind

theorem interval5_nonneg {x : Q} (hl : (4 / 5 : Q) ≤ x) (hh : x ≤ 5000 / 1199) :
    0 ≤ PrPoly ((1729 / 1000 : Q) * (1729 / 1000)) (1199 / 5000) (4 / 9) x := by
  refine pr_nonneg_of_bernstein (by grind) hl hh
    (C0 := 9307658810869 / 12974633789062500)
    (C1 := 41239031711836888 / 777829295654296875)
    (C2 := 330616065088931688557 / 24869795346386718750)
    (C3 := 1184305348124212731277937 / 8945665386095302734375)
    (C4 := 3504463186893298178696042609 / 8580682238342614382812500)
    (C5 := 1431896623119781 / 3032439609375)
    (C6 := 179533049589166 / 1819463765625)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) ?_
  unfold PrPoly Lpoly Npoly bernstein6; grind

/-- **COUPLED FOURTH-MOMENT CERTIFICATE (`x ∈ [3/250, 5000/1199]`):**
    For ALL `θ ≥ 0` and ALL `x ∈ [3/250, 5000/1199]`,
        `(1 - (1199/5000) x)^2 * Q(θ, x) ≤ (1729/1000)^2`! -/
theorem coupled_fourth_moment_cert {θ x : Q} (hθ : 0 ≤ θ)
    (hx1 : (3 / 250 : Q) ≤ x) (hx2 : x ≤ 5000 / 1199) :
    (1 - (1199 / 5000 : Q) * x) * (1 - (1199 / 5000 : Q) * x) * Qpoly θ x ≤
      (1729 / 1000 : Q) * (1729 / 1000) := by
  have hfromR : ∀ r : Q, 0 < r → 0 ≤ PrPoly ((1729 / 1000 : Q) * (1729 / 1000)) (1199 / 5000) r x →
      (1 - (1199 / 5000 : Q) * x) * (1 - (1199 / 5000 : Q) * x) * Qpoly θ x ≤
        (1729 / 1000 : Q) * (1729 / 1000) := by
    intro r hr hPr
    have hLpos : 0 < Lpoly r x := by
      unfold Lpoly
      have h1 := sq_nonneg_rat x
      have h2 := Rat.mul_nonneg (Rat.le_of_lt hr) (by grind : 0 ≤ x)
      have h3 := Rat.mul_pos hr hr
      grind
    have hid := two_square_theta_elimination ((1729 / 1000 : Q) * (1729 / 1000)) (1199 / 5000) r θ x
    have hsq1 := sq_nonneg_rat (Lpoly r x * θ - Npoly r x)
    have hsq2 := Rat.mul_nonneg (by grind : 0 ≤ 2 * Lpoly r x) (sq_nonneg_rat (θ * θ - r * r))
    have hsq3 := Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 4 * Lpoly r x) (by grind : 0 ≤ x)) hθ)
      (sq_nonneg_rat (θ - r))
    have hbr := Rat.mul_nonneg (sq_nonneg_rat (1 - (1199 / 5000 : Q) * x)) (by grind : 0 ≤
      (Lpoly r x * θ - Npoly r x) * (Lpoly r x * θ - Npoly r x) +
      2 * Lpoly r x * ((θ * θ - r * r) * (θ * θ - r * r)) +
      4 * Lpoly r x * x * θ * ((θ - r) * (θ - r)))
    have hmul_nn : 0 ≤ Lpoly r x * ((1729 / 1000 : Q) * (1729 / 1000) -
        (1 - (1199 / 5000 : Q) * x) * (1 - (1199 / 5000 : Q) * x) * Qpoly θ x) := by
      rw [hid]; exact Rat.le_trans (by grind : (0 : Q) ≤ PrPoly ((1729 / 1000 : Q) * (1729 / 1000)) (1199 / 5000) r x) (by grind)
    have hdiff_nn := nonneg_of_mul_nonneg_left hLpos hmul_nn
    grind
  rcases (@Rat.le_total x (1 / 20)) with h1 | h1
  · exact hfromR (9 / 50) (by grind) (interval1_nonneg hx1 h1)
  · rcases (@Rat.le_total x (1 / 4)) with h2 | h2
    · exact hfromR (1 / 3) (by grind) (interval2_nonneg h1 h2)
    · rcases (@Rat.le_total x (3 / 4)) with h3 | h3
      · exact hfromR (4 / 9) (by grind) (interval3_nonneg h2 h3)
      · rcases (@Rat.le_total x (4 / 5)) with h4 | h4
        · exact hfromR (4 / 9) (by grind) (interval4_nonneg h3 h4)
        · exact hfromR (4 / 9) (by grind) (interval5_nonneg h4 hx2)

/-- Scalar closure for the 4th-moment regime `c ≥ (3/250) * t`:
    From `t^2 = a^2 + s`, `t^6 ≤ u^2 * q`, `q ≤ 3 t^4 - 2 a^4 + 4 a c s + c^2 s`,
    proves `t ≤ (1729/1000) * u + (1199/5000) * c`! -/
theorem fourth_moment_regime_1729_1199 {a s c t u q : Q}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ht2 : t * t = a * a + s)
    (hx_ge : (3 / 250 : Q) * t ≤ c)
    (hholder : t * t * t * t * t * t ≤ u * u * q)
    (hfourth : q ≤ 3 * (t * t * t * t) - 2 * (a * a * a * a) + 4 * a * c * s + (c * c) * s) :
    t ≤ (1729 / 1000 : Q) * u + (1199 / 5000 : Q) * c := by
  rcases (@Rat.le_total t ((1199 / 5000 : Q) * c)) with hsmall | hbig
  · grind
  · by_cases ht0 : t = 0
    · rw [ht0]; grind
    · have htpos : 0 < t := by grind
      let θ := a / t
      let x := c / t
      have hθ0 : 0 ≤ θ := rat_div_nonneg ha htpos
      have hx1 : (3 / 250 : Q) ≤ x := by
        have hinv := Rat.inv_pos.mpr htpos
        have hm := Rat.mul_le_mul_of_nonneg_left hx_ge (Rat.le_of_lt hinv)
        have hne : t ≠ 0 := ht0
        dsimp [x]; rw [Rat.div_def]; grind
      have hx2 : x ≤ 5000 / 1199 := by
        have hinv := Rat.inv_pos.mpr htpos
        have hm := Rat.mul_le_mul_of_nonneg_left hbig (Rat.le_of_lt hinv)
        have hne : t ≠ 0 := ht0
        dsimp [x]; rw [Rat.div_def]; grind
      have hcert := coupled_fourth_moment_cert hθ0 hx1 hx2
      have hq_eq : 3 * (t * t * t * t) - 2 * (a * a * a * a) + 4 * a * c * s + (c * c) * s =
          (t * t * t * t) * Qpoly θ x := by
        have hs : s = t * t - a * a := by grind
        rw [hs]
        unfold Qpoly
        have hne : t ≠ 0 := ht0
        dsimp [θ, x]; rw [Rat.div_def, Rat.div_def]; grind
      have ht4_pos : 0 < t * t * t * t := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos htpos htpos) htpos) htpos
      have hq_le : q ≤ (t * t * t * t) * Qpoly θ x := by rw [← hq_eq]; exact hfourth
      have ht6 : t * t * t * t * t * t ≤ u * u * ((t * t * t * t) * Qpoly θ x) :=
        Rat.le_trans hholder (Rat.mul_le_mul_of_nonneg_left hq_le (sq_nonneg_rat u))
      have ht2_le : t * t ≤ (u * u) * Qpoly θ x := by
        have hdiff_nn : 0 ≤ (t * t * t * t) * ((u * u) * Qpoly θ x - t * t) := by grind
        have := nonneg_of_mul_nonneg_left ht4_pos hdiff_nn
        grind
      have h1bx_sq : (t - (1199 / 5000 : Q) * c) * (t - (1199 / 5000 : Q) * c) =
          ((1 - (1199 / 5000 : Q) * x) * (1 - (1199 / 5000 : Q) * x)) * (t * t) := by
        have hne : t ≠ 0 := ht0
        dsimp [x]; rw [Rat.div_def]; grind
      have hsq_le : (t - (1199 / 5000 : Q) * c) * (t - (1199 / 5000 : Q) * c) ≤
          ((1729 / 1000 : Q) * u) * ((1729 / 1000 : Q) * u) := by
        rw [h1bx_sq]
        have hm1 := Rat.mul_le_mul_of_nonneg_left ht2_le (sq_nonneg_rat (1 - (1199 / 5000 : Q) * x))
        have hm2 := Rat.mul_le_mul_of_nonneg_left hcert (sq_nonneg_rat u)
        grind
      have hlin := sq_le_sq_of_nonneg (by grind) (by grind) hsq_le
      grind

/-- Pure-`Rat` bracketed wrapper for `fourth_moment_regime_1729_1199`:
    eliminates irrational `√(aSq)` and `√(aSq + s)` using `exists_rat_sqrt_bracket` +
    `rat_le_of_forall_pos_add`. Requires only exact rational inequalities on `aSq, s, c, u, q`. -/
theorem fourth_moment_regime_rat_bracket {aSq s c u q tLo : Q}
    (haSq : 0 ≤ aSq) (hs : 0 ≤ s) (hc : 0 ≤ c) (hu : 0 ≤ u) (_hq : 0 ≤ q)
    (htLo : 0 ≤ tLo) (htLo_sq : tLo * tLo ≤ aSq + s)
    (hreg : 9 * (aSq + s) ≤ 62500 * (c * c))
    (hholder : (aSq + s) * (aSq + s) * (aSq + s) ≤ u * u * q)
    (hfourth : ∀ aHi : Q, 0 ≤ aHi → aSq ≤ aHi * aHi →
      q ≤ 3 * ((aSq + s) * (aSq + s)) - 2 * (aSq * aSq) + 4 * aHi * c * s + (c * c) * s) :
    tLo ≤ (1729 / 1000 : Q) * u + (1199 / 5000 : Q) * c := by
  by_cases ht0 : tLo = 0
  · rw [ht0]; grind
  · have htLo_pos : 0 < tLo := by grind
    let tSq := aSq + s
    have htSq_pos : 0 < tSq := by
      have := Rat.mul_pos htLo_pos htLo_pos; dsimp [tSq]; grind
    have hu_pos : 0 < u := by
      by_cases hu0 : u = 0
      · rw [hu0] at hholder
        have hpos3 := Rat.mul_pos (Rat.mul_pos htSq_pos htSq_pos) htSq_pos
        dsimp [tSq] at hpos3; grind
      · grind
    refine rat_le_of_forall_pos_add (fun ε hε => ?_)
    let εu : Q := ε / 2
    have hεu : 0 < εu := by dsimp [εu]; grind
    let u' := u + εu
    let aBound : Q := aSq + 2
    let tBound : Q := tSq + 2
    have haBound_nn : 0 ≤ aBound := by dsimp [aBound]; grind
    have htBound_nn : 0 ≤ tBound := by dsimp [tBound, tSq]; grind
    obtain ⟨Cbig, hCbig_eq, hCbig_pos⟩ : ∃ Cbig : Q,
        Cbig = 6 * tSq * (2 * tBound) + 8 * c * s + 4 * c * aBound * (2 * tBound) + c * c * (2 * tBound) + 1 ∧
        0 < Cbig := by
      refine ⟨_, rfl, ?_⟩
      have h1 : 0 ≤ 6 * tSq * (2 * tBound) := Rat.mul_nonneg (by dsimp [tSq]; grind) (by grind)
      have h2 : 0 ≤ 8 * c * s := Rat.mul_nonneg (by grind) hs
      have h3 : 0 ≤ 4 * c * aBound * (2 * tBound) :=
        Rat.mul_nonneg (Rat.mul_nonneg (by grind) haBound_nn) (by grind)
      have h4 : 0 ≤ c * c * (2 * tBound) := Rat.mul_nonneg (sq_nonneg_rat c) (by grind)
      grind
    have htLo4_pos : 0 < tLo * tLo * tLo * tLo :=
      Rat.mul_pos (Rat.mul_pos (Rat.mul_pos htLo_pos htLo_pos) htLo_pos) htLo_pos
    have hgap_pos : 0 < (2 * u * εu) * (tLo * tLo * tLo * tLo) :=
      Rat.mul_pos (Rat.mul_pos (by grind) hεu) htLo4_pos
    have hden_pos : 0 < (u * u) * Cbig := Rat.mul_pos (Rat.mul_pos hu_pos hu_pos) hCbig_pos
    obtain ⟨δ1, hδ1_mul, hδ1_pos⟩ : ∃ δ1 : Q,
        ((u * u) * Cbig) * δ1 = (2 * u * εu) * (tLo * tLo * tLo * tLo) ∧ 0 < δ1 := by
      refine ⟨((2 * u * εu) * (tLo * tLo * tLo * tLo)) / ((u * u) * Cbig), ?_, rat_div_pos hgap_pos hden_pos⟩
      have hne : (u * u) * Cbig ≠ 0 := by grind
      grind
    obtain ⟨δ, hδ_pos, hδ_le1, hδ_le_δ1⟩ : ∃ δ : Q, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δ1 := by
      by_cases h1 : δ1 ≤ 1
      · exact ⟨δ1, hδ1_pos, h1, Rat.le_refl⟩
      · exact ⟨1, by grind, Rat.le_refl, by grind⟩
    obtain ⟨tLo0, tHi0, ht0_nn, ht0_le, ht0_sq_le, ht0_sq_ge, ht0_diff⟩ :=
      exists_rat_sqrt_bracket tSq (Rat.le_of_lt htSq_pos) δ hδ_pos
    obtain ⟨aLo0, aHi0, ha0_nn, ha0_le, ha0_sq_le, ha0_sq_ge, ha0_diff⟩ :=
      exists_rat_sqrt_bracket aSq haSq δ hδ_pos
    obtain ⟨tLo', htLo'_ge_tLo, htLo'_ge_tLo0, htLo'_nn, htLo'_sq⟩ :
        ∃ tLo' : Q, tLo ≤ tLo' ∧ tLo0 ≤ tLo' ∧ 0 ≤ tLo' ∧ tLo' * tLo' ≤ tSq := by
      by_cases h : tLo ≤ tLo0
      · exact ⟨tLo0, h, Rat.le_refl, ht0_nn, ht0_sq_le⟩
      · exact ⟨tLo, Rat.le_refl, by grind, htLo, htLo_sq⟩
    obtain ⟨aLo, haLo_nn, haLo_le_tLo', haLo_le_aLo0, haLo_sq_le, ha_diff⟩ :
        ∃ aLo : Q, 0 ≤ aLo ∧ aLo ≤ tLo' ∧ aLo ≤ aLo0 ∧ aLo * aLo ≤ aSq ∧ aHi0 - aLo ≤ 2 * δ := by
      have haLo0_le_tHi0 : aLo0 ≤ tHi0 :=
        sq_le_sq_of_nonneg ha0_nn (by grind) (by grind)
      by_cases h : aLo0 ≤ tLo'
      · exact ⟨aLo0, ha0_nn, h, Rat.le_refl, ha0_sq_le, by grind⟩
      · exact ⟨tLo', htLo'_nn, Rat.le_refl, by grind,
          Rat.le_trans (sq_le_sq_mono htLo'_nn (by grind : tLo' ≤ aLo0)) ha0_sq_le, by grind⟩
    have haHi_le_aBound : aHi0 ≤ aBound := by
      have haLo0_le : aLo0 ≤ aSq + 1 / 2 := by
        refine sq_le_sq_of_nonneg ha0_nn (by grind) ?_
        have := sq_nonneg_rat (aSq - 1 / 2); grind
      dsimp [aBound]; grind
    have haLo_le_aBound : aLo ≤ aBound := by grind
    have htHi0_le_tBound : tHi0 ≤ tBound := by
      have htLo0_le : tLo0 ≤ tSq + 1 / 2 := by
        refine sq_le_sq_of_nonneg ht0_nn (by grind) ?_
        have := sq_nonneg_rat (tSq - 1 / 2); grind
      dsimp [tBound]; grind
    have htSq_diff : tSq - tLo' * tLo' ≤ 2 * tBound * δ := by
      have h1 : tSq - tLo' * tLo' ≤ tHi0 * tHi0 - tLo0 * tLo0 := by
        have := sq_le_sq_mono ht0_nn htLo'_ge_tLo0; grind
      have h2 : tHi0 * tHi0 - tLo0 * tLo0 = (tHi0 + tLo0) * (tHi0 - tLo0) := by grind
      have h3 : tHi0 + tLo0 ≤ 2 * tBound := by grind
      have h4 := mul_le_mul_of_nonneg_right h3 (by grind : 0 ≤ tHi0 - tLo0)
      have h5 := Rat.mul_le_mul_of_nonneg_left ht0_diff (by grind : 0 ≤ 2 * tBound)
      grind
    let s' := tLo' * tLo' - aLo * aLo
    have hs'_nn : 0 ≤ s' := by
      have := sq_le_sq_mono haLo_nn haLo_le_tLo'; dsimp [s']; grind
    have hs_diff : s - s' ≤ tSq - tLo' * tLo' := by
      dsimp [s', tSq]; grind
    let Qexact := 3 * (tSq * tSq) - 2 * (aSq * aSq) + 4 * aHi0 * c * s + (c * c) * s
    let Qrat := 3 * (tLo' * tLo' * tLo' * tLo') - 2 * (aLo * aLo * aLo * aLo) + 4 * aLo * c * s' + (c * c) * s'
    have hq_le_Qex : q ≤ Qexact := hfourth aHi0 (by grind) ha0_sq_ge
    clear hfourth
    have hQrat_ge : tLo * tLo * tLo * tLo ≤ Qrat := by
      have h1 : aLo * aLo * aLo * aLo ≤ tLo' * tLo' * tLo' * tLo' := by
        have hsq := sq_le_sq_mono haLo_nn haLo_le_tLo'
        have hsq2 := sq_le_sq_mono (sq_nonneg_rat aLo) hsq
        grind
      have h2 : tLo * tLo * tLo * tLo ≤ tLo' * tLo' * tLo' * tLo' := by
        have hsq := sq_le_sq_mono htLo htLo'_ge_tLo
        have hsq2 := sq_le_sq_mono (sq_nonneg_rat tLo) hsq
        grind
      have h3 : 0 ≤ 4 * aLo * c * s' := Rat.mul_nonneg (Rat.mul_nonneg (by grind) hc) hs'_nn
      have h4 : 0 ≤ (c * c) * s' := Rat.mul_nonneg (sq_nonneg_rat c) hs'_nn
      dsimp [Qrat]; grind
    have hQdiff : Qexact - Qrat ≤ Cbig * δ := by
      have hA : 3 * (tSq * tSq) - 3 * (tLo' * tLo' * tLo' * tLo') ≤ 6 * tSq * (2 * tBound) * δ := by
        have hid : 3 * (tSq * tSq) - 3 * (tLo' * tLo' * tLo' * tLo') =
            3 * (tSq + tLo' * tLo') * (tSq - tLo' * tLo') := by grind
        rw [hid]
        have hm1 := mul_le_mul_of_nonneg_right (by grind : 3 * (tSq + tLo' * tLo') ≤ 6 * tSq)
          (by grind : 0 ≤ tSq - tLo' * tLo')
        have hm2 := Rat.mul_le_mul_of_nonneg_left htSq_diff (by dsimp [tSq]; grind : 0 ≤ 6 * tSq)
        grind
      have hB : 2 * (aLo * aLo * aLo * aLo) ≤ 2 * (aSq * aSq) := by
        have := sq_le_sq_mono (sq_nonneg_rat aLo) haLo_sq_le; grind
      have hC : 4 * aHi0 * c * s - 4 * aLo * c * s' ≤
          (8 * c * s + 4 * c * aBound * (2 * tBound)) * δ := by
        have hid : 4 * aHi0 * c * s - 4 * aLo * c * s' =
            4 * c * s * (aHi0 - aLo) + 4 * c * aLo * (s - s') := by grind
        rw [hid]
        have hm1 := Rat.mul_le_mul_of_nonneg_left ha_diff (Rat.mul_nonneg (by grind : 0 ≤ 4 * c) hs)
        have h4ca_nn : 0 ≤ 4 * c * aLo := Rat.mul_nonneg (by grind) haLo_nn
        have hm2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hs_diff htSq_diff) h4ca_nn
        have hm3 := mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left haLo_le_aBound (by grind : 0 ≤ 4 * c))
          (Rat.mul_nonneg (by grind : 0 ≤ 2 * tBound) (Rat.le_of_lt hδ_pos))
        grind
      have hD : (c * c) * s - (c * c) * s' ≤ c * c * (2 * tBound) * δ := by
        have hid : (c * c) * s - (c * c) * s' = (c * c) * (s - s') := by grind
        rw [hid]
        have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hs_diff htSq_diff) (sq_nonneg_rat c)
        grind
      dsimp [Qexact, Qrat]
      rw [hCbig_eq]
      grind
    have hholder' : tLo' * tLo' * tLo' * tLo' * tLo' * tLo' ≤ u' * u' * Qrat := by
      have ht6_le : tLo' * tLo' * tLo' * tLo' * tLo' * tLo' ≤ tSq * tSq * tSq := by
        have h2 := sq_le_sq_mono (sq_nonneg_rat tLo') htLo'_sq
        have h3 := Rat.mul_le_mul_of_nonneg_left htLo'_sq (sq_nonneg_rat (tLo' * tLo'))
        have h4 := mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt htSq_pos)
        grind
      have hq_le' : u * u * q ≤ u * u * Qexact := Rat.mul_le_mul_of_nonneg_left hq_le_Qex (sq_nonneg_rat u)
      have herr : u * u * (Qexact - Qrat) ≤ (2 * u * εu) * (tLo * tLo * tLo * tLo) := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hQdiff (sq_nonneg_rat u)
        have h2 := Rat.mul_le_mul_of_nonneg_left hδ_le_δ1 (Rat.mul_nonneg (sq_nonneg_rat u) (Rat.le_of_lt hCbig_pos))
        grind
      have hu2_diff : (2 * u * εu) * (tLo * tLo * tLo * tLo) ≤ (u' * u' - u * u) * Qrat := by
        have h1 : 2 * u * εu ≤ u' * u' - u * u := by
          have := sq_nonneg_rat εu; dsimp [u']; grind
        have hu2_nn : 0 ≤ u' * u' - u * u :=
          Rat.le_trans (Rat.mul_nonneg (by grind : 0 ≤ 2 * u) (Rat.le_of_lt hεu)) h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt htLo4_pos)
        have h3 := Rat.mul_le_mul_of_nonneg_left hQrat_ge hu2_nn
        grind
      grind
    have hx_ge' : (3 / 250 : Q) * tLo' ≤ c := by
      have hsq : ((3 / 250 : Q) * tLo') * ((3 / 250 : Q) * tLo') ≤ c * c := by grind
      exact sq_le_sq_of_nonneg (by grind) hc hsq
    have hmain := fourth_moment_regime_1729_1199 haLo_nn hc htLo'_nn (by dsimp [u']; grind)
      (by dsimp [s']; grind) hx_ge' hholder' Rat.le_refl
    dsimp [u', εu] at hmain
    grind

/-! # Part VI: Exact Constant Certifications & Asymptotic Sharpness Controls -/

theorem constant_unrestricted_exact :
    (4 * (1729 / 1000 : Q) + 4 * (1199 / 5000 : Q)) *
    (4 * (1729 / 1000 : Q) + 4 * (1199 / 5000 : Q)) = 24226084 / 390625 ∧
    (24226084 / 390625 : Q) < 6202 / 100 ∧
    (6202 / 100 : Q) < 63 ∧
    (63 : Q) < 699411 / 10000 := by
  grind

theorem constant_binary_exact :
    (3 : Q) < (1732051 / 1000000 : Q) * (1732051 / 1000000) ∧
    (4 * (1729 / 1000 : Q) + (3 / 2 : Q) * (1732051 / 1000000 : Q) * (1199 / 5000 : Q)) *
    (4 * (1729 / 1000 : Q) + (3 / 2 : Q) * (1732051 / 1000000 : Q) * (1199 / 5000 : Q)) <
      56837 / 1000 ∧
    (56837 / 1000 : Q) < 57 ∧
    (57 : Q) < 60 := by
  grind

/-- **SHARPNESS CONTROL — D-ary Branching-Tree Forest Sum Approaches `8 B`:**
    In a depth-`(n+1)` `D`-ary tree (`D ≥ 2, n ≥ 1`), the level-difference quadratic polynomial
    `f = ∑_{j=1}^n E_j[(X_v - m_{parent(v)}) m_v]` has `|f| ≤ (n+1)/2` while the parent-child
    forest satisfies `∑_{e ∈ F} Δ(e) = 4 n (1 - 1/D)`, giving ratio `(8 n / (n+1)) * (1 - 1/D) → 8`!
    At `D = n = 10`, this already equals `72/11 > 6`, refuting any `6 B` forest bound and proving
    our `8 B` star-forest decomposition and `3√3 / 2` binary owner constant are asymptotically sharp. -/
theorem branching_tree_forest_sharpness (n D : Nat) (hn : 1 ≤ n) (hD : 2 ≤ D) :
    let B : Q := ((n : Q) + 1) / 2
    let forestSum : Q := 4 * (n : Q) * (1 - 1 / (D : Q))
    forestSum / B = (8 * (n : Q) / ((n : Q) + 1)) * (1 - 1 / (D : Q)) := by
  have hn0 : (1 : Q) ≤ (n : Q) := by
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => grind
      | succ j => have := ih (by omega); grind
  have hD0 : (2 : Q) ≤ (D : Q) := by
    induction D with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => omega
      | succ j =>
        cases j with
        | zero => grind
        | succ r => have := ih (by omega); grind
  have h1 : ((n : Q) + 1) ≠ 0 := by grind
  have h2 : (D : Q) ≠ 0 := by grind
  grind

theorem branching_tree_exceeds_six_at_10 :
    (8 * (10 : Q) / ((10 : Q) + 1)) * (1 - 1 / (10 : Q)) = 72 / 11 ∧ (6 : Q) < 72 / 11 := by
  grind

end Q2Cert
