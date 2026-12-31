import Eim1Cert.BurstRates
import Eim1Cert.Det
/-!
# The matrix behind the price of a burst

`A` is the shift of size `B` whose last row is `(1, 2, ..., 2)/(B-1)`, and `M = I + 2A + ... + B A^(B-1)`.
For `B ≥ 3` these have fractions, so `A` is multiplied by `B-1` and `M` by `(B-1)^(B-1)`.
-/
namespace Eim1.Burst
open Eim1

/-- `(B-1) A`. -/
def scaledA (B i j : Nat) : Int :=
  if i + 1 < B then (if j = i + 1 then (B : Int) - 1 else 0) else (if j = 0 then 1 else 2)
def mmul (n : Nat) (X Y : Mat) : Mat := fun i j => isum n fun k => X i k * Y k j
def mpow (n : Nat) (X : Mat) : Nat → Mat
  | 0 => ident
  | k + 1 => mmul n X (mpow n X k)
/-- `(B-1)^(B-1) M`, straight from the definition. -/
def scaledM (B : Nat) : Mat := fun i j =>
  isum B fun k => (k + 1 : Int) * ((B : Int) - 1) ^ (B - 1 - k) * mpow B (scaledA B) k i j
/-- The recurrence `S_0 = B I`, `S_(k+1) = (B-1-k) I + A S_k`, scaled. It ends at `M`. -/
def horner (B : Nat) : Nat → Mat
  | 0 => fun i j => (B : Int) * ident i j
  | k + 1 => fun i j => ((B - 1 - k : Nat) : Int) * ((B : Int) - 1) ^ (k + 1) * ident i j + mmul B (scaledA B) (horner B k) i j

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, t => t n && allBelow n t
theorem allBelow_out {t : Nat → Bool} : ∀ {n}, allBelow n t = true → ∀ i, i < n → t i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    by_cases e : i = n
    · rw [e]; exact h1
    · exact allBelow_out h2 i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) e)
def agree (n : Nat) (X Y : Mat) : Bool := allBelow n fun i => allBelow n fun j => decide (X i j = Y i j)
theorem agree_out {n X Y} (h : agree n X Y = true) (i j : Nat) (hi : i < n) (hj : j < n) : X i j = Y i j :=
  of_decide_eq_true (allBelow_out (allBelow_out h i hi) j hj)

/-- The recurrence gives the matrix for `B = 2, ..., 6`. -/
theorem recurrence : agree 2 (horner 2 1) (scaledM 2) && agree 3 (horner 3 2) (scaledM 3) &&
    agree 4 (horner 4 3) (scaledM 4) && agree 5 (horner 5 4) (scaledM 5) && agree 6 (horner 6 5) (scaledM 6) = true := by
  decide +kernel

/-- **The powers of `x` form an eigenvector.** All rows but the last multiply by `x` exactly. -/
theorem eigen_shift (B i : Nat) (x : Int) (h : i + 1 < B) :
    isum B (fun j => scaledA B i j * x ^ j) = ((B : Int) - 1) * (x * x ^ i) := by
  rw [isum_one (k := i + 1) B h]
  · unfold scaledA; simp only [h, ↓reduceIte]; rw [Int.pow_succ, Int.mul_comm (x ^ i)]
  · intro j _ hj; unfold scaledA; simp only [h, hj, ↓reduceIte, Int.zero_mul]

theorem last_sum (x : Int) : ∀ B, isum (B + 1) (fun j => (if j = 0 then 1 else 2) * x ^ j) = 2 * G B x 1 + 1
  | 0 => by show 0 + (1 : Int) * x ^ 0 = 2 * 0 + 1; rw [Int.pow_zero]; rfl
  | B + 1 => by
    show isum (B + 1) _ + _ = _
    rw [last_sum x B]
    simp only [G, Nat.succ_ne_zero, ↓reduceIte]
    generalize G B x 1 = g; generalize x ^ (B + 1) = p
    ring_int [g, p]

/-- The last row multiplies by `x` up to `H(x)`, so exactly when `x` is the critical point. -/
theorem eigen_last (B : Nat) (x : Int) :
    isum (B + 1) (fun j => scaledA (B + 1) B j * x ^ j) = (B : Int) * x ^ (B + 1) - H (B + 1) x 1 := by
  have e : isum (B + 1) (fun j => scaledA (B + 1) B j * x ^ j) = isum (B + 1) (fun j => (if j = 0 then 1 else 2) * x ^ j) :=
    isum_congr _ fun j _ => by unfold scaledA; simp only [Nat.lt_irrefl, ↓reduceIte]
  rw [e, last_sum]
  unfold H; simp only [G]
  rw [Int.one_pow, Int.natCast_add, Int.natCast_one]
  generalize G B x 1 = g; generalize x ^ (B + 1) = p; generalize (B : Int) = b
  ring_int [g, p, b]

/-! ### Characteristic polynomials -/

abbrev P := List Int
def ev : P → Int → Int
  | [], _ => 0
  | a :: p, z => a + z * ev p z
def padd : P → P → P
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q
def pscale (c : Int) : P → P
  | [] => []
  | a :: p => c * a :: pscale c p
def pmul : P → P → P
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

theorem ev_padd (z : Int) : ∀ p q, ev (padd p q) z = ev p z + ev q z
  | [], q => (Int.zero_add _).symm
  | a :: p, [] => (Int.add_zero _).symm
  | a :: p, b :: q => by
    simp only [padd, ev]; rw [ev_padd z p q]
    generalize ev p z = x; generalize ev q z = y; ring_int [a, b, x, y, z]
theorem ev_pscale (c z : Int) : ∀ p, ev (pscale c p) z = c * ev p z
  | [] => (Int.mul_zero c).symm
  | a :: p => by simp only [pscale, ev]; rw [ev_pscale c z p, Int.mul_add, Int.mul_left_comm]
theorem ev_pmul (z : Int) : ∀ p q, ev (pmul p q) z = ev p z * ev q z
  | [], q => (Int.zero_mul _).symm
  | a :: p, q => by
    simp only [pmul]; rw [ev_padd, ev_pscale]; simp only [ev]; rw [ev_pmul z p q, Int.zero_add, Int.add_mul, Int.mul_assoc]

abbrev PMat := Nat → Nat → P
def psum : Nat → (Nat → P) → P
  | 0, _ => []
  | n + 1, f => padd (psum n f) (f n)
def pdet : Nat → PMat → P
  | 0, _ => [1]
  | n + 1, X => psum (n + 1) fun i => pmul (pscale (sgn i) (X i 0)) (pdet n fun r c => X (skip i r) (c + 1))
theorem ev_psum (z : Int) (f : Nat → P) : ∀ n, ev (psum n f) z = isum n fun i => ev (f i) z
  | 0 => rfl
  | n + 1 => by simp only [psum, isum]; rw [ev_padd, ev_psum z f n]
theorem ev_pdet (z : Int) : ∀ n (X : PMat), ev (pdet n X) z = det n fun i j => ev (X i j) z
  | 0, _ => by show 1 + z * 0 = 1; rw [Int.mul_zero]; rfl
  | n + 1, X => by
    show ev (psum (n + 1) _) z = isum (n + 1) _
    rw [ev_psum]
    apply isum_congr; intro i _
    rw [ev_pmul, ev_pscale, ev_pdet z n]; rfl

def zeros : P → Bool
  | [] => true
  | a :: p => decide (a = 0) && zeros p
theorem ev_zeros (z : Int) : ∀ p, zeros p = true → ev p z = 0
  | [], _ => rfl
  | a :: p, h => by
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    simp only [ev]; rw [of_decide_eq_true h1, ev_zeros z p h2, Int.mul_zero]; rfl

/-- `zI - M`, times `(B-1)^(B-1)`. -/
def charMat (B : Nat) (z : Int) : Mat := fun i j =>
  ((B : Int) - 1) ^ (B - 1) * (if i = j then z else 0) - scaledM B i j
def tabulate (n : Nat) (X : Mat) : List (List Int) := (List.range n).map fun i => (List.range n).map (X i)
def look : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, j + 1 => look l j
def entry : List (List Int) → Nat → Nat → Int
  | [], _, _ => 0
  | r :: _, 0, j => look r j
  | _ :: t, i + 1, j => entry t i j

def charCheck (B : Nat) (T : List (List Int)) (p : P) : Bool :=
  agree B (entry T) (scaledM B) &&
  zeros (padd (pdet B fun i j => [-(entry T i j), if i = j then ((B : Int) - 1) ^ (B - 1) else 0])
    (pscale (-(((B : Int) - 1) ^ ((B - 1) * (B - 1)))) p))

theorem char_of {B : Nat} (T : List (List Int)) (p : P) (h : charCheck B T p = true) (z : Int) :
    det B (charMat B z) = ((B : Int) - 1) ^ ((B - 1) * (B - 1)) * ev p z := by
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have h2 := ev_zeros z _ h2
  rw [ev_padd, ev_pscale, ev_pdet] at h2
  have : det B (charMat B z) = det B fun i j => ev [-(entry T i j), if i = j then ((B : Int) - 1) ^ (B - 1) else 0] z := by
    apply det_congr_lt; intro i j hi hj
    unfold charMat; rw [← agree_out h1 i j hi hj]
    generalize entry T i j = t; generalize ((B : Int) - 1) ^ (B - 1) = c
    by_cases e : i = j
    · simp only [e, ↓reduceIte, ev]; ring_int [t, c, z]
    · simp only [e, ↓reduceIte, ev]; ring_int [t, c, z]
  rw [this]
  generalize det B _ = d at *; generalize ((B : Int) - 1) ^ ((B - 1) * (B - 1)) = c at *; generalize ev p z = e at *
  lin_int [d, c, e] [] [h2]

/-- `P_2 = z^2 - 6z + 1`. Coefficients are listed from the constant term up. -/
def P2 : P := [1, -6, 1]
def P3 : P := [-3, 24, -56, 4]
def P4 : P := [16, -160, 540, -680, 27]
def P5 : P := [-125, 1500, -6600, 12800, -10128, 256]
def P6 : P := [1296, -18144, 98280, -257040, 328125, -178542, 3125]

theorem char_2 (z : Int) : det 2 (charMat 2 z) = ((2 : Nat) - 1 : Int) ^ (1 * 1) * ev P2 z :=
  char_of (B := 2) (tabulate 2 (scaledM 2)) P2 (by decide +kernel) z
theorem char_3 (z : Int) : det 3 (charMat 3 z) = ((3 : Nat) - 1 : Int) ^ (2 * 2) * ev P3 z :=
  char_of (B := 3) (tabulate 3 (scaledM 3)) P3 (by decide +kernel) z
theorem char_4 (z : Int) : det 4 (charMat 4 z) = ((4 : Nat) - 1 : Int) ^ (3 * 3) * ev P4 z :=
  char_of (B := 4) (tabulate 4 (scaledM 4)) P4 (by decide +kernel) z
theorem char_5 (z : Int) : det 5 (charMat 5 z) = ((5 : Nat) - 1 : Int) ^ (4 * 4) * ev P5 z :=
  char_of (B := 5) (tabulate 5 (scaledM 5)) P5 (by decide +kernel) z
theorem char_6 (z : Int) : det 6 (charMat 6 z) = ((6 : Nat) - 1 : Int) ^ (5 * 5) * ev P6 z :=
  char_of (B := 6) (tabulate 6 (scaledM 6)) P6 (by decide +kernel) z

/-! ### The largest root

`eh p r s` is `s^n p(r/s)`. For each `B` the polynomial is negative at `a/10^6`, positive at
`(a+1)/10^6`, and positive at every fraction beyond. The price itself lies between the same two
fractions. -/

/-- Closes `0 < c0 * s^n + c1 * (s^(n-1) * t) + ...` with positive coefficients. -/
macro "positive_terms" : tactic => `(tactic| (
  repeat (refine Int.add_pos_of_pos_of_nonneg ?_ (Int.mul_nonneg (by decide) ?_); rotate_left
          · repeat (first | assumption | apply Int.mul_nonneg))
  refine Int.mul_pos (by decide) ?_
  repeat (first | assumption | apply Int.mul_pos)))

/-- `s^deg p(r/s)`. -/
def eh : P → Int → Int → Int
  | [], _, _ => 0
  | [a], _, _ => a
  | a :: b :: p, r, s => a * s ^ (p.length + 1) + r * eh (b :: p) r s

/-- The value `λ_B` lies between `a/w` and `(a+1)/w`. -/
def ValueBetween (B : Nat) (a w : Int) : Prop :=
  (∀ p q : Int, 0 < q → q < p → a * (q ^ B * (p - q)) ≤ w * (q * G B p q)) ∧
  ∃ p q : Int, 0 < q ∧ q < p ∧ w * (q * G B p q) ≤ (a + 1) * (q ^ B * (p - q))

theorem value_of {B : Nat} {a w : Int} (u v : Int) (hv : 0 < v) (hu : v < u) (hw : 0 < w) (hH : H B u v ≤ 0)
    (h1 : a * v ^ B ≤ w * (v * G' B u v)) (h2 : w * (v * G B u v) ≤ (a + 1) * (v ^ B * (u - v))) : ValueBetween B a w := by
  refine ⟨fun p q hq hp => ?_, u, v, hv, hu, h2⟩
  have h := price_lower (B := B) (Int.lt_trans hv hu) hv hq hp hH
  have hX : 0 ≤ q ^ B * (p - q) := Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt hq)) (Int.le_of_lt (Int.sub_pos_of_lt hp))
  have k1 := Int.mul_le_mul_of_nonneg_right h1 hX
  have k2 := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hw)
  apply Int.le_of_mul_le_mul_left _ (show 0 < v ^ B from Int.pow_pos hv)
  generalize q ^ B * (p - q) = X at *; generalize q * G B p q = Y at *
  generalize v ^ B = V at *; generalize v * G' B u v = D at *
  rw [show V * (a * X) = a * V * X by ring_int [V, a, X], show V * (w * Y) = w * (V * Y) by ring_int [V, w, Y]]
  rw [show w * D * X = w * (D * X) from Int.mul_assoc _ _ _] at k1
  exact Int.le_trans k1 k2

theorem value_2 : ValueBetween 2 5828427 (10 ^ 6) :=
  value_of 2414213562373 (10 ^ 12) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
/-- `P_2` is negative at `5828427/10^6` and positive from the next fraction on. -/
theorem largest_root_2 : eh P2 5828427 (10 ^ 6) < 0 ∧
    ∀ t s : Int, 0 ≤ t → 0 < s → 0 < eh P2 (5828428 * s + t) (10 ^ 6 * s) := by
  refine ⟨by decide +kernel, fun t s ht hs => ?_⟩
  have e : eh P2 (5828428 * s + t) (10 ^ 6 * s) =
      4951184 * (s * s) + 5656856 * (s * t) + 1 * (t * t) := by
    simp only [eh, P2, List.length, Int.pow_succ, Int.pow_zero]; ring_int [t, s]
  rw [e]
  have hs' := Int.le_of_lt hs
  positive_terms

theorem value_3 : ValueBetween 3 13561653 (10 ^ 6) :=
  value_of 1739907874377 (10 ^ 12) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
/-- `P_3` is negative at `13561653/10^6` and positive from the next fraction on. -/
theorem largest_root_3 : eh P3 13561653 (10 ^ 6) < 0 ∧
    ∀ t s : Int, 0 ≤ t → 0 < s → 0 < eh P3 (13561654 * s + t) (10 ^ 6 * s) := by
  refine ⟨by decide +kernel, fun t s ht hs => ?_⟩
  have e : eh P3 (13561654 * s + t) (10 ^ 6 * s) =
      12306511017056 * (s * s * s) + 712116262588592 * (s * s * t) + 106739848 * (s * t * t) + 4 * (t * t * t) := by
    simp only [eh, P3, List.length, Int.pow_succ, Int.pow_zero]; ring_int [t, s]
  rw [e]
  have hs' := Int.le_of_lt hs
  positive_terms

theorem value_4 : ValueBetween 4 24374591 (10 ^ 6) :=
  value_of 1503272813430 (10 ^ 12) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
/-- `P_4` is negative at `24374591/10^6` and positive from the next fraction on. -/
theorem largest_root_4 : eh P4 24374591 (10 ^ 6) < 0 ∧
    ∀ t s : Int, 0 ≤ t → 0 < s → 0 < eh P4 (24374592 * s + t) (10 ^ 6 * s) := by
  refine ⟨by decide +kernel, fun t s ht hs => ?_⟩
  have e : eh P4 (24374592 * s + t) (10 ^ 6 * s) =
      4520484977196497108992 * (s * s * s * s) + 378154915610055544930304 * (s * s * s * t) + 47063391416967168 * (s * s * t * t) + 1952455936 * (s * t * t * t) + 27 * (t * t * t * t) := by
    simp only [eh, P4, List.length, Int.pow_succ, Int.pow_zero]; ring_int [t, s]
  rw [e]
  have hs' := Int.le_of_lt hs
  positive_terms

theorem value_5 : ValueBetween 5 38273612 (10 ^ 6) :=
  value_of 1381799176697 (10 ^ 12) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
/-- `P_5` is negative at `38273612/10^6` and positive from the next fraction on. -/
theorem largest_root_5 : eh P5 38273612 (10 ^ 6) < 0 ∧
    ∀ t s : Int, 0 ≤ t → 0 < s → 0 < eh P5 (38273613 * s + t) (10 ^ 6 * s) := by
  refine ⟨by decide +kernel, fun t s ht hs => ?_⟩
  have e : eh P5 (38273613 * s + t) (10 ^ 6 * s) =
      361867613319982349010782324939008 * (s * s * s * s * s) + 531086116562343773354243603662080 * (s * s * s * s * t) + 55974486926316519730936320 * (s * s * s * t * t) + 2212325187452848640 * (s * s * t * t * t) + 38862224640 * (s * t * t * t * t) + 256 * (t * t * t * t * t) := by
    simp only [eh, P5, List.length, Int.pow_succ, Int.pow_zero]; ring_int [t, s]
  rw [e]
  have hs' := Int.le_of_lt hs
  positive_terms

theorem value_6 : ValueBetween 6 55260084 (10 ^ 6) :=
  value_of 1307714165864 (10 ^ 12) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
/-- `P_6` is negative at `55260084/10^6` and positive from the next fraction on. -/
theorem largest_root_6 : eh P6 55260084 (10 ^ 6) < 0 ∧
    ∀ t s : Int, 0 ≤ t → 0 < s → 0 < eh P6 (55260085 * s + t) (10 ^ 6 * s) := by
  refine ⟨by decide +kernel, fun t s ht hs => ?_⟩
  have e : eh P6 (55260085 * s + t) (10 ^ 6 * s) =
      1202465981511831429929355296977439111328125 * (s * s * s * s * s * s) + 1556487396841854484676750303901141621093750 * (s * s * s * s * s * t) + 141792837272595614463786545654296875 * (s * s * s * s * t * t) + 5166828983967271410132812500 * (s * s * s * t * t * t) + 94138003623113671875 * (s * s * t * t * t * t) + 857584593750 * (s * t * t * t * t * t) + 3125 * (t * t * t * t * t * t) := by
    simp only [eh, P6, List.length, Int.pow_succ, Int.pow_zero]; ring_int [t, s]
  rw [e]
  have hs' := Int.le_of_lt hs
  positive_terms

end Eim1.Burst
