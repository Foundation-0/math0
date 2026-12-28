import Eim1Cert.Basic
/-!
# The best menu of tag strings

`M` messages are sent as strings of `l` digits in base `q`. A misreading of one place either
is caught at once or turns that digit into another one. It passes unseen when the new string
is also in use. Taking whole classes of the digit sum modulo `q` is best possible.
-/
namespace Eim1.TagMenu

/-- Sum over all strings of `l` digits below `q`. -/
def sumW (q : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, F => F []
  | l + 1, F => sum q fun d => sumW q l fun w => F (d :: w)

def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: w, 0, d => d :: w
  | a :: w, i + 1, d => a :: setAt w i d

def digit : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: w, i + 1 => digit w i

/-- `w` is a string of `l` digits below `q`. -/
def Str (q : Nat) : Nat → List Nat → Prop
  | 0, w => w = []
  | l + 1, w => ∃ a v, w = a :: v ∧ a < q ∧ Str q l v

theorem sumW_congr {q l : Nat} {F G : List Nat → Nat} (h : ∀ w, Str q l w → F w = G w) :
    sumW q l F = sumW q l G := by
  induction l generalizing F G with
  | zero => exact h [] rfl
  | succ l ih => exact sum_congr q fun d hd => ih fun w hw => h (d :: w) ⟨d, w, rfl, hd, hw⟩

theorem sumW_le {q l : Nat} {F G : List Nat → Nat} (h : ∀ w, Str q l w → F w ≤ G w) :
    sumW q l F ≤ sumW q l G := by
  induction l generalizing F G with
  | zero => exact h [] rfl
  | succ l ih => exact sum_le q fun d hd => ih fun w hw => h (d :: w) ⟨d, w, rfl, hd, hw⟩

theorem sumW_add {q : Nat} : ∀ {l} (F G : List Nat → Nat),
    sumW q l (fun w => F w + G w) = sumW q l F + sumW q l G
  | 0, _, _ => rfl
  | l + 1, F, G => by
    show sum q (fun d => sumW q l fun w => F (d :: w) + G (d :: w)) = _
    rw [sum_congr q fun d _ => sumW_add (fun w => F (d :: w)) (fun w => G (d :: w)), sum_add]; rfl

theorem sumW_mul {q : Nat} (c : Nat) : ∀ {l} (F : List Nat → Nat),
    sumW q l (fun w => c * F w) = c * sumW q l F
  | 0, _ => rfl
  | l + 1, F => by
    show sum q (fun d => sumW q l fun w => c * F (d :: w)) = _
    rw [sum_congr q fun d _ => sumW_mul c (fun w => F (d :: w)), sum_mul]; rfl

theorem sumW_const {q : Nat} (c : Nat) : ∀ l, sumW q l (fun _ => c) = q ^ l * c
  | 0 => by rw [Nat.pow_zero, Nat.one_mul]; rfl
  | l + 1 => by
    show sum q (fun _ => sumW q l fun _ => c) = _
    rw [sum_congr q fun _ _ => sumW_const c l, sum_const, Nat.pow_succ, Nat.mul_comm (q ^ l) q, Nat.mul_assoc]

theorem sumW_sum {q : Nat} (n : Nat) : ∀ {l} (F : List Nat → Nat → Nat),
    sumW q l (fun w => sum n (F w)) = sum n fun i => sumW q l fun w => F w i
  | 0, _ => rfl
  | l + 1, F => by
    show sum q (fun d => sumW q l fun w => sum n (F (d :: w))) = _
    rw [sum_congr q fun d _ => sumW_sum n (fun w => F (d :: w)), sum_comm]; rfl

/-- Replacing one digit by every digit counts each string `q` times. -/
theorem sweep {q : Nat} : ∀ {l i}, i < l → ∀ G : List Nat → Nat,
    sumW q l (fun w => sum q fun d => G (setAt w i d)) = q * sumW q l G
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | l + 1, 0, _, G => by
    show sum q (fun _ => sumW q l fun w => sum q fun d => G (d :: w)) = _
    rw [sum_const, sumW_sum]; rfl
  | l + 1, i + 1, h, G => by
    show sum q (fun a => sumW q l fun w => sum q fun d => G (a :: setAt w i d)) = _
    rw [sum_congr q fun a _ => sweep (Nat.lt_of_succ_lt_succ h) (fun w => G (a :: w)), sum_mul]; rfl

theorem setAt_setAt : ∀ (w : List Nat) i d e, setAt (setAt w i d) i e = setAt w i e
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | a :: w, i + 1, d, e => by show a :: setAt (setAt w i d) i e = _; rw [setAt_setAt w i d e]; rfl

theorem setAt_digit {q : Nat} : ∀ {l} (w : List Nat) {i}, Str q l w → i < l → setAt w i (digit w i) = w
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | l + 1, w, 0, ⟨a, v, e, _⟩, _ => by rw [e]; rfl
  | l + 1, w, i + 1, ⟨a, v, e, _, s⟩, h => by
    rw [e]; show a :: setAt v i (digit v i) = _; rw [setAt_digit v s (Nat.lt_of_succ_lt_succ h)]

theorem digit_lt {q : Nat} : ∀ {l} (w : List Nat) {i}, Str q l w → i < l → digit w i < q
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | l + 1, w, 0, ⟨a, v, e, ha, _⟩, _ => by rw [e]; exact ha
  | l + 1, w, i + 1, ⟨a, v, e, _, s⟩, h => by rw [e]; exact digit_lt v s (Nat.lt_of_succ_lt_succ h)

/-- Members of the menu on the line through `w` in direction `i`. -/
def line (q : Nat) (S : List Nat → Nat) (i : Nat) (w : List Nat) : Nat := sum q fun d => S (setAt w i d)

/-- Misreadings in place `i` that turn one string in use into another. -/
def silent (q l : Nat) (S : List Nat → Nat) (i : Nat) : Nat :=
  sumW q l fun w => S w * sum q fun d => if d = digit w i then 0 else S (setAt w i d)

theorem sum_split (f : Nat → Nat) (a : Nat) : ∀ n, a < n →
    sum n f = (sum n fun d => if d = a then 0 else f d) + f a
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [sum]
    by_cases e : n = a
    · have : sum n f = sum n fun d => if d = a then 0 else f d := by
        apply sum_congr; intro i hi
        have : i ≠ a := fun q => absurd (q ▸ e ▸ hi) (Nat.lt_irrefl _)
        simp only [this, ↓reduceIte]
      rw [← this]; simp only [e, ↓reduceIte, Nat.add_zero]
    · have : a < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm e)
      rw [sum_split f a n this]
      simp only [e, ↓reduceIte]
      rw [Nat.add_right_comm]

theorem silent_eq {q l : Nat} {S : List Nat → Nat} (hS : ∀ w, S w = 0 ∨ S w = 1) {i} (hi : i < l) :
    sumW q l (fun w => S w * line q S i w) = silent q l S i + sumW q l S := by
  unfold silent
  rw [← sumW_add]
  apply sumW_congr; intro w hw
  unfold line
  rw [sum_split (fun d => S (setAt w i d)) (digit w i) q (digit_lt w hw hi)]
  rw [setAt_digit w hw hi, Nat.mul_add]
  congr 1
  cases hS w with
  | inl h => rw [h]
  | inr h => rw [h]

theorem line_setAt (q : Nat) (S : List Nat → Nat) (i : Nat) (w : List Nat) (d : Nat) :
    line q S i (setAt w i d) = line q S i w :=
  sum_congr q fun e _ => by rw [setAt_setAt]

theorem line_square {q l : Nat} (S : List Nat → Nat) {i} (hi : i < l) :
    q * sumW q l (fun w => S w * line q S i w) = sumW q l fun w => line q S i w * line q S i w := by
  rw [← sweep hi]
  apply sumW_congr; intro w _
  show sum q (fun d => S (setAt w i d) * line q S i (setAt w i d)) = _
  rw [sum_congr q (g := fun d => line q S i w * S (setAt w i d))
    fun d _ => by rw [line_setAt, Nat.mul_comm], sum_mul]; rfl

theorem parabola (n t : Nat) : (2 * t + 1) * n ≤ n * n + t * (t + 1) := by
  cases Nat.lt_or_ge t n with
  | inl h =>
    obtain ⟨k, h⟩ := Nat.exists_eq_add_of_lt h
    have : 0 ≤ (k : Int) * k := Int.mul_nonneg (pos_cast k) (pos_cast k)
    rw [h]
    lin_int [] [t, k] [this]
  | inr h =>
    obtain ⟨k, h⟩ := Nat.exists_eq_add_of_le h
    have : 0 ≤ (k : Int) * k := Int.mul_nonneg (pos_cast k) (pos_cast k)
    rw [h]
    lin_int [] [n, k] [this]

/-- **No menu does better.** For `M = t q^(l-1) + r` strings, each place has at least
`t (t-1) q^(l-1) + 2 t r` silent misreadings. -/
theorem silent_lower {q l t r : Nat} (hq : 0 < q) {S : List Nat → Nat} (hS : ∀ w, S w = 0 ∨ S w = 1)
    (hM : sumW q (l + 1) S = t * q ^ l + r) {i} (hi : i < l + 1) :
    t * t * q ^ l + 2 * t * r ≤ silent q (l + 1) S i + t * q ^ l := by
  have a := silent_eq (q := q) hS hi
  have b := line_square (q := q) S hi
  have c : sumW q (l + 1) (fun w => (2 * t + 1) * line q S i w) ≤
      sumW q (l + 1) (fun w => line q S i w * line q S i w + t * (t + 1)) :=
    sumW_le fun w _ => parabola _ _
  rw [sumW_mul, sumW_add, sumW_const, ← b, a, hM] at c
  have d : sumW q (l + 1) (line q S i) = q * (t * q ^ l + r) := by rw [← hM]; exact sweep hi S
  rw [d, Nat.pow_succ] at c
  have e : q * ((2 * t + 1) * (t * q ^ l + r)) ≤
      q * (silent q (l + 1) S i + (t * q ^ l + r) + q ^ l * (t * (t + 1))) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans c (Nat.le_of_eq ?_))
    · exact Nat.mul_left_comm _ _ _
    · rw [Nat.mul_add q (_ + _), Nat.mul_comm (q ^ l) q, Nat.mul_assoc]
  have f := Nat.le_of_mul_le_mul_left e hq
  generalize q ^ l = L at *
  generalize silent q (l + 1) S i = s at *
  lin_int [] [t, L, r, s] [f]

/-! ### A menu that reaches the bound -/

def digitSum : List Nat → Nat
  | [] => 0
  | a :: w => a + digitSum w

theorem shift_sum (g : Nat → Nat) : ∀ n, (sum n fun d => g (d + 1)) + g 0 = sum n g + g n
  | 0 => rfl
  | n + 1 => by
    simp only [sum]
    have := shift_sum g n
    rw [Nat.add_right_comm, this]

/-- Every residue occurs once along a line. -/
theorem rotate {q : Nat} (hq : 0 < q) (f : Nat → Nat) : ∀ c, (sum q fun d => f ((c + d) % q)) = sum q f
  | 0 => sum_congr q fun d hd => by rw [Nat.zero_add, Nat.mod_eq_of_lt hd]
  | c + 1 => by
    rw [← rotate hq f c]
    have := shift_sum (fun d => f ((c + d) % q)) q
    rw [Nat.add_mod_right, Nat.add_zero] at this
    rw [← Nat.add_right_cancel this]
    exact sum_congr q fun d _ => by rw [Nat.add_assoc c 1 d, Nat.add_comm 1 d]

theorem digitSum_setAt {q : Nat} : ∀ {l} (w : List Nat) {i}, Str q l w → i < l →
    ∃ c, ∀ d, digitSum (setAt w i d) = c + d
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | l + 1, w, 0, ⟨a, v, e, _⟩, _ => ⟨digitSum v, fun d => by rw [e]; exact Nat.add_comm _ _⟩
  | l + 1, w, i + 1, ⟨a, v, e, _, s⟩, h => by
    obtain ⟨c, hc⟩ := digitSum_setAt v s (Nat.lt_of_succ_lt_succ h)
    exact ⟨a + c, fun d => by rw [e]; show a + digitSum (setAt v i d) = _; rw [hc, Nat.add_assoc]⟩

theorem sum_below (t : Nat) : ∀ q, t ≤ q → (sum q fun d => if d < t then 1 else 0) = t
  | 0, h => (Nat.le_zero.mp h).symm
  | q + 1, h => by
    simp only [sum]
    cases Nat.lt_or_ge q t with
    | inl g =>
      have e : t = q + 1 := Nat.le_antisymm h g
      simp only [g, ↓reduceIte]
      rw [sum_congr q (g := fun _ => 1), sum_const, e, Nat.mul_one]
      intro i hi
      have : i < t := Nat.lt_trans hi g
      simp only [this, ↓reduceIte]
    | inr g =>
      have : ¬ q < t := Nat.not_lt.mpr g
      simp only [this, ↓reduceIte]
      exact sum_below t q g

theorem sum_at (t : Nat) : ∀ q, t < q → (sum q fun d => if d = t then 1 else 0) = 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | q + 1, h => by
    simp only [sum]
    by_cases e : q = t
    · simp only [e, ↓reduceIte]
      rw [sum_congr t (g := fun _ => 0), sum_const, Nat.mul_zero]
      intro i hi
      have : ¬ i = t := Nat.ne_of_lt hi
      simp only [this, ↓reduceIte]
    · simp only [e, ↓reduceIte]
      exact sum_at t q (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm e))

/-- Any smaller number of members can be chosen from an indicator. -/
theorem choose (q : Nat) : ∀ (l : Nat) (P : List Nat → Nat), (∀ w, P w ≤ 1) → ∀ r,
    r ≤ sumW q l P → ∃ R : List Nat → Nat, (∀ w, R w ≤ P w) ∧ sumW q l R = r
  | 0, P, hP, r, h => by
    have h : r ≤ P [] := h
    cases r with
    | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, rfl⟩
    | succ r => exact ⟨P, fun _ => Nat.le_refl _, Nat.le_antisymm (Nat.le_trans (hP []) (Nat.succ_le_succ (Nat.zero_le r))) h⟩
  | l + 1, P, hP, r, h => by
    have key : ∀ n r, r ≤ sum n (fun d => sumW q l fun w => P (d :: w)) →
        ∃ R : Nat → List Nat → Nat, (∀ d w, R d w ≤ P (d :: w)) ∧ sum n (fun d => sumW q l (R d)) = r := by
      intro n
      induction n with
      | zero => intro r h; exact ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, (Nat.le_zero.mp h).symm⟩
      | succ n ih =>
        intro r h
        simp only [sum] at h
        have : ∃ a b, r = a + b ∧ a ≤ sum n (fun d => sumW q l fun w => P (d :: w)) ∧
            b ≤ sumW q l fun w => P (n :: w) := by
          cases Nat.le_total r (sum n fun d => sumW q l fun w => P (d :: w)) with
          | inl g => exact ⟨r, 0, rfl, g, Nat.zero_le _⟩
          | inr g =>
            obtain ⟨k, g⟩ := Nat.exists_eq_add_of_le g
            exact ⟨_, k, g, Nat.le_refl _, Nat.le_of_add_le_add_left (g ▸ h)⟩
        obtain ⟨a, b, e, ha, hb⟩ := this
        obtain ⟨R, h1, h2⟩ := ih a ha
        obtain ⟨T, h3, h4⟩ := choose q l (fun w => P (n :: w)) (fun w => hP _) b hb
        refine ⟨fun d w => if d = n then T w else R d w, fun d w => ?_, ?_⟩
        · by_cases g : d = n
          · simp only [g, ↓reduceIte]; exact h3 w
          · simp only [g, ↓reduceIte]; exact h1 d w
        · simp only [sum, ↓reduceIte]
          rw [e, ← h2, ← h4]; congr 1
          apply sum_congr; intro i hi
          have : ¬ i = n := Nat.ne_of_lt hi
          simp only [this, ↓reduceIte]
    obtain ⟨R, h1, h2⟩ := key q r h
    refine ⟨fun w => match w with | [] => 0 | d :: v => R d v, fun w => ?_, h2⟩
    cases w with
    | nil => exact Nat.zero_le _
    | cons d v => exact h1 d v

/-- One if the digit sum of `w`, modulo `q`, is below `t`. -/
def below (q t : Nat) (w : List Nat) : Nat := if digitSum w % q < t then 1 else 0
/-- One if the digit sum of `w`, modulo `q`, is `t`. -/
def at_ (q t : Nat) (w : List Nat) : Nat := if digitSum w % q = t then 1 else 0

theorem line_below {q t l : Nat} (hq : 0 < q) (ht : t ≤ q) {i} (hi : i < l) (w : List Nat) (hw : Str q l w) :
    line q (below q t) i w = t := by
  obtain ⟨c, hc⟩ := digitSum_setAt w hw hi
  unfold line below
  refine Eq.trans ?_ ((rotate hq (fun d => if d < t then 1 else 0) c).trans (sum_below t q ht))
  exact sum_congr q fun d _ => by rw [hc]

theorem line_at {q t l : Nat} (hq : 0 < q) (ht : t < q) {i} (hi : i < l) (w : List Nat) (hw : Str q l w) :
    line q (at_ q t) i w = 1 := by
  obtain ⟨c, hc⟩ := digitSum_setAt w hw hi
  unfold line at_
  refine Eq.trans ?_ ((rotate hq (fun d => if d = t then 1 else 0) c).trans (sum_at t q ht))
  exact sum_congr q fun d _ => by rw [hc]

/-- If every line holds `k` members, there are `k q^l` in all. -/
theorem count_of_line {q l k : Nat} (hq : 0 < q) (S : List Nat → Nat)
    (h : ∀ w, Str q (l + 1) w → line q S 0 w = k) : sumW q (l + 1) S = k * q ^ l := by
  have a := sweep (q := q) (Nat.succ_pos l) S
  have b : sumW q (l + 1) (fun w => sum q fun d => S (setAt w 0 d)) = q ^ (l + 1) * k := by
    rw [← sumW_const]; exact sumW_congr h
  rw [b, Nat.pow_succ, Nat.mul_comm (q ^ l), Nat.mul_assoc, Nat.mul_comm (q ^ l)] at a
  exact (Nat.eq_of_mul_eq_mul_left hq a).symm

/-- **The bound is met in every place at once.** -/
theorem silent_met {q l t r : Nat} (hq : 0 < q) (ht : t < q) (hr : r ≤ q ^ l) :
    ∃ S : List Nat → Nat, (∀ w, S w = 0 ∨ S w = 1) ∧ sumW q (l + 1) S = t * q ^ l + r ∧
      ∀ i, i < l + 1 → silent q (l + 1) S i + t * q ^ l = t * t * q ^ l + 2 * t * r := by
  have at_le : ∀ w, at_ q t w ≤ 1 := by
    intro w; unfold at_; by_cases h : digitSum w % q = t
    · simp only [h, ↓reduceIte]; exact Nat.le_refl _
    · simp only [h, ↓reduceIte]; exact Nat.zero_le _
  have ca : sumW q (l + 1) (at_ q t) = q ^ l := by
    rw [count_of_line hq _ fun w hw => line_at hq ht (Nat.succ_pos l) w hw, Nat.one_mul]
  have cb : sumW q (l + 1) (below q t) = t * q ^ l :=
    count_of_line hq _ fun w hw => line_below hq (Nat.le_of_lt ht) (Nat.succ_pos l) w hw
  obtain ⟨R, h1, h2⟩ := choose q (l + 1) (at_ q t) at_le r (by rw [ca]; exact hr)
  have hS : ∀ w, below q t w + R w = 0 ∨ below q t w + R w = 1 := by
    intro w
    have a := h1 w
    unfold below
    unfold at_ at a
    by_cases h : digitSum w % q < t
    · have g : ¬ digitSum w % q = t := Nat.ne_of_lt h
      simp only [g, ↓reduceIte] at a
      simp only [h, ↓reduceIte, Nat.le_zero.mp a]; exact Or.inr trivial
    · simp only [h, ↓reduceIte]
      rw [Nat.zero_add]
      have a := Nat.le_trans (h1 w) (at_le w)
      cases Nat.lt_or_ge (R w) 1 with
      | inl g => exact Or.inl (Nat.lt_one_iff.mp g)
      | inr g => exact Or.inr (Nat.le_antisymm a g)
  have hM : sumW q (l + 1) (fun w => below q t w + R w) = t * q ^ l + r := by rw [sumW_add, cb, h2]
  refine ⟨fun w => below q t w + R w, hS, hM, fun i hi => ?_⟩
  have a := silent_eq (q := q) hS hi
  have b := line_square (q := q) (fun w => below q t w + R w) hi
  have c : sumW q (l + 1) (fun w => line q (fun w => below q t w + R w) i w * line q (fun w => below q t w + R w) i w)
      = sumW q (l + 1) (fun w => t * t + (2 * t + 1) * line q R i w) := by
    apply sumW_congr; intro w hw
    have e : line q (fun w => below q t w + R w) i w = t + line q R i w := by
      show sum q (fun d => below q t (setAt w i d) + R (setAt w i d)) = _
      rw [sum_add]; congr 1; exact line_below hq (Nat.le_of_lt ht) hi w hw
    have f : line q R i w ≤ 1 := by
      rw [← line_at hq ht hi w hw]; exact sum_le q fun d _ => h1 _
    rw [e]
    generalize line q R i w = x at *
    match x, f with
    | 0, _ => rw [Nat.mul_zero]; rfl
    | 1, _ => lin_int [] [t] []
  have d : sumW q (l + 1) (line q R i) = q * r := by rw [← h2]; exact sweep hi R
  rw [c, a, hM, sumW_add, sumW_const, sumW_mul, d, Nat.pow_succ] at b
  have e : q * (silent q (l + 1) (fun w => below q t w + R w) i + (t * q ^ l + r)) =
      q * (q ^ l * (t * t) + (2 * t + 1) * r) := by
    rw [b, Nat.mul_add, Nat.mul_comm (q ^ l) q, Nat.mul_assoc, Nat.mul_left_comm (2 * t + 1)]
  have f := Nat.eq_of_mul_eq_mul_left hq e
  generalize q ^ l = L at *
  generalize silent q (l + 1) (fun w => below q t w + R w) i = s at *
  lin_int [] [t, L, r, s] [f]

/-! ### The six-letter message -/

/-- A six-letter message from 28 symbols needs eleven signs from seven. -/
theorem eleven_signs : 7 ^ 10 < 28 ^ 6 ∧ 28 ^ 6 ≤ 7 ^ 11 := by decide +kernel

/-- `28^6` strings fill one digit-sum class of `7^10` and `199415055` strings of the next. -/
theorem message_split : 28 ^ 6 = 1 * 7 ^ 10 + 199415055 ∧ 199415055 ≤ 7 ^ 10 := by decide +kernel

/-- A digit has seven misreadings: the six other digits, and one that is never legal. Of the
`7 · 28^6` misreadings of a place, `2 · 199415055` pass unseen, so `12641/14336` are caught. -/
theorem message_fraction : (7 * 28 ^ 6 - 2 * 199415055) * 14336 = 12641 * (7 * 28 ^ 6) := by decide +kernel

/-- **The best menu for the six-letter message catches exactly `12641/14336`.** -/
theorem message_optimum :
    (∀ S : List Nat → Nat, (∀ w, S w = 0 ∨ S w = 1) → sumW 7 11 S = 28 ^ 6 → ∀ i, i < 11 →
      2 * 199415055 ≤ silent 7 11 S i) ∧
    ∃ S : List Nat → Nat, (∀ w, S w = 0 ∨ S w = 1) ∧ sumW 7 11 S = 28 ^ 6 ∧ ∀ i, i < 11 →
      silent 7 11 S i = 2 * 199415055 := by
  constructor
  · intro S hS hM i hi
    have := silent_lower (q := 7) (l := 10) (t := 1) (r := 199415055) (by decide) hS (hM.trans message_split.1) hi
    rw [Nat.add_comm, Nat.one_mul, Nat.mul_one] at this
    exact Nat.le_of_add_le_add_right this
  · obtain ⟨S, h1, h2, h3⟩ := silent_met (q := 7) (l := 10) (t := 1) (r := 199415055) (by decide) (by decide)
      message_split.2
    refine ⟨S, h1, h2.trans message_split.1.symm, fun i hi => ?_⟩
    have := h3 i hi
    rw [Nat.add_comm (1 * 1 * _), Nat.one_mul, Nat.mul_one] at this
    exact Nat.add_right_cancel this

end Eim1.TagMenu
