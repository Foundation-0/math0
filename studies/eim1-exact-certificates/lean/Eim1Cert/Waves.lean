import Eim1Cert.Basic
/-!
# Waves

A wave takes at most `W` messages, at most one from each channel. `w t c` is the number of
messages of channel `c` in window `t`. Layer `k` of a window holds the channels with more than
`k` messages, and the picture is sent layer by layer.
-/
namespace Eim1.Waves
open Eim1

/-- Waves needed for `h` messages: `h/W` rounded up. -/
def up (W h : Nat) : Nat := (h + (W - 1)) / W

theorem up_mul (W h : Nat) : up W h * W ≤ h + (W - 1) := Nat.div_mul_le_self _ _
theorem up_zero {W : Nat} (hW : 0 < W) : up W 0 = 0 := by
  unfold up; rw [Nat.zero_add]; exact Nat.div_eq_of_lt (Nat.sub_lt hW (by decide))
theorem up_layer {W : Nat} (hW : 0 < W) (h : Nat) : up W h * W ≤ h + (W - 1) * (if h = 0 then 0 else 1) := by
  by_cases e : h = 0
  · rw [e, up_zero hW, Nat.zero_mul]; exact Nat.zero_le _
  · simp only [e, ↓reduceIte, Nat.mul_one]; exact up_mul W h

/-! ### The best plan for one window -/

/-- **A round robin is always possible.** Number the messages channel by channel and send message
`e` in wave `e mod D`. If no channel has more than `D` messages, two messages of one channel
never share a wave. -/
theorem robin_channel {D s e f : Nat} (he : s ≤ e) (hef : e < f) (hf : f < s + D) : e % D ≠ f % D := by
  intro h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hef
  have kD : k + 1 < D := by
    apply Nat.lt_of_add_lt_add_left (n := s)
    refine Nat.lt_of_le_of_lt ?_ hf
    rw [hk, Nat.add_assoc]; exact Nat.add_le_add_right he _
  have a := Nat.div_add_mod e D
  have b := Nat.div_add_mod f D
  rw [← h] at b
  have c : D * (f / D) = D * (e / D) + (k + 1) := by
    generalize D * (f / D) = x at *; generalize D * (e / D) = y at *; generalize e % D = r at *
    lin_int [] [x, y, r, e, f, k] [a, b, hk]
  cases Nat.lt_or_ge (e / D) (f / D) with
  | inl q =>
    have := Nat.mul_le_mul_left D q
    rw [Nat.mul_succ, c] at this
    exact absurd (Nat.le_of_add_le_add_left this) (Nat.not_le.mpr kD)
  | inr q =>
    have := Nat.mul_le_mul_left D q
    rw [c] at this
    exact absurd this (Nat.not_le.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos k)))

/-- Messages below `E` in wave `r`. -/
def inWave (D r E : Nat) : Nat := sum E fun e => if e % D = r then 1 else 0

/-- **And no wave is too full.** If `E ≤ W D`, each wave gets at most `W` messages. -/
theorem robin_wave {D r : Nat} (hr : r < D) : ∀ W, inWave D r (D * W) = W := by
  have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  have block : ∀ n, n ≤ D → ∀ W, (sum n fun e => if (D * W + e) % D = r then 1 else 0) = if r < n then 1 else 0 := by
    intro n
    induction n with
    | zero => intro _ _; simp only [sum, Nat.not_lt_zero, ↓reduceIte]
    | succ n ih =>
      intro hn W
      have hn' : n < D := hn
      simp only [sum]
      rw [ih (Nat.le_of_succ_le hn) W, Nat.mul_add_mod, Nat.mod_eq_of_lt hn']
      by_cases e : n = r
      · simp only [e, Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
      · by_cases q : r < n
        · simp only [e, q, Nat.lt_succ_of_lt q, ↓reduceIte]
        · have q2 : ¬ r < n + 1 := fun x => e (Nat.le_antisymm (Nat.not_lt.mp q) (Nat.le_of_lt_succ x))
          simp only [e, q, q2, ↓reduceIte]
  have split : ∀ (f : Nat → Nat) a b, sum (a + b) f = sum a f + sum b fun e => f (a + e) := by
    intro f a b
    induction b with
    | zero => rfl
    | succ b ih => show sum (a + b) f + f (a + b) = _; rw [ih, Nat.add_assoc]; rfl
  intro W
  induction W with
  | zero => rfl
  | succ W ih =>
    unfold inWave at *
    rw [Nat.mul_succ, split, ih, block D (Nat.le_refl D) W]
    simp only [hr, ↓reduceIte]

/-- No plan is shorter: `D` waves carry at most `W D` messages and at most `D` of one channel.
Here `x j c` is 1 if wave `j` serves channel `c`. -/
theorem plan_lower {C D W : Nat} (x : Nat → Nat → Nat) (h1 : ∀ j c, x j c ≤ 1) (h2 : ∀ j, j < D → sum C (x j) ≤ W) :
    (∀ c, (sum D fun j => x j c) ≤ D) ∧ (sum C fun c => sum D fun j => x j c) ≤ W * D := by
  constructor
  · intro c
    have := sum_le D fun j _ => h1 j c
    rw [sum_const, Nat.mul_one] at this; exact this
  · rw [sum_comm]
    have := sum_le D h2
    rw [sum_const, Nat.mul_comm] at this; exact this

/-! ### Layer by layer against the best plan -/

def layer (C : Nat) (w : Nat → Nat → Nat) (t k : Nat) : Nat := sum C fun c => if k < w t c then 1 else 0
/-- Waves used when each layer of each window is sent on its own. -/
def used (T C W m : Nat) (w : Nat → Nat → Nat) : Nat := sum T fun t => sum m fun k => up W (layer C w t k)
def total (T C : Nat) (w : Nat → Nat → Nat) : Nat := sum T fun t => sum C fun c => w t c
/-- The best plan over all windows needs `D` waves for some such `D`: the longest channel and `E/W`. -/
def Enough (T C W : Nat) (w : Nat → Nat → Nat) (D : Nat) : Prop :=
  (∀ c, c < C → (sum T fun t => w t c) ≤ D) ∧ total T C w ≤ W * D

theorem count_levels (a : Nat) : ∀ m, a ≤ m → (sum m fun k => if k < a then 1 else 0) = a
  | 0, h => (Nat.le_zero.mp h).symm
  | m + 1, h => by
    simp only [sum]
    cases Nat.lt_or_ge m a with
    | inl g =>
      have e : a = m + 1 := Nat.le_antisymm h g
      simp only [g, ↓reduceIte]
      rw [sum_congr m (g := fun _ => 1) fun i hi => by simp only [Nat.lt_trans hi g, ↓reduceIte], sum_const, Nat.mul_one, e]
    | inr g =>
      simp only [Nat.not_lt.mpr g, ↓reduceIte]; exact count_levels a m g

/-- The layers of a window hold all its messages. -/
theorem layers_total {C m} (w : Nat → Nat → Nat) (t : Nat) (hm : ∀ c, c < C → w t c ≤ m) :
    (sum m fun k => layer C w t k) = sum C (w t) := by
  unfold layer; rw [sum_comm]; exact sum_congr C fun c hc => count_levels _ m (hm c hc)

theorem sum_zero {f : Nat → Nat} : ∀ n, (∀ i, i < n → f i = 0) → sum n f = 0
  | 0, _ => rfl
  | n + 1, h => by simp only [sum]; rw [sum_zero n fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

def low (a b : Nat) : Nat := if a ≤ b then a else b
theorem low_le (a b : Nat) : low a b ≤ a ∧ low a b ≤ b := by
  unfold low; by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact ⟨Nat.le_refl a, trivial⟩
  · simp only [h, ↓reduceIte]; exact ⟨Nat.le_of_not_le h, Nat.le_refl b⟩

/-- A window has at most `min(D, m)` layers. -/
theorem layer_count {T C W D m : Nat} {w} (h : Enough T C W w D) {t} (ht : t < T) :
    (sum m fun k => if layer C w t k = 0 then 0 else 1) ≤ low m D := by
  have key : ∀ m, (sum m fun k => if layer C w t k = 0 then 0 else 1) ≤ low m D := by
    intro m
    have a : (sum m fun k => if layer C w t k = 0 then 0 else 1) ≤ sum m fun k => if k < low m D then 1 else 0 := by
      apply sum_le; intro k hk
      by_cases e : k < low m D
      · simp only [e, ↓reduceIte]
        by_cases z : layer C w t k = 0
        · simp only [z, ↓reduceIte]; exact Nat.zero_le _
        · simp only [z, ↓reduceIte]; exact Nat.le_refl _
      · have kD : D ≤ k := by
          apply Nat.le_of_not_lt; intro q
          apply e; unfold low
          by_cases r : m ≤ D
          · simp only [r, ↓reduceIte]; exact hk
          · simp only [r, ↓reduceIte]; exact q
        have z : layer C w t k = 0 := by
          apply sum_zero; intro c hc
          have : ¬ k < w t c := Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (le_sum (f := fun t => w t c) ht) (h.1 c hc)) kD)
          simp only [this, ↓reduceIte]
        simp only [z, ↓reduceIte]; exact Nat.zero_le _
    rwa [count_levels _ m (low_le m D).1] at a
  exact key m

/-- **The bound for all windows together:** `N ≤ D + T min(D,m) (W-1)/W`. -/
theorem global_bound {T C W D m : Nat} {w} (hW : 0 < W) (h : Enough T C W w D) (hm : ∀ t c, t < T → c < C → w t c ≤ m) :
    used T C W m w * W ≤ W * D + (W - 1) * (T * low m D) := by
  have a : used T C W m w * W ≤ total T C w + (W - 1) * sum T fun t => sum m fun k => if layer C w t k = 0 then 0 else 1 := by
    unfold used total
    rw [Nat.mul_comm, ← sum_mul, ← sum_mul, ← sum_add]
    apply sum_le; intro t ht
    rw [← layers_total w t (hm t · ht), ← sum_mul, ← sum_mul, ← sum_add]
    apply sum_le; intro k _
    rw [Nat.mul_comm]; exact up_layer hW _
  refine Nat.le_trans a (Nat.add_le_add h.2 (Nat.mul_le_mul_left _ ?_))
  rw [← sum_const]
  exact sum_le T fun t ht => layer_count h ht

/-- **One window: the ratio is at most `2 - 1/min(W, m)`.** -/
theorem window_bound {C W D m : Nat} {w} (hW : 0 < W) (h : Enough 1 C W w D) (hm : ∀ t c, t < 1 → c < C → w t c ≤ m) :
    used 1 C W m w * W ≤ (2 * W - 1) * D ∧ (0 < m → used 1 C W m w * m ≤ (2 * m - 1) * D) := by
  have g := global_bound hW h hm
  rw [Nat.one_mul] at g
  obtain ⟨V, hV⟩ : ∃ V, W = V + 1 := ⟨W - 1, (Nat.succ_pred_eq_of_pos hW).symm⟩
  subst hV
  have l := low_le m D
  have e1 : V + 1 - 1 = V := rfl
  rw [e1] at g
  generalize used 1 C (V + 1) m w = N at *
  generalize low m D = r at *
  constructor
  · have : 2 * (V + 1) - 1 = 2 * V + 1 := rfl
    rw [this]
    have := Nat.mul_le_mul_left V l.2
    lin_int [] [N, V, D, r] [g, this]
  · intro h0
    obtain ⟨p, hp⟩ : ∃ p, m = p + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos h0).symm⟩
    subst hp
    have e2 : 2 * (p + 1) - 1 = 2 * p + 1 := rfl
    rw [e2]
    -- `N ≤ D + r - 1` when `r > 0`, since `N` is whole
    cases r with
    | zero =>
      have : N ≤ D := Nat.le_of_mul_le_mul_right (Nat.le_trans g (Nat.le_of_eq (by rw [Nat.mul_zero, Nat.add_zero, Nat.mul_comm]))) hW
      have := Nat.mul_le_mul_right (p + 1) this
      have k : 0 ≤ p * D := Nat.zero_le _
      lin_int [] [N, D, p] [this, k]
    | succ r =>
      have : N < D + r + 1 := by
        apply Nat.lt_of_not_le; intro q
        have := Nat.mul_le_mul_right (V + 1) q
        have k : 0 ≤ V * r := Nat.zero_le _
        lin_int [] [N, D, r, V] [this, g, k]
      have a := Nat.mul_le_mul_right (p + 1) (Nat.le_of_lt_succ this)
      have b : 0 ≤ r * (p + 1) := Nat.zero_le _
      have c := Nat.mul_le_mul_right r (Nat.le_of_succ_le_succ l.1)
      have d := Nat.mul_le_mul_left p l.2
      refine Nat.le_trans a ?_
      have f := Nat.le_of_succ_le_succ l.1
      lin_int [] [D, r, p] [d, l.2, f]

/-! ### Two windows, eleven channels, waves of nine -/

/-- With at most eight messages per channel and window the ratio is at most `11/4`. -/
theorem capped {C D : Nat} {w} (h : Enough 2 C 9 w D) (hm : ∀ t c, t < 2 → c < C → w t c ≤ 8) :
    4 * used 2 C 9 8 w ≤ 11 * D := by
  have g := global_bound (by decide) h hm
  have l := low_le 8 D
  have e : 9 - 1 = 8 := rfl
  rw [e] at g
  generalize used 2 C 9 8 w = N at *
  generalize low 8 D = r at *
  have key : ∀ r, r < 9 → 4 * (16 * r / 9) ≤ 7 * r := by decide +kernel
  have n : N ≤ D + 16 * r / 9 := by
    have : N - D ≤ 16 * r / 9 := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      rw [Nat.sub_mul]
      apply Nat.sub_le_iff_le_add.mpr
      lin_int [] [N, D, r] [g]
    have := Nat.sub_le_iff_le_add.mp this
    rwa [Nat.add_comm] at this
  have k := key r (Nat.lt_succ_of_le l.1)
  generalize 16 * r / 9 = x at *
  lin_int [] [N, D, r, x] [n, k, l.2]
/-- Without that limit it is at most `25/9`. -/
theorem uncapped {C D m : Nat} {w} (h : Enough 2 C 9 w D) (hm : ∀ t c, t < 2 → c < C → w t c ≤ m) :
    9 * used 2 C 9 m w ≤ 25 * D := by
  have g := global_bound (by decide) h hm
  have l := low_le m D
  have e : 9 - 1 = 8 := rfl
  rw [e] at g
  generalize used 2 C 9 m w = N at *
  generalize low m D = r at *
  lin_int [] [N, D, r] [g, l.2]

/-- Each window has one channel of its own with `d` messages, and nine more channels have `e`
messages in the first window. -/
def leaders (d e t c : Nat) : Nat := if t = 0 then (if c = 0 then d else if c = 1 then 0 else e) else (if c = 1 then d else 0)
def longest : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => let a := longest n f; bif Nat.ble a (f n) then f n else a
/-- Both bounds are reached: 11 waves against 4, and 25 against 9. -/
theorem both_met : (used 2 11 9 8 (leaders 4 3) = 11 ∧ longest 11 (fun c => sum 2 fun t => leaders 4 3 t c) = 4 ∧
      total 2 11 (leaders 4 3) = 35 ∧ 35 ≤ 9 * 4) ∧
    used 2 11 9 9 (leaders 9 7) = 25 ∧ longest 11 (fun c => sum 2 fun t => leaders 9 7 t c) = 9 ∧
      total 2 11 (leaders 9 7) = 81 ∧ 81 ≤ 9 * 9 := by decide +kernel

/-! ### Uneven channels -/

/-- For nine channels and waves of eight, one layer of `h` messages costs at most
`1 + (h-4)^2/25` waves. -/
theorem layer_uneven : ∀ h, h < 10 → 25 * up 8 h + 8 * h ≤ 25 * (if h = 0 then 0 else 1) + h * h + 16 * (if h = 0 then 0 else 1) := by
  decide +kernel
/-- **The byte case.** `R` layers of at most nine messages, `h` of which hold `8` times as many
squares as messages, need at most `41/25` of the best plan. -/
theorem byte_bound (R D : Nat) (h : Nat → Nat) (h9 : ∀ i, i < R → h i < 10) (hR : R ≤ D)
    (g : (sum R fun i => h i * h i) = 8 * sum R h) : 25 * (sum R fun i => up 8 (h i)) ≤ 41 * D := by
  have one (x : Nat) : (if x = 0 then 0 else 1) ≤ 1 := by
    by_cases e : x = 0
    · simp only [e, ↓reduceIte]; exact Nat.zero_le _
    · simp only [e, ↓reduceIte]; exact Nat.le_refl _
  have a : (sum R fun i => 25 * up 8 (h i) + 8 * h i) ≤ sum R fun i => h i * h i + 41 := by
    apply sum_le; intro i hi
    have b := layer_uneven (h i) (h9 i hi)
    have c := one (h i)
    generalize (if h i = 0 then 0 else 1) = z at *
    refine Nat.le_trans b ?_
    generalize h i * h i = s
    lin_int [] [z, s] [c]
  rw [sum_add, sum_add, sum_mul, sum_mul, sum_const, g] at a
  have := Nat.le_of_add_le_add_right (Nat.le_trans a (Nat.le_of_eq (Nat.add_comm _ _)))
  exact Nat.le_trans this (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hR)

/-- It is reached: four windows with one layer of 4 and four layers of 9, and five windows with one
layer of 4. They need 41 waves against 25, and the squares add up to 8 times the messages. -/
theorem byte_met : 4 * (up 8 4 + 4 * up 8 9) + 5 * up 8 4 = 41 ∧ 4 * (1 + 4) + 5 * 1 = 25 ∧
    4 * (4 + 4 * 9) = 4 * (8 * (1 + 4)) ∧ 4 * (4 * 4 + 4 * (9 * 9)) + 5 * (4 * 4) = 8 * (4 * (4 + 4 * 9) + 5 * 4) := by
  decide +kernel

end Eim1.Waves
