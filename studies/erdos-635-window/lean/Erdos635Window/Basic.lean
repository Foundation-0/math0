/-!
# Erdős Problem 635: definitions and prefix-sum toolkit

`S f n = f 1 + ⋯ + f n`. A set `A ⊆ {1, …, N}` is encoded by its indicator `A : Nat → Bool`,
and `card A N = #(A ∩ {1, …, N})`.
-/

namespace Erdos635Window

def S (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => S f n + f (n + 1)

theorem S_succ (f : Nat → Nat) (n : Nat) : S f (n + 1) = S f n + f (n + 1) := rfl

theorem S_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) : S f a ≤ S f b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; exact Nat.le_refl _
    · have := ih (by omega); rw [S_succ]; omega

theorem S_pair (f g : Nat → Nat) {a b : Nat}
    (hfg : ∀ i, a < i → i ≤ b → f i + g i ≤ 1) (h : a ≤ b) :
    S f b + S g b ≤ S f a + S g a + (b - a) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; omega
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; omega
    · have h1 := ih (fun i hi1 hi2 => hfg i hi1 (by omega)) (by omega)
      have h2 := hfg (b + 1) (by omega) (by omega)
      rw [S_succ, S_succ]; omega

theorem S_lip (f : Nat → Nat) {a b : Nat}
    (hf : ∀ i, a < i → i ≤ b → f i ≤ 1) (h : a ≤ b) :
    S f b ≤ S f a + (b - a) := by
  have := S_pair f (fun _ => 0) (fun i h1 h2 => by have := hf i h1 h2; omega) h
  have hz : ∀ n, S (fun _ => 0) n = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [S_succ, ih]
  rw [hz, hz] at this; omega

theorem S_parity_aux (f : Nat → Nat) (n : Nat) :
    S f (2 * n) = S (fun i => f (2 * i - 1)) n + S (fun i => f (2 * i)) n ∧
    S f (2 * n + 1) = S (fun i => f (2 * i - 1)) (n + 1) + S (fun i => f (2 * i)) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [S]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : S f (2 * (n + 1)) = S f (2 * n + 1) + f (2 * n + 2) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]; rfl
    have e2 : S f (2 * (n + 1) + 1) = S f (2 * n + 1) + f (2 * n + 2) + f (2 * n + 3) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega]; rfl
    have e3 : S (fun i => f (2 * i)) (n + 1) = S (fun i => f (2 * i)) n + f (2 * n + 2) := by
      rw [S_succ]; rfl
    have e4 : S (fun i => f (2 * i - 1)) (n + 1 + 1)
        = S (fun i => f (2 * i - 1)) (n + 1) + f (2 * n + 3) := by
      rw [S_succ]; rfl
    constructor
    · rw [e1, e3, h2]; omega
    · rw [e2, e3, e4, h2]; omega

theorem S_parity (f : Nat → Nat) (N : Nat) :
    S f N = S (fun i => f (2 * i - 1)) ((N + 1) / 2) + S (fun i => f (2 * i)) (N / 2) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, N = 2 * k ∨ N = 2 * k + 1 := ⟨N / 2, by omega⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
    exact (S_parity_aux f k).1
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
    exact (S_parity_aux f k).2

theorem S_mod3_aux (f : Nat → Nat) (n : Nat) :
    S f (3 * n) = S (fun i => f (3 * i - 2)) n + S (fun i => f (3 * i - 1)) n
        + S (fun i => f (3 * i)) n ∧
    S f (3 * n + 1) = S (fun i => f (3 * i - 2)) (n + 1) + S (fun i => f (3 * i - 1)) n
        + S (fun i => f (3 * i)) n ∧
    S f (3 * n + 2) = S (fun i => f (3 * i - 2)) (n + 1) + S (fun i => f (3 * i - 1)) (n + 1)
        + S (fun i => f (3 * i)) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [S], by simp [S]⟩
  | succ n ih =>
    obtain ⟨_, _, h3⟩ := ih
    have a1 : S f (3 * (n + 1)) = S f (3 * n + 2) + f (3 * n + 3) := by
      rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega]; rfl
    have a2 : S f (3 * (n + 1) + 1) = S f (3 * n + 2) + f (3 * n + 3) + f (3 * n + 4) := by
      rw [show 3 * (n + 1) + 1 = (3 * n + 2) + 1 + 1 by omega]; rfl
    have a3 : S f (3 * (n + 1) + 2)
        = S f (3 * n + 2) + f (3 * n + 3) + f (3 * n + 4) + f (3 * n + 5) := by
      rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 1 + 1 + 1 by omega]; rfl
    have b3 : S (fun i => f (3 * i)) (n + 1) = S (fun i => f (3 * i)) n + f (3 * n + 3) := by
      rw [S_succ]; rfl
    have b1 : S (fun i => f (3 * i - 2)) (n + 1 + 1)
        = S (fun i => f (3 * i - 2)) (n + 1) + f (3 * n + 4) := by
      rw [S_succ]; rfl
    have b2 : S (fun i => f (3 * i - 1)) (n + 1 + 1)
        = S (fun i => f (3 * i - 1)) (n + 1) + f (3 * n + 5) := by
      rw [S_succ]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [a1, b3, h3]; omega
    · rw [a2, b3, b1, h3]; omega
    · rw [a3, b3, b1, b2, h3]; omega

theorem S_mod3 (f : Nat → Nat) (N : Nat) :
    S f N = S (fun i => f (3 * i - 2)) ((N + 2) / 3) + S (fun i => f (3 * i - 1)) ((N + 1) / 3)
        + S (fun i => f (3 * i)) (N / 3) := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, N = 3 * k ∨ N = 3 * k + 1 ∨ N = 3 * k + 2 :=
    ⟨N / 3, by omega⟩
  · rw [show (3 * k + 2) / 3 = k by omega, show (3 * k + 1) / 3 = k by omega,
      show 3 * k / 3 = k by omega]
    exact (S_mod3_aux f k).1
  · rw [show (3 * k + 1 + 2) / 3 = k + 1 by omega, show (3 * k + 1 + 1) / 3 = k by omega,
      show (3 * k + 1) / 3 = k by omega]
    exact (S_mod3_aux f k).2.1
  · rw [show (3 * k + 2 + 2) / 3 = k + 1 by omega, show (3 * k + 2 + 1) / 3 = k + 1 by omega,
      show (3 * k + 2) / 3 = k by omega]
    exact (S_mod3_aux f k).2.2


/-- `a < b` conflict: the difference is at least `t` and divides the larger endpoint. -/
def Conflict (t a b : Nat) : Prop := a < b ∧ t ≤ b - a ∧ (b - a) ∣ b

/-- `A ⊆ {1, …, N}` is admissible when no two of its elements conflict. -/
def Admissible (t N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a b, 1 ≤ a → b ≤ N → A a = true → A b = true → ¬ Conflict t a b

def ind (A : Nat → Bool) (k : Nat) : Nat := if A k = true then 1 else 0

/-- `card A N = #(A ∩ {1, …, N})`. -/
def card (A : Nat → Bool) (N : Nat) : Nat := S (ind A) N

/-- `v` is the largest size of an admissible subset of `{1, …, N}`. -/
def IsMaxCard (t N v : Nat) : Prop :=
  (∀ A, Admissible t N A → card A N ≤ v) ∧ ∃ A, Admissible t N A ∧ card A N = v

/-- Closed form: `N` up to `2t - 1`, then `⌈N/2⌉ + t - 1 + max(0, ⌊N/8⌋ - ⌊(t-1)/2⌋)`. -/
def F (t N : Nat) : Nat :=
  if N ≤ 2 * t - 1 then N else (N + 1) / 2 + t - 1 + (N / 8 - (t - 1) / 2)

theorem ind_le (A : Nat → Bool) (k : Nat) : ind A k ≤ 1 := by
  unfold ind; split <;> omega

theorem ind_pair {t N : Nat} {A : Nat → Bool} (hA : Admissible t N A) {a b : Nat}
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ N) (ht : t ≤ b - a) (hd : (b - a) ∣ b) :
    ind A a + ind A b ≤ 1 := by
  unfold ind
  by_cases h1 : A a = true
  · by_cases h2 : A b = true
    · exact absurd ⟨hab, ht, hd⟩ (hA a b ha hb h1 h2)
    · simp [h1, h2]
  · simp [h1]; split <;> omega

theorem card_le (A : Nat → Bool) (N : Nat) : card A N ≤ N := by
  have := S_lip (ind A) (a := 0) (b := N) (fun i _ _ => ind_le A i) (Nat.zero_le _)
  unfold card; simp [S] at this; omega

theorem S_zero (f : Nat → Nat) : S f 0 = 0 := rfl

theorem S_pred (f : Nat → Nat) {n : Nat} (h : 1 ≤ n) : S f n = S f (n - 1) + f n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]; rfl

theorem S_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) :
    S f n = S g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S_succ, S_succ, ih (fun i h1 h2 => h i h1 (by omega)), h (n + 1) (by omega) (by omega)]

theorem div3_sum (n : Nat) : (n + 2) / 3 + (n + 1) / 3 + n / 3 = n := by omega

theorem F_of_le {t N : Nat} (h : N ≤ 2 * t - 1) : F t N = N := by
  unfold F; split <;> omega

theorem F_of_ge {t N : Nat} (h : 2 * t ≤ N) :
    F t N = (N + 1) / 2 + t - 1 + (N / 8 - (t - 1) / 2) := by
  unfold F; split <;> omega

/-- Combining `S_pair` with `ind_pair`: a family of conflicting pairs `(p i, q i)`. -/
theorem pairS {t N : Nat} {A : Nat → Bool} (hA : Admissible t N A) (p q : Nat → Nat)
    {a b : Nat} (hab : a ≤ b)
    (h : ∀ i, a < i → i ≤ b →
      1 ≤ p i ∧ p i < q i ∧ q i ≤ N ∧ t ≤ q i - p i ∧ (q i - p i) ∣ q i) :
    S (fun i => ind A (p i)) b + S (fun i => ind A (q i)) b ≤
      S (fun i => ind A (p i)) a + S (fun i => ind A (q i)) a + (b - a) :=
  S_pair _ _ (fun i h1 h2 =>
    let ⟨x1, x2, x3, x4, x5⟩ := h i h1 h2
    ind_pair hA x1 x2 x3 x4 x5) hab

/-- Uniqueness of the extremal value. -/
theorem IsMaxCard.unique {t N v w : Nat} (hv : IsMaxCard t N v) (hw : IsMaxCard t N w) :
    v = w := by
  obtain ⟨hv1, A, hA, rfl⟩ := hv
  obtain ⟨hw1, B, hB, rfl⟩ := hw
  have := hv1 B hB
  have := hw1 A hA
  omega

end Erdos635Window
