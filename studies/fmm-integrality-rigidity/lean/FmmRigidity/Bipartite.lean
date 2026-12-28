/-!
# Independent sets in a biregular conflict graph

Vertices are `Fin N`; `A` and `B` are Boolean predicates and `E a b` is the conflict relation.
If every vertex of `B` has at least `dB` neighbours in `A` and every vertex of `A` has at most
`dA` neighbours in `B`, then an independent set `I` satisfies
`dB * |I ∩ B| ≤ dA * |A \ I|` (Theorem 3). With `dB = 2 * dA` this gives `|I| + |I ∩ B| ≤ |A|`,
and `|I| = |A|` forces `I = A`.
-/

set_option linter.unusedSimpArgs false

namespace FmmRigidity

/-- Sum of natural numbers over `Fin n`. -/
def nsum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + nsum n (fun i => f i.succ)

/-- Indicator of a Boolean. -/
def ind (x : Bool) : Nat := bif x then 1 else 0

/-- Number of `i : Fin n` with `p i = true`. -/
def cnt (n : Nat) (p : Fin n → Bool) : Nat := nsum n (fun i => ind (p i))

theorem nsum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) : nsum n f = nsum n g := by
  have : f = g := funext h
  rw [this]

theorem nsum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) : nsum n f ≤ nsum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem nsum_add (n : Nat) (f g : Fin n → Nat) :
    nsum n (fun i => f i + g i) = nsum n f + nsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f 0 + g 0 + nsum n (fun i => f i.succ + g i.succ) = f 0 + nsum n (fun i => f i.succ)
      + (g 0 + nsum n (fun i => g i.succ))
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    simp only [Nat.add_assoc, Nat.add_left_comm (g 0)]

theorem mul_nsum (n c : Nat) (f : Fin n → Nat) : c * nsum n f = nsum n (fun i => c * f i) := by
  induction n with
  | zero => exact Nat.mul_zero c
  | succ n ih =>
    show c * (f 0 + nsum n (fun i => f i.succ)) = c * f 0 + nsum n (fun i => c * f i.succ)
    rw [Nat.mul_add, ih]

theorem nsum_zero (n : Nat) : nsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show 0 + nsum n (fun _ => 0) = 0; rw [ih]

theorem nsum_comm (n m : Nat) (f : Fin n → Fin m → Nat) :
    nsum n (fun i => nsum m (fun j => f i j)) = nsum m (fun j => nsum n (fun i => f i j)) := by
  induction n with
  | zero => exact (nsum_zero m).symm
  | succ n ih =>
    show nsum m (fun j => f 0 j) + nsum n (fun i => nsum m (fun j => f i.succ j)) = _
    rw [ih (fun i j => f i.succ j), ← nsum_add]
    rfl

theorem eq_zero_of_nsum_eq_zero {n : Nat} {f : Fin n → Nat} (h : nsum n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    have h' : f 0 + nsum n (fun i => f i.succ) = 0 := h
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.eq_zero_of_add_eq_zero_right h'
    | succ i => exact ih (Nat.eq_zero_of_add_eq_zero_left h') i

theorem cnt_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) : cnt n p = cnt n q :=
  nsum_congr fun i => by rw [h i]

theorem cnt_split (n : Nat) (p q : Fin n → Bool) :
    cnt n p = cnt n (fun i => p i && q i) + cnt n (fun i => p i && !q i) := by
  unfold cnt
  rw [← nsum_add]
  apply nsum_congr; intro i
  show ind (p i) = ind (p i && q i) + ind (p i && !q i)
  cases p i <;> cases q i <;> rfl

theorem cnt_zero_iff {n : Nat} {p : Fin n → Bool} (h : cnt n p = 0) : ∀ i, p i = false := by
  intro i
  have hi := eq_zero_of_nsum_eq_zero h i
  revert hi
  cases p i
  · intro _; rfl
  · intro hi; exact absurd hi (by decide)

theorem ind_mul_le (x : Bool) (a b : Nat) (h : x = true → a ≤ b) : a * ind x ≤ ind x * b := by
  cases x
  · show a * 0 ≤ 0 * b; rw [Nat.mul_zero, Nat.zero_mul]; exact Nat.le_refl 0
  · show a * 1 ≤ 1 * b; rw [Nat.mul_one, Nat.one_mul]; exact h rfl

/-- **Theorem 3.** Double counting the conflicts between `I ∩ B` and `A`. -/
theorem biregular_conflict_bound {N : Nat} (dA dB : Nat) (A B I : Fin N → Bool)
    (E : Fin N → Fin N → Bool)
    (hB : ∀ b, B b = true → dB ≤ cnt N (fun a => A a && E a b))
    (hA : ∀ a, A a = true → cnt N (fun b => B b && E a b) ≤ dA)
    (hI : ∀ a b, A a = true → B b = true → E a b = true → I a = true → I b = false) :
    dB * cnt N (fun b => B b && I b) ≤ dA * cnt N (fun a => A a && !I a) := by
  unfold cnt
  rw [mul_nsum, mul_nsum]
  -- each vertex of `I ∩ B` sees at least `dB` conflicts
  have step1 : nsum N (fun b => dB * ind (B b && I b)) ≤
      nsum N (fun b => nsum N (fun a => ind (B b && I b) * ind (A a && E a b))) := by
    apply nsum_le; intro b
    rw [← mul_nsum]
    exact ind_mul_le _ _ _ fun h => hB b (by revert h; cases B b <;> simp)
  -- each vertex of `A` receives at most `dA` conflicts, and none if it lies in `I`
  have step2 : ∀ a, nsum N (fun b => ind (B b && I b) * ind (A a && E a b)) ≤
      dA * ind (A a && !I a) := by
    intro a
    by_cases hAa : A a = true
    · by_cases hIa : I a = true
      · have hz : ∀ b, ind (B b && I b) * ind (A a && E a b) = 0 := by
          intro b
          cases hBb : B b
          · simp [ind]
          · cases hEb : E a b
            · simp [ind]
            · simp [hI a b hAa hBb hEb hIa, ind]
        rw [nsum_congr hz, nsum_zero]
        exact Nat.zero_le _
      · have hIa' : I a = false := by
          cases h : I a
          · rfl
          · exact absurd h hIa
        have hb : ∀ b, ind (B b && I b) * ind (A a && E a b) ≤ ind (B b && E a b) := by
          intro b
          rw [hAa]
          cases B b <;> cases I b <;> cases E a b <;> decide
        have e : dA * ind (A a && !I a) = dA := by
          rw [hAa, hIa']
          show dA * 1 = dA
          rw [Nat.mul_one]
        rw [e]
        exact Nat.le_trans (nsum_le hb) (hA a hAa)
    · have hAa' : A a = false := by
        cases h : A a
        · rfl
        · exact absurd h hAa
      have hz : ∀ b, ind (B b && I b) * ind (A a && E a b) = 0 := by
        intro b
        simp [hAa', ind]
      rw [nsum_congr hz, nsum_zero]
      exact Nat.zero_le _
  rw [nsum_comm] at step1
  exact Nat.le_trans step1 (nsum_le step2)

theorem two_mul_le_self {k : Nat} (h : 2 * k ≤ k) : k = 0 := by
  rw [Nat.two_mul] at h
  exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left (Nat.le_trans h (Nat.le_refl (k + 0))))

/-- The case `dB = 2 * dA` used for the `⟨4,4,4⟩` scheme. -/
theorem conflict_count_bound {N : Nat} (d : Nat) (hd : 0 < d) (A B I : Fin N → Bool)
    (E : Fin N → Fin N → Bool)
    (hB : ∀ b, B b = true → 2 * d ≤ cnt N (fun a => A a && E a b))
    (hA : ∀ a, A a = true → cnt N (fun b => B b && E a b) ≤ d)
    (hI : ∀ a b, A a = true → B b = true → E a b = true → I a = true → I b = false)
    (hcover : ∀ x, I x = true → A x = true ∨ B x = true)
    (hdisj : ∀ x, A x = true → B x = false) :
    2 * cnt N (fun b => B b && I b) ≤ cnt N (fun a => A a && !I a) ∧
    cnt N I + cnt N (fun b => B b && I b) ≤ cnt N A ∧
    (cnt N I = cnt N A → ∀ x, I x = A x) := by
  have main := biregular_conflict_bound d (2 * d) A B I E hB hA hI
  have h2 : 2 * cnt N (fun b => B b && I b) ≤ cnt N (fun a => A a && !I a) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [← Nat.mul_assoc, Nat.mul_comm d 2]
    exact main
  have hI' : cnt N I = cnt N (fun x => A x && I x) + cnt N (fun b => B b && I b) := by
    rw [cnt_split N I A]
    congr 1
    · exact cnt_congr fun x => Bool.and_comm _ _
    · apply cnt_congr; intro x
      cases hIx : I x
      · cases B x <;> rfl
      · cases hAx : A x
        · have := hcover x hIx
          rw [hAx] at this
          cases this with
          | inl h => exact absurd h (by decide)
          | inr h => rw [h]; rfl
        · rw [hdisj x hAx]; rfl
  have hA' := cnt_split N A I
  refine ⟨h2, ?_, ?_⟩
  · rw [hI', hA', Nat.add_assoc]
    apply Nat.add_le_add_left
    rw [← Nat.two_mul]
    exact h2
  · intro heq
    rw [hI', hA'] at heq
    have hkm := Nat.add_left_cancel heq
    rw [← hkm] at h2
    have hk := two_mul_le_self h2
    have hm : cnt N (fun a => A a && !I a) = 0 := by rw [← hkm, hk]
    have z1 := cnt_zero_iff hk
    have z2 := cnt_zero_iff hm
    intro x
    have e1 := z1 x
    have e2 := z2 x
    have e3 := hcover x
    revert e1 e2 e3
    cases I x <;> cases A x <;> cases B x <;> simp
end FmmRigidity
