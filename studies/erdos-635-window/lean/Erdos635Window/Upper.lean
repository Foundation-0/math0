import Erdos635Window.Basic

/-!
# Upper bounds

`upper_low` (`N < 4t`) uses the doubling pairs `(j, 2j)`. `upper_mid_gen` (`4t ≤ N < 6t`) uses
the matching
* `(j, 2j)` for `t ≤ j ≤ 2t - 1`,
* `(j, 2j)` for odd `j` with `2t < j ≤ ⌊N/2⌋`,
* `(3d, 4d)` for odd `d` with `t ≤ d ≤ ⌊N/4⌋`,

which leaves unmatched only `{1, …, t - 1}`, the odd numbers in `[2t, N]` outside the matching,
and the multiples of `8` in `[4t, N]`. An extra saving `δ` on the multiples of `8` is passed in
as a hypothesis; `upper_boundary` supplies `δ = 1` from the pair `(4t, 5t)` when `8 ∣ t`.
-/

namespace Erdos635Window

/-- Upper bound for `N < 4t`: the doubling pairs `(j, 2j)`, `t ≤ j ≤ ⌊N/2⌋`. -/
theorem upper_low {t N : Nat} {A : Nat → Bool} (ht : 1 ≤ t) (hN : N < 4 * t)
    (hA : Admissible t N A) : card A N ≤ F t N := by
  unfold F
  split
  · exact card_le A N
  · rename_i hN2
    have hx : ∀ i, ind A i ≤ 1 := ind_le A
    have P1 := S_parity (ind A) N
    have P2 := S_parity (ind A) (N / 2)
    have P3 := S_parity (ind A) (t - 1)
    have Pr := S_pair (ind A) (fun i => ind A (2 * i)) (a := t - 1) (b := N / 2)
      (fun i h1 h2 => ind_pair hA (a := i) (b := 2 * i) (by omega) (by omega) (by omega)
        (by omega) ⟨2, by omega⟩) (by omega)
    have L1 := S_lip (fun i => ind A (2 * i - 1)) (a := (N / 2 + 1) / 2) (b := (N + 1) / 2)
      (fun i _ _ => hx _) (by omega)
    have L2 := S_lip (fun i => ind A (2 * i)) (a := N / 2 / 2) (b := t - 1)
      (fun i _ _ => hx _) (by omega)
    have L3 := S_lip (fun i => ind A (2 * i - 1)) (a := 0) (b := t / 2)
      (fun i _ _ => hx _) (by omega)
    have L4 := S_lip (fun i => ind A (2 * i)) (a := 0) (b := (t - 1) / 2)
      (fun i _ _ => hx _) (by omega)
    simp only [S] at L3 L4
    unfold card
    rw [show (t - 1 + 1) / 2 = t / 2 by omega] at P3
    omega

/-- The linear bookkeeping of `upper_mid_gen`, isolated from the prefix sums. -/
theorem mid_arith {X0 On1 Em EOL EEq E84Q E80r Ma1 Mb2 Mc3 OL Mb1 Mbb2 Mcb3 Sf2 Ot Et1 E2 EOt
      EEt1 E84s E80u Sft1 MbQ Mbs : Nat}
    {n1 L Q r u s t a1 a2 a3 b1 b2 b3 δ : Nat}
    (P1 : X0 = On1 + Em) (P3 : Em = EOL + EEq) (P5 : EEq = E84Q + E80r)
    (P7 : On1 = Ma1 + Mb2 + Mc3) (P8 : OL = Mb1 + Mbb2 + Mcb3) (P2 : Sf2 = Ot + Et1)
    (P4 : E2 = EOt + EEt1) (P6 : EEt1 = E84s + E80u)
    (Pr1 : Sf2 + E2 ≤ Sft1 + Et1 + (2 * t - 1 - (t - 1))) (C1 : Sft1 ≤ t - 1)
    (Pr2 : OL + EOL ≤ Ot + EOt + (L - t)) (Pr3 : MbQ + E84Q ≤ Mbs + E84s + (Q - s))
    (L5 : E80r + δ ≤ E80u + (r - u)) (L6 : Ma1 ≤ Mb1 + (a1 - b1)) (L7 : Mc3 ≤ Mcb3 + (a3 - b3))
    (L8 : Mb2 ≤ MbQ + (a2 - Q)) (L9 : Mbs ≤ Mbb2 + (s - b2))
    (ha : a1 + a2 + a3 = n1) (hb : b1 + b2 + b3 = L) (o1 : b1 ≤ a1) (o3 : b3 ≤ a3)
    (o2 : Q ≤ a2) (o4 : b2 ≤ s) (o5 : s ≤ Q) (o6 : u ≤ r) (o7 : t ≤ L) (ht : 1 ≤ t) :
    X0 + δ ≤ n1 + t - 1 + (r - u) := by
  omega

theorem S_le (f : Nat → Nat) (hf : ∀ i, f i ≤ 1) (n : Nat) : S f n ≤ n := by
  have := S_lip f (a := 0) (b := n) (fun i _ _ => hf i) (Nat.zero_le _)
  rw [S_zero] at this; omega

theorem S_parity_odd (f : Nat → Nat) {t : Nat} (ht : 1 ≤ t) :
    S f (2 * t - 1) = S (fun i => f (2 * i - 1)) t + S (fun i => f (2 * i)) (t - 1) := by
  have := S_parity f (2 * t - 1)
  rw [show (2 * t - 1 + 1) / 2 = t by omega, show (2 * t - 1) / 2 = t - 1 by omega] at this
  exact this

theorem S_parity_pred (f : Nat → Nat) {t : Nat} (ht : 1 ≤ t) :
    S f (t - 1) = S (fun i => f (2 * i - 1)) (t / 2) + S (fun i => f (2 * i)) ((t - 1) / 2) := by
  have := S_parity f (t - 1)
  rw [show (t - 1 + 1) / 2 = t / 2 by omega] at this
  exact this

/-- The index inequalities used by `upper_mid_gen`. -/
theorem mid_index {t N : Nat} (ht : 1 ≤ t) (h4 : 4 * t ≤ N) (h6 : N < 6 * t) :
    N / 2 / 2 / 2 = N / 8 ∧
    ((N + 1) / 2 + 2) / 3 + ((N + 1) / 2 + 1) / 3 + (N + 1) / 2 / 3 = (N + 1) / 2 ∧
    ((N / 2 + 1) / 2 + 2) / 3 + ((N / 2 + 1) / 2 + 1) / 3 + (N / 2 + 1) / 2 / 3
      = (N / 2 + 1) / 2 ∧
    t ≤ (N / 2 + 1) / 2 ∧ t / 2 ≤ (N / 2 / 2 + 1) / 2 ∧ (t - 1) / 2 ≤ N / 2 / 2 / 2 ∧
    ((N / 2 + 1) / 2 + 2) / 3 ≤ ((N + 1) / 2 + 2) / 3 ∧ (N / 2 + 1) / 2 / 3 ≤ (N + 1) / 2 / 3 ∧
    (N / 2 / 2 + 1) / 2 ≤ ((N + 1) / 2 + 1) / 3 ∧ ((N / 2 + 1) / 2 + 1) / 3 ≤ t / 2 ∧
    2 * t ≤ N :=
  ⟨by omega, div3_sum _, div3_sum _, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- Upper bound for `4t ≤ N < 6t`, with an optional extra saving `δ` among the multiples of 8. -/
theorem upper_mid_gen {t N δ : Nat} {A : Nat → Bool} (ht : 1 ≤ t) (h4 : 4 * t ≤ N)
    (h6 : N < 6 * t) (hA : Admissible t N A)
    (hδ : S (fun i => ind A (2 * (2 * (2 * i)))) (N / 2 / 2 / 2) + δ ≤
      S (fun i => ind A (2 * (2 * (2 * i)))) ((t - 1) / 2) + (N / 2 / 2 / 2 - (t - 1) / 2)) :
    card A N + δ ≤ F t N := by
  -- the three families of conflicting pairs
  have Pr1 : S (fun i => ind A i) (2 * t - 1) + S (fun i => ind A (2 * i)) (2 * t - 1) ≤
      S (fun i => ind A i) (t - 1) + S (fun i => ind A (2 * i)) (t - 1) + (2 * t - 1 - (t - 1)) :=
    pairS hA (fun i => i) (fun i => 2 * i) (by omega)
      (fun i h1 h2 => ⟨by omega, by omega, by omega, by omega, ⟨2, by omega⟩⟩)
  have Pr2 : S (fun i => ind A (2 * i - 1)) ((N / 2 + 1) / 2)
        + S (fun i => ind A (2 * (2 * i - 1))) ((N / 2 + 1) / 2) ≤
      S (fun i => ind A (2 * i - 1)) t + S (fun i => ind A (2 * (2 * i - 1))) t
        + ((N / 2 + 1) / 2 - t) :=
    pairS hA (fun i => 2 * i - 1) (fun i => 2 * (2 * i - 1)) (by omega)
      (fun i h1 h2 => ⟨by omega, by omega, by omega, by omega, ⟨2, by omega⟩⟩)
  have Pr3 : S (fun i => ind A (2 * (3 * i - 1) - 1)) ((N / 2 / 2 + 1) / 2)
        + S (fun i => ind A (2 * (2 * (2 * i - 1)))) ((N / 2 / 2 + 1) / 2) ≤
      S (fun i => ind A (2 * (3 * i - 1) - 1)) (t / 2)
        + S (fun i => ind A (2 * (2 * (2 * i - 1)))) (t / 2)
        + ((N / 2 / 2 + 1) / 2 - t / 2) :=
    pairS hA (fun i => 2 * (3 * i - 1) - 1) (fun i => 2 * (2 * (2 * i - 1))) (by omega)
      (fun i h1 h2 => ⟨by omega, by omega, by omega, by omega, ⟨4, by omega⟩⟩)
  -- index facts
  obtain ⟨e8, r1, r2, r4, r5, r6, r7, r8, r9, r10, h2t⟩ := mid_index ht h4 h6
  -- trivial bounds
  have hx : ∀ i, ind A i ≤ 1 := ind_le A
  have C1 : S (fun i => ind A i) (t - 1) ≤ t - 1 := S_le _ (fun i => hx i) _
  have L6 := S_lip (fun i => ind A (2 * (3 * i - 2) - 1)) (a := ((N / 2 + 1) / 2 + 2) / 3)
    (b := ((N + 1) / 2 + 2) / 3) (fun i _ _ => hx _) r7
  have L7 := S_lip (fun i => ind A (2 * (3 * i) - 1)) (a := (N / 2 + 1) / 2 / 3)
    (b := (N + 1) / 2 / 3) (fun i _ _ => hx _) r8
  have L8 := S_lip (fun i => ind A (2 * (3 * i - 1) - 1)) (a := (N / 2 / 2 + 1) / 2)
    (b := ((N + 1) / 2 + 1) / 3) (fun i _ _ => hx _) r9
  have L9 := S_lip (fun i => ind A (2 * (3 * i - 1) - 1)) (a := ((N / 2 + 1) / 2 + 1) / 3)
    (b := t / 2) (fun i _ _ => hx _) r10
  -- residue-class decompositions
  have P1 : S (ind A) N = S (fun i => ind A (2 * i - 1)) ((N + 1) / 2)
      + S (fun i => ind A (2 * i)) (N / 2) := S_parity _ _
  have P2 : S (fun i => ind A i) (2 * t - 1) = S (fun i => ind A (2 * i - 1)) t
      + S (fun i => ind A (2 * i)) (t - 1) := S_parity_odd _ ht
  have P3 : S (fun i => ind A (2 * i)) (N / 2) = S (fun i => ind A (2 * (2 * i - 1)))
      ((N / 2 + 1) / 2) + S (fun i => ind A (2 * (2 * i))) (N / 2 / 2) := S_parity _ _
  have P4 : S (fun i => ind A (2 * i)) (2 * t - 1) = S (fun i => ind A (2 * (2 * i - 1))) t
      + S (fun i => ind A (2 * (2 * i))) (t - 1) := S_parity_odd _ ht
  have P5 : S (fun i => ind A (2 * (2 * i))) (N / 2 / 2)
      = S (fun i => ind A (2 * (2 * (2 * i - 1)))) ((N / 2 / 2 + 1) / 2)
        + S (fun i => ind A (2 * (2 * (2 * i)))) (N / 2 / 2 / 2) := S_parity _ _
  have P6 : S (fun i => ind A (2 * (2 * i))) (t - 1)
      = S (fun i => ind A (2 * (2 * (2 * i - 1)))) (t / 2)
        + S (fun i => ind A (2 * (2 * (2 * i)))) ((t - 1) / 2) := S_parity_pred _ ht
  have P7 : S (fun i => ind A (2 * i - 1)) ((N + 1) / 2)
      = S (fun i => ind A (2 * (3 * i - 2) - 1)) (((N + 1) / 2 + 2) / 3)
        + S (fun i => ind A (2 * (3 * i - 1) - 1)) (((N + 1) / 2 + 1) / 3)
        + S (fun i => ind A (2 * (3 * i) - 1)) ((N + 1) / 2 / 3) := S_mod3 _ _
  have P8 : S (fun i => ind A (2 * i - 1)) ((N / 2 + 1) / 2)
      = S (fun i => ind A (2 * (3 * i - 2) - 1)) (((N / 2 + 1) / 2 + 2) / 3)
        + S (fun i => ind A (2 * (3 * i - 1) - 1)) (((N / 2 + 1) / 2 + 1) / 3)
        + S (fun i => ind A (2 * (3 * i) - 1)) ((N / 2 + 1) / 2 / 3) := S_mod3 _ _
  have key := mid_arith P1 P3 P5 P7 P8 P2 P4 P6 Pr1 C1 Pr2 Pr3 hδ L6 L7 L8 L9 r1 r2
    r7 r8 r9 r10 r5 r6 r4 ht
  unfold card
  rw [F_of_ge h2t, ← e8]
  exact key

theorem upper_mid {t N : Nat} {A : Nat → Bool} (ht : 1 ≤ t) (h4 : 4 * t ≤ N) (h6 : N < 6 * t)
    (hA : Admissible t N A) : card A N ≤ F t N :=
  upper_mid_gen (δ := 0) ht h4 h6 hA
    (S_lip _ (fun i _ _ => ind_le A _) (by omega))

/-- `F t N` is an upper bound for every `N < 6t`. -/
theorem upper_six {t N : Nat} {A : Nat → Bool} (ht : 1 ≤ t) (hN : N < 6 * t)
    (hA : Admissible t N A) : card A N ≤ F t N := by
  by_cases h1 : N ≤ 2 * t - 1
  · rw [F_of_le h1]; exact card_le A N
  · by_cases h2 : N < 4 * t
    · exact upper_low ht h2 hA
    · exact upper_mid ht (by omega) hN hA

/-- At `N = 5t` with `8 ∣ t`, the extra conflicting pair `(4t, 5t)` (difference `t`) among the
multiples of `8` lowers the bound by one. -/
theorem upper_boundary {t : Nat} {A : Nat → Bool} (ht : 1 ≤ t) (h8 : t % 8 = 0)
    (hA : Admissible t (5 * t) A) : card A (5 * t) + 1 ≤ F t (5 * t) := by
  obtain ⟨c, rfl⟩ : ∃ c, t = 8 * c := ⟨t / 8, by omega⟩
  refine upper_mid_gen (δ := 1) ht (by omega) (by omega) hA ?_
  have hp := ind_pair hA (a := 2 * (2 * (2 * (4 * c)))) (b := 2 * (2 * (2 * (5 * c))))
    (by omega) (by omega) (by omega) (by omega) ⟨5, by omega⟩
  rw [show 5 * (8 * c) / 2 / 2 / 2 = 5 * c by omega, show (8 * c - 1) / 2 = 4 * c - 1 by omega]
  have e1 := S_pred (fun i => ind A (2 * (2 * (2 * i)))) (n := 5 * c) (by omega)
  have e2 := S_pred (fun i => ind A (2 * (2 * (2 * i)))) (n := 4 * c) (by omega)
  have l := S_lip (fun i => ind A (2 * (2 * (2 * i)))) (a := 4 * c) (b := 5 * c - 1)
    (fun i _ _ => ind_le A _) (by omega)
  omega

end Erdos635Window
