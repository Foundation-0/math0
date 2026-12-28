import WittCarryDualSieve.Reduction

/-!
# Order 3 with `Δ ≤ 3`: the Witt carry is always trivial

For every prime `p` and every shape `n1 × n2 × n3`, every cancelling order-3 tuple of
length `2` or `3` has trivial Witt carry, hence `L_2(p) = B_2^{(1)}(p)` and
`L_3(p) = B_3^{(1)}(p)`.

After killing degenerate terms, each term is zero or has a unit coordinate in every
factor.  Two nondegenerate terms that cancel (possibly together with zero terms) have
proportional first factors.  Three nondegenerate cancelling terms share a mode in which
all three factors are proportional: otherwise a `2 × 2` minor identity for
`t_0 + t_1 ≡ -t_2` produces a product of four units that is `0` mod `p`.
In every case the common factor reduction to order 2 applies.
-/

namespace WittCarryDualSieve

theorem dvd_of_eq_dvd {p x y : Int} (h : p ∣ x) (e : x = y) : p ∣ y := e ▸ h

/-- `B ≡ λ A` from a relation `α A + β B ≡ 0` with `β` a unit. -/
theorem prop_of_relation {p : Int} (hp : EuclidPrime p) {A B : Nat → Int} {α β : Int} {n : Nat}
    (h : ∀ i, i < n → p ∣ α * A i + β * B i) (hβ : ¬ p ∣ β) :
    ∃ lam : Int, ∀ i, i < n → p ∣ B i - lam * A i := by
  obtain ⟨ι, τ, hτ⟩ := hp.inv hβ
  refine ⟨-(α * ι), fun i hi => ?_⟩
  obtain ⟨q, hq⟩ := h i hi
  exact ⟨ι * q - B i * τ, by grind⟩

/-- Two vectors that are not proportional have a unit `2 × 2` minor through any unit
coordinate `i1` of the first. -/
theorem minor_of_nonprop {p : Int} (hp : EuclidPrime p) {A B : Nat → Int} {n i1 : Nat}
    (hA : ¬ p ∣ A i1) (hnp : ¬ ∃ lam : Int, ∀ i, i < n → p ∣ B i - lam * A i) :
    ∃ i2, i2 < n ∧ ¬ p ∣ A i1 * B i2 - A i2 * B i1 := by
  obtain ⟨ι, τ, hτ⟩ := hp.inv hA
  refine Classical.byContradiction fun hne => hnp ⟨B i1 * ι, fun i hi => ?_⟩
  have hd : p ∣ A i1 * B i - A i * B i1 :=
    Classical.byContradiction fun h => hne ⟨i, hi, h⟩
  obtain ⟨q, hq⟩ := hd
  exact ⟨ι * q - B i * τ, by grind⟩

/-- `XY - X'Y' ≡ 0` when `X ≡ -T` etc. and `T₁T₂ = T₃T₄`. -/
theorem dvd_prod_sub {p X1 X2 X3 X4 T1 T2 T3 T4 : Int} (h1 : p ∣ X1 + T1) (h2 : p ∣ X2 + T2)
    (h3 : p ∣ X3 + T3) (h4 : p ∣ X4 + T4) (e : T1 * T2 = T3 * T4) : p ∣ X1 * X2 - X3 * X4 := by
  obtain ⟨q1, e1⟩ := h1
  obtain ⟨q2, e2⟩ := h2
  obtain ⟨q3, e3⟩ := h3
  obtain ⟨q4, e4⟩ := h4
  exact ⟨q1 * X2 - T1 * q2 - q3 * X4 + T3 * q4, by grind⟩

section ThreeTerms

variable {p : Int} (hp : EuclidPrime p) {na nb nc : Nat}
  (A0 A1 A2 B0 B1 B2 C0 C1 C2 : Nat → Int)

include hp

/-- If `A1 ≡ λ A0` in a cancelling triple, then `A2 ≡ λ₂ A0` as well. -/
theorem third_prop
    (hc : ∀ i, i < na → ∀ j, j < nb → ∀ k, k < nc →
      p ∣ A0 i * B0 j * C0 k + A1 i * B1 j * C1 k + A2 i * B2 j * C2 k)
    (lam : Int) (h1 : ∀ i, i < na → p ∣ A1 i - lam * A0 i)
    {j2 k2 : Nat} (hj2 : j2 < nb) (hk2 : k2 < nc) (hB : ¬ p ∣ B2 j2) (hC : ¬ p ∣ C2 k2) :
    ∃ lam2 : Int, ∀ i, i < na → p ∣ A2 i - lam2 * A0 i := by
  apply prop_of_relation hp (α := B0 j2 * C0 k2 + lam * (B1 j2 * C1 k2))
    (β := B2 j2 * C2 k2) _ (hp.not_dvd_mul hB hC)
  intro i hi
  obtain ⟨q1, e1⟩ := hc i hi j2 hj2 k2 hk2
  obtain ⟨q2, e2⟩ := h1 i hi
  exact ⟨q1 - q2 * (B1 j2 * C1 k2), by grind⟩

/-- Three nondegenerate cancelling terms cannot be pairwise non-proportional in all
three modes (stated with unit minors). -/
theorem no_three_nonprop
    (hc : ∀ i, i < na → ∀ j, j < nb → ∀ k, k < nc →
      p ∣ A0 i * B0 j * C0 k + A1 i * B1 j * C1 k + A2 i * B2 j * C2 k)
    {iA iB kA kB : Nat} (hiA : iA < na) (hiB : iB < na) (hkA : kA < nc) (hkB : kB < nc)
    (uA : ¬ p ∣ A0 iA) (uB : ¬ p ∣ A1 iB) (wA : ¬ p ∣ C0 kA) (wB : ¬ p ∣ C1 kB)
    {i1 i2 j1 j2 k1 k2 : Nat} (hi1 : i1 < na) (hi2 : i2 < na) (hj1 : j1 < nb) (hj2 : j2 < nb)
    (hk1 : k1 < nc) (hk2 : k2 < nc)
    (DA : ¬ p ∣ A0 i1 * A1 i2 - A0 i2 * A1 i1)
    (DB : ¬ p ∣ B0 j1 * B1 j2 - B0 j2 * B1 j1)
    (DC : ¬ p ∣ C0 k1 * C1 k2 - C0 k2 * C1 k1) : False := by
  let X : Nat → Nat → Nat → Int := fun i j k => A0 i * B0 j * C0 k + A1 i * B1 j * C1 k
  -- `X ≡ -t₂` is rank one mod `p`
  have hR : ∀ i, i < na → ∀ i', i' < na → ∀ k, k < nc → ∀ k', k' < nc →
      p ∣ X i j1 k * X i' j2 k' - X i j2 k * X i' j1 k' := by
    intro i hi i' hi' k hk k' hk'
    exact dvd_prod_sub (T1 := A2 i * B2 j1 * C2 k) (T2 := A2 i' * B2 j2 * C2 k')
      (T3 := A2 i * B2 j2 * C2 k) (T4 := A2 i' * B2 j1 * C2 k')
      (hc i hi j1 hj1 k hk) (hc i' hi' j2 hj2 k' hk') (hc i hi j2 hj2 k hk)
      (hc i' hi' j1 hj1 k' hk') (by grind)
  -- the minor identity
  have hG : ∀ i, i < na → ∀ i', i' < na → ∀ k, k < nc → ∀ k', k' < nc →
      p ∣ A0 i * C0 k * A1 i' * C1 k' - A1 i * C1 k * A0 i' * C0 k' := by
    intro i hi i' hi' k hk k' hk'
    have h := hR i hi i' hi' k hk k' hk'
    have e : X i j1 k * X i' j2 k' - X i j2 k * X i' j1 k'
        = (B0 j1 * B1 j2 - B0 j2 * B1 j1) * (A0 i * C0 k * A1 i' * C1 k' - A1 i * C1 k * A0 i' * C0 k') := by
      simp only [X]; grind
    rw [e] at h
    rcases hp.2 _ _ h with h' | h'
    · exact absurd h' DB
    · exact h'
  have hAA : ∀ i, i < na → p ∣ A0 i * A1 i := by
    intro i hi
    have h := hG i hi i hi k1 hk1 k2 hk2
    have e : A0 i * C0 k1 * A1 i * C1 k2 - A1 i * C1 k1 * A0 i * C0 k2
        = (A0 i * A1 i) * (C0 k1 * C1 k2 - C0 k2 * C1 k1) := by grind
    rw [e] at h
    rcases hp.2 _ _ h with h' | h'
    · exact h'
    · exact absurd h' DC
  have hCC : ∀ k, k < nc → p ∣ C0 k * C1 k := by
    intro k hk
    have h := hG i1 hi1 i2 hi2 k hk k hk
    have e : A0 i1 * C0 k * A1 i2 * C1 k - A1 i1 * C1 k * A0 i2 * C0 k
        = (C0 k * C1 k) * (A0 i1 * A1 i2 - A0 i2 * A1 i1) := by grind
    rw [e] at h
    rcases hp.2 _ _ h with h' | h'
    · exact h'
    · exact absurd h' DA
  have a1 : p ∣ A1 iA := by
    rcases hp.2 _ _ (hAA iA hiA) with h | h
    · exact absurd h uA
    · exact h
  have c1 : p ∣ C1 kA := by
    rcases hp.2 _ _ (hCC kA hkA) with h | h
    · exact absurd h wA
    · exact h
  have h := hG iA hiA iB hiB kA hkA kB hkB
  have h2 : p ∣ A1 iA * C1 kA * A0 iB * C0 kB :=
    Int.dvd_trans a1 (Int.dvd_trans (Int.dvd_mul_right _ (C1 kA))
      (Int.dvd_trans (Int.dvd_mul_right _ (A0 iB)) (Int.dvd_mul_right _ _)))
  have h3 := Int.dvd_add h h2
  rw [Int.sub_add_cancel] at h3
  have := hp.not_dvd_mul (hp.not_dvd_mul (hp.not_dvd_mul uA wA) uB) wB
  exact this h3

/-- **Three-term classification.**  Three nondegenerate cancelling terms have a mode in
which all three factors are proportional to the factor of term `0`. -/
theorem classify_three
    (hc : ∀ i, i < na → ∀ j, j < nb → ∀ k, k < nc →
      p ∣ A0 i * B0 j * C0 k + A1 i * B1 j * C1 k + A2 i * B2 j * C2 k)
    (nA : ∀ (V : Nat → Int), V = A0 ∨ V = A1 ∨ V = A2 → ∃ i, i < na ∧ ¬ p ∣ V i)
    (nB : ∀ (V : Nat → Int), V = B0 ∨ V = B1 ∨ V = B2 → ∃ j, j < nb ∧ ¬ p ∣ V j)
    (nC : ∀ (V : Nat → Int), V = C0 ∨ V = C1 ∨ V = C2 → ∃ k, k < nc ∧ ¬ p ∣ V k) :
    (∃ l1 l2 : Int, ∀ i, i < na → p ∣ A1 i - l1 * A0 i ∧ p ∣ A2 i - l2 * A0 i) ∨
    (∃ l1 l2 : Int, ∀ j, j < nb → p ∣ B1 j - l1 * B0 j ∧ p ∣ B2 j - l2 * B0 j) ∨
    (∃ l1 l2 : Int, ∀ k, k < nc → p ∣ C1 k - l1 * C0 k ∧ p ∣ C2 k - l2 * C0 k) := by
  obtain ⟨iA, hiA, uA⟩ := nA A0 (Or.inl rfl)
  obtain ⟨iB, hiB, uB⟩ := nA A1 (Or.inr (Or.inl rfl))
  obtain ⟨iC, hiC, uC⟩ := nA A2 (Or.inr (Or.inr rfl))
  obtain ⟨jA, hjA, vA⟩ := nB B0 (Or.inl rfl)
  obtain ⟨jC, hjC, vC⟩ := nB B2 (Or.inr (Or.inr rfl))
  obtain ⟨kA, hkA, wA⟩ := nC C0 (Or.inl rfl)
  obtain ⟨kB, hkB, wB⟩ := nC C1 (Or.inr (Or.inl rfl))
  obtain ⟨kC, hkC, wC⟩ := nC C2 (Or.inr (Or.inr rfl))
  by_cases hu : ∃ lam : Int, ∀ i, i < na → p ∣ A1 i - lam * A0 i
  · obtain ⟨l1, h1⟩ := hu
    obtain ⟨l2, h2⟩ := third_prop hp A0 A1 A2 B0 B1 B2 C0 C1 C2 hc l1 h1 hjC hkC vC wC
    exact Or.inl ⟨l1, l2, fun i hi => ⟨h1 i hi, h2 i hi⟩⟩
  by_cases hv : ∃ lam : Int, ∀ j, j < nb → p ∣ B1 j - lam * B0 j
  · obtain ⟨l1, h1⟩ := hv
    have hc' : ∀ j, j < nb → ∀ i, i < na → ∀ k, k < nc →
        p ∣ B0 j * A0 i * C0 k + B1 j * A1 i * C1 k + B2 j * A2 i * C2 k :=
      fun j hj i hi k hk => dvd_of_eq_dvd (hc i hi j hj k hk) (by grind)
    obtain ⟨l2, h2⟩ := third_prop hp B0 B1 B2 A0 A1 A2 C0 C1 C2 hc' l1 h1 hiC hkC uC wC
    exact Or.inr (Or.inl ⟨l1, l2, fun j hj => ⟨h1 j hj, h2 j hj⟩⟩)
  by_cases hw : ∃ lam : Int, ∀ k, k < nc → p ∣ C1 k - lam * C0 k
  · obtain ⟨l1, h1⟩ := hw
    have hc' : ∀ k, k < nc → ∀ j, j < nb → ∀ i, i < na →
        p ∣ C0 k * B0 j * A0 i + C1 k * B1 j * A1 i + C2 k * B2 j * A2 i :=
      fun k hk j hj i hi => dvd_of_eq_dvd (hc i hi j hj k hk) (by grind)
    obtain ⟨l2, h2⟩ := third_prop hp C0 C1 C2 B0 B1 B2 A0 A1 A2 hc' l1 h1 hjC hiC vC uC
    exact Or.inr (Or.inr ⟨l1, l2, fun k hk => ⟨h1 k hk, h2 k hk⟩⟩)
  exfalso
  obtain ⟨i2, hi2, DA⟩ := minor_of_nonprop hp uA hu
  obtain ⟨j2, hj2, DB⟩ := minor_of_nonprop hp vA hv
  obtain ⟨k2, hk2, DC⟩ := minor_of_nonprop hp wA hw
  exact no_three_nonprop hp A0 A1 A2 B0 B1 B2 C0 C1 C2 hc hiA hiB hkA hkB uA uB wA wB
    hiA hi2 hjA hj2 hkA hk2 DA DB DC

end ThreeTerms

/-! ## Zero and nondegenerate terms -/

/-- Term `s` is the zero term. -/
def ZeroTerm (u v w : Nat → Nat → Int) (s : Nat) : Prop :=
  (∀ i, u s i = 0) ∧ (∀ j, v s j = 0) ∧ (∀ k, w s k = 0)

/-- Term `s` has a unit coordinate in each factor. -/
def NonDeg (p : Int) (n1 n2 n3 : Nat) (u v w : Nat → Nat → Int) (s : Nat) : Prop :=
  (∃ i, i < n1 ∧ ¬ p ∣ u s i) ∧ (∃ j, j < n2 ∧ ¬ p ∣ v s j) ∧ (∃ k, k < n3 ∧ ¬ p ∣ w s k)

theorem carryTrivial_of_all_zero (p : Int) (Δ n1 n2 n3 : Nat) (u v w : Nat → Nat → Int)
    (h : ∀ s, s < Δ → ZeroTerm u v w s) : CarryTrivial p Δ n1 n2 n3 u v w := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun i _ j _ k _ => ?_⟩
  dsimp only
  rw [tri_sub_tan]
  apply ssum_dvd; intro s hs
  rw [(h s hs).2.1 j]
  exact ⟨0, by grind⟩

theorem tri_one_term (u v w : Nat → Nat → Int) (Δ s i j k : Nat) (hs : s < Δ)
    (hz : ∀ t, t < Δ → t ≠ s → ZeroTerm u v w t) :
    tri u v w Δ i j k = u s i * v s j * w s k := by
  unfold tri
  rw [← ssum_single (fun t => u t i * v t j * w t k) s Δ hs]
  apply ssum_congr; intro t ht
  by_cases h : t = s
  · simp [h]
  · simp only [h, ite_false]; rw [(hz t ht h).2.1 j]; grind

theorem tri_two_terms (u v w : Nat → Nat → Int) (Δ s s' i j k : Nat) (hs : s < Δ)
    (hs' : s' < Δ) (hne : s ≠ s') (hz : ∀ t, t < Δ → t ≠ s → t ≠ s' → ZeroTerm u v w t) :
    tri u v w Δ i j k = u s i * v s j * w s k + u s' i * v s' j * w s' k := by
  unfold tri
  rw [← ssum_single (fun t => u t i * v t j * w t k) s Δ hs,
    ← ssum_single (fun t => u t i * v t j * w t k) s' Δ hs', ← ssum_add]
  apply ssum_congr; intro t ht
  by_cases h : t = s
  · subst h; simp [hne]
  · by_cases h' : t = s'
    · subst h'; simp [h]
    · simp only [h, h', ite_false]; rw [(hz t ht h h').2.1 j]; grind

/-- A single nondegenerate term among zero terms cannot cancel. -/
theorem single_nondeg_false {p : Int} (hp : EuclidPrime p) {Δ n1 n2 n3 : Nat}
    {u v w : Nat → Nat → Int} {s : Nat} (hs : s < Δ)
    (hz : ∀ t, t < Δ → t ≠ s → ZeroTerm u v w t) (hn : NonDeg p n1 n2 n3 u v w s)
    (hc : Cancels p Δ n1 n2 n3 u v w) : False := by
  obtain ⟨⟨i, hi, hu⟩, ⟨j, hj, hv⟩, ⟨k, hk, hw⟩⟩ := hn
  have h := hc i hi j hj k hk
  dsimp only at h
  rw [tri_one_term u v w Δ s i j k hs hz] at h
  exact hp.not_dvd_mul (hp.not_dvd_mul hu hv) hw h

/-- Two nondegenerate terms among zero terms: the common factor reduction applies. -/
theorem carryTrivial_two_nondeg {p : Int} (hp : EuclidPrime p) {Δ n1 n2 n3 : Nat}
    {u v w : Nat → Nat → Int} {s s' : Nat} (hs : s < Δ) (hs' : s' < Δ) (hne : s ≠ s')
    (hz : ∀ t, t < Δ → t ≠ s → t ≠ s' → ZeroTerm u v w t)
    (hn : NonDeg p n1 n2 n3 u v w s) (hn' : NonDeg p n1 n2 n3 u v w s')
    (hc : Cancels p Δ n1 n2 n3 u v w) : CarryTrivial p Δ n1 n2 n3 u v w := by
  obtain ⟨⟨i0, hi0, hu0⟩, -, -⟩ := hn
  obtain ⟨⟨i1, hi1, hu1⟩, ⟨j1, hj1, hv1⟩, ⟨k1, hk1, hw1⟩⟩ := hn'
  obtain ⟨lam, hlam⟩ := prop_of_relation hp (A := u s) (B := u s') (n := n1)
    (α := v s j1 * w s k1) (β := v s' j1 * w s' k1)
    (fun i hi => dvd_of_eq_dvd (by
      have := hc i hi j1 hj1 k1 hk1
      dsimp only at this
      rw [tri_two_terms u v w Δ s s' i j1 k1 hs hs' hne hz] at this
      exact this) (by grind)) (hp.not_dvd_mul hv1 hw1)
  apply carryTrivial_of_common_u p hp Δ n1 n2 n3 u v w (u s) i0 hi0 hu0
    (fun t => if t = s then 1 else if t = s' then lam else 0)
  · intro t ht i hi
    by_cases h : t = s
    · subst h; simp
    · by_cases h' : t = s'
      · subst h'; simp only [h, ite_false, ite_true]; exact hlam i hi
      · simp only [h, h', ite_false]; rw [(hz t ht h h').1 i]; exact ⟨0, by grind⟩
  · intro t ht
    by_cases h : t = s
    · subst h; exact Or.inl ⟨1, by simp⟩
    · by_cases h' : t = s'
      · subst h'; simp only [h, ite_false, ite_true]
        exact Or.inl (inv_of_prop hp (hlam i1 hi1) hu1)
      · exact Or.inr ⟨fun i _ => (hz t ht h h').1 i, fun j _ => (hz t ht h h').2.1 j,
          fun k _ => (hz t ht h h').2.2 k⟩
  · exact hc

/-- Turn the dichotomy of a killed tuple into `ZeroTerm` / `NonDeg`. -/
theorem kill_zero_or_nondeg (p : Int) (n1 n2 n3 : Nat) (u v w : Nat → Nat → Int) (s : Nat) :
    ZeroTerm (kill p n1 n2 n3 u v w u) (kill p n1 n2 n3 u v w v) (kill p n1 n2 n3 u v w w) s ∨
    NonDeg p n1 n2 n3 (kill p n1 n2 n3 u v w u) (kill p n1 n2 n3 u v w v)
      (kill p n1 n2 n3 u v w w) s :=
  kill_dichotomy p n1 n2 n3 u v w s

/-- Three terms whose first factors are all proportional to the first one. -/
theorem carryTrivial_three_common_u {p : Int} (hp : EuclidPrime p) {n1 n2 n3 : Nat}
    {u v w : Nat → Nat → Int}
    (h0 : ∃ i, i < n1 ∧ ¬ p ∣ u 0 i) (h1 : ∃ i, i < n1 ∧ ¬ p ∣ u 1 i)
    (h2 : ∃ i, i < n1 ∧ ¬ p ∣ u 2 i)
    (hl : ∃ l1 l2 : Int, ∀ i, i < n1 → p ∣ u 1 i - l1 * u 0 i ∧ p ∣ u 2 i - l2 * u 0 i)
    (hc : Cancels p 3 n1 n2 n3 u v w) : CarryTrivial p 3 n1 n2 n3 u v w := by
  obtain ⟨i0, hi0, hu0⟩ := h0
  obtain ⟨i1, hi1, hu1⟩ := h1
  obtain ⟨i2, hi2, hu2⟩ := h2
  obtain ⟨l1, l2, hl⟩ := hl
  apply carryTrivial_of_common_u p hp 3 n1 n2 n3 u v w (u 0) i0 hi0 hu0
    (fun t => if t = 0 then 1 else if t = 1 then l1 else l2)
  · intro t ht i hi
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp
    · simp only [show (1 : Nat) ≠ 0 by decide, ite_false, ite_true]; exact (hl i hi).1
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ite_false]
      exact (hl i hi).2
  · intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl ⟨1, by simp⟩
    · simp only [show (1 : Nat) ≠ 0 by decide, ite_false, ite_true]
      exact Or.inl (inv_of_prop hp (hl i1 hi1).1 hu1)
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ite_false]
      exact Or.inl (inv_of_prop hp (hl i2 hi2).2 hu2)
  · exact hc

theorem tri_three (u v w : Nat → Nat → Int) (i j k : Nat) :
    tri u v w 3 i j k = u 0 i * v 0 j * w 0 k + u 1 i * v 1 j * w 1 k + u 2 i * v 2 j * w 2 k := by
  simp only [tri, ssum_succ, ssum_zero, Int.zero_add]

/-- Three nondegenerate cancelling terms have trivial carry. -/
theorem carryTrivial_three_nondeg {p : Int} (hp : EuclidPrime p) {n1 n2 n3 : Nat}
    {u v w : Nat → Nat → Int}
    (d0 : NonDeg p n1 n2 n3 u v w 0) (d1 : NonDeg p n1 n2 n3 u v w 1)
    (d2 : NonDeg p n1 n2 n3 u v w 2) (hc : Cancels p 3 n1 n2 n3 u v w) :
    CarryTrivial p 3 n1 n2 n3 u v w := by
  have hc3 : ∀ i, i < n1 → ∀ j, j < n2 → ∀ k, k < n3 →
      p ∣ u 0 i * v 0 j * w 0 k + u 1 i * v 1 j * w 1 k + u 2 i * v 2 j * w 2 k := by
    intro i hi j hj k hk
    have := hc i hi j hj k hk
    dsimp only at this
    rwa [tri_three] at this
  rcases classify_three hp (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (w 0) (w 1) (w 2) hc3
      (by rintro V (rfl | rfl | rfl) <;> first | exact d0.1 | exact d1.1 | exact d2.1)
      (by rintro V (rfl | rfl | rfl) <;> first | exact d0.2.1 | exact d1.2.1 | exact d2.2.1)
      (by rintro V (rfl | rfl | rfl) <;> first | exact d0.2.2 | exact d1.2.2 | exact d2.2.2)
    with hu | hv | hw
  · exact carryTrivial_three_common_u hp d0.1 d1.1 d2.1 hu hc
  · exact carryTrivial_of_swap12
      (carryTrivial_three_common_u hp d0.2.1 d1.2.1 d2.2.1 hv (cancels_swap12 hc))
  · exact carryTrivial_of_swap13
      (carryTrivial_three_common_u hp d0.2.2 d1.2.2 d2.2.2 hw (cancels_swap13 hc))

/-! ## `Δ = 2` and `Δ = 3` -/

/-- **`Δ = 2` universal carry triviality** for order-3 tensors, every prime, every shape. -/
theorem carry_trivial_two (p : Int) (hp : EuclidPrime p) (n1 n2 n3 : Nat)
    (u v w : Nat → Nat → Int) (hc : Cancels p 2 n1 n2 n3 u v w) :
    CarryTrivial p 2 n1 n2 n3 u v w := by
  apply carryTrivial_of_kill
  have hc' := cancels_kill hc
  have e0 := kill_zero_or_nondeg p n1 n2 n3 u v w 0
  have e1 := kill_zero_or_nondeg p n1 n2 n3 u v w 1
  generalize kill p n1 n2 n3 u v w u = U at *
  generalize kill p n1 n2 n3 u v w v = V at *
  generalize kill p n1 n2 n3 u v w w = W at *
  rcases e0 with z0 | d0 <;> rcases e1 with z1 | d1
  · exact carryTrivial_of_all_zero p 2 n1 n2 n3 U V W fun s hs => by
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
      · exact z0
      · exact z1
  · exact (single_nondeg_false hp (s := 1) (by omega)
      (fun t ht hne => by rw [show t = 0 by omega]; exact z0) d1 hc').elim
  · exact (single_nondeg_false hp (s := 0) (by omega)
      (fun t ht hne => by rw [show t = 1 by omega]; exact z1) d0 hc').elim
  · exact carryTrivial_two_nondeg hp (s := 0) (s' := 1) (by omega) (by omega) (by omega)
      (fun t ht h0 h1 => absurd ht (by omega)) d0 d1 hc'

/-- **`Δ = 3` universal carry triviality** for order-3 tensors, every prime, every shape. -/
theorem carry_trivial_three (p : Int) (hp : EuclidPrime p) (n1 n2 n3 : Nat)
    (u v w : Nat → Nat → Int) (hc : Cancels p 3 n1 n2 n3 u v w) :
    CarryTrivial p 3 n1 n2 n3 u v w := by
  apply carryTrivial_of_kill
  have hc' := cancels_kill hc
  have e0 := kill_zero_or_nondeg p n1 n2 n3 u v w 0
  have e1 := kill_zero_or_nondeg p n1 n2 n3 u v w 1
  have e2 := kill_zero_or_nondeg p n1 n2 n3 u v w 2
  generalize kill p n1 n2 n3 u v w u = U at *
  generalize kill p n1 n2 n3 u v w v = V at *
  generalize kill p n1 n2 n3 u v w w = W at *
  rcases e0 with z0 | d0 <;> rcases e1 with z1 | d1 <;> rcases e2 with z2 | d2
  · exact carryTrivial_of_all_zero p 3 n1 n2 n3 U V W fun s hs => by
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
      · exact z0
      · exact z1
      · exact z2
  · exact (single_nondeg_false hp (s := 2) (by omega) (fun t ht hne => by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact z0
      · exact z1) d2 hc').elim
  · exact (single_nondeg_false hp (s := 1) (by omega) (fun t ht hne => by
      rcases (show t = 0 ∨ t = 2 by omega) with rfl | rfl
      · exact z0
      · exact z2) d1 hc').elim
  · exact carryTrivial_two_nondeg hp (s := 1) (s' := 2) (by omega) (by omega) (by omega)
      (fun t ht h1 h2 => by rw [show t = 0 by omega]; exact z0) d1 d2 hc'
  · exact (single_nondeg_false hp (s := 0) (by omega) (fun t ht hne => by
      rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
      · exact z1
      · exact z2) d0 hc').elim
  · exact carryTrivial_two_nondeg hp (s := 0) (s' := 2) (by omega) (by omega) (by omega)
      (fun t ht h0 h2 => by rw [show t = 1 by omega]; exact z1) d0 d2 hc'
  · exact carryTrivial_two_nondeg hp (s := 0) (s' := 1) (by omega) (by omega) (by omega)
      (fun t ht h0 h1 => by rw [show t = 2 by omega]; exact z2) d0 d1 hc'
  · exact carryTrivial_three_nondeg hp d0 d1 d2 hc'

end WittCarryDualSieve
