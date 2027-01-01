/-!
# Witt carry versus degree-one border rank

Tensors of shape `n1 × n2 × n3` are modelled by integer arrays `Nat → Nat → Nat → Int`
(only entries `i < n1`, `j < n2`, `k < n3` are constrained). A `Δ`-tuple of vectors is
a map `Nat → Nat → Int` (term index, coordinate). The field `𝔽_p` is modelled by integers
modulo `p`, and `ℤ/p²` by integers modulo `p * p`.
-/

namespace WittCarryBorderRank

/-- `ssum f Δ = f 0 + ... + f (Δ - 1)`. -/
def ssum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => ssum f n + f n

/-- The trilinear sum `∑_s u_s ⊗ v_s ⊗ w_s`, entry `(i, j, k)`. -/
def tri (u v w : Nat → Nat → Int) (Δ i j k : Nat) : Int :=
  ssum (fun s => u s i * v s j * w s k) Δ

/-- The tangent vector `∑_s (a_s ⊗ v_s ⊗ w_s + u_s ⊗ b_s ⊗ w_s + u_s ⊗ v_s ⊗ c_s)`. -/
def tan (u v w a b c : Nat → Nat → Int) (Δ i j k : Nat) : Int :=
  ssum (fun s => a s i * v s j * w s k + u s i * b s j * w s k + u s i * v s j * c s k) Δ

/-- Bounded "for all entries" quantifier. -/
def AllEntries (n1 n2 n3 : Nat) (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ i, i < n1 → ∀ j, j < n2 → ∀ k, k < n3 → P i j k

/-- Mod-`p²` lift locus: `∑ a_s ⊗ b_s ⊗ c_s ≡ p E (mod p²)` with integer vectors. -/
def ReachModP2 (p : Int) (Δ n1 n2 n3 : Nat) (E : Nat → Nat → Nat → Int) : Prop :=
  ∃ a b c : Nat → Nat → Int,
    AllEntries n1 n2 n3 fun i j k => p * p ∣ tri a b c Δ i j k - p * E i j k

/-- Degree-one border rank locus over `𝔽_p[ε]/(ε²)`:
`∑ u_s ⊗ v_s ⊗ w_s ≡ 0` and `E ≡ tangent` modulo `p`. -/
def BorderRank1 (p : Int) (Δ n1 n2 n3 : Nat) (E : Nat → Nat → Nat → Int) : Prop :=
  ∃ u v w a b c : Nat → Nat → Int,
    AllEntries n1 n2 n3 fun i j k =>
      p ∣ tri u v w Δ i j k ∧ p ∣ E i j k - tan u v w a b c Δ i j k

/-- Membership of `X` in the tangent fiber `T(U)` (modulo `p`). -/
def TanFiber (p : Int) (Δ n1 n2 n3 : Nat) (u v w : Nat → Nat → Int)
    (X : Nat → Nat → Nat → Int) : Prop :=
  ∃ a b c : Nat → Nat → Int,
    AllEntries n1 n2 n3 fun i j k => p ∣ X i j k - tan u v w a b c Δ i j k

/-- `K` is a Witt carry of the integer tuple `(u, v, w)`: `∑ u ⊗ v ⊗ w = p K` entrywise. -/
def IsCarry (p : Int) (Δ n1 n2 n3 : Nat) (u v w : Nat → Nat → Int)
    (K : Nat → Nat → Nat → Int) : Prop :=
  AllEntries n1 n2 n3 fun i j k => tri u v w Δ i j k = p * K i j k

/-! ## Algebraic identities -/

theorem tan_add (u v w a b c a' b' c' : Nat → Nat → Int) (Δ i j k : Nat) :
    tan u v w (fun s i => a s i + a' s i) (fun s j => b s j + b' s j)
      (fun s k => c s k + c' s k) Δ i j k
      = tan u v w a b c Δ i j k + tan u v w a' b' c' Δ i j k := by
  induction Δ with
  | zero => simp [tan, ssum]
  | succ n ih =>
    simp only [tan, ssum] at ih ⊢
    rw [ih]; grind

theorem tan_neg (u v w a b c : Nat → Nat → Int) (Δ i j k : Nat) :
    tan u v w (fun s i => - a s i) (fun s j => - b s j) (fun s k => - c s k) Δ i j k
      = - tan u v w a b c Δ i j k := by
  induction Δ with
  | zero => simp [tan, ssum]
  | succ n ih =>
    simp only [tan, ssum] at ih ⊢
    rw [ih]; grind

theorem tan_zero (u v w : Nat → Nat → Int) (Δ i j k : Nat) :
    tan u v w (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) Δ i j k = 0 := by
  induction Δ with
  | zero => simp [tan, ssum]
  | succ n ih => simp only [tan, ssum] at ih ⊢; rw [ih]; grind

theorem tri_zero_left (b c : Nat → Nat → Int) (Δ i j k : Nat) :
    tri (fun _ _ => 0) b c Δ i j k = 0 := by
  induction Δ with
  | zero => simp [tri, ssum]
  | succ n ih => simp only [tri, ssum] at ih ⊢; rw [ih]; grind

theorem tan_zero_left (a b c : Nat → Nat → Int) (Δ i j k : Nat) :
    tan (fun _ _ => 0) b c a (fun _ _ => 0) (fun _ _ => 0) Δ i j k = tri a b c Δ i j k := by
  induction Δ with
  | zero => simp [tri, tan, ssum]
  | succ n ih => simp only [tri, tan, ssum] at ih ⊢; rw [ih]; grind

theorem tri_smul_left (p : Int) (a b c : Nat → Nat → Int) (Δ i j k : Nat) :
    tri (fun s i => p * a s i) b c Δ i j k = p * tri a b c Δ i j k := by
  induction Δ with
  | zero => simp [tri, ssum]
  | succ n ih => simp only [tri, ssum] at ih ⊢; rw [ih]; grind

/-- Expansion of a perturbed lift:
`∑ (u + p a)(v + p b)(w + p c) = ∑ u v w + p · tan + p² · R`. -/
theorem lift_expand (p : Int) (u v w a b c : Nat → Nat → Int) (Δ i j k : Nat) :
    ∃ R : Int, tri (fun s i => u s i + p * a s i) (fun s j => v s j + p * b s j)
        (fun s k => w s k + p * c s k) Δ i j k
      = tri u v w Δ i j k + p * tan u v w a b c Δ i j k + p * p * R := by
  induction Δ with
  | zero => exact ⟨0, by simp [tri, tan, ssum]⟩
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R + (a n i * b n j * w n k + a n i * v n j * c n k + u n i * b n j * c n k
      + p * a n i * b n j * c n k), ?_⟩
    simp only [tri, tan, ssum] at hR ⊢
    rw [hR]; grind

/-- **Witt-carry coset well-definedness.** Changing the integer lift of a cancelling
tuple by `p · (a, b, c)` changes its carry only by the tangent vector `tan u v w a b c`,
modulo `p`. Hence `[κ(U)]` is a well-defined class in `𝔽_p^{n1×n2×n3} / T(U)`. -/
theorem witt_carry_coset_well_defined (p : Int) (hp : p ≠ 0) (Δ n1 n2 n3 : Nat)
    (u v w a b c : Nat → Nat → Int) (K K' : Nat → Nat → Nat → Int)
    (hK : IsCarry p Δ n1 n2 n3 u v w K)
    (hK' : IsCarry p Δ n1 n2 n3 (fun s i => u s i + p * a s i)
      (fun s j => v s j + p * b s j) (fun s k => w s k + p * c s k) K') :
    AllEntries n1 n2 n3 fun i j k => p ∣ K' i j k - K i j k - tan u v w a b c Δ i j k := by
  intro i hi j hj k hk
  obtain ⟨R, hR⟩ := lift_expand p u v w a b c Δ i j k
  have h1 := hK i hi j hj k hk
  have h2 := hK' i hi j hj k hk
  rw [h2, h1] at hR
  have : p * (K' i j k - K i j k - tan u v w a b c Δ i j k) = p * (p * R) := by grind
  exact ⟨R, Int.eq_of_mul_eq_mul_left hp this⟩

/-! ## Fiber description of both loci -/

/-- `L_Δ(p)` is the union over cancelling tuples `U` of the affine cosets `κ(U) + T(U)`. -/
theorem reach_iff_coset (p : Int) (hp : p ≠ 0) (Δ n1 n2 n3 : Nat)
    (E : Nat → Nat → Nat → Int) :
    ReachModP2 p Δ n1 n2 n3 E ↔
      ∃ (u v w : Nat → Nat → Int) (K : Nat → Nat → Nat → Int),
        IsCarry p Δ n1 n2 n3 u v w K ∧
        TanFiber p Δ n1 n2 n3 u v w (fun i j k => E i j k - K i j k) := by
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨a, b, c, fun i j k => tri a b c Δ i j k / p, ?_, ?_⟩
    · intro i hi j hj k hk
      obtain ⟨q, hq⟩ := h i hi j hj k hk
      have hd : p ∣ tri a b c Δ i j k := ⟨E i j k + p * q, by grind⟩
      exact (Int.mul_ediv_cancel' hd).symm
    · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
      intro i hi j hj k hk
      obtain ⟨q, hq⟩ := h i hi j hj k hk
      have hd : p ∣ tri a b c Δ i j k := ⟨E i j k + p * q, by grind⟩
      have hm := Int.mul_ediv_cancel' hd
      have h0 := tan_zero a b c Δ i j k
      refine ⟨-q, ?_⟩
      rw [h0]
      apply Int.eq_of_mul_eq_mul_left hp
      grind
  · rintro ⟨u, v, w, K, hK, a, b, c, hT⟩
    refine ⟨fun s i => u s i + p * a s i, fun s j => v s j + p * b s j,
      fun s k => w s k + p * c s k, ?_⟩
    intro i hi j hj k hk
    obtain ⟨R, hR⟩ := lift_expand p u v w a b c Δ i j k
    obtain ⟨q, hq⟩ := hT i hi j hj k hk
    have h1 := hK i hi j hj k hk
    exact ⟨R - q, by rw [hR, h1]; grind⟩

/-- `B_Δ^{(1)}` is the union over cancelling tuples of the linear fibers `T(U)`. -/
theorem border_iff_fiber (p : Int) (Δ n1 n2 n3 : Nat)
    (E : Nat → Nat → Nat → Int) :
    BorderRank1 p Δ n1 n2 n3 E ↔
      ∃ (u v w : Nat → Nat → Int) (K : Nat → Nat → Nat → Int),
        IsCarry p Δ n1 n2 n3 u v w K ∧ TanFiber p Δ n1 n2 n3 u v w E := by
  constructor
  · rintro ⟨u, v, w, a, b, c, h⟩
    refine ⟨u, v, w, fun i j k => tri u v w Δ i j k / p, ?_, a, b, c, ?_⟩
    · intro i hi j hj k hk
      exact (Int.mul_ediv_cancel' (h i hi j hj k hk).1).symm
    · intro i hi j hj k hk; exact (h i hi j hj k hk).2
  · rintro ⟨u, v, w, K, hK, a, b, c, hT⟩
    refine ⟨u, v, w, a, b, c, fun i hi j hj k hk => ⟨⟨K i j k, hK i hi j hj k hk⟩, hT i hi j hj k hk⟩⟩

/-- **Lifting criterion.** If every cancelling `Δ`-tuple has trivial Witt-carry class
(`κ(U) ∈ T(U)`), then the mod-`p²` lift locus equals the degree-one border rank locus. -/
theorem reach_iff_border_of_carry_trivial (p : Int) (hp : p ≠ 0) (Δ n1 n2 n3 : Nat)
    (htriv : ∀ (u v w : Nat → Nat → Int) (K : Nat → Nat → Nat → Int),
      IsCarry p Δ n1 n2 n3 u v w K → TanFiber p Δ n1 n2 n3 u v w K)
    (E : Nat → Nat → Nat → Int) :
    ReachModP2 p Δ n1 n2 n3 E ↔ BorderRank1 p Δ n1 n2 n3 E := by
  rw [reach_iff_coset p hp, border_iff_fiber p]
  constructor
  · rintro ⟨u, v, w, K, hK, a, b, c, hT⟩
    obtain ⟨a0, b0, c0, h0⟩ := htriv u v w K hK
    refine ⟨u, v, w, K, hK, fun s i => a s i + a0 s i, fun s j => b s j + b0 s j,
      fun s k => c s k + c0 s k, ?_⟩
    intro i hi j hj k hk
    rw [tan_add]
    obtain ⟨q1, h1⟩ := hT i hi j hj k hk
    obtain ⟨q2, h2⟩ := h0 i hi j hj k hk
    exact ⟨q1 + q2, by grind⟩
  · rintro ⟨u, v, w, K, hK, a, b, c, hT⟩
    obtain ⟨a0, b0, c0, h0⟩ := htriv u v w K hK
    refine ⟨u, v, w, K, hK, fun s i => a s i + - a0 s i, fun s j => b s j + - b0 s j,
      fun s k => c s k + - c0 s k, ?_⟩
    intro i hi j hj k hk
    rw [tan_add, tan_neg]
    obtain ⟨q1, h1⟩ := hT i hi j hj k hk
    obtain ⟨q2, h2⟩ := h0 i hi j hj k hk
    exact ⟨q1 - q2, by grind⟩

/-! ## Both loci contain the rank-`≤ Δ` tensors -/

theorem rank_le_reach (p : Int) (Δ n1 n2 n3 : Nat) (a b c : Nat → Nat → Int) :
    ReachModP2 p Δ n1 n2 n3 (fun i j k => tri a b c Δ i j k) := by
  refine ⟨fun s i => p * a s i, b, c, ?_⟩
  intro i _ j _ k _
  have := tri_smul_left p a b c Δ i j k
  exact ⟨0, by rw [this]; grind⟩

theorem rank_le_border (p : Int) (Δ n1 n2 n3 : Nat) (a b c : Nat → Nat → Int) :
    BorderRank1 p Δ n1 n2 n3 (fun i j k => tri a b c Δ i j k) := by
  refine ⟨fun _ _ => 0, b, c, a, fun _ _ => 0, fun _ _ => 0, ?_⟩
  intro i _ j _ k _
  have h1 := tri_zero_left b c Δ i j k
  have h2 := tan_zero_left a b c Δ i j k
  exact ⟨⟨0, by rw [h1]; grind⟩, ⟨0, by rw [h2]; grind⟩⟩

end WittCarryBorderRank
