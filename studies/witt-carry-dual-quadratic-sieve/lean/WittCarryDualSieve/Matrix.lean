import WittCarryDualSieve.Basic

/-!
# Order 2: the Witt carry is always trivial

For matrices (`n1 × n2`, every prime `p`, every `Δ`), every cancelling tuple
`∑_s u_s v_sᵀ ≡ 0 (mod p)` has trivial Witt carry.  The proof is an induction on `Δ`
using integer column operations `u_s ↦ u_s - γ_s u_Δ`, `v_Δ ↦ v_Δ + ∑ γ_s v_s`, which
leave `∑_s u_s v_sᵀ` unchanged over `ℤ`.  Consequently the mod-`p²` lifting locus and
the degree-one border rank locus coincide for matrices: `L_Δ(p) = B_Δ^{(1)}(p)`.
-/

namespace WittCarryDualSieve

/-- `∑_s u_s v_sᵀ`, entry `(i, j)`. -/
def mtri (u v : Nat → Nat → Int) (Δ i j : Nat) : Int := ssum (fun s => u s i * v s j) Δ

/-- The tangent vector `∑_s (a_s v_sᵀ + u_s b_sᵀ)`, entry `(i, j)`. -/
def mtan (u v a b : Nat → Nat → Int) (Δ i j : Nat) : Int :=
  ssum (fun s => a s i * v s j + u s i * b s j) Δ

/-- Matrix version of `CarryTrivial`: `∑ u_s v_sᵀ ≡ p · (tangent) (mod p²)`. -/
def MCarryTrivial (p : Int) (Δ n1 n2 : Nat) (u v : Nat → Nat → Int) : Prop :=
  ∃ a b : Nat → Nat → Int, ∀ i, i < n1 → ∀ j, j < n2 →
    p * p ∣ mtri u v Δ i j - p * mtan u v a b Δ i j

theorem mtan_congr (u v a b a' b' : Nat → Nat → Int) (Δ i j : Nat)
    (ha : ∀ s, s < Δ → a s = a' s) (hb : ∀ s, s < Δ → b s = b' s) :
    mtan u v a b Δ i j = mtan u v a' b' Δ i j := by
  unfold mtan; apply ssum_congr; intro s hs; rw [ha s hs, hb s hs]

/-- **Order-2 universal collapse.**  For every prime `p`, every shape and every `Δ`,
a cancelling matrix tuple has trivial Witt carry. -/
theorem matrix_witt_carry_trivial (p : Int) (hp : EuclidPrime p) (n1 n2 : Nat) :
    ∀ (Δ : Nat) (u v : Nat → Nat → Int),
      (∀ i, i < n1 → ∀ j, j < n2 → p ∣ mtri u v Δ i j) → MCarryTrivial p Δ n1 n2 u v := by
  have hp0 := hp.ne_zero
  intro Δ
  induction Δ with
  | zero =>
    intro u v _
    exact ⟨fun _ _ => 0, fun _ _ => 0, fun i _ j _ => ⟨0, by simp [mtri, mtan]⟩⟩
  | succ Δ ih =>
    intro u v hc
    by_cases hdeg : ∀ i, i < n1 → p ∣ u Δ i
    · -- the last column vanishes mod `p`: absorb it into the tangent
      have hc' : ∀ i, i < n1 → ∀ j, j < n2 → p ∣ mtri u v Δ i j := by
        intro i hi j hj
        have h1 := hc i hi j hj
        have h2 : p ∣ u Δ i * v Δ j := Int.dvd_trans (hdeg i hi) (Int.dvd_mul_right _ _)
        have e : mtri u v Δ i j = mtri u v (Δ + 1) i j - u Δ i * v Δ j := by
          simp only [mtri, ssum_succ]; grind
        rw [e]; exact Int.dvd_sub h1 h2
      obtain ⟨a', b', h⟩ := ih u v hc'
      refine ⟨fun s i => if s = Δ then u Δ i / p else a' s i,
        fun s j => if s = Δ then 0 else b' s j, ?_⟩
      intro i hi j hj
      have hcg := mtan_congr u v (fun s i => if s = Δ then u Δ i / p else a' s i)
        (fun s j => if s = Δ then 0 else b' s j) a' b' Δ i j
        (fun s hs => by funext i; have : s ≠ Δ := by omega
                        simp [this])
        (fun s hs => by funext j; have : s ≠ Δ := by omega
                        simp [this])
      have hm := Int.mul_ediv_cancel' (hdeg i hi)
      have e1 : mtri u v (Δ + 1) i j = mtri u v Δ i j + u Δ i * v Δ j := by
        simp only [mtri, ssum_succ]
      have e2 : mtan u v (fun s i => if s = Δ then u Δ i / p else a' s i)
          (fun s j => if s = Δ then 0 else b' s j) (Δ + 1) i j
          = mtan u v a' b' Δ i j + (u Δ i / p) * v Δ j := by
        unfold mtan at hcg ⊢
        simp only [ssum_succ]
        rw [hcg]; simp
      rw [e1, e2]
      obtain ⟨q, hq⟩ := h i hi j hj
      refine ⟨q, ?_⟩
      have : u Δ i * v Δ j = p * (u Δ i / p) * v Δ j := by rw [hm]
      grind
    · -- a unit coordinate `i0` in the last column: clear row `i0` by column operations
      have hex : ∃ i0, i0 < n1 ∧ ¬ p ∣ u Δ i0 :=
        Classical.byContradiction fun hne => hdeg fun i hi =>
          Classical.byContradiction fun h => hne ⟨i, hi, h⟩
      obtain ⟨i0, hi0, hu0⟩ := hex
      obtain ⟨ι, hι⟩ := hp.inv hu0
      let γ : Nat → Int := fun s => u s i0 * ι
      let u' : Nat → Nat → Int := fun s i => u s i - γ s * u Δ i
      let v'Δ : Nat → Int := fun j => v Δ j + ssum (fun s => γ s * v s j) Δ
      have hsplit : ∀ i j, mtri u v (Δ + 1) i j = mtri u' v Δ i j + u Δ i * v'Δ j := by
        intro i j
        have e : mtri u' v Δ i j = mtri u v Δ i j - u Δ i * ssum (fun s => γ s * v s j) Δ := by
          unfold mtri
          rw [← ssum_mul_left, ← ssum_sub]
          apply ssum_congr; intro s _
          show (u s i - γ s * u Δ i) * v s j = _
          grind
        rw [e]; simp only [mtri, ssum_succ, v'Δ]; grind
      have hrow : ∀ s, p ∣ u' s i0 := by
        intro s
        obtain ⟨q, hq⟩ := hι
        exact ⟨-(u s i0 * q), by show u s i0 - u s i0 * ι * u Δ i0 = _; grind⟩
      have hv : ∀ j, j < n2 → p ∣ v'Δ j := by
        intro j hj
        have h1 := hc i0 hi0 j hj
        rw [hsplit] at h1
        have h2 : p ∣ mtri u' v Δ i0 j :=
          ssum_dvd fun s _ => Int.dvd_trans (hrow s) (Int.dvd_mul_right _ _)
        have h3 : p ∣ u Δ i0 * v'Δ j := by
          have := Int.dvd_sub h1 h2
          have e : mtri u' v Δ i0 j + u Δ i0 * v'Δ j - mtri u' v Δ i0 j = u Δ i0 * v'Δ j := by
            grind
          rwa [e] at this
        rcases hp.2 _ _ h3 with h | h
        · exact absurd h hu0
        · exact h
      let β : Nat → Int := fun j => v'Δ j / p
      have hβ : ∀ j, j < n2 → v'Δ j = p * β j := fun j hj => (Int.mul_ediv_cancel' (hv j hj)).symm
      have hc' : ∀ i, i < n1 → ∀ j, j < n2 → p ∣ mtri u' v Δ i j := by
        intro i hi j hj
        have h1 := hc i hi j hj
        rw [hsplit, hβ j hj] at h1
        have h2 : p ∣ u Δ i * (p * β j) := Int.dvd_mul_of_dvd_right (Int.dvd_mul_right _ _)
        have := Int.dvd_sub h1 h2
        have e : mtri u' v Δ i j + u Δ i * (p * β j) - u Δ i * (p * β j) = mtri u' v Δ i j := by
          grind
        rwa [e] at this
      obtain ⟨a', b', h⟩ := ih u' v hc'
      let a : Nat → Nat → Int := fun s i => if s = Δ then 0 else a' s i
      let b : Nat → Nat → Int := fun s j =>
        if s = Δ then β j - ssum (fun r => γ r * b' r j) Δ else b' s j
      refine ⟨a, b, ?_⟩
      intro i hi j hj
      have hcg := mtan_congr u v a b a' b' Δ i j
        (fun s hs => by funext i; have : s ≠ Δ := by omega
                        simp [a, this])
        (fun s hs => by funext j; have : s ≠ Δ := by omega
                        simp [b, this])
      have e2 : mtan u v a b (Δ + 1) i j = mtan u v a' b' Δ i j
          + u Δ i * (β j - ssum (fun r => γ r * b' r j) Δ) := by
        unfold mtan at hcg ⊢
        simp only [ssum_succ]
        rw [hcg]; simp [a, b]
      have e3 : mtan u' v a' b' Δ i j
          = mtan u v a' b' Δ i j - u Δ i * ssum (fun r => γ r * b' r j) Δ := by
        unfold mtan
        rw [← ssum_mul_left, ← ssum_sub]
        apply ssum_congr; intro s _
        show a' s i * v s j + (u s i - γ s * u Δ i) * b' s j = _
        grind
      rw [hsplit, e2, hβ j hj]
      obtain ⟨q, hq⟩ := h i hi j hj
      rw [e3] at hq
      exact ⟨q, by grind⟩

/-! ## The two loci coincide for matrices -/

/-- Mod-`p²` lifting locus for matrices. -/
def MReach (p : Int) (Δ n1 n2 : Nat) (E : Nat → Nat → Int) : Prop :=
  ∃ a b : Nat → Nat → Int, ∀ i, i < n1 → ∀ j, j < n2 → p * p ∣ mtri a b Δ i j - p * E i j

/-- Degree-one border rank locus for matrices over `𝔽_p[ε]/(ε²)`. -/
def MBorder (p : Int) (Δ n1 n2 : Nat) (E : Nat → Nat → Int) : Prop :=
  ∃ u v a b : Nat → Nat → Int, ∀ i, i < n1 → ∀ j, j < n2 →
    p ∣ mtri u v Δ i j ∧ p ∣ E i j - mtan u v a b Δ i j

theorem mtri_expand (p : Int) (u v a b : Nat → Nat → Int) (Δ i j : Nat) :
    mtri (fun s i => u s i + p * a s i) (fun s j => v s j + p * b s j) Δ i j
      = mtri u v Δ i j + p * mtan u v a b Δ i j + p * p * mtri a b Δ i j := by
  induction Δ with
  | zero => simp [mtri, mtan]
  | succ n ih =>
    simp only [mtri, mtan, ssum_succ] at ih ⊢
    rw [ih]; grind

theorem mtan_sub (u v a b a' b' : Nat → Nat → Int) (Δ i j : Nat) :
    mtan u v (fun s i => a s i - a' s i) (fun s j => b s j - b' s j) Δ i j
      = mtan u v a b Δ i j - mtan u v a' b' Δ i j := by
  unfold mtan; rw [← ssum_sub]; apply ssum_congr; intro s _; grind

/-- **`L_Δ(p) = B_Δ^{(1)}(p)` for matrices**, for every prime `p`, every `Δ` and every
shape `n1 × n2`. -/
theorem matrix_reach_iff_border (p : Int) (hp : EuclidPrime p) (Δ n1 n2 : Nat)
    (E : Nat → Nat → Int) : MReach p Δ n1 n2 E ↔ MBorder p Δ n1 n2 E := by
  have hp0 := hp.ne_zero
  constructor
  · rintro ⟨a, b, h⟩
    have hc : ∀ i, i < n1 → ∀ j, j < n2 → p ∣ mtri a b Δ i j := by
      intro i hi j hj
      obtain ⟨q, hq⟩ := h i hi j hj
      exact ⟨E i j + p * q, by grind⟩
    obtain ⟨a', b', h'⟩ := matrix_witt_carry_trivial p hp n1 n2 Δ a b hc
    refine ⟨a, b, a', b', fun i hi j hj => ⟨hc i hi j hj, ?_⟩⟩
    obtain ⟨q1, h1⟩ := h i hi j hj
    obtain ⟨q2, h2⟩ := h' i hi j hj
    refine ⟨q2 - q1, ?_⟩
    apply Int.eq_of_mul_eq_mul_left hp0
    grind
  · rintro ⟨u, v, a, b, h⟩
    have hc : ∀ i, i < n1 → ∀ j, j < n2 → p ∣ mtri u v Δ i j := fun i hi j hj => (h i hi j hj).1
    obtain ⟨a', b', h'⟩ := matrix_witt_carry_trivial p hp n1 n2 Δ u v hc
    refine ⟨fun s i => u s i + p * (a s i - a' s i), fun s j => v s j + p * (b s j - b' s j), ?_⟩
    intro i hi j hj
    rw [mtri_expand p u v (fun s i => a s i - a' s i) (fun s j => b s j - b' s j), mtan_sub]
    obtain ⟨q1, h1⟩ := h' i hi j hj
    obtain ⟨q2, h2⟩ := (h i hi j hj).2
    exact ⟨q1 - q2 + mtri (fun s i => a s i - a' s i) (fun s j => b s j - b' s j) Δ i j,
      by grind⟩

end WittCarryDualSieve
