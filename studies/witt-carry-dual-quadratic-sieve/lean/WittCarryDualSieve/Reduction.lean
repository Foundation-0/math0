import WittCarryDualSieve.Matrix

/-!
# Reductions for order-3 tuples

* `carryTrivial_iff`: `CarryTrivial` is the statement `κ(U) ∈ T(U)`.
* Mode swaps preserve cancellation and carry triviality.
* Degenerate terms (one factor `≡ 0`) can be replaced by the zero term.
* **Common factor reduction**: if every term's first factor is proportional to a fixed
  vector `U0` modulo `p` (with unit ratio, or the term is zero), carry triviality
  follows from the order-2 theorem.
-/

namespace WittCarryDualSieve

/-- `CarryTrivial` says exactly that the carry class `[κ(U)]` vanishes in `𝔽_p^N / T(U)`. -/
theorem carryTrivial_iff (p : Int) (hp : p ≠ 0) (Δ n1 n2 n3 : Nat) (u v w : Nat → Nat → Int)
    (K : Nat → Nat → Nat → Int)
    (hK : AllEntries n1 n2 n3 fun i j k => tri u v w Δ i j k = p * K i j k) :
    CarryTrivial p Δ n1 n2 n3 u v w ↔
      ∃ a b c : Nat → Nat → Int,
        AllEntries n1 n2 n3 fun i j k => p ∣ K i j k - tan u v w a b c Δ i j k := by
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨a, b, c, fun i hi j hj k hk => ?_⟩
    obtain ⟨q, hq⟩ := h i hi j hj k hk
    rw [hK i hi j hj k hk] at hq
    exact ⟨q, Int.eq_of_mul_eq_mul_left hp (by grind)⟩
  · rintro ⟨a, b, c, h⟩
    refine ⟨a, b, c, fun i hi j hj k hk => ?_⟩
    obtain ⟨q, hq⟩ := h i hi j hj k hk
    rw [hK i hi j hj k hk]
    exact ⟨q, by grind⟩

theorem tri_sub_tan (u v w a b c : Nat → Nat → Int) (p : Int) (Δ i j k : Nat) :
    tri u v w Δ i j k - p * tan u v w a b c Δ i j k
      = ssum (fun s => u s i * v s j * w s k
          - p * (a s i * v s j * w s k + u s i * b s j * w s k + u s i * v s j * c s k)) Δ := by
  unfold tri tan
  rw [← ssum_mul_left, ← ssum_sub]

/-! ## Mode swaps -/

theorem tri_swap12 (u v w : Nat → Nat → Int) (Δ i j k : Nat) :
    tri u v w Δ i j k = tri v u w Δ j i k := by
  unfold tri; apply ssum_congr; intro s _; grind

theorem tan_swap12 (u v w a b c : Nat → Nat → Int) (Δ i j k : Nat) :
    tan u v w a b c Δ i j k = tan v u w b a c Δ j i k := by
  unfold tan; apply ssum_congr; intro s _; grind

theorem tri_swap13 (u v w : Nat → Nat → Int) (Δ i j k : Nat) :
    tri u v w Δ i j k = tri w v u Δ k j i := by
  unfold tri; apply ssum_congr; intro s _; grind

theorem tan_swap13 (u v w a b c : Nat → Nat → Int) (Δ i j k : Nat) :
    tan u v w a b c Δ i j k = tan w v u c b a Δ k j i := by
  unfold tan; apply ssum_congr; intro s _; grind

theorem cancels_swap12 {p : Int} {Δ n1 n2 n3 : Nat} {u v w : Nat → Nat → Int}
    (h : Cancels p Δ n1 n2 n3 u v w) : Cancels p Δ n2 n1 n3 v u w := by
  intro j hj i hi k hk; rw [← tri_swap12]; exact h i hi j hj k hk

theorem cancels_swap13 {p : Int} {Δ n1 n2 n3 : Nat} {u v w : Nat → Nat → Int}
    (h : Cancels p Δ n1 n2 n3 u v w) : Cancels p Δ n3 n2 n1 w v u := by
  intro k hk j hj i hi; rw [← tri_swap13]; exact h i hi j hj k hk

theorem carryTrivial_of_swap12 {p : Int} {Δ n1 n2 n3 : Nat} {u v w : Nat → Nat → Int}
    (h : CarryTrivial p Δ n2 n1 n3 v u w) : CarryTrivial p Δ n1 n2 n3 u v w := by
  obtain ⟨b, a, c, h⟩ := h
  refine ⟨a, b, c, fun i hi j hj k hk => ?_⟩
  dsimp only; rw [tri_swap12, tan_swap12]; exact h j hj i hi k hk

theorem carryTrivial_of_swap13 {p : Int} {Δ n1 n2 n3 : Nat} {u v w : Nat → Nat → Int}
    (h : CarryTrivial p Δ n3 n2 n1 w v u) : CarryTrivial p Δ n1 n2 n3 u v w := by
  obtain ⟨c, b, a, h⟩ := h
  refine ⟨a, b, c, fun i hi j hj k hk => ?_⟩
  dsimp only; rw [tri_swap13, tan_swap13]; exact h k hk j hj i hi

/-! ## Degenerate terms -/

/-- Term `s` has a factor that vanishes modulo `p`. -/
def Deg (p : Int) (n1 n2 n3 : Nat) (u v w : Nat → Nat → Int) (s : Nat) : Prop :=
  (∀ i, i < n1 → p ∣ u s i) ∨ (∀ j, j < n2 → p ∣ v s j) ∨ (∀ k, k < n3 → p ∣ w s k)

open Classical in
/-- Replace every degenerate term by the zero term. -/
noncomputable def kill (p : Int) (n1 n2 n3 : Nat) (u v w x : Nat → Nat → Int) :
    Nat → Nat → Int :=
  fun s i => if Deg p n1 n2 n3 u v w s then 0 else x s i

theorem kill_deg {p : Int} {n1 n2 n3 : Nat} {u v w : Nat → Nat → Int} (x : Nat → Nat → Int)
    {s : Nat} (h : Deg p n1 n2 n3 u v w s) (i : Nat) : kill p n1 n2 n3 u v w x s i = 0 := by
  simp [kill, h]

theorem kill_nondeg {p : Int} {n1 n2 n3 : Nat} {u v w : Nat → Nat → Int} (x : Nat → Nat → Int)
    {s : Nat} (h : ¬ Deg p n1 n2 n3 u v w s) (i : Nat) : kill p n1 n2 n3 u v w x s i = x s i := by
  simp [kill, h]

/-- After killing, each term is either the zero term or has a unit coordinate in every
factor. -/
theorem kill_dichotomy (p : Int) (n1 n2 n3 : Nat) (u v w : Nat → Nat → Int) (s : Nat) :
    ((∀ i, kill p n1 n2 n3 u v w u s i = 0) ∧ (∀ j, kill p n1 n2 n3 u v w v s j = 0) ∧
      (∀ k, kill p n1 n2 n3 u v w w s k = 0)) ∨
    ((∃ i, i < n1 ∧ ¬ p ∣ kill p n1 n2 n3 u v w u s i) ∧
      (∃ j, j < n2 ∧ ¬ p ∣ kill p n1 n2 n3 u v w v s j) ∧
      (∃ k, k < n3 ∧ ¬ p ∣ kill p n1 n2 n3 u v w w s k)) := by
  by_cases h : Deg p n1 n2 n3 u v w s
  · exact Or.inl ⟨kill_deg u h, kill_deg v h, kill_deg w h⟩
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · exact Classical.byContradiction fun hne => h (Or.inl fun i hi =>
        Classical.byContradiction fun h' => hne ⟨i, hi, by rw [kill_nondeg u h]; exact h'⟩)
    · exact Classical.byContradiction fun hne => h (Or.inr (Or.inl fun j hj =>
        Classical.byContradiction fun h' => hne ⟨j, hj, by rw [kill_nondeg v h]; exact h'⟩))
    · exact Classical.byContradiction fun hne => h (Or.inr (Or.inr fun k hk =>
        Classical.byContradiction fun h' => hne ⟨k, hk, by rw [kill_nondeg w h]; exact h'⟩))

theorem deg_term_dvd {p : Int} {n1 n2 n3 : Nat} {u v w : Nat → Nat → Int} {s : Nat}
    (h : Deg p n1 n2 n3 u v w s) {i j k : Nat} (hi : i < n1) (hj : j < n2) (hk : k < n3) :
    p ∣ u s i * v s j * w s k := by
  rcases h with h | h | h
  · exact Int.dvd_trans (h i hi) (Int.dvd_trans (Int.dvd_mul_right _ (v s j))
      (Int.dvd_mul_right _ _))
  · exact Int.dvd_trans (h j hj) (Int.dvd_trans (Int.dvd_mul_left (u s i) (v s j))
      (Int.dvd_mul_right _ _))
  · exact Int.dvd_trans (h k hk) (Int.dvd_mul_left _ _)

/-- Killing degenerate terms preserves cancellation. -/
theorem cancels_kill {p : Int} {Δ n1 n2 n3 : Nat} {u v w : Nat → Nat → Int}
    (h : Cancels p Δ n1 n2 n3 u v w) :
    Cancels p Δ n1 n2 n3 (kill p n1 n2 n3 u v w u) (kill p n1 n2 n3 u v w v)
      (kill p n1 n2 n3 u v w w) := by
  intro i hi j hj k hk
  have h1 := h i hi j hj k hk
  have h2 : p ∣ tri u v w Δ i j k - tri (kill p n1 n2 n3 u v w u) (kill p n1 n2 n3 u v w v)
      (kill p n1 n2 n3 u v w w) Δ i j k := by
    unfold tri
    apply ssum_dvd_sub; intro s _
    by_cases hd : Deg p n1 n2 n3 u v w s
    · rw [kill_deg u hd, kill_deg v hd, kill_deg w hd]
      have := deg_term_dvd hd hi hj hk
      simpa using this
    · rw [kill_nondeg u hd, kill_nondeg v hd, kill_nondeg w hd]; simp
  have := Int.dvd_sub h1 h2
  rwa [Int.sub_sub_self] at this

open Classical in
/-- Carry triviality of the killed tuple implies carry triviality of the original. -/
theorem carryTrivial_of_kill {p : Int} {Δ n1 n2 n3 : Nat} {u v w : Nat → Nat → Int}
    (h : CarryTrivial p Δ n1 n2 n3 (kill p n1 n2 n3 u v w u) (kill p n1 n2 n3 u v w v)
      (kill p n1 n2 n3 u v w w)) : CarryTrivial p Δ n1 n2 n3 u v w := by
  obtain ⟨a', b', c', h⟩ := h
  let DU : Nat → Prop := fun s => ∀ i, i < n1 → p ∣ u s i
  let DV : Nat → Prop := fun s => ∀ j, j < n2 → p ∣ v s j
  let a : Nat → Nat → Int := fun s i =>
    if Deg p n1 n2 n3 u v w s then (if DU s then u s i / p else 0) else a' s i
  let b : Nat → Nat → Int := fun s j =>
    if Deg p n1 n2 n3 u v w s then (if DU s then 0 else if DV s then v s j / p else 0)
    else b' s j
  let c : Nat → Nat → Int := fun s k =>
    if Deg p n1 n2 n3 u v w s then (if DU s then 0 else if DV s then 0 else w s k / p)
    else c' s k
  refine ⟨a, b, c, fun i hi j hj k hk => ?_⟩
  have hk' := h i hi j hj k hk
  dsimp only at hk' ⊢
  rw [tri_sub_tan] at hk' ⊢
  have hd := ssum_dvd_sub (d := p * p) (n := Δ)
    (f := fun s => u s i * v s j * w s k
      - p * (a s i * v s j * w s k + u s i * b s j * w s k + u s i * v s j * c s k))
    (g := fun s => kill p n1 n2 n3 u v w u s i * kill p n1 n2 n3 u v w v s j
      * kill p n1 n2 n3 u v w w s k
      - p * (a' s i * kill p n1 n2 n3 u v w v s j * kill p n1 n2 n3 u v w w s k
        + kill p n1 n2 n3 u v w u s i * b' s j * kill p n1 n2 n3 u v w w s k
        + kill p n1 n2 n3 u v w u s i * kill p n1 n2 n3 u v w v s j * c' s k)) (by
      intro s _
      by_cases hD : Deg p n1 n2 n3 u v w s
      · rw [kill_deg u hD, kill_deg v hD, kill_deg w hD]
        by_cases hU : DU s
        · have hm := Int.mul_ediv_cancel' (hU i hi)
          refine ⟨0, ?_⟩
          simp only [a, b, c, hD, hU, ite_true]
          rw [← hm]; grind
        · by_cases hV : DV s
          · have hm := Int.mul_ediv_cancel' (hV j hj)
            refine ⟨0, ?_⟩
            simp only [a, b, c, hD, hU, hV, ite_true, ite_false]
            rw [← hm]; grind
          · have hW : ∀ k, k < n3 → p ∣ w s k := by
              rcases hD with h1 | h1 | h1
              · exact absurd h1 hU
              · exact absurd h1 hV
              · exact h1
            have hm := Int.mul_ediv_cancel' (hW k hk)
            refine ⟨0, ?_⟩
            simp only [a, b, c, hD, hU, hV, ite_true, ite_false]
            rw [← hm]; grind
      · rw [kill_nondeg u hD, kill_nondeg v hD, kill_nondeg w hD]
        simp only [a, b, c, hD, ite_false]
        exact ⟨0, by grind⟩)
  have := Int.dvd_add hd hk'
  rwa [Int.sub_add_cancel] at this

/-! ## Common factor reduction to order 2 -/

/-- If `p ∣ x - λ y` and `x` is a unit mod `p`, then `λ` is invertible mod `p`. -/
theorem inv_of_prop {p : Int} (hp : EuclidPrime p) {x y lam : Int} (h : p ∣ x - lam * y)
    (hx : ¬ p ∣ x) : ∃ μ, p ∣ lam * μ - 1 := by
  apply hp.inv
  intro hl
  apply hx
  have : x = (x - lam * y) + lam * y := by grind
  rw [this]
  exact Int.dvd_add h (Int.dvd_trans hl (Int.dvd_mul_right _ _))

open Classical in
/-- **Common factor reduction.**  Suppose every first factor satisfies
`u_s ≡ λ_s U0 (mod p)` for a fixed vector `U0` with a unit coordinate, and each `λ_s` is
invertible mod `p` unless term `s` is the zero term.  Then a cancelling tuple has
trivial Witt carry (by the order-2 theorem applied to `(v_s, λ_s w_s)`). -/
theorem carryTrivial_of_common_u (p : Int) (hp : EuclidPrime p) (Δ n1 n2 n3 : Nat)
    (u v w : Nat → Nat → Int) (U0 : Nat → Int) (i0 : Nat) (hi0 : i0 < n1)
    (hU0 : ¬ p ∣ U0 i0) (lam : Nat → Int)
    (hprop : ∀ s, s < Δ → ∀ i, i < n1 → p ∣ u s i - lam s * U0 i)
    (hunit : ∀ s, s < Δ → (∃ μ, p ∣ lam s * μ - 1) ∨
      ((∀ i, i < n1 → u s i = 0) ∧ (∀ j, j < n2 → v s j = 0) ∧ (∀ k, k < n3 → w s k = 0)))
    (hc : Cancels p Δ n1 n2 n3 u v w) : CarryTrivial p Δ n1 n2 n3 u v w := by
  have hp0 := hp.ne_zero
  let mw : Nat → Nat → Int := fun s k => lam s * w s k
  -- the order-2 tuple `(v_s, λ_s w_s)` cancels
  have hmc : ∀ j, j < n2 → ∀ k, k < n3 → p ∣ mtri v mw Δ j k := by
    intro j hj k hk
    have h1 := hc i0 hi0 j hj k hk
    have h2 : p ∣ tri u v w Δ i0 j k - U0 i0 * mtri v mw Δ j k := by
      unfold tri mtri
      rw [← ssum_mul_left]
      apply ssum_dvd_sub; intro s hs
      have e : u s i0 * v s j * w s k - U0 i0 * (v s j * mw s k)
          = (u s i0 - lam s * U0 i0) * (v s j * w s k) := by simp only [mw]; grind
      rw [e]; exact Int.dvd_trans (hprop s hs i0 hi0) (Int.dvd_mul_right _ _)
    have h3 : p ∣ U0 i0 * mtri v mw Δ j k := by
      have := Int.dvd_sub h1 h2
      rwa [Int.sub_sub_self] at this
    rcases hp.2 _ _ h3 with h | h
    · exact absurd h hU0
    · exact h
  obtain ⟨a', b', hm⟩ := matrix_witt_carry_trivial p hp n2 n3 Δ v mw hmc
  let ρ : Nat → Nat → Int := fun s i => (u s i - lam s * U0 i) / p
  let μ : Nat → Int := fun s =>
    if h : ∃ μ, p ∣ lam s * μ - 1 then Classical.choose h else 0
  refine ⟨ρ, a', fun s k => μ s * b' s k, fun i hi j hj k hk => ?_⟩
  dsimp only
  rw [tri_sub_tan]
  have hY : U0 i * (mtri v mw Δ j k - p * mtan v mw a' b' Δ j k)
      = ssum (fun s => U0 i * (v s j * (lam s * w s k)
          - p * (a' s j * (lam s * w s k) + v s j * b' s k))) Δ := by
    unfold mtri mtan
    rw [← ssum_mul_left, ← ssum_sub, ← ssum_mul_left]
  have hd := ssum_dvd_sub (d := p * p) (n := Δ)
    (f := fun s => u s i * v s j * w s k
      - p * (ρ s i * v s j * w s k + u s i * a' s j * w s k + u s i * v s j * (μ s * b' s k)))
    (g := fun s => U0 i * (v s j * (lam s * w s k)
      - p * (a' s j * (lam s * w s k) + v s j * b' s k))) (by
      intro s hs
      have hρ : u s i = lam s * U0 i + p * ρ s i := by
        have := Int.mul_ediv_cancel' (hprop s hs i hi)
        simp only [ρ]; grind
      rcases hunit s hs with hinv | ⟨hu0, hv0, hw0⟩
      · have hμ : p ∣ lam s * μ s - 1 := by
          simp only [μ]
          rw [dite_eq_left hinv]
          exact Classical.choose_spec hinv
        obtain ⟨τ, hτ⟩ := hμ
        refine ⟨-(ρ s i * a' s j * w s k + τ * U0 i * v s j * b' s k
          + ρ s i * μ s * v s j * b' s k), ?_⟩
        rw [hρ]
        have e : lam s * μ s = 1 + p * τ := by grind
        grind
      · rw [hv0 j hj, hw0 k hk]; exact ⟨0, by grind⟩)
  have hm' : p * p ∣ U0 i * (mtri v mw Δ j k - p * mtan v mw a' b' Δ j k) :=
    Int.dvd_trans (hm j hj k hk) (Int.dvd_mul_left _ _)
  rw [hY] at hm'
  have := Int.dvd_add hd hm'
  rwa [Int.sub_add_cancel] at this

end WittCarryDualSieve
