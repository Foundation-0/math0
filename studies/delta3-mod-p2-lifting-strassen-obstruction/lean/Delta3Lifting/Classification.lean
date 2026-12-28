/-
  Exact classification of Delta = 3 residues modulo p² for every prime p:

    Reach3 p E  ⟺  E mod p ∈ sigma_3 ∪ (Tan + sigma_1) ∪ C₁ ∪ C₂ ∪ C₃.

  Branches A and B (some term ≡ 0 mod p) reduce to the Delta = 2 theorem. In Branch C all three
  terms are nonzero mod p; the rigidity lemma makes two modes collinear and the residue is an
  L-shaped tensor `u⊗v⊗z + Σ_t (a_t⊗v + u⊗b_t)⊗w_t` (t = 1, 2) in the remaining free mode.
-/
import Delta3Lifting.Rigidity

namespace Delta3Lifting

variable {α β γ : Type}

/-- a vector proportional (mod p) to a nonzero vector x is an exact integer combination
`y = l·x + p·a`; if y is nonzero mod p then l is a unit -/
theorem prop_decomp {p : Nat} (hp : NatPrime p) {ι : Type} {x y : ι → Int} (hx : NZ p x)
    (hpar : Par p x y) :
    ∃ (l : Int) (a : ι → Int), (∀ i, y i = l * x i + p * a i) ∧ (NZ p y → ¬ (p : Int) ∣ l) := by
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨ub, hub⟩ := exists_inv hp hi₀
  have hd : ∀ i, (p : Int) ∣ y i - (y i₀ * ub) * x i := fun i => by
    obtain ⟨c, hc⟩ := hub
    obtain ⟨d, hd⟩ := hpar i₀ i
    exact ⟨ub * d - y i * c, by grind⟩
  refine ⟨y i₀ * ub, fun i => (y i - (y i₀ * ub) * x i) / p, fun i => ?_, ?_⟩
  · have := Int.mul_ediv_cancel' (hd i); grind
  · intro ⟨i, hi⟩ hl
    apply hi
    obtain ⟨c, hc⟩ := hd i
    obtain ⟨e, he⟩ := hl
    exact ⟨c + e * x i, by grind⟩

/-- the polynomial identity behind the Branch C residue -/
theorem alg_core (p E U V w1 w2 w3 a2 a3 b2 b3 l2 l3 m2 m3 ρ z s t : Int)
    (ht : U * V * w1 + (l2 * U + p * a2) * (m2 * V + p * b2) * w2 +
      (l3 * U + p * a3) * (m3 * V + p * b3) * w3 - p * E = p * p * t)
    (hs : w3 - ((-ρ) * w1 + (-ρ * l2 * m2) * w2) = p * s)
    (hz : p * z = w1 + l2 * m2 * w2 + l3 * m3 * w3) :
    p * (E - (U * V * z + (m3 * (-ρ) * a3) * V * w1 + (m2 * a2 + m3 * (-ρ * l2 * m2) * a3) * V * w2
      + U * (l3 * (-ρ) * b3) * w1 + U * (l2 * b2 + l3 * (-ρ * l2 * m2) * b3) * w2)) =
    p * (p * ((m3 * a3 * V + l3 * U * b3) * s + (a2 * b2 * w2 + a3 * b3 * w3) - t)) := by
  grind

/-- **Branch C core.** Modes 1 and 2 collinear ⇒ the residue lies in the family C₃. -/
theorem cfam3_of_collinear {p : Nat} (hp : NatPrime p) (E : Ten α β γ)
    (u₁ u₂ u₃ : α → Int) (v₁ v₂ v₃ : β → Int) (w₁ w₂ w₃ : γ → Int)
    (hu : AllPar p u₁ u₂ u₃) (hv : AllPar p v₁ v₂ v₃) (hu₁ : NZ p u₁) (hv₁ : NZ p v₁)
    (hu₃ : NZ p u₃) (hv₃ : NZ p v₃)
    (hr : ∀ i j k, (p : Int) * p ∣
      u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k + u₃ i * v₃ j * w₃ k - p * E i j k) :
    CFam3 p E := by
  have hp0 : (p : Int) ≠ 0 := prime_ne_zero hp
  obtain ⟨l₂, a₂, hu₂, -⟩ := prop_decomp hp hu₁ hu.1
  obtain ⟨l₃, a₃, hu₃', hl₃⟩ := prop_decomp hp hu₁ hu.2.1
  obtain ⟨m₂, b₂, hv₂, -⟩ := prop_decomp hp hv₁ hv.1
  obtain ⟨m₃, b₃, hv₃', hm₃⟩ := prop_decomp hp hv₁ hv.2.1
  have hl3 := hl₃ hu₃
  have hm3 := hm₃ hv₃
  -- the mode-3 vector C = w₁ + l₂m₂w₂ + l₃m₃w₃ vanishes mod p
  obtain ⟨i₀, hi₀⟩ := hu₁
  obtain ⟨j₀, hj₀⟩ := hv₁
  have hC : ∀ k, (p : Int) ∣ w₁ k + l₂ * m₂ * w₂ k + l₃ * m₃ * w₃ k := fun k => by
    have h0 : (p : Int) ∣ (u₁ i₀ * v₁ j₀) * (w₁ k + l₂ * m₂ * w₂ k + l₃ * m₃ * w₃ k) := by
      obtain ⟨t, ht⟩ := hr i₀ j₀ k
      rw [hu₂ i₀, hu₃' i₀, hv₂ j₀, hv₃' j₀] at ht
      exact ⟨E i₀ j₀ k + p * t - (m₂ * a₂ i₀ * v₁ j₀ * w₂ k + l₂ * u₁ i₀ * b₂ j₀ * w₂ k +
        m₃ * a₃ i₀ * v₁ j₀ * w₃ k + l₃ * u₁ i₀ * b₃ j₀ * w₃ k) -
        p * (a₂ i₀ * b₂ j₀ * w₂ k + a₃ i₀ * b₃ j₀ * w₃ k), by grind⟩
    rcases prime_dvd_mul hp h0 with h | h
    · exact absurd h (not_dvd_mul hp hi₀ hj₀)
    · exact h
  -- eliminate w₃ modulo p
  obtain ⟨ρ, hρ⟩ := exists_inv hp (not_dvd_mul hp hl3 hm3)
  have hw3 : ∀ k, (p : Int) ∣ w₃ k - ((-ρ) * w₁ k + (-ρ * l₂ * m₂) * w₂ k) := fun k => by
    obtain ⟨c, hc⟩ := hC k
    obtain ⟨d, hd⟩ := hρ
    exact ⟨ρ * c - w₃ k * d, by grind⟩
  refine ⟨u₁, fun i => m₃ * (-ρ) * a₃ i, fun i => m₂ * a₂ i + m₃ * (-ρ * l₂ * m₂) * a₃ i,
    v₁, fun j => l₃ * (-ρ) * b₃ j, fun j => l₂ * b₂ j + l₃ * (-ρ * l₂ * m₂) * b₃ j,
    fun k => (w₁ k + l₂ * m₂ * w₂ k + l₃ * m₃ * w₃ k) / p, w₁, w₂, fun i j k => ?_⟩
  obtain ⟨t, ht⟩ := hr i j k
  rw [hu₂ i, hu₃' i, hv₂ j, hv₃' j] at ht
  obtain ⟨s, hs⟩ := hw3 k
  have hz := Int.mul_ediv_cancel' (hC k)
  refine ⟨(m₃ * a₃ i * v₁ j + l₃ * u₁ i * b₃ j) * s +
    (a₂ i * b₂ j * w₂ k + a₃ i * b₃ j * w₃ k) - t, ?_⟩
  apply Int.eq_of_mul_eq_mul_left hp0
  exact alg_core p (E i j k) (u₁ i) (v₁ j) (w₁ k) (w₂ k) (w₃ k) (a₂ i) (a₃ i) (b₂ j) (b₃ j)
    l₂ l₃ m₂ m₃ ρ _ s t ht hs hz

theorem cong_reorder {m : Int} {E : Ten α β γ} {F G : Ten α β γ} (h : Cong m E F)
    (e : ∀ i j k, F i j k = G i j k) : Cong m E G :=
  fun i j k => (h i j k).trans (MEq.of_eq (e i j k))

/-- Branch C: all three terms nonzero mod p ⇒ residue in C₁ ∪ C₂ ∪ C₃ -/
theorem branchC {p : Nat} (hp : NatPrime p) (E : Ten α β γ)
    (u₁ u₂ u₃ : α → Int) (v₁ v₂ v₃ : β → Int) (w₁ w₂ w₃ : γ → Int)
    (n₁ : ¬ ∀ i j k, (p : Int) ∣ u₁ i * v₁ j * w₁ k)
    (n₂ : ¬ ∀ i j k, (p : Int) ∣ u₂ i * v₂ j * w₂ k)
    (n₃ : ¬ ∀ i j k, (p : Int) ∣ u₃ i * v₃ j * w₃ k)
    (hr : ∀ i j k, (p : Int) * p ∣
      u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k + u₃ i * v₃ j * w₃ k - p * E i j k) :
    CFam1 p E ∨ CFam2 p E ∨ CFam3 p E := by
  have H : ∀ i j k, (p : Int) ∣ u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k + u₃ i * v₃ j * w₃ k :=
    fun i j k => by
      obtain ⟨t, ht⟩ := hr i j k
      exact ⟨p * t + E i j k, by grind⟩
  obtain ⟨hu₁, hv₁, hw₁⟩ := nz_factors u₁ v₁ w₁ n₁
  obtain ⟨hu₃, hv₃, hw₃⟩ := nz_factors u₃ v₃ w₃ n₃
  rcases rank1_sum3_zero_implies_two_modes_collinear hp u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ n₁ n₂ n₃ H
    with ⟨hu, hv⟩ | ⟨hu, hw⟩ | ⟨hv, hw⟩
  · exact Or.inr (Or.inr (cfam3_of_collinear hp E u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ hu hv hu₁ hv₁
      hu₃ hv₃ hr))
  · obtain ⟨u, a₁, a₂, v, b₁, b₂, z, x₁, x₂, hc⟩ :=
      cfam3_of_collinear hp (fun i k j => E i j k) u₁ u₂ u₃ w₁ w₂ w₃ v₁ v₂ v₃ hu hw hu₁ hw₁
        hu₃ hw₃ (fun i k j => dvd_of_eq (hr i j k) (by grind))
    exact Or.inr (Or.inl ⟨u, a₁, a₂, z, x₁, x₂, v, b₁, b₂, fun i j k =>
      (hc i k j).trans (MEq.of_eq (by grind))⟩)
  · obtain ⟨u, a₁, a₂, v, b₁, b₂, z, x₁, x₂, hc⟩ :=
      cfam3_of_collinear hp (fun j k i => E i j k) v₁ v₂ v₃ w₁ w₂ w₃ u₁ u₂ u₃ hv hw hv₁ hw₁
        hv₃ hw₃ (fun j k i => dvd_of_eq (hr i j k) (by grind))
    exact Or.inl ⟨z, x₁, x₂, u, a₁, a₂, v, b₁, b₂, fun i j k =>
      (hc j k i).trans (MEq.of_eq (by grind))⟩

/-- Branches A and B: if the third term vanishes mod p, the Delta = 2 theorem applies to the
first two, giving sigma_3 or Tan + sigma_1. -/
theorem branchAB {p : Nat} (hp : NatPrime p) (E : Ten α β γ)
    (u₁ u₂ u₃ : α → Int) (v₁ v₂ v₃ : β → Int) (w₁ w₂ w₃ : γ → Int)
    (z₃ : ∀ i j k, (p : Int) ∣ u₃ i * v₃ j * w₃ k)
    (hr : ∀ i j k, (p : Int) * p ∣
      u₁ i * v₁ j * w₁ k + u₂ i * v₂ j * w₂ k + u₃ i * v₃ j * w₃ k - p * E i j k) :
    Sigma3 p E ∨ TanP1 p E := by
  obtain ⟨d, e, f, hdef⟩ := rank1_div hp u₃ v₃ w₃ z₃
  have hR : Reach (p : Int) (fun i j k => E i j k - d i * e j * f k) :=
    ⟨u₁, v₁, w₁, u₂, v₂, w₂, fun i j k => dvd_of_eq (hr i j k) (by rw [hdef]; grind)⟩
  rcases secTan_of_reach hp _ hR with ⟨x₁, y₁, z₁, x₂, y₂, z₂, hc⟩ | ⟨u, v, w, a, b, c, hc⟩
  · exact Or.inl ⟨x₁, y₁, z₁, x₂, y₂, z₂, d, e, f, fun i j k => by
      obtain ⟨t, ht⟩ := hc i j k; exact ⟨t, by grind⟩⟩
  · exact Or.inr ⟨u, v, w, a, b, c, d, e, f, fun i j k => by
      obtain ⟨t, ht⟩ := hc i j k; exact ⟨t, by grind⟩⟩

theorem L3_of_reach3 {p : Nat} (hp : NatPrime p) (E : Ten α β γ) (h : Reach3 (p : Int) E) :
    L3 p E := by
  obtain ⟨u₁, v₁, w₁, u₂, v₂, w₂, u₃, v₃, w₃, hr⟩ := h
  have ofAB : Sigma3 p E ∨ TanP1 p E → L3 p E := fun h =>
    h.elim Or.inl (fun h => Or.inr (Or.inl h))
  by_cases z₃ : ∀ i j k, (p : Int) ∣ u₃ i * v₃ j * w₃ k
  · exact ofAB (branchAB hp E u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ z₃ hr)
  by_cases z₂ : ∀ i j k, (p : Int) ∣ u₂ i * v₂ j * w₂ k
  · exact ofAB (branchAB hp E u₁ u₃ u₂ v₁ v₃ v₂ w₁ w₃ w₂ z₂
      (fun i j k => dvd_of_eq (hr i j k) (by grind)))
  by_cases z₁ : ∀ i j k, (p : Int) ∣ u₁ i * v₁ j * w₁ k
  · exact ofAB (branchAB hp E u₂ u₃ u₁ v₂ v₃ v₁ w₂ w₃ w₁ z₁
      (fun i j k => dvd_of_eq (hr i j k) (by grind)))
  exact Or.inr (Or.inr (branchC hp E u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ z₁ z₂ z₃ hr))

/-- **Exact Delta = 3 classification (any prime p, any dimensions).** Three integer rank-one
tensors can satisfy `x₁+x₂+x₃ ≡ p·E (mod p²)` iff `E mod p` lies in
sigma_3 (Branch A) ∪ Tan + sigma_1 (Branch B) ∪ C₁ ∪ C₂ ∪ C₃ (Branch C). -/
theorem delta3_mod_p2_iff_branch_classification {p : Nat} (hp : NatPrime p) (E : Ten α β γ) :
    Reach3 (p : Int) E ↔
      Sigma3 p E ∨ TanP1 p E ∨ CFam1 p E ∨ CFam2 p E ∨ CFam3 p E :=
  ⟨L3_of_reach3 hp E, reach3_of_L3 _ E⟩

end Delta3Lifting
