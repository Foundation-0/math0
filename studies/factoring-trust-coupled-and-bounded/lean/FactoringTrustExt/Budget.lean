import FactoringTrustExt.Characterization

/-!
# Budget: certificates of bounded size

A sizing gives every encoded object a natural number, with a fixed overhead
for pairs. A budget gives every record the largest certificate size allowed
there. Polynomial budgets are one family.

* `within_iff`: at the identity commitment, bounded verification is bounded
  certifiability with monotonicity, for every budget. Nothing is asked of
  the budget along growth.
* `budget_characterization`: the form `D ∩ C ∩ M` over any admissible
  cohesive commitment function, for a family of budgets that the stratum can
  test and that absorbs the cost of opening the commitment.
* `trunc_monotone_iff`: the exact place where growth of the budget matters.
  Cutting a persistent certificate relation at the budget keeps it monotone
  exactly when no step drops a size that was affordable.
* `budget_drop`: two records and two certificates where the budget falls and
  the cut claim loses `M`, while the uncut claim meets `D`, `C` and `M`.
-/

namespace FactoringTrustExt

universe u

variable {R X K : Type} {S : Stratum.{u}}

/-- Sizes for encoded objects, with a fixed overhead for a pair. -/
structure Sizing (S : Stratum.{u}) where
  size : ∀ {α : Type}, S.Enc α → α → Nat
  over : Nat
  pair_le : ∀ {α β : Type} (ea : S.Enc α) (eb : S.Enc β) (p : α × β),
    size (S.prod ea eb) p ≤ size ea p.1 + size eb p.2 + over

/-- Certifiable from the record alone by certificates within the budget. -/
def CertifiableWithin (Z : Sizing S) (eR : S.Enc R) (β : R → Nat) (φ : R → X → Prop) : Prop :=
  ∃ (W : Type) (eW : S.Enc W) (Chk : R → W → Prop),
    S.Dec (S.prod eR eW) (fun p => Chk p.1 p.2) ∧
      ∀ w ξ, φ w ξ ↔ ∃ t, Z.size eW t ≤ β w ∧ Chk w t

/-- Certifiable within the budget given the record and the context. -/
def CertifiableGivenWithin (Z : Sizing S) (eR : S.Enc R) (eX : S.Enc X) (β : R → Nat)
    (φ : R → X → Prop) : Prop :=
  CertifiableWithin Z (S.prod eR eX) (fun p : R × X => β p.1)
    (fun (p : R × X) (_ : Unit) => φ p.1 p.2)

/-- A scheme whose certificates fit the budget: honest certificates fit, and
    an accepted certificate that fits is sound along growth. -/
def VerifiableWithin (Z : Sizing S) (eK : S.Enc K) (κ : R → K) (G : Growth R) (β : R → Nat)
    (φ : R → X → Prop) : Prop :=
  ∃ (P : Type) (eP : S.Enc P) (V : K → P → Prop),
    S.Dec (S.prod eK eP) (fun p => V p.1 p.2) ∧
      (∀ w ξ, φ w ξ → ∃ c, Z.size eP c ≤ β w ∧ V (κ w) c) ∧
      ∀ w c, Z.size eP c ≤ β w → V (κ w) c → ∀ v ξ, G.grow w v → φ v ξ

theorem CertifiableWithin.determined {Z : Sizing S} {eR : S.Enc R} {β : R → Nat}
    {φ : R → X → Prop} (h : CertifiableWithin Z eR β φ) : Determined φ := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact fun w ξ ζ => (h w ξ).trans (h w ζ).symm

theorem VerifiableWithin.monotone {Z : Sizing S} {eK : S.Enc K} {κ : R → K} {G : Growth R}
    {β : R → Nat} {φ : R → X → Prop} (h : VerifiableWithin Z eK κ G β φ) : Monotone G φ := by
  obtain ⟨_, _, _, _, hc, hs⟩ := h
  intro w v ξ hφ hg
  obtain ⟨c, hb, hV⟩ := hc w ξ hφ
  exact hs w c hb hV v ξ hg

theorem VerifiableWithin.certifiable (hS : S.Closed) {Z : Sizing S} {eR : S.Enc R}
    {eK : S.Enc K} {κ : R → K} (hκ : S.Fn eR eK κ) {G : Growth R} {β : R → Nat}
    {φ : R → X → Prop} (h : VerifiableWithin Z eK κ G β φ) : CertifiableWithin Z eR β φ := by
  obtain ⟨P, eP, V, hD, hc, hs⟩ := h
  exact ⟨P, eP, fun w c => V (κ w) c,
    hS.dec_comp (f := fun p : R × P => (κ p.1, p.2)) hD
      (hS.fn_pair (hS.fn_comp hκ hS.fn_fst) hS.fn_snd),
    fun w ξ => ⟨hc w ξ, fun ⟨c, hb, hV⟩ => hs w c hb hV w ξ (G.refl w)⟩⟩

/-- **Every budget, no condition on growth.** At the identity commitment a
    claim verifies within `β` exactly when it is certifiable within `β` and
    monotone. No closure is used either. -/
theorem within_iff (Z : Sizing S) (eR : S.Enc R) (G : Growth R) (β : R → Nat)
    (φ : R → X → Prop) :
    VerifiableWithin Z eR id G β φ ↔ CertifiableWithin Z eR β φ ∧ Monotone G φ := by
  constructor
  · intro h
    refine ⟨?_, h.monotone⟩
    obtain ⟨P, eP, V, hD, hc, hs⟩ := h
    exact ⟨P, eP, V, hD, fun w ξ =>
      ⟨hc w ξ, fun ⟨c, hb, hV⟩ => hs w c hb hV w ξ (G.refl w)⟩⟩
  · rintro ⟨⟨W, eW, Chk, hD, hiff⟩, hm⟩
    exact ⟨W, eW, Chk, hD, fun w ξ => (hiff w ξ).mp,
      fun w t hb hV v ξ hg => hm w v ξ ((hiff w ξ).mpr ⟨t, hb, hV⟩) hg⟩

/-- A family of budgets that the stratum can test, and that absorbs the size
    of the record and any constant. -/
structure Budgets (Z : Sizing S) (eR : S.Enc R) (𝓑 : (R → Nat) → Prop) : Prop where
  metered : ∀ β, 𝓑 β → ∀ {W : Type} (eW : S.Enc W),
    S.Dec (S.prod eR eW) (fun p => Z.size eW p.2 ≤ β p.1)
  absorb : ∀ β, 𝓑 β → ∀ c, ∃ β', 𝓑 β' ∧ ∀ w, Z.size eR w + β w + c ≤ β' w

/-- **Bounded characterization.** Over an admissible cohesive commitment
    function at a closed stratum, verification within some budget of the
    family is `D ∩ C ∩ M`, with `C` read within the family. The budgets are
    not asked to grow with the record. -/
theorem budget_characterization [Nonempty X] (hS : S.Closed) (Z : Sizing S) {eR : S.Enc R}
    {eK : S.Enc K} (eX : S.Enc X) {κ : R → K} (hκ : S.Fn eR eK κ)
    (hEq : S.Dec (S.prod eK eK) (fun p => p.1 = p.2)) {G : Growth R} (hcoh : Cohesive G κ)
    {𝓑 : (R → Nat) → Prop} (h𝓑 : Budgets Z eR 𝓑) (φ : R → X → Prop) :
    (∃ β, 𝓑 β ∧ VerifiableWithin Z eK κ G β φ) ↔
      Determined φ ∧ (∃ β, 𝓑 β ∧ CertifiableGivenWithin Z eR eX β φ) ∧ Monotone G φ := by
  constructor
  · rintro ⟨β, hβ, h⟩
    have hc := h.certifiable hS hκ
    refine ⟨hc.determined, ⟨β, hβ, ?_⟩, h.monotone⟩
    obtain ⟨W, eW, Chk, hD, hiff⟩ := hc
    exact ⟨W, eW, fun p t => Chk p.1 t,
      hS.dec_comp (f := fun q : (R × X) × W => (q.1.1, q.2)) hD
        (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_fst) hS.fn_snd), fun p _ => hiff p.1 p.2⟩
  · rintro ⟨hd, ⟨β, hβ, W, eW, Chk, hD, hiff⟩, hm⟩
    obtain ⟨ξ0⟩ := ‹Nonempty X›
    obtain ⟨β', hβ', hle⟩ := h𝓑.absorb β hβ (Z.size eX ξ0 + 2 * Z.over)
    refine ⟨β', hβ', R × (X × W), S.prod eR (S.prod eX eW),
      fun k c => (Chk (c.1, c.2.1) c.2.2 ∧ Z.size eW c.2.2 ≤ β c.1) ∧ κ c.1 = k, ?_, ?_, ?_⟩
    · refine hS.dec_and (hS.dec_and ?_ ?_) ?_
      · exact hS.dec_comp
          (f := fun q : K × (R × (X × W)) => ((q.2.1, q.2.2.1), q.2.2.2)) hD
          (hS.fn_pair (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd)
            (hS.fn_comp hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd)))
            (hS.fn_comp hS.fn_snd (hS.fn_comp hS.fn_snd hS.fn_snd)))
      · exact hS.dec_comp (f := fun q : K × (R × (X × W)) => (q.2.1, q.2.2.2))
          (h𝓑.metered β hβ eW) (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd)
            (hS.fn_comp hS.fn_snd (hS.fn_comp hS.fn_snd hS.fn_snd)))
      · exact hS.dec_comp (f := fun q : K × (R × (X × W)) => (κ q.2.1, q.1)) hEq
          (hS.fn_pair (hS.fn_comp hκ (hS.fn_comp hS.fn_fst hS.fn_snd)) hS.fn_fst)
    · intro w ξ hφ
      obtain ⟨t, hb, ht⟩ := (hiff (w, ξ0) ()).mp ((hd w ξ ξ0).mp hφ)
      refine ⟨(w, (ξ0, t)), ?_, ⟨ht, hb⟩, rfl⟩
      have h1 := Z.pair_le eR (S.prod eX eW) (w, (ξ0, t))
      have h2 := Z.pair_le eX eW (ξ0, t)
      have h3 := hle w
      have hb : Z.size eW t ≤ β w := hb
      simp only at h1 h2
      omega
    · rintro w ⟨x, ζ, t⟩ - ⟨⟨ht, hb⟩, he⟩ v ξ hg
      have hx : φ x ξ := (hd x ζ ξ).mp ((hiff (x, ζ) ()).mpr ⟨t, hb, ht⟩)
      exact hm w v ξ (hm.star x w ξ hx (hcoh x w he)) hg

/-! ## Polynomial budgets -/

theorem poly_absorb (s k c : Nat) : s + (s + k) ^ k + c ≤ (s + (k + c + 2)) ^ (k + c + 2) := by
  have hm : 0 < s + (k + c + 2) := by omega
  have h1 : (s + k) ^ k ≤ (s + (k + c + 2)) ^ (k + 1) :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right hm (by omega))
  have h2 : s + c ≤ (s + (k + c + 2)) ^ (k + 1) := by
    refine Nat.le_trans (by rw [Nat.pow_one]; omega : s + c ≤ (s + (k + c + 2)) ^ 1) ?_
    exact Nat.pow_le_pow_right hm (by omega)
  have h3 : (s + (k + c + 2)) ^ (k + 1) * 2 ≤ (s + (k + c + 2)) ^ (k + 1) * (s + (k + c + 2)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : (s + (k + c + 2)) ^ (k + 1) * (s + (k + c + 2)) = (s + (k + c + 2)) ^ (k + 2) := rfl
  have h5 : (s + (k + c + 2)) ^ (k + 2) ≤ (s + (k + c + 2)) ^ (k + c + 2) :=
    Nat.pow_le_pow_right hm (by omega)
  omega

/-- The budgets `(size w + k) ^ k`. -/
def Poly (Z : Sizing S) (eR : S.Enc R) (β : R → Nat) : Prop :=
  ∃ k, β = fun w => (Z.size eR w + k) ^ k

/-- **Polynomial budgets are an instance** whenever the stratum can compare a
    certificate size with a polynomial in the record size. -/
theorem poly_budgets (Z : Sizing S) (eR : S.Enc R)
    (hmeter : ∀ (k : Nat) {W : Type} (eW : S.Enc W),
      S.Dec (S.prod eR eW) (fun p => Z.size eW p.2 ≤ (Z.size eR p.1 + k) ^ k)) :
    Budgets Z eR (Poly Z eR) where
  metered := by
    rintro _ ⟨k, rfl⟩ W eW
    exact hmeter k eW
  absorb := by
    rintro _ ⟨k, rfl⟩ c
    exact ⟨_, ⟨k + c + 2, rfl⟩, fun w => poly_absorb _ k c⟩

/-! ## An unbounded verifier with sizes -/

/-- An unbounded verifier whose encodings are positive size functions. -/
def sized : Stratum.{0} where
  Enc α := { f : α → Nat // ∀ a, 1 ≤ f a }
  prod a b := ⟨fun p => a.val p.1 + b.val p.2, fun p => Nat.le_add_right_of_le (a.property p.1)⟩
  Dec _ _ := True
  Fn _ _ _ := True

theorem sized_closed : sized.Closed :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, trivial, trivial,
    fun _ _ => trivial⟩

/-- The sizes of `sized`. -/
def sizes : Sizing sized where
  size e a := e.val a
  over := 0
  pair_le _ _ _ := Nat.le_refl _

/-- The hypotheses of `budget_characterization` can be met. -/
theorem sized_poly_budgets (eR : sized.Enc R) : Budgets sizes eR (Poly sizes eR) :=
  poly_budgets sizes eR fun _ _ _ => trivial

/-! ## Cutting a certificate relation at the budget -/

/-- Some certificate that fits the budget is accepted. -/
def trunc {W : Type} (cost : W → Nat) (β : R → Nat) (χ : R → W → Prop) : R → X → Prop :=
  fun w _ => ∃ t, cost t ≤ β w ∧ χ w t

/-- **Where growth of the budget matters.** Cutting at the budget keeps every
    persistent certificate relation monotone exactly when every size that is
    affordable before a step is affordable after it. -/
theorem trunc_monotone_iff [Nonempty X] {W : Type} (cost : W → Nat) (β : R → Nat)
    (G : Growth R) :
    (∀ χ : R → W → Prop, (∀ w v t, χ w t → G.grow w v → χ v t) →
        Monotone G (trunc cost β χ : R → X → Prop)) ↔
      ∀ w v, G.grow w v → ∀ t, cost t ≤ β w → cost t ≤ β v := by
  constructor
  · intro h w v hg t ht
    obtain ⟨ξ⟩ := ‹Nonempty X›
    obtain ⟨_, hb, rfl⟩ := h (fun _ s => s = t) (fun _ _ _ e _ => e) w v ξ ⟨t, ht, rfl⟩ hg
    exact hb
  · rintro h χ hχ w v ξ ⟨t, hb, ht⟩ hg
    exact ⟨t, h w v hg t hb, hχ w v t ht hg⟩

/-- When every number is the size of some certificate, the condition says
    that the budget never falls along growth. -/
theorem trunc_monotone_iff_le [Nonempty X] {W : Type} (cost : W → Nat)
    (hcost : ∀ n, ∃ t, cost t = n) (β : R → Nat) (G : Growth R) :
    (∀ χ : R → W → Prop, (∀ w v t, χ w t → G.grow w v → χ v t) →
        Monotone G (trunc cost β χ : R → X → Prop)) ↔ ∀ w v, G.grow w v → β w ≤ β v := by
  rw [trunc_monotone_iff]
  constructor
  · intro h w v hg
    obtain ⟨t, ht⟩ := hcost (β w)
    exact ht ▸ h w v hg t (Nat.le_of_eq ht)
  · exact fun h w v hg t ht => Nat.le_trans ht (h w v hg)

/-- A persistent decidable certificate relation, cut at a budget that never
    falls, verifies within that budget. -/
theorem trunc_verifiable [Nonempty X] {W : Type} (Z : Sizing S) (eR : S.Enc R) (eW : S.Enc W)
    {χ : R → W → Prop} (hD : S.Dec (S.prod eR eW) (fun p => χ p.1 p.2)) {β : R → Nat}
    {G : Growth R} (hχ : ∀ w v t, χ w t → G.grow w v → χ v t)
    (hβ : ∀ w v, G.grow w v → β w ≤ β v) :
    VerifiableWithin Z eR id G β (trunc (Z.size eW) β χ : R → X → Prop) :=
  (within_iff Z eR G β _).mpr ⟨⟨W, eW, χ, hD, fun _ _ => Iff.rfl⟩,
    (trunc_monotone_iff _ β G).mpr (fun w v hg _ ht => Nat.le_trans ht (hβ w v hg)) χ hχ⟩

/-! ## Budgets that fall -/

/-- Certificate sizes: `false` has size one, `true` has size two. -/
def costBool : sized.Enc Bool := ⟨fun t => if t then 2 else 1, fun t => by cases t <;> decide⟩

/-- A budget that falls from two to one along the only step of `twoStep`. -/
def falling : Bool → Nat := fun w => if w then 1 else 2

/-- Only the certificate `true` is accepted, at every record. -/
def heavy : Bool → Bool → Prop := fun _ t => t = true

/-- **Budget drop.** The uncut claim meets all three conditions and verifies.
    The claim cut at the falling budget is determined and certifiable within
    the budget. It is not monotone, so no scheme verifies it for good, at any
    budget and over any commitment function. -/
theorem budget_drop :
    let full : Bool → Unit → Prop := fun w _ => ∃ t, heavy w t
    let cut : Bool → Unit → Prop := trunc costBool.val falling heavy
    (Determined full ∧ Certifiable sized costBool full ∧ Monotone twoStep full ∧
      Verifiable sized costBool id twoStep.grow full) ∧
    (Determined cut ∧ CertifiableWithin sizes costBool falling cut ∧ ¬ Monotone twoStep cut) ∧
    ∀ (S : Stratum.{u}) (Z : Sizing S) (K : Type) (eK : S.Enc K) (κ : Bool → K) (β : Bool → Nat),
      ¬ VerifiableWithin Z eK κ twoStep β cut := by
  intro full cut
  have hfull : ∀ w ξ, full w ξ := fun _ _ => ⟨true, rfl⟩
  have hC : Certifiable sized costBool full := ⟨Bool, costBool, heavy, trivial, fun _ _ => Iff.rfl⟩
  have hM : Monotone twoStep full := fun _ v ξ _ _ => hfull v ξ
  have hno : ¬ Monotone twoStep cut := by
    intro h
    obtain ⟨t, hb, ht⟩ := h false true () ⟨true, by decide, rfl⟩ (Or.inr ⟨rfl, rfl⟩)
    cases ht
    exact absurd hb (by decide)
  refine ⟨⟨fun _ _ _ => Iff.rfl, hC, hM, ?_⟩, ⟨fun _ _ _ => Iff.rfl,
    ⟨Bool, costBool, heavy, trivial, fun _ _ => Iff.rfl⟩, hno⟩,
    fun S Z K eK κ β h => hno h.monotone⟩
  exact (verifiable_iff (eR := costBool) sized_closed id trivial trivial
    (cohesive_of_injective _ fun _ _ e => e) _).mpr ⟨hC, hM⟩

/-- A budget of zero at `true`. -/
def starving : Bool → Nat := fun w => if w then 0 else 1

/-- **Bounding can also remove `C`.** The constantly true claim meets all
    three unbounded conditions and has no certificate system within the
    budget `starving`. -/
theorem budget_starve (eR : sized.Enc Bool) :
    let top : Bool → Unit → Prop := fun _ _ => True
    Determined top ∧ Certifiable sized eR top ∧ Monotone twoStep top ∧
      ¬ CertifiableWithin sizes eR starving top := by
  refine ⟨fun _ _ _ => Iff.rfl, ⟨Unit, ⟨fun _ => 1, fun _ => Nat.le_refl 1⟩, fun _ _ => True,
    trivial, fun _ _ => ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩⟩, fun _ _ _ _ _ => trivial, ?_⟩
  rintro ⟨W, eW, Chk, -, h⟩
  obtain ⟨t, hb, -⟩ := (h true ()).mp trivial
  exact absurd (Nat.le_trans (eW.property t) hb) (by decide)

end FactoringTrustExt
