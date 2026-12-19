import MobiusCrossRatioRigidity
import Theorems.UniformBombieriLang
import Theorems.Bridge.FermatForms

/-!
# Unilateral Case-4 `PGL₂` Möbius Expansion Beyond Single-Place Slope Clustering

Breaks through the unilateral Case-4 Möbius wall (`φ_u(x) = (x + u) / (x + 1)`, `u ∉ {0, 1}`)
via three unconditional, uniform-in-`u` pillars that completely bypass single-place
`SlopeClustering` and all three certified single-place obstructions:

1. **Exact Reversed-Cartesian Incidence & 2-Curve Vieta Multiplicity** (any field `K`):
   Setting `C_{s,t} : y (u x + s) = t (x + s)` on `X × B` with `(s, t) ∈ (X * C) × (B * φ_u(C))`
   yields `≥ #X * #B * #C` injective incidences, while any two distinct points on a common curve
   satisfy a non-degenerate quadratic in `s` whose roots obey Vieta's identity `s₁ * s₂ = u * x₁ * x₂`,
   turning the Case-4 involution into a harmless multiplicity-2 bound.

2. **Pillar 1 — Elementary Linearly-Ordered-Field Unilateral Expansion** (any linearly ordered
   field `K`, including `ℚ`, `ℝ`, all real number fields, and non-Archimedean ordered fields):
   - Exact 3-set ordered-grid inequality with zero calculus or topology.
   - Uniform-in-`u` unilateral `5/4` expansion:
     `n ^ 3 / (8 * (√(2 * n) + 1)) ≤ #(A' * A') * #(Y' * Y')`,
     `(1 / 5 : ℝ) * n ^ (5 / 4 : ℝ) ≤ max #(A' * A') #(Y' * Y')`.
   - Uniform-in-`u` and uniform-in-`h` iterated `h`-fold bootstrap for every `h ≥ 2`:
     `(1 / 400 : ℝ) * n ^ (3 - (2 : ℝ) ^ (-(h - 1 : ℤ))) ≤ #(A' ^ h) * #(Y' ^ h)` and
     `(1 / 20 : ℝ) * n ^ (3 / 2 - (2 : ℝ) ^ (-(h : ℤ))) ≤ max #(A' ^ h) #(Y' ^ h)`.

3. **Pillar 2 — Topology-Free Complex Unilateral `13/12 - o(1)` Expansion** (all of `ℂ`, hence
   every number field `K` — real OR totally imaginary — with absolute constants independent of
   `u` and `[K : ℚ]`):
   - Cleared-denominator Möbius half-plane pullbacks are affine halfspaces in `ℝ³` over
     `(Re x, Im x, ‖x‖²)`, certifying dual VC-dimension `≤ 3` via 10-line linear dependence.
   - Sauer–Shelah (`Φ₃(r) ≤ 1 + r³`), finite averaging, and recursive nearest-pair insertion
     produce a low-variation ordering (`≤ 20 * M * n^(2/3) * log (2 * n)`) without planar
     topology or graph libraries, yielding
     `(1 / 30 : ℝ) * n ^ (13 / 6 : ℝ) / √(log (2 * n)) ≤ #(A' * A') * #(Y' * Y')` and
     `(1 / 6 : ℝ) * n ^ (13 / 12 : ℝ) / (log (2 * n)) ^ (1 / 4 : ℝ) ≤ max #(A' * A') #(Y' * Y')`.

4. **Pillar 3 — All-Number-Field Bounded-Rank Full Quadratic Expansion & Sharp Energy** (every
   number field `K`, real or totally imaginary, uniform in `u ∈ K \ {0, 1}`):
   - Direct 3-chart regular-differential `IsGeneralType` proof for every separable degree-5/6
     hyperelliptic curve `y² = f(x)`, feeding `Theorems.bombieri_lang_uniform_count` to obtain
     the uniform point bound `ack 9 (max 6 (finrank ℚ K) + 1)`.
   - Unified fiber bound across generic fibers (`a = γ₁ x³, b = γ₂ y²`, degree-6 sextic) and
     exceptional fibers `t ∈ {1, u²}` when `u ≠ -1` (`a = γ₁ x⁵, b = γ₂ y²`, degree-5 quintic),
     delivering full exponent-2 growth `#A' * #B' - e * min #A' #B' ≤ C * #(φ_u(A') * φ_u(B'))`,
     sharp multiplicative energy `E_×(φ_u(A')) ≤ (C + e) * (#A')²` with `e = 1 + 1_{u = -1}`,
     and the exact `u = -1` double-exception negative control `A_N = {±2^i : 1 ≤ |i| ≤ N}`.
-/

open Finset Real NumberField Module Growth
open scoped BigOperators Pointwise

namespace UnilateralMobiusCase4

/-! ### Section 1: Exact Reversed-Cartesian Incidence & 2-Curve Vieta Multiplicity -/

section AnyFieldIncidence

variable {K : Type} [Field K]

/-- Case-4 Möbius normal form `φ_u(x) = (x + u) / (x + 1)`. -/
def phiU (u x : K) : K := (x + u) / (x + 1)

private theorem add_ne_zero_of_neg_notMem {S : Finset K} {a c : K} (hS : -c ∉ S) (ha : a ∈ S) :
    a + c ≠ 0 :=
  fun h0 ↦ hS (eq_neg_of_add_eq_zero_left h0 ▸ ha)

/-- Cleared-denominator reversed-Cartesian curve `C_{s, t}`: `y * (u * x + s) = t * (x + s)`. -/
abbrev OnCurve (u : K) (p q : K × K) : Prop :=
  p.2 * (u * p.1 + q.1) = q.2 * (p.1 + q.1)

/-- **Injectivity of `φ_u` away from `-1`.** -/
theorem phiU_injective_on {u x₁ x₂ : K} (hu1 : u ≠ 1) (hx₁ : x₁ + 1 ≠ 0) (hx₂ : x₂ + 1 ≠ 0)
    (h : phiU u x₁ = phiU u x₂) : x₁ = x₂ := by
  unfold phiU at h
  have hcross : (x₁ + u) * (x₂ + 1) = (x₂ + u) * (x₁ + 1) :=
    (div_eq_div_iff hx₁ hx₂).mp h
  have hfact : (1 - u) * (x₁ - x₂) = 0 := by linear_combination hcross
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left h1u)

/-- **Exact Reversed-Cartesian Incidence Injection (Any Field `K`).**
For arbitrary finite sets `X, B ⊆ Kˣ` and `C ⊆ K \ {0, -1, -u}`, the map
`(x, y, c) ↦ ((x, y), (x * c, y * φ_u(c)))` injects `X × B × C` into the incidence set of
`C_{s, t}` over `(X × B) × ((X * C) × (B * φ_u(C)))`, certifying `I ≥ #X * #B * #C`. -/
theorem case4_reversed_incidence_injective [DecidableEq K] {u : K}
    (X B C : Finset K) (hX0 : 0 ∉ X) (hC1 : (-1 : K) ∉ C) :
    let YC := C.image (phiU u)
    let S := X * C
    let T := B * YC
    let inc := ((X ×ˢ B) ×ˢ (S ×ˢ T)).filter (fun pq ↦ OnCurve u pq.1 pq.2);
    #X * #B * #C ≤ #inc := by
  intro YC S T inc
  let Φ : K × K × K → (K × K) × (K × K) := fun t ↦
    ((t.1, t.2.1), (t.1 * t.2.2, t.2.1 * phiU u t.2.2))
  have hmaps : ∀ t ∈ X ×ˢ (B ×ˢ C), Φ t ∈ inc := by
    rintro ⟨x, y, c⟩ ht
    rcases mem_product.mp ht with ⟨hx, hyc⟩
    rcases mem_product.mp hyc with ⟨hy, hc⟩
    have hc1 : c + 1 ≠ 0 := add_ne_zero_of_neg_notMem hC1 hc
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx, hy⟩,
      mem_product.mpr ⟨mem_mul.mpr ⟨x, hx, c, hc, rfl⟩,
        mem_mul.mpr ⟨y, hy, phiU u c, mem_image_of_mem _ hc, rfl⟩⟩⟩, ?_⟩
    simp only [Φ, OnCurve, phiU]
    field_simp [hc1]
    ring
  have hinj : Set.InjOn Φ (X ×ˢ (B ×ˢ C) : Finset (K × K × K)) := by
    rintro ⟨x₁, y₁, c₁⟩ h₁ ⟨x₂, y₂, c₂⟩ h₂ heq
    have hx₁ : x₁ ≠ 0 := fun hz ↦ hX0 (hz ▸ (mem_product.mp h₁).1)
    have he1 : x₁ = x₂ := congrArg (fun z ↦ z.1.1) heq
    have he2 : y₁ = y₂ := congrArg (fun z ↦ z.1.2) heq
    have he3 : x₁ * c₁ = x₂ * c₂ := congrArg (fun z ↦ z.2.1) heq
    subst he1 he2
    have hec : c₁ = c₂ := mul_left_cancel₀ hx₁ he3
    subst hec
    rfl
  have hle := card_le_card_of_injOn Φ hmaps hinj
  simpa only [card_product, mul_assoc] using hle

/-- **Decisive Two-Point Quadratic & Vieta Multiplicity Lemma (Any Field `K`).**
If two distinct nonzero points `(x₁, y₁) ≠ (x₂, y₂)` lie on `C_{s, t}` (`s, t ≠ 0`, `u ≠ 1`), then:
1. `x₁ ≠ x₂`, `y₁ ≠ y₂`, `x₁ + s ≠ 0`, `u * x₁ + s ≠ 0`;
2. `s` satisfies `(y₁ - y₂) * s² + (y₁ * (u * x₁ + x₂) - y₂ * (u * x₂ + x₁)) * s + u * x₁ * x₂ * (y₁ - y₂) = 0`;
3. Any two distinct incident curves `(s₁, t₁) ≠ (s₂, t₂)` through both points satisfy `s₁ ≠ s₂`
   and the exact Vieta involution identity `s₁ * s₂ = u * x₁ * x₂`;
4. Consequently every pair of distinct points in `Kˣ × Kˣ` lies on at most `2` curves in `S × T`. -/
theorem case4_two_point_quadratic_vieta {u x₁ y₁ x₂ y₂ s t : K}
    (hu1 : u ≠ 1) (hx₁ : x₁ ≠ 0) (hy₁ : y₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hs : s ≠ 0) (ht : t ≠ 0) (hne : (x₁, y₁) ≠ (x₂, y₂))
    (h₁ : OnCurve u (x₁, y₁) (s, t)) (h₂ : OnCurve u (x₂, y₂) (s, t)) :
    x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ x₁ + s ≠ 0 ∧ u * x₁ + s ≠ 0 ∧
    (y₁ - y₂) * s ^ 2 + (y₁ * (u * x₁ + x₂) - y₂ * (u * x₂ + x₁)) * s +
      u * x₁ * x₂ * (y₁ - y₂) = 0 := by
  unfold OnCurve at h₁ h₂
  dsimp only at h₁ h₂
  have hxs₁ : x₁ + s ≠ 0 := by
    intro h0
    have hs_eq : s = -x₁ := eq_neg_of_add_eq_zero_right h0
    have hmul : y₁ * (u - 1) * x₁ = 0 := by linear_combination h₁ - y₁ * h0 + t * h0
    exact mul_ne_zero (mul_ne_zero hy₁ (sub_ne_zero.mpr hu1)) hx₁ hmul
  have huxs₁ : u * x₁ + s ≠ 0 := by
    intro h0
    have hmul : t * (x₁ + s) = 0 := by linear_combination -h₁ + y₁ * h0
    exact mul_ne_zero ht hxs₁ hmul
  have hxne : x₁ ≠ x₂ := by
    intro hx
    subst hx
    have hsub : (y₁ - y₂) * (u * x₁ + s) = 0 := by linear_combination h₁ - h₂
    have hy : y₁ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right huxs₁)
    exact hne (Prod.ext rfl hy)
  have hquad : (y₁ - y₂) * s ^ 2 + (y₁ * (u * x₁ + x₂) - y₂ * (u * x₂ + x₁)) * s +
      u * x₁ * x₂ * (y₁ - y₂) = 0 := by
    have helim : y₁ * (u * x₁ + s) * (x₂ + s) = y₂ * (u * x₂ + s) * (x₁ + s) := by
      calc y₁ * (u * x₁ + s) * (x₂ + s)
          = t * (x₁ + s) * (x₂ + s) := by rw [h₁]
        _ = t * (x₂ + s) * (x₁ + s) := by ring
        _ = y₂ * (u * x₂ + s) * (x₁ + s) := by rw [← h₂]
    linear_combination helim
  have hyne : y₁ ≠ y₂ := by
    intro hy
    subst hy
    have hlin : y₁ * (u - 1) * (x₁ - x₂) * s = 0 := by linear_combination hquad
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy₁ (sub_ne_zero.mpr hu1))
      (sub_ne_zero.mpr hxne)) hs hlin
  exact ⟨hxne, hyne, hxs₁, huxs₁, hquad⟩

/-- **Vieta Product Identity & Curve-Multiplicity-2 Bound for Distinct Incident Curves.** -/
theorem case4_two_curves_vieta_and_card_le_two [DecidableEq K] {u x₁ y₁ x₂ y₂ : K}
    (hu1 : u ≠ 1) (hx₁ : x₁ ≠ 0) (hy₁ : y₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    (∀ s₁ t₁ s₂ t₂ : K, s₁ ≠ 0 → t₁ ≠ 0 → s₂ ≠ 0 → t₂ ≠ 0 → (s₁, t₁) ≠ (s₂, t₂) →
      OnCurve u (x₁, y₁) (s₁, t₁) → OnCurve u (x₂, y₂) (s₁, t₁) →
      OnCurve u (x₁, y₁) (s₂, t₂) → OnCurve u (x₂, y₂) (s₂, t₂) →
      s₁ ≠ s₂ ∧ s₁ * s₂ = u * x₁ * x₂) ∧
    (∀ S T : Finset K, 0 ∉ S → 0 ∉ T →
      #((S ×ˢ T).filter (fun q ↦ OnCurve u (x₁, y₁) q ∧ OnCurve u (x₂, y₂) q)) ≤ 2) := by
  have hvieta : ∀ s₁ t₁ s₂ t₂ : K, s₁ ≠ 0 → t₁ ≠ 0 → s₂ ≠ 0 → t₂ ≠ 0 → (s₁, t₁) ≠ (s₂, t₂) →
      OnCurve u (x₁, y₁) (s₁, t₁) → OnCurve u (x₂, y₂) (s₁, t₁) →
      OnCurve u (x₁, y₁) (s₂, t₂) → OnCurve u (x₂, y₂) (s₂, t₂) →
      s₁ ≠ s₂ ∧ s₁ * s₂ = u * x₁ * x₂ := by
    intro s₁ t₁ s₂ t₂ hs₁ ht₁ hs₂ ht₂ hqne h11 h12 h21 h22
    obtain ⟨-, hyne, hxs₁, -, hq₁⟩ :=
      case4_two_point_quadratic_vieta hu1 hx₁ hy₁ hx₂ hy₂ hs₁ ht₁ hne h11 h12
    obtain ⟨-, -, -, -, hq₂⟩ :=
      case4_two_point_quadratic_vieta hu1 hx₁ hy₁ hx₂ hy₂ hs₂ ht₂ hne h21 h22
    have hsne : s₁ ≠ s₂ := by
      intro hs_eq
      subst hs_eq
      have ht_eq : t₁ = t₂ := by
        unfold OnCurve at h11 h21
        have hsub : (t₁ - t₂) * (x₁ + s₁) = 0 := by linear_combination -h11 + h21
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hxs₁)
      exact hqne (Prod.ext rfl ht_eq)
    have hdiff : (s₁ - s₂) * ((y₁ - y₂) * (s₁ + s₂) +
        (y₁ * (u * x₁ + x₂) - y₂ * (u * x₂ + x₁))) = 0 := by
      linear_combination hq₁ - hq₂
    have hsum : (y₁ - y₂) * (s₁ + s₂) + (y₁ * (u * x₁ + x₂) - y₂ * (u * x₂ + x₁)) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hsne)
    have hprod_eq : (y₁ - y₂) * (s₁ * s₂ - u * x₁ * x₂) = 0 := by
      linear_combination s₁ * hsum - hq₁
    exact ⟨hsne, sub_eq_zero.mp ((mul_eq_zero.mp hprod_eq).resolve_left (sub_ne_zero.mpr hyne))⟩
  refine ⟨hvieta, ?_⟩
  intro S T hS0 hT0
  set F := (S ×ˢ T).filter (fun q ↦ OnCurve u (x₁, y₁) q ∧ OnCurve u (x₂, y₂) q)
  by_contra hgt
  push Not at hgt
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12, h13, h23⟩ :
      ∃ q₁ ∈ F, ∃ q₂ ∈ F, ∃ q₃ ∈ F, q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ := by
    obtain ⟨q₁, hq₁⟩ := card_pos.mp (by omega : 0 < #F)
    have hF1 : 1 < #(F.erase q₁) := by rw [card_erase_of_mem hq₁]; omega
    obtain ⟨q₂, hq₂'⟩ := card_pos.mp (by omega : 0 < #(F.erase q₁))
    have hF2 : 0 < #((F.erase q₁).erase q₂) := by rw [card_erase_of_mem hq₂']; omega
    obtain ⟨q₃, hq₃'⟩ := card_pos.mp hF2
    refine ⟨q₁, hq₁, q₂, (mem_erase.mp hq₂').2, q₃,
      (mem_erase.mp (mem_erase.mp hq₃').2).2,
      (mem_erase.mp hq₂').1.symm, (mem_erase.mp (mem_erase.mp hq₃').2).1.symm,
      (mem_erase.mp hq₃').1.symm⟩
  have hmem (q : K × K) (hq : q ∈ F) :
      q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ OnCurve u (x₁, y₁) q ∧ OnCurve u (x₂, y₂) q := by
    obtain ⟨hp, hon⟩ := mem_filter.mp hq
    obtain ⟨hs, ht⟩ := mem_product.mp hp
    exact ⟨fun hz ↦ hS0 (hz ▸ hs), fun hz ↦ hT0 (hz ▸ ht), hon.1, hon.2⟩
  obtain ⟨hs₁, ht₁, h11, h12'⟩ := hmem q₁ hq₁
  obtain ⟨hs₂, ht₂, h21, h22'⟩ := hmem q₂ hq₂
  obtain ⟨hs₃, ht₃, h31, h32'⟩ := hmem q₃ hq₃
  obtain ⟨-, hp12⟩ := hvieta q₁.1 q₁.2 q₂.1 q₂.2 hs₁ ht₁ hs₂ ht₂ h12 h11 h12' h21 h22'
  obtain ⟨-, hp13⟩ := hvieta q₁.1 q₁.2 q₃.1 q₃.2 hs₁ ht₁ hs₃ ht₃ h13 h11 h12' h31 h32'
  obtain ⟨hs23, -⟩ := hvieta q₂.1 q₂.2 q₃.1 q₃.2 hs₂ ht₂ hs₃ ht₃ h23 h21 h22' h31 h32'
  exact hs23 (mul_left_cancel₀ hs₁ (hp12.trans hp13.symm))

/-- **Abstract Partition-Grid Double-Counting Engine (Any Field `K`).**
Given ANY block index maps `bx : X → Fin m₁` and `by_ : B → Fin m₂` with block capacities
`≤ k₁` and `≤ k₂`, if every curve `q ∈ S × T` occupies at most `B q` distinct grid cells
`(bx x, by_ y)`, then:
`#X * #B * #C ≤ (∑ q ∈ S ×ˢ T, B q) + #X * #B * (k₁ - 1) * (k₂ - 1)`. -/
private theorem grid_double_count [DecidableEq K] {u : K} (hu1 : u ≠ 1)
    {X Yset C : Finset K} (hX0 : 0 ∉ X) (hYset0 : 0 ∉ Yset) (hC0 : 0 ∉ C) (hC1 : (-1 : K) ∉ C)
    (hCu : (-u : K) ∉ C)
    {m₁ m₂ k₁ k₂ : ℕ} (bx : K → Fin m₁) (by_ : K → Fin m₂)
    (hcapX : ∀ i : Fin m₁, #{x ∈ X | bx x = i} ≤ k₁)
    (hcapY : ∀ j : Fin m₂, #{y ∈ Yset | by_ y = j} ≤ k₂)
    (B : K × K → ℕ)
    (hB : ∀ q ∈ (X * C) ×ˢ (Yset * C.image (phiU u)),
      #(((X ×ˢ Yset).filter (fun p ↦ OnCurve u p q)).image (fun p ↦ (bx p.1, by_ p.2))) ≤ B q) :
    #X * #Yset * #C ≤ (∑ q ∈ (X * C) ×ˢ (Yset * C.image (phiU u)), B q) +
      #X * #Yset * (k₁ - 1) * (k₂ - 1) := by
  set YC := C.image (phiU u)
  set S := X * C
  set T := Yset * YC
  have hS0 : 0 ∉ S := by
    intro h0
    obtain ⟨x, hx, c, hc, heq⟩ := mem_mul.mp h0
    rcases mul_eq_zero.mp heq with rfl | rfl
    · exact hX0 hx
    · exact hC0 hc
  have hYC0 : 0 ∉ YC := by
    intro h0
    obtain ⟨c, hc, heq⟩ := mem_image.mp h0
    have hc1 : c + 1 ≠ 0 := add_ne_zero_of_neg_notMem hC1 hc
    unfold phiU at heq
    have hcu : c + u = 0 := (div_eq_zero_iff.mp heq).resolve_right hc1
    exact add_ne_zero_of_neg_notMem hCu hc hcu
  have hT0 : 0 ∉ T := by
    intro h0
    obtain ⟨y, hy, w, hw, heq⟩ := mem_mul.mp h0
    rcases mul_eq_zero.mp heq with rfl | rfl
    · exact hYset0 hy
    · exact hYC0 hw
  -- Key elementary identity: for every `r : ℕ`, `2 * r ≤ 2 * (if 0 < r then 1 else 0) + r * (r - 1)`.
  have hnat_id (r : ℕ) : 2 * r ≤ 2 * (if 0 < r then 1 else 0) + r * (r - 1) := by
    rcases r with _ | _ | r'
    · simp
    · simp
    · simp; nlinarith
  let cell (i : Fin m₁) (j : Fin m₂) : Finset (K × K) :=
    ({x ∈ X | bx x = i}) ×ˢ ({y ∈ Yset | by_ y = j})
  let incCell (q : K × K) (i : Fin m₁) (j : Fin m₂) : Finset (K × K) :=
    (cell i j).filter (fun p ↦ OnCurve u p q)
  -- Express total incidences as sum over curves and cells.
  have hI_eq : #(((X ×ˢ Yset) ×ˢ (S ×ˢ T)).filter (fun pq ↦ OnCurve u pq.1 pq.2)) =
      ∑ q ∈ S ×ˢ T, ∑ i : Fin m₁, ∑ j : Fin m₂, #(incCell q i j) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsplit : ∑ p ∈ X ×ˢ Yset, (if OnCurve u p q then 1 else 0) =
        ∑ i : Fin m₁, ∑ j : Fin m₂,
          ∑ p ∈ cell i j, (if OnCurve u p q then 1 else 0) := by
      have hXpart : X = Finset.univ.biUnion (fun i : Fin m₁ ↦ {x ∈ X | bx x = i}) := by
        ext x; simp
      have hYpart : Yset = Finset.univ.biUnion (fun j : Fin m₂ ↦ {y ∈ Yset | by_ y = j}) := by
        ext y; simp
      rw [Finset.sum_product]
      conv_lhs => rw [hXpart]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hswap : ∑ x ∈ {x ∈ X | bx x = i}, ∑ y ∈ Yset, (if OnCurve u (x, y) q then 1 else 0) =
            ∑ j : Fin m₂, ∑ x ∈ {x ∈ X | bx x = i}, ∑ y ∈ {y ∈ Yset | by_ y = j},
              (if OnCurve u (x, y) q then 1 else 0) := by
          rw [Finset.sum_comm]
          conv_lhs => rw [hYpart]
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
          · intro j₁ _ j₂ _ hne
            exact Finset.disjoint_left.mpr fun y h1 h2 ↦
              hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        rw [hswap]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (Finset.sum_product (s := {x ∈ X | bx x = i}) (t := {y ∈ Yset | by_ y = j})
          (f := fun p ↦ if OnCurve u p q then (1 : ℕ) else 0)).symm
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 ↦
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hsplit]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter]
  -- Bound occupied cells per curve by `B q`.
  have hterm1 : ∀ q ∈ S ×ˢ T,
      ∑ i : Fin m₁, ∑ j : Fin m₂, (if 0 < #(incCell q i j) then 1 else 0) ≤ B q := by
    intro q hq
    have hcount : ∑ i : Fin m₁, ∑ j : Fin m₂, (if 0 < #(incCell q i j) then 1 else 0) =
        #(((X ×ˢ Yset).filter (fun p ↦ OnCurve u p q)).image (fun p ↦ (bx p.1, by_ p.2))) := by
      rw [← Finset.sum_product', ← Finset.card_filter]
      congr 1
      ext ⟨i, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists, incCell, cell,
        Finset.card_pos, Finset.Nonempty, mem_product]
      constructor
      · rintro ⟨x, y, ⟨⟨⟨hx, hbx⟩, ⟨hy, hby⟩⟩, hon⟩⟩
        exact ⟨x, y, ⟨⟨hx, hy⟩, hon⟩, Prod.ext hbx hby⟩
      · rintro ⟨x, y, ⟨⟨hx, hy⟩, hon⟩, heq⟩
        exact ⟨x, y, ⟨⟨⟨hx, congrArg Prod.fst heq⟩, ⟨hy, congrArg Prod.snd heq⟩⟩, hon⟩⟩
    rw [hcount]
    exact hB q hq
  -- Bound ordered distinct pairs per cell by `2 * #Xi * (#Xi - 1) * #Yj * (#Yj - 1)`.
  have hterm2 : ∑ q ∈ S ×ˢ T, ∑ i : Fin m₁, ∑ j : Fin m₂,
      #(incCell q i j) * (#(incCell q i j) - 1) ≤
      2 * (#X * #Yset * (k₁ - 1) * (k₂ - 1)) := by
    have hswap1 : ∑ q ∈ S ×ˢ T, ∑ i : Fin m₁, ∑ j : Fin m₂,
        #(incCell q i j) * (#(incCell q i j) - 1) =
        ∑ i : Fin m₁, ∑ j : Fin m₂, ∑ q ∈ S ×ˢ T,
          #(incCell q i j) * (#(incCell q i j) - 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hswap1]
    have hcell_bound (i : Fin m₁) (j : Fin m₂) :
        ∑ q ∈ S ×ˢ T, #(incCell q i j) * (#(incCell q i j) - 1) ≤
          2 * (#{x ∈ X | bx x = i} * (#{x ∈ X | bx x = i} - 1) *
            (#{y ∈ Yset | by_ y = j} * (#{y ∈ Yset | by_ y = j} - 1))) := by
      set Xi := {x ∈ X | bx x = i}
      set Yj := {y ∈ Yset | by_ y = j}
      let goodPairs : Finset ((K × K) × (K × K)) :=
        ((Xi ×ˢ Yj) ×ˢ (Xi ×ˢ Yj)).filter (fun pp ↦ pp.1.1 ≠ pp.2.1 ∧ pp.1.2 ≠ pp.2.2)
      have hgood_card : #goodPairs = #Xi * (#Xi - 1) * (#Yj * (#Yj - 1)) := by
        let e : ((K × K) × (K × K)) ≃ (K × K) × (K × K) :=
          { toFun := fun pp ↦ ((pp.1.1, pp.2.1), (pp.1.2, pp.2.2))
            invFun := fun qq ↦ ((qq.1.1, qq.2.1), (qq.1.2, qq.2.2))
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
        have hbij : #goodPairs =
            #((Xi.offDiag) ×ˢ (Yj.offDiag)) := by
          refine Finset.card_bij (fun pp _ ↦ e pp) ?_ ?_ ?_
          · intro pp hpp
            obtain ⟨hmem, hxne, hyne⟩ := mem_filter.mp hpp
            obtain ⟨h1, h2⟩ := mem_product.mp hmem
            obtain ⟨hx1, hy1⟩ := mem_product.mp h1
            obtain ⟨hx2, hy2⟩ := mem_product.mp h2
            exact mem_product.mpr ⟨mem_offDiag.mpr ⟨hx1, hx2, hxne⟩,
              mem_offDiag.mpr ⟨hy1, hy2, hyne⟩⟩
          · intro pp₁ _ pp₂ _ heq; exact e.injective heq
          · intro qq hqq
            obtain ⟨hx, hy⟩ := mem_product.mp hqq
            obtain ⟨hx1, hx2, hxne⟩ := mem_offDiag.mp hx
            obtain ⟨hy1, hy2, hyne⟩ := mem_offDiag.mp hy
            refine ⟨e.symm qq, mem_filter.mpr ⟨mem_product.mpr
              ⟨mem_product.mpr ⟨hx1, hy1⟩, mem_product.mpr ⟨hx2, hy2⟩⟩, hxne, hyne⟩,
              e.apply_symm_apply qq⟩
        rw [hbij, card_product, offDiag_card, offDiag_card]
        have hmul (a : ℕ) : a * a - a = a * (a - 1) := by
          rcases a with _ | a <;> simp [Nat.mul_succ]
        rw [hmul, hmul]
      have hrewrite : ∑ q ∈ S ×ˢ T, #(incCell q i j) * (#(incCell q i j) - 1) =
          ∑ pp ∈ goodPairs, #((S ×ˢ T).filter (fun q ↦ OnCurve u pp.1 q ∧ OnCurve u pp.2 q)) := by
        have hstep (q : K × K) (hq : q ∈ S ×ˢ T) :
            #(incCell q i j) * (#(incCell q i j) - 1) =
              #(goodPairs.filter (fun pp ↦ OnCurve u pp.1 q ∧ OnCurve u pp.2 q)) := by
          have hsub : (incCell q i j).offDiag =
              goodPairs.filter (fun pp ↦ OnCurve u pp.1 q ∧ OnCurve u pp.2 q) := by
            ext ⟨p₁, p₂⟩
            simp only [mem_offDiag, mem_filter, incCell, cell, goodPairs, Xi, Yj, mem_product]
            constructor
            · rintro ⟨⟨⟨⟨hx₁m, hbx₁⟩, ⟨hy₁m, hby₁⟩⟩, hon₁⟩, ⟨⟨⟨hx₂m, hbx₂⟩, ⟨hy₂m, hby₂⟩⟩, hon₂⟩, hne⟩
              have hqs : q.1 ≠ 0 := fun hz ↦ hS0 (hz ▸ (mem_product.mp hq).1)
              have hqt : q.2 ≠ 0 := fun hz ↦ hT0 (hz ▸ (mem_product.mp hq).2)
              have hx₁ : p₁.1 ≠ 0 := fun hz ↦ hX0 (hz ▸ hx₁m)
              have hy₁ : p₁.2 ≠ 0 := fun hz ↦ hYset0 (hz ▸ hy₁m)
              have hx₂ : p₂.1 ≠ 0 := fun hz ↦ hX0 (hz ▸ hx₂m)
              have hy₂ : p₂.2 ≠ 0 := fun hz ↦ hYset0 (hz ▸ hy₂m)
              obtain ⟨hxne, hyne, -⟩ :=
                case4_two_point_quadratic_vieta hu1 hx₁ hy₁ hx₂ hy₂ hqs hqt hne hon₁ hon₂
              exact ⟨⟨⟨⟨⟨hx₁m, hbx₁⟩, ⟨hy₁m, hby₁⟩⟩, ⟨⟨hx₂m, hbx₂⟩, ⟨hy₂m, hby₂⟩⟩⟩, hxne, hyne⟩, hon₁, hon₂⟩
            · rintro ⟨⟨⟨hp₁, hp₂⟩, hxne, -⟩, hon₁, hon₂⟩
              exact ⟨⟨hp₁, hon₁⟩, ⟨hp₂, hon₂⟩, fun heq ↦ hxne (congrArg Prod.fst heq)⟩
          rw [← hsub, offDiag_card]
          rcases #(incCell q i j) with _ | a <;> simp [Nat.mul_succ]
        rw [Finset.sum_congr rfl hstep]
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hrewrite, ← hgood_card]
      calc ∑ pp ∈ goodPairs, #((S ×ˢ T).filter (fun q ↦ OnCurve u pp.1 q ∧ OnCurve u pp.2 q))
          ≤ ∑ _pp ∈ goodPairs, 2 := by
            refine Finset.sum_le_sum fun pp hpp ↦ ?_
            obtain ⟨hmem, hxne, -⟩ := mem_filter.mp hpp
            obtain ⟨h1, h2⟩ := mem_product.mp hmem
            have hx₁ : pp.1.1 ≠ 0 := fun hz ↦ hX0 (hz ▸ (mem_filter.mp (mem_product.mp h1).1).1)
            have hy₁ : pp.1.2 ≠ 0 := fun hz ↦ hYset0 (hz ▸ (mem_filter.mp (mem_product.mp h1).2).1)
            have hx₂ : pp.2.1 ≠ 0 := fun hz ↦ hX0 (hz ▸ (mem_filter.mp (mem_product.mp h2).1).1)
            have hy₂ : pp.2.2 ≠ 0 := fun hz ↦ hYset0 (hz ▸ (mem_filter.mp (mem_product.mp h2).2).1)
            have hne : pp.1 ≠ pp.2 := fun heq ↦ hxne (congrArg Prod.fst heq)
            exact (case4_two_curves_vieta_and_card_le_two hu1 hx₁ hy₁ hx₂ hy₂ hne).2 S T hS0 hT0
        _ = 2 * #goodPairs := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsumX : ∑ i : Fin m₁, #{x ∈ X | bx x = i} * (#{x ∈ X | bx x = i} - 1) ≤
        #X * (k₁ - 1) := by
      have hcardX : ∑ i : Fin m₁, #{x ∈ X | bx x = i} = #X := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp
        · intro i₁ _ i₂ _ hne
          exact Finset.disjoint_left.mpr fun x h1 h2 ↦
            hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      calc ∑ i : Fin m₁, #{x ∈ X | bx x = i} * (#{x ∈ X | bx x = i} - 1)
          ≤ ∑ i : Fin m₁, #{x ∈ X | bx x = i} * (k₁ - 1) :=
            Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hcapX i) 1)
        _ = (∑ i : Fin m₁, #{x ∈ X | bx x = i}) * (k₁ - 1) := (Finset.sum_mul ..).symm
        _ = #X * (k₁ - 1) := by rw [hcardX]
    have hsumY : ∑ j : Fin m₂, #{y ∈ Yset | by_ y = j} * (#{y ∈ Yset | by_ y = j} - 1) ≤
        #Yset * (k₂ - 1) := by
      have hcardY : ∑ j : Fin m₂, #{y ∈ Yset | by_ y = j} = #Yset := by
        rw [← Finset.card_biUnion]
        · congr 1; ext y; simp
        · intro j₁ _ j₂ _ hne
          exact Finset.disjoint_left.mpr fun y h1 h2 ↦
            hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      calc ∑ j : Fin m₂, #{y ∈ Yset | by_ y = j} * (#{y ∈ Yset | by_ y = j} - 1)
          ≤ ∑ j : Fin m₂, #{y ∈ Yset | by_ y = j} * (k₂ - 1) :=
            Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hcapY j) 1)
        _ = (∑ j : Fin m₂, #{y ∈ Yset | by_ y = j}) * (k₂ - 1) := (Finset.sum_mul ..).symm
        _ = #Yset * (k₂ - 1) := by rw [hcardY]
    calc ∑ i : Fin m₁, ∑ j : Fin m₂, ∑ q ∈ S ×ˢ T, #(incCell q i j) * (#(incCell q i j) - 1)
        ≤ ∑ i : Fin m₁, ∑ j : Fin m₂,
            2 * (#{x ∈ X | bx x = i} * (#{x ∈ X | bx x = i} - 1) *
              (#{y ∈ Yset | by_ y = j} * (#{y ∈ Yset | by_ y = j} - 1))) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell_bound i j
      _ = 2 * ((∑ i : Fin m₁, #{x ∈ X | bx x = i} * (#{x ∈ X | bx x = i} - 1)) *
            (∑ j : Fin m₂, #{y ∈ Yset | by_ y = j} * (#{y ∈ Yset | by_ y = j} - 1))) := by
          simp only [← Finset.mul_sum, Finset.sum_mul]
      _ ≤ 2 * (#X * (k₁ - 1) * (#Yset * (k₂ - 1))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hsumX hsumY)
      _ = 2 * (#X * #Yset * (k₁ - 1) * (k₂ - 1)) := by ring
  -- Combine `2 * I` lower and upper bounds and divide by 2.
  have hI_lo := case4_reversed_incidence_injective (u := u) X Yset C hX0 hC1
  have h2 : 2 * (#X * #Yset * #C) ≤
      2 * (∑ q ∈ S ×ˢ T, B q) + 2 * (#X * #Yset * (k₁ - 1) * (k₂ - 1)) := by
    calc 2 * (#X * #Yset * #C)
        ≤ 2 * #(((X ×ˢ Yset) ×ˢ (S ×ˢ T)).filter (fun pq ↦ OnCurve u pq.1 pq.2)) :=
          Nat.mul_le_mul_left 2 hI_lo
      _ = ∑ q ∈ S ×ˢ T, ∑ i : Fin m₁, ∑ j : Fin m₂, 2 * #(incCell q i j) := by
          rw [hI_eq]; simp only [Finset.mul_sum]
      _ ≤ ∑ q ∈ S ×ˢ T, ∑ i : Fin m₁, ∑ j : Fin m₂,
            (2 * (if 0 < #(incCell q i j) then 1 else 0) +
              #(incCell q i j) * (#(incCell q i j) - 1)) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum fun _ _ ↦ hnat_id _
      _ = (∑ q ∈ S ×ˢ T, 2 * ∑ i : Fin m₁, ∑ j : Fin m₂,
            (if 0 < #(incCell q i j) then 1 else 0)) +
          ∑ q ∈ S ×ˢ T, ∑ i : Fin m₁, ∑ j : Fin m₂,
            #(incCell q i j) * (#(incCell q i j) - 1) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (∑ q ∈ S ×ˢ T, 2 * B q) + 2 * (#X * #Yset * (k₁ - 1) * (k₂ - 1)) :=
          Nat.add_le_add (Finset.sum_le_sum fun q hq ↦ Nat.mul_le_mul_left 2 (hterm1 q hq)) hterm2
      _ = 2 * (∑ q ∈ S ×ˢ T, B q) + 2 * (#X * #Yset * (k₁ - 1) * (k₂ - 1)) := by
          rw [← Finset.mul_sum]
  omega

/-- **Zero-Calculus Branch Monotonicity in Any Linearly Ordered Field `K`.**
On each side of the pole `-s / u`, the Case-4 curve `y = t * (x + s) / (u * x + s)` obeys the
exact difference identity `y₂ - y₁ = t * s * (1 - u) * (x₂ - x₁) / ((u * x₁ + s) * (u * x₂ + s))`,
hence is strictly monotone on each branch `{u * x + s > 0}` and `{u * x + s < 0}`. -/
theorem case4_ordered_branch_monotone {u s t x₁ y₁ x₂ y₂ : K}
    (h₁ : OnCurve u (x₁, y₁) (s, t)) (h₂ : OnCurve u (x₂, y₂) (s, t))
    (hd₁ : u * x₁ + s ≠ 0) (hd₂ : u * x₂ + s ≠ 0) :
    y₂ - y₁ = t * s * (1 - u) * (x₂ - x₁) / ((u * x₁ + s) * (u * x₂ + s)) := by
  unfold OnCurve at h₁ h₂
  dsimp only at h₁ h₂
  have hy₁ : y₁ = t * (x₁ + s) / (u * x₁ + s) := (eq_div_iff hd₁).mpr h₁
  have hy₂ : y₂ = t * (x₂ + s) / (u * x₂ + s) := (eq_div_iff hd₂).mpr h₂
  rw [hy₁, hy₂, div_sub_div _ _ hd₂ hd₁]
  congr 1 <;> ring

end AnyFieldIncidence

/-! ### Section 2: Pillar 1 — Linearly-Ordered-Field Unilateral Expansion (`5/4` & `h`-fold `3/2 - 2⁻ʰ`) -/

section OrderedFieldPillar

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Helper: a monotone (nondecreasing or nonincreasing) subset of `Fin m₁ × Fin m₂` has cardinality
at most `m₁ + m₂ - 1`. -/
private theorem card_monotone_grid_le {m₁ m₂ : ℕ} (S : Finset (Fin m₁ × Fin m₂))
    (hmono : (∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → a.2 ≤ b.2) ∨
      (∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → b.2 ≤ a.2)) :
    #S ≤ m₁ + m₂ - 1 := by
  by_cases hempty : S = ∅
  · simp [hempty]
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨⟨a₀, b₀⟩, -⟩ := hne
  have hm₁ : 0 < m₁ := Fin.pos a₀
  have hm₂ : 0 < m₂ := Fin.pos b₀
  rcases hmono with hinc | hdec
  · -- Map `(i, j) ↦ i.val + j.val ∈ [0, m₁ + m₂ - 2]`, injective on `S`!
    have hinj : Set.InjOn (fun p : Fin m₁ × Fin m₂ ↦ p.1.val + p.2.val) S := by
      intro p hp q hq heq
      dsimp only at heq
      rcases lt_trichotomy p.1 q.1 with hlt | hfeq | hgt
      · have hle := hinc p hp q hq hlt
        have : p.1.val < q.1.val := hlt
        have : p.2.val ≤ q.2.val := hle
        omega
      · have : p.2.val = q.2.val := by
          have hv : p.1.val = q.1.val := congrArg Fin.val hfeq
          omega
        exact Prod.ext hfeq (Fin.ext this)
      · have hle := hinc q hq p hp hgt
        have : q.1.val < p.1.val := hgt
        have : q.2.val ≤ p.2.val := hle
        omega
    have hmaps : ∀ p ∈ S, p.1.val + p.2.val ∈ Finset.range (m₁ + m₂ - 1) := by
      intro p _
      exact Finset.mem_range.mpr (by have := p.1.isLt; have := p.2.isLt; omega)
    calc #S ≤ #(Finset.range (m₁ + m₂ - 1)) := card_le_card_of_injOn _ hmaps hinj
      _ = m₁ + m₂ - 1 := card_range _
  · -- Map `(i, j) ↦ i.val + (m₂ - 1 - j.val) ∈ [0, m₁ + m₂ - 2]`, injective on `S`!
    have hinj : Set.InjOn (fun p : Fin m₁ × Fin m₂ ↦ p.1.val + (m₂ - 1 - p.2.val)) S := by
      intro p hp q hq heq
      dsimp only at heq
      have hp2 := p.2.isLt
      have hq2 := q.2.isLt
      rcases lt_trichotomy p.1 q.1 with hlt | hfeq | hgt
      · have hle : q.2.val ≤ p.2.val := hdec p hp q hq hlt
        have : p.1.val < q.1.val := hlt
        omega
      · have hv : p.1.val = q.1.val := congrArg Fin.val hfeq
        have : p.2.val = q.2.val := by omega
        exact Prod.ext hfeq (Fin.ext this)
      · have hle : p.2.val ≤ q.2.val := hdec q hq p hp hgt
        have : q.1.val < p.1.val := hgt
        omega
    have hmaps : ∀ p ∈ S, p.1.val + (m₂ - 1 - p.2.val) ∈ Finset.range (m₁ + m₂ - 1) := by
      intro p _
      exact Finset.mem_range.mpr (by have := p.1.isLt; have := p.2.isLt; omega)
    calc #S ≤ #(Finset.range (m₁ + m₂ - 1)) := card_le_card_of_injOn _ hmaps hinj
      _ = m₁ + m₂ - 1 := card_range _

omit [Field K] [IsStrictOrderedRing K] in
/-- Helper: partition a finite subset of a linearly ordered type into `m = (#A + k - 1) / k`
order-preserving blocks of size at most `k`. -/
private theorem exists_ordered_blocks (A : Finset K) (hA : A.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    let m := (#A + k - 1) / k
    ∃ b : K → Fin m,
      (∀ x ∈ A, ∀ y ∈ A, x ≤ y → b x ≤ b y) ∧
      (∀ i : Fin m, #{x ∈ A | b x = i} ≤ k) := by
  intro m
  have hpos : 0 < #A := hA.card_pos
  have hm_pos : 0 < m := by
    dsimp only [m]
    exact Nat.div_pos (by omega) hk
  let e : Fin #A ≃o A := A.orderIsoOfFin rfl
  let rank (x : K) : ℕ := if hx : x ∈ A then (e.symm ⟨x, hx⟩).val else 0
  have hrank_lt (x : K) (hx : x ∈ A) : rank x / k < m := by
    simp only [rank, dite_eq_left hx, m]
    have hlt : (e.symm ⟨x, hx⟩).val < #A := (e.symm ⟨x, hx⟩).isLt
    have hle : (e.symm ⟨x, hx⟩).val / k ≤ (#A - 1) / k := Nat.div_le_div_right (by omega)
    have hstep : (#A + k - 1) / k = (#A - 1) / k + 1 := by
      rw [show #A + k - 1 = (#A - 1) + k by omega, Nat.add_div_right _ hk]
    omega
  let b (x : K) : Fin m :=
    if hx : x ∈ A then ⟨rank x / k, hrank_lt x hx⟩ else ⟨0, hm_pos⟩
  refine ⟨b, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [b, dite_eq_left hx, dite_eq_left hy]
    change rank x / k ≤ rank y / k
    apply Nat.div_le_div_right
    simp only [rank, dite_eq_left hx, dite_eq_left hy]
    exact e.symm.monotone hxy
  · intro i
    have hmaps : ∀ x ∈ ({x ∈ A | b x = i}), rank x ∈ Finset.Ico (i.val * k) (i.val * k + k) := by
      intro x hx
      obtain ⟨hxA, hbx⟩ := mem_filter.mp hx
      have hdiv : rank x / k = i.val := by
        have := congrArg Fin.val hbx
        simpa [b, dite_eq_left hxA] using this
      rw [mem_Ico]
      have hdm := Nat.div_add_mod (rank x) k
      have hml := Nat.mod_lt (rank x) hk
      rw [hdiv] at hdm
      rw [mul_comm] at hdm
      omega
    have hinj : Set.InjOn rank ({x ∈ A | b x = i} : Finset K) := by
      intro x₁ h₁ x₂ h₂ heq
      have hx₁ : x₁ ∈ A := (mem_filter.mp h₁).1
      have hx₂ : x₂ ∈ A := (mem_filter.mp h₂).1
      simp only [rank, dite_eq_left hx₁, dite_eq_left hx₂] at heq
      have hfeq : e.symm ⟨x₁, hx₁⟩ = e.symm ⟨x₂, hx₂⟩ := Fin.ext heq
      have hsub := e.symm.injective hfeq
      exact congrArg Subtype.val hsub
    calc #{x ∈ A | b x = i}
        ≤ #(Finset.Ico (i.val * k) (i.val * k + k)) := card_le_card_of_injOn rank hmaps hinj
      _ = k := by rw [Nat.card_Ico]; omega

/-- **Exact 3-Set Ordered-Field Grid Inequality (Any Linearly Ordered Field `K`).**
For arbitrary finite `X, B ⊆ Kˣ`, `C ⊆ K \ {0, -1, -u}`, and block sizes `k₁, k₂ ≥ 1`:
`#X * #B * #C ≤ 2 * #(X * C) * #(B * φ_u(C)) * (m₁ + m₂ - 1) + #X * #B * (k₁ - 1) * (k₂ - 1)`. -/
theorem case4_ordered_three_set_grid {u : K} (hu1 : u ≠ 1)
    (X B C : Finset K) (hX0 : 0 ∉ X) (hB0 : 0 ∉ B) (hC0 : 0 ∉ C) (hC1 : (-1 : K) ∉ C)
    (hCu : (-u : K) ∉ C) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    let m₁ := (#X + k₁ - 1) / k₁
    let m₂ := (#B + k₂ - 1) / k₂;
    #X * #B * #C ≤
      2 * #(X * C) * #(B * C.image (phiU u)) * (m₁ + m₂ - 1) +
      #X * #B * (k₁ - 1) * (k₂ - 1) := by
  intro m₁ m₂
  by_cases hX : X = ∅
  · simp [hX]
  by_cases hB : B = ∅
  · simp [hB]
  obtain ⟨bx, hbx_mono, hcapX⟩ := exists_ordered_blocks X (nonempty_iff_ne_empty.mpr hX) hk₁
  obtain ⟨by_, hby_mono, hcapY⟩ := exists_ordered_blocks B (nonempty_iff_ne_empty.mpr hB) hk₂
  set YC := C.image (phiU u)
  set S := X * C
  set T := B * YC
  have hS0 : 0 ∉ S := by
    intro h0; obtain ⟨x, hx, c, hc, heq⟩ := mem_mul.mp h0
    rcases mul_eq_zero.mp heq with rfl | rfl
    · exact hX0 hx
    · exact hC0 hc
  have hYC0 : 0 ∉ YC := by
    intro h0; obtain ⟨c, hc, heq⟩ := mem_image.mp h0
    have hc1 : c + 1 ≠ 0 := add_ne_zero_of_neg_notMem hC1 hc
    exact add_ne_zero_of_neg_notMem hCu hc ((div_eq_zero_iff.mp heq).resolve_right hc1)
  have hT0 : 0 ∉ T := by
    intro h0; obtain ⟨y, hy, w, hw, heq⟩ := mem_mul.mp h0
    rcases mul_eq_zero.mp heq with rfl | rfl
    · exact hB0 hy
    · exact hYC0 hw
  have hcurve_cells (q : K × K) (hq : q ∈ S ×ˢ T) :
      #(((X ×ˢ B).filter (fun p ↦ OnCurve u p q)).image (fun p ↦ (bx p.1, by_ p.2))) ≤
        2 * (m₁ + m₂ - 1) := by
    set Pq := (X ×ˢ B).filter (fun p ↦ OnCurve u p q)
    set Ppos := Pq.filter (fun p ↦ 0 < u * p.1 + q.1)
    set Pneg := Pq.filter (fun p ↦ u * p.1 + q.1 < 0)
    have hqs : q.1 ≠ 0 := fun hz ↦ hS0 (hz ▸ (mem_product.mp hq).1)
    have hqt : q.2 ≠ 0 := fun hz ↦ hT0 (hz ▸ (mem_product.mp hq).2)
    have hcover : Pq ⊆ Ppos ∪ Pneg := by
      intro p hp
      obtain ⟨hxy, hon⟩ := mem_filter.mp hp
      have hx0 : p.1 ≠ 0 := fun hz ↦ hX0 (hz ▸ (mem_product.mp hxy).1)
      have hy0 : p.2 ≠ 0 := fun hz ↦ hB0 (hz ▸ (mem_product.mp hxy).2)
      have hux : u * p.1 + q.1 ≠ 0 := by
        intro h0
        have hxs : p.1 + q.1 = 0 := by
          have : q.2 * (p.1 + q.1) = 0 := by linear_combination -hon + p.2 * h0
          exact (mul_eq_zero.mp this).resolve_left hqt
        have : (u - 1) * p.1 = 0 := by linear_combination h0 - hxs
        exact mul_ne_zero (sub_ne_zero.mpr hu1) hx0 this
      rcases lt_or_gt_of_ne hux with hlt | hgt
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, hlt⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, hgt⟩)
    have hbranch (Psub : Finset (K × K)) (hsub : Psub ⊆ Pq)
        (hsame : ∀ p₁ ∈ Psub, ∀ p₂ ∈ Psub, 0 < (u * p₁.1 + q.1) * (u * p₂.1 + q.1)) :
        #(Psub.image (fun p ↦ (bx p.1, by_ p.2))) ≤ m₁ + m₂ - 1 := by
      apply card_monotone_grid_le
      have hsign : 0 < q.2 * q.1 * (1 - u) ∨ q.2 * q.1 * (1 - u) < 0 :=
        lt_or_gt_of_ne (mul_ne_zero (mul_ne_zero hqt hqs) (sub_ne_zero.mpr hu1.symm)).symm
      rcases hsign with hpos | hneg
      · left
        intro a ha b hb hlt
        obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp ha
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hb
        have hp₁q := mem_filter.mp (hsub hp₁)
        have hp₂q := mem_filter.mp (hsub hp₂)
        have hx₁_lt : p₁.1 < p₂.1 := by
          by_contra hle; push Not at hle
          exact hlt.not_ge (hbx_mono p₂.1 (mem_product.mp hp₂q.1).1 p₁.1 (mem_product.mp hp₁q.1).1 hle)
        have hprod := hsame p₁ hp₁ p₂ hp₂
        have hd₁ : u * p₁.1 + q.1 ≠ 0 := left_ne_zero_of_mul hprod.ne'
        have hd₂ : u * p₂.1 + q.1 ≠ 0 := right_ne_zero_of_mul hprod.ne'
        have hdiff := case4_ordered_branch_monotone hp₁q.2 hp₂q.2 hd₁ hd₂
        have hy_lt : p₁.2 < p₂.2 := sub_pos.mp (by rw [hdiff]; exact div_pos (mul_pos hpos (sub_pos.mpr hx₁_lt)) hprod)
        exact hby_mono p₁.2 (mem_product.mp hp₁q.1).2 p₂.2 (mem_product.mp hp₂q.1).2 hy_lt.le
      · right
        intro a ha b hb hlt
        obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp ha
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hb
        have hp₁q := mem_filter.mp (hsub hp₁)
        have hp₂q := mem_filter.mp (hsub hp₂)
        have hx₁_lt : p₁.1 < p₂.1 := by
          by_contra hle; push Not at hle
          exact hlt.not_ge (hbx_mono p₂.1 (mem_product.mp hp₂q.1).1 p₁.1 (mem_product.mp hp₁q.1).1 hle)
        have hprod := hsame p₁ hp₁ p₂ hp₂
        have hd₁ : u * p₁.1 + q.1 ≠ 0 := left_ne_zero_of_mul hprod.ne'
        have hd₂ : u * p₂.1 + q.1 ≠ 0 := right_ne_zero_of_mul hprod.ne'
        have hdiff := case4_ordered_branch_monotone hp₁q.2 hp₂q.2 hd₁ hd₂
        have hy_gt : p₂.2 < p₁.2 := sub_neg.mp (by rw [hdiff]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (sub_pos.mpr hx₁_lt)) hprod)
        exact hby_mono p₂.2 (mem_product.mp hp₂q.1).2 p₁.2 (mem_product.mp hp₁q.1).2 hy_gt.le
    calc #(Pq.image (fun p ↦ (bx p.1, by_ p.2)))
        ≤ #((Ppos ∪ Pneg).image (fun p ↦ (bx p.1, by_ p.2))) :=
          card_le_card (Finset.image_subset_image hcover)
      _ = #(Ppos.image (fun p ↦ (bx p.1, by_ p.2)) ∪ Pneg.image (fun p ↦ (bx p.1, by_ p.2))) := by
          rw [image_union]
      _ ≤ #(Ppos.image (fun p ↦ (bx p.1, by_ p.2))) + #(Pneg.image (fun p ↦ (bx p.1, by_ p.2))) :=
          card_union_le _ _
      _ ≤ (m₁ + m₂ - 1) + (m₁ + m₂ - 1) :=
          Nat.add_le_add
            (hbranch Ppos (filter_subset _ _) fun p₁ h1 p₂ h2 ↦
              mul_pos (mem_filter.mp h1).2 (mem_filter.mp h2).2)
            (hbranch Pneg (filter_subset _ _) fun p₁ h1 p₂ h2 ↦
              mul_pos_of_neg_of_neg (mem_filter.mp h1).2 (mem_filter.mp h2).2)
      _ = 2 * (m₁ + m₂ - 1) := by omega
  have hmain := grid_double_count hu1 hX0 hB0 hC0 hC1 hCu bx by_ hcapX hcapY
    (fun _ ↦ 2 * (m₁ + m₂ - 1)) hcurve_cells
  rw [Finset.sum_const, smul_eq_mul, card_product] at hmain
  calc #X * #B * #C
      ≤ #S * #T * (2 * (m₁ + m₂ - 1)) + #X * #B * (k₁ - 1) * (k₂ - 1) := hmain
    _ = 2 * #S * #T * (m₁ + m₂ - 1) + #X * #B * (k₁ - 1) * (k₂ - 1) := by ring

/-- **Pillar 1A — Uniform-in-`u` Unilateral `5/4` Expansion in Every Linearly Ordered Field.**
For ANY linearly ordered field `K`, ANY `u ∈ K \ {0, 1}`, and ANY finite set `A ⊆ K` whose
trimmed subset `A' = ((A.erase 0).erase (-1)).erase (-u)` has `n = #A' ≥ 1` and `Y' = φ_u(A')`:
- `n³ / (8 * (√(2 * n) + 1)) ≤ #(A' * A') * #(Y' * Y')`;
- `(1 / 24 : ℝ) * n ^ (5 / 2 : ℝ) ≤ #(A' * A') * #(Y' * Y')`;
- `(1 / 5 : ℝ) * n ^ (5 / 4 : ℝ) ≤ max #(A' * A') #(Y' * Y')`. -/
theorem case4_ordered_unilateral_five_fourths {u : K} (hu1 : u ≠ 1) (A : Finset K)
    (hn : 1 ≤ #(((A.erase 0).erase (-1)).erase (-u))) :
    let A' := ((A.erase 0).erase (-1)).erase (-u)
    let Y' := A'.image (phiU u)
    let n : ℝ := #A'
    n ^ 3 / (8 * (Real.sqrt (2 * n) + 1)) ≤ (#(A' * A') : ℝ) * #(Y' * Y') ∧
    (1 / 24 : ℝ) * n ^ (5 / 2 : ℝ) ≤ (#(A' * A') : ℝ) * #(Y' * Y') ∧
    (1 / 5 : ℝ) * n ^ (5 / 4 : ℝ) ≤ max (#(A' * A') : ℝ) #(Y' * Y') := by
  intro A' Y' n
  have hA0 : 0 ∉ A' := fun h ↦ (notMem_erase 0 A)
    (erase_subset (-1) _ (erase_subset (-u) _ h))
  have hA1 : (-1 : K) ∉ A' := fun h ↦ (notMem_erase (-1) (A.erase 0)) (erase_subset (-u) _ h)
  have hAu : (-u : K) ∉ A' := notMem_erase (-u) _
  have hY0 : 0 ∉ Y' := by
    intro h0; obtain ⟨a, ha, heq⟩ := mem_image.mp h0
    have ha1 : a + 1 ≠ 0 := add_ne_zero_of_neg_notMem hA1 ha
    exact add_ne_zero_of_neg_notMem hAu ha ((div_eq_zero_iff.mp heq).resolve_right ha1)
  have hYcard : #Y' = #A' := by
    refine card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq ↦ phiU_injective_on hu1 ?_ ?_ heq
    · exact add_ne_zero_of_neg_notMem hA1 ha₁
    · exact add_ne_zero_of_neg_notMem hA1 ha₂
  have hn' : 1 ≤ #A' := hn
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; exact_mod_cast (show 0 < #A' by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn'
  set s : ℝ := Real.sqrt (n / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set k : ℕ := ⌊s⌋₊ + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ s := by
    simp only [k, Nat.add_sub_cancel]
    exact Nat.floor_le hs_pos.le
  have hk_gt : s < (k : ℝ) := by simpa [k] using Nat.lt_floor_add_one s
  have hgrid := case4_ordered_three_set_grid hu1 A' Y' A' hA0 hY0 hA0 hA1 hAu hk1 hk1
  rw [hYcard] at hgrid
  set m : ℕ := (#A' + k - 1) / k
  have hm_le : (m : ℝ) ≤ n / (k : ℝ) + 1 := by
    have hnat : m * k ≤ #A' + k - 1 := Nat.div_mul_le_self (#A' + k - 1) k
    have hreal : (m : ℝ) * (k : ℝ) ≤ n + (k : ℝ) := by
      have : m * k ≤ #A' + k := hnat.trans (Nat.sub_le _ _)
      dsimp only [n]
      exact_mod_cast this
    have hk_rpos : (0 : ℝ) < k := by positivity
    rw [div_add_one hk_rpos.ne', le_div_iff₀ hk_rpos]
    exact hreal
  have hm_lt : (m : ℝ) ≤ Real.sqrt (2 * n) + 1 := by
    have hdiv : n / (k : ℝ) ≤ n / s := div_le_div_of_nonneg_left hn_pos.le hs_pos hk_gt.le
    have hns : n / s = Real.sqrt (2 * n) := by
      rw [div_eq_iff hs_pos.ne']
      have hsq : (Real.sqrt (2 * n) * s) ^ 2 = n ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      have hnn : 0 ≤ Real.sqrt (2 * n) * s := by positivity
      nlinarith [sq_nonneg (Real.sqrt (2 * n) * s - n)]
    linarith
  have hgrid_r : n ^ 3 ≤ 2 * (#(A' * A') : ℝ) * #(Y' * Y') * (2 * (m : ℝ)) +
      n ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2 := by
    have hcast : ((#A' * #A' * #A' : ℕ) : ℝ) ≤
        ((2 * #(A' * A') * #(Y' * Y') * (m + m - 1) +
          #A' * #A' * (k - 1) * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hgrid
    have hm2 : ((m + m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have : m + m - 1 ≤ 2 * m := by omega
      exact_mod_cast this
    push_cast at hcast
    have hA_nn : (0 : ℝ) ≤ (#(A' * A') : ℝ) := Nat.cast_nonneg _
    have hY_nn : (0 : ℝ) ≤ (#(Y' * Y') : ℝ) := Nat.cast_nonneg _
    have hstep1 : 2 * (#(A' * A') : ℝ) * (#(Y' * Y') : ℝ) * ((m + m - 1 : ℕ) : ℝ) ≤
        2 * (#(A' * A') : ℝ) * (#(Y' * Y') : ℝ) * (2 * (m : ℝ)) := by gcongr
    have hn3 : (#A' : ℝ) * (#A' : ℝ) * (#A' : ℝ) = n ^ 3 := by dsimp only [n]; ring
    have hn2 : (#A' : ℝ) * (#A' : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) =
        n ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2 := by dsimp only [n]; ring
    rw [hn3, hn2] at hcast
    linarith only [hcast, hstep1]
  have hk_sq : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ n / 2 := by
    have hk_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((k - 1 : ℕ) : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith only [hk_sub, hk_nn, hs_pos]
      _ = n / 2 := Real.sq_sqrt (by positivity)
  have hhalf : n ^ 3 / 2 ≤ 4 * (#(A' * A') : ℝ) * #(Y' * Y') * (Real.sqrt (2 * n) + 1) := by
    have h1 : n ^ 3 / 2 ≤ 4 * (#(A' * A') : ℝ) * #(Y' * Y') * (m : ℝ) := by
      nlinarith [hgrid_r, hk_sq, sq_nonneg n]
    have h2 : 4 * (#(A' * A') : ℝ) * #(Y' * Y') * (m : ℝ) ≤
        4 * (#(A' * A') : ℝ) * #(Y' * Y') * (Real.sqrt (2 * n) + 1) := by
      gcongr
    exact h1.trans h2
  have hpart1 : n ^ 3 / (8 * (Real.sqrt (2 * n) + 1)) ≤ (#(A' * A') : ℝ) * #(Y' * Y') := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsqrt_le : Real.sqrt (2 * n) + 1 ≤ 3 * Real.sqrt n := by
    have h1 : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_ge1
    have h2 : Real.sqrt (2 * n) ≤ 2 * Real.sqrt n := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
      nlinarith [Real.sqrt_nonneg n]
    linarith
  have hpart2 : (1 / 24 : ℝ) * n ^ (5 / 2 : ℝ) ≤ (#(A' * A') : ℝ) * #(Y' * Y') := by
    have hpow : n ^ (5 / 2 : ℝ) = n ^ 3 / Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast n 3, ← Real.rpow_sub hn_pos]
      norm_num
    rw [hpow]
    calc (1 / 24 : ℝ) * (n ^ 3 / Real.sqrt n)
        = n ^ 3 / (8 * (3 * Real.sqrt n)) := by ring
      _ ≤ n ^ 3 / (8 * (Real.sqrt (2 * n) + 1)) := by
          gcongr
      _ ≤ (#(A' * A') : ℝ) * #(Y' * Y') := hpart1
  have hpart3 : (1 / 5 : ℝ) * n ^ (5 / 4 : ℝ) ≤ max (#(A' * A') : ℝ) #(Y' * Y') := by
    set M := max (#(A' * A') : ℝ) #(Y' * Y')
    have hM_nn : 0 ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
    have hM2 : (1 / 25 : ℝ) * n ^ (5 / 2 : ℝ) ≤ M ^ 2 := by
      calc (1 / 25 : ℝ) * n ^ (5 / 2 : ℝ)
          ≤ (1 / 24 : ℝ) * n ^ (5 / 2 : ℝ) := by nlinarith [Real.rpow_nonneg hn_pos.le (5 / 2 : ℝ)]
        _ ≤ (#(A' * A') : ℝ) * #(Y' * Y') := hpart2
        _ ≤ M * M := mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _) hM_nn
        _ = M ^ 2 := (sq M).symm
    have hlhs_sq : ((1 / 5 : ℝ) * n ^ (5 / 4 : ℝ)) ^ 2 = (1 / 25 : ℝ) * n ^ (5 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (n ^ (5 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    nlinarith [sq_nonneg (M - (1 / 5 : ℝ) * n ^ (5 / 4 : ℝ)), hM_nn,
      Real.rpow_nonneg hn_pos.le (5 / 4 : ℝ)]
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Helper: multiplying a nonempty finset in a field by a single nonzero element preserves size. -/
private theorem card_le_card_mul_of_nonempty {F : Type} [Field F] [DecidableEq F]
    {S T : Finset F} (hT : T.Nonempty) (hT0 : 0 ∉ T) : #S ≤ #(S * T) := by
  obtain ⟨t, ht⟩ := hT
  have ht0 : t ≠ 0 := fun hz ↦ hT0 (hz ▸ ht)
  calc #S = #(S.image (· * t)) := (card_image_of_injective _ (mul_left_injective₀ ht0)).symm
    _ ≤ #(S * T) := card_le_card (fun z hz ↦ by
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
        exact mem_mul.mpr ⟨s, hs, t, ht, rfl⟩)

/-- Helper: `0 ∉ S^h` whenever `0 ∉ S` and `1 ≤ h`. -/
private theorem zero_notMem_pow {F : Type} [Field F] [DecidableEq F]
    {S : Finset F} (hS0 : 0 ∉ S) : ∀ h : ℕ, 0 ∉ S ^ h
  | 0 => by simp
  | h + 1 => by
    intro h0
    rw [pow_succ] at h0
    obtain ⟨a, ha, b, hb, heq⟩ := mem_mul.mp h0
    rcases mul_eq_zero.mp heq with rfl | rfl
    · exact zero_notMem_pow hS0 h ha
    · exact hS0 hb

/-- **Pillar 1B — Uniform-in-`u`, Uniform-in-`h` Unilateral `h`-Fold Iterated Bootstrap.**
For EVERY linearly ordered field `K`, EVERY `u ∈ K \ {0, 1}`, EVERY `h ≥ 2`, and EVERY finite set
`A' ⊆ K \ {0, -1, -u}` with `n = #A' ≥ 1` and `Y' = φ_u(A')`:
`(1 / 400 : ℝ) * n ^ (3 - (1 / 2 : ℝ) ^ (h - 1)) ≤ #(A' ^ h) * #(Y' ^ h)` and
`(1 / 20 : ℝ) * n ^ (3 / 2 - (1 / 2 : ℝ) ^ h) ≤ max #(A' ^ h) #(Y' ^ h)`.
The constants `1 / 400` and `1 / 20` are universal — independent of `K`, `u`, `A'`, and `h`. -/
theorem case4_ordered_unilateral_hfold_bootstrap {u : K} (hu1 : u ≠ 1)
    (A' : Finset K) (hA0 : 0 ∉ A') (hA1 : (-1 : K) ∉ A') (hAu : (-u : K) ∉ A')
    (hn : 1 ≤ #A') (h : ℕ) (hh : 2 ≤ h) :
    let Y' := A'.image (phiU u)
    let n : ℝ := #A'
    (1 / 400 : ℝ) * n ^ (3 - (1 / 2 : ℝ) ^ (h - 1)) ≤ (#(A' ^ h) : ℝ) * #(Y' ^ h) ∧
    (1 / 20 : ℝ) * n ^ (3 / 2 - (1 / 2 : ℝ) ^ h) ≤ max (#(A' ^ h) : ℝ) #(Y' ^ h) := by
  intro Y' n
  have hY0 : 0 ∉ Y' := by
    intro h0; obtain ⟨a, ha, heq⟩ := mem_image.mp h0
    have ha1 : a + 1 ≠ 0 := add_ne_zero_of_neg_notMem hA1 ha
    exact add_ne_zero_of_neg_notMem hAu ha ((div_eq_zero_iff.mp heq).resolve_right ha1)
  have hYcard : #Y' = #A' := by
    refine card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq ↦ phiU_injective_on hu1 ?_ ?_ heq
    · exact add_ne_zero_of_neg_notMem hA1 ha₁
    · exact add_ne_zero_of_neg_notMem hA1 ha₂
  have hAne : A'.Nonempty := card_pos.mp hn
  have hYne : Y'.Nonempty := hAne.image _
  have hn' : 1 ≤ #A' := hn
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; exact_mod_cast (show 0 < #A' by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn'
  have hpow_ge_n : ∀ m : ℕ, 1 ≤ m → #A' ≤ #(A' ^ m) ∧ #A' ≤ #(Y' ^ m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m'
      · simp [hYcard]
      · obtain ⟨ihA, ihY⟩ := ih (by omega)
        rw [pow_succ, pow_succ]
        exact ⟨ihA.trans (card_le_card_mul_of_nonempty hAne hA0),
          ihY.trans (card_le_card_mul_of_nonempty hYne hY0)⟩
  have hprod : ∀ m : ℕ, 2 ≤ m →
      (1 / 400 : ℝ) * n ^ (3 - (1 / 2 : ℝ) ^ (m - 1)) ≤ (#(A' ^ m) : ℝ) * #(Y' ^ m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : m = 1
      · subst hm2
        have htrim : ((A'.erase 0).erase (-1)).erase (-u) = A' := by
          rw [erase_eq_of_notMem hA0, erase_eq_of_notMem hA1, erase_eq_of_notMem hAu]
        have h54 := (case4_ordered_unilateral_five_fourths hu1 A' (by rwa [htrim])).2.1
        rw [htrim] at h54
        have hexp : (3 - (1 / 2 : ℝ) ^ (2 - 1) : ℝ) = 5 / 2 := by norm_num
        rw [hexp, pow_two, pow_two]
        nlinarith [h54, Real.rpow_nonneg hn_pos.le (5 / 2 : ℝ)]
      · have hm_ge2 : 2 ≤ m := by omega
        have ih_m := ih hm_ge2
        set M₁ : ℝ := (#(A' ^ m) : ℝ)
        set M₂ : ℝ := (#(Y' ^ m) : ℝ)
        have hM1_ge : n ≤ M₁ := by dsimp only [n, M₁]; exact_mod_cast (hpow_ge_n m (by omega)).1
        have hM2_ge : n ≤ M₂ := by dsimp only [n, M₂]; exact_mod_cast (hpow_ge_n m (by omega)).2
        have hM1_pos : 0 < M₁ := lt_of_lt_of_le hn_pos hM1_ge
        have hM2_pos : 0 < M₂ := lt_of_lt_of_le hn_pos hM2_ge
        have hA_mono : (#(A' ^ m) : ℝ) ≤ #(A' ^ (m + 1)) := by
          rw [pow_succ]
          exact_mod_cast card_le_card_mul_of_nonempty hAne hA0
        have hY_mono : (#(Y' ^ m) : ℝ) ≤ #(Y' ^ (m + 1)) := by
          rw [pow_succ]
          exact_mod_cast card_le_card_mul_of_nonempty hYne hY0
        set s₁ : ℝ := Real.sqrt (M₁ * n / (2 * M₂))
        set s₂ : ℝ := Real.sqrt (M₂ * n / (2 * M₁))
        have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
        have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
        set k₁ : ℕ := ⌊s₁⌋₊ + 1
        set k₂ : ℕ := ⌊s₂⌋₊ + 1
        have hk1 : 1 ≤ k₁ := Nat.succ_le_succ (Nat.zero_le _)
        have hk2 : 1 ≤ k₂ := Nat.succ_le_succ (Nat.zero_le _)
        have hgrid := case4_ordered_three_set_grid hu1 (A' ^ m) (Y' ^ m) A'
          (zero_notMem_pow hA0 m) (zero_notMem_pow hY0 m) hA0 hA1 hAu hk1 hk2
        rw [← pow_succ, ← pow_succ] at hgrid
        set m₁ : ℕ := (#(A' ^ m) + k₁ - 1) / k₁
        set m₂ : ℕ := (#(Y' ^ m) + k₂ - 1) / k₂
        have hk1_sub : ((k₁ - 1 : ℕ) : ℝ) ≤ s₁ := by
          simp only [k₁, Nat.add_sub_cancel]; exact Nat.floor_le hs1_pos.le
        have hk2_sub : ((k₂ - 1 : ℕ) : ℝ) ≤ s₂ := by
          simp only [k₂, Nat.add_sub_cancel]; exact Nat.floor_le hs2_pos.le
        have hk1_gt : s₁ < (k₁ : ℝ) := by simpa [k₁] using Nat.lt_floor_add_one s₁
        have hk2_gt : s₂ < (k₂ : ℝ) := by simpa [k₂] using Nat.lt_floor_add_one s₂
        have hs12 : s₁ * s₂ = n / 2 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : M₁ * n / (2 * M₂) * (M₂ * n / (2 * M₁)) = (n / 2) ^ 2 := by
            field_simp [hM1_pos.ne', hM2_pos.ne']
          rw [this, Real.sqrt_sq (by positivity)]
        have hkprod : ((k₁ - 1 : ℕ) : ℝ) * ((k₂ - 1 : ℕ) : ℝ) ≤ n / 2 :=
          (mul_le_mul hk1_sub hk2_sub (Nat.cast_nonneg _) hs1_pos.le).trans hs12.le
        have hm1_le : (m₁ : ℝ) ≤ M₁ / s₁ + 1 := by
          have hnat : m₁ * k₁ ≤ #(A' ^ m) + k₁ :=
            (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
          have hreal : (m₁ : ℝ) * (k₁ : ℝ) ≤ M₁ + (k₁ : ℝ) := by
            dsimp only [M₁]; exact_mod_cast hnat
          have hk1_rpos : (0 : ℝ) < k₁ := by positivity
          have h1 : (m₁ : ℝ) ≤ M₁ / (k₁ : ℝ) + 1 := by
            rw [div_add_one hk1_rpos.ne', le_div_iff₀ hk1_rpos]; exact hreal
          have h2 : M₁ / (k₁ : ℝ) ≤ M₁ / s₁ :=
            div_le_div_of_nonneg_left hM1_pos.le hs1_pos hk1_gt.le
          linarith
        have hm2_le : (m₂ : ℝ) ≤ M₂ / s₂ + 1 := by
          have hnat : m₂ * k₂ ≤ #(Y' ^ m) + k₂ :=
            (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
          have hreal : (m₂ : ℝ) * (k₂ : ℝ) ≤ M₂ + (k₂ : ℝ) := by
            dsimp only [M₂]; exact_mod_cast hnat
          have hk2_rpos : (0 : ℝ) < k₂ := by positivity
          have h1 : (m₂ : ℝ) ≤ M₂ / (k₂ : ℝ) + 1 := by
            rw [div_add_one hk2_rpos.ne', le_div_iff₀ hk2_rpos]; exact hreal
          have h2 : M₂ / (k₂ : ℝ) ≤ M₂ / s₂ :=
            div_le_div_of_nonneg_left hM2_pos.le hs2_pos hk2_gt.le
          linarith
        have hM1s1 : M₁ / s₁ = Real.sqrt (2 * M₁ * M₂ / n) := by
          rw [div_eq_iff hs1_pos.ne', ← Real.sqrt_mul (by positivity)]
          have : 2 * M₁ * M₂ / n * (M₁ * n / (2 * M₂)) = M₁ ^ 2 := by
            field_simp [hM1_pos.ne', hM2_pos.ne', hn_pos.ne']
          rw [this, Real.sqrt_sq hM1_pos.le]
        have hM2s2 : M₂ / s₂ = Real.sqrt (2 * M₁ * M₂ / n) := by
          rw [div_eq_iff hs2_pos.ne', ← Real.sqrt_mul (by positivity)]
          have : 2 * M₁ * M₂ / n * (M₂ * n / (2 * M₁)) = M₂ ^ 2 := by
            field_simp [hM1_pos.ne', hM2_pos.ne', hn_pos.ne']
          rw [this, Real.sqrt_sq hM2_pos.le]
        set R : ℝ := Real.sqrt (M₁ * M₂ / n)
        have hR_ge1 : (1 : ℝ) ≤ R := by
          rw [← Real.sqrt_one]
          refine Real.sqrt_le_sqrt ?_
          rw [one_le_div hn_pos]
          nlinarith
        have hsqrt2 : Real.sqrt (2 * M₁ * M₂ / n) ≤ 2 * R := by
          rw [show 2 * M₁ * M₂ / n = 2 * (M₁ * M₂ / n) by ring, Real.sqrt_mul (by norm_num)]
          have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
          nlinarith [Real.sqrt_nonneg (M₁ * M₂ / n)]
        have hm12 : ((m₁ + m₂ - 1 : ℕ) : ℝ) ≤ 5 * R := by
          have hle : ((m₁ + m₂ - 1 : ℕ) : ℝ) ≤ (m₁ : ℝ) + (m₂ : ℝ) := by
            have : m₁ + m₂ - 1 ≤ m₁ + m₂ := Nat.sub_le _ _
            exact_mod_cast this
          have h2sqrt : 2 * Real.sqrt (2 * M₁ * M₂ / n) ≤ 3 * R := by
            rw [show 2 * M₁ * M₂ / n = 2 * (M₁ * M₂ / n) by ring, Real.sqrt_mul (by norm_num)]
            have h23 : 2 * Real.sqrt 2 ≤ 3 := by
              have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
              nlinarith only [hsq, Real.sqrt_nonneg 2]
            calc 2 * (Real.sqrt 2 * Real.sqrt (M₁ * M₂ / n))
                = (2 * Real.sqrt 2) * Real.sqrt (M₁ * M₂ / n) := by ring
              _ ≤ 3 * Real.sqrt (M₁ * M₂ / n) :=
                  mul_le_mul_of_nonneg_right h23 (Real.sqrt_nonneg (M₁ * M₂ / n))
          rw [hM1s1] at hm1_le
          rw [hM2s2] at hm2_le
          have h2R : (2 : ℝ) ≤ 2 * R := by linarith only [hR_ge1]
          calc ((m₁ + m₂ - 1 : ℕ) : ℝ)
              ≤ (m₁ : ℝ) + (m₂ : ℝ) := hle
            _ ≤ (Real.sqrt (2 * M₁ * M₂ / n) + 1) + (Real.sqrt (2 * M₁ * M₂ / n) + 1) :=
                add_le_add hm1_le hm2_le
            _ = 2 * Real.sqrt (2 * M₁ * M₂ / n) + 2 := by ring
            _ ≤ 3 * R + 2 * R := add_le_add h2sqrt h2R
            _ = 5 * R := by ring
        have hgrid_r : M₁ * M₂ * n ≤
            2 * (#(A' ^ (m + 1)) : ℝ) * #(Y' ^ (m + 1)) * (5 * R) +
            M₁ * M₂ * (n / 2) := by
          have hcast : M₁ * M₂ * n ≤
              2 * (#(A' ^ (m + 1)) : ℝ) * #(Y' ^ (m + 1)) * ((m₁ + m₂ - 1 : ℕ) : ℝ) +
              M₁ * M₂ * ((k₁ - 1 : ℕ) : ℝ) * ((k₂ - 1 : ℕ) : ℝ) := by
            have h0 : ((#(A' ^ m) * #(Y' ^ m) * #A' : ℕ) : ℝ) ≤
                ((2 * #(A' ^ (m + 1)) * #(Y' ^ (m + 1)) * (m₁ + m₂ - 1) +
                  #(A' ^ m) * #(Y' ^ m) * (k₁ - 1) * (k₂ - 1) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hgrid
            dsimp only [M₁, M₂, n]
            repeat rw [Nat.cast_add] at h0
            repeat rw [Nat.cast_mul] at h0
            rw [Nat.cast_ofNat] at h0
            exact h0
          have h1 : 2 * (#(A' ^ (m + 1)) : ℝ) * #(Y' ^ (m + 1)) * ((m₁ + m₂ - 1 : ℕ) : ℝ) ≤
              2 * (#(A' ^ (m + 1)) : ℝ) * #(Y' ^ (m + 1)) * (5 * R) :=
            mul_le_mul_of_nonneg_left hm12
              (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          have h2 : M₁ * M₂ * ((k₁ - 1 : ℕ) : ℝ) * ((k₂ - 1 : ℕ) : ℝ) ≤ M₁ * M₂ * (n / 2) := by
            calc M₁ * M₂ * ((k₁ - 1 : ℕ) : ℝ) * ((k₂ - 1 : ℕ) : ℝ)
                = (M₁ * M₂) * (((k₁ - 1 : ℕ) : ℝ) * ((k₂ - 1 : ℕ) : ℝ)) := by ring
              _ ≤ M₁ * M₂ * (n / 2) := mul_le_mul_of_nonneg_left hkprod (mul_nonneg hM1_pos.le hM2_pos.le)
          exact hcast.trans (add_le_add h1 h2)
        have hstep : (1 / 20 : ℝ) * Real.sqrt (M₁ * M₂) * n ^ (3 / 2 : ℝ) ≤
            (#(A' ^ (m + 1)) : ℝ) * #(Y' ^ (m + 1)) := by
          have hR_pos : 0 < R := by linarith only [hR_ge1]
          have hdiv : M₁ * M₂ * n / (20 * R) = (1 / 20 : ℝ) * Real.sqrt (M₁ * M₂) * n ^ (3 / 2 : ℝ) := by
            rw [div_eq_iff (by positivity)]
            have hR_eq : R = Real.sqrt (M₁ * M₂) / Real.sqrt n := Real.sqrt_div (by positivity) n
            rw [hR_eq, Real.sqrt_eq_rpow n]
            have hsq1 : Real.sqrt (M₁ * M₂) * Real.sqrt (M₁ * M₂) = M₁ * M₂ :=
              Real.mul_self_sqrt (by positivity)
            have hn32 : n ^ (3 / 2 : ℝ) / n ^ (1 / 2 : ℝ) = n := by
              rw [← Real.rpow_sub hn_pos]; norm_num
            calc M₁ * M₂ * n
                = (Real.sqrt (M₁ * M₂) * Real.sqrt (M₁ * M₂)) * (n ^ (3 / 2 : ℝ) / n ^ (1 / 2 : ℝ)) := by
                  rw [hsq1, hn32]
              _ = 1 / 20 * Real.sqrt (M₁ * M₂) * n ^ (3 / 2 : ℝ) * (20 * (Real.sqrt (M₁ * M₂) / n ^ (1 / 2 : ℝ))) := by
                  ring
          rw [← hdiv, div_le_iff₀ (by positivity)]
          linarith only [hgrid_r]
        have hsqrt_ih : (1 / 20 : ℝ) * n ^ ((3 - (1 / 2 : ℝ) ^ (m - 1)) / 2) ≤
            Real.sqrt (M₁ * M₂) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 20 : ℝ) * n ^ ((3 - (1 / 2 : ℝ) ^ (m - 1)) / 2))]
          refine Real.sqrt_le_sqrt ?_
          rw [mul_pow, ← Real.rpow_natCast (n ^ _) 2, ← Real.rpow_mul hn_pos.le]
          have : (3 - (1 / 2 : ℝ) ^ (m - 1)) / 2 * (2 : ℕ) = 3 - (1 / 2 : ℝ) ^ (m - 1) := by ring
          rw [this]
          norm_num
          exact ih_m
        calc (1 / 400 : ℝ) * n ^ (3 - (1 / 2 : ℝ) ^ (m + 1 - 1))
            = (1 / 20 : ℝ) * ((1 / 20 : ℝ) * n ^ ((3 - (1 / 2 : ℝ) ^ (m - 1)) / 2)) * n ^ (3 / 2 : ℝ) := by
              rw [Nat.add_sub_cancel]
              have hpow_add : n ^ ((3 - (1 / 2 : ℝ) ^ (m - 1)) / 2) * n ^ (3 / 2 : ℝ) =
                  n ^ (3 - (1 / 2 : ℝ) ^ m) := by
                rw [← Real.rpow_add hn_pos]
                congr 1
                have hpow_m : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m - 1) / 2 := by
                  conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
                  ring
                rw [hpow_m]; ring
              calc (1 / 400 : ℝ) * n ^ (3 - (1 / 2 : ℝ) ^ m)
                  = (1 / 400 : ℝ) * (n ^ ((3 - (1 / 2 : ℝ) ^ (m - 1)) / 2) * n ^ (3 / 2 : ℝ)) := by
                    rw [hpow_add]
                _ = _ := by ring
          _ ≤ (1 / 20 : ℝ) * Real.sqrt (M₁ * M₂) * n ^ (3 / 2 : ℝ) := by
              gcongr
          _ ≤ (#(A' ^ (m + 1)) : ℝ) * #(Y' ^ (m + 1)) := hstep
  have h1 := hprod h hh
  refine ⟨h1, ?_⟩
  set M := max (#(A' ^ h) : ℝ) #(Y' ^ h)
  have hM_nn : 0 ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hsq : ((1 / 20 : ℝ) * n ^ (3 / 2 - (1 / 2 : ℝ) ^ h)) ^ 2 ≤ M ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (n ^ _) 2, ← Real.rpow_mul hn_pos.le]
    have hexp : (3 / 2 - (1 / 2 : ℝ) ^ h) * (2 : ℕ) = 3 - (1 / 2 : ℝ) ^ (h - 1) := by
      have hm : (1 / 2 : ℝ) ^ h = (1 / 2 : ℝ) ^ (h - 1) * (1 / 2) := by
        conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
      rw [hm]; push_cast; ring
    rw [hexp]
    norm_num
    calc (1 / 400 : ℝ) * n ^ (3 - (1 / 2 : ℝ) ^ (h - 1))
        ≤ (#(A' ^ h) : ℝ) * #(Y' ^ h) := h1
      _ ≤ M * M := mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _) hM_nn
      _ = M ^ 2 := (sq M).symm
  nlinarith [sq_nonneg (M - (1 / 20 : ℝ) * n ^ (3 / 2 - (1 / 2 : ℝ) ^ h)), hM_nn,
    Real.rpow_nonneg hn_pos.le (3 / 2 - (1 / 2 : ℝ) ^ h)]

end OrderedFieldPillar

/-! ### Section 3: Pillar 2 — Topology-Free Complex `13/12 - o(1)` Expansion (All Number Fields) -/

section ComplexVCPillar

attribute [local instance] Classical.propDecidable

/-- Affine halfspace in `ℝ³` evaluated on `z : Fin 3 → ℝ`: `∑ i, a i * z i + b ≤ 0`. -/
abbrev Halfspace3 (a : Fin 3 → ℝ) (b : ℝ) (z : Fin 3 → ℝ) : Prop :=
  (∑ i : Fin 3, a i * z i) + b ≤ 0

/-- **Dual VC-Dimension `≤ 3` for Affine Halfspaces in `ℝ³` (Zero Topology, Handles Boundaries).**
No 4 affine halfspaces `Hᵢ(z) ↔ aᵢ · z + bᵢ ≤ 0` can realize all 16 subsets of `Fin 4`. -/
theorem affine_halfspace_r3_vc_dim_le_three (a : Fin 4 → Fin 3 → ℝ) (b : Fin 4 → ℝ) :
    ∃ S : Finset (Fin 4), ∀ z : Fin 3 → ℝ,
      ¬(∀ i : Fin 4, Halfspace3 (a i) (b i) z ↔ i ∈ S) := by
  -- Any 4 vectors in `ℝ³` are linearly dependent.
  have hdep : ¬LinearIndependent ℝ a := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hsum, i₀, hi₀⟩ := hdep
  -- Arrange `c = ∑ gᵢ bᵢ ≤ 0`, and if `c = 0` arrange some `gᵢ > 0`.
  set c₀ := ∑ i : Fin 4, g i * b i
  obtain ⟨lam, hlam_sum, hlam_c, hlam_pos⟩ :
      ∃ lam : Fin 4 → ℝ, (∑ i : Fin 4, lam i • a i = 0) ∧
        (∑ i : Fin 4, lam i * b i ≤ 0) ∧
        (∑ i : Fin 4, lam i * b i = 0 → ∃ j : Fin 4, 0 < lam j) := by
    by_cases hc : c₀ < 0
    · exact ⟨g, hsum, hc.le, fun h ↦ absurd h hc.ne⟩
    · by_cases hc0 : c₀ = 0
      · rcases lt_or_gt_of_ne hi₀ with hneg | hpos
        · refine ⟨-g, by simp [hsum], by simp [c₀] at hc0; simp [hc0],
            fun _ ↦ ⟨i₀, by simp [hneg]⟩⟩
        · exact ⟨g, hsum, hc0.le, fun _ ↦ ⟨i₀, hpos⟩⟩
      · have hcpos : 0 < c₀ := lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hc0)
        refine ⟨-g, by simp [hsum], ?_, fun h ↦ absurd h ?_⟩
        · have : ∑ i : Fin 4, (-g) i * b i = -c₀ := by simp [c₀, Finset.sum_neg_distrib]
          linarith
        · have : ∑ i : Fin 4, (-g) i * b i = -c₀ := by simp [c₀, Finset.sum_neg_distrib]
          linarith
  refine ⟨Finset.univ.filter (fun i : Fin 4 ↦ lam i < 0), fun z hz ↦ ?_⟩
  have hlin : ∑ i : Fin 4, lam i * ((∑ k : Fin 3, a i k * z k) + b i) =
      ∑ i : Fin 4, lam i * b i := by
    have hzero : ∑ i : Fin 4, lam i * (∑ k : Fin 3, a i k * z k) = 0 := by
      calc ∑ i : Fin 4, lam i * (∑ k : Fin 3, a i k * z k)
          = ∑ k : Fin 3, (∑ i : Fin 4, lam i * a i k) * z k := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ k : Fin 3, (0 : ℝ) * z k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk := congrFun hlam_sum k
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrArg (· * z k) hk
        _ = 0 := by simp
    simp only [mul_add, Finset.sum_add_distrib, hzero, zero_add]
  have hterm_nonneg (i : Fin 4) : 0 ≤ lam i * ((∑ k : Fin 3, a i k * z k) + b i) := by
    rcases lt_trichotomy (lam i) 0 with hneg | hzero | hpos
    · have hmem : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ lam j < 0) :=
        mem_filter.mpr ⟨mem_univ _, hneg⟩
      have hle : (∑ k : Fin 3, a i k * z k) + b i ≤ 0 := (hz i).mpr hmem
      exact mul_nonneg_of_nonpos_of_nonpos hneg.le hle
    · simp [hzero]
    · have hnot : i ∉ Finset.univ.filter (fun j : Fin 4 ↦ lam j < 0) := by
        simp [hpos.not_gt]
      have hgt : 0 < (∑ k : Fin 3, a i k * z k) + b i := not_le.mp (mt (hz i).mp hnot)
      exact mul_nonneg hpos.le hgt.le
  rcases hlam_c.eq_or_lt with hceq | hclt
  · obtain ⟨j, hjpos⟩ := hlam_pos hceq
    have hnot : j ∉ Finset.univ.filter (fun i : Fin 4 ↦ lam i < 0) := by
      simp [hjpos.not_gt]
    have hgt : 0 < (∑ k : Fin 3, a j k * z k) + b j := not_le.mp (mt (hz j).mp hnot)
    have hstrict : 0 < ∑ i : Fin 4, lam i * ((∑ k : Fin 3, a i k * z k) + b i) :=
      Finset.sum_pos' (fun i _ ↦ hterm_nonneg i) ⟨j, mem_univ _, mul_pos hjpos hgt⟩
    linarith
  · have hnonneg : 0 ≤ ∑ i : Fin 4, lam i * ((∑ k : Fin 3, a i k * z k) + b i) :=
      Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
    linarith

/-- Helper: general Sauer–Shelah induction on a ground finset `U` for any VC-dimension `d`. -/
private theorem sauer_shelah_aux :
    ∀ (n d : ℕ) (U : Finset (Fin n)) (ℱ : Finset (Finset (Fin n))),
      (∀ A ∈ ℱ, A ⊆ U) →
      (∀ T ⊆ U, #T = d + 1 → ∃ S ⊆ T, ∀ A ∈ ℱ, A ∩ T ≠ S) →
      #ℱ ≤ ∑ j ∈ Finset.range (d + 1), (#U).choose j := by
  intro n d U
  induction hcard : #U generalizing U d with
  | zero =>
    intro ℱ hsub _
    have hU : U = ∅ := card_eq_zero.mp hcard
    subst hU
    have hFsub : ℱ ⊆ {∅} := fun A hA ↦ mem_singleton.mpr (subset_empty.mp (hsub A hA))
    calc #ℱ ≤ #({∅} : Finset (Finset (Fin n))) := card_le_card hFsub
      _ = 1 := card_singleton _
      _ ≤ ∑ j ∈ Finset.range (d + 1), (0 : ℕ).choose j := by
          rw [Finset.sum_range_succ']
          simp
  | succ m ih =>
    intro ℱ hsub hvc
    obtain ⟨x, hxU⟩ := card_pos.mp (by omega : 0 < #U)
    set U' := U.erase x
    have hU'_card : #U' = m := by rw [card_erase_of_mem hxU]; omega
    rcases d with _ | d'
    · -- `d = 0`: no singleton `{x}` is shattered, so `#ℱ ≤ 1`.
      by_contra hgt
      push Not at hgt
      rw [Finset.sum_range_one, Nat.choose_zero_right] at hgt
      obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hgt
      have hsymm : ∃ y ∈ U, (y ∈ A ∧ y ∉ B) ∨ (y ∈ B ∧ y ∉ A) := by
        by_contra hall; push Not at hall
        apply hAB
        ext y
        constructor
        · intro hyA
          have hyU := hsub A hA hyA
          exact (hall y hyU).1 hyA
        · intro hyB
          have hyU := hsub B hB hyB
          exact (hall y hyU).2 hyB
      obtain ⟨y, hyU, hy⟩ := hsymm
      obtain ⟨S, hST, hmiss⟩ := hvc {y} (singleton_subset_iff.mpr hyU) (card_singleton y)
      rcases subset_singleton_iff.mp hST with rfl | rfl
      · rcases hy with ⟨_, hyB⟩ | ⟨_, hyA⟩
        · exact hmiss B hB (by ext z; simp [hyB])
        · exact hmiss A hA (by ext z; simp [hyA])
      · rcases hy with ⟨hyA, _⟩ | ⟨hyB, _⟩
        · exact hmiss A hA (by ext z; simp [hyA])
        · exact hmiss B hB (by ext z; simp [hyB])
    · -- `d = d' + 1`: split `ℱ` into projection `ℱ₁` and doubled fibers `ℱ₂` on `U'`.
      let ℱ₁ : Finset (Finset (Fin n)) := ℱ.image (fun A ↦ A.erase x)
      let ℱ₂ : Finset (Finset (Fin n)) :=
        ℱ₁.filter (fun B ↦ B ∈ ℱ ∧ insert x B ∈ ℱ)
      have hcard_split : #ℱ = #ℱ₁ + #ℱ₂ := by
        have hF_eq : ℱ = ℱ₁.biUnion (fun B ↦
            (if B ∈ ℱ then ({B} : Finset (Finset (Fin n))) else ∅) ∪
            (if insert x B ∈ ℱ then ({insert x B} : Finset (Finset (Fin n))) else ∅)) := by
          ext A
          simp only [mem_biUnion, mem_union]
          constructor
          · intro hA
            refine ⟨A.erase x, mem_image_of_mem _ hA, ?_⟩
            by_cases hxA : x ∈ A
            · right; rw [insert_erase hxA]; simp [hA]
            · left; rw [erase_eq_of_notMem hxA]; simp [hA]
          · rintro ⟨B, _, h1 | h2⟩
            · split_ifs at h1 with hB
              · rcases mem_singleton.mp h1 with rfl; exact hB
              · exact (notMem_empty _ h1).elim
            · split_ifs at h2 with hB
              · rcases mem_singleton.mp h2 with rfl; exact hB
              · exact (notMem_empty _ h2).elim
        rw [hF_eq, Finset.card_biUnion]
        · have hterm (B : Finset (Fin n)) (hB : B ∈ ℱ₁) :
              #((if B ∈ ℱ then ({B} : Finset (Finset (Fin n))) else ∅) ∪
                (if insert x B ∈ ℱ then ({insert x B} : Finset (Finset (Fin n))) else ∅)) =
                1 + (if B ∈ ℱ ∧ insert x B ∈ ℱ then 1 else 0) := by
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
            have hxne : A.erase x ≠ insert x (A.erase x) := fun heq ↦
              notMem_erase x A (heq ▸ mem_insert_self x _)
            by_cases h1 : A.erase x ∈ ℱ <;> by_cases h2 : insert x (A.erase x) ∈ ℱ
            · have hnot : A.erase x ∉ ({insert x (A.erase x)} : Finset (Finset (Fin n))) :=
                mem_singleton.not.mpr hxne
              simp only [h1, h2, and_self, ↓reduceIte, Finset.singleton_union,
                card_insert_of_notMem hnot, card_singleton]
            · simp only [h1, h2, and_false, ↓reduceIte, union_empty, card_singleton, add_zero]
            · simp only [h1, h2, false_and, ↓reduceIte, empty_union, card_singleton, add_zero]
            · exfalso
              by_cases hxA : x ∈ A
              · exact h2 (by rwa [insert_erase hxA])
              · exact h1 (by rwa [erase_eq_of_notMem hxA])
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            mul_one, ← Finset.card_filter]
        · intro B₁ hB₁ B₂ hB₂ hne
          obtain ⟨A₁, _, rfl⟩ := mem_image.mp hB₁
          obtain ⟨A₂, _, rfl⟩ := mem_image.mp hB₂
          refine Finset.disjoint_left.mpr fun A h1 h2 ↦ hne ?_
          have he (C : Finset (Fin n))
              (hmem : A ∈ (if C.erase x ∈ ℱ then ({C.erase x} : Finset (Finset (Fin n))) else ∅) ∪
                (if insert x (C.erase x) ∈ ℱ then ({insert x (C.erase x)} : Finset (Finset (Fin n))) else ∅)) :
              A.erase x = C.erase x := by
            rcases mem_union.mp hmem with ha | hb
            · split_ifs at ha with h
              · rcases mem_singleton.mp ha with rfl
                exact erase_eq_of_notMem (notMem_erase x C)
              · exact (notMem_empty _ ha).elim
            · split_ifs at hb with h
              · rcases mem_singleton.mp hb with rfl
                exact erase_insert (notMem_erase x C)
              · exact (notMem_empty _ hb).elim
          exact (he A₁ h1).symm.trans (he A₂ h2)
      have h1_sub : ∀ B ∈ ℱ₁, B ⊆ U' := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        exact erase_subset_erase x (hsub A hA)
      have h2_sub : ∀ B ∈ ℱ₂, B ⊆ U' := fun B hB ↦ h1_sub B (mem_filter.mp hB).1
      have h1_vc : ∀ T ⊆ U', #T = (d' + 1) + 1 → ∃ S ⊆ T, ∀ B ∈ ℱ₁, B ∩ T ≠ S := by
        intro T hTU' hTcard
        obtain ⟨S, hST, hmiss⟩ := hvc T (hTU'.trans (erase_subset _ _)) hTcard
        refine ⟨S, hST, fun B hB heq ↦ ?_⟩
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
        have hxT : x ∉ T := fun hx ↦ notMem_erase x U (hTU' hx)
        have : A ∩ T = A.erase x ∩ T := by
          ext y; simp only [mem_inter, mem_erase]
          exact ⟨fun ⟨hyA, hyT⟩ ↦ ⟨⟨fun h ↦ hxT (h ▸ hyT), hyA⟩, hyT⟩,
            fun ⟨⟨_, hyA⟩, hyT⟩ ↦ ⟨hyA, hyT⟩⟩
        exact hmiss A hA (this.trans heq)
      have h2_vc : ∀ T ⊆ U', #T = d' + 1 → ∃ S ⊆ T, ∀ B ∈ ℱ₂, B ∩ T ≠ S := by
        intro T hTU' hTcard
        have hxT : x ∉ T := fun hx ↦ notMem_erase x U (hTU' hx)
        have hTx_sub : insert x T ⊆ U := insert_subset hxU (hTU'.trans (erase_subset _ _))
        have hTx_card : #(insert x T) = (d' + 1) + 1 := by
          rw [card_insert_of_notMem hxT, hTcard]
        obtain ⟨S, hST, hmiss⟩ := hvc (insert x T) hTx_sub hTx_card
        refine ⟨S.erase x, erase_subset_erase x hST |>.trans (by rw [erase_insert hxT]),
          fun B hB heq ↦ ?_⟩
        obtain ⟨hB1, hB_in, hBx_in⟩ := mem_filter.mp hB
        have hxB : x ∉ B := fun hx ↦ notMem_erase x U (h1_sub B hB1 hx)
        by_cases hxS : x ∈ S
        · apply hmiss (insert x B) hBx_in
          ext y
          by_cases hyx : y = x
          · subst hyx; simp [hxS]
          · have := congrArg (y ∈ ·) heq
            simpa [hyx] using this
        · apply hmiss B hB_in
          ext y
          by_cases hyx : y = x
          · subst hyx; simp [hxB, hxS]
          · have := congrArg (y ∈ ·) heq
            simpa [hyx] using this
      have hb1 := ih (d := d' + 1) U' hU'_card ℱ₁ h1_sub h1_vc
      have hb2 := ih (d := d') U' hU'_card ℱ₂ h2_sub h2_vc
      have hpascal : (∑ j ∈ Finset.range (d' + 2), m.choose j) +
          (∑ j ∈ Finset.range (d' + 1), m.choose j) =
          ∑ j ∈ Finset.range (d' + 2), (m + 1).choose j := by
        rw [Finset.sum_range_succ' (fun j ↦ (m + 1).choose j) (d' + 1),
          Finset.sum_range_succ' (fun j ↦ m.choose j) (d' + 1)]
        simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib]
        ring
      calc #ℱ = #ℱ₁ + #ℱ₂ := hcard_split
        _ ≤ (∑ j ∈ Finset.range (d' + 2), m.choose j) +
            (∑ j ∈ Finset.range (d' + 1), m.choose j) := Nat.add_le_add hb1 hb2
        _ = ∑ j ∈ Finset.range (d' + 2), (m + 1).choose j := hpascal

/-- **Sauer–Shelah Lemma at VC-Dimension `3` (`Φ₃(r) ≤ 1 + r³` for `r ≥ 1`).** -/
theorem sauer_shelah_dim3 {r : ℕ} (hr : 1 ≤ r) (ℱ : Finset (Finset (Fin r)))
    (hvc : ∀ T : Finset (Fin r), #T = 4 → ∃ S ⊆ T, ∀ A ∈ ℱ, A ∩ T ≠ S) :
    #ℱ ≤ 1 + r ^ 3 := by
  have hbound := sauer_shelah_aux r 3 Finset.univ ℱ (fun _ _ ↦ subset_univ _)
    (fun T _ hT ↦ hvc T hT)
  rw [card_univ, Fintype.card_fin] at hbound
  have hsum : ∑ j ∈ Finset.range 4, r.choose j ≤ 1 + r ^ 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right]
    rcases r with _ | _ | _ | r'
    · omega
    · decide
    · decide
    · have hch3 : 6 * (r' + 3).choose 3 = (r' + 3) * (r' + 2) * (r' + 1) := by
        have hfac : (3 : ℕ).factorial = 6 := by decide
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose (r' + 3) 3
        rw [hfac] at hdesc
        have hdv : (r' + 3).descFactorial 3 = (r' + 3) * (r' + 2) * (r' + 1) := by
          simp [Nat.descFactorial_succ]; ring
        linarith
      have hch2 : 2 * ((r' + 3) * (r' + 2) / 2) ≤ (r' + 3) * (r' + 2) :=
        Nat.mul_div_le _ 2
      change 1 + (r' + 3) + (r' + 3) * (r' + 3 - 1) / 2 + (r' + 3).choose 3 ≤ 1 + (r' + 3) ^ 3
      have hsub : r' + 3 - 1 = r' + 2 := by omega
      rw [hsub]
      suffices 6 * (1 + (r' + 3) + (r' + 3) * (r' + 2) / 2 + (r' + 3).choose 3) ≤
          6 * (1 + (r' + 3) ^ 3) by omega
      have h3mul : 6 * ((r' + 3) * (r' + 2) / 2) ≤ 3 * ((r' + 3) * (r' + 2)) := by
        calc 6 * ((r' + 3) * (r' + 2) / 2)
            = 3 * (2 * ((r' + 3) * (r' + 2) / 2)) := by ring
          _ ≤ 3 * ((r' + 3) * (r' + 2)) := Nat.mul_le_mul_left 3 hch2
      nlinarith only [hch3, h3mul]
  exact hbound.trans hsum

/-- **Cleared-Denominator Complex Möbius Pullback is an Exact `ℝ³` Affine Halfspace.**
For any `u, s, t ∈ ℂ`, `lam, τ ∈ ℝ`, defining `ℓ(z) = z.re + lam * z.im`, there exist
`a : Fin 3 → ℝ` and `b : ℝ` such that for all `x ∈ ℂ`,
`Halfspace3 a b ![x.re, x.im, ‖x‖²]` holds iff
`ℓ(t * (x + s) * (star u * star x + star s)) - τ * ‖u * x + s‖² ≤ 0`,
which for `u * x + s ≠ 0` is equivalent to `ℓ(t * (x + s) / (u * x + s)) ≤ τ`. -/
theorem complex_mobius_cut_is_halfspace_r3 (u s t : ℂ) (lam τ : ℝ) :
    let ell (z : ℂ) : ℝ := z.re + lam * z.im
    ∃ (a : Fin 3 → ℝ) (b : ℝ),
      (∀ x : ℂ, Halfspace3 a b ![x.re, x.im, Complex.normSq x] ↔
        ell (t * (x + s) * (star u * star x + star s)) - τ * Complex.normSq (u * x + s) ≤ 0) ∧
      (∀ x : ℂ, u * x + s ≠ 0 →
        (Halfspace3 a b ![x.re, x.im, Complex.normSq x] ↔
          ell (t * (x + s) / (u * x + s)) ≤ τ)) := by
  intro ell
  let w₁ : ℂ := t * star s
  let w₂ : ℂ := t * s * star u
  let w₃ : ℂ := u * star s
  let a₀ : ℝ := ell w₁ + ell w₂ - 2 * τ * w₃.re
  let a₁ : ℝ := ell (Complex.I * w₁) + ell (-Complex.I * w₂) + 2 * τ * w₃.im
  let a₂ : ℝ := ell (t * star u) - τ * Complex.normSq u
  let a : Fin 3 → ℝ := ![a₀, a₁, a₂]
  let b : ℝ := ell (t * (Complex.normSq s : ℂ)) - τ * Complex.normSq s
  have hident (x : ℂ) :
      (∑ i : Fin 3, a i * (![x.re, x.im, Complex.normSq x] i)) + b =
        ell (t * (x + s) * (star u * star x + star s)) - τ * Complex.normSq (u * x + s) := by
    rw [Fin.sum_univ_three]
    change a₀ * x.re + a₁ * x.im + a₂ * Complex.normSq x + b = _
    simp only [a₀, a₁, a₂, b, ell, w₁, w₂, w₃, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  refine ⟨a, b, fun x ↦ by unfold Halfspace3; rw [hident x], fun x hne ↦ ?_⟩
  unfold Halfspace3
  rw [hident x]
  have hpos : 0 < Complex.normSq (u * x + s) := Complex.normSq_pos.mpr hne
  have hdiv_eq : t * (x + s) / (u * x + s) =
      (t * (x + s) * (star u * star x + star s)) / (Complex.normSq (u * x + s) : ℂ) := by
    have hns : (Complex.normSq (u * x + s) : ℂ) = (u * x + s) * (star u * star x + star s) := by
      have h1 := Complex.mul_conj (u * x + s)
      simpa [Complex.star_def, map_add, map_mul] using h1.symm
    rw [hns, mul_div_mul_right _ _ (by
      intro h0
      apply hne
      have := congrArg star h0
      simpa using this)]
  have hell_div : ell (t * (x + s) / (u * x + s)) =
      ell (t * (x + s) * (star u * star x + star s)) / Complex.normSq (u * x + s) := by
    rw [hdiv_eq]
    simp only [ell, Complex.div_ofReal_re, Complex.div_ofReal_im]
    ring
  rw [hell_div, div_le_iff₀ hpos, sub_nonpos]

/-- Helper: algebraic telescoping bound `m⁻¹/³ ≤ (3/2) * (m²/³ - (m-1)²/³)` for every `m ≥ 1`. -/
private theorem rpow_neg_one_third_le_diff (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      (3 / 2 : ℝ) * ((m : ℝ) ^ (2 / 3 : ℝ) - ((m - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) := by
  set a : ℝ := (m : ℝ) ^ (1 / 3 : ℝ)
  set b : ℝ := ((m - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hm_pos _
  have hb_nn : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha3 : a ^ 3 = (m : ℝ) := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul hm_pos.le]; norm_num
  have hb3 : b ^ 3 = ((m - 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hdiff3 : a ^ 3 - b ^ 3 = 1 := by
    rw [ha3, hb3, Nat.cast_sub hm, Nat.cast_one]; ring
  have ha2 : a ^ 2 = (m : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul hm_pos.le]; norm_num
  have hb2 : b ^ 2 = ((m - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast b 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hinv : (m : ℝ) ^ (-(1 / 3 : ℝ)) = a⁻¹ := by
    rw [Real.rpow_neg hm_pos.le]
  rw [hinv, ← ha2, ← hb2, inv_le_iff_one_le_mul₀ ha_pos]
  have hfact : 3 * a * (a ^ 2 - b ^ 2) - 2 * (a ^ 3 - b ^ 3) = (a - b) ^ 2 * (a + 2 * b) := by
    ring
  have hnn : 0 ≤ (a - b) ^ 2 * (a + 2 * b) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

/-- **Nearest-Pair Cut-Distance Lemma via Finite Averaging & Sauer–Shelah (VC-dim 3).**
For any finite set `S ⊆ ℝ³` of size `m ≥ 3` and any `M ≥ 1` affine halfspaces `H : Fin M → (Fin 3 → ℝ) → Prop`,
there exist distinct `p, q ∈ S` separated by at most `(6 * log m / m^(1/3)) * M` halfspaces. -/
private theorem exists_close_pair_halfspaces {M : ℕ} (hM : 1 ≤ M)
    (a : Fin M → Fin 3 → ℝ) (b : Fin M → ℝ)
    {S : Finset (Fin 3 → ℝ)} (hm : 3 ≤ #S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧
      (#(Finset.univ.filter (fun j : Fin M ↦
        ¬(Halfspace3 (a j) (b j) p ↔ Halfspace3 (a j) (b j) q))) : ℝ) ≤
        6 * Real.log (#S : ℝ) / (#S : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) := by
  classical
  set m : ℕ := #S
  set r : ℕ := Nat.floor (((m - 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ))
  have hm2_ge1 : (1 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 2 by omega)
  have hr_ge1 : 1 ≤ r := by
    dsimp only [r]
    rw [Nat.one_le_floor_iff]
    exact Real.one_le_rpow hm2_ge1 (by norm_num)
  have hr_cube : r ^ 3 ≤ m - 2 := by
    have hfl : (r : ℝ) ≤ ((m - 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    have h3 : ((r ^ 3 : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by
      push_cast
      calc (r : ℝ) ^ 3 ≤ (((m - 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg r) hfl 3
        _ = ((m - 2 : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
    exact_mod_cast h3
  have hr_lo : (#S : ℝ) ^ (1 / 3 : ℝ) / 3 ≤ (r : ℝ) := by
    have hlt : ((m - 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr2 : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr_ge1
      linarith
    have hm3 : (m : ℝ) / 3 ≤ ((m - 2 : ℕ) : ℝ) := by
      have : m ≤ 3 * (m - 2) := by omega
      have hcast : (m : ℝ) ≤ 3 * ((m - 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hcube : ((m : ℝ) ^ (1 / 3 : ℝ) / 3) ^ 3 ≤ (r : ℝ) ^ 3 := by
      have h3r : ((m - 2 : ℕ) : ℝ) ≤ (2 * (r : ℝ)) ^ 3 := by
        calc ((m - 2 : ℕ) : ℝ) = (((m - 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (2 * (r : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      calc ((m : ℝ) ^ (1 / 3 : ℝ) / 3) ^ 3
          = (m : ℝ) / 27 := by
            rw [div_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ ((m - 2 : ℕ) : ℝ) / 9 := by linarith
        _ ≤ (2 * (r : ℝ)) ^ 3 / 9 := by linarith
        _ ≤ (r : ℝ) ^ 3 := by ring_nf; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]
    have hlhs_nn : 0 ≤ (m : ℝ) ^ (1 / 3 : ℝ) / 3 := by positivity
    by_contra hbad; push Not at hbad
    have : (r : ℝ) ^ 3 < ((m : ℝ) ^ (1 / 3 : ℝ) / 3) ^ 3 :=
      pow_lt_pow_left₀ hbad (Nat.cast_nonneg r) (by norm_num)
    linarith
  -- Finite averaging over `Fin r → Fin M`: if every pair is separated by `> δ * M` cuts,
  -- then some `r`-tuple separates all pairs of `S`, contradicting Sauer–Shelah (`1 + r³ < m`).
  set δ : ℝ := 2 * Real.log (m : ℝ) / (r : ℝ)
  by_contra hall
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hpair_sep (p : Fin 3 → ℝ) (hp : p ∈ S) (q : Fin 3 → ℝ) (hq : q ∈ S) (hne : p ≠ q) :
      δ * (M : ℝ) < (#(Finset.univ.filter (fun j : Fin M ↦
        ¬(Halfspace3 (a j) (b j) p ↔ Halfspace3 (a j) (b j) q))) : ℝ) := by
    have hgt : 6 * Real.log (m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) <
        (#(Finset.univ.filter (fun j : Fin M ↦
          ¬(Halfspace3 (a j) (b j) p ↔ Halfspace3 (a j) (b j) q))) : ℝ) :=
      lt_of_not_ge fun hle ↦ hall ⟨p, hp, q, hq, hne, hle⟩
    have hδ_le : δ ≤ 6 * Real.log (m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp only [δ]
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (m : ℝ) ^ (1 / 3 : ℝ) ≤ 3 * (r : ℝ) := by linarith
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδ_le hM_pos.le) hgt
  -- Count bad tuples `f : Fin r → Fin M` failing to separate some ordered pair `(p, q) ∈ S.offDiag`.
  let badPair (pq : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Finset (Fin r → Fin M) :=
    Finset.univ.filter (fun f ↦ ∀ t : Fin r,
      Halfspace3 (a (f t)) (b (f t)) pq.1 ↔ Halfspace3 (a (f t)) (b (f t)) pq.2)
  have hbad_card (pq : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (hpq : pq ∈ S.offDiag) :
      (#(badPair pq) : ℝ) < ((M : ℝ) ^ r) / (m : ℝ) ^ 2 := by
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpq
    set agree := Finset.univ.filter (fun j : Fin M ↦
      Halfspace3 (a j) (b j) pq.1 ↔ Halfspace3 (a j) (b j) pq.2)
    set sep := Finset.univ.filter (fun j : Fin M ↦
      ¬(Halfspace3 (a j) (b j) pq.1 ↔ Halfspace3 (a j) (b j) pq.2))
    have hsum_M : #agree + #sep = M := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (p := fun j ↦ Halfspace3 (a j) (b j) pq.1 ↔ Halfspace3 (a j) (b j) pq.2)
      simpa using this
    have hbad_eq : #(badPair pq) = (#agree) ^ r := by
      have hbij : badPair pq = Fintype.piFinset (fun _ : Fin r ↦ agree) := by
        ext f; simp [badPair, agree]
      rw [hbij, Fintype.card_piFinset, Finset.prod_const, card_univ, Fintype.card_fin]
    rw [hbad_eq, Nat.cast_pow]
    have hsep_gt := hpair_sep pq.1 hp pq.2 hq hne
    have hagree_lt : (#agree : ℝ) < (1 - δ) * (M : ℝ) := by
      have : (#agree : ℝ) + (#sep : ℝ) = (M : ℝ) := by exact_mod_cast hsum_M
      linarith
    have h1δ_pos : 0 < 1 - δ := by
      have : 0 < (1 - δ) * (M : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) hagree_lt
      exact pos_of_mul_pos_left this hM_pos.le
    have hexp_le : (1 - δ) ^ r ≤ Real.exp (-(δ * (r : ℝ))) := by
      calc (1 - δ) ^ r ≤ (Real.exp (-δ)) ^ r :=
            pow_le_pow_left₀ h1δ_pos.le (by linarith [Real.add_one_le_exp (-δ)]) r
        _ = Real.exp (-(δ * (r : ℝ))) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have hexp_eq : Real.exp (-(δ * (r : ℝ))) = ((m : ℝ) ^ 2)⁻¹ := by
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      have hmul : δ * (r : ℝ) = 2 * Real.log (m : ℝ) := by
        dsimp only [δ]; field_simp [hr_ne]
      rw [hmul, Real.exp_neg, show 2 * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ 2) by
        rw [Real.log_pow]; ring, Real.exp_log (by positivity)]
    calc (#agree : ℝ) ^ r
        < ((1 - δ) * (M : ℝ)) ^ r :=
          pow_lt_pow_left₀ hagree_lt (Nat.cast_nonneg _) (by omega)
      _ = (1 - δ) ^ r * (M : ℝ) ^ r := mul_pow _ _ _
      _ ≤ ((m : ℝ) ^ 2)⁻¹ * (M : ℝ) ^ r := by
          rw [← hexp_eq]
          exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (M : ℝ) ^ r / (m : ℝ) ^ 2 := by ring
  -- Union bound: strictly fewer than `M^r` tuples fail to separate all pairs!
  have hunion : (#(S.offDiag.biUnion badPair) : ℝ) < (M : ℝ) ^ r := by
    have hle : #(S.offDiag.biUnion badPair) ≤ ∑ pq ∈ S.offDiag, #(badPair pq) :=
      Finset.card_biUnion_le
    have hoff_ne : S.offDiag.Nonempty := by
      obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
      exact ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hne⟩⟩
    have hlt_sum : (∑ pq ∈ S.offDiag, (#(badPair pq) : ℝ)) <
        ∑ _pq ∈ S.offDiag, ((M : ℝ) ^ r / (m : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hoff_ne hbad_card
    have hoff_card : (#S.offDiag : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : #S.offDiag ≤ m * m := by rw [offDiag_card]; exact Nat.sub_le _ _
      have hcast : (#S.offDiag : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast this
      linarith [sq (m : ℝ)]
    calc (#(S.offDiag.biUnion badPair) : ℝ)
        ≤ ∑ pq ∈ S.offDiag, (#(badPair pq) : ℝ) := by exact_mod_cast hle
      _ < ∑ _pq ∈ S.offDiag, ((M : ℝ) ^ r / (m : ℝ) ^ 2) := hlt_sum
      _ = (#S.offDiag : ℝ) * ((M : ℝ) ^ r / (m : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 * ((M : ℝ) ^ r / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hoff_card (by positivity)
      _ = (M : ℝ) ^ r := by field_simp [show (m : ℝ) ≠ 0 by positivity]
  have hgood_exists : ∃ f : Fin r → Fin M, f ∉ S.offDiag.biUnion badPair := by
    by_contra hall_bad; push Not at hall_bad
    have hsub : (Finset.univ : Finset (Fin r → Fin M)) ⊆ S.offDiag.biUnion badPair :=
      fun f _ ↦ hall_bad f
    have hcard_le : M ^ r ≤ #(S.offDiag.biUnion badPair) := by
      simpa [Fintype.card_pi] using card_le_card hsub
    have : (M : ℝ) ^ r ≤ (#(S.offDiag.biUnion badPair) : ℝ) := by exact_mod_cast hcard_le
    linarith
  obtain ⟨f, hf⟩ := hgood_exists
  -- This `f` realizes `#S = m` distinct subsets of `Fin r`, contradicting Sauer–Shelah `≤ 1 + r³`!
  let pat (z : Fin 3 → ℝ) : Finset (Fin r) :=
    Finset.univ.filter (fun t : Fin r ↦ Halfspace3 (a (f t)) (b (f t)) z)
  have hinj : Set.InjOn pat S := by
    intro p hp q hq heq
    by_contra hne
    apply hf
    refine mem_biUnion.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hne⟩,
      mem_filter.mpr ⟨mem_univ _, fun t ↦ ?_⟩⟩
    have := congrArg (t ∈ ·) heq
    simpa [pat] using this
  have hvc : ∀ T : Finset (Fin r), #T = 4 → ∃ U ⊆ T, ∀ A ∈ S.image pat, A ∩ T ≠ U := by
    intro T hT
    let e : {x // x ∈ T} ≃ Fin 4 :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hT)
    obtain ⟨U₀, hmiss⟩ := affine_halfspace_r3_vc_dim_le_three
      (fun i ↦ a (f (e.symm i).1)) (fun i ↦ b (f (e.symm i).1))
    let U : Finset (Fin r) := T.filter (fun t ↦ ∃ ht : t ∈ T, e ⟨t, ht⟩ ∈ U₀)
    refine ⟨U, filter_subset _ _, fun A hA heq ↦ ?_⟩
    obtain ⟨z, _, rfl⟩ := mem_image.mp hA
    apply hmiss z
    intro i
    have htT : (e.symm i).1 ∈ T := (e.symm i).2
    have hmem := congrArg ((e.symm i).1 ∈ ·) heq
    simp only [mem_inter, pat, mem_filter, mem_univ, true_and, htT, and_true, U] at hmem
    rw [hmem]
    constructor
    · rintro ⟨_, hi⟩; simpa using hi
    · intro hi; simpa using hi
  have hss := sauer_shelah_dim3 hr_ge1 (S.image pat) hvc
  rw [card_image_of_injOn hinj] at hss
  omega

/-- **Low-Variation Cut Ordering via Recursive Nearest-Pair Insertion (Zero Graph Library).**
For any finite `S ⊆ ℝ³` of size `n ≥ 2` and any `M` affine halfspaces `H_j`, there exists a
bijection `ord : Fin n ≃ S` whose total cut-crossing variation satisfies
`∑ i : Fin (n - 1), #{j : Fin M | H_j(ord i) ≠ H_j(ord (i+1))} ≤ 20 * M * n^(2/3) * log (2 * n)`. -/
theorem cut_ordering_variation_le {M : ℕ} (a : Fin M → Fin 3 → ℝ) (b : Fin M → ℝ)
    (S : Finset (Fin 3 → ℝ)) (hn : 2 ≤ #S) :
    let d (p q : Fin 3 → ℝ) : ℕ :=
      #(Finset.univ.filter (fun j : Fin M ↦
        ¬(Halfspace3 (a j) (b j) p ↔ Halfspace3 (a j) (b j) q)))
    ∃ ord : Fin #S ≃ S,
      ((∑ i : Fin (#S - 1), d (ord ⟨i.val, by omega⟩).1 (ord ⟨i.val + 1, by omega⟩).1 : ℕ) : ℝ) ≤
        20 * (M : ℝ) * (#S : ℝ) ^ (2 / 3 : ℝ) * Real.log (2 * (#S : ℝ)) := by
  classical
  intro d
  -- First handle `M = 0` cleanly.
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · refine ⟨(S.equivFin).symm, ?_⟩
    simp [d]
  -- Triangle inequality for cut distance `d`.
  have htri (p q w : Fin 3 → ℝ) : d p w ≤ d p q + d q w := by
    have hsub : Finset.univ.filter (fun j : Fin M ↦
        ¬(Halfspace3 (a j) (b j) p ↔ Halfspace3 (a j) (b j) w)) ⊆
      Finset.univ.filter (fun j : Fin M ↦
        ¬(Halfspace3 (a j) (b j) p ↔ Halfspace3 (a j) (b j) q)) ∪
      Finset.univ.filter (fun j : Fin M ↦
        ¬(Halfspace3 (a j) (b j) q ↔ Halfspace3 (a j) (b j) w)) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
      tauto
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hsymm (p q : Fin 3 → ℝ) : d p q = d q p := by
    dsimp only [d]; congr 1; ext j; simp [iff_comm]
  -- Prove the sharper recursive sum bound `≤ M * (1 + ∑_{m=3}^n 12 * log m / m^(1/3))` by induction.
  have hrec : ∀ n : ℕ, 2 ≤ n → ∀ T : Finset (Fin 3 → ℝ), #T = n →
      ∃ ord : Fin n ≃ T,
        ((∑ i : Fin (n - 1), d (ord ⟨i.val, by omega⟩).1 (ord ⟨i.val + 1, by omega⟩).1 : ℕ) : ℝ) ≤
          (M : ℝ) * (1 + ∑ m ∈ Finset.Icc 3 n, 12 * Real.log (m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) := by
    intro n hn2
    induction n with
    | zero => omega
    | succ n ih =>
      intro T hT
      by_cases hn_eq : n = 1
      · subst hn_eq
        let e2 := (T.equivFinOfCardEq hT).symm
        refine ⟨e2, ?_⟩
        simp only [Finset.Icc_eq_empty (by omega : ¬(3 ≤ 2)), Finset.sum_empty, add_zero, mul_one]
        change ((∑ i : Fin 1, d (e2 ⟨i.val, by omega⟩).1 (e2 ⟨i.val + 1, by omega⟩).1 : ℕ) : ℝ) ≤ (M : ℝ)
        rw [Fin.sum_univ_one]
        have hd_le (p q : Fin 3 → ℝ) : d p q ≤ M := by
          calc d p q ≤ #(Finset.univ : Finset (Fin M)) := card_le_card (subset_univ _)
            _ = M := by simp
        exact_mod_cast hd_le _ _
      · have hn_ge2 : 2 ≤ n := by omega
        have hT_ge3 : 3 ≤ #T := by omega
        obtain ⟨p, hp, q, hq, hpq, hclose⟩ := exists_close_pair_halfspaces hM_pos a b hT_ge3
        set T' := T.erase p
        have hT'_card : #T' = n := by rw [card_erase_of_mem hp]; omega
        obtain ⟨ord', hord'⟩ := ih hn_ge2 T' hT'_card
        have hq' : q ∈ T' := mem_erase.mpr ⟨hpq.symm, hq⟩
        set pos : Fin n := ord'.symm ⟨q, hq'⟩
        have hpos_val : (ord' pos).1 = q := congrArg Subtype.val (ord'.apply_symm_apply ⟨q, hq'⟩)
        -- Insert `p` immediately after index `pos`!
        let insFun (i : Fin (n + 1)) : T :=
          if hi : i.val ≤ pos.val then
            ⟨(ord' ⟨i.val, by omega⟩).1, erase_subset _ _ (ord' ⟨i.val, by omega⟩).2⟩
          else if hi' : i.val = pos.val + 1 then
            ⟨p, hp⟩
          else
            ⟨(ord' ⟨i.val - 1, by omega⟩).1, erase_subset _ _ (ord' ⟨i.val - 1, by omega⟩).2⟩
        have hins_inj : Function.Injective insFun := by
          intro i₁ i₂ heq
          have hval := congrArg Subtype.val heq
          dsimp only [insFun] at hval
          have hnotp (j : Fin n) : (ord' j).1 ≠ p := fun h ↦ by
            have hmem : (ord' j).1 ∈ T.erase p := (ord' j).2
            rw [h] at hmem
            exact notMem_erase p T hmem
          split_ifs at hval with h1 h2 h3 h4 h5 h6 h7 h8
          · have hfeq := congrArg Fin.val (ord'.injective (Subtype.ext hval))
            dsimp only at hfeq; exact Fin.ext hfeq
          · exact absurd hval (hnotp _)
          · have hfeq := congrArg Fin.val (ord'.injective (Subtype.ext hval))
            dsimp only at hfeq; omega
          · exact absurd hval.symm (hnotp _)
          · exact Fin.ext (by omega)
          · exact absurd hval.symm (hnotp _)
          · have hfeq := congrArg Fin.val (ord'.injective (Subtype.ext hval))
            dsimp only at hfeq; omega
          · exact absurd hval (hnotp _)
          · have hfeq := congrArg Fin.val (ord'.injective (Subtype.ext hval))
            dsimp only at hfeq; omega
        have hins_bij : Function.Bijective insFun :=
          (Fintype.bijective_iff_injective_and_card insFun).mpr
            ⟨hins_inj, by rw [Fintype.card_fin, Fintype.card_coe, hT]⟩
        refine ⟨Equiv.ofBijective insFun hins_bij, ?_⟩
        -- Compare adjacent-step sum before and after inserting `p` after `q`: gain `≤ 2 * d p q`!
        have hcost : ∑ i : Fin n, d (insFun ⟨i.val, by omega⟩).1 (insFun ⟨i.val + 1, by omega⟩).1 ≤
            (∑ i : Fin (n - 1), d (ord' ⟨i.val, by omega⟩).1 (ord' ⟨i.val + 1, by omega⟩).1) +
            2 * d p q := by
          have hterm_le (i : Fin n) :
              (∀ (_hlt : i.val < pos.val),
                d (insFun ⟨i.val, by have := i.isLt; omega⟩).1 (insFun ⟨i.val + 1, by have := i.isLt; omega⟩).1 =
                d (ord' ⟨i.val, i.isLt⟩).1 (ord' ⟨i.val + 1, by have := pos.isLt; omega⟩).1) ∧
              (i.val = pos.val →
                d (insFun ⟨i.val, by have := i.isLt; omega⟩).1 (insFun ⟨i.val + 1, by have := i.isLt; omega⟩).1 = d q p) ∧
              (pos.val + 1 < i.val →
                d (insFun ⟨i.val, by have := i.isLt; omega⟩).1 (insFun ⟨i.val + 1, by have := i.isLt; omega⟩).1 =
                d (ord' ⟨i.val - 1, by have := i.isLt; omega⟩).1 (ord' ⟨i.val, i.isLt⟩).1) := by
            have hiLt := i.isLt
            refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
            · simp only [insFun, show i.val ≤ pos.val by omega, show i.val + 1 ≤ pos.val by omega,
                ↓reduceDIte]
            · simp only [insFun, show i.val ≤ pos.val by omega, show ¬(i.val + 1 ≤ pos.val) by omega,
                ↓reduceDIte]
              have heq1 : i.val + 1 = pos.val + 1 := by omega
              simp only [heq1, ↓reduceDIte]
              have : (⟨i.val, i.isLt⟩ : Fin n) = pos := Fin.ext heq
              rw [this, hpos_val]
            · simp only [insFun, show ¬(i.val ≤ pos.val) by omega,
                show ¬(i.val = pos.val + 1) by omega, show ¬(i.val + 1 ≤ pos.val) by omega,
                show ¬(i.val + 1 = pos.val + 1) by omega, ↓reduceDIte, Nat.add_sub_cancel]
          -- Split on whether `pos` is the last index (`pos.val = n - 1`) or has a successor `pos.val + 1 < n`.
          by_cases hlast : pos.val = n - 1
          · -- `p` is appended at the very end! Gain is only `d q p ≤ 2 * d p q`.
            have hsum_split : ∑ i : Fin n, d (insFun ⟨i.val, by omega⟩).1 (insFun ⟨i.val + 1, by omega⟩).1 =
                (∑ i : Fin (n - 1), d (insFun ⟨i.val, by omega⟩).1 (insFun ⟨i.val + 1, by omega⟩).1) +
                d (insFun ⟨n - 1, by omega⟩).1 (insFun ⟨n, by omega⟩).1 := by
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
              simpa [Nat.add_sub_cancel] using
                Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦
                  d (insFun ⟨i.val, by omega⟩).1 (insFun ⟨i.val + 1, by omega⟩).1)
            rw [hsum_split]
            have h1 : ∑ i : Fin (n - 1), d (insFun ⟨i.val, by omega⟩).1 (insFun ⟨i.val + 1, by omega⟩).1 =
                ∑ i : Fin (n - 1), d (ord' ⟨i.val, by omega⟩).1 (ord' ⟨i.val + 1, by omega⟩).1 :=
              Finset.sum_congr rfl fun i _ ↦ (hterm_le ⟨i.val, by have := i.isLt; omega⟩).1 (by dsimp; have := i.isLt; omega)
            have h2 : d (insFun ⟨n - 1, by omega⟩).1 (insFun ⟨n, by omega⟩).1 = d q p := by
              have := (hterm_le ⟨n - 1, by omega⟩).2.1 (by dsimp; omega)
              simpa [show n - 1 + 1 = n by omega] using this
            rw [h1, h2, hsymm q p]; omega
          · -- `pos` has a successor `w = ord' (pos + 1)`!
            have hpos_lt : pos.val < n - 1 := by have := pos.isLt; omega
            set pos1 : Fin (n - 1) := ⟨pos.val, hpos_lt⟩
            set pos_n : Fin n := ⟨pos.val, pos.isLt⟩
            set pos_n1 : Fin n := ⟨pos.val + 1, by omega⟩
            have hmid : d (insFun ⟨pos.val, by omega⟩).1 (insFun ⟨pos.val + 1, by omega⟩).1 +
                d (insFun ⟨pos.val + 1, by omega⟩).1 (insFun ⟨pos.val + 2, by omega⟩).1 ≤
                d (ord' ⟨pos.val, by omega⟩).1 (ord' ⟨pos.val + 1, by omega⟩).1 + 2 * d p q := by
              have ha := (hterm_le pos_n).2.1 rfl
              have hb : d (insFun ⟨pos.val + 1, by omega⟩).1 (insFun ⟨pos.val + 2, by omega⟩).1 =
                  d p (ord' ⟨pos.val + 1, by omega⟩).1 := by
                simp only [insFun, show ¬(pos.val + 1 ≤ pos.val) by omega,
                  show ¬(pos.val + 2 ≤ pos.val) by omega, show ¬(pos.val + 2 = pos.val + 1) by omega,
                  ↓reduceDIte, show pos.val + 2 - 1 = pos.val + 1 by omega]
              have hq_eq : (ord' ⟨pos.val, by omega⟩).1 = q := by
                have : (⟨pos.val, by omega⟩ : Fin n) = pos := Fin.ext rfl
                rw [this, hpos_val]
              have htr := htri p q (ord' ⟨pos.val + 1, by omega⟩).1
              dsimp only [pos_n] at ha
              rw [ha, hb, hq_eq, hsymm q p]; omega
            -- Biject remaining indices of `Fin n \ {pos_n, pos_n1}` with `Fin (n - 1) \ {pos1}`.
            have hrest :
                ∑ i ∈ (Finset.univ.erase pos_n).erase pos_n1,
                  d (insFun ⟨i.val, by omega⟩).1 (insFun ⟨i.val + 1, by omega⟩).1 =
                ∑ i ∈ Finset.univ.erase pos1,
                  d (ord' ⟨i.val, by omega⟩).1 (ord' ⟨i.val + 1, by omega⟩).1 := by
              refine Finset.sum_bij (fun i hi ↦
                  if hlt : i.val < pos.val then ⟨i.val, by omega⟩
                  else ⟨i.val - 1, by
                    have hiLt := i.isLt
                    have hne0 : i ≠ pos_n := (mem_erase.mp (mem_erase.mp hi).2).1
                    have hv0 : i.val ≠ pos.val := fun h ↦ hne0 (Fin.ext h)
                    omega⟩)
                ?_ ?_ ?_ ?_
              · intro i hi
                have hiLt := i.isLt
                have hne1 : i ≠ pos_n1 := (mem_erase.mp hi).1
                have hne0 : i ≠ pos_n := (mem_erase.mp (mem_erase.mp hi).2).1
                have hv0 : i.val ≠ pos.val := fun h ↦ hne0 (Fin.ext h)
                have hv1 : i.val ≠ pos.val + 1 := fun h ↦ hne1 (Fin.ext h)
                split_ifs with hlt
                · exact mem_erase.mpr ⟨fun h ↦ hv0 (by simpa [pos1] using congrArg Fin.val h), mem_univ _⟩
                · exact mem_erase.mpr ⟨fun h ↦ hv1 (by have := congrArg Fin.val h; dsimp [pos1] at this; omega), mem_univ _⟩
              · intro i₁ h₁ i₂ h₂ heq
                have hi1 := i₁.isLt; have hi2 := i₂.isLt
                have hv₁0 : i₁.val ≠ pos.val := fun h ↦ (mem_erase.mp (mem_erase.mp h₁).2).1 (Fin.ext h)
                have hv₁1 : i₁.val ≠ pos.val + 1 := fun h ↦ (mem_erase.mp h₁).1 (Fin.ext h)
                have hv₂0 : i₂.val ≠ pos.val := fun h ↦ (mem_erase.mp (mem_erase.mp h₂).2).1 (Fin.ext h)
                have hv₂1 : i₂.val ≠ pos.val + 1 := fun h ↦ (mem_erase.mp h₂).1 (Fin.ext h)
                split_ifs at heq with hlt1 hlt2 hlt2'
                · exact Fin.ext (by simpa using congrArg Fin.val heq)
                · have := congrArg Fin.val heq; dsimp at this; omega
                · have := congrArg Fin.val heq; dsimp at this; omega
                · have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
              · intro j hj
                have hjLt := j.isLt
                have hv : j.val ≠ pos.val := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
                by_cases hlt : j.val < pos.val
                · refine ⟨⟨j.val, by omega⟩, mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [pos_n1] at this; omega,
                    mem_erase.mpr ⟨fun h ↦ hv (by simpa [pos_n] using congrArg Fin.val h), mem_univ _⟩⟩, ?_⟩
                  simp [hlt]
                · refine ⟨⟨j.val + 1, by omega⟩, mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [pos_n1] at this; omega,
                    mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [pos_n] at this; omega, mem_univ _⟩⟩, ?_⟩
                  simp [show ¬(j.val + 1 < pos.val) by omega]
              · intro i hi
                have hiLt := i.isLt
                have hv0 : i.val ≠ pos.val := fun h ↦ (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext h)
                have hv1 : i.val ≠ pos.val + 1 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
                split_ifs with hlt
                · exact (hterm_le i).1 hlt
                · have hgt : pos.val + 1 < i.val := by omega
                  simpa [show i.val - 1 + 1 = i.val by omega] using (hterm_le i).2.2 hgt
            have hne_pos : pos_n1 ≠ pos_n := fun h ↦ by have := congrArg Fin.val h; dsimp [pos_n, pos_n1] at this; omega
            have hlhs_eq : ∑ i : Fin n, d (insFun ⟨i.val, by omega⟩).1 (insFun ⟨i.val + 1, by omega⟩).1 =
                (∑ i ∈ (Finset.univ.erase pos_n).erase pos_n1,
                  d (insFun ⟨i.val, by omega⟩).1 (insFun ⟨i.val + 1, by omega⟩).1) +
                (d (insFun ⟨pos.val, by omega⟩).1 (insFun ⟨pos.val + 1, by omega⟩).1 +
                 d (insFun ⟨pos.val + 1, by omega⟩).1 (insFun ⟨pos.val + 2, by omega⟩).1) := by
              rw [← Finset.add_sum_erase _ _ (mem_univ pos_n),
                ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne_pos, mem_univ pos_n1⟩)]
              dsimp only [pos_n, pos_n1]; ring
            have hrhs_eq : ∑ i : Fin (n - 1), d (ord' ⟨i.val, by omega⟩).1 (ord' ⟨i.val + 1, by omega⟩).1 =
                (∑ i ∈ Finset.univ.erase pos1,
                  d (ord' ⟨i.val, by omega⟩).1 (ord' ⟨i.val + 1, by omega⟩).1) +
                d (ord' ⟨pos.val, by omega⟩).1 (ord' ⟨pos.val + 1, by omega⟩).1 := by
              rw [← Finset.add_sum_erase _ _ (mem_univ pos1)]
              dsimp only [pos1]; ring
            rw [hlhs_eq, hrhs_eq, hrest]; omega
        -- Combine `hcost`, `hord'`, and `hclose`.
        have hcost_r : ((∑ i : Fin n, d (insFun ⟨i.val, by omega⟩).1 (insFun ⟨i.val + 1, by omega⟩).1 : ℕ) : ℝ) ≤
            ((∑ i : Fin (n - 1), d (ord' ⟨i.val, by omega⟩).1 (ord' ⟨i.val + 1, by omega⟩).1 : ℕ) : ℝ) +
            2 * (d p q : ℝ) := by exact_mod_cast hcost
        have hIcc : ∑ m ∈ Finset.Icc 3 (n + 1), 12 * Real.log (m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ) =
            (∑ m ∈ Finset.Icc 3 n, 12 * Real.log (m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) +
            12 * Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
          have : Finset.Icc 3 (n + 1) = insert (n + 1) (Finset.Icc 3 n) := by
            ext k; simp only [mem_Icc, mem_insert]; omega
          rw [this, Finset.sum_insert (by simp)]
          ring
        have hd_bound : 2 * (d p q : ℝ) ≤
            (M : ℝ) * (12 * Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by
          have hclose' : (d p q : ℝ) ≤
              6 * Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) := by
            simpa only [d, hT] using hclose
          calc 2 * (d p q : ℝ)
              ≤ 2 * (6 * Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ)) := by
                linarith only [hclose']
            _ = (M : ℝ) * (12 * Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by ring
        simp only [Equiv.ofBijective_apply]
        change ((∑ i : Fin n, d (insFun ⟨i.val, by omega⟩).1 (insFun ⟨i.val + 1, by omega⟩).1 : ℕ) : ℝ) ≤ _
        rw [hIcc]
        have hmul_rhs : (M : ℝ) * (1 + ((∑ m ∈ Finset.Icc 3 n, 12 * Real.log (m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) +
            12 * Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))) =
          (M : ℝ) * (1 + ∑ m ∈ Finset.Icc 3 n, 12 * Real.log (m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) +
          (M : ℝ) * (12 * Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by ring
        rw [hmul_rhs]
        linarith only [hcost_r, hord', hd_bound]
  obtain ⟨ord, hord⟩ := hrec (#S) hn S rfl
  refine ⟨ord, hord.trans ?_⟩
  -- Telescope `∑_{m=3}^n m^(-1/3) ≤ (3/2) * n^(2/3)`!
  have hsum_le : ∑ m ∈ Finset.Icc 3 #S, 12 * Real.log (m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ) ≤
      18 * (#S : ℝ) ^ (2 / 3 : ℝ) * Real.log (2 * (#S : ℝ)) := by
    have hlog_le (m : ℕ) (hm : m ∈ Finset.Icc 3 #S) :
        Real.log (m : ℝ) ≤ Real.log (2 * (#S : ℝ)) := by
      have hm1 : 1 ≤ m := by have := (mem_Icc.mp hm).1; omega
      have hmn : m ≤ #S := (mem_Icc.mp hm).2
      exact Real.log_le_log (by exact_mod_cast hm1) (by
        have : (m : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hmn
        linarith)
    have htele : ∑ m ∈ Finset.Icc 1 #S, (m : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        (3 / 2 : ℝ) * (#S : ℝ) ^ (2 / 3 : ℝ) := by
      have hsub := Finset.sum_le_sum (s := Finset.Icc 1 #S) fun m hm ↦
        rpow_neg_one_third_le_diff m (mem_Icc.mp hm).1
      rw [← Finset.mul_sum] at hsub
      have ht : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N,
          ((m : ℝ) ^ (2 / 3 : ℝ) - ((m - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) = (N : ℝ) ^ (2 / 3 : ℝ) := by
        intro N
        induction N with
        | zero => simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
        | succ N ih =>
          have : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
            ext k; simp only [mem_Icc, mem_insert]; omega
          rw [this, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
          ring
      rw [ht #S] at hsub
      exact hsub
    have hIcc_sub : Finset.Icc 3 #S ⊆ Finset.Icc 1 #S := by
      intro m hm; rw [mem_Icc] at hm ⊢; omega
    have hlog_nn : 0 ≤ Real.log (2 * (#S : ℝ)) :=
      Real.log_nonneg (by
        have h2S : (2 : ℝ) ≤ #S := by exact_mod_cast hn
        linarith)
    calc ∑ m ∈ Finset.Icc 3 #S, 12 * Real.log (m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)
        ≤ ∑ m ∈ Finset.Icc 3 #S, 12 * Real.log (2 * (#S : ℝ)) * (m : ℝ) ^ (-(1 / 3 : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg m)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog_le m hm) (by norm_num))
            (Real.rpow_nonneg (Nat.cast_nonneg m) _)
      _ = 12 * Real.log (2 * (#S : ℝ)) * ∑ m ∈ Finset.Icc 3 #S, (m : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 12 * Real.log (2 * (#S : ℝ)) * ∑ m ∈ Finset.Icc 1 #S, (m : ℝ) ^ (-(1 / 3 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (by positivity)
      _ ≤ 12 * Real.log (2 * (#S : ℝ)) * ((3 / 2 : ℝ) * (#S : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
      _ = 18 * (#S : ℝ) ^ (2 / 3 : ℝ) * Real.log (2 * (#S : ℝ)) := by ring
  have h1_le : (1 : ℝ) ≤ 2 * (#S : ℝ) ^ (2 / 3 : ℝ) * Real.log (2 * (#S : ℝ)) := by
    have h2n : (4 : ℝ) ≤ 2 * (#S : ℝ) := by
      have h2S : (2 : ℝ) ≤ #S := by exact_mod_cast hn
      linarith
    have hlog_ge : (1 : ℝ) ≤ Real.log (2 * (#S : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    have hrpow_ge : (1 : ℝ) ≤ (#S : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ #S by omega)) (by norm_num)
    nlinarith
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

/-- Helper: distinct image size of `f : Fin L → α` (`L ≥ 1`) is at most `1` plus adjacent transitions. -/
private theorem card_image_fin_le_one_add_transitions {α : Type} [DecidableEq α]
    {L : ℕ} (hL : 0 < L) (f : Fin L → α) :
    #(Finset.univ.image f) ≤
      1 + #(Finset.univ.filter (fun s : Fin (L - 1) ↦
        f ⟨s.val, by omega⟩ ≠ f ⟨s.val + 1, by omega⟩)) := by
  have hpref : ∀ k : ℕ, (hk : k < L) →
      #((Finset.univ.filter (fun j : Fin L ↦ j.val ≤ k)).image f) ≤
        1 + #(Finset.univ.filter (fun s : Fin (L - 1) ↦
          s.val < k ∧ f ⟨s.val, by omega⟩ ≠ f ⟨s.val + 1, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hset : Finset.univ.filter (fun j : Fin L ↦ j.val ≤ 0) = {⟨0, hk⟩} := by
        ext j; simp [Fin.ext_iff]
      rw [hset, image_singleton, card_singleton]
      omega
    | succ k ih =>
      intro hk
      have hk' : k < L := by omega
      have hsplit : Finset.univ.filter (fun j : Fin L ↦ j.val ≤ k + 1) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin L ↦ j.val ≤ k)) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hsplit, image_insert]
      set s_k : Fin (L - 1) := ⟨k, by omega⟩
      have htrans : Finset.univ.filter (fun s : Fin (L - 1) ↦
          s.val < k + 1 ∧ f ⟨s.val, by omega⟩ ≠ f ⟨s.val + 1, by omega⟩) =
        (if f ⟨k, hk'⟩ ≠ f ⟨k + 1, hk⟩ then {s_k} else ∅) ∪
        Finset.univ.filter (fun s : Fin (L - 1) ↦
          s.val < k ∧ f ⟨s.val, by omega⟩ ≠ f ⟨s.val + 1, by omega⟩) := by
        ext s
        have hsLt := s.isLt
        simp only [mem_filter, mem_univ, true_and, mem_union]
        by_cases hne0 : f ⟨k, hk'⟩ ≠ f ⟨k + 1, hk⟩
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hne0).elim)]
          simp only [mem_singleton]
          constructor
          · rintro ⟨hlt, hne⟩
            by_cases hsk : s.val = k
            · left; exact Fin.ext hsk
            · right; exact ⟨by omega, hne⟩
          · rintro (rfl | ⟨hlt, hne⟩)
            · exact ⟨by dsimp [s_k]; omega, hne0⟩
            · exact ⟨by omega, hne⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim)]
          simp only [notMem_empty, false_or]
          constructor
          · rintro ⟨hlt, hne⟩
            refine ⟨?_, hne⟩
            by_contra hge
            have hsk : s.val = k := by omega
            have h1 : (⟨s.val, by omega⟩ : Fin L) = ⟨k, hk'⟩ := Fin.ext hsk
            have h2 : (⟨s.val + 1, by omega⟩ : Fin L) = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2] at hne
            exact hne0 hne
          · rintro ⟨hlt, hne⟩; exact ⟨by omega, hne⟩
      by_cases hsame : f ⟨k, hk'⟩ = f ⟨k + 1, hk⟩
      · have hmem : f ⟨k + 1, hk⟩ ∈
            (Finset.univ.filter (fun j : Fin L ↦ j.val ≤ k)).image f :=
          mem_image.mpr ⟨⟨k, hk'⟩, mem_filter.mpr ⟨mem_univ _, le_rfl⟩, hsame⟩
        have hnotne : ¬(f ⟨k, hk'⟩ ≠ f ⟨k + 1, hk⟩) := not_not.mpr hsame
        rw [insert_eq_of_mem hmem, htrans, ite_eq_right_iff.mpr (fun h ↦ (hnotne h).elim), empty_union]
        exact ih hk'
      · have hnot_mem : s_k ∉ Finset.univ.filter (fun s : Fin (L - 1) ↦
            s.val < k ∧ f ⟨s.val, by omega⟩ ≠ f ⟨s.val + 1, by omega⟩) := by
          intro hm; have := (mem_filter.mp hm).2.1; dsimp [s_k] at this; omega
        rw [htrans, ite_eq_left_iff.mpr (fun h ↦ (h hsame).elim), singleton_union,
          card_insert_of_notMem hnot_mem]
        have hih := ih hk'
        have hins := card_insert_le (f ⟨k + 1, hk⟩) ((Finset.univ.filter (fun j : Fin L ↦ j.val ≤ k)).image f)
        omega
  have hfull := hpref (L - 1) (by omega)
  have h1 : Finset.univ.filter (fun j : Fin L ↦ j.val ≤ L - 1) = Finset.univ := by
    ext j; simp only [mem_filter, mem_univ, true_and, iff_true]; have := j.isLt; omega
  have h2 : Finset.univ.filter (fun s : Fin (L - 1) ↦
      s.val < L - 1 ∧ f ⟨s.val, by omega⟩ ≠ f ⟨s.val + 1, by omega⟩) =
    Finset.univ.filter (fun s : Fin (L - 1) ↦
      f ⟨s.val, by omega⟩ ≠ f ⟨s.val + 1, by omega⟩) := by
    ext s; simp
  rwa [h1, h2] at hfull

/-- Helper: a monotone sequence `g : Fin L → Fin m` has at most `m - 1` strict jumps. -/
private theorem card_strict_jumps_mono_le {L m : ℕ} (g : Fin L → Fin m)
    (hmono : ∀ i j : Fin L, i ≤ j → (g i).val ≤ (g j).val) :
    #(Finset.univ.filter (fun s : Fin (L - 1) ↦
      g ⟨s.val, by omega⟩ ≠ g ⟨s.val + 1, by omega⟩)) ≤ m - 1 := by
  set J := Finset.univ.filter (fun s : Fin (L - 1) ↦
    g ⟨s.val, by omega⟩ ≠ g ⟨s.val + 1, by omega⟩)
  have hlt_of_mem (s : Fin (L - 1)) (hs : s ∈ J) :
      (g ⟨s.val, by omega⟩).val < (g ⟨s.val + 1, by omega⟩).val :=
    lt_of_le_of_ne (hmono _ _ (by show s.val ≤ s.val + 1; omega))
      (fun h ↦ (mem_filter.mp hs).2 (Fin.ext h))
  have hmaps : ∀ s ∈ J, (g ⟨s.val, by omega⟩).val ∈ Finset.range (m - 1) := by
    intro s hs
    have hlt := hlt_of_mem s hs
    have hbound := (g ⟨s.val + 1, by omega⟩).isLt
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun s : Fin (L - 1) ↦ (g ⟨s.val, by omega⟩).val) J := by
    intro s₁ h1 s₂ h2 heq
    dsimp only at heq
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have hstep1 := hlt_of_mem s₁ h1
      have hstep2 := hmono ⟨s₁.val + 1, by omega⟩ ⟨s₂.val, by omega⟩ (by show s₁.val + 1 ≤ s₂.val; exact hlt)
      omega
    · rfl
    · have hstep1 := hlt_of_mem s₂ h2
      have hstep2 := hmono ⟨s₂.val + 1, by omega⟩ ⟨s₁.val, by omega⟩ (by show s₂.val + 1 ≤ s₁.val; exact hgt)
      omega
  calc #J ≤ #(Finset.range (m - 1)) := card_le_card_of_injOn _ hmaps hinj
    _ = m - 1 := card_range _

/-- Helper: analytic closure turning the VC-grid inequality into the `13/6` product bound. -/
private theorem complex_vc_analytic_closure {nN QN V : ℕ} (hn2 : 2 ≤ nN)
    {L : ℝ} (hL_ge : (1 / 2 : ℝ) < L)
    (hgrid : nN * nN * nN ≤
      QN * ((nN + (⌊(nN : ℝ) ^ (1 / 6 : ℝ) / Real.sqrt (40 * L)⌋₊ + 1) - 1) /
            (⌊(nN : ℝ) ^ (1 / 6 : ℝ) / Real.sqrt (40 * L)⌋₊ + 1)) +
      V +
      nN * nN * (⌊(nN : ℝ) ^ (1 / 6 : ℝ) / Real.sqrt (40 * L)⌋₊) *
        (⌊Real.sqrt (10 * L) * (nN : ℝ) ^ (5 / 6 : ℝ)⌋₊))
    (hvar : (V : ℝ) ≤
      20 * ((QN : ℝ) * (((nN + (⌊Real.sqrt (10 * L) * (nN : ℝ) ^ (5 / 6 : ℝ)⌋₊ + 1) - 1) /
          (⌊Real.sqrt (10 * L) * (nN : ℝ) ^ (5 / 6 : ℝ)⌋₊ + 1) - 1 : ℕ) : ℝ)) *
        (nN : ℝ) ^ (2 / 3 : ℝ) * L) :
    (1 / 30 : ℝ) * (nN : ℝ) ^ (13 / 6 : ℝ) / Real.sqrt L ≤ (QN : ℝ) := by
  set n : ℝ := (nN : ℝ)
  set Q : ℝ := (QN : ℝ)
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; exact_mod_cast (show 0 < nN by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (show 1 ≤ nN by omega)
  have hL_pos : 0 < L := by linarith only [hL_ge]
  set a_par : ℝ := n ^ (1 / 6 : ℝ) / Real.sqrt (40 * L)
  set b_par : ℝ := Real.sqrt (10 * L) * n ^ (5 / 6 : ℝ)
  have ha_pos : 0 < a_par :=
    div_pos (Real.rpow_pos_of_pos hn_pos _) (Real.sqrt_pos.mpr (mul_pos (by norm_num) hL_pos))
  have hb_pos : 0 < b_par :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) hL_pos)) (Real.rpow_pos_of_pos hn_pos _)
  set kx : ℕ := ⌊a_par⌋₊ + 1
  set ky : ℕ := ⌊b_par⌋₊ + 1
  set mx : ℕ := (nN + kx - 1) / kx
  set my : ℕ := (nN + ky - 1) / ky
  have hkx_sub : ((⌊a_par⌋₊ : ℕ) : ℝ) ≤ a_par := Nat.floor_le ha_pos.le
  have hky_sub : ((⌊b_par⌋₊ : ℕ) : ℝ) ≤ b_par := Nat.floor_le hb_pos.le
  have hkx_gt : a_par < (kx : ℝ) := by simpa [kx] using Nat.lt_floor_add_one a_par
  have hky_gt : b_par < (ky : ℝ) := by simpa [ky] using Nat.lt_floor_add_one b_par
  have hab_prod : a_par * b_par = n / 2 := by
    dsimp only [a_par, b_par]
    have h40 : Real.sqrt (40 * L) = 2 * Real.sqrt (10 * L) := by
      rw [show (40 : ℝ) * L = 4 * (10 * L) by ring, Real.sqrt_mul (by norm_num)]
      norm_num
    rw [h40]
    have hpow : n ^ (1 / 6 : ℝ) * n ^ (5 / 6 : ℝ) = n := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hsne : Real.sqrt (10 * L) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) hL_pos)).ne'
    calc n ^ (1 / 6 : ℝ) / (2 * Real.sqrt (10 * L)) * (Real.sqrt (10 * L) * n ^ (5 / 6 : ℝ))
        = (n ^ (1 / 6 : ℝ) * n ^ (5 / 6 : ℝ)) / 2 := by field_simp [hsne]
      _ = n / 2 := by rw [hpow]
  have hk_prod : ((⌊a_par⌋₊ : ℕ) : ℝ) * ((⌊b_par⌋₊ : ℕ) : ℝ) ≤ n / 2 :=
    (mul_le_mul hkx_sub hky_sub (Nat.cast_nonneg _) ha_pos.le).trans hab_prod.le
  have hmx_le : (mx : ℝ) ≤ Real.sqrt (40 * L) * n ^ (5 / 6 : ℝ) + 1 := by
    have hnat : mx * kx ≤ nN + kx := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have hreal : (mx : ℝ) * (kx : ℝ) ≤ n + (kx : ℝ) := by dsimp only [n]; exact_mod_cast hnat
    have hkx_rpos : (0 : ℝ) < kx := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h1 : (mx : ℝ) ≤ n / (kx : ℝ) + 1 := by
      rw [div_add_one hkx_rpos.ne', le_div_iff₀ hkx_rpos]; exact hreal
    have h2 : n / (kx : ℝ) ≤ n / a_par :=
      div_le_div_of_nonneg_left hn_pos.le ha_pos hkx_gt.le
    have h3 : n / a_par = Real.sqrt (40 * L) * n ^ (5 / 6 : ℝ) := by
      dsimp only [a_par]
      rw [div_div_eq_mul_div, mul_comm, div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne']
      rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
    linarith only [h1, h2, h3]
  have hmy_sub_le : ((my - 1 : ℕ) : ℝ) ≤ n ^ (1 / 6 : ℝ) / Real.sqrt (10 * L) := by
    have hnat : (my - 1) * ky ≤ nN := by
      have h1 : my * ky ≤ nN + ky - 1 := Nat.div_mul_le_self _ _
      have h2 : (my - 1) * ky = my * ky - ky := by rw [Nat.sub_mul, one_mul]
      omega
    have hreal : ((my - 1 : ℕ) : ℝ) * (ky : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hnat
    have hky_rpos : (0 : ℝ) < ky := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h1 : ((my - 1 : ℕ) : ℝ) ≤ n / (ky : ℝ) := (le_div_iff₀ hky_rpos).mpr hreal
    have h2 : n / (ky : ℝ) ≤ n / b_par :=
      div_le_div_of_nonneg_left hn_pos.le hb_pos hky_gt.le
    have h3 : n / b_par = n ^ (1 / 6 : ℝ) / Real.sqrt (10 * L) := by
      dsimp only [b_par]
      rw [div_eq_div_iff hb_pos.ne' (Real.sqrt_pos.mpr (mul_pos (by norm_num) hL_pos)).ne']
      have hpow : n ^ (1 / 6 : ℝ) * n ^ (5 / 6 : ℝ) = n := by
        rw [← Real.rpow_add hn_pos]; norm_num
      linear_combination -Real.sqrt (10 * L) * hpow
    linarith only [h1, h2, h3]
  have hterm_comb : (mx : ℝ) + 20 * ((my - 1 : ℕ) : ℝ) * n ^ (2 / 3 : ℝ) * L ≤
      15 * Real.sqrt L * n ^ (5 / 6 : ℝ) := by
    have h20 : 20 * ((my - 1 : ℕ) : ℝ) * n ^ (2 / 3 : ℝ) * L ≤
        Real.sqrt (40 * L) * n ^ (5 / 6 : ℝ) := by
      calc 20 * ((my - 1 : ℕ) : ℝ) * n ^ (2 / 3 : ℝ) * L
          ≤ 20 * (n ^ (1 / 6 : ℝ) / Real.sqrt (10 * L)) * n ^ (2 / 3 : ℝ) * L :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmy_sub_le (by norm_num))
                (Real.rpow_nonneg hn_pos.le _))
              hL_pos.le
        _ = (20 * L / Real.sqrt (10 * L)) * (n ^ (1 / 6 : ℝ) * n ^ (2 / 3 : ℝ)) := by ring
        _ = Real.sqrt (40 * L) * n ^ (5 / 6 : ℝ) := by
            have hpow : n ^ (1 / 6 : ℝ) * n ^ (2 / 3 : ℝ) = n ^ (5 / 6 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            have hcoef : 20 * L / Real.sqrt (10 * L) = Real.sqrt (40 * L) := by
              rw [div_eq_iff (Real.sqrt_pos.mpr (mul_pos (by norm_num) hL_pos)).ne',
                ← Real.sqrt_mul (mul_nonneg (by norm_num) hL_pos.le)]
              have : (40 : ℝ) * L * (10 * L) = (20 * L) ^ 2 := by ring
              rw [this, Real.sqrt_sq (mul_nonneg (by norm_num) hL_pos.le)]
            rw [hpow, hcoef]
    have h2sqrt40 : 2 * Real.sqrt (40 * L) ≤ 13 * Real.sqrt L := by
      rw [Real.sqrt_mul (by norm_num)]
      have h40 : 2 * Real.sqrt 40 ≤ 13 := by
        have hsq : (2 * Real.sqrt 40) ^ 2 = 160 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [hsq, Real.sqrt_nonneg 40]
      calc 2 * (Real.sqrt 40 * Real.sqrt L)
          = (2 * Real.sqrt 40) * Real.sqrt L := by ring
        _ ≤ 13 * Real.sqrt L := mul_le_mul_of_nonneg_right h40 (Real.sqrt_nonneg L)
    have h1_le_2 : (1 : ℝ) ≤ 2 * Real.sqrt L * n ^ (5 / 6 : ℝ) := by
      have hsqrtL : (1 / 2 : ℝ) ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by norm_num) hL_pos.le]; norm_num; linarith only [hL_ge]
      have hn56 : (1 : ℝ) ≤ n ^ (5 / 6 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith only [hsqrtL, hn56]
    have h2sqrt_n : 2 * Real.sqrt (40 * L) * n ^ (5 / 6 : ℝ) ≤ 13 * Real.sqrt L * n ^ (5 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_right h2sqrt40 (Real.rpow_nonneg hn_pos.le _)
    linarith only [hmx_le, h20, h2sqrt_n, h1_le_2]
  have hcast : n ^ 3 ≤ Q * (mx : ℝ) + (V : ℝ) +
      n ^ 2 * ((⌊a_par⌋₊ : ℕ) : ℝ) * ((⌊b_par⌋₊ : ℕ) : ℝ) := by
    have h0 : ((nN * nN * nN : ℕ) : ℝ) ≤
        ((QN * mx + V + nN * nN * ⌊a_par⌋₊ * ⌊b_par⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hgrid
    repeat rw [Nat.cast_add] at h0
    repeat rw [Nat.cast_mul] at h0
    have hpow3 : (nN : ℝ) * (nN : ℝ) * (nN : ℝ) = n ^ 3 := by dsimp only [n]; ring
    have hpow2 : (nN : ℝ) * (nN : ℝ) = n ^ 2 := by dsimp only [n]; ring
    rw [hpow3, hpow2] at h0
    exact h0
  have h3 : n ^ 2 * ((⌊a_par⌋₊ : ℕ) : ℝ) * ((⌊b_par⌋₊ : ℕ) : ℝ) ≤ n ^ 2 * (n / 2) := by
    calc n ^ 2 * ((⌊a_par⌋₊ : ℕ) : ℝ) * ((⌊b_par⌋₊ : ℕ) : ℝ)
        = n ^ 2 * (((⌊a_par⌋₊ : ℕ) : ℝ) * ((⌊b_par⌋₊ : ℕ) : ℝ)) := by ring
      _ ≤ n ^ 2 * (n / 2) := mul_le_mul_of_nonneg_left hk_prod (sq_nonneg n)
  have hvar' : (V : ℝ) ≤ Q * (20 * ((my - 1 : ℕ) : ℝ) * n ^ (2 / 3 : ℝ) * L) := by
    calc (V : ℝ) ≤ 20 * (Q * ((my - 1 : ℕ) : ℝ)) * n ^ (2 / 3 : ℝ) * L := hvar
      _ = Q * (20 * ((my - 1 : ℕ) : ℝ) * n ^ (2 / 3 : ℝ) * L) := by ring
  have hgrid_r : n ^ 3 ≤ Q * ((mx : ℝ) + 20 * ((my - 1 : ℕ) : ℝ) * n ^ (2 / 3 : ℝ) * L) +
      n ^ 2 * (n / 2) := by
    calc n ^ 3
        ≤ Q * (mx : ℝ) + (V : ℝ) + n ^ 2 * ((⌊a_par⌋₊ : ℕ) : ℝ) * ((⌊b_par⌋₊ : ℕ) : ℝ) := hcast
      _ ≤ Q * (mx : ℝ) + Q * (20 * ((my - 1 : ℕ) : ℝ) * n ^ (2 / 3 : ℝ) * L) + n ^ 2 * (n / 2) :=
          add_le_add (add_le_add (le_refl _) hvar') h3
      _ = Q * ((mx : ℝ) + 20 * ((my - 1 : ℕ) : ℝ) * n ^ (2 / 3 : ℝ) * L) + n ^ 2 * (n / 2) := by ring
  have hQ_step : n ^ 3 / 2 ≤ Q * (15 * Real.sqrt L * n ^ (5 / 6 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hterm_comb (Nat.cast_nonneg QN)
    linarith only [hgrid_r, hmul]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hL_pos)]
  have hpow : n ^ (13 / 6 : ℝ) * n ^ (5 / 6 : ℝ) = n ^ 3 := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hden_pos : 0 < 30 * n ^ (5 / 6 : ℝ) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _)
  have hmul_lhs : (1 / 30 : ℝ) * n ^ (13 / 6 : ℝ) * (30 * n ^ (5 / 6 : ℝ)) = n ^ 3 := by
    calc (1 / 30 : ℝ) * n ^ (13 / 6 : ℝ) * (30 * n ^ (5 / 6 : ℝ))
        = n ^ (13 / 6 : ℝ) * n ^ (5 / 6 : ℝ) := by ring
      _ = n ^ 3 := hpow
  have hmul_rhs : Q * Real.sqrt L * (30 * n ^ (5 / 6 : ℝ)) =
      2 * (Q * (15 * Real.sqrt L * n ^ (5 / 6 : ℝ))) := by ring
  have hmul_ineq : (1 / 30 : ℝ) * n ^ (13 / 6 : ℝ) * (30 * n ^ (5 / 6 : ℝ)) ≤
      Q * Real.sqrt L * (30 * n ^ (5 / 6 : ℝ)) := by
    rw [hmul_lhs, hmul_rhs]; linarith only [hQ_step]
  exact le_of_mul_le_mul_right hmul_ineq hden_pos

/-- **Pillar 2A — Topology-Free Complex Unilateral `13/12 - o(1)` Expansion.**
For EVERY `u ∈ ℂ \ {0, 1}` and EVERY finite set `A ⊆ ℂ` with trimmed subset
`A' = ((A.erase 0).erase (-1)).erase (-u)`, `Y' = φ_u(A')`, `n = #A' ≥ 1`:
- `(1 / 30 : ℝ) * n ^ (13 / 6 : ℝ) / √(log (2 * n)) ≤ #(A' * A') * #(Y' * Y')`;
- `(1 / 6 : ℝ) * n ^ (13 / 12 : ℝ) / (log (2 * n)) ^ (1 / 4 : ℝ) ≤ max #(A' * A') #(Y' * Y')`.
All constants are absolute and uniform in `u ∈ ℂ \ {0, 1}`. -/
theorem case4_complex_unilateral_thirteen_twelfths {u : ℂ} (hu1 : u ≠ 1) (A : Finset ℂ)
    (hn : 1 ≤ #(((A.erase 0).erase (-1)).erase (-u))) :
    let A' := ((A.erase 0).erase (-1)).erase (-u)
    let Y' := A'.image (phiU u)
    let n : ℝ := #A'
    (1 / 30 : ℝ) * n ^ (13 / 6 : ℝ) / Real.sqrt (Real.log (2 * n)) ≤
      (#(A' * A') : ℝ) * #(Y' * Y') ∧
    (1 / 6 : ℝ) * n ^ (13 / 12 : ℝ) / (Real.log (2 * n)) ^ (1 / 4 : ℝ) ≤
      max (#(A' * A') : ℝ) #(Y' * Y') := by
  classical
  intro A' Y' n
  have hA0 : 0 ∉ A' := fun h ↦ (notMem_erase 0 A)
    (erase_subset (-1) _ (erase_subset (-u) _ h))
  have hA1 : (-1 : ℂ) ∉ A' := fun h ↦ (notMem_erase (-1) (A.erase 0)) (erase_subset (-u) _ h)
  have hAu : (-u : ℂ) ∉ A' := notMem_erase (-u) _
  have hY0 : 0 ∉ Y' := by
    intro h0; obtain ⟨a, ha, heq⟩ := mem_image.mp h0
    have ha1 : a + 1 ≠ 0 := add_ne_zero_of_neg_notMem hA1 ha
    exact add_ne_zero_of_neg_notMem hAu ha ((div_eq_zero_iff.mp heq).resolve_right ha1)
  have hYcard : #Y' = #A' := by
    refine card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq ↦ phiU_injective_on hu1 ?_ ?_ heq
    · exact add_ne_zero_of_neg_notMem hA1 ha₁
    · exact add_ne_zero_of_neg_notMem hA1 ha₂
  have hn' : 1 ≤ #A' := hn
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; exact_mod_cast (show 0 < #A' by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn'
  set L : ℝ := Real.log (2 * n)
  have hL_ge : (1 / 2 : ℝ) < L := by
    dsimp only [L]
    have h2 : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [hexp1, Real.exp_pos (1 / 2 : ℝ)]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    linarith
  have hL_pos : 0 < L := by linarith
  -- First prove the product bound `Q ≥ (1/30) * n^(13/6) / √L`.
  have hprod : (1 / 30 : ℝ) * n ^ (13 / 6 : ℝ) / Real.sqrt L ≤
      (#(A' * A') : ℝ) * #(Y' * Y') := by
    -- Handle `n = 1` directly (`Q ≥ 1`).
    by_cases hn1 : #A' = 1
    · have hQ1 : (1 : ℝ) ≤ (#(A' * A') : ℝ) * #(Y' * Y') := by
        have hAne : A'.Nonempty := card_pos.mp hn
        have h1 : 1 ≤ #(A' * A') := (hAne.mul hAne).card_pos
        have h2 : 1 ≤ #(Y' * Y') := ((hAne.image _).mul (hAne.image _)).card_pos
        exact_mod_cast Nat.mul_le_mul h1 h2
      have hns : n = 1 := by dsimp only [n]; exact_mod_cast hn1
      rw [hns, Real.one_rpow, mul_one]
      have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by norm_num) hL_pos.le]; norm_num; linarith only [hL_ge]
      calc (1 / 30 : ℝ) / Real.sqrt L ≤ (1 / 30 : ℝ) / (1 / 2 : ℝ) := by gcongr
        _ ≤ 1 := by norm_num
        _ ≤ _ := hQ1
    have hn_ge2 : 2 ≤ #A' := by omega
    -- Choose a generic real linear functional `ℓ(z) = z.re + lam * z.im` injective on `Y'`.
    let badSlopes : Finset ℝ :=
      (Y'.offDiag).image (fun p ↦ -(p.1.re - p.2.re) / (p.1.im - p.2.im))
    obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam ∉ badSlopes :=
      Infinite.exists_notMem_finset badSlopes
    let ell (z : ℂ) : ℝ := z.re + lam * z.im
    have hell_inj : Set.InjOn ell Y' := by
      intro y₁ hy₁ y₂ hy₂ heq
      by_contra hne
      have him : y₁.im ≠ y₂.im := by
        intro him_eq
        have hre_eq : y₁.re = y₂.re := by dsimp only [ell] at heq; rw [him_eq] at heq; linarith
        exact hne (Complex.ext hre_eq him_eq)
      apply hlam
      refine mem_image.mpr ⟨(y₁, y₂), mem_offDiag.mpr ⟨hy₁, hy₂, hne⟩, ?_⟩
      rw [div_eq_iff (sub_ne_zero.mpr him)]
      dsimp only [ell] at heq; linear_combination -heq
    -- Choose optimal block sizes `k_x = ⌊a_par⌋ + 1`, `k_y = ⌊b_par⌋ + 1` with `a_par * b_par = n / 2`.
    set a_par : ℝ := n ^ (1 / 6 : ℝ) / Real.sqrt (40 * L)
    set b_par : ℝ := Real.sqrt (10 * L) * n ^ (5 / 6 : ℝ)
    have ha_pos : 0 < a_par :=
      div_pos (Real.rpow_pos_of_pos hn_pos _) (Real.sqrt_pos.mpr (mul_pos (by norm_num) hL_pos))
    have hb_pos : 0 < b_par :=
      mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) hL_pos)) (Real.rpow_pos_of_pos hn_pos _)
    set kx : ℕ := ⌊a_par⌋₊ + 1
    set ky : ℕ := ⌊b_par⌋₊ + 1
    have hkx1 : 1 ≤ kx := Nat.succ_le_succ (Nat.zero_le _)
    have hky1 : 1 ≤ ky := Nat.succ_le_succ (Nat.zero_le _)
    set mx : ℕ := (#A' + kx - 1) / kx
    set my : ℕ := (#Y' + ky - 1) / ky
    have hmy_pos : 1 ≤ my := by
      dsimp only [my]; rw [hYcard]
      exact Nat.div_pos (by omega) hky1
    -- Partition `Y'` into `my` consecutive `ell`-blocks of size `≤ ky`.
    set LY : Finset ℝ := Y'.image ell
    have hLY_card : #LY = #Y' := card_image_of_injOn hell_inj
    let eY : Fin #Y' ≃o LY := LY.orderIsoOfFin hLY_card
    let by_ (y : ℂ) : Fin my :=
      if hy : y ∈ Y' then
        ⟨(eY.symm ⟨ell y, mem_image_of_mem _ hy⟩).val / ky, by
          dsimp only [my]
          have hlt := (eY.symm ⟨ell y, mem_image_of_mem _ hy⟩).isLt
          have hle : (eY.symm ⟨ell y, mem_image_of_mem _ hy⟩).val / ky ≤ (#Y' - 1) / ky :=
            Nat.div_le_div_right (by omega)
          have hstep : (#Y' + ky - 1) / ky = (#Y' - 1) / ky + 1 := by
            rw [show #Y' + ky - 1 = (#Y' - 1) + ky by rw [hYcard]; omega, Nat.add_div_right _ hky1]
          omega⟩
      else ⟨0, hmy_pos⟩
    have hcapY (j : Fin my) : #{y ∈ Y' | by_ y = j} ≤ ky := by
      let rk (y : ℂ) : ℕ :=
        if hy : y ∈ Y' then (eY.symm ⟨ell y, mem_image_of_mem _ hy⟩).val else 0
      have hmaps : ∀ y ∈ ({y ∈ Y' | by_ y = j}), rk y ∈ Finset.Ico (j.val * ky) (j.val * ky + ky) := by
        intro y hy
        obtain ⟨hyY, hby⟩ := mem_filter.mp hy
        have hdiv : rk y / ky = j.val := by
          have := congrArg Fin.val hby
          simpa [by_, rk, dite_eq_left hyY] using this
        rw [mem_Ico]
        have hdm := Nat.div_add_mod (rk y) ky
        have hml := Nat.mod_lt (rk y) hky1
        rw [hdiv] at hdm
        rw [mul_comm] at hdm
        omega
      have hinj : Set.InjOn rk ({y ∈ Y' | by_ y = j} : Finset ℂ) := by
        intro y₁ h1 y₂ h2 heq
        have hy1 := (mem_filter.mp h1).1
        have hy2 := (mem_filter.mp h2).1
        simp only [rk, dite_eq_left hy1, dite_eq_left hy2] at heq
        have hsub := congrArg Subtype.val (eY.symm.injective (Fin.ext heq))
        exact hell_inj hy1 hy2 hsub
      calc #{y ∈ Y' | by_ y = j}
          ≤ #(Finset.Ico (j.val * ky) (j.val * ky + ky)) := card_le_card_of_injOn rk hmaps hinj
        _ = ky := by rw [Nat.card_Ico]; omega
    -- Define the `my - 1` block-boundary thresholds `τ_t` separating blocks `0..t` from `t+1..my-1`.
    let τ (t : Fin (my - 1)) : ℝ :=
      (eY ⟨(t.val + 1) * ky - 1, by
        have ht : t.val + 1 < my := by have := t.isLt; omega
        have hmul : (t.val + 1) * ky ≤ (my - 1) * ky := Nat.mul_le_mul_right ky (by omega)
        have hmy_le : (my - 1) * ky < #Y' := by
          have hdm := Nat.div_add_mod (#Y' + ky - 1) ky
          have hml := Nat.mod_lt (#Y' + ky - 1) hky1
          have : my * ky ≤ #Y' + ky - 1 := Nat.div_mul_le_self _ _
          have : (my - 1) * ky = my * ky - ky := Nat.sub_mul my 1 ky |> fun e ↦ by simpa using e
          omega
        omega⟩).1
    have hτ_sep (y₁ : ℂ) (hy₁ : y₁ ∈ Y') (y₂ : ℂ) (hy₂ : y₂ ∈ Y') (hne : by_ y₁ ≠ by_ y₂) :
        ∃ t : Fin (my - 1), ¬(ell y₁ ≤ τ t ↔ ell y₂ ≤ τ t) := by
      set r₁ := (eY.symm ⟨ell y₁, mem_image_of_mem _ hy₁⟩).val
      set r₂ := (eY.symm ⟨ell y₂, mem_image_of_mem _ hy₂⟩).val
      have hb1 : (by_ y₁).val = r₁ / ky := by simp [by_, dite_eq_left hy₁, r₁]
      have hb2 : (by_ y₂).val = r₂ / ky := by simp [by_, dite_eq_left hy₂, r₂]
      have hdiv_ne : r₁ / ky ≠ r₂ / ky := fun h ↦ hne (Fin.ext (hb1.trans (h.trans hb2.symm)))
      have hle_iff (y : ℂ) (hy : y ∈ Y') (t : Fin (my - 1)) :
          ell y ≤ τ t ↔ (eY.symm ⟨ell y, mem_image_of_mem _ hy⟩).val ≤ (t.val + 1) * ky - 1 := by
        dsimp only [τ]
        change (⟨ell y, mem_image_of_mem _ hy⟩ : LY) ≤ eY _ ↔ _
        conv_lhs => rw [← eY.apply_symm_apply ⟨ell y, mem_image_of_mem _ hy⟩]
        rw [eY.le_iff_le]
        rfl
      rcases lt_or_gt_of_ne hdiv_ne with hlt | hgt
      · refine ⟨⟨r₁ / ky, by have := (by_ y₂).isLt; omega⟩, ?_⟩
        rw [hle_iff y₁ hy₁, hle_iff y₂ hy₂]
        have h1 : r₁ ≤ (r₁ / ky + 1) * ky - 1 := by
          have hdm := Nat.div_add_mod r₁ ky; have hml := Nat.mod_lt r₁ hky1
          have hmul : (r₁ / ky + 1) * ky = ky * (r₁ / ky) + ky := by ring
          rw [hmul]; omega
        have h2 : ¬(r₂ ≤ (r₁ / ky + 1) * ky - 1) := by
          have hdm := Nat.div_add_mod r₂ ky
          have hmul : (r₁ / ky + 1) * ky ≤ (r₂ / ky) * ky := Nat.mul_le_mul_right ky (by omega)
          have hcomm : (r₂ / ky) * ky = ky * (r₂ / ky) := mul_comm _ _
          have hpos : 1 ≤ (r₁ / ky + 1) * ky := by
            rw [show (r₁ / ky + 1) * ky = ky * (r₁ / ky) + ky by ring]; omega
          omega
        tauto
      · refine ⟨⟨r₂ / ky, by have := (by_ y₁).isLt; omega⟩, ?_⟩
        rw [hle_iff y₁ hy₁, hle_iff y₂ hy₂]
        have h2 : r₂ ≤ (r₂ / ky + 1) * ky - 1 := by
          have hdm := Nat.div_add_mod r₂ ky; have hml := Nat.mod_lt r₂ hky1
          have hmul : (r₂ / ky + 1) * ky = ky * (r₂ / ky) + ky := by ring
          rw [hmul]; omega
        have h1 : ¬(r₁ ≤ (r₂ / ky + 1) * ky - 1) := by
          have hdm := Nat.div_add_mod r₁ ky
          have hmul : (r₂ / ky + 1) * ky ≤ (r₁ / ky) * ky := Nat.mul_le_mul_right ky (by omega)
          have hcomm : (r₁ / ky) * ky = ky * (r₁ / ky) := mul_comm _ _
          have hpos : 1 ≤ (r₂ / ky + 1) * ky := by
            rw [show (r₂ / ky + 1) * ky = ky * (r₂ / ky) + ky by ring]; omega
          omega
        tauto
    -- Build the `M = Q * (my - 1)` affine halfspaces in `ℝ³` for all curves `q ∈ S × T` and thresholds `t`.
    set S := A' * A'
    set T := Y' * Y'
    set Qfin := S ×ˢ T
    set M := #Qfin * (my - 1)
    let eQ : Fin #Qfin ≃ Qfin := (Qfin.equivFin).symm
    let eIdx : Fin M ≃ Fin #Qfin × Fin (my - 1) :=
      (finProdFinEquiv (m := #Qfin) (n := my - 1)).symm
    have hhalf_exists (j : Fin M) :
        ∃ ab : (Fin 3 → ℝ) × ℝ,
          (∀ x : ℂ, Halfspace3 ab.1 ab.2 ![x.re, x.im, Complex.normSq x] ↔
            ell ((eQ (eIdx j).1).1.2 * (x + (eQ (eIdx j).1).1.1) *
              (star u * star x + star (eQ (eIdx j).1).1.1)) -
            τ (eIdx j).2 * Complex.normSq (u * x + (eQ (eIdx j).1).1.1) ≤ 0) ∧
          (∀ x : ℂ, u * x + (eQ (eIdx j).1).1.1 ≠ 0 →
            (Halfspace3 ab.1 ab.2 ![x.re, x.im, Complex.normSq x] ↔
              ell ((eQ (eIdx j).1).1.2 * (x + (eQ (eIdx j).1).1.1) /
                (u * x + (eQ (eIdx j).1).1.1)) ≤ τ (eIdx j).2)) := by
      obtain ⟨a₀, b₀, h1, h2⟩ :=
        complex_mobius_cut_is_halfspace_r3 u (eQ (eIdx j).1).1.1 (eQ (eIdx j).1).1.2 lam (τ (eIdx j).2)
      exact ⟨(a₀, b₀), h1, h2⟩
    choose ab hab1 hab2 using hhalf_exists
    -- Lift `A'` injectively into `ℝ³` via `φ(x) = ![x.re, x.im, normSq x]`.
    let lift (x : ℂ) : Fin 3 → ℝ := ![x.re, x.im, Complex.normSq x]
    have hlift_inj : Function.Injective lift := by
      intro x₁ x₂ heq
      exact Complex.ext (congrFun heq 0) (congrFun heq 1)
    set Alift : Finset (Fin 3 → ℝ) := A'.image lift
    have hAlift_card : #Alift = #A' := card_image_of_injective A' hlift_inj
    obtain ⟨ordLift, hvar⟩ :=
      cut_ordering_variation_le (fun j ↦ (ab j).1) (fun j ↦ (ab j).2) Alift (by rw [hAlift_card]; exact hn_ge2)
    -- Transport `ordLift` back to `ord : Fin #A' ≃ A'`.
    let eLift : Alift ≃ A' :=
      { toFun := fun z ↦ ⟨(mem_image.mp z.2).choose, (mem_image.mp z.2).choose_spec.1⟩
        invFun := fun x ↦ ⟨lift x.1, mem_image_of_mem lift x.2⟩
        left_inv := fun z ↦ Subtype.ext (mem_image.mp z.2).choose_spec.2
        right_inv := fun x ↦ Subtype.ext (hlift_inj (mem_image.mp (mem_image_of_mem lift x.2)).choose_spec.2) }
    let ord : Fin #A' ≃ A' := (Fin.castOrderIso hAlift_card.symm).toEquiv.trans (ordLift.trans eLift)
    have hord_lift (i : Fin #A') : lift (ord i).1 = (ordLift ⟨i.val, by omega⟩).1 := by
      dsimp only [ord, eLift]
      exact (mem_image.mp (ordLift ⟨i.val, by omega⟩).2).choose_spec.2
    -- Block map `bx : ℂ → Fin mx` induced by `ord`.
    have hmx_pos : 0 < mx := by
      dsimp only [mx]; exact Nat.div_pos (by omega) hkx1
    let bx (x : ℂ) : Fin mx :=
      if hx : x ∈ A' then
        ⟨(ord.symm ⟨x, hx⟩).val / kx, by
          dsimp only [mx]
          have hlt := (ord.symm ⟨x, hx⟩).isLt
          have hle : (ord.symm ⟨x, hx⟩).val / kx ≤ (#A' - 1) / kx :=
            Nat.div_le_div_right (by omega)
          have hstep : (#A' + kx - 1) / kx = (#A' - 1) / kx + 1 := by
            rw [show #A' + kx - 1 = (#A' - 1) + kx by omega, Nat.add_div_right _ hkx1]
          omega⟩
      else ⟨0, hmx_pos⟩
    have hcapX (i : Fin mx) : #{x ∈ A' | bx x = i} ≤ kx := by
      let rk (x : ℂ) : ℕ := if hx : x ∈ A' then (ord.symm ⟨x, hx⟩).val else 0
      have hmaps : ∀ x ∈ ({x ∈ A' | bx x = i}), rk x ∈ Finset.Ico (i.val * kx) (i.val * kx + kx) := by
        intro x hx
        obtain ⟨hxA, hbx⟩ := mem_filter.mp hx
        have hdiv : rk x / kx = i.val := by
          have := congrArg Fin.val hbx
          simpa [bx, rk, dite_eq_left hxA] using this
        rw [mem_Ico]
        have hdm := Nat.div_add_mod (rk x) kx
        have hml := Nat.mod_lt (rk x) hkx1
        rw [hdiv] at hdm
        rw [mul_comm] at hdm
        omega
      have hinj : Set.InjOn rk ({x ∈ A' | bx x = i} : Finset ℂ) := by
        intro x₁ h1 x₂ h2 heq
        have hx1 := (mem_filter.mp h1).1
        have hx2 := (mem_filter.mp h2).1
        simp only [rk, dite_eq_left hx1, dite_eq_left hx2] at heq
        exact congrArg Subtype.val (ord.symm.injective (Fin.ext heq))
      calc #{x ∈ A' | bx x = i}
          ≤ #(Finset.Ico (i.val * kx) (i.val * kx + kx)) := card_le_card_of_injOn rk hmaps hinj
        _ = kx := by rw [Nat.card_Ico]; omega
    -- For each curve `q ∈ Qfin`, count its cut crossings along `ord`.
    let qCross (q : ℂ × ℂ) : ℕ :=
      if hq : q ∈ Qfin then
        ∑ t : Fin (my - 1), ∑ r : Fin (#A' - 1),
          if ¬(Halfspace3 (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, t))).1
                (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, t))).2 (lift (ord ⟨r.val, by omega⟩).1) ↔
              Halfspace3 (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, t))).1
                (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, t))).2 (lift (ord ⟨r.val + 1, by omega⟩).1))
          then 1 else 0
      else 0
    -- Bound distinct occupied cells of curve `q` by `mx + qCross q`!
    have hB (q : ℂ × ℂ) (hq : q ∈ Qfin) :
        #(((A' ×ˢ Y').filter (fun p ↦ OnCurve u p q)).image (fun p ↦ (bx p.1, by_ p.2))) ≤
          mx + qCross q := by
      have hS0 : 0 ∉ S := by
        intro h0; obtain ⟨a, ha, b, hb, heq⟩ := mem_mul.mp h0
        rcases mul_eq_zero.mp heq with rfl | rfl <;> exact hA0 (by assumption)
      have hT0 : 0 ∉ T := by
        intro h0; obtain ⟨a, ha, b, hb, heq⟩ := mem_mul.mp h0
        rcases mul_eq_zero.mp heq with rfl | rfl <;> exact hY0 (by assumption)
      have hqs : q.1 ≠ 0 := fun hz ↦ hS0 (hz ▸ (mem_product.mp hq).1)
      have hqt : q.2 ≠ 0 := fun hz ↦ hT0 (hz ▸ (mem_product.mp hq).2)
      -- Each `x ∈ A'` has at most one `y ∈ Y'` with `OnCurve u (x, y) q`.
      set Pq := (A' ×ˢ Y').filter (fun p ↦ OnCurve u p q)
      set Idx : Finset (Fin #A') :=
        Finset.univ.filter (fun i ↦ ∃ y ∈ Y', OnCurve u ((ord i).1, y) q)
      -- Every incident `(x, y)` has unique `y = q.2 * (x + q.1) / (u * x + q.1)`.
      have hy_eq (x y : ℂ) (hx : x ∈ A') (hy : y ∈ Y') (hon : OnCurve u (x, y) q) :
          u * x + q.1 ≠ 0 ∧ y = q.2 * (x + q.1) / (u * x + q.1) := by
        have hx0 : x ≠ 0 := fun hz ↦ hA0 (hz ▸ hx)
        have hux : u * x + q.1 ≠ 0 := by
          intro h0
          have hxs : x + q.1 = 0 := by
            have : q.2 * (x + q.1) = 0 := by unfold OnCurve at hon; linear_combination -hon + y * h0
            exact (mul_eq_zero.mp this).resolve_left hqt
          exact mul_ne_zero (sub_ne_zero.mpr hu1) hx0 (by linear_combination h0 - hxs)
        exact ⟨hux, (eq_div_iff hux).mpr hon⟩
      -- Map each `i ∈ Idx` to its cell `c(i) = (bx (ord i), by_ (f_q (ord i)))`.
      let cellOf (i : Fin #A') : Fin mx × Fin my :=
        (bx (ord i).1, by_ (q.2 * ((ord i).1 + q.1) / (u * (ord i).1 + q.1)))
      have hImg_sub : Pq.image (fun p ↦ (bx p.1, by_ p.2)) ⊆ Idx.image cellOf := by
        intro c hc
        obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hc
        obtain ⟨hxy, hon⟩ := mem_filter.mp hp
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        obtain ⟨-, hyf⟩ := hy_eq x y hx hy hon
        refine mem_image.mpr ⟨ord.symm ⟨x, hx⟩, mem_filter.mpr ⟨mem_univ _, y, hy, ?_⟩, ?_⟩
        · simpa using hon
        · simp [cellOf, hyf]
      -- Walk `Idx` in sorted order `i_0 < i_1 < ... < i_{L-1}`.
      by_cases hIdx_empty : Idx = ∅
      · have : Pq.image (fun p ↦ (bx p.1, by_ p.2)) = ∅ := subset_empty.mp (by simpa [hIdx_empty] using hImg_sub)
        rw [this, card_empty]; exact Nat.zero_le _
      have hL_pos : 0 < #Idx := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIdx_empty)
      let eI : Fin #Idx ≃o Idx := Idx.orderIsoOfFin rfl
      -- Number of distinct images of `cellOf` on `Idx` is `≤ 1 + #{s < #Idx - 1 | cellOf (eI s) ≠ cellOf (eI (s+1))}`!
      have hdistinct : #(Idx.image cellOf) ≤
          1 + #(Finset.univ.filter (fun s : Fin (#Idx - 1) ↦
            cellOf (eI ⟨s.val, by omega⟩).1 ≠ cellOf (eI ⟨s.val + 1, by omega⟩).1)) := by
        have hbij_img : Idx.image cellOf = Finset.univ.image (fun j : Fin #Idx ↦ cellOf (eI j).1) := by
          ext c; simp only [mem_image, mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hc⟩ ↦ ⟨eI.symm ⟨i, hi⟩, by simpa using hc⟩,
            fun ⟨j, hc⟩ ↦ ⟨(eI j).1, (eI j).2, hc⟩⟩
        rw [hbij_img]
        exact card_image_fin_le_one_add_transitions hL_pos (fun j : Fin #Idx ↦ cellOf (eI j).1)
      -- Split transitions into `X`-block changes (`≤ mx - 1`) and `Y`-block changes (`≤ qCross q`)!
      set xCh := Finset.univ.filter (fun s : Fin (#Idx - 1) ↦
        (cellOf (eI ⟨s.val, by omega⟩).1).1 ≠ (cellOf (eI ⟨s.val + 1, by omega⟩).1).1)
      set yCh := Finset.univ.filter (fun s : Fin (#Idx - 1) ↦
        (cellOf (eI ⟨s.val, by omega⟩).1).2 ≠ (cellOf (eI ⟨s.val + 1, by omega⟩).1).2)
      have hxCh_le : #xCh ≤ mx - 1 := by
        refine card_strict_jumps_mono_le (fun j : Fin #Idx ↦ (cellOf (eI j).1).1) fun s₁ s₂ hle ↦ ?_
        have hmono_idx : (eI s₁).1.val ≤ (eI s₂).1.val := eI.monotone hle
        dsimp only [cellOf, bx]
        simp only [dite_eq_left (ord _).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        exact Nat.div_le_div_right hmono_idx
      have hyCh_le : #yCh ≤ qCross q := by
        -- Each `s ∈ yCh` gives a threshold `t` separating `eI s` and `eI (s+1)`, hence a crossing step `r ∈ [eI s, eI (s+1))`!
        have hex (s : Fin (#Idx - 1)) (hs : s ∈ yCh) :
            ∃ tr : Fin (my - 1) × Fin (#A' - 1),
              (eI ⟨s.val, by omega⟩).1.val ≤ tr.2.val ∧
              tr.2.val < (eI ⟨s.val + 1, by omega⟩).1.val ∧
              ¬(Halfspace3 (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, tr.1))).1
                  (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, tr.1))).2 (lift (ord ⟨tr.2.val, by omega⟩).1) ↔
                Halfspace3 (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, tr.1))).1
                  (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, tr.1))).2 (lift (ord ⟨tr.2.val + 1, by omega⟩).1)) := by
          set i₁ := (eI ⟨s.val, by omega⟩).1
          set i₂ := (eI ⟨s.val + 1, by omega⟩).1
          have hi_lt : i₁.val < i₂.val :=
            eI.strictMono (show (⟨s.val, by omega⟩ : Fin #Idx) < ⟨s.val + 1, by omega⟩ by simp)
          obtain ⟨y₁, hy₁, hon₁⟩ := (mem_filter.mp (eI ⟨s.val, by omega⟩).2).2
          obtain ⟨y₂, hy₂, hon₂⟩ := (mem_filter.mp (eI ⟨s.val + 1, by omega⟩).2).2
          obtain ⟨hux₁, hyf₁⟩ := hy_eq (ord i₁).1 y₁ (ord i₁).2 hy₁ hon₁
          obtain ⟨hux₂, hyf₂⟩ := hy_eq (ord i₂).1 y₂ (ord i₂).2 hy₂ hon₂
          have hby_ne : by_ y₁ ≠ by_ y₂ := by
            have := (mem_filter.mp hs).2
            dsimp only [cellOf] at this
            rwa [← hyf₁, ← hyf₂] at this
          obtain ⟨t, ht_sep⟩ := hτ_sep y₁ hy₁ y₂ hy₂ hby_ne
          set j := eIdx.symm (eQ.symm ⟨q, hq⟩, t)
          have hP (k : Fin #A') : Prop := Halfspace3 (ab j).1 (ab j).2 (lift (ord k).1)
          have h1_iff : Halfspace3 (ab j).1 (ab j).2 (lift (ord i₁).1) ↔ ell y₁ ≤ τ t := by
            have := hab2 j (ord i₁).1
            simp only [j, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
            simpa [hyf₁] using this hux₁
          have h2_iff : Halfspace3 (ab j).1 (ab j).2 (lift (ord i₂).1) ↔ ell y₂ ≤ τ t := by
            have := hab2 j (ord i₂).1
            simp only [j, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
            simpa [hyf₂] using this hux₂
          have hdiff_end : ¬(Halfspace3 (ab j).1 (ab j).2 (lift (ord i₁).1) ↔
              Halfspace3 (ab j).1 (ab j).2 (lift (ord i₂).1)) := by
            intro h; exact ht_sep (h1_iff.symm.trans (h.trans h2_iff))
          -- Discrete IVT on `[i₁.val, i₂.val]` finds a step `r ∈ [i₁.val, i₂.val)` where truth flips!
          have hi2Lt := i₂.isLt
          have hstep_exists : ∃ (r : ℕ) (_ : i₁.val ≤ r) (hr2 : r < i₂.val),
              ¬(Halfspace3 (ab j).1 (ab j).2 (lift (ord ⟨r, by omega⟩).1) ↔
                Halfspace3 (ab j).1 (ab j).2 (lift (ord ⟨r + 1, by omega⟩).1)) := by
            by_contra hall_same; push Not at hall_same
            have hchain : ∀ k : ℕ, (hk : i₁.val + k ≤ i₂.val) →
                (Halfspace3 (ab j).1 (ab j).2 (lift (ord i₁).1) ↔
                 Halfspace3 (ab j).1 (ab j).2 (lift (ord ⟨i₁.val + k, by omega⟩).1)) := by
              intro k
              induction k with
              | zero => intro _; simp
              | succ k ih =>
                intro hk
                exact (ih (by omega)).trans (hall_same (i₁.val + k) (by omega) (by omega))
            have hadd : i₁.val + (i₂.val - i₁.val) = i₂.val := Nat.add_sub_of_le hi_lt.le
            have hend := hchain (i₂.val - i₁.val) hadd.le
            have hfin : (⟨i₁.val + (i₂.val - i₁.val), by omega⟩ : Fin #A') = i₂ := Fin.ext hadd
            rw [hfin] at hend
            exact hdiff_end hend
          obtain ⟨r, hr1, hr2, hrflip⟩ := hstep_exists
          exact ⟨(t, ⟨r, by omega⟩), hr1, hr2, hrflip⟩
        -- Map each `s ∈ yCh` injectively into the crossing set counted by `qCross q`!
        let crossSet : Finset (Fin (my - 1) × Fin (#A' - 1)) :=
          Finset.univ.filter (fun tr ↦
            ¬(Halfspace3 (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, tr.1))).1
                (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, tr.1))).2 (lift (ord ⟨tr.2.val, by omega⟩).1) ↔
              Halfspace3 (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, tr.1))).1
                (ab (eIdx.symm (eQ.symm ⟨q, hq⟩, tr.1))).2 (lift (ord ⟨tr.2.val + 1, by omega⟩).1)))
        have hcross_eq : #crossSet = qCross q := by
          simp only [qCross, dite_eq_left hq, crossSet, Finset.card_filter, Fintype.sum_prod_type]
        rw [← hcross_eq]
        by_cases hyCh_empty : yCh = ∅
        · rw [hyCh_empty, card_empty]; exact Nat.zero_le _
        obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hyCh_empty
        choose tr htr1 htr2 htr3 using fun s : yCh ↦ hex s.1 s.2
        let tr0 := tr ⟨s₀, hs₀⟩
        have hinj : Set.InjOn (fun s : Fin (#Idx - 1) ↦
            if hs : s ∈ yCh then tr ⟨s, hs⟩ else tr0) yCh := by
          intro s₁ h1 s₂ h2 heq
          have h1' : s₁ ∈ yCh := h1
          have h2' : s₂ ∈ yCh := h2
          dsimp only at heq
          simp only [h1', h2', ↓reduceDIte] at heq
          have hr_eq : (tr ⟨s₁, h1'⟩).2.val = (tr ⟨s₂, h2'⟩).2.val := congrArg (fun z ↦ z.2.val) heq
          have ha1 := htr1 ⟨s₁, h1'⟩; have hb1 := htr2 ⟨s₁, h1'⟩
          have ha2 := htr1 ⟨s₂, h2'⟩; have hb2 := htr2 ⟨s₂, h2'⟩
          dsimp only at ha1 hb1 ha2 hb2
          rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
          · have hle : (eI ⟨s₁.val + 1, by omega⟩).1.val ≤ (eI ⟨s₂.val, by omega⟩).1.val :=
              eI.monotone (show (⟨s₁.val + 1, by omega⟩ : Fin #Idx) ≤ ⟨s₂.val, by omega⟩ by
                show s₁.val + 1 ≤ s₂.val; exact hlt)
            omega
          · rfl
          · have hle : (eI ⟨s₂.val + 1, by omega⟩).1.val ≤ (eI ⟨s₁.val, by omega⟩).1.val :=
              eI.monotone (show (⟨s₂.val + 1, by omega⟩ : Fin #Idx) ≤ ⟨s₁.val, by omega⟩ by
                show s₂.val + 1 ≤ s₁.val; exact hgt)
            omega
        have hmaps : ∀ s ∈ yCh,
            (if hs : s ∈ yCh then tr ⟨s, hs⟩ else tr0) ∈ crossSet := by
          intro s hs
          simp only [hs, ↓reduceDIte, crossSet, mem_filter, mem_univ, true_and]
          exact htr3 ⟨s, hs⟩
        exact card_le_card_of_injOn _ hmaps hinj
      have hunion_ch : Finset.univ.filter (fun s : Fin (#Idx - 1) ↦
          cellOf (eI ⟨s.val, by omega⟩).1 ≠ cellOf (eI ⟨s.val + 1, by omega⟩).1) ⊆ xCh ∪ yCh := by
        intro s hs
        have hne := (mem_filter.mp hs).2
        by_cases hx : (cellOf (eI ⟨s.val, by omega⟩).1).1 ≠ (cellOf (eI ⟨s.val + 1, by omega⟩).1).1
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx⟩)
        · push Not at hx
          refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun hy ↦ hne (Prod.ext hx hy)⟩)
      calc #(Pq.image (fun p ↦ (bx p.1, by_ p.2)))
          ≤ #(Idx.image cellOf) := card_le_card hImg_sub
        _ ≤ 1 + #(Finset.univ.filter (fun s : Fin (#Idx - 1) ↦
              cellOf (eI ⟨s.val, by omega⟩).1 ≠ cellOf (eI ⟨s.val + 1, by omega⟩).1)) := hdistinct
        _ ≤ 1 + (#xCh + #yCh) := Nat.add_le_add_left ((card_le_card hunion_ch).trans (card_union_le _ _)) 1
        _ ≤ 1 + ((mx - 1) + qCross q) := Nat.add_le_add_left (Nat.add_le_add hxCh_le hyCh_le) 1
        _ = mx + qCross q := by omega
    -- Apply our abstract grid double-counting engine!
    have hgrid := grid_double_count hu1 hA0 hY0 hA0 hA1 hAu bx by_ hcapX hcapY
      (fun q ↦ mx + qCross q) hB
    rw [hYcard] at hgrid
    -- Sum `qCross q` over `q ∈ Qfin` = exact total variation bounded by `hvar`!
    have hsum_cross : (∑ q ∈ Qfin, qCross q) =
        ∑ r : Fin (#Alift - 1),
          #(Finset.univ.filter (fun j : Fin M ↦
            ¬(Halfspace3 (ab j).1 (ab j).2 (ordLift ⟨r.val, by omega⟩).1 ↔
              Halfspace3 (ab j).1 (ab j).2 (ordLift ⟨r.val + 1, by omega⟩).1))) := by
      have h1 : ∑ q ∈ Qfin, qCross q =
          ∑ iQ : Fin #Qfin, ∑ t : Fin (my - 1), ∑ r : Fin (#A' - 1),
            if ¬(Halfspace3 (ab (eIdx.symm (iQ, t))).1 (ab (eIdx.symm (iQ, t))).2
                  (ordLift ⟨r.val, by omega⟩).1 ↔
                Halfspace3 (ab (eIdx.symm (iQ, t))).1 (ab (eIdx.symm (iQ, t))).2
                  (ordLift ⟨r.val + 1, by omega⟩).1)
            then 1 else 0 := by
        rw [← Finset.sum_coe_sort Qfin]
        refine Fintype.sum_equiv eQ.symm _ _ fun q ↦ ?_
        simp only [qCross, dite_eq_left q.2, hord_lift]
      rw [h1]
      have h2 : (∑ iQ : Fin #Qfin, ∑ t : Fin (my - 1), ∑ r : Fin (#A' - 1),
            if ¬(Halfspace3 (ab (eIdx.symm (iQ, t))).1 (ab (eIdx.symm (iQ, t))).2
                  (ordLift ⟨r.val, by omega⟩).1 ↔
                Halfspace3 (ab (eIdx.symm (iQ, t))).1 (ab (eIdx.symm (iQ, t))).2
                  (ordLift ⟨r.val + 1, by omega⟩).1)
            then 1 else 0) =
          ∑ r : Fin (#A' - 1), ∑ j : Fin M,
            if ¬(Halfspace3 (ab j).1 (ab j).2 (ordLift ⟨r.val, by omega⟩).1 ↔
                Halfspace3 (ab j).1 (ab j).2 (ordLift ⟨r.val + 1, by omega⟩).1)
            then 1 else 0 := by
        rw [← Fintype.sum_prod_type', Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact Fintype.sum_equiv eIdx.symm _ _ fun p ↦ rfl
      rw [h2]
      simp only [Finset.card_filter]
      refine Finset.sum_bij (fun r _ ↦ ⟨r.val, by have := r.isLt; omega⟩)
        (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ ↦ ⟨⟨r.val, by have := r.isLt; omega⟩, mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    -- Apply the analytic closure helper!
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hsum_cross] at hgrid
    simp only [kx, ky, Nat.add_sub_cancel] at hgrid
    have hQ_cast : ((#Qfin : ℕ) : ℝ) = (#(A' * A') : ℝ) * #(Y' * Y') := by
      simp [Qfin, S, T, card_product]
    have hvar' : ((∑ r : Fin (#Alift - 1),
        #(Finset.univ.filter (fun j : Fin M ↦
          ¬(Halfspace3 (ab j).1 (ab j).2 (ordLift ⟨r.val, by omega⟩).1 ↔
            Halfspace3 (ab j).1 (ab j).2 (ordLift ⟨r.val + 1, by omega⟩).1))) : ℕ) : ℝ) ≤
        20 * ((#Qfin : ℝ) * ((my - 1 : ℕ) : ℝ)) * (#A' : ℝ) ^ (2 / 3 : ℝ) * L := by
      have hM_cast : (M : ℝ) = (#Qfin : ℝ) * ((my - 1 : ℕ) : ℝ) := by simp [M]
      simpa only [hM_cast, hAlift_card, L, n] using hvar
    have hmy_eq : my = (#A' + (⌊b_par⌋₊ + 1) - 1) / (⌊b_par⌋₊ + 1) := by simp [my, hYcard, ky]
    rw [hmy_eq] at hvar'
    rw [← hQ_cast]
    exact complex_vc_analytic_closure hn_ge2 hL_ge hgrid hvar'
  refine ⟨hprod, ?_⟩
  set M := max (#(A' * A') : ℝ) #(Y' * Y')
  have hM_nn : 0 ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hsq : ((1 / 6 : ℝ) * n ^ (13 / 12 : ℝ) / L ^ (1 / 4 : ℝ)) ^ 2 ≤ M ^ 2 := by
    rw [div_pow, mul_pow, ← Real.rpow_natCast (n ^ _) 2, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (L ^ _) 2, ← Real.rpow_mul hL_pos.le]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    have h36 : (1 / 36 : ℝ) * n ^ (13 / 6 : ℝ) / Real.sqrt L ≤
        (1 / 30 : ℝ) * n ^ (13 / 6 : ℝ) / Real.sqrt L :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hn_pos.le _))
        (Real.sqrt_nonneg L)
    calc (1 / 36 : ℝ) * n ^ (13 / 6 : ℝ) / Real.sqrt L
        ≤ (1 / 30 : ℝ) * n ^ (13 / 6 : ℝ) / Real.sqrt L := h36
      _ ≤ (#(A' * A') : ℝ) * #(Y' * Y') := hprod
      _ ≤ M * M := mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _) hM_nn
      _ = M ^ 2 := (sq M).symm
  have hlhs_nn : 0 ≤ (1 / 6 : ℝ) * n ^ (13 / 12 : ℝ) / L ^ (1 / 4 : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_pos.le (13 / 12 : ℝ)))
      (Real.rpow_nonneg hL_pos.le (1 / 4 : ℝ))
  nlinarith only [hsq, hM_nn, hlhs_nn]

/-- **Pillar 2B — Every Number Field `K` (Real OR Totally Imaginary) Inherits `13/12 - o(1)`.**
Embedding `K ↪ ℂ` transfers `case4_complex_unilateral_thirteen_twelfths` verbatim to EVERY
number field `K` (including totally imaginary fields such as `ℚ(i)`), uniformly in `u` and
independent of `[K : ℚ]`. -/
theorem case4_numberField_unilateral_thirteen_twelfths
    {K : Type} [Field K] [NumberField K] [DecidableEq K] {u : K} (hu1 : u ≠ 1) (A : Finset K)
    (hn : 1 ≤ #(((A.erase 0).erase (-1)).erase (-u))) :
    let A' := ((A.erase 0).erase (-1)).erase (-u)
    let Y' := A'.image (phiU u)
    let n : ℝ := #A'
    (1 / 30 : ℝ) * n ^ (13 / 6 : ℝ) / Real.sqrt (Real.log (2 * n)) ≤
      (#(A' * A') : ℝ) * #(Y' * Y') ∧
    (1 / 6 : ℝ) * n ^ (13 / 12 : ℝ) / (Real.log (2 * n)) ^ (1 / 4 : ℝ) ≤
      max (#(A' * A') : ℝ) #(Y' * Y') := by
  classical
  intro A' Y' n
  -- Pick any complex embedding `σ : K →+* ℂ` from `NumberField.InfinitePlace K`.
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  let σ : K →+* ℂ := v.embedding
  have hσ_inj : Function.Injective σ := σ.injective
  have hσu1 : σ u ≠ 1 := fun h ↦ hu1 (hσ_inj (by simpa using h))
  let B : Finset ℂ := A.image σ
  have htrim : ((B.erase 0).erase (-1)).erase (-σ u) = A'.image σ := by
    have herase (S : Finset K) (c : K) : (S.image σ).erase (σ c) = (S.erase c).image σ := by
      ext z; simp only [mem_erase, mem_image]
      constructor
      · rintro ⟨hz, a, ha, rfl⟩
        exact ⟨a, ⟨fun h ↦ hz (by rw [h]), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hac, ha⟩, rfl⟩
        exact ⟨fun h ↦ hac (hσ_inj h), a, ha, rfl⟩
    have h0 : (0 : ℂ) = σ 0 := (map_zero σ).symm
    have h1 : (-1 : ℂ) = σ (-1) := by simp
    have hu : (-σ u) = σ (-u) := (map_neg σ u).symm
    rw [h0, herase, h1, herase, hu, herase]
  have hcardB' : #(((B.erase 0).erase (-1)).erase (-σ u)) = #A' := by
    rw [htrim, card_image_of_injective _ hσ_inj]
  have hres := case4_complex_unilateral_thirteen_twelfths hσu1 B (by rwa [hcardB'])
  have hprodA : #(A'.image σ * A'.image σ) = #(A' * A') := by
    have : A'.image σ * A'.image σ = (A' * A').image σ := by
      ext z; simp only [mem_mul, mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul σ a b⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨σ a, ⟨a, ha, rfl⟩, σ b, ⟨b, hb, rfl⟩, (map_mul σ a b).symm⟩
    rw [this, card_image_of_injective _ hσ_inj]
  have himgY : (A'.image σ).image (phiU (σ u)) = Y'.image σ := by
    rw [image_image, image_image]
    refine image_congr fun a _ ↦ ?_
    simp [phiU, map_div₀, map_add, map_one]
  have hprodY : #(((A'.image σ).image (phiU (σ u))) * ((A'.image σ).image (phiU (σ u)))) = #(Y' * Y') := by
    rw [himgY]
    have : Y'.image σ * Y'.image σ = (Y' * Y').image σ := by
      ext z; simp only [mem_mul, mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul σ a b⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨σ a, ⟨a, ha, rfl⟩, σ b, ⟨b, hb, rfl⟩, (map_mul σ a b).symm⟩
    rw [this, card_image_of_injective _ hσ_inj]
  simpa only [htrim, card_image_of_injective _ hσ_inj, hprodA, hprodY] using hres

end ComplexVCPillar

/-! ### Section 4: Pillar 3 — All-Number-Field Bounded-Rank Full Quadratic Expansion & Sharp Energy -/

section BoundedRankUniformMordell

open FunctionField KaehlerDifferential IntermediateField AffineVariety

/-- Helper: Kaehler differential chain rule `D k E (aeval x f) = (aeval x f.derivative) • D k E x`. -/
private theorem kaehler_D_aeval {k E : Type} [Field k] [Field E] [Algebra k E]
    (x : E) (f : Polynomial k) :
    D k E (Polynomial.aeval x f) = (Polynomial.aeval x f.derivative) • D k E x := by
  refine Polynomial.induction_on' f (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
  · simp [map_add, hp, hq, add_smul]
  · simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, map_mul, map_natCast]
    rcases n with _ | n
    · simp [Derivation.map_algebraMap]
    · simp only [Nat.cast_succ, Derivation.leibniz, Derivation.map_algebraMap, smul_zero,
        add_zero, Derivation.leibniz_pow]
      rw [← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul]
      congr 1
      push_cast
      ring

/-- Helper: every algebraic extension of finite type over `k` is of general type (point case). -/
private theorem isGeneralType_of_isAlgebraic {k E : Type} [Field k] [Field E] [Algebra k E]
    (hfg : Algebra.EssFiniteType k E) (halg : Algebra.IsAlgebraic k E) :
    FunctionField.IsGeneralType k E := by
  refine ⟨hfg, 0, 0, Fin.elim0, PiTensorProduct.tprod E Fin.elim0, ?_, ?_, ?_⟩
  · -- Empty tuple is a transcendence basis of an algebraic extension!
    refine (algebraicIndependent_empty_type (K := k) (x := (Fin.elim0 : Fin 0 → E))).isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨p, hp0, hproot⟩ := halg.isAlgebraic x
    exact ⟨p.map (algebraMap k _), Polynomial.map_ne_zero hp0, by
      simpa [Polynomial.aeval_map_algebraMap] using hproot⟩
  · -- `tprod E Fin.elim0 ≠ 0` in `TensorPower E 0 _`.
    intro h0
    let e0 : (PiTensorProduct E fun _ : Fin 0 ↦ ⋀[E]^0 Ω[E⁄k]) ≃ₗ[E] E :=
      PiTensorProduct.isEmptyEquiv (Fin 0)
    have h1 : e0 (PiTensorProduct.tprod E Fin.elim0) = e0 0 := congrArg e0 h0
    rw [e0.map_zero, PiTensorProduct.isEmptyEquiv_apply_tprod] at h1
    exact one_ne_zero h1
  · -- An algebraic extension has NO divisorial valuation rings (`O.IsOver k` forces `O = ⊤`)!
    intro O hdiv
    obtain ⟨F, hOF, -⟩ := hdiv.exists_curve
    have hOk : O.IsOver k := fun a ↦ by
      have : algebraMap k E a = algebraMap F E (algebraMap k F a) := rfl
      rw [this]; exact hOF (algebraMap k F a)
    exfalso
    apply hdiv.ne_top
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    by_contra hyO
    have hy0 : y ≠ 0 := fun h ↦ hyO (h ▸ O.zero_mem)
    have hlt : O.valuation y⁻¹ < 1 := by
      have hgt : 1 < O.valuation y := not_le.mp (fun h ↦ hyO ((O.valuation_le_one_iff y).mp h))
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
    have hint : IsIntegral k y := (halg.isAlgebraic y).isIntegral
    obtain ⟨p, hpmonic, hproot⟩ := hint
    have hproot' : Polynomial.aeval y p = 0 := hproot
    have hdeg : 0 < p.natDegree := by
      by_contra h0; push Not at h0
      have hdeg0 : p.natDegree = 0 := Nat.le_zero.mp h0
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpmonic hdeg0
      rw [hp1, map_one] at hproot'
      exact one_ne_zero hproot'
    -- Divide `p(y) = 0` by `y^(natDegree p)`: `1 = -∑_{i < d} p_i y^(i - d)`, whose valuation is `< 1`!
    have hsum : y ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
        algebraMap k E (p.coeff i) * y ^ i = 0 := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hpmonic.coeff_natDegree,
        Algebra.smul_def, map_one, one_mul, add_comm] at hproot'
      simpa only [Algebra.smul_def] using hproot'
    have hone : (1 : E) = -(∑ i ∈ Finset.range p.natDegree,
        algebraMap k E (p.coeff i) * (y⁻¹) ^ (p.natDegree - i)) := by
      have hdiv_eq := congrArg (· * (y⁻¹) ^ p.natDegree) hsum
      simp only [zero_mul, add_mul, Finset.sum_mul] at hdiv_eq
      have hlead : y ^ p.natDegree * (y⁻¹) ^ p.natDegree = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
      rw [hlead] at hdiv_eq
      have hterm : ∀ i ∈ Finset.range p.natDegree,
          algebraMap k E (p.coeff i) * y ^ i * (y⁻¹) ^ p.natDegree =
          algebraMap k E (p.coeff i) * (y⁻¹) ^ (p.natDegree - i) := by
        intro i hi
        have hilt : i ≤ p.natDegree := (mem_range.mp hi).le
        have hpow : y ^ i * (y⁻¹) ^ p.natDegree = (y⁻¹) ^ (p.natDegree - i) := by
          calc y ^ i * (y⁻¹) ^ p.natDegree
              = y ^ i * ((y⁻¹) ^ i * (y⁻¹) ^ (p.natDegree - i)) := by
                rw [← pow_add, Nat.add_sub_of_le hilt]
            _ = (y * y⁻¹) ^ i * (y⁻¹) ^ (p.natDegree - i) := by rw [← mul_assoc, ← mul_pow]
            _ = (y⁻¹) ^ (p.natDegree - i) := by rw [mul_inv_cancel₀ hy0, one_pow, one_mul]
        rw [mul_assoc, hpow]
      rw [Finset.sum_congr rfl hterm] at hdiv_eq
      exact eq_neg_of_add_eq_zero_left hdiv_eq
    have hval_lt : O.valuation (1 : E) < 1 := by
      rw [hone, Valuation.map_neg]
      refine Valuation.map_sum_lt O.valuation one_ne_zero fun i hi ↦ ?_
      rw [map_mul, map_pow]
      have hc : O.valuation (algebraMap k E (p.coeff i)) ≤ 1 :=
        (O.valuation_le_one_iff _).mpr (hOk (p.coeff i))
      have hpos_exp : p.natDegree - i ≠ 0 := by have := mem_range.mp hi; omega
      have hpow_lt : O.valuation y⁻¹ ^ (p.natDegree - i) < 1 := pow_lt_one₀ zero_le hlt hpos_exp
      calc O.valuation (algebraMap k E (p.coeff i)) * O.valuation y⁻¹ ^ (p.natDegree - i)
          ≤ 1 * O.valuation y⁻¹ ^ (p.natDegree - i) := by gcongr
        _ < 1 := by simpa using hpow_lt
    simp at hval_lt

/-- Helper: direct 3-chart `IsGeneralType` proof for an abstract field `E` generated by `{xE, yE}`. -/
private theorem hyperelliptic_isGeneralType_of_adjoin_eq_top {k E : Type} [Field k] [IsAlgClosed k]
    [CharZero k] [Field E] [Algebra k E] {f : Polynomial k} (hsep : f.Separable)
    (hd5 : 5 ≤ f.natDegree) (hd6 : f.natDegree ≤ 6) {xE yE : E}
    (hgen : IntermediateField.adjoin k ({xE, yE} : Set E) = ⊤)
    (heqE : yE ^ 2 = Polynomial.aeval xE f) :
    FunctionField.IsGeneralType k E := by
  have hfg : Algebra.EssFiniteType k E := .of_adjoin_eq_top (Set.toFinite _) hgen
  by_cases halg : IsAlgebraic k xE
  · -- Point case: `xE` is algebraic over `k`, hence `yE` is too, so `E / k` is algebraic!
    have hE_alg : Algebra.IsAlgebraic k E := by
      have hxint : IsIntegral k xE := halg.isIntegral
      have hfx_int : IsIntegral k (Polynomial.aeval xE f) := by
        rw [Polynomial.aeval_eq_sum_range]
        exact IsIntegral.sum _ fun j _ ↦ by
          rw [Algebra.smul_def]
          exact isIntegral_algebraMap.mul (hxint.pow j)
      have hy_alg : IsAlgebraic k yE := (heqE ▸ hfx_int.isAlgebraic).of_pow (by norm_num)
      have h_adj : Algebra.IsAlgebraic k (IntermediateField.adjoin k ({xE, yE} : Set E)) :=
        IntermediateField.isAlgebraic_adjoin (by
          rintro z (rfl | rfl)
          · exact hxint
          · exact hy_alg.isIntegral)
      let e_top : E ≃ₐ[k] IntermediateField.adjoin k ({xE, yE} : Set E) :=
        IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hgen.symm)
      exact h_adj.of_injective e_top.toAlgHom e_top.injective
    exact isGeneralType_of_isAlgebraic hfg hE_alg
  · -- Curve case: `xE` is transcendental over `k`! Follow `FermatForms.lean` on `ω = dx / y`, `x ω`.
    have hx : Transcendental k xE := halg
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
    have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hd5; omega
    have hx_ne : xE ≠ 0 := fun h ↦ hx (h ▸ isAlgebraic_zero)
    have hy_ne : yE ≠ 0 := fun h ↦ hx ⟨f, hf_ne, by simpa [h] using heqE.symm⟩
    have hind : AlgebraicIndependent k (fun _ : Fin 1 ↦ xE) :=
      (algebraicIndependent_unique_type_iff).2 hx
    have hbasis : IsTranscendenceBasis k (fun _ : Fin 1 ↦ xE) := by
      refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
      rw [← IntermediateField.isAlgebraic_adjoin_iff_top, Set.range_const]
      have hmem : Polynomial.aeval xE f ∈ k⟮xE⟯ := by
        rw [Polynomial.aeval_eq_sum_range]
        exact k⟮xE⟯.toSubalgebra.sum_mem fun j _ ↦ by
          rw [Algebra.smul_def]
          exact k⟮xE⟯.mul_mem (k⟮xE⟯.algebraMap_mem _)
            (pow_mem (IntermediateField.mem_adjoin_simple_self k xE) j)
      have hroot : IsAlgebraic k⟮xE⟯ yE := .of_pow (n := 2) (by norm_num) <| by
        rw [heqE]
        exact isAlgebraic_algebraMap (A := E) (⟨Polynomial.aeval xE f, hmem⟩ : k⟮xE⟯)
      have htop : (k⟮xE⟯⟮yE⟯ : IntermediateField k⟮xE⟯ E) = ⊤ := by
        apply IntermediateField.restrictScalars_injective k
        simpa [← IntermediateField.adjoin_simple_adjoin_simple] using hgen
      have halg_xy : Algebra.IsAlgebraic k⟮xE⟯ (k⟮xE⟯⟮yE⟯ : IntermediateField k⟮xE⟯ E) :=
        IntermediateField.isAlgebraic_adjoin_simple hroot.isIntegral
      let e_top : E ≃ₐ[k⟮xE⟯] (k⟮xE⟯⟮yE⟯ : IntermediateField k⟮xE⟯ E) :=
        IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop.symm)
      exact halg_xy.of_injective e_top.toAlgHom e_top.injective
    let dx : PluriForm k E 1 1 := PiTensorProduct.tprod E fun _ ↦ topWedge k fun _ ↦ xE
    suffices hreg : ∀ (O : ValuationSubring E), O.IsOver k → ∀ (i : Fin 2),
        IsRegularOn O ((xE ^ (i : ℕ) / yE) • dx) by
      refine ⟨hfg, 1, 1, fun _ ↦ xE, (1 / yE) • dx, hbasis, ?_, fun O hdiv ↦ ?_⟩
      · obtain ⟨coeff, values⟩ := hbasis.exists_linearEquiv_pluriForm 1
        have hcoeff : coeff dx = 1 := (values _).trans (by simp [hbasis.jacobian_self])
        exact smul_ne_zero (by simp [hy_ne]) fun h ↦
          zero_ne_one ((h ▸ coeff.map_zero).symm.trans hcoeff)
      · obtain ⟨F, hOF, -⟩ := hdiv.exists_curve
        have hOk : O.IsOver k := fun a ↦ by
          have : algebraMap k E a = algebraMap F E (algebraMap k F a) := rfl
          rw [this]; exact hOF (algebraMap k F a)
        exact ⟨by simpa using hreg O hOk 0, fun _ ↦ by
          simpa [smul_smul, div_eq_mul_inv] using hreg O hOk 1⟩
    intro O hOk i
    have hpoly_mem (g : Polynomial k) (u : E) (hu : u ∈ O) : Polynomial.aeval u g ∈ O := by
      rw [Polynomial.aeval_eq_sum_range]
      exact O.toSubring.sum_mem fun j _ ↦ by
        rw [Algebra.smul_def]
        exact O.mul_mem _ _ (hOk (g.coeff j)) (pow_mem hu j)
    by_cases hxO : xE ∈ O
    · by_cases hyinv : yE⁻¹ ∈ O
      · -- Chart 1: `xE ∈ O`, `yE⁻¹ ∈ O`: `(xE^i / yE) dx = (xE^i * yE⁻¹) dx`.
        exact Theorems.Bridge.isRegularOn_of_smul_D_eq
          (c := xE ^ (i : ℕ) * yE⁻¹) (O.mul_mem _ _ (pow_mem hxO _) hyinv) hxO
          (by rw [div_eq_mul_inv])
      · -- Chart 2: `xE ∈ O`, `yE⁻¹ ∉ O` (`O.valuation yE < 1`). Use Bézout `A f + B f' = 1`!
        have hyO : yE ∈ O := (O.mem_or_inv_mem yE).resolve_right hyinv
        have hy_lt : O.valuation yE < 1 := by
          have hgt : 1 < O.valuation yE⁻¹ := not_le.mp (fun h ↦ hyinv ((O.valuation_le_one_iff yE⁻¹).mp h))
          rw [map_inv₀] at hgt
          exact (one_lt_inv₀ (O.valuation.pos_iff.mpr hy_ne)).mp hgt
        obtain ⟨A, B, hbez⟩ := hsep
        have hbezE : Polynomial.aeval xE A * yE ^ 2 +
            Polynomial.aeval xE B * Polynomial.aeval xE f.derivative = 1 := by
          have := congrArg (Polynomial.aeval xE) hbez
          simpa [map_add, map_mul, ← heqE] using this
        have hA_le : O.valuation (Polynomial.aeval xE A) ≤ 1 :=
          (O.valuation_le_one_iff _).mpr (hpoly_mem A xE hxO)
        have hB_le : O.valuation (Polynomial.aeval xE B) ≤ 1 :=
          (O.valuation_le_one_iff _).mpr (hpoly_mem B xE hxO)
        have hAy2_lt : O.valuation (Polynomial.aeval xE A * yE ^ 2) < 1 := by
          rw [map_mul, map_pow]
          calc O.valuation (Polynomial.aeval xE A) * O.valuation yE ^ 2
              ≤ 1 * O.valuation yE ^ 2 := by gcongr
            _ < 1 := by simpa using pow_lt_one₀ zero_le hy_lt (by norm_num)
        have hBf'_eq : O.valuation (Polynomial.aeval xE B * Polynomial.aeval xE f.derivative) = 1 := by
          have hsub : Polynomial.aeval xE B * Polynomial.aeval xE f.derivative =
              1 - Polynomial.aeval xE A * yE ^ 2 := by linear_combination hbezE
          rw [hsub, O.valuation.map_one_sub_of_lt hAy2_lt]
        have hf'_ge : 1 ≤ O.valuation (Polynomial.aeval xE f.derivative) := by
          rw [map_mul] at hBf'_eq
          by_contra hlt; push Not at hlt
          have : O.valuation (Polynomial.aeval xE B) * O.valuation (Polynomial.aeval xE f.derivative) < 1 := by
            calc O.valuation (Polynomial.aeval xE B) * O.valuation (Polynomial.aeval xE f.derivative)
                ≤ 1 * O.valuation (Polynomial.aeval xE f.derivative) := by gcongr
              _ < 1 := by simpa using hlt
          exact this.ne hBf'_eq
        have hf'_ne : Polynomial.aeval xE f.derivative ≠ 0 := by
          intro h0; rw [h0, map_zero] at hf'_ge; exact not_lt.mpr hf'_ge zero_lt_one
        have hf'_invO : (Polynomial.aeval xE f.derivative)⁻¹ ∈ O := by
          rw [← O.valuation_le_one_iff, map_inv₀]
          exact inv_le_one_of_one_le₀ hf'_ge
        -- Differentiate `yE^2 = aeval xE f`: `(2 : E) * yE • D yE = (aeval xE f') • D xE`.
        have hdiff : (2 * yE) • D k E yE = (Polynomial.aeval xE f.derivative) • D k E xE := by
          have h1 := congrArg (D k E) heqE
          rw [kaehler_D_aeval, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul E, smul_smul] at h1
          simpa [pow_one] using h1
        have h2O : (2 : E) ∈ O := by
          have : (2 : E) = algebraMap k E 2 := (map_ofNat (algebraMap k E) 2).symm
          rw [this]; exact hOk 2
        refine Theorems.Bridge.isRegularOn_of_smul_D_eq
          (c := xE ^ (i : ℕ) * 2 * (Polynomial.aeval xE f.derivative)⁻¹)
          (O.mul_mem _ _ (O.mul_mem _ _ (pow_mem hxO _) h2O) hf'_invO) hyO ?_
        calc (xE ^ (i : ℕ) / yE) • D k E xE
            = (xE ^ (i : ℕ) * (yE⁻¹ * (Polynomial.aeval xE f.derivative)⁻¹)) •
                ((Polynomial.aeval xE f.derivative) • D k E xE) := by
              rw [smul_smul]; congr 1; field_simp [hy_ne, hf'_ne]
          _ = (xE ^ (i : ℕ) * (yE⁻¹ * (Polynomial.aeval xE f.derivative)⁻¹)) •
                ((2 * yE) • D k E yE) := by rw [← hdiff]
          _ = (xE ^ (i : ℕ) * 2 * (Polynomial.aeval xE f.derivative)⁻¹) • D k E yE := by
              rw [smul_smul]; congr 1; field_simp [hy_ne, hf'_ne]
    · -- Chart 3: `xE ∉ O`, so `z = xE⁻¹ ∈ O` with `O.valuation z < 1`, `w = yE * z^3`.
      set z : E := xE⁻¹
      set w : E := yE * z ^ 3
      have hzO : z ∈ O := (O.mem_or_inv_mem xE).resolve_left hxO
      have hz_lt : O.valuation z < 1 := by
        have hgt : 1 < O.valuation xE := not_le.mp (fun h ↦ hxO ((O.valuation_le_one_iff xE).mp h))
        dsimp only [z]; rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hw_ne : w ≠ 0 := mul_ne_zero hy_ne (pow_ne_zero 3 (inv_ne_zero hx_ne))
      -- Reciprocal sextic `F(Z) = ∑_{j=0}^6 f.coeff (6 - j) * Z^j` satisfies `w^2 = aeval z F`!
      let F : Polynomial k := ∑ j ∈ Finset.range 7, Polynomial.C (f.coeff (6 - j)) * Polynomial.X ^ j
      have hw2 : w ^ 2 = Polynomial.aeval z F := by
        have hF_eval : Polynomial.aeval z F = z ^ 6 * Polynomial.aeval xE f := by
          simp only [F, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          rw [Polynomial.aeval_eq_sum_range' (n := 7) (by omega), Finset.mul_sum]
          refine Finset.sum_bij (fun j _ ↦ 6 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_range] at hj ⊢; omega
          · intro j₁ h1 j₂ h2 heq; rw [mem_range] at h1 h2; omega
          · intro j hj; rw [mem_range] at hj
            exact ⟨6 - j, mem_range.mpr (by omega), by omega⟩
          · intro j hj
            rw [mem_range] at hj
            rw [Algebra.smul_def]
            have hpow : z ^ 6 * xE ^ (6 - j) = z ^ j := by
              calc z ^ 6 * xE ^ (6 - j)
                  = z ^ j * (z ^ (6 - j) * xE ^ (6 - j)) := by
                    rw [← mul_assoc, ← pow_add, show j + (6 - j) = 6 by omega]
                _ = z ^ j * ((xE⁻¹ * xE) ^ (6 - j)) := by dsimp only [z]; rw [mul_pow]
                _ = z ^ j := by rw [inv_mul_cancel₀ hx_ne, one_pow, mul_one]
            rw [mul_left_comm, hpow]
        rw [hF_eval, ← heqE]
        dsimp only [w]; ring
      -- Express `(xE^i / yE) dx = -(z^(1 - i) / w) dz`!
      have hdx_dz : (xE ^ (i : ℕ) / yE) • D k E xE = (-(z ^ (1 - (i : ℕ)) / w)) • D k E z := by
        have hinv : D k E z = (-(z ^ 2)) • D k E xE := by
          change D k E xE⁻¹ = (-(xE⁻¹ ^ 2)) • D k E xE
          rw [Derivation.leibniz_inv, neg_smul]
        have hinv2 : D k E xE = (-(xE ^ 2)) • D k E z := by
          rw [hinv, smul_smul]
          have h1 : (-(xE ^ 2)) * (-(z ^ 2)) = 1 := by
            rw [neg_mul_neg, ← mul_pow, show xE * z = 1 from mul_inv_cancel₀ hx_ne, one_pow]
          rw [h1, one_smul]
        rw [hinv2, smul_smul]
        congr 1
        fin_cases i
        · have hgoal : (1 / yE) * (-(xE ^ 2)) = -(z / w) := by
            have hz_eq : z = xE⁻¹ := rfl
            have hw_eq : w = yE * z ^ 3 := rfl
            rw [hw_eq, hz_eq]
            field_simp [hx_ne, hy_ne]
          simpa using hgoal
        · have hgoal : (xE / yE) * (-(xE ^ 2)) = -(1 / w) := by
            have hz_eq : z = xE⁻¹ := rfl
            have hw_eq : w = yE * z ^ 3 := rfl
            rw [hw_eq, hz_eq]
            field_simp [hx_ne, hy_ne]
          simpa using hgoal
      by_cases hwinv : w⁻¹ ∈ O
      · -- Subchart 3a: `w⁻¹ ∈ O`: `-(z^(1-i) * w⁻¹) dz` is regular on `O`!
        refine Theorems.Bridge.isRegularOn_of_smul_D_eq
          (c := -(z ^ (1 - (i : ℕ)) * w⁻¹))
          (neg_mem (O.mul_mem _ _ (pow_mem hzO _) hwinv)) hzO ?_
        rw [hdx_dz, div_eq_mul_inv]
      · -- Subchart 3b: `w⁻¹ ∉ O` (`w ∈ O`, `O.valuation w < 1`). Impossible for `deg f = 6`, uses `F'(0) ≠ 0` for `deg f = 5`!
        have hwO : w ∈ O := (O.mem_or_inv_mem w).resolve_right hwinv
        have hw_lt : O.valuation w < 1 := by
          have hgt : 1 < O.valuation w⁻¹ := not_le.mp (fun h ↦ hwinv ((O.valuation_le_one_iff w⁻¹).mp h))
          rw [map_inv₀] at hgt
          exact (one_lt_inv₀ (O.valuation.pos_iff.mpr hw_ne)).mp hgt
        by_cases hdeg6 : f.natDegree = 6
        · -- `f.coeff 6 ≠ 0`, so `O.valuation (aeval z F) = 1`, contradicting `O.valuation (w^2) < 1`!
          exfalso
          have hlc6 : f.coeff 6 ≠ 0 := hdeg6 ▸ Polynomial.leadingCoeff_ne_zero.mpr hf_ne
          have hF_split : Polynomial.aeval z F =
              algebraMap k E (f.coeff 6) +
              ∑ j ∈ Finset.Icc 1 6, algebraMap k E (f.coeff (6 - j)) * z ^ j := by
            simp only [F, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
            have hrange : Finset.range 7 = insert 0 (Finset.Icc 1 6) := by decide
            rw [hrange, Finset.sum_insert (by decide)]
            simp
          have htail_lt : O.valuation (∑ j ∈ Finset.Icc 1 6, algebraMap k E (f.coeff (6 - j)) * z ^ j) < 1 := by
            refine Valuation.map_sum_lt O.valuation one_ne_zero fun j hj ↦ ?_
            have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
            rw [map_mul, map_pow]
            have hc : O.valuation (algebraMap k E (f.coeff (6 - j))) ≤ 1 :=
              (O.valuation_le_one_iff _).mpr (hOk _)
            calc O.valuation (algebraMap k E (f.coeff (6 - j))) * O.valuation z ^ j
                ≤ 1 * O.valuation z ^ j := by gcongr
              _ < 1 := by simpa using pow_lt_one₀ zero_le hz_lt (by omega)
          have hlead_val : O.valuation (algebraMap k E (f.coeff 6)) = 1 := by
            have hle1 := (O.valuation_le_one_iff (algebraMap k E (f.coeff 6))).mpr (hOk (f.coeff 6))
            have hle2 := (O.valuation_le_one_iff ((algebraMap k E (f.coeff 6))⁻¹)).mpr
              (by rw [← map_inv₀]; exact hOk (f.coeff 6)⁻¹)
            rw [map_inv₀] at hle2
            have hpos : 0 < O.valuation (algebraMap k E (f.coeff 6)) :=
              O.valuation.pos_iff.mpr ((map_ne_zero (algebraMap k E)).mpr hlc6)
            exact le_antisymm hle1 (inv_le_one_iff₀.mp hle2 |>.resolve_left (not_le.mpr hpos))
          have hFval : O.valuation (Polynomial.aeval z F) = 1 := by
            rw [hF_split, Valuation.map_add_eq_of_lt_left O.valuation (by rwa [hlead_val]), hlead_val]
          have hw2_lt : O.valuation (w ^ 2) < 1 := by
            rw [map_pow]; exact pow_lt_one₀ zero_le hw_lt (by norm_num)
          rw [hw2, hFval] at hw2_lt
          exact lt_irrefl _ hw2_lt
        · -- `f.natDegree = 5`: `F'(0) = f.coeff 5 ≠ 0`, so `O.valuation (aeval z F') = 1`!
          have hdeg5 : f.natDegree = 5 := by omega
          have hlc5 : f.coeff 5 ≠ 0 := hdeg5 ▸ Polynomial.leadingCoeff_ne_zero.mpr hf_ne
          have hF'_split : Polynomial.aeval z F.derivative =
              algebraMap k E (f.coeff 5) +
              ∑ j ∈ Finset.Icc (2 : ℕ) 6, algebraMap k E ((j : k) * f.coeff (6 - j)) * z ^ (j - 1) := by
            have hderiv : F.derivative =
                ∑ j ∈ Finset.range 7, Polynomial.C ((j : k) * f.coeff (6 - j)) * Polynomial.X ^ (j - 1) := by
              simp only [F, map_sum, Polynomial.derivative_C_mul_X_pow]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rcases j with _ | j
              · simp
              · simp only [Nat.add_sub_cancel, Polynomial.C_mul, map_natCast]
                ring
            rw [hderiv]
            simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
            have hrange : Finset.range 7 = insert 0 (insert 1 (Finset.Icc (2 : ℕ) 6)) := by decide
            rw [hrange, Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
            simp
          have htail_lt : O.valuation (∑ j ∈ Finset.Icc (2 : ℕ) 6,
              algebraMap k E ((j : k) * f.coeff (6 - j)) * z ^ (j - 1)) < 1 := by
            refine Valuation.map_sum_lt O.valuation one_ne_zero fun j hj ↦ ?_
            have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
            rw [map_mul, map_pow]
            have hc : O.valuation (algebraMap k E ((j : k) * f.coeff (6 - j))) ≤ 1 :=
              (O.valuation_le_one_iff _).mpr (hOk _)
            calc O.valuation (algebraMap k E ((j : k) * f.coeff (6 - j))) * O.valuation z ^ (j - 1)
                ≤ 1 * O.valuation z ^ (j - 1) := by gcongr
              _ < 1 := by simpa using pow_lt_one₀ zero_le hz_lt (by omega)
          have hlead_val : O.valuation (algebraMap k E (f.coeff 5)) = 1 := by
            have hle1 := (O.valuation_le_one_iff (algebraMap k E (f.coeff 5))).mpr (hOk (f.coeff 5))
            have hle2 := (O.valuation_le_one_iff ((algebraMap k E (f.coeff 5))⁻¹)).mpr
              (by rw [← map_inv₀]; exact hOk (f.coeff 5)⁻¹)
            rw [map_inv₀] at hle2
            have hpos : 0 < O.valuation (algebraMap k E (f.coeff 5)) :=
              O.valuation.pos_iff.mpr ((map_ne_zero (algebraMap k E)).mpr hlc5)
            exact le_antisymm hle1 (inv_le_one_iff₀.mp hle2 |>.resolve_left (not_le.mpr hpos))
          have hF'val : O.valuation (Polynomial.aeval z F.derivative) = 1 := by
            rw [hF'_split, Valuation.map_add_eq_of_lt_left O.valuation (by rwa [hlead_val]), hlead_val]
          have hF'_ne : Polynomial.aeval z F.derivative ≠ 0 := by
            intro h0; rw [h0, map_zero] at hF'val; exact zero_ne_one hF'val
          have hF'_invO : (Polynomial.aeval z F.derivative)⁻¹ ∈ O := by
            rw [← O.valuation_le_one_iff, map_inv₀, hF'val, inv_one]
          have hdiffw : (2 * w) • D k E w = (Polynomial.aeval z F.derivative) • D k E z := by
            have h1 := congrArg (D k E) hw2
            rw [kaehler_D_aeval, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul E, smul_smul] at h1
            simpa [pow_one] using h1
          have h2O : (2 : E) ∈ O := by
            have : (2 : E) = algebraMap k E 2 := (map_ofNat (algebraMap k E) 2).symm
            rw [this]; exact hOk 2
          refine Theorems.Bridge.isRegularOn_of_smul_D_eq
            (c := -(z ^ (1 - (i : ℕ)) * 2 * (Polynomial.aeval z F.derivative)⁻¹))
            (neg_mem (O.mul_mem _ _ (O.mul_mem _ _ (pow_mem hzO _) h2O) hF'_invO)) hwO ?_
          rw [hdx_dz]
          calc (-(z ^ (1 - (i : ℕ)) / w)) • D k E z
              = (-(z ^ (1 - (i : ℕ)) * (w⁻¹ * (Polynomial.aeval z F.derivative)⁻¹))) •
                  ((Polynomial.aeval z F.derivative) • D k E z) := by
                rw [smul_smul]; congr 1; field_simp [hw_ne, hF'_ne]
            _ = (-(z ^ (1 - (i : ℕ)) * (w⁻¹ * (Polynomial.aeval z F.derivative)⁻¹))) •
                  ((2 * w) • D k E w) := by rw [← hdiffw]
            _ = (-(z ^ (1 - (i : ℕ)) * 2 * (Polynomial.aeval z F.derivative)⁻¹)) • D k E w := by
                rw [smul_smul]; congr 1; field_simp [hw_ne, hF'_ne]

/-- **Direct 3-Chart Regular-Differential `IsGeneralType` Proof for Hyperelliptic Curves (`deg f ∈ {5, 6}`).**
Over any algebraically closed field `k` of characteristic zero, for ANY separable polynomial
`f : k[X]` of degree `5` or `6` and ANY `(x, y)` in an extension `L / k` satisfying `y² = f(x)`,
the generated intermediate field `k(x, y)` is of general type (`FunctionField.IsGeneralType k _`).
Adapts `Theorems.Bridge.FermatForms` to `ω = dx / y`, `x ω = x dx / y` across the three charts
`(x ∈ O, y⁻¹ ∈ O)`, `(x ∈ O, y⁻¹ ∉ O)` (using Bézout for `f`), and `x ∉ O` (using `z = x⁻¹, w = y z³`). -/
theorem hyperelliptic_isGeneralType_of_separable {k L : Type} [Field k] [IsAlgClosed k]
    [CharZero k] [Field L] [Algebra k L] {f : Polynomial k} (hsep : f.Separable)
    (hd5 : 5 ≤ f.natDegree) (hd6 : f.natDegree ≤ 6) {x y : L}
    (heq : y ^ 2 = Polynomial.aeval x f) :
    FunctionField.IsGeneralType k (IntermediateField.adjoin k ({x, y} : Set L)) := by
  let E := IntermediateField.adjoin k ({x, y} : Set L)
  let xE : E := ⟨x, subset_adjoin k _ (Set.mem_insert x {y})⟩
  let yE : E := ⟨y, subset_adjoin k _ (Set.mem_insert_of_mem x rfl)⟩
  have hgen : IntermediateField.adjoin k ({xE, yE} : Set E) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_top, IntermediateField.lift_adjoin]
    congr 1; ext z; simp [xE, yE]
  have heqE : yE ^ 2 = Polynomial.aeval xE f := by
    have hcoe : (Polynomial.aeval xE f : L) = Polynomial.aeval x f :=
      (Polynomial.aeval_algHom_apply E.val xE f).symm
    exact Subtype.ext (by simpa [xE, yE, hcoe] using heq)
  exact hyperelliptic_isGeneralType_of_adjoin_eq_top hsep hd5 hd6 hgen heqE

/-- **Uniform Hyperelliptic Point Count (`deg f ∈ {5, 6}`) over Every Number Field `K`.**
For EVERY number field `K` and EVERY separable polynomial `f ∈ K[X]` of degree `5` or `6`,
`#{(x, y) ∈ K × K | y² = f.eval x} ≤ ack 9 (max 6 (finrank ℚ K) + 1)` — completely uniform
in all coefficients of `f`. -/
theorem uniform_hyperelliptic_point_count {K : Type} [Field K] [NumberField K]
    {f : Polynomial K} (hsep : f.Separable) (hd5 : 5 ≤ f.natDegree) (hd6 : f.natDegree ≤ 6) :
    {(x, y) : K × K | y ^ 2 = f.eval x}.encard ≤ ack 9 (max 6 (finrank ℚ K) + 1) := by
  let k := AlgebraicClosure K
  let ι : K →+* k := algebraMap K k
  have : CharZero k := charZero_of_injective_algebraMap ι.injective
  let f_k : Polynomial k := f.map ι
  have hsep_k : f_k.Separable := hsep.map
  have hdeg_k : f_k.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective f
  let D : ℕ := max 6 (finrank ℚ K)
  have h2D : 2 ≤ D := le_trans (by norm_num) (le_max_left 6 _)
  let G : MvPolynomial (Fin 2) k :=
    MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f_k
  let X : Set (Fin 2 → k) := {p | MvPolynomial.eval p G = 0}
  have hG_deg : G.totalDegree ≤ D := by
    have hsum_deg : ∀ (s : Finset ℕ) (g : ℕ → MvPolynomial (Fin 2) k),
        (∀ j ∈ s, (g j).totalDegree ≤ 6) → (∑ j ∈ s, g j).totalDegree ≤ 6 := by
      classical
      intro s g
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hle
        rw [Finset.sum_insert ha]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (hle a (mem_insert_self a s)) (ih fun j hj ↦ hle j (mem_insert_of_mem hj)))
    have hdeg_f : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f_k).totalDegree ≤ 6 := by
      rw [Polynomial.aeval_eq_sum_range]
      refine hsum_deg _ _ fun j hj ↦ ?_
      have hj6 : j ≤ 6 := by have := mem_range.mp hj; omega
      rw [Algebra.smul_def]
      calc (MvPolynomial.C (f_k.coeff j) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ j).totalDegree
          ≤ (MvPolynomial.C (f_k.coeff j)).totalDegree + ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ j).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + j * (MvPolynomial.X 0 : MvPolynomial (Fin 2) k).totalDegree :=
            Nat.add_le_add (by simp) (MvPolynomial.totalDegree_pow _ _)
        _ ≤ 6 := by simp [MvPolynomial.totalDegree_X]; omega
    have hdeg_y : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2).totalDegree ≤ 2 := by
      calc ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2).totalDegree
          ≤ 2 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) k).totalDegree := MvPolynomial.totalDegree_pow _ _
        _ = 2 := by simp [MvPolynomial.totalDegree_X]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hdeg_y.trans (by omega)) (hdeg_f.trans (le_max_left _ _)))
  have hcut : IsCutOutInDegree D X :=
    ⟨{G}, by simpa using hG_deg, by ext p; simp [X]⟩
  have hgenType : ∀ (L : Type) [Field L] [Algebra k L],
      ∀ ξ ∈ MvPolynomial.zeroLocus L (MvPolynomial.vanishingIdeal k X),
        FunctionField.IsGeneralType k (IntermediateField.adjoin k (Set.range ξ)) := by
    intro L _ _ ξ hξ
    have hG_van : G ∈ MvPolynomial.vanishingIdeal k X := fun p hp ↦ hp
    have hG_zero : MvPolynomial.aeval ξ G = 0 := hξ G hG_van
    have heq_ξ : ξ 1 ^ 2 = Polynomial.aeval (ξ 0) f_k := by
      have hsub : MvPolynomial.aeval ξ G = ξ 1 ^ 2 - Polynomial.aeval (ξ 0) f_k := by
        simp only [G, map_sub, map_pow, MvPolynomial.aeval_X]
        congr 1
        rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Algebra.smul_def]
      exact sub_eq_zero.mp (hsub ▸ hG_zero)
    have hrange : Set.range ξ = {ξ 0, ξ 1} := by
      ext z; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hrange]
    exact hyperelliptic_isGeneralType_of_separable hsep_k (hdeg_k ▸ hd5) (hdeg_k ▸ hd6) heq_ξ
  -- Realize `K` as an `IntermediateField (adjoin ℚ ∅) k` of rank `≤ D`.
  have hind_empty : AlgebraicIndepOn ℚ id (∅ : Set k) := by
    rw [AlgebraicIndepOn]
    exact algebraicIndependent_empty_type
  let Ksub : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k :=
    { carrier := Set.range ι
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul ι a b⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add ι a b⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv₀ ι a⟩
      algebraMap_mem' := fun a ↦ by
        have ha : a.1 ∈ (⊥ : IntermediateField ℚ k) := by simpa using a.2
        obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp ha
        refine ⟨algebraMap ℚ K q, ?_⟩
        change ι (algebraMap ℚ K q) = a.1
        rw [← hq]
        exact (IsScalarTower.algebraMap_apply ℚ K k q).symm }
  have hrank : Module.rank (IntermediateField.adjoin ℚ (∅ : Set k)) Ksub ≤ D := by
    let b := Module.finBasis ℚ K
    let L : (Fin (finrank ℚ K) → IntermediateField.adjoin ℚ (∅ : Set k)) →ₗ[IntermediateField.adjoin ℚ (∅ : Set k)] Ksub :=
      { toFun := fun c ↦ ∑ i : Fin (finrank ℚ K), c i • (⟨ι (b i), ⟨b i, rfl⟩⟩ : Ksub)
        map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
    have hsurj : Function.Surjective L := by
      rintro ⟨y, a, rfl⟩
      refine ⟨fun i ↦ algebraMap ℚ (IntermediateField.adjoin ℚ (∅ : Set k)) (b.repr a i), ?_⟩
      apply Subtype.ext
      have ha_eq : a = ∑ i : Fin (finrank ℚ K), (b.repr a i) • b i := (b.sum_repr a).symm
      change Ksub.val (∑ i : Fin (finrank ℚ K),
        algebraMap ℚ (IntermediateField.adjoin ℚ (∅ : Set k)) (b.repr a i) •
          (⟨ι (b i), ⟨b i, rfl⟩⟩ : Ksub)) = ι a
      conv_rhs => rw [ha_eq]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, map_mul]
      exact congrArg (· * ι (b i)) (IsScalarTower.algebraMap_apply ℚ K k (b.repr a i)).symm
    have hle := LinearMap.rank_le_of_surjective L hsurj
    rw [rank_fun', Fintype.card_fin] at hle
    exact hle.trans (Nat.cast_le.mpr (le_max_right 6 _))
  have hcount := Theorems.bombieri_lang_uniform_count h2D hind_empty Ksub hrank hcut hgenType
  -- Inject `{(x, y) : K × K | y^2 = f.eval x}` into `{p ∈ X | ∀ i, p i ∈ Ksub}`!
  let Φ : K × K → (Fin 2 → k) := fun p ↦ ![ι p.1, ι p.2]
  have hmaps : Set.MapsTo Φ {(x, y) : K × K | y ^ 2 = f.eval x} {p ∈ X | ∀ i, p i ∈ Ksub} := by
    rintro ⟨x, y⟩ hxy
    refine ⟨?_, fun i ↦ by fin_cases i <;> exact ⟨_, rfl⟩⟩
    change MvPolynomial.eval ![ι x, ι y] G = 0
    have hev : MvPolynomial.eval ![ι x, ι y] G = (ι y) ^ 2 - f_k.eval (ι x) := by
      simp only [G, map_sub, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1
      rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Algebra.smul_def, mul_comm]
    rw [hev, sub_eq_zero, ← map_pow, hxy]
    exact (Polynomial.eval_map_apply ι x).symm
  have hinj : Set.InjOn Φ {(x, y) : K × K | y ^ 2 = f.eval x} := by
    rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    have h1 := congrFun heq 0; have h2 := congrFun heq 1
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    exact Prod.ext (ι.injective h1) (ι.injective h2)
  exact (Set.encard_le_encard_of_injOn hmaps hinj).trans hcount

/-- **Exact Case-4 Fiber Four-Term Equation, Determinant, and Exceptional Characterizations.** -/
theorem case4_fiber_four_term_and_determinant {K : Type} [Field K] {u t a b : K}
    (hu1 : u ≠ 1) (ha1 : a + 1 ≠ 0) (hb1 : b + 1 ≠ 0) :
    (phiU u a * phiU u b = t ↔
      (1 - t) * a * b + (u - t) * a + (u - t) * b + (u ^ 2 - t) = 0) ∧
    (1 - t) * (u ^ 2 - t) - (u - t) ^ 2 = -t * (u - 1) ^ 2 ∧
    (phiU u a * phiU u b = 1 ↔ a + b + u + 1 = 0) ∧
    (phiU u a * phiU u b = u ^ 2 ↔ (u + 1) * a * b + u * (a + b) = 0) := by
  have h1_gen (t' : K) : phiU u a * phiU u b = t' ↔
      (1 - t') * a * b + (u - t') * a + (u - t') * b + (u ^ 2 - t') = 0 := by
    unfold phiU
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero ha1 hb1)]
    constructor <;> intro h <;> linear_combination h
  have hdet : (1 - t) * (u ^ 2 - t) - (u - t) ^ 2 = -t * (u - 1) ^ 2 := by ring
  have ht1 : phiU u a * phiU u b = 1 ↔ a + b + u + 1 = 0 := by
    have hsub := h1_gen 1
    have hfact : (1 - 1) * a * b + (u - 1) * a + (u - 1) * b + (u ^ 2 - 1) =
        (u - 1) * (a + b + u + 1) := by ring
    rw [hsub, hfact, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left (sub_ne_zero.mpr hu1), fun h ↦ Or.inr h⟩
  have htu2 : phiU u a * phiU u b = u ^ 2 ↔ (u + 1) * a * b + u * (a + b) = 0 := by
    have hsub := h1_gen (u ^ 2)
    have hfact : (1 - u ^ 2) * a * b + (u - u ^ 2) * a + (u - u ^ 2) * b + (u ^ 2 - u ^ 2) =
        (1 - u) * ((u + 1) * a * b + u * (a + b)) := by ring
    rw [hsub, hfact, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left (sub_ne_zero.mpr hu1.symm), fun h ↦ Or.inr h⟩
  exact ⟨h1_gen t, hdet, ht1, htu2⟩

/-- Helper: every element of an `r`-generated subgroup `Subgroup.closure (Set.range g)` decomposes
as `γ * x ^ m` where `γ` ranges over at most `m ^ r` canonical coset representatives! -/
private theorem exists_pow_coset_decomp {K : Type} [Field K] {r m : ℕ} (hm : 0 < m)
    (g : Fin r → Kˣ) {a : Kˣ} (ha : a ∈ Subgroup.closure (Set.range g)) :
    ∃ (e : Fin r → Fin m) (x : Kˣ), a = (∏ i : Fin r, g i ^ (e i).val) * x ^ m := by
  -- Define the homomorphism `φ : (Fin r → ℤ) →* Kˣ` sending `v ↦ ∏ i, g i ^ v i`.
  let φ : (Fin r → Multiplicative ℤ) →* Kˣ :=
    { toFun := fun v ↦ ∏ i : Fin r, g i ^ (Multiplicative.toAdd (v i))
      map_one' := by simp
      map_mul' := fun v w ↦ by
        simp only [Pi.mul_apply, toAdd_mul, zpow_add, Finset.prod_mul_distrib] }
  have hrange : Subgroup.closure (Set.range g) ≤ φ.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i₀, rfl⟩
    refine ⟨fun i ↦ if i = i₀ then Multiplicative.ofAdd (1 : ℤ) else 1, ?_⟩
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (mem_univ i₀) h
  obtain ⟨v, hv⟩ := hrange ha
  let e : Fin r → Fin m := fun i ↦
    ⟨Int.toNat ((Multiplicative.toAdd (v i)) % (m : ℤ)), by
      have hm_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      have h1 := Int.emod_nonneg (Multiplicative.toAdd (v i)) hm_z.ne'
      have h2 := Int.emod_lt_of_pos (Multiplicative.toAdd (v i)) hm_z
      omega⟩
  let x : Kˣ := ∏ i : Fin r, g i ^ ((Multiplicative.toAdd (v i)) / (m : ℤ))
  refine ⟨e, x, ?_⟩
  rw [← hv]
  simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, x, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_natCast (g i) (e i).val, ← zpow_natCast (g i ^ _) m, ← zpow_mul, ← zpow_add]
  congr 1
  have hm_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have h1 := Int.emod_nonneg (Multiplicative.toAdd (v i)) hm_z.ne'
  have hcast : ((e i).val : ℤ) = (Multiplicative.toAdd (v i)) % (m : ℤ) := Int.toNat_of_nonneg h1
  rw [hcast, mul_comm _ (m : ℤ), add_comm]
  exact (Int.mul_ediv_add_emod (Multiplicative.toAdd (v i)) (m : ℤ)).symm

/-- Helper: separability of `c * (X^n - a)` in characteristic zero when `c ≠ 0, a ≠ 0, n ≥ 1`. -/
private theorem separable_C_mul_X_pow_add_C {K : Type} [Field K] [CharZero K]
    {n : ℕ} (hn : n ≠ 0) {c a : K} (hc : c ≠ 0) (ha : a ≠ 0) :
    (Polynomial.C c * Polynomial.X ^ n + Polynomial.C a : Polynomial K).Separable := by
  have heq : Polynomial.C c * Polynomial.X ^ n + Polynomial.C a =
      Polynomial.C c * (Polynomial.X ^ n - Polynomial.C (-a / c)) := by
    rw [mul_sub, ← Polynomial.C_mul]
    have : c * (-a / c) = -a := by field_simp [hc]
    rw [this, map_neg, sub_neg_eq_add]
  rw [heq]
  have hne : (-a / c : K) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hc
  exact (Polynomial.separable_X_pow_sub_C (-a / c) (Nat.cast_ne_zero.mpr hn) hne).unit_mul
    (Polynomial.isUnit_C.mpr hc.isUnit)

/-- **Pillar 3A — Unified Bounded-Rank Fiber Bound (Generic Sextic + Exceptional Quintics).**
For EVERY number field `K`, EVERY `u ∈ K \ {0, 1}`, subgroups `Γ₁, Γ₂ ≤ Kˣ` generated by
`r₁, r₂` elements, finite sets `A' ⊆ Γ₁ \ {-1, -u}` and `B' ⊆ Γ₂ \ {-1, -u}`, and EVERY
non-exceptional target `t ∈ Kˣ` (`t ≠ u`, and if `u = -1` then `t ≠ 1`):
`#{(a, b) ∈ A' × B' | φ_u(a) * φ_u(b) = t} ≤ 5 ^ r₁ * 2 ^ r₂ * ack 9 (max 6 (finrank ℚ K) + 1)`. -/
theorem case4_subgroup_fiber_card_le {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {u t : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (ht0 : t ≠ 0) (htu : t ≠ u)
    (ht_m1 : u = -1 → t ≠ 1)
    {r₁ r₂ : ℕ} (g₁ : Fin r₁ → Kˣ) (g₂ : Fin r₂ → Kˣ)
    {A' B' : Finset K}
    (hA_sub : ∀ a ∈ A', ∃ a' : Kˣ, (a' : K) = a ∧ a' ∈ Subgroup.closure (Set.range g₁))
    (hB_sub : ∀ b ∈ B', ∃ b' : Kˣ, (b' : K) = b ∧ b' ∈ Subgroup.closure (Set.range g₂))
    (hA1 : (-1 : K) ∉ A') (hB1 : (-1 : K) ∉ B') :
    #((A' ×ˢ B').filter (fun p ↦ phiU u p.1 * phiU u p.2 = t)) ≤
      5 ^ r₁ * 2 ^ r₂ * ack 9 (max 6 (finrank ℚ K) + 1) := by
  classical
  set B_ack := ack 9 (max 6 (finrank ℚ K) + 1)
  set Fib := (A' ×ˢ B').filter (fun p ↦ phiU u p.1 * phiU u p.2 = t)
  -- Helper: bound `#Fib` by splitting across coset pairs `(e₁, e₂) : (Fin r₁ → Fin m₁) × (Fin r₂ → Fin 2)`.
  have hcoset_split {m₁ : ℕ} (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ 5)
      (hper : ∀ (e₁ : Fin r₁ → Fin m₁) (e₂ : Fin r₂ → Fin 2),
        let γ₁ : K := ∏ i : Fin r₁, (g₁ i : K) ^ (e₁ i).val
        let γ₂ : K := ∏ i : Fin r₂, (g₂ i : K) ^ (e₂ i).val;
        #{p ∈ Fib | ∃ x y : Kˣ, p.1 = γ₁ * (x : K) ^ m₁ ∧ p.2 = γ₂ * (y : K) ^ 2} ≤ B_ack) :
      #Fib ≤ 5 ^ r₁ * 2 ^ r₂ * B_ack := by
    let part (e : (Fin r₁ → Fin m₁) × (Fin r₂ → Fin 2)) : Finset (K × K) :=
      Fib.filter (fun p ↦ ∃ x y : Kˣ,
        p.1 = (∏ i : Fin r₁, (g₁ i : K) ^ (e.1 i).val) * (x : K) ^ m₁ ∧
        p.2 = (∏ i : Fin r₂, (g₂ i : K) ^ (e.2 i).val) * (y : K) ^ 2)
    have hcover : Fib ⊆ Finset.univ.biUnion part := by
      intro p hp
      obtain ⟨hAB, -⟩ := mem_filter.mp hp
      obtain ⟨a', ha'eq, ha'mem⟩ := hA_sub p.1 (mem_product.mp hAB).1
      obtain ⟨b', hb'eq, hb'mem⟩ := hB_sub p.2 (mem_product.mp hAB).2
      obtain ⟨e₁, x, hx⟩ := exists_pow_coset_decomp hm₁ g₁ ha'mem
      obtain ⟨e₂, y, hy⟩ := exists_pow_coset_decomp (by norm_num : 0 < 2) g₂ hb'mem
      refine mem_biUnion.mpr ⟨(e₁, e₂), mem_univ _, mem_filter.mpr ⟨hp, x, y, ?_, ?_⟩⟩
      · rw [← ha'eq, hx]; push_cast; rfl
      · rw [← hb'eq, hy]; push_cast; rfl
    calc #Fib ≤ #(Finset.univ.biUnion part) := card_le_card hcover
      _ ≤ ∑ e : (Fin r₁ → Fin m₁) × (Fin r₂ → Fin 2), #(part e) := Finset.card_biUnion_le
      _ ≤ ∑ _e : (Fin r₁ → Fin m₁) × (Fin r₂ → Fin 2), B_ack :=
          Finset.sum_le_sum fun e _ ↦ hper e.1 e.2
      _ = m₁ ^ r₁ * 2 ^ r₂ * B_ack := by
          rw [Finset.sum_const, smul_eq_mul, card_univ, Fintype.card_prod,
            Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_fin, Fintype.card_fin]
      _ ≤ 5 ^ r₁ * 2 ^ r₂ * B_ack :=
          Nat.mul_le_mul_right B_ack (Nat.mul_le_mul_right (2 ^ r₂) (Nat.pow_le_pow_left hm₁_le r₁))
  by_cases ht1 : t = 1
  · -- Exceptional fiber `t = 1` with `u ≠ -1`: `a + b + (u + 1) = 0`, quintic `Z² = -γ₂ (γ₁ x⁵ + u + 1)`!
    subst ht1
    have hu_m1 : u + 1 ≠ 0 := fun h0 ↦ ht_m1 (eq_neg_of_add_eq_zero_left h0) rfl
    refine hcoset_split (m₁ := 5) (by norm_num) le_rfl fun e₁ e₂ ↦ ?_
    set γ₁ : K := ∏ i : Fin r₁, (g₁ i : K) ^ (e₁ i).val
    set γ₂ : K := ∏ i : Fin r₂, (g₂ i : K) ^ (e₂ i).val
    have hγ₁ : γ₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (g₁ i).ne_zero
    have hγ₂ : γ₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (g₂ i).ne_zero
    let f : Polynomial K := Polynomial.C (-γ₂ * γ₁) * Polynomial.X ^ 5 + Polynomial.C (-γ₂ * (u + 1))
    have hsep : f.Separable :=
      separable_C_mul_X_pow_add_C (by norm_num) (mul_ne_zero (neg_ne_zero.mpr hγ₂) hγ₁)
        (mul_ne_zero (neg_ne_zero.mpr hγ₂) hu_m1)
    have hdeg : f.natDegree = 5 := by
      have hne : (-γ₂ * γ₁ : K) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hγ₂) hγ₁
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X_pow]
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X_pow]
        norm_num
    have hpts := uniform_hyperelliptic_point_count hsep (by omega) (by omega)
    set Ssub := Fib.filter (fun p ↦ ∃ x y : Kˣ, p.1 = γ₁ * (x : K) ^ 5 ∧ p.2 = γ₂ * (y : K) ^ 2)
    choose xfun yfun hxf hyf using fun p : Ssub ↦ (mem_filter.mp p.2).2
    let Ψ : K × K → K × K := fun p ↦
      if hp : p ∈ Ssub then ((xfun ⟨p, hp⟩ : K), γ₂ * (yfun ⟨p, hp⟩ : K)) else (0, 0)
    have hmaps : Set.MapsTo Ψ (Ssub : Set (K × K)) {(x, z) : K × K | z ^ 2 = f.eval x} := by
      intro p hp
      have hp' : p ∈ Ssub := hp
      simp only [Ψ, hp', ↓reduceDIte, Set.mem_ofPred_eq]
      have hpFib := (mem_filter.mp hp').1
      obtain ⟨hAB, hphi⟩ := mem_filter.mp hpFib
      have ha1 : p.1 + 1 ≠ 0 := add_ne_zero_of_neg_notMem hA1 (mem_product.mp hAB).1
      have hb1 : p.2 + 1 ≠ 0 := add_ne_zero_of_neg_notMem hB1 (mem_product.mp hAB).2
      have hlin := (case4_fiber_four_term_and_determinant (t := 1) hu1 ha1 hb1).2.2.1.mp hphi
      have hx_eq := hxf ⟨p, hp'⟩; have hy_eq := hyf ⟨p, hp'⟩
      simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      rw [hx_eq, hy_eq] at hlin
      linear_combination γ₂ * hlin
    have hinj : Set.InjOn Ψ (Ssub : Set (K × K)) := by
      intro p₁ h1 p₂ h2 heq
      have h1' : p₁ ∈ Ssub := h1
      have h2' : p₂ ∈ Ssub := h2
      simp only [Ψ, h1', h2', ↓reduceDIte] at heq
      have hx_same : (xfun ⟨p₁, h1'⟩ : K) = (xfun ⟨p₂, h2'⟩ : K) := congrArg Prod.fst heq
      have hy_same : (yfun ⟨p₁, h1'⟩ : K) = (yfun ⟨p₂, h2'⟩ : K) :=
        mul_left_cancel₀ hγ₂ (congrArg Prod.snd heq)
      exact Prod.ext
        ((hxf ⟨p₁, h1'⟩).trans (by rw [hx_same]; exact (hxf ⟨p₂, h2'⟩).symm))
        ((hyf ⟨p₁, h1'⟩).trans (by rw [hy_same]; exact (hyf ⟨p₂, h2'⟩).symm))
    have hle := (Set.encard_le_encard_of_injOn hmaps hinj).trans hpts
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact_mod_cast hle
  · by_cases htu2 : t = u ^ 2
    · -- Exceptional fiber `t = u²` with `u ≠ -1`: `(u + 1) ab + u (a + b) = 0`, reciprocal quintic!
      subst htu2
      have hu_m1 : u + 1 ≠ 0 := by
        intro h0
        have hm1 : u = -1 := eq_neg_of_add_eq_zero_left h0
        apply ht_m1 hm1
        rw [hm1]; norm_num
      refine hcoset_split (m₁ := 5) (by norm_num) le_rfl fun e₁ e₂ ↦ ?_
      set γ₁ : K := ∏ i : Fin r₁, (g₁ i : K) ^ (e₁ i).val
      set γ₂ : K := ∏ i : Fin r₂, (g₂ i : K) ^ (e₂ i).val
      have hγ₁ : γ₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (g₁ i).ne_zero
      have hγ₂ : γ₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (g₂ i).ne_zero
      -- Put `x' = x⁻¹`, `y' = y⁻¹`: `u (γ₁⁻¹ x'^5 + γ₂⁻¹ y'^2) = -(u + 1)`, so
      -- `(u * y')^2 = -γ₂ * u * (u * γ₁⁻¹ * x'^5 + (u + 1))`!
      let f : Polynomial K :=
        Polynomial.C (-γ₂ * u ^ 2 * γ₁⁻¹) * Polynomial.X ^ 5 + Polynomial.C (-γ₂ * u * (u + 1))
      have hsep : f.Separable :=
        separable_C_mul_X_pow_add_C (by norm_num)
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hγ₂) (pow_ne_zero 2 hu0)) (inv_ne_zero hγ₁))
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hγ₂) hu0) hu_m1)
      have hdeg : f.natDegree = 5 := by
        have hne : (-γ₂ * u ^ 2 * γ₁⁻¹ : K) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hγ₂) (pow_ne_zero 2 hu0)) (inv_ne_zero hγ₁)
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X_pow]
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X_pow]
          norm_num
      have hpts := uniform_hyperelliptic_point_count hsep (by omega) (by omega)
      set Ssub := Fib.filter (fun p ↦ ∃ x y : Kˣ, p.1 = γ₁ * (x : K) ^ 5 ∧ p.2 = γ₂ * (y : K) ^ 2)
      choose xfun yfun hxf hyf using fun p : Ssub ↦ (mem_filter.mp p.2).2
      let Ψ : K × K → K × K := fun p ↦
        if hp : p ∈ Ssub then (((xfun ⟨p, hp⟩ : K))⁻¹, u * ((yfun ⟨p, hp⟩ : K))⁻¹) else (0, 0)
      have hmaps : Set.MapsTo Ψ (Ssub : Set (K × K)) {(x, z) : K × K | z ^ 2 = f.eval x} := by
        intro p hp
        have hp' : p ∈ Ssub := hp
        simp only [Ψ, hp', ↓reduceDIte, Set.mem_ofPred_eq]
        have hpFib := (mem_filter.mp hp').1
        obtain ⟨hAB, hphi⟩ := mem_filter.mp hpFib
        have ha1 : p.1 + 1 ≠ 0 := add_ne_zero_of_neg_notMem hA1 (mem_product.mp hAB).1
        have hb1 : p.2 + 1 ≠ 0 := add_ne_zero_of_neg_notMem hB1 (mem_product.mp hAB).2
        have hlin := (case4_fiber_four_term_and_determinant (t := u ^ 2) hu1 ha1 hb1).2.2.2.mp hphi
        have hx_eq := hxf ⟨p, hp'⟩; have hy_eq := hyf ⟨p, hp'⟩
        have hx0 : (xfun ⟨p, hp'⟩ : K) ≠ 0 := (xfun ⟨p, hp'⟩).ne_zero
        have hy0 : (yfun ⟨p, hp'⟩ : K) ≠ 0 := (yfun ⟨p, hp'⟩).ne_zero
        simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [hx_eq, hy_eq] at hlin
        field_simp [hγ₁, hγ₂, hx0, hy0]
        linear_combination hlin
      have hinj : Set.InjOn Ψ (Ssub : Set (K × K)) := by
        intro p₁ h1 p₂ h2 heq
        have h1' : p₁ ∈ Ssub := h1
        have h2' : p₂ ∈ Ssub := h2
        simp only [Ψ, h1', h2', ↓reduceDIte] at heq
        have hx_same : (xfun ⟨p₁, h1'⟩ : K) = (xfun ⟨p₂, h2'⟩ : K) := inv_injective (congrArg Prod.fst heq)
        have hy_same : (yfun ⟨p₁, h1'⟩ : K) = (yfun ⟨p₂, h2'⟩ : K) :=
          inv_injective (mul_left_cancel₀ hu0 (congrArg Prod.snd heq))
        exact Prod.ext
          ((hxf ⟨p₁, h1'⟩).trans (by rw [hx_same]; exact (hxf ⟨p₂, h2'⟩).symm))
          ((hyf ⟨p₁, h1'⟩).trans (by rw [hy_same]; exact (hyf ⟨p₂, h2'⟩).symm))
      have hle := (Set.encard_le_encard_of_injOn hmaps hinj).trans hpts
      rw [Set.encard_coe_eq_coe_finsetCard] at hle
      exact_mod_cast hle
    · -- Generic fiber `t ∉ {0, 1, u, u²}`: degree-6 squarefree sextic `Z² = -γ₂ (β γ₁ x³ + γ)(α γ₁ x³ + β)`!
      set α : K := 1 - t
      set β : K := u - t
      set γ : K := u ^ 2 - t
      have hα : α ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      have hβ : β ≠ 0 := sub_ne_zero.mpr (Ne.symm htu)
      have hγ : γ ≠ 0 := sub_ne_zero.mpr (Ne.symm htu2)
      have hdet : α * γ - β ^ 2 ≠ 0 := by
        have : α * γ - β ^ 2 = -t * (u - 1) ^ 2 := by dsimp only [α, β, γ]; ring
        rw [this]
        exact mul_ne_zero (neg_ne_zero.mpr ht0) (pow_ne_zero 2 (sub_ne_zero.mpr hu1))
      refine hcoset_split (m₁ := 3) (by norm_num) (by norm_num) fun e₁ e₂ ↦ ?_
      set γ₁ : K := ∏ i : Fin r₁, (g₁ i : K) ^ (e₁ i).val
      set γ₂ : K := ∏ i : Fin r₂, (g₂ i : K) ^ (e₂ i).val
      have hγ₁ : γ₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (g₁ i).ne_zero
      have hγ₂ : γ₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (g₂ i).ne_zero
      let p₁ : Polynomial K := Polynomial.C (β * γ₁) * Polynomial.X ^ 3 + Polynomial.C γ
      let p₂ : Polynomial K := Polynomial.C (α * γ₁) * Polynomial.X ^ 3 + Polynomial.C β
      let f : Polynomial K := Polynomial.C (-γ₂) * (p₁ * p₂)
      have hp1_sep : p₁.Separable :=
        separable_C_mul_X_pow_add_C (by norm_num) (mul_ne_zero hβ hγ₁) hγ
      have hp2_sep : p₂.Separable :=
        separable_C_mul_X_pow_add_C (by norm_num) (mul_ne_zero hα hγ₁) hβ
      have hcop : IsCoprime p₁ p₂ := by
        refine ⟨Polynomial.C (α / (α * γ - β ^ 2)), Polynomial.C (-β / (α * γ - β ^ 2)), ?_⟩
        have hX3 : α / (α * γ - β ^ 2) * (β * γ₁) + (-β / (α * γ - β ^ 2)) * (α * γ₁) = 0 := by
          field_simp [hdet]; ring
        have hC0 : α / (α * γ - β ^ 2) * γ + (-β / (α * γ - β ^ 2)) * β = 1 := by
          field_simp [hdet]; ring
        calc Polynomial.C (α / (α * γ - β ^ 2)) * p₁ + Polynomial.C (-β / (α * γ - β ^ 2)) * p₂
            = Polynomial.C (α / (α * γ - β ^ 2) * (β * γ₁) + (-β / (α * γ - β ^ 2)) * (α * γ₁)) *
                Polynomial.X ^ 3 +
              Polynomial.C (α / (α * γ - β ^ 2) * γ + (-β / (α * γ - β ^ 2)) * β) := by
              simp only [p₁, p₂, map_add, map_mul]; ring
          _ = 1 := by rw [hX3, hC0, map_zero, zero_mul, zero_add, map_one]
      have hsep : f.Separable :=
        (hp1_sep.mul hp2_sep hcop).unit_mul
          (Polynomial.isUnit_C.mpr (neg_ne_zero.mpr hγ₂).isUnit)
      have hp1_deg : p₁.natDegree = 3 := by
        have hne : (β * γ₁ : K) ≠ 0 := mul_ne_zero hβ hγ₁
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X_pow]
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X_pow]
          norm_num
      have hp2_deg : p₂.natDegree = 3 := by
        have hne : (α * γ₁ : K) ≠ 0 := mul_ne_zero hα hγ₁
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X_pow]
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X_pow]
          norm_num
      have hdeg : f.natDegree = 6 := by
        have hp1_ne : p₁ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp1_deg; omega
        have hp2_ne : p₂ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp2_deg; omega
        rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr hγ₂),
          Polynomial.natDegree_mul hp1_ne hp2_ne, hp1_deg, hp2_deg]
      have hpts := uniform_hyperelliptic_point_count hsep (by omega) (by omega)
      set Ssub := Fib.filter (fun p ↦ ∃ x y : Kˣ, p.1 = γ₁ * (x : K) ^ 3 ∧ p.2 = γ₂ * (y : K) ^ 2)
      choose xfun yfun hxf hyf using fun p : Ssub ↦ (mem_filter.mp p.2).2
      let Ψ : K × K → K × K := fun p ↦
        if hp : p ∈ Ssub then
          ((xfun ⟨p, hp⟩ : K), (yfun ⟨p, hp⟩ : K) * γ₂ * (α * γ₁ * (xfun ⟨p, hp⟩ : K) ^ 3 + β))
        else (0, 0)
      have hmaps : Set.MapsTo Ψ (Ssub : Set (K × K)) {(x, z) : K × K | z ^ 2 = f.eval x} := by
        intro p hp
        have hp' : p ∈ Ssub := hp
        simp only [Ψ, hp', ↓reduceDIte, Set.mem_ofPred_eq]
        have hpFib := (mem_filter.mp hp').1
        obtain ⟨hAB, hphi⟩ := mem_filter.mp hpFib
        have ha1 : p.1 + 1 ≠ 0 := add_ne_zero_of_neg_notMem hA1 (mem_product.mp hAB).1
        have hb1 : p.2 + 1 ≠ 0 := add_ne_zero_of_neg_notMem hB1 (mem_product.mp hAB).2
        have h4t := (case4_fiber_four_term_and_determinant hu1 ha1 hb1).1.mp hphi
        have hx_eq := hxf ⟨p, hp'⟩; have hy_eq := hyf ⟨p, hp'⟩
        simp only [f, p₁, p₂, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [hx_eq, hy_eq] at h4t
        linear_combination γ₂ * (α * γ₁ * (xfun ⟨p, hp'⟩ : K) ^ 3 + β) * h4t
      have hinj : Set.InjOn Ψ (Ssub : Set (K × K)) := by
        intro p₁ h1 p₂ h2 heq
        have h1' : p₁ ∈ Ssub := h1
        have h2' : p₂ ∈ Ssub := h2
        simp only [Ψ, h1', h2', ↓reduceDIte] at heq
        have hx_same : (xfun ⟨p₁, h1'⟩ : K) = (xfun ⟨p₂, h2'⟩ : K) := congrArg Prod.fst heq
        have ha_same : p₁.1 = p₂.1 :=
          (hxf ⟨p₁, h1'⟩).trans (by rw [hx_same]; exact (hxf ⟨p₂, h2'⟩).symm)
        -- `α * p₁.1 + β ≠ 0` because `α * a + β = 0` would force `β * a + γ = 0`, violating `hdet`!
        have hp1Fib := (mem_filter.mp h1').1
        have hp2Fib := (mem_filter.mp h2').1
        obtain ⟨hAB1, hphi1⟩ := mem_filter.mp hp1Fib
        obtain ⟨hAB2, hphi2⟩ := mem_filter.mp hp2Fib
        have ha1 : p₁.1 + 1 ≠ 0 := add_ne_zero_of_neg_notMem hA1 (mem_product.mp hAB1).1
        have hb1 : p₁.2 + 1 ≠ 0 := add_ne_zero_of_neg_notMem hB1 (mem_product.mp hAB1).2
        have ha2 : p₂.1 + 1 ≠ 0 := add_ne_zero_of_neg_notMem hA1 (mem_product.mp hAB2).1
        have hb2 : p₂.2 + 1 ≠ 0 := add_ne_zero_of_neg_notMem hB1 (mem_product.mp hAB2).2
        have h4t1 := (case4_fiber_four_term_and_determinant hu1 ha1 hb1).1.mp hphi1
        have h4t2 := (case4_fiber_four_term_and_determinant hu1 ha2 hb2).1.mp hphi2
        have hden : α * p₁.1 + β ≠ 0 := by
          intro h0
          have hbg : β * p₁.1 + γ = 0 := by linear_combination h4t1 - p₁.2 * h0
          have : α * γ - β ^ 2 = 0 := by linear_combination α * hbg - β * h0
          exact hdet this
        have hb_same : p₁.2 = p₂.2 := by
          rw [← ha_same] at h4t2
          have hsub : (α * p₁.1 + β) * (p₁.2 - p₂.2) = 0 := by linear_combination h4t1 - h4t2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hden)
        exact Prod.ext ha_same hb_same
      have hle := (Set.encard_le_encard_of_injOn hmaps hinj).trans hpts
      rw [Set.encard_coe_eq_coe_finsetCard] at hle
      exact_mod_cast hle

/-- **Pillar 3B — All-Number-Field Bounded-Rank Full Quadratic Expansion (Uniform in `u`).**
For EVERY number field `K` (real or totally imaginary), EVERY `u ∈ K \ {0, 1}`, subgroups
`Γ₁, Γ₂ ≤ Kˣ` generated by `r₁, r₂` elements, and finite `A' ⊆ Γ₁ \ {-1, -u}`, `B' ⊆ Γ₂ \ {-1, -u}`:
`#A' * #B' - e * min #A' #B' ≤ C * #(φ_u(A') * φ_u(B'))`,
where `C = 5^r₁ * 2^r₂ * ack 9 (max 6 (finrank ℚ K) + 1)` and `e = if u = -1 then 2 else 1`. -/
theorem case4_bounded_rank_quadratic_expansion {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    {r₁ r₂ : ℕ} (g₁ : Fin r₁ → Kˣ) (g₂ : Fin r₂ → Kˣ)
    {A' B' : Finset K}
    (hA_sub : ∀ a ∈ A', ∃ a' : Kˣ, (a' : K) = a ∧ a' ∈ Subgroup.closure (Set.range g₁))
    (hB_sub : ∀ b ∈ B', ∃ b' : Kˣ, (b' : K) = b ∧ b' ∈ Subgroup.closure (Set.range g₂))
    (hA1 : (-1 : K) ∉ A') (hAu : (-u : K) ∉ A') (hB1 : (-1 : K) ∉ B') (hBu : (-u : K) ∉ B') :
    let C := 5 ^ r₁ * 2 ^ r₂ * ack 9 (max 6 (finrank ℚ K) + 1)
    let e := if u = -1 then 2 else 1;
    #A' * #B' ≤ e * min #A' #B' + C * #(A'.image (phiU u) * B'.image (phiU u)) := by
  intro C e
  set P := A'.image (phiU u) * B'.image (phiU u)
  let fib (t : K) : Finset (K × K) := (A' ×ˢ B').filter (fun p ↦ phiU u p.1 * phiU u p.2 = t)
  have hpart : #A' * #B' = ∑ t ∈ P, #(fib t) := by
    rw [← card_product]
    have hbi : A' ×ˢ B' = P.biUnion fib := by
      ext p; simp only [mem_biUnion, fib, mem_filter]
      constructor
      · intro hp
        exact ⟨phiU u p.1 * phiU u p.2, mem_mul.mpr ⟨_, mem_image_of_mem _ (mem_product.mp hp).1,
          _, mem_image_of_mem _ (mem_product.mp hp).2, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [hbi, Finset.card_biUnion]
    intro t₁ _ t₂ _ hne
    exact Finset.disjoint_left.mpr fun p h1 h2 ↦ hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  -- Every single fiber `fib t` has size `≤ min #A' #B'` by injectivity of `φ_u`!
  have hfib_min (t : K) : #(fib t) ≤ min #A' #B' := by
    have hphi_nz (S : Finset K) (hS1 : (-1 : K) ∉ S) (hSu : (-u : K) ∉ S) (x : K) (hx : x ∈ S) :
        phiU u x ≠ 0 := by
      have hx1 : x + 1 ≠ 0 := add_ne_zero_of_neg_notMem hS1 hx
      have hxu : x + u ≠ 0 := add_ne_zero_of_neg_notMem hSu hx
      exact div_ne_zero hxu hx1
    have hleA : #(fib t) ≤ #A' := by
      refine card_le_card_of_injOn Prod.fst (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1) ?_
      intro p₁ h1 p₂ h2 heq
      obtain ⟨hAB1, hp1⟩ := mem_filter.mp h1
      obtain ⟨hAB2, hp2⟩ := mem_filter.mp h2
      have hph1 := hphi_nz A' hA1 hAu p₁.1 (mem_product.mp hAB1).1
      have hpb : phiU u p₁.2 = phiU u p₂.2 :=
        mul_left_cancel₀ hph1 (by rw [hp1, ← hp2, heq])
      have hb_eq := phiU_injective_on hu1
        (add_ne_zero_of_neg_notMem hB1 (mem_product.mp hAB1).2)
        (add_ne_zero_of_neg_notMem hB1 (mem_product.mp hAB2).2) hpb
      exact Prod.ext heq hb_eq
    have hleB : #(fib t) ≤ #B' := by
      refine card_le_card_of_injOn Prod.snd (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).2) ?_
      intro p₁ h1 p₂ h2 heq
      obtain ⟨hAB1, hp1⟩ := mem_filter.mp h1
      obtain ⟨hAB2, hp2⟩ := mem_filter.mp h2
      have hph2 := hphi_nz B' hB1 hBu p₁.2 (mem_product.mp hAB1).2
      have hpa : phiU u p₁.1 = phiU u p₂.1 :=
        mul_right_cancel₀ hph2 (by rw [hp1, ← hp2, heq])
      have ha_eq := phiU_injective_on hu1
        (add_ne_zero_of_neg_notMem hA1 (mem_product.mp hAB1).1)
        (add_ne_zero_of_neg_notMem hA1 (mem_product.mp hAB2).1) hpa
      exact Prod.ext ha_eq heq
    exact le_min hleA hleB
  -- Separate the exceptional set `Exc = if u = -1 then {u, 1} else {u}` of cardinality `e`!
  let Exc : Finset K := if u = -1 then {u, 1} else {u}
  have hExc_card : #Exc = e := by
    by_cases hm1 : u = -1
    · have hne : (-1 : K) ≠ 1 := by rwa [← hm1]
      simp only [Exc, e, hm1, ↓reduceIte]
      exact Finset.card_pair hne
    · simp [Exc, e, hm1]
  have hP0 : (0 : K) ∉ P := by
    intro h0
    obtain ⟨y₁, hy₁, y₂, hy₂, heq⟩ := mem_mul.mp h0
    have hnz (S : Finset K) (hS1 : (-1 : K) ∉ S) (hSu : (-u : K) ∉ S) (y : K) (hy : y ∈ S.image (phiU u)) :
        y ≠ 0 := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact div_ne_zero (add_ne_zero_of_neg_notMem hSu hx)
        (add_ne_zero_of_neg_notMem hS1 hx)
    exact mul_ne_zero (hnz A' hA1 hAu y₁ hy₁) (hnz B' hB1 hBu y₂ hy₂) heq
  rw [hpart]
  have hsplit : ∑ t ∈ P, #(fib t) =
      (∑ t ∈ P.filter (· ∈ Exc), #(fib t)) + (∑ t ∈ P.filter (· ∉ Exc), #(fib t)) :=
    (Finset.sum_filter_add_sum_filter_not P (· ∈ Exc) (fun t ↦ #(fib t))).symm
  rw [hsplit]
  have h1 : ∑ t ∈ P.filter (· ∈ Exc), #(fib t) ≤ e * min #A' #B' := by
    calc ∑ t ∈ P.filter (· ∈ Exc), #(fib t)
        ≤ ∑ _t ∈ P.filter (· ∈ Exc), min #A' #B' := Finset.sum_le_sum fun t _ ↦ hfib_min t
      _ = #(P.filter (· ∈ Exc)) * min #A' #B' := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ #Exc * min #A' #B' := Nat.mul_le_mul_right _ (card_le_card fun t ht ↦ (mem_filter.mp ht).2)
      _ = e * min #A' #B' := by rw [hExc_card]
  have h2 : ∑ t ∈ P.filter (· ∉ Exc), #(fib t) ≤ C * #P := by
    calc ∑ t ∈ P.filter (· ∉ Exc), #(fib t)
        ≤ ∑ _t ∈ P.filter (· ∉ Exc), C := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          obtain ⟨htP, htNot⟩ := mem_filter.mp ht
          have ht0 : t ≠ 0 := fun h0 ↦ hP0 (h0 ▸ htP)
          have htu : t ≠ u := fun h ↦ htNot (by by_cases hm1 : u = -1 <;> simp [Exc, hm1, h])
          have htm1 : u = -1 → t ≠ 1 := fun hm1 h1 ↦ htNot (by simp [Exc, hm1, h1])
          exact case4_subgroup_fiber_card_le hu0 hu1 ht0 htu htm1 g₁ g₂ hA_sub hB_sub hA1 hB1
      _ = #(P.filter (· ∉ Exc)) * C := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ #P * C := Nat.mul_le_mul_right C (card_le_card (filter_subset _ _))
      _ = C * #P := mul_comm _ _
  exact Nat.add_le_add h1 h2

/-- **Pillar 3C — Sharp Bounded-Rank Multiplicative Energy Bound (No Involution Exclusion Needed).**
For EVERY `A' ⊆ Γ \ {-1, -u}` inside an `r`-generated subgroup `Γ ≤ Kˣ`:
`E_×(φ_u(A')) ≤ (5^r * 2^r * ack 9 (max 6 (finrank ℚ K) + 1) + e) * (#A')²`. -/
theorem case4_bounded_rank_multiplicative_energy {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) {r : ℕ} (g : Fin r → Kˣ)
    {A' : Finset K}
    (hA_sub : ∀ a ∈ A', ∃ a' : Kˣ, (a' : K) = a ∧ a' ∈ Subgroup.closure (Set.range g))
    (hA1 : (-1 : K) ∉ A') (hAu : (-u : K) ∉ A') :
    let C := 5 ^ r * 2 ^ r * ack 9 (max 6 (finrank ℚ K) + 1)
    let e := if u = -1 then 2 else 1;
    #(((A' ×ˢ A') ×ˢ (A' ×ˢ A')).filter
        (fun q ↦ phiU u q.1.1 * phiU u q.1.2 = phiU u q.2.1 * phiU u q.2.2)) ≤
      (C + e) * (#A') ^ 2 := by
  intro C e
  set P := A'.image (phiU u) * A'.image (phiU u)
  let fib (t : K) : Finset (K × K) := (A' ×ˢ A').filter (fun p ↦ phiU u p.1 * phiU u p.2 = t)
  have hE_eq : #(((A' ×ˢ A') ×ˢ (A' ×ˢ A')).filter
        (fun q ↦ phiU u q.1.1 * phiU u q.1.2 = phiU u q.2.1 * phiU u q.2.2)) =
      ∑ t ∈ P, #(fib t) ^ 2 := by
    have hbi : ((A' ×ˢ A') ×ˢ (A' ×ˢ A')).filter
        (fun q ↦ phiU u q.1.1 * phiU u q.1.2 = phiU u q.2.1 * phiU u q.2.2) =
        P.biUnion (fun t ↦ fib t ×ˢ fib t) := by
      ext ⟨p₁, p₂⟩
      simp only [mem_filter, mem_product, mem_biUnion, fib]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, heq⟩
        refine ⟨phiU u p₁.1 * phiU u p₁.2,
          mem_mul.mpr ⟨_, mem_image_of_mem _ hp1.1, _, mem_image_of_mem _ hp1.2, rfl⟩,
          ⟨hp1, rfl⟩, ⟨hp2, heq.symm⟩⟩
      · rintro ⟨t, _, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
        exact ⟨⟨hp1, hp2⟩, h1.trans h2.symm⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ ↦ by rw [card_product, sq]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun q h1 h2 ↦
        hne ((mem_filter.mp (mem_product.mp h1).1).2.symm.trans (mem_filter.mp (mem_product.mp h2).1).2)
  have hsum_fib : ∑ t ∈ P, #(fib t) = (#A') ^ 2 := by
    rw [sq, ← card_product]
    have hbi : A' ×ˢ A' = P.biUnion fib := by
      ext p; simp only [mem_biUnion, fib, mem_filter]
      constructor
      · intro hp
        exact ⟨phiU u p.1 * phiU u p.2, mem_mul.mpr ⟨_, mem_image_of_mem _ (mem_product.mp hp).1,
          _, mem_image_of_mem _ (mem_product.mp hp).2, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [hbi, Finset.card_biUnion]
    intro t₁ _ t₂ _ hne
    exact Finset.disjoint_left.mpr fun p h1 h2 ↦ hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hfib_le (t : K) : #(fib t) ≤ #A' := by
    refine card_le_card_of_injOn Prod.fst (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1) ?_
    intro p₁ h1 p₂ h2 heq
    obtain ⟨hAB1, hp1⟩ := mem_filter.mp h1
    obtain ⟨hAB2, hp2⟩ := mem_filter.mp h2
    have hph1 : phiU u p₁.1 ≠ 0 :=
      div_ne_zero (add_ne_zero_of_neg_notMem hAu (mem_product.mp hAB1).1)
        (add_ne_zero_of_neg_notMem hA1 (mem_product.mp hAB1).1)
    have hpb : phiU u p₁.2 = phiU u p₂.2 := mul_left_cancel₀ hph1 (by rw [hp1, ← hp2, heq])
    exact Prod.ext heq (phiU_injective_on hu1
      (add_ne_zero_of_neg_notMem hA1 (mem_product.mp hAB1).2)
      (add_ne_zero_of_neg_notMem hA1 (mem_product.mp hAB2).2) hpb)
  let Exc : Finset K := if u = -1 then {u, 1} else {u}
  have hExc_card : #Exc = e := by
    by_cases hm1 : u = -1
    · have hne : (-1 : K) ≠ 1 := by rwa [← hm1]
      simp only [Exc, e, hm1, ↓reduceIte]
      exact Finset.card_pair hne
    · simp [Exc, e, hm1]
  have hP0 : (0 : K) ∉ P := by
    intro h0; obtain ⟨y₁, hy₁, y₂, hy₂, heq⟩ := mem_mul.mp h0
    have hnz (y : K) (hy : y ∈ A'.image (phiU u)) : y ≠ 0 := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact div_ne_zero (add_ne_zero_of_neg_notMem hAu hx)
        (add_ne_zero_of_neg_notMem hA1 hx)
    exact mul_ne_zero (hnz y₁ hy₁) (hnz y₂ hy₂) heq
  rw [hE_eq, ← Finset.sum_filter_add_sum_filter_not P (· ∈ Exc)]
  have h1 : ∑ t ∈ P.filter (· ∈ Exc), #(fib t) ^ 2 ≤ e * (#A') ^ 2 := by
    calc ∑ t ∈ P.filter (· ∈ Exc), #(fib t) ^ 2
        ≤ ∑ _t ∈ P.filter (· ∈ Exc), (#A') ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ Nat.pow_le_pow_left (hfib_le t) 2
      _ = #(P.filter (· ∈ Exc)) * (#A') ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ #Exc * (#A') ^ 2 := Nat.mul_le_mul_right _ (card_le_card fun t ht ↦ (mem_filter.mp ht).2)
      _ = e * (#A') ^ 2 := by rw [hExc_card]
  have h2 : ∑ t ∈ P.filter (· ∉ Exc), #(fib t) ^ 2 ≤ C * (#A') ^ 2 := by
    calc ∑ t ∈ P.filter (· ∉ Exc), #(fib t) ^ 2
        ≤ ∑ t ∈ P.filter (· ∉ Exc), C * #(fib t) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          obtain ⟨htP, htNot⟩ := mem_filter.mp ht
          have ht0 : t ≠ 0 := fun h0 ↦ hP0 (h0 ▸ htP)
          have htu : t ≠ u := fun h ↦ htNot (by by_cases hm1 : u = -1 <;> simp [Exc, hm1, h])
          have htm1 : u = -1 → t ≠ 1 := fun hm1 h1 ↦ htNot (by simp [Exc, hm1, h1])
          rw [sq]
          exact Nat.mul_le_mul_right _
            (case4_subgroup_fiber_card_le hu0 hu1 ht0 htu htm1 g g hA_sub hA_sub hA1 hA1)
      _ = C * ∑ t ∈ P.filter (· ∉ Exc), #(fib t) := (Finset.mul_sum ..).symm
      _ ≤ C * ∑ t ∈ P, #(fib t) :=
          Nat.mul_le_mul_left C (Finset.sum_le_sum_of_subset (filter_subset _ _))
      _ = C * (#A') ^ 2 := by rw [hsum_fib]
  have hsum := Nat.add_le_add h1 h2
  linarith

/-- **Sharp Negative Control at `u = -1`: Double Full-Size Exceptional Fibers.**
For every `N ≥ 1`, the 2-generated subgroup set
`A_N = {± 2^i : 1 ≤ i ≤ N} ∪ {± (2^i)⁻¹ : 1 ≤ i ≤ N} ⊂ ℚˣ \ {-1, 1}`
lies inside `Subgroup.closure {-1, 2}`, has `#A_N = 4 * N`, and attains BOTH exceptional fibers
`t = 1` (`b = -a`) AND `t = -1` (`a * b = -1`) of exact full cardinality `#A_N = 4 * N`.
This certifies that `e = 2` at `u = -1` in `case4_bounded_rank_quadratic_expansion` is exact. -/
theorem case4_minus_one_double_exceptional_fiber (N : ℕ) :
    let posHi : Finset ℚ := (Finset.Icc 1 N).image (fun i ↦ (2 : ℚ) ^ i)
    let posLo : Finset ℚ := (Finset.Icc 1 N).image (fun i ↦ ((2 : ℚ) ^ i)⁻¹)
    let pos : Finset ℚ := posHi ∪ posLo
    let AN : Finset ℚ := pos ∪ pos.image (fun x ↦ -x);
    #AN = 4 * N ∧ (-1 : ℚ) ∉ AN ∧ (1 : ℚ) ∉ AN ∧
    #((AN ×ˢ AN).filter (fun p ↦ phiU (-1) p.1 * phiU (-1) p.2 = 1)) = 4 * N ∧
    #((AN ×ˢ AN).filter (fun p ↦ phiU (-1) p.1 * phiU (-1) p.2 = -1)) = 4 * N := by
  intro posHi posLo pos AN
  have hpow_gt1 (i : ℕ) (hi : 1 ≤ i) : (1 : ℚ) < (2 : ℚ) ^ i := by
    have : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) hi
    linarith
  have hpos_pos (x : ℚ) (hx : x ∈ pos) : 0 < x := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h; positivity
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h; positivity
  have hposHi_card : #posHi = N := by
    have hinj : Function.Injective (fun i : ℕ ↦ (2 : ℚ) ^ i) :=
      (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
    rw [card_image_of_injective _ hinj, Nat.card_Icc]; omega
  have hposLo_card : #posLo = N := by
    have hinj : Function.Injective (fun i : ℕ ↦ ((2 : ℚ) ^ i)⁻¹) :=
      inv_injective.comp (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
    rw [card_image_of_injective _ hinj, Nat.card_Icc]; omega
  have hdisj_hl : Disjoint posHi posLo := by
    refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
    obtain ⟨j, hj, heq⟩ := mem_image.mp h2
    have hgt := hpow_gt1 i (mem_Icc.mp hi).1
    have hlt : ((2 : ℚ) ^ j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hpow_gt1 j (mem_Icc.mp hj).1)
    linarith
  have hpos_card : #pos = 2 * N := by
    rw [card_union_of_disjoint hdisj_hl, hposHi_card, hposLo_card]; omega
  have hdisj_pn : Disjoint pos (pos.image (fun x ↦ -x)) := by
    refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
    linarith [hpos_pos _ h1, hpos_pos _ hy]
  have hAN_card : #AN = 4 * N := by
    rw [card_union_of_disjoint hdisj_pn, card_image_of_injective _ neg_injective, hpos_card]; omega
  have h1_not_pos : (1 : ℚ) ∉ pos := by
    intro h1
    rcases mem_union.mp h1 with h | h
    · obtain ⟨i, hi, heq⟩ := mem_image.mp h; linarith [hpow_gt1 i (mem_Icc.mp hi).1]
    · obtain ⟨i, hi, heq⟩ := mem_image.mp h
      linarith [inv_lt_one_of_one_lt₀ (hpow_gt1 i (mem_Icc.mp hi).1)]
  have hAN_m1 : (-1 : ℚ) ∉ AN := by
    intro h
    rcases mem_union.mp h with hp | hn
    · linarith [hpos_pos _ hp]
    · obtain ⟨y, hy, heq⟩ := mem_image.mp hn
      exact h1_not_pos ((show y = 1 by linarith) ▸ hy)
  have hAN_p1 : (1 : ℚ) ∉ AN := by
    intro h
    rcases mem_union.mp h with hp | hn
    · exact h1_not_pos hp
    · obtain ⟨y, hy, heq⟩ := mem_image.mp hn; linarith [hpos_pos _ hy]
  have hAN_neg (a : ℚ) (ha : a ∈ AN) : -a ∈ AN := by
    rcases mem_union.mp ha with hp | hn
    · exact mem_union_right _ (mem_image_of_mem _ hp)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hn
      rw [neg_neg]
      exact mem_union_left _ hy
  have hpos_inv (a : ℚ) (ha : a ∈ pos) : a⁻¹ ∈ pos := by
    rcases mem_union.mp ha with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h; exact mem_union_right _ (mem_image_of_mem _ hi)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      rw [inv_inv]; exact mem_union_left _ (mem_image_of_mem _ hi)
  have hAN_neginv (a : ℚ) (ha : a ∈ AN) : -a⁻¹ ∈ AN := by
    rcases mem_union.mp ha with hp | hn
    · exact mem_union_right _ (mem_image_of_mem _ (hpos_inv a hp))
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hn
      rw [inv_neg, neg_neg]; exact mem_union_left _ (hpos_inv y hy)
  have hAN_nz (a : ℚ) (ha : a ∈ AN) : a ≠ 0 := by
    rcases mem_union.mp ha with hp | hn
    · exact (hpos_pos a hp).ne'
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hn; exact neg_ne_zero.mpr (hpos_pos y hy).ne'
  -- Fiber `t = 1` equals `{(a, -a) | a ∈ AN}`!
  have hfib1 : (AN ×ˢ AN).filter (fun p ↦ phiU (-1) p.1 * phiU (-1) p.2 = 1) =
      AN.image (fun a ↦ (a, -a)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_image]
    constructor
    · rintro ⟨⟨ha, hb⟩, hphi⟩
      have ha1 : a + 1 ≠ 0 := add_ne_zero_of_neg_notMem hAN_m1 ha
      have hb1 : b + 1 ≠ 0 := add_ne_zero_of_neg_notMem hAN_m1 hb
      have hlin := (case4_fiber_four_term_and_determinant (t := 1) (by norm_num : (-1 : ℚ) ≠ 1) ha1 hb1).2.2.1.mp hphi
      exact ⟨a, ha, Prod.ext rfl (by linarith)⟩
    · rintro ⟨x, hx, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hx1 : x + 1 ≠ 0 := add_ne_zero_of_neg_notMem hAN_m1 hx
      have hnx1 : -x + 1 ≠ 0 := fun h0 ↦ hAN_p1 ((show x = 1 by linarith) ▸ hx)
      refine ⟨⟨hx, hAN_neg x hx⟩, ?_⟩
      unfold phiU; field_simp [hx1, hnx1]; ring
  -- Fiber `t = -1` equals `{(a, -a⁻¹) | a ∈ AN}`!
  have hfibm1 : (AN ×ˢ AN).filter (fun p ↦ phiU (-1) p.1 * phiU (-1) p.2 = -1) =
      AN.image (fun a ↦ (a, -a⁻¹)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_image]
    constructor
    · rintro ⟨⟨ha, hb⟩, hphi⟩
      have ha1 : a + 1 ≠ 0 := add_ne_zero_of_neg_notMem hAN_m1 ha
      have hb1 : b + 1 ≠ 0 := add_ne_zero_of_neg_notMem hAN_m1 hb
      have h4t := (case4_fiber_four_term_and_determinant (by norm_num : (-1 : ℚ) ≠ 1) ha1 hb1).1.mp hphi
      have hab : a * b = -1 := by linear_combination h4t / 2
      have ha0 := hAN_nz a ha
      exact ⟨a, ha, Prod.ext rfl (by field_simp [ha0]; linarith)⟩
    · rintro ⟨x, hx, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hx0 := hAN_nz x hx
      have hx1 : x + 1 ≠ 0 := add_ne_zero_of_neg_notMem hAN_m1 hx
      have hnx1 : -x⁻¹ + 1 ≠ 0 := fun h0 ↦ hAN_p1 (by
        have : x = 1 := by field_simp [hx0] at h0; linarith
        rwa [← this])
      have hx_sub1 : x - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hAN_p1 (h ▸ hx))
      have hx_m1 : (-1 : ℚ) + x ≠ 0 := fun h0 ↦ hx_sub1 (by linarith)
      refine ⟨⟨hx, hAN_neginv x hx⟩, ?_⟩
      unfold phiU; field_simp [hx0, hx1, hnx1, hx_m1]; ring
  have hcard1 : #(AN.image (fun a ↦ (a, -a))) = 4 * N := by
    rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), hAN_card]
  have hcardm1 : #(AN.image (fun a ↦ (a, -a⁻¹))) = 4 * N := by
    rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), hAN_card]
  exact ⟨hAN_card, hAN_m1, hAN_p1, hfib1 ▸ hcard1, hfibm1 ▸ hcardm1⟩

end BoundedRankUniformMordell

#print axioms phiU_injective_on
#print axioms case4_reversed_incidence_injective
#print axioms case4_two_point_quadratic_vieta
#print axioms case4_two_curves_vieta_and_card_le_two
#print axioms case4_ordered_branch_monotone
#print axioms case4_ordered_three_set_grid
#print axioms case4_ordered_unilateral_five_fourths
#print axioms case4_ordered_unilateral_hfold_bootstrap
#print axioms affine_halfspace_r3_vc_dim_le_three
#print axioms sauer_shelah_dim3
#print axioms complex_mobius_cut_is_halfspace_r3
#print axioms cut_ordering_variation_le
#print axioms case4_complex_unilateral_thirteen_twelfths
#print axioms case4_numberField_unilateral_thirteen_twelfths
#print axioms hyperelliptic_isGeneralType_of_separable
#print axioms uniform_hyperelliptic_point_count
#print axioms case4_fiber_four_term_and_determinant
#print axioms case4_subgroup_fiber_card_le
#print axioms case4_bounded_rank_quadratic_expansion
#print axioms case4_bounded_rank_multiplicative_energy
#print axioms case4_minus_one_double_exceptional_fiber

end UnilateralMobiusCase4
