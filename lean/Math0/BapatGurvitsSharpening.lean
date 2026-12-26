/-
The stability proof adapts 1337isnot1337/solved-conjectures at e0a95d728c13,
lean/Conjectures/BapatGurvitsStability{.lean,/*.lean}, contributed by
FarzanAhmedHossain in pull request #2800. The attribution table in
studies/bapat-gurvits-sharpening/README.md records the proof boundaries.

Changes in this version include the 4.33.1 compatibility proof for
mixed partials, new budgets in Step, the revised comparison and singular
limit in Compare, Pencil and the main file, and a sharper diagonal argument.
The following notice applies to the adapted upstream material.

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Bapat–Gurvits sharpening and exact bounds

* BapatGurvitsStability.exponential_bound proves the mixed result with 1/40.
* BapatGurvitsStability.permanent_bound39 strengthens the diagonal case to 1/39.
* OneSidedEstimation proves the one-sided squared error floor and capped estimation tax.
* Erdos36Overlap proves the cubic upper certificate from contact inequalities.
* PrimeSpectralBounds proves the prime tail and switching results.
* WalshPeak proves rational trace exchange and the level-count moment bound.
* Mark13 checks the marked response integrals, projection and optimum.
-/
/- BapatGurvitsStability/Line.lean -/

/-!
# Bapat–Gurvits stability: homogeneous polynomials along lines

`line G x e` is the univariate polynomial `t ↦ G (x + t e)`.  For a homogeneous complex polynomial
the lemmas `norm_eval_ge` and `homotopy` are elementary substitutes for Hurwitz's theorem.  They
give `nonvanishing_core`: a ternary form whose zeros in the first variable are real for real values
of the other two, and which is a product of positive linear factors on two coordinate planes, does
not vanish at `(z, u, v)` with `z > 0` and `u, v ≥ 0`.
-/

namespace BapatGurvitsStability

open MvPolynomial

section Ring

variable {σ : Type*} {R : Type*} [CommRing R]

/-- The univariate polynomial `t ↦ G (x + t e)`. -/
noncomputable def line (G : MvPolynomial σ R) (x e : σ → R) : Polynomial R :=
  aeval (fun j => Polynomial.C (x j) + Polynomial.C (e j) * Polynomial.X) G

theorem eval_line (G : MvPolynomial σ R) (x e : σ → R) (t : R) :
    (line G x e).eval t = eval (fun j => x j + t * e j) G := by
  unfold line
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mul_comm t]

theorem eval_smul_of_homogeneous {N : ℕ} {G : MvPolynomial σ R} (hG : G.IsHomogeneous N)
    (c : R) (x : σ → R) : eval (fun j => c * x j) G = c ^ N * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := hG.degree_eq_sum_deg_support hd
  have h2 : ∑ i ∈ d.support, d i = N := h.symm
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h2]
  ring

theorem line_degree_aux {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a b : ι → R) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ k i).natDegree
        ≤ ∑ i ∈ s, k i ∧
      (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ k i).coeff
        (∑ i ∈ s, k i) = ∏ i ∈ s, b i ^ k i := by
  classical
  have h1 : ∀ i, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X).natDegree ≤ 1 := by
    intro i; compute_degree
  have hp : ∀ i (m : ℕ),
      ((Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ m).natDegree ≤ m ∧
      ((Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ m).coeff m = b i ^ m := by
    intro i m
    constructor
    · exact (Polynomial.natDegree_pow_le_of_le m (h1 i)).trans (by simp)
    · have := Polynomial.coeff_pow_of_natDegree_le (m := m) (h1 i)
      simpa using this
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    refine ⟨Polynomial.natDegree_mul_le_of_le (hp i _).1 ih.1, ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hp i _).1 ih.1, (hp i _).2, ih.2]

theorem line_degree {N : ℕ} {G : MvPolynomial σ R} (hG : G.IsHomogeneous N) (x e : σ → R) :
    (line G x e).natDegree ≤ N ∧ (line G x e).coeff N = eval e G := by
  have hL : line G x e = ∑ d ∈ G.support, Polynomial.C (G.coeff d) *
      ∏ i ∈ d.support, (Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) ^ d i := by
    unfold line
    rw [aeval_def, eval₂_eq]
    rfl
  constructor
  · rw [hL]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [show N = ∑ i ∈ d.support, d i from hG.degree_eq_sum_deg_support hd]
    exact (line_degree_aux _ _ _ _).1
  · rw [hL, Polynomial.finsetSum_coeff, eval_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Polynomial.coeff_C_mul]
    conv_lhs => rw [show N = ∑ i ∈ d.support, d i from hG.degree_eq_sum_deg_support hd]
    rw [(line_degree_aux _ _ _ _).2]

theorem line_mul (F G : MvPolynomial σ R) (x e : σ → R) :
    line (F * G) x e = line F x e * line G x e := map_mul _ _ _

theorem line_add (F G : MvPolynomial σ R) (x e : σ → R) :
    line (F + G) x e = line F x e + line G x e := map_add _ _ _

theorem line_X (i : σ) (x e : σ → R) :
    line (X i) x e = Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X := aeval_X _ _

theorem line_C (a : R) (x e : σ → R) : line (C a) x e = Polynomial.C a := aeval_C _ _

theorem line_zero (x e : σ → R) : line 0 x e = 0 := map_zero _

theorem derivative_line [Fintype σ] (G : MvPolynomial σ R) (x e : σ → R) :
    (line G x e).derivative = ∑ j, Polynomial.C (e j) * line (pderiv j G) x e := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [line_C, line_zero]
  | add p q hp hq => simp only [line_add, map_add, hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p i hp =>
    have h1 : ∀ j, Polynomial.C (e j) * line (pderiv j (p * X i)) x e =
        Polynomial.C (e j) * line (pderiv j p) x e * line (X i) x e +
          (if i = j then Polynomial.C (e i) * line p x e else 0) := by
      intro j
      rw [pderiv_mul, line_add, line_mul]
      by_cases h : i = j
      · subst h; simp [mul_add, mul_assoc]
      · rw [pderiv_X_of_ne h]; simp [h, line_zero, mul_assoc]
    simp only [h1, line_mul, Polynomial.derivative_mul, hp, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    have h2 : (line (X i : MvPolynomial σ R) x e).derivative = Polynomial.C (e i) := by
      rw [line_X]; simp
    rw [h2, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), mul_comm]

end Ring

section Complex

variable {σ : Type*}

theorem pow_card_le_prod_norm (s : Multiset ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ ρ ∈ s, δ ≤ ‖ρ‖) :
    δ ^ Multiset.card s ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, norm_mul, pow_succ, mul_comm]
    exact mul_le_mul (h a (by simp)) (ih fun ρ hρ => h ρ (by simp [hρ])) (by positivity)
      (norm_nonneg _)

/-- If `t ↦ G (x + t e)` has no zero with `Im t > -δ`, then `|G x| ≥ |G e| δ ^ N`. -/
theorem norm_eval_ge {N : ℕ} {G : MvPolynomial σ ℂ} (hG : G.IsHomogeneous N) (x e : σ → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ s : ℂ, -δ < s.im → eval (fun j => x j + s * e j) G ≠ 0) :
    ‖eval e G‖ * δ ^ N ≤ ‖eval x G‖ := by
  by_cases he : eval e G = 0
  · simp [he]
  obtain ⟨hd, hc⟩ := line_degree hG x e
  set L := line G x e with hL
  have hdeg : L.natDegree = N :=
    le_antisymm hd (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact he))
  have hsp : L.Splits := IsAlgClosed.splits L
  have hcard : Multiset.card L.roots = N := by rw [← hdeg]; exact hsp.natDegree_eq_card_roots.symm
  have hL0 : L ≠ 0 := by
    intro h0; rw [h0] at hc; exact he (by simpa using hc.symm)
  have hfac := hsp.eq_prod_roots
  have hlead : L.leadingCoeff = eval e G := by rw [Polynomial.leadingCoeff, hdeg, hc]
  have hev : eval x G = L.eval 0 := by rw [hL, eval_line]; simp
  have hev2 : L.eval 0 = eval e G * (L.roots.map fun a => -a).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hlead, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    simp
  rw [hev, hev2, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := pow_card_le_prod_norm (L.roots.map fun a => -a) hδ (by
    intro ρ hρ
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hρ
    have hz : L.eval a = 0 := (Polynomial.mem_roots hL0).1 ha
    rw [hL, eval_line] at hz
    have him : a.im ≤ -δ := by
      by_contra hcon
      exact h a (not_le.1 hcon) hz
    rw [norm_neg]
    have := Complex.abs_im_le_norm a
    have h2 := neg_abs_le a.im
    linarith)
  simpa [hcard] using this

variable [Fintype σ]

/-- Zeros of `t ↦ G (x s + t e)` cannot enter the closed upper half-plane along a path on which
no real zero occurs. -/
theorem homotopy {N : ℕ} {G : MvPolynomial σ ℂ} (hG : G.IsHomogeneous N) {e : σ → ℂ}
    (he : eval e G ≠ 0) {x : ℝ → σ → ℂ} (hx : Continuous x)
    (hreal : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, eval (fun j => x s j + (t : ℂ) * e j) G ≠ 0)
    (h0 : ∀ t : ℂ, 0 ≤ t.im → eval (fun j => x 0 j + t * e j) G ≠ 0) :
    ∀ t : ℂ, 0 ≤ t.im → eval (fun j => x 1 j + t * e j) G ≠ 0 := by
  have hGc : Continuous fun y : σ → ℂ => eval y G := MvPolynomial.continuous_eval G
  -- the good parameters form a closed set
  set A : Set ℝ := {s | ∀ t : ℂ, 0 < t.im →
    ‖eval e G‖ * t.im ^ N ≤ ‖eval (fun j => x s j + t * e j) G‖} with hA
  have hAc : IsClosed A := by
    have : A = ⋂ (t : ℂ) (_ : 0 < t.im),
        {s | ‖eval e G‖ * t.im ^ N ≤ ‖eval (fun j => x s j + t * e j) G‖} := by
      ext s; simp [hA]
    rw [this]
    refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
    refine isClosed_le continuous_const (hGc.comp ?_).norm
    exact continuous_pi fun j => ((continuous_apply j).comp hx).add continuous_const
  -- a priori bound for the zeros
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℂ,
      eval (fun j => x s j + t * e j) G = 0 → ‖t‖ ≤ M := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hx.continuousOn
    have hopen : ∀ᶠ y in nhds e, eval y G ≠ 0 := hGc.continuousAt.eventually_ne he
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hopen
    refine ⟨max 1 (C / η + 1), fun s hs t ht => ?_⟩
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    have ht0 : t ≠ 0 := by rintro rfl; simp at hcon; linarith [hcon.1]
    have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0
    refine hball (y := fun j => t⁻¹ * x s j + e j) ?_ ?_
    · rw [dist_eq_norm]
      have h1 : ((fun j => t⁻¹ * x s j + e j) - e) = t⁻¹ • x s := by
        ext j; simp
      rw [h1, norm_smul, norm_inv]
      have h2 := hC s hs
      have h3 : C < ‖t‖ * η := by
        have := hcon.2
        have h4 : C / η < ‖t‖ := by linarith
        exact (div_lt_iff₀ hη).1 h4
      rw [inv_mul_lt_iff₀ hnt]
      linarith
    · have h5 := eval_smul_of_homogeneous hG t (fun j => t⁻¹ * x s j + e j)
      have h6 : (fun j => t * (t⁻¹ * x s j + e j)) = fun j => x s j + t * e j := by
        ext j; field_simp
      rw [h6, ht] at h5
      rcases mul_eq_zero.1 h5.symm with h7 | h7
      · exact absurd h7 (pow_ne_zero _ ht0)
      · exact h7
  -- the bad parameters form a closed set
  set B : Set ℝ := Prod.fst '' {q : ℝ × ℂ | (q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Metric.closedBall 0 M) ∧
    0 ≤ q.2.im ∧ eval (fun j => x q.1 j + q.2 * e j) G = 0} with hB
  have hBc : IsClosed B := by
    refine IsCompact.isClosed (IsCompact.image ?_ continuous_fst)
    have h1 : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) M) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    refine h1.inter_right (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (Complex.continuous_im.comp continuous_snd)
    · refine isClosed_eq (hGc.comp ?_) continuous_const
      exact continuous_pi fun j => ((continuous_apply j).comp (hx.comp continuous_fst)).add
        (continuous_snd.mul continuous_const)
  have hgood : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ∉ B →
      ∀ t : ℂ, 0 ≤ t.im → eval (fun j => x s j + t * e j) G ≠ 0 := by
    intro s hs hsB t ht hz
    exact hsB ⟨(s, t), ⟨⟨hs, by simpa using hM s hs t hz⟩, ht, hz⟩, rfl⟩
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    intro s hs
    by_cases hsB : s ∈ B
    · exact Or.inr hsB
    · refine Or.inl fun t ht => norm_eval_ge hG _ e ht.le fun w hw => ?_
      have := hgood s hs hsB (t + w) (by simp only [Complex.add_im]; linarith)
      convert this using 3
      funext j
      ring
  have hdisj : ¬ (Set.Icc (0 : ℝ) 1 ∩ (A ∩ B)).Nonempty := by
    rintro ⟨s, hs, hsA, ⟨⟨s', t⟩, ⟨-, ht, hz⟩, rfl⟩⟩
    simp only at hs hsA ht hz
    rcases ht.lt_or_eq with ht | ht
    · have := hsA t ht
      rw [hz, norm_zero] at this
      have h2 : 0 < ‖eval e G‖ * t.im ^ N := mul_pos (norm_pos_iff.2 he) (pow_pos ht _)
      linarith
    · refine hreal s' hs t.re ?_
      have : ((t.re : ℝ) : ℂ) = t := by apply Complex.ext <;> simp [← ht]
      rw [this]; exact hz
  have h0B : (0 : ℝ) ∉ B := by
    rintro ⟨⟨s', t⟩, ⟨-, ht, hz⟩, hs'⟩
    simp only at hs' ht hz
    subst hs'
    exact h0 t ht hz
  refine hgood 1 (by simp) fun h1B => hdisj ?_
  refine isPreconnected_closed_iff.1 isPreconnected_Icc A B hAc hBc hsub ⟨0, by simp, ?_⟩
    ⟨1, by simp, h1B⟩
  exact (hsub (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)).resolve_right h0B

/-- The core nonvanishing statement for ternary forms. -/
theorem nonvanishing_core {N : ℕ} {G : MvPolynomial (Fin 3) ℂ} (hG : G.IsHomogeneous N)
    (h1 : ∀ z : ℂ, 0 < z.im → ∀ u v : ℝ, eval ![z, (u : ℂ), (v : ℂ)] G ≠ 0)
    (h2 : ∀ v : ℂ, 0 ≤ v.im → eval ![Complex.I, 0, v] G ≠ 0)
    (h2' : eval ![0, 0, (1 : ℂ)] G ≠ 0)
    (h3 : ∀ u : ℂ, 0 ≤ u.im → eval ![Complex.I, u, 0] G ≠ 0)
    (h3' : eval ![0, (1 : ℂ), 0] G ≠ 0) (z u v : ℝ) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    eval ![(z : ℂ), (u : ℂ), (v : ℂ)] G ≠ 0 := by
  have him : ∀ (s : ℝ) (z0 : ℂ), s ∈ Set.Icc (0 : ℝ) 1 → 0 < z0.im →
      0 < ((1 - s : ℝ) * Complex.I + (s : ℂ) * z0).im := by
    intro s z0 hs hz0
    have : ((1 - s : ℝ) * Complex.I + (s : ℂ) * z0).im = (1 - s) + s * z0.im := by simp
    rw [this]
    rcases hs.1.lt_or_eq with h | h
    · nlinarith [hs.2, mul_pos h hz0]
    · rw [← h]; simp
  have step1 : ∀ z0 : ℂ, 0 < z0.im → ∀ u0 : ℝ, ∀ t : ℂ, 0 ≤ t.im →
      eval ![z0, (u0 : ℂ), t] G ≠ 0 := by
    intro z0 hz0 u0 t ht
    have := homotopy hG (e := ![0, 0, 1]) h2'
      (x := fun s : ℝ => ![((1 - s : ℝ) * Complex.I + (s : ℂ) * z0), (s : ℂ) * u0, 0])
      (by
        refine continuous_pi fun j => ?_
        fin_cases j <;> simp <;> fun_prop)
      (by
        intro s hs t
        have := h1 _ (him s z0 hs hz0) (s * u0) t
        convert this using 3
        funext j
        fin_cases j <;> simp)
      (by
        intro t ht
        convert h2 t ht using 3
        funext j
        fin_cases j <;> simp) t ht
    convert this using 3
    funext j
    fin_cases j <;> simp
  have step2 : ∀ z0 : ℂ, 0 < z0.im → ∀ v0 : ℂ, 0 ≤ v0.im → ∀ t : ℂ, 0 ≤ t.im →
      eval ![z0, t, v0] G ≠ 0 := by
    intro z0 hz0 v0 hv0 t ht
    have := homotopy hG (e := ![0, 1, 0]) h3'
      (x := fun s : ℝ => ![((1 - s : ℝ) * Complex.I + (s : ℂ) * z0), 0, (s : ℂ) * v0])
      (by
        refine continuous_pi fun j => ?_
        fin_cases j <;> simp <;> fun_prop)
      (by
        intro s hs t
        have := step1 _ (him s z0 hs hz0) t ((s : ℂ) * v0) (by
          simp; exact mul_nonneg hs.1 hv0)
        convert this using 3
        funext j
        fin_cases j <;> simp)
      (by
        intro t ht
        convert h3 t ht using 3
        funext j
        fin_cases j <;> simp) t ht
    convert this using 3
    funext j
    fin_cases j <;> simp
  intro h
  refine step2 (Complex.I * z) (by simpa using hz) (Complex.I * v) (by simpa using hv)
    (Complex.I * u) (by simpa using hu) ?_
  have := eval_smul_of_homogeneous hG Complex.I ![(z : ℂ), (u : ℂ), (v : ℂ)]
  rw [h, mul_zero] at this
  rw [← this]
  congr 2
  ext j
  fin_cases j <;> simp

end Complex

end BapatGurvitsStability

/- BapatGurvitsStability/Majorization.lean -/

/-!
# Bapat–Gurvits stability: convexity of sums over the roots of a hyperbolic family

`Hyp θ E` says that the elementary symmetric functions of a family of real numbers
`θ w i` (`w : Fin 2 → ℝ`) are the homogeneous polynomials `E m` in `w`, of degree `m`.  This is the
situation of the roots of a ternary hyperbolic form.  We prove, without determinantal
representations:

* `Hyp.le_of_axes`: the largest root is sublinear (Gårding);
* `Hyp.sums`: the sums of `k` of the roots again form such a family;
* `Hyp.sum_le`: `∑ i, ψ (θ w i)` is convex along segments for a convex function `ψ`
  (Bauschke–Güler–Lewis–Sendov), by majorization.

This replaces the use of the Helton–Vinnikov theorem in the written proof.
-/

namespace BapatGurvitsStability

open MvPolynomial

/-- A family of real numbers whose elementary symmetric functions are homogeneous polynomials. -/
structure Hyp {ι : Type*} [Fintype ι] (θ : (Fin 2 → ℝ) → ι → ℝ)
    (E : ℕ → MvPolynomial (Fin 2) ℝ) : Prop where
  hom : ∀ m, (E m).IsHomogeneous m
  ev : ∀ m w, eval w (E m) = eval (θ w) (esymm ι ℝ m)

section Aux

variable {ι : Type*} [Fintype ι]

theorem prod_sub_eq_sum_esymm {R : Type*} [CommRing R] (Z : R) (t : ι → R) :
    ∏ i, (Z - t i) = ∑ m ∈ Finset.range (Fintype.card ι + 1),
      (-1) ^ m * (Z ^ (Fintype.card ι - m) * eval t (esymm ι R m)) := by
  have h := congrArg (Polynomial.eval Z)
    (Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map t))
  rw [Polynomial.eval_multiset_prod, Polynomial.eval_finsetSum, Multiset.map_map,
    Multiset.map_map] at h
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ] at h
  have h1 : (Multiset.map ((Polynomial.eval Z ∘ fun t => Polynomial.X - Polynomial.C t) ∘ t)
      Finset.univ.val).prod = ∏ i, (Z - t i) := by
    rw [Finset.prod_eq_multiset_prod]
    simp [Function.comp_def]
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h2 : eval t (esymm ι R m) = (Multiset.map t Finset.univ.val).esymm m := by
    rw [← aeval_esymm_eq_multiset_esymm ι R, ← coe_aeval_eq_eval]; rfl
  rw [h2]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem esymm_homogeneous (m : ℕ) : (esymm ι ℝ m).IsHomogeneous m := by
  classical
  unfold esymm
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have := IsHomogeneous.prod t (fun i => (X i : MvPolynomial ι ℝ)) (fun _ => 1)
    fun i _ => isHomogeneous_X ℝ i
  simpa [Finset.mem_powersetCard_univ.1 ht] using this

theorem eval_ofReal {σ : Type*} (p : MvPolynomial σ ℝ) (w : σ → ℝ) :
    eval (fun j => (w j : ℂ)) (map (algebraMap ℝ ℂ) p) = ((eval w p : ℝ) : ℂ) := by
  rw [eval_map]
  exact (eval₂_comp_left (algebraMap ℝ ℂ) (RingHom.id ℝ) w p).symm

theorem eval_ofReal_esymm (m : ℕ) (t : ι → ℝ) :
    ((eval t (esymm ι ℝ m) : ℝ) : ℂ) = eval (fun i => (t i : ℂ)) (esymm ι ℂ m) := by
  rw [← eval_ofReal, map_esymm]

/-- A polynomial function that is homogeneous under real scaling is its homogeneous component. -/
theorem eval_homogeneousComponent_of_scaling {σ : Type*} (h : MvPolynomial σ ℝ) (m : ℕ)
    (hs : ∀ (c : ℝ) w, eval (fun j => c * w j) h = c ^ m * eval w h) (w : σ → ℝ) :
    eval w (homogeneousComponent m h) = eval w h := by
  classical
  set d := h.totalDegree
  let P : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (eval w (homogeneousComponent j h)) * Polynomial.X ^ j
  have hP : P = Polynomial.C (eval w h) * Polynomial.X ^ m := by
    refine Polynomial.funext fun c => ?_
    have h1 : eval (fun j => c * w j) h = ∑ j ∈ Finset.range (d + 1),
        c ^ j * eval w (homogeneousComponent j h) := by
      conv_lhs => rw [← sum_homogeneousComponent h, map_sum]
      exact Finset.sum_congr rfl fun j _ =>
        eval_smul_of_homogeneous (homogeneousComponent_isHomogeneous j h) c w
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_comm (eval w h), ← hs, h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 := congrArg (fun Q => Polynomial.coeff Q m) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ite_true] at h2
  by_cases hm : m ∈ Finset.range (d + 1)
  · simpa [hm] using h2
  · rw [homogeneousComponent_eq_zero m h (by
      simp only [Finset.mem_range, not_lt] at hm; omega)]
    simpa [hm] using h2

end Aux

section Garding

variable {ι : Type*} [Fintype ι] {θ : (Fin 2 → ℝ) → ι → ℝ} {E : ℕ → MvPolynomial (Fin 2) ℝ}

/-- The ternary complex form `∏ (z + α u + β v - θ_i (u, v))`. -/
noncomputable def form (ι : Type*) [Fintype ι] (E : ℕ → MvPolynomial (Fin 2) ℝ) (α β : ℝ) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ m ∈ Finset.range (Fintype.card ι + 1),
    C ((-1) ^ m) * ((X 0 + C (α : ℂ) * X 1 + C (β : ℂ) * X 2) ^ (Fintype.card ι - m) *
      aeval ![(X 1 : MvPolynomial (Fin 3) ℂ), X 2] (map (algebraMap ℝ ℂ) (E m)))

theorem Hyp.form_homogeneous (h : Hyp θ E) (α β : ℝ) :
    (form ι E α β).IsHomogeneous (Fintype.card ι) := by
  unfold form
  refine IsHomogeneous.sum _ _ _ fun m hm => IsHomogeneous.C_mul ?_ _
  have h1 : (X 0 + C (α : ℂ) * X 1 + C (β : ℂ) * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    ((isHomogeneous_X ℂ 0).add (isHomogeneous_C_mul_X _ 1)).add (isHomogeneous_C_mul_X _ 2)
  have h2 := h1.pow (Fintype.card ι - m)
  have h3 : (aeval ![(X 1 : MvPolynomial (Fin 3) ℂ), X 2]
      (map (algebraMap ℝ ℂ) (E m))).IsHomogeneous m := by
    have := ((h.hom m).map (algebraMap ℝ ℂ)).aeval (n := 1)
      ![(X 1 : MvPolynomial (Fin 3) ℂ), X 2] (by
        intro j; fin_cases j
        · exact isHomogeneous_X ℂ 1
        · exact isHomogeneous_X ℂ 2)
    simpa using this
  have h4 := h2.mul h3
  have h5 : 1 * (Fintype.card ι - m) + m = Fintype.card ι := by
    have := Finset.mem_range.1 hm; omega
  rwa [h5] at h4

theorem Hyp.eval_form (E : ℕ → MvPolynomial (Fin 2) ℝ) (α β : ℝ) (z u v : ℂ) :
    eval ![z, u, v] (form ι E α β) = ∑ m ∈ Finset.range (Fintype.card ι + 1),
      (-1) ^ m * ((z + α * u + β * v) ^ (Fintype.card ι - m) *
        eval ![u, v] (map (algebraMap ℝ ℂ) (E m))) := by
  unfold form
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow, map_add, eval_C, eval_X]
  congr 2
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  ext j; fin_cases j <;> simp

theorem Hyp.eval_form_real (h : Hyp θ E) (α β : ℝ) (z : ℂ) (u v : ℝ) :
    eval ![z, (u : ℂ), (v : ℂ)] (form ι E α β) =
      ∏ i, (z + α * u + β * v - (θ ![u, v] i : ℂ)) := by
  rw [Hyp.eval_form, prod_sub_eq_sum_esymm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← eval_ofReal_esymm, ← h.ev, ← eval_ofReal]
  congr 4
  ext j; fin_cases j <;> simp

theorem Hyp.eval_form_ray (h : Hyp θ E) (α β : ℝ) (z c : ℂ) (w : Fin 2 → ℝ) :
    eval ![z, c * w 0, c * w 1] (form ι E α β) =
      ∏ i, (z + c * (α * w 0 + β * w 1 - (θ w i : ℂ))) := by
  have h1 : ∀ i, z + c * (α * w 0 + β * w 1 - (θ w i : ℂ)) =
      (z + α * (c * w 0) + β * (c * w 1)) - c * (θ w i : ℂ) := fun i => by ring
  simp_rw [h1]
  rw [Hyp.eval_form, prod_sub_eq_sum_esymm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h2 : eval ![c * (w 0 : ℂ), c * (w 1 : ℂ)] (map (algebraMap ℝ ℂ) (E m)) =
      c ^ m * eval (fun j => (w j : ℂ)) (map (algebraMap ℝ ℂ) (E m)) := by
    rw [← eval_smul_of_homogeneous ((h.hom m).map (algebraMap ℝ ℂ))]
    congr 2
    ext j; fin_cases j <;> simp
  have h3 : eval (fun i => c * (θ w i : ℂ)) (esymm ι ℂ m) =
      c ^ m * eval (fun i => (θ w i : ℂ)) (esymm ι ℂ m) := by
    refine eval_smul_of_homogeneous ?_ c _
    have := (esymm_homogeneous (ι := ι) m).map (algebraMap ℝ ℂ)
    rwa [map_esymm] at this
  rw [h2, h3, eval_ofReal, h.ev, eval_ofReal_esymm]

/-- The largest root is sublinear on the positive quadrant. -/
theorem Hyp.le_of_axes (h : Hyp θ E) {α β : ℝ} (hα : ∀ i, θ ![1, 0] i ≤ α)
    (hβ : ∀ i, θ ![0, 1] i ≤ β) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (i : ι) :
    θ ![u, v] i ≤ u * α + v * β := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨ε, hε, hε2⟩ : ∃ ε > 0, u * (α + ε) + v * (β + ε) < θ ![u, v] i := by
    refine ⟨(θ ![u, v] i - (u * α + v * β)) / (2 * (u + v + 1)), by
      apply div_pos <;> linarith, ?_⟩
    have h1 : (u + v) * ((θ ![u, v] i - (u * α + v * β)) / (2 * (u + v + 1))) <
        θ ![u, v] i - (u * α + v * β) := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  have hI : ∀ (b : ℝ) (t : ℂ), 0 < b → 0 ≤ t.im → Complex.I + t * (b : ℂ) ≠ 0 := by
    intro b t hb ht hz
    have := congrArg Complex.im hz
    simp at this
    nlinarith [mul_nonneg ht hb.le]
  have key := nonvanishing_core (h.form_homogeneous (α + ε) (β + ε)) ?_ ?_ ?_ ?_ ?_
    (θ ![u, v] i - (u * (α + ε) + v * (β + ε))) u v (by linarith) hu hv
  · refine key ?_
    rw [h.eval_form_real]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    push_cast; ring
  · intro z hz u v
    rw [h.eval_form_real, Finset.prod_ne_zero_iff]
    intro i _ h0
    have := congrArg Complex.im h0
    simp at this
    exact hz.ne' this
  · intro t ht
    have := h.eval_form_ray (α + ε) (β + ε) Complex.I t ![0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.ofReal_one, mul_one, zero_add] at this
    rw [this, Finset.prod_ne_zero_iff]
    intro i _
    have := hI (β + ε - θ ![0, 1] i) t (by linarith [hβ i]) ht
    simpa using this
  · have := h.eval_form_ray (α + ε) (β + ε) 0 1 ![0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.ofReal_one, mul_one, zero_add, one_mul] at this
    rw [this, Finset.prod_ne_zero_iff]
    intro i _
    have : β + ε - θ ![0, 1] i ≠ 0 := by linarith [hβ i]
    exact_mod_cast this
  · intro t ht
    have := h.eval_form_ray (α + ε) (β + ε) Complex.I t ![1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.ofReal_one, mul_one, add_zero] at this
    rw [this, Finset.prod_ne_zero_iff]
    intro i _
    have := hI (α + ε - θ ![1, 0] i) t (by linarith [hα i]) ht
    simpa using this
  · have := h.eval_form_ray (α + ε) (β + ε) 0 1 ![1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.ofReal_one, mul_one, zero_add, add_zero, one_mul] at this
    rw [this, Finset.prod_ne_zero_iff]
    intro i _
    have : α + ε - θ ![1, 0] i ≠ 0 := by linarith [hα i]
    exact_mod_cast this

end Garding

section Sums

variable {n : ℕ} {θ : (Fin 2 → ℝ) → Fin n → ℝ} {E : ℕ → MvPolynomial (Fin 2) ℝ}

/-- The elementary symmetric function of the `k`-fold sums of the variables. -/
noncomputable def sumsEsymm (n k m : ℕ) : MvPolynomial (Fin n) ℝ :=
  aeval (fun S : {S : Finset (Fin n) // S.card = k} => ∑ i ∈ S.1, (X i : MvPolynomial (Fin n) ℝ))
    (esymm {S : Finset (Fin n) // S.card = k} ℝ m)

theorem sumsEsymm_symmetric (n k m : ℕ) : (sumsEsymm n k m).IsSymmetric := by
  intro e
  unfold sumsEsymm
  let π : {S : Finset (Fin n) // S.card = k} ≃ {S : Finset (Fin n) // S.card = k} :=
    (Equiv.finsetCongr e).subtypeEquiv fun S => by simp
  rw [← AlgHom.comp_apply, comp_aeval]
  have h1 : (fun S : {S : Finset (Fin n) // S.card = k} =>
      rename e (∑ i ∈ S.1, (X i : MvPolynomial (Fin n) ℝ))) =
      (fun S => ∑ i ∈ S.1, (X i : MvPolynomial (Fin n) ℝ)) ∘ π := by
    funext S
    simp [π, Finset.sum_map]
  rw [h1, ← aeval_rename, rename_esymm]

theorem eval_sumsEsymm (n k m : ℕ) (x : Fin n → ℝ) :
    eval x (sumsEsymm n k m) =
      eval (fun S : {S : Finset (Fin n) // S.card = k} => ∑ i ∈ S.1, x i) (esymm _ ℝ m) := by
  unfold sumsEsymm
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, comp_aeval]
  simp

/-- The sums of `k` roots of a hyperbolic family form a hyperbolic family. -/
theorem Hyp.sums (h : Hyp θ E) (k : ℕ) :
    ∃ E', Hyp (fun w (S : {S : Finset (Fin n) // S.card = k}) => ∑ i ∈ S.1, θ w i) E' := by
  have hg : ∀ m, ∃ g : MvPolynomial (Fin n) ℝ,
      aeval (fun i : Fin n => esymm (Fin n) ℝ (i + 1)) g = sumsEsymm n k m := by
    intro m
    obtain ⟨g, hg⟩ := esymmAlgHom_surjective (σ := Fin n) (n := n) ℝ (by simp)
      ⟨sumsEsymm n k m, sumsEsymm_symmetric n k m⟩
    exact ⟨g, by rw [← esymmAlgHom_apply, hg]⟩
  choose g hg using hg
  have hev : ∀ m (x : Fin n → ℝ),
      eval (fun i : Fin n => eval x (esymm (Fin n) ℝ (i + 1))) (g m) =
        eval x (sumsEsymm n k m) := by
    intro m x
    rw [← hg, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    simp only [RingHom.coe_coe]
    rw [← AlgHom.comp_apply, comp_aeval]
  let H : ℕ → MvPolynomial (Fin 2) ℝ := fun m => aeval (fun i : Fin n => E (i + 1)) (g m)
  have hH : ∀ m w, eval w (H m) = eval (fun i : Fin n => eval w (E (i + 1))) (g m) := by
    intro m w
    simp only [H]
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    simp only [RingHom.coe_coe]
    rw [← AlgHom.comp_apply, comp_aeval]
  have hH1 : ∀ m w, eval w (H m) = eval (θ w) (sumsEsymm n k m) := by
    intro m w
    rw [hH, ← hev]
    simp_rw [h.ev]
  have hscale : ∀ m (c : ℝ) w, eval (fun j => c * w j) (H m) = c ^ m * eval w (H m) := by
    intro m c w
    rw [hH1 m w, hH]
    have h1 : ∀ i : Fin n, eval (fun j => c * w j) (E (i + 1)) =
        eval (fun j => c * θ w j) (esymm (Fin n) ℝ (i + 1)) := by
      intro i
      rw [eval_smul_of_homogeneous (h.hom _), h.ev,
        eval_smul_of_homogeneous (esymm_homogeneous _)]
    simp_rw [h1]
    rw [hev, eval_sumsEsymm, eval_sumsEsymm, ← eval_smul_of_homogeneous (esymm_homogeneous _)]
    simp_rw [Finset.mul_sum]
  refine ⟨fun m => homogeneousComponent m (H m), fun m => homogeneousComponent_isHomogeneous _ _,
    fun m w => ?_⟩
  rw [eval_homogeneousComponent_of_scaling _ _ (hscale m), hH1, eval_sumsEsymm]

theorem sum_le_sum_tail {k : ℕ} (x : Fin n → ℝ) (hx : Monotone x) (j : Fin n)
    (hk : (Finset.Ici j).card = k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∑ i ∈ S, x i ≤ ∑ i ∈ Finset.Ici j, x i := by
  classical
  have h1 := Finset.sum_inter_add_sum_sdiff S (Finset.Ici j) x
  have h2 := Finset.sum_inter_add_sum_sdiff (Finset.Ici j) S x
  rw [Finset.inter_comm] at h2
  have h3 : (S \ Finset.Ici j).card = (Finset.Ici j \ S).card :=
    Finset.card_sdiff_comm (hS.trans hk.symm)
  have h4 : ∑ i ∈ S \ Finset.Ici j, x i ≤ (S \ Finset.Ici j).card • x j := by
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => hx ?_
    simp only [Finset.mem_sdiff, Finset.mem_Ici, not_le] at hi
    exact hi.2.le
  have h5 : (Finset.Ici j \ S).card • x j ≤ ∑ i ∈ Finset.Ici j \ S, x i := by
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => hx ?_
    simp only [Finset.mem_sdiff, Finset.mem_Ici] at hi
    exact hi.1
  rw [h3] at h4
  linarith

theorem abel_nonneg : ∀ (n : ℕ) (c δ : Fin (n + 1) → ℝ), Monotone c →
    (∀ j, 0 ≤ ∑ i ∈ Finset.Ici j, δ i) → c 0 * ∑ i, δ i ≤ ∑ i, c i * δ i := by
  intro n
  induction n with
  | zero => intro c δ _ _; simp
  | succ n ih =>
    intro c δ hc hδ
    have htail : ∀ j : Fin (n + 1), ∑ i ∈ Finset.Ici j.succ, δ i =
        ∑ i ∈ Finset.Ici j, δ i.succ := by
      intro j
      rw [← Fin.map_succEmb_Ici, Finset.sum_map]
      rfl
    have h1 := ih (fun i => c i.succ) (fun i => δ i.succ)
      (fun a b hab => hc (Fin.succ_le_succ_iff.2 hab)) (fun j => by rw [← htail]; exact hδ _)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => c i * δ i)]
    have h2 : 0 ≤ ∑ i : Fin (n + 1), δ i.succ := by
      have := hδ (Fin.succ 0)
      rw [htail] at this
      have h3 : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by ext; simp
      rwa [h3] at this
    have h3 : c 0 ≤ c (Fin.succ 0) := hc (Fin.zero_le _)
    nlinarith [mul_le_mul_of_nonneg_right h3 h2]

theorem eval_deg_one {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous 1) (u v : ℝ) :
    eval ![u, v] F = u * eval ![1, 0] F + v * eval ![0, 1] F := by
  have h1 := line_degree hF ![u, 0] ![0, 1]
  have h2 := eval_line F ![u, 0] ![0, 1] v
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h1.1)] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1.2] at h2
  have h3 : (line F ![u, 0] ![0, 1]).coeff 0 = u * eval ![1, 0] F := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_line]
    have := eval_smul_of_homogeneous hF u ![1, 0]
    rw [pow_one] at this
    rw [← this]
    congr 2
    ext j; fin_cases j <;> simp
  rw [h3] at h2
  have h4 : (fun j => (![u, 0] : Fin 2 → ℝ) j + v * (![0, 1] : Fin 2 → ℝ) j) = ![u, v] := by
    ext j; fin_cases j <;> simp
  rw [h4] at h2
  linarith

/-- Convexity along the segment from `(1, 0)` to `(0, 1)` of `∑ ψ (θ i)`; the convex function `ψ`
is given with a monotone subgradient `D` on a set `I` containing the roots. -/
theorem Hyp.sum_le (h : Hyp θ E) (hmono : ∀ w, Monotone (θ w)) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v = 1) (ψ D : ℝ → ℝ) (I : Set ℝ)
    (hψ : ∀ a ∈ I, ∀ b ∈ I, ψ a + D a * (b - a) ≤ ψ b)
    (hD : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → D a ≤ D b) (hI : ∀ i, θ ![u, v] i ∈ I)
    (hI1 : ∀ i, θ ![1, 0] i ∈ I) (hI2 : ∀ i, θ ![0, 1] i ∈ I) :
    ∑ i, ψ (θ ![u, v] i) ≤ u * ∑ i, ψ (θ ![1, 0] i) + v * ∑ i, ψ (θ ![0, 1] i) := by
  have htot : ∑ i, θ ![u, v] i = u * ∑ i, θ ![1, 0] i + v * ∑ i, θ ![0, 1] i := by
    have h1 : ∀ w, ∑ i, θ w i = eval w (E 1) := by
      intro w; rw [h.ev, esymm_one]; simp
    rw [h1, h1, h1]
    exact eval_deg_one (h.hom 1) u v
  set δ : Fin n → ℝ := fun i => u * θ ![1, 0] i + v * θ ![0, 1] i - θ ![u, v] i with hδ
  have hδ0 : ∑ i, δ i = 0 := by
    simp only [hδ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htot]; ring
  have htail : ∀ j, 0 ≤ ∑ i ∈ Finset.Ici j, δ i := by
    intro j
    obtain ⟨E', hE'⟩ := h.sums (Finset.Ici j).card
    have := hE'.le_of_axes (α := ∑ i ∈ Finset.Ici j, θ ![1, 0] i)
      (β := ∑ i ∈ Finset.Ici j, θ ![0, 1] i)
      (fun S => sum_le_sum_tail _ (hmono _) j rfl _ S.2)
      (fun S => sum_le_sum_tail _ (hmono _) j rfl _ S.2) hu hv ⟨Finset.Ici j, rfl⟩
    simp only [hδ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only at this
    linarith
  have hsum : 0 ≤ ∑ i, D (θ ![u, v] i) * δ i := by
    cases n with
    | zero => simp
    | succ n =>
      have := abel_nonneg n (fun i => D (θ ![u, v] i)) δ
        (fun a b hab => hD _ (hI a) _ (hI b) (hmono _ hab)) htail
      rwa [hδ0, mul_zero] at this
  have hpt : ∀ i, ψ (θ ![u, v] i) + D (θ ![u, v] i) * δ i ≤
      u * ψ (θ ![1, 0] i) + v * ψ (θ ![0, 1] i) := by
    intro i
    have h1 := mul_le_mul_of_nonneg_left (hψ _ (hI i) _ (hI1 i)) hu
    have h2 := mul_le_mul_of_nonneg_left (hψ _ (hI i) _ (hI2 i)) hv
    have h3 : v = 1 - u := by linarith
    simp only [hδ]
    subst h3
    nlinarith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  linarith

end Sums

end BapatGurvitsStability

/- BapatGurvitsStability/Stable.lean -/

/-!
# Bapat–Gurvits stability: stable forms that are positive on the closed positive orthant

`TPos d p` says that the real polynomial `p` is homogeneous of degree `d`, does not vanish when all
arguments have positive imaginary parts, and is positive at nonzero nonnegative real points.  The
class is closed under partial derivatives (`TPos.deriv`) and under setting the first variable to
zero (`TPos.restrict`).  `TPos.rts` are the negated roots of `t ↦ p (x + t e)`.
-/

namespace BapatGurvitsStability

open MvPolynomial

/-- Homogeneous, stable, and positive at nonzero nonnegative points. -/
structure TPos {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop where
  hom : p.IsHomogeneous d
  stab : ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).im) → eval z (map (algebraMap ℝ ℂ) p) ≠ 0
  pos : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) → 0 < eval x p

namespace TPos

variable {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}

theorem ne_zero (h : TPos d p) (z : Fin n → ℂ) (hz : ∀ i, 0 ≤ (z i).im) (hz' : ∃ i, 0 < (z i).im) :
    eval z (map (algebraMap ℝ ℂ) p) ≠ 0 := by
  set P := map (algebraMap ℝ ℂ) p with hP
  have hPh : P.IsHomogeneous d := h.hom.map _
  have hpos : 0 < ‖eval (fun j => ((z j).im : ℂ)) P‖ := by
    rw [hP, eval_ofReal, Complex.norm_real]
    exact norm_pos_iff.2 (h.pos _ hz hz').ne'
  have h1 : ∀ ε : ℝ, 0 < ε → ‖eval (fun j => ((z j).im : ℂ)) P‖ ≤
      ‖eval (fun j => z j + (ε : ℂ) * Complex.I) P‖ := by
    intro ε hε
    have := norm_eval_ge hPh (fun j => z j + (ε : ℂ) * Complex.I) (fun j => ((z j).im : ℂ))
      zero_le_one (fun s hs => h.stab _ fun j => by
        simp
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + s.im) (hz j)])
    simpa using this
  have hc : Continuous fun ε : ℝ => ‖eval (fun j => z j + (ε : ℂ) * Complex.I) P‖ :=
    ((MvPolynomial.continuous_eval P).comp (by fun_prop)).norm
  have h2 : ‖eval (fun j => ((z j).im : ℂ)) P‖ ≤ ‖eval z P‖ := by
    have ht : Filter.Tendsto (fun ε : ℝ => ‖eval (fun j => z j + (ε : ℂ) * Complex.I) P‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖eval z P‖) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h1 ε hε)
  exact norm_pos_iff.1 (hpos.trans_le h2)

theorem eval_conj (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℂ) :
    eval (fun j => (starRingEnd ℂ) (z j)) (map (algebraMap ℝ ℂ) p) =
      (starRingEnd ℂ) (eval z (map (algebraMap ℝ ℂ) p)) := by
  rw [eval_map, eval_map, eval₂_comp_left (starRingEnd ℂ)]
  congr 1
  ext r; simp

theorem ne_zero' (h : TPos d p) (z : Fin n → ℂ) (hz : ∀ i, (z i).im ≤ 0)
    (hz' : ∃ i, (z i).im < 0) : eval z (map (algebraMap ℝ ℂ) p) ≠ 0 := by
  intro h0
  refine h.ne_zero (fun j => (starRingEnd ℂ) (z j)) (by simpa using hz) (by simpa using hz') ?_
  rw [eval_conj, h0, map_zero]

/-- On a real line in a nonnegative direction all zeros are real. -/
theorem im_eq_zero (h : TPos d p) (x e : Fin n → ℝ) (he : ∀ i, 0 ≤ e i) (he' : ∃ i, 0 < e i)
    (t : ℂ) (ht : eval (fun j => (x j : ℂ) + t * (e j : ℂ)) (map (algebraMap ℝ ℂ) p) = 0) :
    t.im = 0 := by
  obtain ⟨i, hi⟩ := he'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine h.ne_zero' _ (fun j => ?_) ⟨i, ?_⟩ ht
    · simpa using mul_nonpos_of_nonpos_of_nonneg hlt.le (he j)
    · simpa using mul_neg_of_neg_of_pos hlt hi
  · refine h.ne_zero _ (fun j => ?_) ⟨i, ?_⟩ ht
    · simpa using mul_nonneg hlt.le (he j)
    · simpa using mul_pos hlt hi

theorem single_nonneg (i : Fin n) : ∀ j, (0 : ℝ) ≤ (Pi.single i 1 : Fin n → ℝ) j := by
  intro j; by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem single_pos (i : Fin n) : ∃ j, (0 : ℝ) < (Pi.single i 1 : Fin n → ℝ) j := ⟨i, by simp⟩

theorem eval_derivative_line_single {R : Type*} [CommRing R] (G : MvPolynomial (Fin n) R)
    (x : Fin n → R) (i : Fin n) :
    (line G x (Pi.single i 1)).derivative = line (pderiv i G) x (Pi.single i 1) := by
  rw [derivative_line, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem ofReal_single (i : Fin n) :
    (fun j => (((Pi.single i 1 : Fin n → ℝ) j : ℝ) : ℂ)) = Pi.single i 1 := by
  funext j; by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem sum_re_pos (s : Multiset ℂ) (hs : s ≠ 0) (φ : ℂ → ℝ) (hφ : ∀ a ∈ s, 0 < φ a) :
    0 < (s.map φ).sum := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := hφ a (by simp)
    by_cases h : s = 0
    · subst h; simpa using h1
    · have := ih h fun b hb => hφ b (by simp [hb]); linarith

/-- Logarithmic derivative in a coordinate direction, as a sum over the zeros. -/
theorem logDeriv_eq (h : TPos (d + 1) p) (i : Fin n) (z : Fin n → ℂ)
    (hz : eval z (map (algebraMap ℝ ℂ) p) ≠ 0) :
    ∃ s : Multiset ℂ, s ≠ 0 ∧
      (∀ a ∈ s, eval (fun j => z j + a * (Pi.single i 1 : Fin n → ℂ) j)
        (map (algebraMap ℝ ℂ) p) = 0) ∧
      eval z (map (algebraMap ℝ ℂ) (pderiv i p)) /
        eval z (map (algebraMap ℝ ℂ) p) = (s.map fun a => 1 / (0 - a)).sum := by
  set P := map (algebraMap ℝ ℂ) p with hP
  set L := line P z (Pi.single i 1) with hL
  have hPh : P.IsHomogeneous (d + 1) := h.hom.map _
  obtain ⟨hd, hc⟩ := line_degree hPh z (Pi.single i 1)
  have hlead : eval (Pi.single i 1) P ≠ 0 := by
    rw [← ofReal_single, hP, eval_ofReal]
    exact_mod_cast (h.pos _ (single_nonneg i) (single_pos i)).ne'
  have hL0 : L ≠ 0 := by
    intro h0; rw [← hL, h0] at hc; exact hlead (by simpa using hc.symm)
  have hdeg : L.natDegree = d + 1 :=
    le_antisymm hd (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact hlead))
  have hsp : L.Splits := IsAlgClosed.splits L
  have hev : L.eval 0 = eval z P := by rw [hL, eval_line]; simp
  refine ⟨L.roots, ?_, ?_, ?_⟩
  · intro h0
    have := hsp.natDegree_eq_card_roots
    rw [h0, hdeg] at this; simp at this
  · intro a ha
    have := (Polynomial.mem_roots hL0).1 ha
    rwa [Polynomial.IsRoot, hL, eval_line] at this
  · have := hsp.eval_derivative_div_eval_of_ne_zero (x := 0) (by rwa [hev])
    rw [← this, hev, hL, eval_derivative_line_single, eval_line, hP, pderiv_map]
    simp

theorem deriv (h : TPos (d + 1) p) (i : Fin n) : TPos d (pderiv i p) where
  hom := by simpa using IsHomogeneous.pderiv (i := i) h.hom
  stab := by
    intro z hz h0
    have hne := h.stab z hz
    obtain ⟨s, hs, hs1, hs2⟩ := h.logDeriv_eq i z hne
    rw [h0, zero_div] at hs2
    have h1 : 0 < (s.map fun a => (-(1 / (0 - a)).im)).sum := by
      refine sum_re_pos s hs _ fun a ha => ?_
      have ha0 := hs1 a ha
      have him : a.im < 0 := by
        by_contra hcon
        rw [not_lt] at hcon
        refine h.stab _ (fun j => ?_) ha0
        by_cases hj : j = i
        · subst hj; simp; linarith [hz j]
        · simpa [Pi.single_eq_of_ne hj] using hz j
      have hna : 0 < Complex.normSq a := Complex.normSq_pos.2 (by rintro rfl; simp at him)
      simp only [zero_sub, one_div, Complex.inv_im, Complex.neg_im, neg_neg, Complex.normSq_neg]
      rw [neg_div', lt_div_iff₀ hna]; linarith
    have h2 : (s.map fun a => (-(1 / (0 - a)).im)).sum =
        -((s.map fun a => 1 / (0 - a)).sum).im := by
      have h3 := map_multiset_sum Complex.imAddGroupHom (s.map fun a => 1 / (0 - a))
      rw [Multiset.map_map] at h3
      rw [Multiset.sum_map_neg]
      exact congrArg Neg.neg h3.symm
    rw [h2, ← hs2] at h1
    simp at h1
  pos := by
    intro x hx hx'
    have hp0 := h.pos x hx hx'
    have hne : eval (fun j => (x j : ℂ)) (map (algebraMap ℝ ℂ) p) ≠ 0 := by
      rw [eval_ofReal]; exact_mod_cast hp0.ne'
    obtain ⟨s, hs, hs1, hs2⟩ := h.logDeriv_eq i _ hne
    rw [eval_ofReal, eval_ofReal] at hs2
    have h1 : 0 < (s.map fun a => ((1 / (0 - a)).re)).sum := by
      refine sum_re_pos s hs _ fun a ha => ?_
      have ha0 := hs1 a ha
      have him : a.im = 0 := h.im_eq_zero x (Pi.single i 1) (single_nonneg i) (single_pos i) a (by
        rw [← ofReal_single] at ha0; exact ha0)
      have har : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [him])
      have hre : a.re < 0 := by
        by_contra hcon
        rw [not_lt] at hcon
        have h3 := h.pos (fun j => x j + a.re * (Pi.single i 1 : Fin n → ℝ) j)
          (fun j => add_nonneg (hx j) (mul_nonneg hcon (single_nonneg i j)))
          (by
            obtain ⟨j, hj⟩ := hx'
            exact ⟨j, add_pos_of_pos_of_nonneg hj (mul_nonneg hcon (single_nonneg i j))⟩)
        rw [← ofReal_single, har] at ha0
        have h4 := eval_ofReal p (fun j => x j + a.re * (Pi.single i 1 : Fin n → ℝ) j)
        push_cast at h4
        rw [h4] at ha0
        exact h3.ne' (by exact_mod_cast ha0)
      rw [har, zero_sub, one_div, ← Complex.ofReal_neg, ← Complex.ofReal_inv, Complex.ofReal_re]
      exact inv_pos.2 (by linarith)
    have h2 : (s.map fun a => ((1 / (0 - a)).re)).sum =
        ((s.map fun a => 1 / (0 - a)).sum).re := by
      have h3 := map_multiset_sum Complex.reAddGroupHom (s.map fun a => 1 / (0 - a))
      rw [Multiset.map_map] at h3
      exact h3.symm
    rw [h2, ← hs2, ← Complex.ofReal_div, Complex.ofReal_re] at h1
    exact (div_pos_iff_of_pos_right hp0).1 h1

/-- Set the first variable to zero. -/
noncomputable def restr {R : Type*} [CommRing R] (p : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial (Fin n) R :=
  aeval (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) R) p

theorem eval_restr {R : Type*} [CommRing R] (p : MvPolynomial (Fin (n + 1)) R) (x : Fin n → R) :
    eval x (restr p) = eval (Fin.cons 0 x : Fin (n + 1) → R) p := by
  unfold restr
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp

theorem map_restr (p : MvPolynomial (Fin (n + 1)) ℝ) :
    map (algebraMap ℝ ℂ) (restr p) = restr (map (algebraMap ℝ ℂ) p) := by
  unfold restr
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun k => ?_) i <;> simp

theorem restrict {p : MvPolynomial (Fin (n + 2)) ℝ} (h : TPos d p) : TPos d (restr p) where
  hom := by
    have := h.hom.aeval (n := 1) (Fin.cons 0 X : Fin (n + 2) → MvPolynomial (Fin (n + 1)) ℝ) (by
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using isHomogeneous_zero _ _ _
      · simpa using isHomogeneous_X _ _)
    simpa [restr] using this
  stab := by
    intro z hz
    rw [map_restr, eval_restr]
    refine h.ne_zero _ (fun j => ?_) ⟨1, by simpa using hz 0⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simpa using (hz k).le
  pos := by
    intro x hx hx'
    rw [eval_restr]
    obtain ⟨i, hi⟩ := hx'
    refine h.pos _ (fun j => ?_) ⟨i.succ, by simpa using hi⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simpa using hx k

end TPos

end BapatGurvitsStability

/- BapatGurvitsStability/Roots.lean -/

/-!
# Bapat–Gurvits stability: the roots of a stable form in a coordinate direction

For `TPos d p` and a coordinate `i` we have `p (x + t e_i) = p (e_i) ∏ r, (t + θ_r x)` with real
numbers `θ_1 x ≤ ⋯ ≤ θ_d x` (`TPos.rts`).  For `x ≥ 0` they are at least `x i`.  The restriction of
`θ` to a plane is a hyperbolic family, so `∑ r, ψ (θ_r x)` is convex on segments for convex `ψ`
(`TPos.sum_rts_le`).  The first three derivatives of `p` in direction `e_i` are expressed by the
power sums of `1 / θ_r` (`TPos.derivs`).
-/

namespace BapatGurvitsStability

open MvPolynomial

theorem line_map {σ R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial σ R)
    (x e : σ → R) :
    (line G x e).map f = line (map f G) (fun j => f (x j)) (fun j => f (e j)) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [line_C]
  | add p q hp hq => simp only [line_add, map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [line_mul, map_mul, Polynomial.map_mul, hp, line_X, map_X]
    simp

theorem derivs_prod {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (hθ : ∀ i ∈ s, θ i ≠ 0) :
    let f : Polynomial ℝ := ∏ i ∈ s, (Polynomial.X + Polynomial.C (θ i))
    let a := ∑ i ∈ s, (θ i)⁻¹
    let g := ∑ i ∈ s, (θ i)⁻¹ ^ 2
    let c := ∑ i ∈ s, (θ i)⁻¹ ^ 3
    f.derivative.eval 0 = f.eval 0 * a ∧
    f.derivative.derivative.eval 0 = f.eval 0 * (a ^ 2 - g) ∧
    f.derivative.derivative.derivative.eval 0 = f.eval 0 * (a ^ 3 - 3 * a * g + 2 * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun j hj => hθ j (Finset.mem_insert_of_mem hj)
    have hi0 := hθ i (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, add_zero, zero_add, one_mul, h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

namespace TPos

variable {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}

theorem exists_rts (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) :
    ∃ θ : Fin d → ℝ, Monotone θ ∧
      line p x (Pi.single i 1) = Polynomial.C (eval (Pi.single i 1) p) *
        ∏ r, (Polynomial.X + Polynomial.C (θ r)) := by
  set P := map (algebraMap ℝ ℂ) p with hP
  have hmap : (line p x (Pi.single i 1)).map (algebraMap ℝ ℂ) =
      line P (fun j => (x j : ℂ)) (Pi.single i 1) := by
    rw [line_map, ← ofReal_single]; rfl
  set L := line P (fun j => (x j : ℂ)) (Pi.single i 1) with hL
  have hPh : P.IsHomogeneous d := h.hom.map _
  obtain ⟨hd, hc⟩ := line_degree hPh (fun j => (x j : ℂ)) (Pi.single i 1)
  have hleadr : eval (Pi.single i 1) P = ((eval (Pi.single i 1) p : ℝ) : ℂ) := by
    rw [← ofReal_single, hP, eval_ofReal]
  have hpos := h.pos _ (single_nonneg i) (single_pos i)
  have hlead : eval (Pi.single i 1) P ≠ 0 := by
    rw [hleadr]; exact_mod_cast hpos.ne'
  have hL0 : L ≠ 0 := by
    intro h0; rw [← hL, h0] at hc; exact hlead (by simpa using hc.symm)
  have hdeg : L.natDegree = d :=
    le_antisymm hd (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact hlead))
  have hsp : L.Splits := IsAlgClosed.splits L
  have hcard : L.roots.toList.length = d := by
    rw [Multiset.length_toList, ← hsp.natDegree_eq_card_roots, hdeg]
  have hreal : ∀ a ∈ L.roots, a = (a.re : ℂ) := by
    intro a ha
    have h1 := (Polynomial.mem_roots hL0).1 ha
    rw [Polynomial.IsRoot, hL, eval_line] at h1
    have h2 := h.im_eq_zero x (Pi.single i 1) (single_nonneg i) (single_pos i) a (by
      rw [← ofReal_single] at h1; exact h1)
    exact Complex.ext (by simp) (by simp [h2])
  let θ0 : Fin d → ℝ := fun r => -(L.roots.toList[(Fin.cast hcard.symm r)]).re
  have hfac := hsp.eq_prod_roots
  have hprod : (L.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
      ∏ r, (Polynomial.X + Polynomial.C ((θ0 r : ℝ) : ℂ)) := by
    conv_lhs => rw [← Multiset.coe_toList L.roots]
    rw [Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
    refine Fintype.prod_equiv (finCongr hcard) _ _ fun r => ?_
    have h1 := hreal _ (Multiset.mem_toList.1 (List.getElem_mem r.2))
    simp only [θ0, finCongr_apply, Complex.ofReal_neg, map_neg, ← sub_eq_add_neg]
    congr 2
  refine ⟨θ0 ∘ Tuple.sort θ0, Tuple.monotone_sort θ0, ?_⟩
  refine Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective ?_
  rw [hmap, hfac, hprod, Polynomial.leadingCoeff, hdeg, hc, hleadr, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_prod]
  congr 1
  rw [← Equiv.prod_comp (Tuple.sort θ0)]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp

/-- The numbers `θ_r` with `p (x + t e_i) = p (e_i) ∏ r, (t + θ_r)`, in increasing order. -/
noncomputable def rts (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) : Fin d → ℝ :=
  (h.exists_rts i x).choose

theorem rts_mono (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) : Monotone (h.rts i x) :=
  (h.exists_rts i x).choose_spec.1

theorem line_eq (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) :
    line p x (Pi.single i 1) = Polynomial.C (eval (Pi.single i 1) p) *
        ∏ r, (Polynomial.X + Polynomial.C (h.rts i x r)) :=
  (h.exists_rts i x).choose_spec.2

theorem lead_pos (h : TPos d p) (i : Fin n) : 0 < eval (Pi.single i 1) p :=
  h.pos _ (single_nonneg i) (single_pos i)

theorem eval_eq (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    eval (fun j => x j + t * (Pi.single i 1 : Fin n → ℝ) j) p =
      eval (Pi.single i 1) p * ∏ r, (t + h.rts i x r) := by
  rw [← eval_line, h.line_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp

/-- For `x ≥ 0` the roots are at least `x i`. -/
theorem le_rts (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (r : Fin d) :
    x i ≤ h.rts i x r := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 := h.eval_eq i x (-(h.rts i x r))
  rw [Finset.prod_eq_zero (Finset.mem_univ r) (by ring), mul_zero] at h1
  refine (h.pos _ (fun j => ?_) ⟨i, ?_⟩).ne' h1
  · by_cases hj : j = i
    · subst hj; simp; linarith
    · simpa [Pi.single_eq_of_ne hj] using hx j
  · simpa using hcon

theorem prod_X_add_C_coeff_eq (θ : Fin d → ℝ) {m : ℕ} (hm : m ≤ d) :
    (∏ r, (Polynomial.X + Polynomial.C (θ r))).coeff (d - m) = eval θ (esymm (Fin d) ℝ m) := by
  have h1 := Multiset.prod_X_add_C_coeff (Finset.univ.val.map θ) (k := d - m) (by simp)
  rw [Multiset.map_map] at h1
  have h2 : eval θ (esymm (Fin d) ℝ m) = (Multiset.map θ Finset.univ.val).esymm m := by
    rw [← aeval_esymm_eq_multiset_esymm (Fin d) ℝ, ← coe_aeval_eq_eval]; rfl
  rw [h2, Finset.prod_eq_multiset_prod]
  have h3 : Multiset.card (Finset.univ.val.map θ) - (d - m) = m := by simp; omega
  rw [h3] at h1
  exact h1

/-- Scaling of the elementary symmetric functions of the roots. -/
theorem esymm_scale (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (c : ℝ) {m : ℕ} (hm : m ≤ d) :
    eval (h.rts i fun j => c * x j) (esymm (Fin d) ℝ m) =
      c ^ m * eval (h.rts i x) (esymm (Fin d) ℝ m) := by
  rw [← eval_smul_of_homogeneous (esymm_homogeneous m), ← prod_X_add_C_coeff_eq _ hm,
    ← prod_X_add_C_coeff_eq _ hm]
  refine congrArg (fun q : Polynomial ℝ => q.coeff (d - m)) (Polynomial.funext fun t => ?_)
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  refine mul_left_cancel₀ (h.lead_pos i).ne' ?_
  rw [← h.eval_eq]
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, zero_add, add_zero]
    rw [eval_smul_of_homogeneous h.hom]
    simp [mul_comm]
  · have h1 : (fun j => c * x j + t * (Pi.single i 1 : Fin n → ℝ) j) =
        fun j => c * (x j + (t / c) * (Pi.single i 1 : Fin n → ℝ) j) := by
      funext j; field_simp
    rw [h1, eval_smul_of_homogeneous h.hom, h.eval_eq]
    have h2 : ∏ r, (t + c * h.rts i x r) = c ^ d * ∏ r, (t / c + h.rts i x r) := by
      have : ∀ r, t + c * h.rts i x r = c * (t / c + h.rts i x r) := fun r => by field_simp
      simp_rw [this, Finset.prod_mul_distrib]
      simp
    rw [h2]; ring

/-- The roots on a plane form a hyperbolic family. -/
theorem exists_hyp (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) :
    ∃ E, Hyp (fun w : Fin 2 → ℝ => h.rts i fun j => w 0 * P j + w 1 * Q j) E := by
  let F0 : Polynomial (MvPolynomial (Fin 2) ℝ) :=
    line (map (C : ℝ →+* MvPolynomial (Fin 2) ℝ) p) (fun j => X 0 * C (P j) + X 1 * C (Q j))
      (fun j => C ((Pi.single i 1 : Fin n → ℝ) j))
  have hF0 : ∀ w : Fin 2 → ℝ, F0.map (eval w) =
      line p (fun j => w 0 * P j + w 1 * Q j) (Pi.single i 1) := by
    intro w
    simp only [F0]
    rw [line_map, map_map]
    have h1 : (eval w).comp (C : ℝ →+* MvPolynomial (Fin 2) ℝ) = RingHom.id ℝ := by
      ext r; simp
    rw [h1, map_id]
    simp
  let H : ℕ → MvPolynomial (Fin 2) ℝ := fun m =>
    if m ≤ d then C (eval (Pi.single i 1) p)⁻¹ * F0.coeff (d - m) else 0
  have hH : ∀ m w, eval w (H m) =
      eval (h.rts i fun j => w 0 * P j + w 1 * Q j) (esymm (Fin d) ℝ m) := by
    intro m w
    by_cases hm : m ≤ d
    · simp only [H, hm, ite_true, map_mul, eval_C]
      have h1 : eval w (F0.coeff (d - m)) = (F0.map (eval w)).coeff (d - m) := by
        rw [Polynomial.coeff_map]
      rw [h1, hF0, h.line_eq, Polynomial.coeff_C_mul, prod_X_add_C_coeff_eq _ hm]
      field_simp [(h.lead_pos i).ne']
    · simp only [H, hm, ite_false, map_zero]
      have : esymm (Fin d) ℝ m = 0 := by
        unfold esymm
        rw [Finset.powersetCard_eq_empty.2 (by simpa using hm)]
        simp
      rw [this, map_zero]
  refine ⟨fun m => homogeneousComponent m (H m), fun m => homogeneousComponent_isHomogeneous _ _,
    fun m w => ?_⟩
  rw [eval_homogeneousComponent_of_scaling, hH]
  intro c w
  rw [hH, hH]
  by_cases hm : m ≤ d
  · rw [← h.esymm_scale i _ c hm]
    congr 2
    funext j; ring_nf
  · have : esymm (Fin d) ℝ m = 0 := by
      unfold esymm
      rw [Finset.powersetCard_eq_empty.2 (by simpa using hm)]
      simp
    simp [this]

/-- Convexity on segments of a sum over the roots. -/
theorem sum_rts_le (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u + v = 1) (ψ D : ℝ → ℝ) (I : Set ℝ)
    (hψ : ∀ a ∈ I, ∀ b ∈ I, ψ a + D a * (b - a) ≤ ψ b)
    (hD : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → D a ≤ D b)
    (hI : ∀ r, h.rts i (fun j => u * P j + v * Q j) r ∈ I)
    (hI1 : ∀ r, h.rts i P r ∈ I) (hI2 : ∀ r, h.rts i Q r ∈ I) :
    ∑ r, ψ (h.rts i (fun j => u * P j + v * Q j) r) ≤
      u * ∑ r, ψ (h.rts i P r) + v * ∑ r, ψ (h.rts i Q r) := by
  obtain ⟨E, hE⟩ := h.exists_hyp i P Q
  have h1 : (fun j => (![1, 0] : Fin 2 → ℝ) 0 * P j + (![1, 0] : Fin 2 → ℝ) 1 * Q j) = P := by
    funext j; simp
  have h2 : (fun j => (![0, 1] : Fin 2 → ℝ) 0 * P j + (![0, 1] : Fin 2 → ℝ) 1 * Q j) = Q := by
    funext j; simp
  have := hE.sum_le (fun w => h.rts_mono i _) hu hv huv ψ D I hψ hD
    (by simpa using hI) (by simpa [h1] using hI1) (by simpa [h2] using hI2)
  simpa [h1, h2] using this

/-- The derivatives of `p` in direction `e_i` in terms of the power sums of `1 / θ_r`. -/
theorem derivs (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hθ : ∀ r, h.rts i x r ≠ 0) :
    let a := ∑ r, (h.rts i x r)⁻¹
    let g := ∑ r, (h.rts i x r)⁻¹ ^ 2
    let c := ∑ r, (h.rts i x r)⁻¹ ^ 3
    eval x (pderiv i p) = eval x p * a ∧
    eval x (pderiv i (pderiv i p)) = eval x p * (a ^ 2 - g) ∧
    eval x (pderiv i (pderiv i (pderiv i p))) = eval x p * (a ^ 3 - 3 * a * g + 2 * c) := by
  have key := derivs_prod Finset.univ (h.rts i x) fun r _ => hθ r
  have hev : ∀ q : MvPolynomial (Fin n) ℝ, eval x q = (line q x (Pi.single i 1)).eval 0 := by
    intro q; rw [eval_line]; simp
  simp only at key ⊢
  obtain ⟨h1, h2, h3⟩ := key
  rw [hev (pderiv i p), hev (pderiv i (pderiv i p)), hev (pderiv i (pderiv i (pderiv i p))),
    hev p]
  simp only [← eval_derivative_line_single]
  rw [h.line_eq]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.eval_mul, Polynomial.eval_C]
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end TPos

end BapatGurvitsStability

/- BapatGurvitsStability/Local.lean -/

/-!
# Bapat–Gurvits stability: second-order data of a stable form

`lg p i x = ∂_i log p (x)` and `gg p i x = -∂_i² log p (x)`.  For `TPos d p` these are the sums of
`1 / θ_r` and `1 / θ_r²` over the roots.  Convexity over the roots gives

* `lg_tangent`: the tangent inequality for `lg p i` on segments of the orthant;
* `gg_tangent`: the tangent inequality for `3 M lg p i - gg p i` where `x i ≥ 1 / M`;
* `lg_second`: nonnegativity of the second derivative of `lg p i` in directions that point into
  the orthant, in polynomial form.
-/

namespace BapatGurvitsStability

open MvPolynomial

variable {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}

/-- `∂_i log p` at `x`. -/
noncomputable def lg (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  eval x (pderiv i p) / eval x p

/-- `-∂_i² log p` at `x`. -/
noncomputable def gg (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  lg p i x ^ 2 - eval x (pderiv i (pderiv i p)) / eval x p

namespace TPos

theorem rts_pos (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : 0 < x i)
    (r : Fin d) : 0 < h.rts i x r := hi.trans_le (h.le_rts i x hx r)

theorem lg_eq (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : 0 < x i) :
    lg p i x = ∑ r, (h.rts i x r)⁻¹ ∧ gg p i x = ∑ r, (h.rts i x r)⁻¹ ^ 2 := by
  have hp := (h.pos x hx ⟨i, hi⟩).ne'
  obtain ⟨h1, h2, -⟩ := h.derivs i x fun r => (h.rts_pos i x hx hi r).ne'
  have h3 : lg p i x = ∑ r, (h.rts i x r)⁻¹ := by
    unfold lg; rw [h1]; field_simp
  refine ⟨h3, ?_⟩
  unfold gg
  rw [h3, h2]; field_simp; ring

theorem comb_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {P Q : Fin n → ℝ}
    (hP : ∀ j, 0 ≤ P j) (hQ : ∀ j, 0 ≤ Q j) (j : Fin n) : 0 ≤ u * P j + v * Q j :=
  add_nonneg (mul_nonneg hu (hP j)) (mul_nonneg hv (hQ j))

/-- `lg p i` is convex on segments of the orthant. -/
theorem lg_seg (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) (hP : ∀ j, 0 ≤ P j)
    (hQ : ∀ j, 0 ≤ Q j) (hPi : 0 < P i) (hQi : 0 < Q i) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) :
    lg p i (fun j => u * P j + v * Q j) ≤ u * lg p i P + v * lg p i Q := by
  have hxi : 0 < u * P i + v * Q i := by
    rcases hu.lt_or_eq with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 hPi) (mul_nonneg hv hQi.le)
    · rw [← h1] at huv ⊢; simp at huv; rw [huv]; simpa using hQi
  have hx := comb_nonneg hu hv hP hQ
  rw [(h.lg_eq i _ hx hxi).1, (h.lg_eq i P hP hPi).1, (h.lg_eq i Q hQ hQi).1]
  refine h.sum_rts_le i P Q hu hv huv (fun θ => θ⁻¹) (fun θ => -(θ⁻¹) ^ 2) (Set.Ioi 0) ?_ ?_
    (h.rts_pos i _ hx hxi) (h.rts_pos i P hP hPi) (h.rts_pos i Q hQ hQi)
  · intro a ha b hb
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    have : b⁻¹ - (a⁻¹ + -(a⁻¹) ^ 2 * (b - a)) = b⁻¹ * (a⁻¹) ^ 2 * (b - a) ^ 2 := by
      field_simp; ring
    have h2 : 0 ≤ b⁻¹ * (a⁻¹) ^ 2 * (b - a) ^ 2 := by positivity
    linarith
  · intro a ha b hb hab
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    have h1 : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha' hab
    have h2 : 0 < b⁻¹ := inv_pos.2 hb'
    nlinarith

/-- `3 M lg p i - gg p i` is convex on segments of the part `x i ≥ 1 / M` of the orthant. -/
theorem gg_seg (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) (hP : ∀ j, 0 ≤ P j)
    (hQ : ∀ j, 0 ≤ Q j) {M : ℝ} (hM : 0 < M) (hPi : M⁻¹ ≤ P i) (hQi : M⁻¹ ≤ Q i) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    3 * M * lg p i (fun j => u * P j + v * Q j) - gg p i (fun j => u * P j + v * Q j) ≤
      u * (3 * M * lg p i P - gg p i P) + v * (3 * M * lg p i Q - gg p i Q) := by
  have hM' : 0 < M⁻¹ := inv_pos.2 hM
  have hxi : M⁻¹ ≤ u * P i + v * Q i := by
    have h1 := mul_le_mul_of_nonneg_left hPi hu
    have h2 := mul_le_mul_of_nonneg_left hQi hv
    have h3 : u * M⁻¹ + v * M⁻¹ = M⁻¹ := by rw [← add_mul, huv, one_mul]
    linarith
  have hx := comb_nonneg hu hv hP hQ
  have key : ∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j) → M⁻¹ ≤ y i →
      3 * M * lg p i y - gg p i y =
        ∑ r, (3 * M * (h.rts i y r)⁻¹ - (h.rts i y r)⁻¹ ^ 2) := by
    intro y hy hyi
    obtain ⟨h1, h2⟩ := h.lg_eq i y hy (hM'.trans_le hyi)
    rw [h1, h2, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [key _ hx hxi, key P hP hPi, key Q hQ hQi]
  have hinv : ∀ a : ℝ, M⁻¹ ≤ a → 0 < a⁻¹ ∧ a⁻¹ ≤ M := by
    intro a ha
    have h0 := hM'.trans_le ha
    exact ⟨inv_pos.2 h0, (inv_le_comm₀ h0 hM).2 ha⟩
  refine h.sum_rts_le i P Q hu hv huv (fun θ => 3 * M * θ⁻¹ - θ⁻¹ ^ 2)
    (fun θ => -(3 * M * θ⁻¹ ^ 2 - 2 * θ⁻¹ ^ 3)) (Set.Ici M⁻¹) ?_ ?_
    (fun r => hxi.trans (h.le_rts i _ hx r)) (fun r => hPi.trans (h.le_rts i P hP r))
    (fun r => hQi.trans (h.le_rts i Q hQ r))
  · intro a ha b hb
    have ha0 : 0 < a := hM'.trans_le ha
    have hb0 : 0 < b := hM'.trans_le hb
    obtain ⟨ha1, ha2⟩ := hinv a ha
    obtain ⟨hb1, hb2⟩ := hinv b hb
    have h1 : (3 * M * b⁻¹ - b⁻¹ ^ 2) -
        (3 * M * a⁻¹ - a⁻¹ ^ 2 + -(3 * M * a⁻¹ ^ 2 - 2 * a⁻¹ ^ 3) * (b - a)) =
        (a⁻¹ - b⁻¹) ^ 2 * b * (3 * M - 2 * a⁻¹ - b⁻¹) := by
      field_simp; ring
    have h2 : 0 ≤ (a⁻¹ - b⁻¹) ^ 2 * b * (3 * M - 2 * a⁻¹ - b⁻¹) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  · intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := hinv a ha
    obtain ⟨hb1, hb2⟩ := hinv b hb
    have h1 : b⁻¹ ≤ a⁻¹ := inv_anti₀ (hM'.trans_le ha) hab
    set s := a⁻¹
    set t := b⁻¹
    have h3 : (3 * M * s ^ 2 - 2 * s ^ 3) - (3 * M * t ^ 2 - 2 * t ^ 3) =
      (s - t) * (3 * M * (s + t) - 2 * (s ^ 2 + s * t + t ^ 2)) := by ring
    have h4 : 0 ≤ 3 * M * (s + t) - 2 * (s ^ 2 + s * t + t ^ 2) := by
      nlinarith [mul_nonneg ha1.le (sub_nonneg.2 ha2), mul_nonneg hb1.le (sub_nonneg.2 hb2),
        mul_nonneg ha1.le (sub_nonneg.2 hb2), mul_nonneg hb1.le (sub_nonneg.2 ha2)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h4]

end TPos

theorem hasDerivAt_eval_line (F : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => eval (fun j => x j + s * v j) F) (∑ j, v j * eval x (pderiv j F))
      0 := by
  have h := (line F x v).hasDerivAt 0
  have h1 : (fun s : ℝ => (line F x v).eval s) = fun s => eval (fun j => x j + s * v j) F := by
    funext s; rw [eval_line]
  rw [derivative_line, Polynomial.eval_finsetSum] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_line, zero_mul, add_zero] at h
  exact h

/-- A chord inequality and differentiability give the tangent inequality. -/
theorem tangent_of_chord {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D 0)
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ (1 - s) * f 0 + s * f 1) : f 0 + D ≤ f 1 := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hf).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => (ne_of_gt hx : x ≠ 0)))
  have h2 : D ≤ f 1 - f 0 := by
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
    have := hc s ⟨hs.1.le, hs.2.le⟩
    rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ hs.1]
    linarith
  linarith

/-- Derivative along `v` of `p` at `x`. -/
noncomputable def dv (v : Fin n → ℝ) (x : Fin n → ℝ) (F : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ j, v j * eval x (pderiv j F)

/-- Second derivative along `v`. -/
noncomputable def dv2 (v : Fin n → ℝ) (x : Fin n → ℝ) (F : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ j, v j * dv v x (pderiv j F)

theorem hasDerivAt_lg {x v : Fin n → ℝ} (i : Fin n) (hp : eval x p ≠ 0) :
    HasDerivAt (fun s : ℝ => lg p i (fun j => x j + s * v j))
      ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) / eval x p ^ 2) 0 := by
  have := (hasDerivAt_eval_line (pderiv i p) x v).fun_div (hasDerivAt_eval_line p x v)
    (by simpa using hp)
  simpa [lg, dv] using this

theorem hasDerivAt_gg {x v : Fin n → ℝ} (i : Fin n) (hp : eval x p ≠ 0) :
    HasDerivAt (fun s : ℝ => gg p i (fun j => x j + s * v j))
      (2 * lg p i x * ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) /
          eval x p ^ 2) -
        (dv v x (pderiv i (pderiv i p)) * eval x p - eval x (pderiv i (pderiv i p)) * dv v x p) /
          eval x p ^ 2) 0 := by
  have h1 := (hasDerivAt_lg (v := v) i hp).fun_pow 2
  have h2 := (hasDerivAt_eval_line (pderiv i (pderiv i p)) x v).fun_div
    (hasDerivAt_eval_line p x v) (by simpa using hp)
  have := h1.fun_sub h2
  simpa [gg, dv] using this

namespace TPos

theorem lg_tangent (h : TPos d p) (i : Fin n) (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hxv : ∀ j, 0 ≤ x j + v j) (hi : 0 < x i) (hi' : 0 < x i + v i) :
    lg p i x + (dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) / eval x p ^ 2 ≤
      lg p i (fun j => x j + v j) := by
  have hp := (h.pos x hx ⟨i, hi⟩).ne'
  have := tangent_of_chord (hasDerivAt_lg (v := v) i hp) (by
    intro s hs
    have := h.lg_seg i x (fun j => x j + v j) hx hxv hi hi' (sub_nonneg.2 hs.2) hs.1 (by ring)
    have h1 : (fun j => (1 - s) * x j + s * (x j + v j)) = fun j => x j + s * v j := by
      funext j; ring
    rw [h1] at this
    simpa using this)
  simpa using this

theorem gg_tangent (h : TPos d p) (i : Fin n) (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hxv : ∀ j, 0 ≤ x j + v j) {M : ℝ} (hM : 0 < M) (hi : M⁻¹ ≤ x i) (hi' : M⁻¹ ≤ x i + v i) :
    3 * M * lg p i x - gg p i x +
      (3 * M * ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) /
          eval x p ^ 2) -
        (2 * lg p i x * ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) /
          eval x p ^ 2) -
        (dv v x (pderiv i (pderiv i p)) * eval x p - eval x (pderiv i (pderiv i p)) * dv v x p) /
          eval x p ^ 2)) ≤
      3 * M * lg p i (fun j => x j + v j) - gg p i (fun j => x j + v j) := by
  have hi0 : 0 < x i := (inv_pos.2 hM).trans_le hi
  have hp := (h.pos x hx ⟨i, hi0⟩).ne'
  have := tangent_of_chord
    (((hasDerivAt_lg (v := v) i hp).const_mul (3 * M)).fun_sub (hasDerivAt_gg (v := v) i hp)) (by
    intro s hs
    have := h.gg_seg i x (fun j => x j + v j) hx hxv hM hi hi' (sub_nonneg.2 hs.2) hs.1 (by ring)
    have h1 : (fun j => (1 - s) * x j + s * (x j + v j)) = fun j => x j + s * v j := by
      funext j; ring
    rw [h1] at this
    simpa using this)
  simpa using this

end TPos

theorem coeff_two_nonneg {R : Polynomial ℝ} (h0 : R.coeff 0 = 0) (h1 : R.coeff 1 = 0) {ε : ℝ}
    (hε : 0 < ε) (hR : ∀ s ∈ Set.Ioo 0 ε, 0 ≤ R.eval s) : 0 ≤ R.coeff 2 := by
  have h2 : R = Polynomial.X ^ 2 * R.divX.divX := by
    have e1 := R.divX_mul_X_add
    have e2 := R.divX.divX_mul_X_add
    rw [h0, map_zero, add_zero] at e1
    rw [Polynomial.coeff_divX, h1, map_zero, add_zero] at e2
    rw [← e2] at e1
    conv_lhs => rw [← e1]
    ring
  have h3 : ∀ s ∈ Set.Ioo 0 ε, 0 ≤ R.divX.divX.eval s := by
    intro s hs
    have := hR s hs
    rw [h2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact (mul_nonneg_iff_of_pos_left (pow_pos hs.1 2)).1 this
  have h4 : R.coeff 2 = R.divX.divX.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, Polynomial.coeff_divX]
  rw [h4]
  have ht : Filter.Tendsto (fun s => R.divX.divX.eval s) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (R.divX.divX.eval 0)) :=
    (R.divX.divX.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs using h3 s hs

theorem line_coeffs (F : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    (line F x v).coeff 0 = eval x F ∧ (line F x v).coeff 1 = dv v x F ∧
      2 * (line F x v).coeff 2 = dv2 v x F := by
  have hev : ∀ q : MvPolynomial (Fin n) ℝ, (line q x v).coeff 0 = eval x q := by
    intro q; rw [Polynomial.coeff_zero_eq_eval_zero, eval_line]; simp
  have h1 : ∀ q : MvPolynomial (Fin n) ℝ, (line q x v).coeff 1 = dv v x q := by
    intro q
    have := congrArg (fun R : Polynomial ℝ => R.coeff 0) (derivative_line q x v)
    simp only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      hev] at this
    simpa [dv] using this
  refine ⟨hev F, h1 F, ?_⟩
  have := congrArg (fun R : Polynomial ℝ => R.coeff 1) (derivative_line F x v)
  simp only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    h1] at this
  rw [dv2, ← this]
  norm_num
  ring

/-- Nonnegativity of the second derivative of `lg p i` at `x` in a direction `v` pointing into the
orthant. -/
theorem TPos.lg_second (h : TPos d p) (i : Fin n) (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hi : 0 < x i) {ε : ℝ} (hε : 0 < ε)
    (hv : ∀ s ∈ Set.Ioo 0 ε, (∀ j, 0 ≤ x j + s * v j) ∧ 0 < x i + s * v i) :
    0 ≤ eval x p ^ 2 * dv2 v x (pderiv i p) - eval x p * eval x (pderiv i p) * dv2 v x p -
      2 * (dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) * dv v x p := by
  have hp := h.pos x hx ⟨i, hi⟩
  obtain ⟨a0, a1, a2⟩ := line_coeffs p x v
  obtain ⟨b0, b1, b2⟩ := line_coeffs (pderiv i p) x v
  set Z := eval x p
  set K := dv v x (pderiv i p) * Z - eval x (pderiv i p) * dv v x p
  let R : Polynomial ℝ := Polynomial.C (Z ^ 2) * line (pderiv i p) x v -
    Polynomial.C (Z * eval x (pderiv i p)) * line p x v -
      Polynomial.C K * (Polynomial.X * line p x v)
  have r2 := coeff_two_nonneg (R := R) (ε := ε)
    (by simp only [R, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
          Polynomial.coeff_C_zero, Polynomial.coeff_X_zero, zero_mul, a0, b0]; ring)
    (by simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
          a0, a1, b1, K]; ring)
    hε (by
      intro s hs
      obtain ⟨hs1, hs2⟩ := hv s hs
      have h1 := h.lg_tangent i x (fun j => s * v j) hx hs1 hi hs2
      have e1 : ∀ F, dv (fun j => s * v j) x F = s * dv v x F := by
        intro F; simp only [dv, Finset.mul_sum, mul_assoc]
      have hq := h.pos _ hs1 ⟨i, hs2⟩
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_line]
      rw [e1, e1] at h1
      unfold lg at h1
      rw [le_div_iff₀ hq] at h1
      have hZ : eval x p = Z := rfl
      have h2 : eval x (pderiv i p) / eval x p + (s * dv v x (pderiv i p) * eval x p -
          eval x (pderiv i p) * (s * dv v x p)) / eval x p ^ 2 =
          (Z * eval x (pderiv i p) + s * K) / Z ^ 2 := by
        simp only [K, hZ]; field_simp
      rw [h2, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hp 2)] at h1
      linarith)
  simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at r2
  rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_X_mul, a1] at r2
  norm_num at r2
  have : Z ^ 2 * dv2 v x (pderiv i p) - Z * eval x (pderiv i p) * dv2 v x p - 2 * K * dv v x p =
      2 * (Z ^ 2 * (line (pderiv i p) x v).coeff 2 -
        Z * eval x (pderiv i p) * (line p x v).coeff 2 - K * dv v x p) := by
    rw [← a2, ← b2]; ring
  rw [this]
  linarith

end BapatGurvitsStability

/- BapatGurvitsStability/Elimination.lean -/

/-!
# Bapat–Gurvits stability: one elimination

Let `p` be a stable form of degree `n = m + 2` in `n` variables, positive on the closed orthant
away from zero, and `q = ∂_0 p |_{z_0 = 0}`.  Write `w = (0, 1, …, 1)`.  Under the normalization
`∂_0 p (w) = (n / (n - 1)) p (w)` the theorem `elim_data` compares the variance terms
`UU p = -∑ ∂_j² log p (1) - 1` and `UU q` through second-order data `W, W1, W3` of `p` at `w`.
In the notation of matrices (which are not used) with `S_i` the coefficient matrices at `w`,
`T_i = S_i - I / (n - 1)` and `H = X / tr X`, these are `W = ∑ tr T_i²`,
`W1 = -2 ∑ tr ((H - I / n) T_i²)` and `W3 = ∑ tr (S_i T_i²)`.
-/

namespace BapatGurvitsStability

open MvPolynomial

/-- `-∑ ∂_j² log p (1) - 1`. -/
noncomputable def UU {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ := ∑ j, gg p j (fun _ => 1) - 1

/-- The point `(0, 1, …, 1)`. -/
def ww (m : ℕ) : Fin (m + 2) → ℝ := Fin.cons 0 fun _ => 1

variable {m : ℕ} {p : MvPolynomial (Fin (m + 2)) ℝ}

/-- Mixed partials commute. Needed on the Mathlib version pinned by math0. -/
theorem pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ ℝ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  by_cases h : i = j
  · rw [h]
  ext t
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm t]
  simp [h, Ne.symm h, mul_right_comm]

theorem ww_nonneg (j : Fin (m + 2)) : 0 ≤ ww m j := by
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [ww]

@[simp] theorem ww_zero : ww m 0 = 0 := rfl

@[simp] theorem ww_succ (i : Fin (m + 1)) : ww m i.succ = 1 := rfl

theorem euler_w {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ} (hF : F.IsHomogeneous k) :
    ∑ i : Fin (m + 1), eval (ww m) (pderiv i.succ F) = k * eval (ww m) F := by
  have := congrArg (eval (ww m)) hF.sum_X_mul_pderiv
  rw [map_sum, Fin.sum_univ_succ] at this
  simpa using this

theorem euler_one {n k : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F.IsHomogeneous k) :
    ∑ i, eval (fun _ => 1) (pderiv i F) = k * eval (fun _ => 1) F := by
  have := congrArg (eval (fun _ : Fin n => (1 : ℝ))) hF.sum_X_mul_pderiv
  rw [map_sum] at this
  simpa using this

/-- The direction `a e_0 + b w + c e_i`. -/
def dir (a b c : ℝ) (i : Fin (m + 1)) : Fin (m + 2) → ℝ :=
  Fin.cons a fun j => b + if j = i then c else 0

theorem dv_dir {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ} (hF : F.IsHomogeneous k) (a b c : ℝ)
    (i : Fin (m + 1)) : dv (dir a b c i) (ww m) F =
      a * eval (ww m) (pderiv 0 F) + b * (k * eval (ww m) F) +
        c * eval (ww m) (pderiv i.succ F) := by
  unfold dv
  rw [Fin.sum_univ_succ, ← euler_w hF]
  simp [dir, add_mul, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]

theorem dv2_dir {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ} (hF : F.IsHomogeneous (k + 1))
    (a b c : ℝ) (i : Fin (m + 1)) : dv2 (dir a b c i) (ww m) F =
      a * dv (dir a b c i) (ww m) (pderiv 0 F) + b * (k * dv (dir a b c i) (ww m) F) +
        c * dv (dir a b c i) (ww m) (pderiv i.succ F) := by
  have h1 : ∀ j, dv (dir a b c i) (ww m) (pderiv j F) =
      a * eval (ww m) (pderiv j (pderiv 0 F)) + b * (k * eval (ww m) (pderiv j F)) +
        c * eval (ww m) (pderiv j (pderiv i.succ F)) := by
    intro j
    have h2 : (pderiv j F).IsHomogeneous k := by simpa using IsHomogeneous.pderiv (i := j) hF
    rw [dv_dir h2, pderiv_comm 0 j, pderiv_comm i.succ j]
  calc dv2 (dir a b c i) (ww m) F = ∑ j, (a * (dir a b c i j * eval (ww m) (pderiv j (pderiv 0 F))) +
        b * (k * (dir a b c i j * eval (ww m) (pderiv j F))) +
        c * (dir a b c i j * eval (ww m) (pderiv j (pderiv i.succ F)))) :=
        Finset.sum_congr rfl fun j _ => by rw [h1]; ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
        rfl

theorem pderiv_restr {n : ℕ} (i : Fin n) (F : MvPolynomial (Fin (n + 1)) ℝ) :
    pderiv i (TPos.restr F) = TPos.restr (pderiv i.succ F) := by
  classical
  unfold TPos.restr
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, pderiv_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
    congr 2
    rw [aeval_X]
    refine Fin.cases ?_ (fun l => ?_) k
    · rw [Fin.cons_zero, map_zero, pderiv_X_of_ne (Fin.succ_ne_zero i).symm, map_zero]
    · rw [Fin.cons_succ]
      by_cases hl : l = i
      · subst hl; simp
      · rw [pderiv_X_of_ne hl, pderiv_X_of_ne (by simpa using hl), map_zero]

/-- The second-order data of one elimination. -/
theorem elim_data (h : TPos (m + 2) p)
    (hlam : eval (ww m) (pderiv 0 p) = ((m : ℝ) + 2) / (m + 1) * eval (ww m) p) :
    ∃ W W1 W3 : ℝ,
      (∀ c : ℝ, 0 ≤ (1 - (((m : ℝ) + 1) / (m + 2)) ^ 2 *
          (eval (ww m) (pderiv 0 (pderiv 0 p)) / eval (ww m) p) - 1 / (m + 2)) -
            c * W1 + c ^ 2 * W3) ∧
      W3 ≤ W ∧ (m = 1 → W3 = W / 2) ∧ (m = 0 → W = 0 ∧ W3 = 0) ∧
      (1 - 2 / ((m : ℝ) + 2)) * W + W1 ≤ UU (TPos.restr (pderiv 0 p)) ∧
      UU p ≤ (((m : ℝ) + 1) / (m + 2)) ^ 2 * (W + (m + 2) / (m + 1) + W1 +
          3 * ((m + 2) / (m + 1)) *
            ((m + 2) / (m + 1) * (m + 2 - lg p 0 (fun _ => 1)) - (m + 2))) +
        gg p 0 (fun _ => 1) - 1 := by
  classical
  set Z := eval (ww m) p with hZdef
  have hZ : 0 < Z := h.pos _ ww_nonneg ⟨(0 : Fin (m + 1)).succ, by rw [ww_succ]; exact zero_lt_one⟩
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  -- normalized derivatives
  let A : Fin (m + 1) → ℝ := fun i => eval (ww m) (pderiv i.succ p) / Z
  let B : Fin (m + 1) → ℝ := fun i => eval (ww m) (pderiv i.succ (pderiv i.succ p)) / Z
  let C3 : Fin (m + 1) → ℝ := fun i =>
    eval (ww m) (pderiv i.succ (pderiv i.succ (pderiv i.succ p))) / Z
  let l1 : Fin (m + 1) → ℝ := fun i => eval (ww m) (pderiv i.succ (pderiv 0 p)) / Z
  let l2 : Fin (m + 1) → ℝ := fun i =>
    eval (ww m) (pderiv i.succ (pderiv i.succ (pderiv 0 p))) / Z
  set κ : ℝ := eval (ww m) (pderiv 0 (pderiv 0 p)) / Z with hκ
  let k1 : Fin (m + 1) → ℝ := fun i => eval (ww m) (pderiv i.succ (pderiv 0 (pderiv 0 p))) / Z
  have eA : ∀ i, eval (ww m) (pderiv i.succ p) = A i * Z := fun i => by simp only [A]; field_simp
  have eB : ∀ i, eval (ww m) (pderiv i.succ (pderiv i.succ p)) = B i * Z :=
    fun i => by simp only [B]; field_simp
  have eC : ∀ i, eval (ww m) (pderiv i.succ (pderiv i.succ (pderiv i.succ p))) = C3 i * Z :=
    fun i => by simp only [C3]; field_simp
  have e1 : ∀ i, eval (ww m) (pderiv i.succ (pderiv 0 p)) = l1 i * Z :=
    fun i => by simp only [l1]; field_simp
  have e2 : ∀ i, eval (ww m) (pderiv i.succ (pderiv i.succ (pderiv 0 p))) = l2 i * Z :=
    fun i => by simp only [l2]; field_simp
  have ek : eval (ww m) (pderiv 0 (pderiv 0 p)) = κ * Z := by rw [hκ]; field_simp
  have ek1 : ∀ i, eval (ww m) (pderiv i.succ (pderiv 0 (pderiv 0 p))) = k1 i * Z :=
    fun i => by simp only [k1]; field_simp
  -- homogeneity
  have hd1 : ∀ j, (pderiv j p).IsHomogeneous (m + 1) := fun j => by
    simpa using IsHomogeneous.pderiv (i := j) h.hom
  have hd2 : ∀ j k, (pderiv j (pderiv k p)).IsHomogeneous m := fun j k => by
    simpa using IsHomogeneous.pderiv (i := j) (hd1 k)
  -- Euler sums
  have sA : ∑ i, A i = m + 2 := by
    simp only [A]; rw [← Finset.sum_div, euler_w h.hom]; push_cast; field_simp; rfl
  have sl1 : ∑ i, l1 i = m + 2 := by
    simp only [l1]; rw [← Finset.sum_div, euler_w (hd1 0), hlam]; push_cast; field_simp
  have sk1 : ∑ i, k1 i = m * κ := by
    simp only [k1]; rw [← Finset.sum_div, euler_w (hd2 0 0), hκ]; field_simp
  -- derived quantities
  let G : Fin (m + 1) → ℝ := fun i => A i ^ 2 - B i
  let A' : Fin (m + 1) → ℝ := fun i =>
    ((m : ℝ) + 1) / (m + 2) * l1 i - (m + 1) / (m + 2) * A i
  let B' : Fin (m + 1) → ℝ := fun i => ((m : ℝ) + 1) / (m + 2) * l2 i - m / (m + 2) * B i
  let G' : Fin (m + 1) → ℝ := fun i => 2 * A i * A' i - B' i
  let T3 : Fin (m + 1) → ℝ := fun i => (C3 i + 2 * A i ^ 3 - 3 * A i * B i) / 2
  let w3 : Fin (m + 1) → ℝ := fun i =>
    T3 i - 2 / ((m : ℝ) + 1) * G i + A i / ((m : ℝ) + 1) ^ 2
  have sA' : ∑ i, A' i = 0 := by
    simp only [A', Finset.sum_sub_distrib, ← Finset.mul_sum, sA, sl1]; ring
  have hwi : ∀ i : Fin (m + 1), 0 < ww m i.succ := fun i => by simp
  have hggw : ∀ i : Fin (m + 1), lg p i.succ (ww m) = A i ∧ gg p i.succ (ww m) = G i :=
    fun i => ⟨rfl, rfl⟩
  refine ⟨∑ i, G i - (m + 2) / (m + 1), ∑ i, G' i, ∑ i, w3 i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- second derivative along modified lines
    intro c
    have hpt : ∀ i, 0 ≤ (((m : ℝ) + 1) / (m + 2)) ^ 2 * (k1 i - A i * κ) / 2 +
        ((m + 1) / (m + 2) ^ 2) * ((m + 1) * A i - m * l1 i) +
          c * (-G' i + 2 / ((m : ℝ) + 1) * A' i) + c ^ 2 * w3 i := by
      intro i
      set a : ℝ := ((m : ℝ) + 1) / (m + 2) with ha
      set b : ℝ := -(1 / ((m : ℝ) + 2)) - c / (m + 1) with hb
      have ha0 : 0 < a := by positivity
      obtain ⟨ε, hε, hε1⟩ : ∃ ε > 0, ε * (|b| + |c|) < 1 := by
        refine ⟨1 / (|b| + |c| + 1), by positivity, ?_⟩
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith
      have key := h.lg_second i.succ (ww m) (dir a b c i) ww_nonneg (hwi i) hε (by
        intro s hs
        have h1 : ∀ j : Fin (m + 1), 0 < ww m j.succ + s * dir a b c i j.succ := by
          intro j
          have h2 : |b + if j = i then c else 0| ≤ |b| + |c| := by
            refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
            split_ifs <;> simp
          have h3 : s * |b + if j = i then c else 0| < 1 :=
            lt_of_le_of_lt (mul_le_mul hs.2.le h2 (abs_nonneg _) hε.le) hε1
          have h4 : -(s * |b + if j = i then c else 0|) ≤ s * (b + if j = i then c else 0) := by
            rw [← mul_neg]
            exact mul_le_mul_of_nonneg_left (neg_abs_le _) hs.1.le
          simp only [ww_succ, dir, Fin.cons_succ]
          linarith
        refine ⟨fun j => ?_, h1 i⟩
        refine Fin.cases ?_ (fun k => (h1 k).le) j
        simp only [ww_zero, dir, Fin.cons_zero, zero_add]
        exact mul_nonneg hs.1.le ha0.le)
      rw [dv2_dir (k := m + 1) h.hom, dv2_dir (k := m) (hd1 i.succ), dv_dir h.hom,
        dv_dir (hd1 0), dv_dir (hd1 i.succ), dv_dir (hd2 0 i.succ), dv_dir (hd2 i.succ i.succ)]
        at key
      rw [pderiv_comm 0 i.succ p, pderiv_comm 0 i.succ (pderiv i.succ p),
        pderiv_comm 0 i.succ p, pderiv_comm 0 i.succ (pderiv 0 p)] at key
      rw [← hZdef, hlam, eA, eB, eC, e1, e2, ek, ek1] at key
      refine (mul_nonneg_iff_of_pos_left (show 0 < 2 * Z ^ 3 by positivity)).1 ?_
      refine key.trans_eq ?_
      simp only [w3, T3, G', A', B', G, ha, hb]
      push_cast
      field_simp
      ring
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hpt i
    refine hsum.trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul, sA, sl1, sk1, sA']
    field_simp
    ring
  · -- `W3 ≤ W`
    have hpt : ∀ i, w3 i ≤ G i - 2 / ((m : ℝ) + 1) * A i + (m + 2) / ((m : ℝ) + 1) ^ 2 := by
      intro i
      have hθ : ∀ r, 1 ≤ h.rts i.succ (ww m) r := fun r => by
        simpa using h.le_rts i.succ (ww m) ww_nonneg r
      obtain ⟨h1, h2, h3⟩ := h.derivs i.succ (ww m) fun r => (zero_lt_one.trans_le (hθ r)).ne'
      set μ : Fin (m + 2) → ℝ := fun r => (h.rts i.succ (ww m) r)⁻¹
      have hμ : ∀ r, 0 ≤ μ r ∧ μ r ≤ 1 := fun r =>
        ⟨inv_nonneg.2 (zero_le_one.trans (hθ r)), inv_le_one_of_one_le₀ (hθ r)⟩
      have f1 : A i = ∑ r, μ r :=
        (congrArg (· / Z) h1).trans (mul_div_cancel_left₀ _ hZ.ne')
      have f2 : B i = (∑ r, μ r) ^ 2 - ∑ r, μ r ^ 2 :=
        (congrArg (· / Z) h2).trans (mul_div_cancel_left₀ _ hZ.ne')
      have f3 : C3 i = (∑ r, μ r) ^ 3 - 3 * (∑ r, μ r) * (∑ r, μ r ^ 2) + 2 * ∑ r, μ r ^ 3 :=
        (congrArg (· / Z) h3).trans (mul_div_cancel_left₀ _ hZ.ne')
      have g1 : w3 i = ∑ r, μ r * (μ r - 1 / ((m : ℝ) + 1)) ^ 2 := by
        have : ∀ r, μ r * (μ r - 1 / ((m : ℝ) + 1)) ^ 2 =
            μ r ^ 3 - 2 / ((m : ℝ) + 1) * μ r ^ 2 + μ r / ((m : ℝ) + 1) ^ 2 := fun r => by
          field_simp; ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        simp only [w3, T3, G, f1, f2, f3]
        ring
      have g2 : G i - 2 / ((m : ℝ) + 1) * A i + (m + 2) / ((m : ℝ) + 1) ^ 2 =
          ∑ r, (μ r - 1 / ((m : ℝ) + 1)) ^ 2 := by
        have : ∀ r, (μ r - 1 / ((m : ℝ) + 1)) ^ 2 =
            μ r ^ 2 - 2 / ((m : ℝ) + 1) * μ r + 1 / ((m : ℝ) + 1) ^ 2 := fun r => by
          field_simp; ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [G, f1, f2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [g1, g2]
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_of_le_one_left (sq_nonneg _) (hμ r).2
    refine (Finset.sum_le_sum fun i _ => hpt i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sA]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · -- three variables
    rintro rfl
    have E1 := (Fin.sum_univ_two _).symm.trans (euler_w h.hom)
    have E2 := (Fin.sum_univ_two _).symm.trans (euler_w (hd1 (Fin.succ 0)))
    have E3 := (Fin.sum_univ_two _).symm.trans (euler_w (hd1 (Fin.succ 1)))
    have E4 := (Fin.sum_univ_two _).symm.trans (euler_w (hd2 (Fin.succ 0) (Fin.succ 0)))
    have E5 := (Fin.sum_univ_two _).symm.trans (euler_w (hd2 (Fin.succ 1) (Fin.succ 1)))
    have E6 := (Fin.sum_univ_two _).symm.trans (euler_w (hd2 (Fin.succ 1) (Fin.succ 0)))
    beta_reduce at E1 E2 E3 E4 E5 E6
    rw [pderiv_comm (Fin.succ 0) (Fin.succ 1) p] at E3
    rw [pderiv_comm (Fin.succ 0) (Fin.succ 1) (pderiv (Fin.succ 0) p)] at E6
    rw [pderiv_comm (Fin.succ 0) (Fin.succ 1) (pderiv (Fin.succ 1) p),
      pderiv_comm (Fin.succ 0) (Fin.succ 1) p] at E5
    rw [← hZdef, eA, eA] at E1
    rw [eA, eB] at E2
    rw [eA, eB] at E3
    rw [eB, eC] at E4
    rw [eB, eC] at E5
    set x12 := eval (ww 1) (pderiv (Fin.succ 1) (pderiv (Fin.succ 0) p))
    set x112 := eval (ww 1) (pderiv (Fin.succ 1) (pderiv (Fin.succ 0) (pderiv (Fin.succ 0) p)))
    set x122 := eval (ww 1) (pderiv (Fin.succ 1) (pderiv (Fin.succ 1) (pderiv (Fin.succ 0) p)))
    push_cast at E1 E2 E3 E4 E5 E6
    have F1 : A 1 = 3 - A 0 := by
      have : (A 0 + A 1 - 3) * Z = 0 := by linear_combination E1
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hZ.ne'
    have F2 : B 1 = 6 - 4 * A 0 + B 0 := by
      have : (B 1 - (6 - 4 * A 0 + B 0)) * Z = 0 := by
        rw [F1] at E3; linear_combination E3 - E2
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hZ.ne'
    have F3 : C3 1 = B 1 - 2 * A 0 + 2 * B 0 - C3 0 := by
      have : (C3 1 - (B 1 - 2 * A 0 + 2 * B 0 - C3 0)) * Z = 0 := by
        linear_combination E5 - E6 + E4 - E2
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hZ.ne'
    have s2 : ∀ f : Fin (1 + 1) → ℝ, ∑ i, f i = f 0 + f 1 := fun f => Fin.sum_univ_two f
    rw [s2, s2]
    simp only [w3, T3, G]
    rw [F3, F2, F1]
    push_cast
    ring
  · -- two variables
    rintro rfl
    have E1 := (Fin.sum_univ_one _).symm.trans (euler_w h.hom)
    have E2 := (Fin.sum_univ_one _).symm.trans (euler_w (hd1 (Fin.succ 0)))
    have E4 := (Fin.sum_univ_one _).symm.trans (euler_w (hd2 (Fin.succ 0) (Fin.succ 0)))
    beta_reduce at E1 E2 E4
    rw [← hZdef, eA] at E1
    rw [eA, eB] at E2
    rw [eB, eC] at E4
    push_cast at E1 E2 E4
    have F1 : A 0 = 2 := by
      have : (A 0 - 2) * Z = 0 := by linear_combination E1
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hZ.ne'
    have F2 : B 0 = 2 := by
      have : (B 0 - 2) * Z = 0 := by rw [F1] at E2; linear_combination E2
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hZ.ne'
    have F3 : C3 0 = 0 := by
      have : C3 0 * Z = 0 := by linear_combination E4
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h0
      · exact absurd h0 hZ.ne'
    have s1 : ∀ f : Fin (0 + 1) → ℝ, ∑ i, f i = f 0 := fun f => Fin.sum_univ_one f
    rw [s1, s1]
    simp only [w3, T3, G]
    rw [F3, F2, F1]
    norm_num
  · -- the eliminated polynomial
    have hq : ∀ F : MvPolynomial (Fin (m + 2)) ℝ,
        eval (fun _ => 1) (TPos.restr F) = eval (ww m) F := fun F => TPos.eval_restr F _
    let x : Fin (m + 1) → ℝ := fun i => ((m : ℝ) + 1) / (m + 2) * l1 i - A i
    have hpt : ∀ i, gg (TPos.restr (pderiv 0 p)) i (fun _ => 1) =
        (1 - 2 / ((m : ℝ) + 2)) * G i + G' i + x i ^ 2 := by
      intro i
      unfold gg lg
      rw [pderiv_restr, pderiv_restr, hq, hq, hq, e1, e2, hlam]
      simp only [G, G', A', B', x]
      field_simp
      ring
    have hx : ∑ i, x i = -1 := by
      simp only [x, Finset.sum_sub_distrib, ← Finset.mul_sum, sA, sl1]
      field_simp; ring
    have hcs : 1 ≤ ((m : ℝ) + 1) * ∑ i, x i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
      rw [hx] at this
      simpa using this
    have hcs' : 1 / ((m : ℝ) + 1) ≤ ∑ i, x i ^ 2 := by
      rw [div_le_iff₀ hr]; linarith
    unfold UU
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (1 - 2 / ((m : ℝ) + 2)) * ((m + 2) / (m + 1)) + 1 / (m + 1) = 1 := by
      field_simp; ring
    nlinarith
  · -- the original polynomial
    have hM : (0 : ℝ) < ((m : ℝ) + 2) / (m + 1) := by positivity
    have hsc : ∀ {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ}, F.IsHomogeneous k →
        eval (fun _ => (((m : ℝ) + 2) / (m + 1))⁻¹) F =
          ((((m : ℝ) + 2) / (m + 1))⁻¹) ^ k * eval (fun _ => 1) F := by
      intro k F hF
      have := eval_smul_of_homogeneous hF (((m : ℝ) + 2) / (m + 1))⁻¹ (fun _ => 1)
      simpa using this
    have hp1 : 0 < eval (fun _ : Fin (m + 2) => (1 : ℝ)) p :=
      h.pos _ (fun _ => zero_le_one) ⟨0, zero_lt_one⟩
    have hlg : ∀ j, lg p j (fun _ => (((m : ℝ) + 2) / (m + 1))⁻¹) =
        ((m : ℝ) + 2) / (m + 1) * lg p j (fun _ => 1) := by
      intro j
      unfold lg
      rw [hsc h.hom, hsc (hd1 j), pow_succ _ (m + 1)]
      field_simp
    have hgg : ∀ j, gg p j (fun _ => (((m : ℝ) + 2) / (m + 1))⁻¹) =
        (((m : ℝ) + 2) / (m + 1)) ^ 2 * gg p j (fun _ => 1) := by
      intro j
      unfold gg
      rw [hlg, hsc h.hom, hsc (hd2 j j), pow_succ _ (m + 1), pow_succ _ m]
      field_simp
    have hpt : ∀ i : Fin (m + 1),
        3 * (((m : ℝ) + 2) / (m + 1)) * A i - G i +
          (3 * (((m : ℝ) + 2) / (m + 1)) * A' i - G' i) ≤
        3 * (((m : ℝ) + 2) / (m + 1)) * (((m : ℝ) + 2) / (m + 1) * lg p i.succ (fun _ => 1)) -
          (((m : ℝ) + 2) / (m + 1)) ^ 2 * gg p i.succ (fun _ => 1) := by
      intro i
      have hv : (fun j => ww m j +
          dir (((m : ℝ) + 1) / (m + 2)) (-(1 / ((m : ℝ) + 2))) 0 i j) =
          fun _ => (((m : ℝ) + 2) / (m + 1))⁻¹ := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [dir]
        · simp only [ww_succ, dir, Fin.cons_succ, ite_self, add_zero]
          field_simp; ring
      have hinv : (((m : ℝ) + 2) / (m + 1))⁻¹ ≤ 1 := by
        rw [inv_div, div_le_one hn]; linarith
      have key := h.gg_tangent i.succ (ww m)
        (dir (((m : ℝ) + 1) / (m + 2)) (-(1 / ((m : ℝ) + 2))) 0 i) ww_nonneg
        (fun j => by rw [congrFun hv j]; positivity) hM (by simpa using hinv)
        (by rw [congrFun hv i.succ])
      rw [hv, hlg, hgg, (hggw i).1, (hggw i).2, dv_dir h.hom, dv_dir (hd1 i.succ),
        dv_dir (hd2 i.succ i.succ), pderiv_comm 0 i.succ p,
        pderiv_comm 0 i.succ (pderiv i.succ p), pderiv_comm 0 i.succ p, ← hZdef, hlam, eA, eB,
        e1, e2] at key
      refine le_trans (le_of_eq ?_) key
      simp only [G', A', B']
      push_cast
      field_simp
      ring
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sA, sA'] at hsum
    have hlgs : ∑ i : Fin (m + 1), lg p i.succ (fun _ => 1) = m + 2 - lg p 0 (fun _ => 1) := by
      have := euler_one h.hom
      rw [Fin.sum_univ_succ] at this
      unfold lg
      rw [← Finset.sum_div]
      field_simp
      push_cast at this
      linarith
    rw [hlgs] at hsum
    have hU : UU p = ∑ i : Fin (m + 1), gg p i.succ (fun _ => 1) + gg p 0 (fun _ => 1) - 1 := by
      unfold UU; rw [Fin.sum_univ_succ]; ring
    rw [hU]
    set S1 := ∑ i : Fin (m + 1), gg p i.succ (fun _ => 1)
    set a := ((m : ℝ) + 1) / (m + 2) with ha
    have haM : ((m : ℝ) + 2) / (m + 1) = a⁻¹ := by rw [ha, inv_div]
    have ha0 : 0 < a := by positivity
    rw [haM] at hsum ⊢
    have h1 : S1 = a ^ 2 * (a⁻¹ ^ 2 * S1) := by field_simp
    have h2 : a ^ 2 * (a⁻¹ ^ 2 * S1) ≤ a ^ 2 * (∑ i, G i - a⁻¹ + a⁻¹ + ∑ i, G' i +
        3 * a⁻¹ * (a⁻¹ * (m + 2 - lg p 0 (fun _ => 1)) - (m + 2))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    linarith

end BapatGurvitsStability

/- BapatGurvitsStability/Step.lean -/

/-!
# Bapat–Gurvits stability: the elimination inequality

With the revised budgets given below, the
main theorem `step` says that under the normalization of `elim_data` the logarithmic gain of one
elimination, plus `cc (n - 1)` times the variance term of the eliminated form, is at least `cc n`
times the variance term of the original form.
-/

namespace BapatGurvitsStability

open MvPolynomial

/-- Revised elimination budget. The small degrees matter for the limiting budget. -/
noncomputable def cc : ℕ → ℝ
  | 0 | 1 => 0
  | 2 => 1 / 8
  | 3 => 537 / 10000
  | 4 => 419 / 10000
  | 5 => 374 / 10000
  | k + 6 => (20 * (k : ℝ) + 118) / (38 * (20 * k + 89))

theorem cc_one : cc 1 = 0 := rfl
theorem cc_two : cc 2 = 1 / 8 := rfl

theorem cc_ge {n : ℕ} (hn : 2 ≤ n) : 1 / 38 ≤ cc n := by
  obtain h | h := lt_or_ge n 6
  · interval_cases n <;> norm_num [cc]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [cc, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem log_upper_nonneg {z : ℝ} (hz : 0 ≤ z) : 3 * z ^ 2 / (6 + 4 * z) ≤ z - Real.log (1 + z) := by
  let g : ℝ → ℝ := fun z => z - Real.log (1 + z) - 3 * z ^ 2 / (6 + 4 * z)
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (1 - 1 / (1 + x) -
      (3 * (2 * x) * (6 + 4 * x) - 3 * x ^ 2 * 4) / (6 + 4 * x) ^ 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun z : ℝ => 6 + 4 * z) 4 x := by
      simpa using ((hasDerivAt_id x).const_mul 4).const_add 6
    have h3 : HasDerivAt (fun z : ℝ => 3 * z ^ 2) (3 * (2 * x)) x := by
      simpa using ((hasDerivAt_id x).fun_pow 2).const_mul 3
    exact ((hasDerivAt_id x).fun_sub (h1.log (by positivity))).fun_sub
      (h3.fun_div h2 (by positivity))
  have hm : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ici] at hx
      exact (hd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      rw [(hd x hx'.le).deriv]
      have : 1 - 1 / (1 + x) - (3 * (2 * x) * (6 + 4 * x) - 3 * x ^ 2 * 4) / (6 + 4 * x) ^ 2 =
          4 * x ^ 3 / ((1 + x) * (6 + 4 * x) ^ 2) := by field_simp; ring
      rw [this]; positivity
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz) hz
  simp only [g] at this
  norm_num at this
  linarith

theorem log_upper_nonpos {z : ℝ} (hz : z ≤ 0) (hz1 : -1 < z) :
    z ^ 2 / 2 ≤ z - Real.log (1 + z) := by
  let g : ℝ → ℝ := fun z => z - Real.log (1 + z) - z ^ 2 / 2
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt g (1 - 1 / (1 + x) - 2 * x / 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 x := (hasDerivAt_id x).const_add 1
    have h3 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) (2 * x / 2) x := by
      simpa using ((hasDerivAt_id x).fun_pow 2).div_const 2
    exact ((hasDerivAt_id x).fun_sub (h1.log (by linarith))).fun_sub h3
  have hm : AntitoneOn g (Set.Ioc (-1) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ioc] at hx
      exact (hd x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hx
      rw [(hd x hx.1).deriv]
      have h1 : 0 < 1 + x := by linarith [hx.1]
      have : 1 - 1 / (1 + x) - 2 * x / 2 = -(x ^ 2 / (1 + x)) := by field_simp; ring
      rw [this]
      exact neg_nonpos.2 (by positivity)
  have := hm ⟨hz1, hz⟩ ⟨by norm_num, le_rfl⟩ hz
  simp only [g] at this
  norm_num at this
  linarith

/-- The pointwise scalar inequality, reduced to two polynomial inequalities. -/
theorem pointwise {P K L z : ℝ} (hz1 : -1 < z)
    (h1 : 0 ≤ z → (P * (1 + z) ^ 2 + K * (1 + z) + L) * (6 + 4 * z) ≤ 3 * (1 + z) ^ 2)
    (h2 : z ≤ 0 → 2 * (P * (1 + z) ^ 2 + K * (1 + z) + L) ≤ (1 + z) ^ 2) :
    P * z ^ 2 + K * (z ^ 2 / (1 + z)) + L * (z ^ 2 / (1 + z) ^ 2) ≤ z - Real.log (1 + z) := by
  have hz : 0 < 1 + z := by linarith
  have e : P * z ^ 2 + K * (z ^ 2 / (1 + z)) + L * (z ^ 2 / (1 + z) ^ 2) =
      z ^ 2 * ((P * (1 + z) ^ 2 + K * (1 + z) + L) / (1 + z) ^ 2) := by field_simp
  rw [e]
  rcases le_total 0 z with h | h
  · refine le_trans ?_ (log_upper_nonneg h)
    have h6 : 0 < 6 + 4 * z := by linarith
    have : (P * (1 + z) ^ 2 + K * (1 + z) + L) / (1 + z) ^ 2 ≤ 3 / (6 + 4 * z) := by
      rw [div_le_div_iff₀ (by positivity) h6]; exact h1 h
    calc _ ≤ z ^ 2 * (3 / (6 + 4 * z)) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring
  · refine le_trans ?_ (log_upper_nonpos h hz1)
    have : (P * (1 + z) ^ 2 + K * (1 + z) + L) / (1 + z) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [h2 h]
    calc _ ≤ z ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring

/-- The quadratic elimination of `W, W1`. -/
theorem quad_elim {V W W1 W3 B D γ : ℝ} (hq : ∀ c : ℝ, 0 ≤ V - c * W1 + c ^ 2 * W3)
    (hB : 0 < B) (hD : 0 < D) (hγ : 0 < γ) (h3 : W3 ≤ γ * W) :
    -(B ^ 2 * γ / D * V) ≤ D * W + B * W1 := by
  have h := hq (-(D / (B * γ)))
  have e : D * W + B * W1 + B ^ 2 * γ / D * V =
      B ^ 2 * γ / D * (V - (-(D / (B * γ))) * W1 + (-(D / (B * γ))) ^ 2 * W3) +
        D / γ * (γ * W - W3) := by
    field_simp; ring
  have h1 : 0 ≤ B ^ 2 * γ / D * (V - (-(D / (B * γ))) * W1 + (-(D / (B * γ))) ^ 2 * W3) :=
    mul_nonneg (by positivity) h
  have h2 : 0 ≤ D / γ * (γ * W - W3) := mul_nonneg (by positivity) (sub_nonneg.2 h3)
  linarith

set_option maxHeartbeats 1500000 in
/-- Elimination at n = k+7. B and D are the two differences of budgets
normalized by the current budget. All inequalities hold for real k ≥ 0. -/
theorem const_bounds {k : ℝ} (hk : 0 ≤ k) :
    let c := (20 * k + 138) / (38 * (20 * k + 109))
    let c' := (20 * k + 118) / (38 * (20 * k + 89))
    ∃ A2 B D : ℝ, A2 = ((k + 5 + 1) / (k + 5 + 2)) ^ 2 ∧
    0 < B ∧ 0 < D ∧
    c' = c * (B + A2) ∧
    c' * (1 - 2 / (k + 5 + 2)) = c * (D + A2) ∧
    c * (B ^ 2 * 1 / D) ≤ 1 / 4 ∧
    c * (A2 * ((3 * (k + 5) + 4) / (k + 5 + 1))) ≤ 3 / 38 ∧
    c * A2 ≤ 1 / 38 := by
  let den := (20 * k + 89) * (20 * k + 138) * (k + 7)^2
  let b := 800*k^3 + 14860*k^2 + 91704*k + 188086
  let d := 180*k^2 + 2420*k + 8018
  refine ⟨((k + 5 + 1) / (k + 5 + 2)) ^ 2, b / den, d / den, rfl,
    by unfold b den; positivity, by unfold d den; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [b, den]; field_simp; ring
  · dsimp [d, den]; field_simp; ring
  · dsimp [b, d, den]
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  · field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  · field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

theorem poly_bounds {z : ℝ} (hz1 : -(1 / 6) ≤ z) (hz2 : z ≤ 1) :
    (0 ≤ z → (1 / 4 * (1 + z) ^ 2 + 3 / 38 * (1 + z) + 1 / 38) * (6 + 4 * z) ≤
      3 * (1 + z) ^ 2) ∧
    (z ≤ 0 → 2 * (1 / 4 * (1 + z) ^ 2 + 3 / 38 * (1 + z) + 1 / 38) ≤
      (1 + z) ^ 2) := by
  refine ⟨fun hz => ?_, fun hz => by nlinarith⟩
  nlinarith [mul_nonneg hz (sub_nonneg.2 hz2), mul_nonneg hz (mul_nonneg hz (sub_nonneg.2 hz2))]

variable {m : ℕ} {p : MvPolynomial (Fin (m + 2)) ℝ}

/-- The scalar data of one elimination: numbers `ζ_j ∈ [-1/n, 1 - 1/n]` that carry the logarithmic
gain and the parts of `UU p` coming from the eliminated variable. -/
theorem step_data (h : TPos (m + 2) p)
    (hlam : eval (ww m) (pderiv 0 p) = ((m : ℝ) + 2) / (m + 1) * eval (ww m) p) :
    ∃ ζ : Fin (m + 2) → ℝ, (∀ j, -(1 / ((m : ℝ) + 2)) ≤ ζ j ∧ ζ j ≤ 1 - 1 / ((m : ℝ) + 2)) ∧
      ∑ j, (ζ j - Real.log (1 + ζ j)) =
        Real.log (eval (fun _ => 1) (TPos.restr (pderiv 0 p))) - Real.log (eval (fun _ => 1) p) -
          ((m : ℝ) + 1) * Real.log ((m + 1) / (m + 2)) ∧
      ∃ W W1 W3 : ℝ, (∀ c : ℝ, 0 ≤ ∑ j, ζ j ^ 2 - c * W1 + c ^ 2 * W3) ∧
        W3 ≤ W ∧ (m = 1 → W3 = W / 2) ∧ (m = 0 → W = 0 ∧ W3 = 0) ∧
        (1 - 2 / ((m : ℝ) + 2)) * W + W1 ≤ UU (TPos.restr (pderiv 0 p)) ∧
        UU p ≤ (((m : ℝ) + 1) / (m + 2)) ^ 2 * (W + W1 +
          (3 * m + 4) / (m + 1) * ∑ j, ζ j ^ 2 / (1 + ζ j) + ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2) := by
  classical
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hZ : 0 < eval (ww m) p :=
    h.pos _ ww_nonneg ⟨(0 : Fin (m + 1)).succ, by rw [ww_succ]; exact zero_lt_one⟩
  set Z := eval (ww m) p with hZdef
  set ϑ := h.rts 0 (ww m) with hϑ
  have hzero := h.eval_eq 0 (ww m) 0
  simp only [zero_mul, add_zero, zero_add] at hzero
  have hϑpos : ∀ r, 0 < ϑ r := by
    intro r
    refine lt_of_le_of_ne (h.le_rts 0 (ww m) ww_nonneg r) fun h0 => hZ.ne' ?_
    rw [hZdef]
    change eval (fun j => ww m j) p = 0
    rw [hzero, Finset.prod_eq_zero (Finset.mem_univ r) h0.symm, mul_zero]
  obtain ⟨d1, d2, -⟩ := h.derivs 0 (ww m) fun r => (hϑpos r).ne'
  rw [← hZdef, ← hϑ] at d1 d2
  have hsum : ∑ r, (ϑ r)⁻¹ = ((m : ℝ) + 2) / (m + 1) := by
    rw [hlam, mul_comm] at d1
    exact (mul_left_cancel₀ hZ.ne' d1).symm
  set a : ℝ := ((m : ℝ) + 1) / (m + 2) with ha
  have ha0 : 0 < a := by positivity
  have hainv : ((m : ℝ) + 2) / (m + 1) = a⁻¹ := by rw [ha, inv_div]
  have ha1 : 1 - 1 / ((m : ℝ) + 2) = a := by rw [ha]; field_simp; ring
  rw [hainv] at hsum
  let ζ : Fin (m + 2) → ℝ := fun j => a * (ϑ j)⁻¹ - (1 - a)
  have h1ζ : ∀ j, 1 + ζ j = a * (1 + (ϑ j)⁻¹) := fun j => by simp only [ζ]; ring
  have hinv : ∀ j, 0 < (ϑ j)⁻¹ := fun j => inv_pos.2 (hϑpos j)
  have h1pos : ∀ j, 0 < 1 + ζ j := fun j => by
    rw [h1ζ]; exact mul_pos ha0 (by linarith [hinv j])
  have hcard : ((Fintype.card (Fin (m + 2)) : ℕ) : ℝ) = (m : ℝ) + 2 := by simp
  have hna : ((m : ℝ) + 2) * (1 - a) = 1 := by rw [ha]; field_simp; ring
  have hsζ : ∑ j, ζ j = 0 := by
    simp only [ζ]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard, hna, mul_inv_cancel₀ ha0.ne', sub_self]
  -- values at the all-ones point
  have hone : (fun j => ww m j + 1 * (Pi.single 0 1 : Fin (m + 2) → ℝ) j) = fun _ => 1 := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp
  have hp1 : eval (fun _ => 1) p = Z * ∏ j, (1 + (ϑ j)⁻¹) := by
    have h1 := h.eval_eq 0 (ww m) 1
    rw [hone] at h1
    have h2 : Z = eval (Pi.single 0 1) p * ∏ r, ϑ r := hzero
    rw [h1, h2, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun r _ => by have := (hϑpos r).ne'; field_simp; ring
  -- logarithmic derivatives at the all-ones point
  have hones : ∀ j : Fin (m + 2), (0 : ℝ) ≤ (fun _ => 1 : Fin (m + 2) → ℝ) j :=
    fun _ => zero_le_one
  have hprods : ∀ t : ℝ, ∏ r, (t + h.rts 0 (fun _ => 1) r) = ∏ r, (t + (1 + ϑ r)) := by
    intro t
    have h1 := h.eval_eq 0 (fun _ => 1) t
    have h2 := h.eval_eq 0 (ww m) (t + 1)
    have h3 : (fun j => ww m j + (t + 1) * (Pi.single 0 1 : Fin (m + 2) → ℝ) j) =
        fun j => (fun _ => 1 : Fin (m + 2) → ℝ) j + t * (Pi.single 0 1 : Fin (m + 2) → ℝ) j := by
      funext j
      have := congrFun hone j
      simp only [one_mul] at this ⊢
      linear_combination this
    rw [h3, h1] at h2
    have := mul_left_cancel₀ (h.lead_pos 0).ne' h2
    rw [this]
    exact Finset.prod_congr rfl fun r _ => by ring
  have hpoly : ∏ r, (Polynomial.X + Polynomial.C (h.rts 0 (fun _ => 1) r)) =
      ∏ r, (Polynomial.X + Polynomial.C (1 + ϑ r)) := by
    refine Polynomial.funext fun t => ?_
    simpa [Polynomial.eval_prod] using hprods t
  have hpos1 : ∀ r, 0 < h.rts 0 (fun _ => 1) r :=
    h.rts_pos 0 _ hones zero_lt_one
  obtain ⟨q1, q2, -⟩ := derivs_prod Finset.univ (h.rts 0 (fun _ => 1)) fun r _ => (hpos1 r).ne'
  obtain ⟨q1', q2', -⟩ := derivs_prod Finset.univ (fun r => 1 + ϑ r)
    fun r _ => by have := hϑpos r; positivity
  have hP0 : (∏ r, (Polynomial.X + Polynomial.C (1 + ϑ r))).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun r _ => ?_
    have := hϑpos r
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; positivity
  rw [hpoly] at q1 q2
  have s1 := mul_left_cancel₀ hP0 (q1.symm.trans q1')
  have s2 := mul_left_cancel₀ hP0 (q2.symm.trans q2')
  rw [s1] at s2
  have s2 := sub_right_injective s2
  obtain ⟨l1, l2⟩ := h.lg_eq 0 (fun _ => 1) hones zero_lt_one
  rw [s1] at l1
  rw [s2] at l2
  let u : Fin (m + 2) → ℝ := fun j => (1 + ζ j)⁻¹
  have hu : ∀ j, (1 + ϑ j)⁻¹ = 1 - a * u j := by
    intro j
    simp only [u]
    rw [h1ζ]
    have := hϑpos j
    field_simp; ring
  have e1 : lg p 0 (fun _ => 1) = (m + 2) - a * ∑ j, u j := by
    rw [l1]; simp_rw [hu]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard, mul_one]
  have e2 : gg p 0 (fun _ => 1) = (m + 2) - 2 * a * ∑ j, u j + a ^ 2 * ∑ j, u j ^ 2 := by
    rw [l2]; simp_rw [hu]
    have : ∀ j, (1 - a * u j) ^ 2 = 1 - 2 * a * u j + a ^ 2 * u j ^ 2 := fun j => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
  have e3 : ∑ j, ζ j ^ 2 / (1 + ζ j) = ∑ j, u j - (m + 2) := by
    have : ∀ j, ζ j ^ 2 / (1 + ζ j) = ζ j - 1 + u j := fun j => by
      have := (h1pos j).ne'
      simp only [u]; field_simp; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsζ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
    ring
  have e4 : ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2 = (m + 2) - 2 * ∑ j, u j + ∑ j, u j ^ 2 := by
    have : ∀ j, ζ j ^ 2 / (1 + ζ j) ^ 2 = 1 - 2 * u j + u j ^ 2 := fun j => by
      have := (h1pos j).ne'
      simp only [u]; field_simp; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
  have e5 : ∑ j, ζ j ^ 2 = 1 - a ^ 2 * (eval (ww m) (pderiv 0 (pderiv 0 p)) / Z) -
      1 / (m + 2) := by
    have : ∀ j, ζ j ^ 2 = a ^ 2 * (ϑ j)⁻¹ ^ 2 - 2 * a * (1 - a) * (ϑ j)⁻¹ + (1 - a) ^ 2 :=
      fun j => by simp only [ζ]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hsum, d2, hsum,
      mul_div_cancel_left₀ _ hZ.ne']
    have h5 : 1 / ((m : ℝ) + 2) = 1 - a := by linarith
    have h6 : ((m : ℝ) + 2) * (1 - a) ^ 2 = 1 - a := by
      rw [sq, ← mul_assoc, hna, one_mul]
    rw [h5, h6]
    field_simp
    ring
  refine ⟨ζ, fun j => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := mul_pos ha0 (hinv j)
    simp only [ζ]; linarith
  · have h1 : (ϑ j)⁻¹ ≤ a⁻¹ := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun r => (ϑ r)⁻¹) (fun r _ => (hinv r).le)
        (Finset.mem_univ j)
    have h2 := mul_le_mul_of_nonneg_left h1 ha0.le
    rw [mul_inv_cancel₀ ha0.ne'] at h2
    simp only [ζ]; linarith
  · have hq1 : eval (fun _ => 1) (TPos.restr (pderiv 0 p)) = a⁻¹ * Z := by
      rw [TPos.eval_restr, ← hainv, ← hlam]; rfl
    have hsumlog : ∑ j, Real.log (1 + ζ j) =
        (m + 2) * Real.log a + ∑ j, Real.log (1 + (ϑ j)⁻¹) := by
      have : ∀ j, Real.log (1 + ζ j) = Real.log a + Real.log (1 + (ϑ j)⁻¹) := fun j => by
        rw [h1ζ, Real.log_mul ha0.ne' (by linarith [hinv j])]
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [Finset.sum_sub_distrib, hsζ, hsumlog, hq1, hp1, Real.log_mul (inv_ne_zero ha0.ne') hZ.ne',
      Real.log_inv, Real.log_mul hZ.ne' (Finset.prod_ne_zero_iff.2 fun j _ => by
        linarith [hinv j]), Real.log_prod fun j _ => by linarith [hinv j]]
    ring
  · obtain ⟨W, W1, W3, f1, f2, f3, f4, f5, f6⟩ := elim_data h hlam
    refine ⟨W, W1, W3, fun c => ?_, f2, f3, f4, f5, f6.trans_eq ?_⟩
    · rw [e5]; exact f1 c
    · rw [← ha, hainv, e1, e2, e3, e4]
      set S := ∑ j, u j
      set S2 := ∑ j, u j ^ 2
      rw [ha]
      field_simp
      ring

set_option maxHeartbeats 1200000 in
/-- One elimination under the normalization `∂_0 p (w) = (n / (n - 1)) p (w)`. -/
theorem step (h : TPos (m + 2) p)
    (hlam : eval (ww m) (pderiv 0 p) = ((m : ℝ) + 2) / (m + 1) * eval (ww m) p) :
    cc (m + 2) * UU p ≤
      Real.log (eval (fun _ => 1) (TPos.restr (pderiv 0 p))) - Real.log (eval (fun _ => 1) p) -
        ((m : ℝ) + 1) * Real.log ((m + 1) / (m + 2)) +
          cc (m + 1) * UU (TPos.restr (pderiv 0 p)) := by
  obtain ⟨ζ, hζ, hlog, W, W1, W3, f1, f2, f3, f4, f5, f6⟩ := step_data h hlam
  rw [← hlog]
  set Uq := UU (TPos.restr (pderiv 0 p))
  set V := ∑ j, ζ j ^ 2 with hV
  have main : ∀ P K L : ℝ,
      (∀ z : ℝ, -(1 / ((m : ℝ) + 2)) ≤ z → z ≤ 1 - 1 / ((m : ℝ) + 2) →
        (0 ≤ z → (P * (1 + z) ^ 2 + K * (1 + z) + L) * (6 + 4 * z) ≤ 3 * (1 + z) ^ 2) ∧
        (z ≤ 0 → 2 * (P * (1 + z) ^ 2 + K * (1 + z) + L) ≤ (1 + z) ^ 2)) →
      P * V + K * ∑ j, ζ j ^ 2 / (1 + ζ j) + L * ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2 ≤
        ∑ j, (ζ j - Real.log (1 + ζ j)) := by
    intro P K L hPKL
    rw [hV, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨g1, g2⟩ := hPKL _ (hζ j).1 (hζ j).2
    refine pointwise ?_ g1 g2
    have : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    linarith [(hζ j).1]
  have hΦ : 0 ≤ ∑ j, ζ j ^ 2 / (1 + ζ j) := Finset.sum_nonneg fun j _ => by
    have : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    exact div_nonneg (sq_nonneg _) (by linarith [(hζ j).1])
  have hΨ : 0 ≤ ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg _
  set Φ := ∑ j, ζ j ^ 2 / (1 + ζ j)
  set Ψ := ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2
  match m, f3, f4 with
  | 0, _, f4 =>
    obtain ⟨rfl, rfl⟩ := f4 rfl
    have hW1 : W1 = 0 := by
      by_contra hne
      have := f1 ((V + 1) / W1)
      rw [div_mul_cancel₀ _ hne] at this
      linarith
    subst hW1
    have := main 0 (1 / 8) (1 / 32) (by
      intro z hz1 hz2
      norm_num at hz1 hz2
      exact ⟨fun hz => by nlinarith, fun hz => by nlinarith⟩)
    have c2 : cc (0 + 2) = 1 / 8 := cc_two
    have c1 : cc (0 + 1) = 0 := cc_one
    rw [c2, c1]
    norm_num at f6 this ⊢
    linarith
  | 1, f3, _ =>
    have hq := quad_elim (B := 3034 / 1611) (D := 178 / 537) (γ := 1 / 2) (W := W) f1
      (by norm_num) (by norm_num) (by norm_num) (by linarith [f3 rfl])
    have := main (2301289 / 8010000) (1253 / 15000) (179 / 7500) (by
      intro z hz1 hz2
      norm_num at hz1 hz2
      refine ⟨fun hz => ?_, fun hz => by nlinarith⟩
      nlinarith [mul_nonneg hz (sub_nonneg.2 hz2), mul_nonneg hz (mul_nonneg hz (sub_nonneg.2 hz2))])
    norm_num [cc] at f5 f6 hq this ⊢
    linarith
  | 2, _, _ =>
    have hq := quad_elim (B := 4821 / 6704) (D := 525 / 6704) (γ := 1 / 1) (W := W) f1
      (by norm_num) (by norm_num) (by norm_num) (by linarith)
    have := main (7747347 / 28000000) (1257 / 16000) (3771 / 160000) (by
      intro z hz1 hz2
      norm_num at hz1 hz2
      refine ⟨fun hz => ?_, fun hz => by nlinarith⟩
      nlinarith [mul_nonneg hz (sub_nonneg.2 hz2), mul_nonneg hz (mul_nonneg hz (sub_nonneg.2 hz2))])
    norm_num [cc] at f5 f6 hq this ⊢
    linarith
  | 3, _, _ =>
    have hq := quad_elim (B := 4491 / 9350) (D := 301 / 9350) (γ := 1 / 1) (W := W) f1
      (by norm_num) (by norm_num) (by norm_num) (by linarith)
    have := main (20169081 / 75250000) (2431 / 31250) (374 / 15625) (by
      intro z hz1 hz2
      norm_num at hz1 hz2
      refine ⟨fun hz => ?_, fun hz => by nlinarith⟩
      nlinarith [mul_nonneg hz (sub_nonneg.2 hz2), mul_nonneg hz (mul_nonneg hz (sub_nonneg.2 hz2))])
    norm_num [cc] at f5 f6 hq this ⊢
    linarith
  | 4, _, _ =>
    have hq := quad_elim (B := 1002203 / 2655000) (D := 6694 / 331875) (γ := 1 / 1) (W := W) f1
      (by norm_num) (by norm_num) (by norm_num) (by linarith)
    have := main (1004410853209 / 4075039440000) (1180 / 15219) (1475 / 60876) (by
      intro z hz1 hz2
      norm_num at hz1 hz2
      refine ⟨fun hz => ?_, fun hz => by nlinarith⟩
      nlinarith [mul_nonneg hz (sub_nonneg.2 hz2), mul_nonneg hz (mul_nonneg hz (sub_nonneg.2 hz2))])
    norm_num [cc] at f5 f6 hq this ⊢
    linarith

  | k + 5, _, _ =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have c1 : cc (k + 5 + 2) = (20 * (k : ℝ) + 138) / (38 * (20 * k + 109)) := by
      change cc (k + 1 + 6) = _
      rw [cc]; push_cast; congr 1 <;> ring
    have c2 : cc (k + 5 + 1) = (20 * (k : ℝ) + 118) / (38 * (20 * k + 89)) := rfl
    rw [c1, c2]
    push_cast at f5 f6 main ⊢
    obtain ⟨A2, B, D, hA2, hB, hD, r1, r2, b1, b2, b3⟩ := const_bounds hk
    rw [← hA2] at f6
    have hq := quad_elim (B := B) (D := D) (γ := 1) (W := W) f1 hB hD one_pos (by linarith)
    have hc0 : (0 : ℝ) < (20 * k + 138) / (38 * (20 * k + 109)) := by positivity
    have hc0' : (0 : ℝ) < (20 * k + 118) / (38 * (20 * k + 89)) := by positivity
    set c : ℝ := (20 * k + 138) / (38 * (20 * k + 109))
    set c' : ℝ := (20 * k + 118) / (38 * (20 * k + 89))
    have := main (1 / 4) (3 / 38) (1 / 38) (by
      intro z hz1 hz2
      have h4 : 1 / ((k : ℝ) + 5 + 2) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h5 : 0 < 1 / ((k : ℝ) + 5 + 2) := by positivity
      exact poly_bounds (by linarith) (by linarith))
    have g1 := mul_le_mul_of_nonneg_left f5 hc0'.le
    have g2 := mul_le_mul_of_nonneg_left f6 hc0.le
    have g3 := mul_le_mul_of_nonneg_left hq hc0.le
    have g4 := mul_le_mul_of_nonneg_right b1 hV0
    have g5 := mul_le_mul_of_nonneg_right b2 hΦ
    have g6 := mul_le_mul_of_nonneg_right b3 hΨ
    have g7 : c' * ((1 - 2 / ((k : ℝ) + 5 + 2)) * W + W1) =
        c * A2 * (W + W1) + c * (D * W + B * W1) := by
      calc _ = c' * (1 - 2 / ((k : ℝ) + 5 + 2)) * W + c' * W1 := by ring
        _ = _ := by rw [r2, r1]; ring
    rw [g7] at g1
    have g8 : c * (A2 * (W + W1 + (3 * ((k : ℝ) + 5) + 4) / (k + 5 + 1) * Φ + Ψ)) =
        c * A2 * (W + W1) + c * (A2 * ((3 * ((k : ℝ) + 5) + 4) / (k + 5 + 1))) * Φ +
          c * A2 * Ψ := by ring
    rw [g8] at g2
    have g9 : c * -(B ^ 2 * 1 / D * V) = -(c * (B ^ 2 * 1 / D) * V) := by ring
    rw [g9] at g3
    linarith

end BapatGurvitsStability

/- BapatGurvitsStability/Capacity.lean -/

/-!
# Bapat–Gurvits stability: the capacity induction

`scale y p (z) = p (y_1 z_1, …, y_n z_n)`.  The main theorem `capacity` bounds the coefficient of
`z_1 ⋯ z_n` in a stable form `p` from below by `n! / n^n` times any lower bound of
`p (y) / ∏ y_i · exp (cc n · UU (scale y p))` over positive `y`.
-/

namespace BapatGurvitsStability

open MvPolynomial

/-- Scaling of the variables. -/
noncomputable def scale {n : ℕ} (y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ := aeval (fun j => C (y j) * X j) p

theorem eval_scale {n : ℕ} (y x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (scale y p) = eval (fun j => y j * x j) p := by
  unfold scale
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp

theorem eval_map_scale {n : ℕ} (y : Fin n → ℝ) (z : Fin n → ℂ) (p : MvPolynomial (Fin n) ℝ) :
    eval z (map (algebraMap ℝ ℂ) (scale y p)) =
      eval (fun j => (y j : ℂ) * z j) (map (algebraMap ℝ ℂ) p) := by
  unfold scale
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp

theorem pderiv_scale {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    pderiv i (scale y p) = C (y i) * scale y (pderiv i p) := by
  classical
  unfold scale
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p k hp =>
    rw [map_mul, pderiv_mul, hp, pderiv_mul, map_add, map_mul, map_mul, aeval_X, pderiv_C_mul]
    by_cases hk : k = i
    · subst hk; simp; ring
    · rw [pderiv_X_of_ne hk]; simp; ring

theorem TPos.scale {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (h : TPos d p) {y : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) : TPos d (scale y p) where
  hom := by
    have := h.hom.aeval (n := 1) (fun j => C (y j) * X j) fun j => by
      simpa using (isHomogeneous_C (Fin n) (y j)).mul (isHomogeneous_X ℝ j)
    simpa [BapatGurvitsStability.scale] using this
  stab := by
    intro z hz
    have := eval_map_scale y z p
    rw [this]
    refine h.stab _ fun i => ?_
    rw [Complex.im_ofReal_mul]
    exact mul_pos (hy i) (hz i)
  pos := by
    intro x hx ⟨i, hi⟩
    rw [eval_scale]
    exact h.pos _ (fun j => mul_nonneg (hy j).le (hx j)) ⟨i, mul_pos (hy i) hi⟩

theorem restr_scale {n : ℕ} (a : ℝ) (y : Fin n → ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    TPos.restr (scale (Fin.cons a y) p) = scale y (TPos.restr p) := by
  unfold scale TPos.restr
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun l => ?_) k <;> simp

theorem restr_C_mul {n : ℕ} (a : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    TPos.restr (C a * p) = C a * TPos.restr p := by
  unfold TPos.restr; simp

theorem UU_C_mul {n : ℕ} {a : ℝ} (ha : a ≠ 0) (p : MvPolynomial (Fin n) ℝ) :
    UU (C a * p) = UU p := by
  unfold UU gg lg
  simp only [pderiv_C_mul, map_mul, eval_C, mul_div_mul_left _ _ ha]

/-- The exponent `(1, …, 1)`. -/
noncomputable def ones (n : ℕ) : Fin n →₀ ℕ := ∑ i : Fin n, Finsupp.single i 1

theorem ones_apply {n : ℕ} (j : Fin n) : ones n j = 1 := by
  simp [ones, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem coeff_restr {n : ℕ} (e : Fin n →₀ ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (TPos.restr p).coeff e = p.coeff (e.cons 0) := by
  have key : TPos.restr p = Polynomial.coeff (MvPolynomial.finSuccEquiv ℝ n p) 0 := by
    unfold TPos.restr
    induction p using MvPolynomial.induction_on with
    | C a => simp [finSuccEquiv_apply]
    | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
    | mul_X p k hp =>
      simp only [map_mul, hp, aeval_X, Polynomial.mul_coeff_zero]
      refine congrArg _ ?_
      refine Fin.cases ?_ (fun l => ?_) k
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  rw [← finSuccEquiv_coeff_coeff, key]

theorem coeff_step {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (TPos.restr (pderiv 0 p)).coeff (ones n) = p.coeff (ones (n + 1)) := by
  rw [coeff_restr, coeff_pderiv]
  have : Finsupp.cons 0 (ones n) + Finsupp.single 0 1 = ones (n + 1) := by
    ext j
    rw [ones_apply]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp [ones_apply]
  rw [this]
  simp

theorem factorial_log {r : ℕ} (hr : 1 ≤ r) :
    Real.log (((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) =
      Real.log ((r.factorial : ℝ) / (r : ℝ) ^ r) + r * Real.log ((r : ℝ) / (r + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  rw [Nat.factorial_succ, div_pow]
  push_cast
  field_simp
  ring

/-- The capacity bound with the variance term. -/
theorem capacity : ∀ (r : ℕ) (p : MvPolynomial (Fin (r + 1)) ℝ), TPos (r + 1) p → ∀ b : ℝ,
    (∀ y : Fin (r + 1) → ℝ, (∀ i, 0 < y i) →
      b ≤ Real.log (eval y p) - ∑ i, Real.log (y i) + cc (r + 1) * UU (scale y p)) →
    0 < p.coeff (ones (r + 1)) ∧
      b + Real.log (((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) ≤
        Real.log (p.coeff (ones (r + 1))) := by
  intro r
  induction r with
  | zero =>
    intro p h b hb
    have h1 := hb (fun _ => 1) fun _ => one_pos
    have hp := h.pos (fun _ => 1) (fun _ => zero_le_one) ⟨0, zero_lt_one⟩
    have h0 : (pderiv 0 p).IsHomogeneous 0 := by simpa using IsHomogeneous.pderiv (i := 0) h.hom
    have h2 : eval (fun _ => 1) p = p.coeff (ones (0 + 1)) := by
      have h3 := euler_one h.hom
      rw [Fin.sum_univ_one] at h3
      have h4 : p.coeff (ones (0 + 1)) = (pderiv 0 p).coeff 0 := by
        rw [coeff_pderiv]
        have : ones (0 + 1) = 0 + Finsupp.single 0 1 := by simp [ones]
        rw [this]; simp
      have h5 : pderiv 0 p = C ((pderiv 0 p).coeff 0) :=
        totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h0.totalDegree_le)
      rw [h4]
      rw [h5, eval_C] at h3
      simpa using h3.symm
    rw [h2] at h1 hp
    refine ⟨hp, ?_⟩
    have hc : cc (0 + 1) = 0 := cc_one
    rw [hc] at h1
    simpa using h1
  | succ m ih =>
    intro p h b hb
    have hq : TPos (m + 1) (TPos.restr (pderiv 0 p)) := (h.deriv 0).restrict
    have key := ih _ hq (b + ((m : ℝ) + 1) * Real.log ((m + 1) / (m + 2))) (by
      intro y' hy'
      have hw0 : ∀ j, 0 ≤ (Fin.cons 0 y' : Fin (m + 2) → ℝ) j := fun j => by
        refine Fin.cases ?_ (fun k => ?_) j
        · simp
        · simpa using (hy' k).le
      have hw1 : ∃ j, 0 < (Fin.cons 0 y' : Fin (m + 2) → ℝ) j :=
        ⟨Fin.succ 0, by rw [Fin.cons_succ]; exact hy' 0⟩
      have hP := h.pos _ hw0 hw1
      have hQ := (h.deriv 0).pos _ hw0 hw1
      set P := eval (Fin.cons 0 y' : Fin (m + 2) → ℝ) p with hPdef
      set Q := eval (Fin.cons 0 y' : Fin (m + 2) → ℝ) (pderiv 0 p) with hQdef
      set y0 : ℝ := ((m : ℝ) + 2) / (m + 1) * P / Q with hy0
      have hy0p : 0 < y0 := by positivity
      let y : Fin (m + 2) → ℝ := Fin.cons y0 y'
      have hy : ∀ j, 0 < y j := fun j => by
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa [y] using hy0p
        · simpa [y] using hy' k
      have hyw : (fun j => y j * ww m j) = Fin.cons 0 y' := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp [y]
      have hs := step (h.scale hy) (by
        rw [pderiv_scale, map_mul, eval_C, eval_scale, eval_scale, hyw, ← hPdef, ← hQdef]
        have : y 0 = y0 := rfl
        rw [this, hy0]
        field_simp)
      have hr : TPos.restr (pderiv 0 (scale y p)) =
          C y0 * scale y' (TPos.restr (pderiv 0 p)) := by
        rw [pderiv_scale, restr_C_mul, restr_scale]; rfl
      rw [hr, UU_C_mul hy0p.ne', map_mul, eval_C, eval_scale, eval_scale] at hs
      simp only [mul_one] at hs
      have hq' := hq.pos y' (fun i => (hy' i).le) ⟨0, hy' 0⟩
      rw [Real.log_mul hy0p.ne' hq'.ne'] at hs
      have hb' := hb y hy
      rw [Fin.sum_univ_succ] at hb'
      have e1 : Real.log (y 0) = Real.log y0 := rfl
      have e2 : ∑ i : Fin (m + 1), Real.log (y i.succ) = ∑ i, Real.log (y' i) := rfl
      rw [e1, e2] at hb'
      linarith)
    rw [coeff_step] at key
    refine ⟨key.1, le_trans (le_of_eq ?_) key.2⟩
    rw [factorial_log (r := m + 1) (by omega)]
    push_cast
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
    ring

end BapatGurvitsStability

/- BapatGurvitsStability/Compare.lean -/

/-!
# Bapat–Gurvits stability: comparison of the variance terms of a matrix tuple

For positive semidefinite `A_i` of trace one with sum the identity, and positive `y` for which
`∑ y_i A_i` is the diagonal matrix with entries `ρ_j`, the theorem `compare_diag` bounds
`∑ ‖A_i‖² - 1` by `40 (L + c U)` for every `c ≥ 1 / 38`, where `L = ∑ log ρ_j - ∑ log y_i` is
the logarithmic defect and `U` is the variance term at `y`.
-/

namespace BapatGurvitsStability

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : ℕ}

theorem mul_self_entry {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j k : Fin n) :
    A j k * A k j = ((‖A j k‖ ^ 2 : ℝ) : ℂ) := by
  rw [← hA.apply k j, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem norm_symm {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j k : Fin n) :
    ‖A j k‖ = ‖A k j‖ := by rw [← hA.apply k j, norm_star]

/-- If `0 ≤ A ≤ D⁻¹` with `D` diagonal and positive then `A D A ≤ A`; this is its diagonal. -/
theorem row_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (d : Fin n → ℝ)
    (hd : ∀ j, 0 < d j)
    (hD : (diagonal (fun j => (((d j)⁻¹ : ℝ) : ℂ)) - A).PosSemidef) (j : Fin n) :
    ∑ k, ‖A j k‖ ^ 2 * d k ≤ (A j j).re := by
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => ((d j : ℝ) : ℂ) with hDd
  set E : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => (((d j)⁻¹ : ℝ) : ℂ) with hEd
  have hDH : Dᴴ = D := by
    rw [hDd, diagonal_conjTranspose]; congr 1; funext j; simp
  have hDE : D * E = 1 := by
    rw [hDd, hEd, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hd j).ne', Complex.ofReal_one]
  have h1 := hA.conjTranspose_mul_mul_same (D * A - 1)
  have h2 := hD.conjTranspose_mul_mul_same (D * A)
  have h3 := h1.add h2
  have h4 : (D * A - 1)ᴴ * A * (D * A - 1) + (D * A)ᴴ * (E - A) * (D * A) = A - A * D * A := by
    rw [conjTranspose_sub, conjTranspose_mul, hDH, hA.isHermitian.eq, conjTranspose_one]
    have : A * D * (E - A) * (D * A) = A * (D * E) * D * A - A * D * A * D * A := by
      noncomm_ring
    rw [this, hDE]
    noncomm_ring
  rw [h4] at h3
  have h5 := h3.diag_nonneg (i := j)
  have h6 : (A * D * A) j j = ((∑ k, ‖A j k‖ ^ 2 * d k : ℝ) : ℂ) := by
    rw [mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDd, mul_diagonal, mul_right_comm, mul_self_entry hA.isHermitian]
    push_cast; ring
  rw [Matrix.sub_apply, h6] at h5
  have := (Complex.le_def.1 h5).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at this
  linarith

/-- `‖G M Gᴴ + g‖² ≥ 0` for `A = Gᴴ G` and a real diagonal `M`, in entries of `A`. -/
theorem quad_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (m : Fin n → ℝ) (g : ℝ) :
    0 ≤ ∑ j, ∑ k, ‖A j k‖ ^ 2 * (m j * m k) + 2 * g * ∑ j, (A j j).re * m j + n * g ^ 2 := by
  obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  rw [star_eq_conjTranspose] at hG
  set M : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => ((m j : ℝ) : ℂ) with hM
  have hMH : Mᴴ = M := by rw [hM, diagonal_conjTranspose]; congr 1; funext j; simp
  set H := G * M * Gᴴ + (g : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) with hH
  have hHH : Hᴴ = H := by
    rw [hH, conjTranspose_add, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hMH,
      conjTranspose_conjTranspose, conjTranspose_one, Matrix.mul_assoc]
    simp
  have h1 := (posSemidef_conjTranspose_mul_self H).trace_nonneg
  have h2 : (Hᴴ * H).trace = (A * M * (A * M)).trace + 2 * g * (A * M).trace + n * g ^ 2 := by
    rw [hHH, hH, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add]
    have e1 : (G * M * Gᴴ * (G * M * Gᴴ)).trace = (A * M * (A * M)).trace := by
      rw [hG, show G * M * Gᴴ * (G * M * Gᴴ) = G * (M * (Gᴴ * G) * M * Gᴴ) by
        simp only [Matrix.mul_assoc], trace_mul_comm,
        show Gᴴ * G * M * (Gᴴ * G * M) = (Gᴴ * G) * (M * (Gᴴ * G) * M) by
        simp only [Matrix.mul_assoc], trace_mul_comm (Gᴴ * G)]
      simp only [Matrix.mul_assoc]
    have e2 : (G * M * Gᴴ).trace = (A * M).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm, hG, Matrix.mul_assoc, trace_mul_comm M]
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, Matrix.one_mul, Matrix.mul_one,
      trace_one, e1, e2, smul_eq_mul, Fintype.card_fin]
    ring
  have h3 : (A * M).trace = ((∑ j, (A j j).re * m j : ℝ) : ℂ) := by
    rw [trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, hM, mul_diagonal]
    have : A j j = ((A j j).re : ℂ) := by
      have := hA.isHermitian.apply j j
      rw [Complex.star_def, Complex.conj_eq_iff_re] at this
      exact this.symm
    rw [Complex.ofReal_mul, ← this]
  have h4 : (A * M * (A * M)).trace = ((∑ j, ∑ k, ‖A j k‖ ^ 2 * (m j * m k) : ℝ) : ℂ) := by
    rw [trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hM, mul_diagonal, mul_diagonal, Complex.ofReal_mul, ← mul_self_entry hA.isHermitian]
    push_cast; ring
  rw [h2, h3, h4] at h1
  have := (Complex.le_def.1 h1).1
  norm_cast at this

theorem dev_bound {d : ℝ} (hd : 0 < d) :
    0 ≤ d - 1 - Real.log d ∧ (d ≤ 1 → (1 - d) ^ 2 ≤ 2 * (d - 1 - Real.log d)) ∧
      (1 ≤ d → (1 - d) ^ 2 ≤ 2 * (d - 1 - Real.log d) * d) := by
  refine ⟨by linarith [Real.log_le_sub_one_of_pos hd], fun h => ?_, fun h => ?_⟩
  · have := log_upper_nonpos (z := d - 1) (by linarith) (by linarith)
    rw [show 1 + (d - 1) = d by ring] at this
    nlinarith
  · have := log_upper_nonneg (z := d - 1) (by linarith)
    rw [show 1 + (d - 1) = d by ring, div_le_iff₀ (by linarith)] at this
    have h0 : 0 ≤ d - 1 - Real.log d := by linarith [Real.log_le_sub_one_of_pos hd]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]

/-- The pointwise form of the estimate of the difference of the two tuples. -/
theorem pair_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 - a) * (1 - b) ≤ (a - 1 - Real.log a) * (if a ≤ 1 then 1 else b) +
      (b - 1 - Real.log b) * (if b ≤ 1 then 1 else a) := by
  obtain ⟨a0, a1, a2⟩ := dev_bound ha
  obtain ⟨b0, b1, b2⟩ := dev_bound hb
  split_ifs with h1 h2 h2
  · nlinarith [a1 h1, b1 h2, sq_nonneg (a - b)]
  · have : (1 - a) * (1 - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have := mul_nonneg b0 ha.le
    linarith
  · have : (1 - a) * (1 - b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have := mul_nonneg a0 hb.le
    linarith
  · have c1 := a2 (not_le.1 h1).le
    have c2 := b2 (not_le.1 h2).le
    have e1 : (1 - a) ^ 2 / a ≤ 2 * (a - 1 - Real.log a) := (div_le_iff₀ ha).2 c1
    have e2 : (1 - b) ^ 2 / b ≤ 2 * (b - 1 - Real.log b) := (div_le_iff₀ hb).2 c2
    have e3 := mul_le_mul_of_nonneg_right e1 hb.le
    have e4 := mul_le_mul_of_nonneg_right e2 ha.le
    have e5 : (1 - a) ^ 2 / a * b + (1 - b) ^ 2 / b * a - 2 * ((1 - a) * (1 - b)) =
        ((1 - a) * b - (1 - b) * a) ^ 2 / (a * b) := by field_simp; ring
    have e6 : 0 ≤ ((1 - a) * b - (1 - b) * a) ^ 2 / (a * b) := by positivity
    linarith

/-- The estimate of the difference for one matrix. -/
theorem diff_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hA1 : (1 - A).PosSemidef)
    (d : Fin n → ℝ) (hd : ∀ j, 0 < d j)
    (hD : (diagonal (fun j => (((d j)⁻¹ : ℝ) : ℂ)) - A).PosSemidef) :
    ∑ j, ∑ k, ‖A j k‖ ^ 2 * ((1 - d j) * (1 - d k)) ≤
      2 * ∑ j, (A j j).re * (d j - 1 - Real.log (d j)) := by
  have r1 : ∀ j, ∑ k, ‖A j k‖ ^ 2 ≤ (A j j).re := fun j => by
    have := row_bound hA (fun _ => 1) (fun _ => one_pos) (by simpa using hA1) j
    simpa using this
  have r2 := row_bound hA d hd hD
  have key : ∑ j, ∑ k, ‖A j k‖ ^ 2 * ((d j - 1 - Real.log (d j)) *
      (if d j ≤ 1 then 1 else d k)) ≤ ∑ j, (A j j).re * (d j - 1 - Real.log (d j)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 := (dev_bound (hd j)).1
    split_ifs with h
    · calc _ = (∑ k, ‖A j k‖ ^ 2) * (d j - 1 - Real.log (d j)) := by
            rw [Finset.sum_mul]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (r1 j) h0
    · calc _ = (∑ k, ‖A j k‖ ^ 2 * d k) * (d j - 1 - Real.log (d j)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (r2 j) h0
  have key2 : ∑ j, ∑ k, ‖A j k‖ ^ 2 * ((d k - 1 - Real.log (d k)) *
      (if d k ≤ 1 then 1 else d j)) = ∑ j, ∑ k, ‖A j k‖ ^ 2 * ((d j - 1 - Real.log (d j)) *
      (if d j ≤ 1 then 1 else d k)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [norm_symm hA.isHermitian]
  calc _ ≤ ∑ j, ∑ k, (‖A j k‖ ^ 2 * ((d j - 1 - Real.log (d j)) * (if d j ≤ 1 then 1 else d k)) +
        ‖A j k‖ ^ 2 * ((d k - 1 - Real.log (d k)) * (if d k ≤ 1 then 1 else d j))) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (pair_bound (hd j) (hd k)) (sq_nonneg _)
    _ ≤ _ := by simp only [Finset.sum_add_distrib]; rw [key2]; linarith

/-- Comparison of the variance terms at the all-ones point and at `y`. -/
theorem compare_diag (hn : 0 < n) (A : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (y ρ : Fin n → ℝ) (hy : ∀ i, 0 < y i) (hρ : ∀ j, 0 < ρ j)
    (hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ)) {c : ℝ}
    (hc : 1 / 38 ≤ c) :
    ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1 ≤
      40 * (∑ j, Real.log (ρ j) - ∑ i, Real.log (y i) +
        c * (∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) - 1)) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let d : Fin n → Fin n → ℝ := fun i j => y i / ρ j
  have hd : ∀ i j, 0 < d i j := fun i j => div_pos (hy i) (hρ j)
  -- order relations
  have h1 : ∀ i, (1 - A i).PosSemidef := by
    intro i
    rw [← hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    exact posSemidef_sum _ fun j _ => hA j
  have h2 : ∀ i, (diagonal (fun j => (((d i j)⁻¹ : ℝ) : ℂ)) - A i).PosSemidef := by
    intro i
    have e : diagonal (fun j => (((d i j)⁻¹ : ℝ) : ℂ)) - A i =
        (((y i)⁻¹ : ℝ) : ℂ) • ∑ j ∈ Finset.univ.erase i, ((y j : ℝ) : ℂ) • A j := by
      have : diagonal (fun j => (((d i j)⁻¹ : ℝ) : ℂ)) =
          (((y i)⁻¹ : ℝ) : ℂ) • ∑ j, ((y j : ℝ) : ℂ) • A j := by
        rw [hR, ← diagonal_smul]
        congr 1; funext j
        simp only [d, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
        congr 1; field_simp
      rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), smul_add, smul_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (hy i).ne', Complex.ofReal_one, one_smul,
        add_sub_cancel_left]
    rw [e]
    refine PosSemidef.smul (posSemidef_sum _ fun j _ => (hA j).smul ?_) ?_
    · exact_mod_cast (hy j).le
    · exact_mod_cast (inv_pos.2 (hy i)).le
  -- linear relations
  have s1 : ∀ j, ∑ i, (A i j j).re = 1 := by
    intro j
    have := congrFun (congrFun hs j) j
    rw [Matrix.sum_apply, one_apply_eq] at this
    simpa using congrArg Complex.re this
  have s2 : ∀ i, ∑ j, (A i j j).re = 1 := by
    intro i
    have := congrArg Complex.re (ht i)
    simpa [trace] using this
  have s3 : ∀ j, ∑ i, y i * (A i j j).re = ρ j := by
    intro j
    have := congrFun (congrFun hR j) j
    rw [Matrix.sum_apply, diagonal_apply_eq] at this
    simpa using congrArg Complex.re this
  have t1 : ∑ i, ∑ j, (A i j j).re = n := by simp [s2]
  have td : ∑ i, ∑ j, (A i j j).re * d i j = n := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, (A i j j).re * d i j = 1 := by
      intro j
      have e : ∀ i, (A i j j).re * d i j = y i * (A i j j).re / ρ j := fun i => by
        simp only [d]; ring
      simp_rw [e]
      rw [← Finset.sum_div, s3, div_self (hρ j).ne']
    simp [this]
  have tl : ∑ i, ∑ j, (A i j j).re * Real.log (d i j) =
      ∑ i, Real.log (y i) - ∑ j, Real.log (ρ j) := by
    have e : ∀ i j, (A i j j).re * Real.log (d i j) =
        (A i j j).re * Real.log (y i) - (A i j j).re * Real.log (ρ j) := fun i j => by
      simp only [d]; rw [Real.log_div (hy i).ne' (hρ j).ne']; ring
    simp_rw [e, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, s2, one_mul]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, s1, one_mul]
  -- quadratic sums
  set S11 := ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 with hS11
  set S1d := ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * d i j with hS1d
  set Sdd := ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * (d i j * d i k) with hSdd
  have hS1d' : ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * d i k = S1d := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [norm_symm (hA i).isHermitian]
  have hy2 : ∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) = Sdd := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [d]
    have := (hρ j).ne'
    have := (hρ k).ne'
    field_simp
  have expand : ∀ α β g : ℝ, ∑ i, (∑ j, ∑ k, ‖A i j k‖ ^ 2 * ((α + β * d i j) * (α + β * d i k)) +
      2 * g * ∑ j, (A i j j).re * (α + β * d i j) + n * g ^ 2) =
      α ^ 2 * S11 + 2 * α * β * S1d + β ^ 2 * Sdd + 2 * g * (α * n + β * n) + n * (n * g ^ 2) := by
    intro α β g
    have e1 : ∀ i j k, ‖A i j k‖ ^ 2 * ((α + β * d i j) * (α + β * d i k)) =
        α ^ 2 * ‖A i j k‖ ^ 2 + α * β * (‖A i j k‖ ^ 2 * d i j) +
          α * β * (‖A i j k‖ ^ 2 * d i k) + β ^ 2 * (‖A i j k‖ ^ 2 * (d i j * d i k)) :=
      fun i j k => by ring
    have e2 : ∀ i j, (A i j j).re * (α + β * d i j) =
        α * (A i j j).re + β * ((A i j j).re * d i j) := fun i j => by ring
    simp only [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum, hS1d', t1, td]
    rw [← hS11, ← hS1d, ← hSdd]
    simp
    ring
  have q1 : 0 ≤ Sdd - 1 := by
    have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      quad_nonneg (hA i) (fun j => 0 + 1 * d i j) (-(1 / n))
    rw [expand] at h
    have e : (0 : ℝ) ^ 2 * S11 + 2 * 0 * 1 * S1d + 1 ^ 2 * Sdd + 2 * -(1 / (n : ℝ)) *
        (0 * n + 1 * n) + n * (n * (-(1 / (n : ℝ))) ^ 2) = Sdd - 1 := by field_simp; ring
    rwa [e] at h
  have q2 : 0 ≤ S11 - 40 / 19 * S1d + 400 / 361 * Sdd - 1 / 361 := by
    have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      quad_nonneg (hA i) (fun j => 1 + (-(20 / 19)) * d i j) (1 / (19 * n))
    rw [expand] at h
    have e : (1 : ℝ) ^ 2 * S11 + 2 * 1 * (-(20 / 19)) * S1d + (-(20 / 19)) ^ 2 * Sdd +
        2 * (1 / (19 * (n : ℝ))) * (1 * n + -(20 / 19) * n) + n * (n * (1 / (19 * (n : ℝ))) ^ 2) =
        S11 - 40 / 19 * S1d + 400 / 361 * Sdd - 1 / 361 := by field_simp; ring
    rwa [e] at h
  have q3 : S11 - 2 * S1d + Sdd ≤ 2 * (∑ j, Real.log (ρ j) - ∑ i, Real.log (y i)) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      diff_bound (hA i) (h1 i) (d i) (hd i) (h2 i)
    have e1 : ∀ i j k, ‖A i j k‖ ^ 2 * ((1 - d i j) * (1 - d i k)) =
        ‖A i j k‖ ^ 2 - ‖A i j k‖ ^ 2 * d i j - ‖A i j k‖ ^ 2 * d i k +
          ‖A i j k‖ ^ 2 * (d i j * d i k) := fun i j k => by ring
    have e2 : ∀ i j, (A i j j).re * (d i j - 1 - Real.log (d i j)) =
        (A i j j).re * d i j - (A i j j).re - (A i j j).re * Real.log (d i j) :=
      fun i j => by ring
    simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS1d',
      t1, td, tl] at h
    rw [← hS11, ← hS1d, ← hSdd] at h
    linarith
  rw [hy2]
  have q4 := mul_le_mul_of_nonneg_right hc q1
  linarith

end BapatGurvitsStability

/- BapatGurvitsStability/Pencil.lean -/

/-!
# Bapat–Gurvits stability: determinantal pencils

For Hermitian `A_i` the polynomial `det (∑ z_i A_i)` has real coefficients.  For positive definite
`A_i` it is homogeneous, stable and positive on the closed orthant away from zero, and its variance
term at a positive point is computed in an eigenbasis of `∑ y_i A_i`.  With `capacity` and
`compare_diag` this gives the bound `posDef_bound` for positive definite tuples.
-/

namespace BapatGurvitsStability

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The matrix `∑ z_i A_i` of polynomials. -/
noncomputable def pencil (A : Fin n → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun j k => ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (A i j k)

theorem eval_pencil (A : Fin n → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (pencil A).det = (∑ i, z i • A i).det := by
  rw [RingHom.map_det]
  congr 1
  ext j k
  simp [pencil, Matrix.sum_apply]

theorem pencil_homogeneous (A : Fin n → Matrix (Fin n) (Fin n) ℂ) :
    (pencil A).det.IsHomogeneous n := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have h1 : MvPolynomial.IsHomogeneous (∏ i, pencil A (σ i) i) (∑ _i : Fin n, 1) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ => ?_
    change MvPolynomial.IsHomogeneous
      (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (A i (σ j) j)) 1
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_C _ (A i (σ j) j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  rw [Units.smul_def]
  refine (MvPolynomial.mem_homogeneousSubmodule n _).1 ?_
  exact zsmul_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2 h1) _

/-- The coefficients of the determinant of a Hermitian pencil are real. -/
theorem exists_real (A : Fin n → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, (A i).IsHermitian) :
    ∃ p : MvPolynomial (Fin n) ℝ, MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det := by
  have h1 : MvPolynomial.map (starRingEnd ℂ) (pencil A).det = (pencil A).det := by
    rw [RingHom.map_det, ← Matrix.det_transpose]
    congr 1
    ext1 j k
    simp only [pencil, RingHom.mapMatrix_apply, transpose_apply, map_apply, of_apply, map_sum,
      map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (hA i).apply j k]; rfl
  have h2 : (pencil A).det ∈ Set.range (MvPolynomial.map (algebraMap ℝ ℂ) :
      MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℂ) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 ?_
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    have h3 := congrArg (fun q : MvPolynomial (Fin n) ℂ => q.coeff m) h1
    simp only [MvPolynomial.coeff_map] at h3
    exact ⟨_, Complex.conj_eq_iff_re.1 h3⟩
  exact h2

theorem eval_real {A : Fin n → Matrix (Fin n) (Fin n) ℂ} {p : MvPolynomial (Fin n) ℝ}
    (hp : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det) (x : Fin n → ℝ) :
    ((MvPolynomial.eval x p : ℝ) : ℂ) = (∑ i, ((x i : ℝ) : ℂ) • A i).det := by
  rw [← eval_pencil, ← hp]
  exact (eval_ofReal p x).symm

theorem comb_posDef {A : Fin n → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i, (A i).PosDef)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hx' : ∃ i, 0 < x i) :
    (∑ i, ((x i : ℝ) : ℂ) • A i).PosDef := by
  obtain ⟨i, hi⟩ := hx'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine ((hA i).smul (by exact_mod_cast hi)).add_posSemidef (posSemidef_sum _ fun j _ => ?_)
  exact (hA j).posSemidef.smul (by exact_mod_cast hx j)

theorem pencil_tpos {A : Fin n → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i, (A i).PosDef)
    (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det) : TPos n p where
  hom := MvPolynomial.IsHomogeneous.of_map (algebraMap ℝ ℂ).injective
    (by rw [hp]; exact pencil_homogeneous A)
  stab := by
    intro z hz h0
    rw [hp, eval_pencil] at h0
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 : star v ⬝ᵥ ((∑ i, z i • A i) *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
    rw [sum_mulVec, dotProduct_sum] at h1
    have h2 : ∀ i, 0 < star v ⬝ᵥ (A i *ᵥ v) := fun i => (hA i).dotProduct_mulVec_pos hv
    have h3 : (∑ i, star v ⬝ᵥ ((z i • A i) *ᵥ v)).im =
        ∑ i, (z i).im * (star v ⬝ᵥ (A i *ᵥ v)).re := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_im,
        ← (Complex.lt_def.1 (h2 i)).2]
      simp
    rw [h1] at h3
    have : 0 < ∑ i, (z i).im * (star v ⬝ᵥ (A i *ᵥ v)).re :=
      Finset.sum_pos (fun i _ => mul_pos (hz i) (Complex.lt_def.1 (h2 i)).1)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    simp only [Complex.zero_im] at h3
    linarith
  pos := by
    intro x hx hx'
    have h1 := (comb_posDef hA x hx hx').det_pos
    rw [← eval_real hp] at h1
    exact_mod_cast h1

theorem det_one_add_smul {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) (t : ℂ) :
    (1 + t • B).det = ∏ k, (1 + t * (hB.eigenvalues k : ℂ)) := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2
  have h1 : B = U * diagonal (fun k => (hB.eigenvalues k : ℂ)) * star U := by
    have := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have h2 : 1 + t • B = U * diagonal (fun k => 1 + t * (hB.eigenvalues k : ℂ)) * star U := by
    have h3 : diagonal (fun k => 1 + t * (hB.eigenvalues k : ℂ)) =
        1 + t • diagonal (fun k => (hB.eigenvalues k : ℂ)) := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]; rfl
    rw [h3, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, Matrix.mul_smul, Matrix.smul_mul,
      ← h1]
  rw [h2, det_mul, det_mul, mul_right_comm, ← det_mul, hUU, det_one, one_mul, det_diagonal]

theorem sum_eigenvalues_sq {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) :
    ∑ k, hB.eigenvalues k ^ 2 = ∑ j, ∑ k, ‖B j k‖ ^ 2 := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  set Λ := diagonal (fun k => (hB.eigenvalues k : ℂ)) with hΛ
  have h1 : B = U * Λ * star U := by
    have := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have h2 : (B * B).trace = (Λ * Λ).trace := by
    conv_lhs => rw [h1]
    rw [show U * Λ * star U * (U * Λ * star U) = U * (Λ * (star U * U) * Λ * star U) by
      simp only [Matrix.mul_assoc], hUU, trace_mul_comm, Matrix.mul_one, Matrix.mul_assoc, hUU,
      Matrix.mul_one]
  have h3 : (B * B).trace = ((∑ j, ∑ k, ‖B j k‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => mul_self_entry hB j k
  have h4 : (Λ * Λ).trace = ((∑ k, hB.eigenvalues k ^ 2 : ℝ) : ℂ) := by
    rw [hΛ, diagonal_mul_diagonal, trace_diagonal, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [h3, h4] at h2
  exact_mod_cast h2.symm

theorem derivs_prod_one_add {ι : Type*} (s : Finset ι) (μ : ι → ℝ) :
    let f : Polynomial ℝ := ∏ k ∈ s, (1 + Polynomial.C (μ k) * Polynomial.X)
    f.eval 0 = 1 ∧ f.derivative.eval 0 = ∑ k ∈ s, μ k ∧
      f.derivative.derivative.eval 0 = (∑ k ∈ s, μ k) ^ 2 - ∑ k ∈ s, μ k ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, add_zero,
      zero_add, mul_one, zero_mul, mul_zero, h0, h1, h2]
    exact ⟨trivial, by ring, by ring⟩

/-- The second logarithmic derivative of a determinant at a point where the pencil is diagonal. -/
theorem gg_pencil {A : Fin n → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i, (A i).IsHermitian)
    {p : MvPolynomial (Fin n) ℝ}
    (hp : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A).det) (y ρ : Fin n → ℝ)
    (hρ : ∀ j, 0 < ρ j) (hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ))
    (i : Fin n) : gg p i y = ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) := by
  classical
  set S : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => (((√(ρ j))⁻¹ : ℝ) : ℂ) with hS
  set T : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => ((√(ρ j) : ℝ) : ℂ) with hT
  have hsq : ∀ j, 0 < √(ρ j) := fun j => Real.sqrt_pos.2 (hρ j)
  have hTS : T * S = 1 := by
    rw [hS, hT, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hsq j).ne', Complex.ofReal_one]
  have hST : S * T = 1 := mul_eq_one_comm.1 hTS
  have hTT : T * T = diagonal fun j => ((ρ j : ℝ) : ℂ) := by
    rw [hT, diagonal_mul_diagonal]; congr 1; funext j
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ j).le]
  have hSH : Sᴴ = S := by rw [hS, diagonal_conjTranspose]; congr 1; funext j; simp
  set B := S * A i * S with hBdef
  have hB : B.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hBdef, conjTranspose_mul, conjTranspose_mul, hSH, (hA i).eq, Matrix.mul_assoc]
  have hdet : ∀ t : ℝ, ((MvPolynomial.eval (fun j => y j + t * (Pi.single i 1 : Fin n → ℝ) j) p :
      ℝ) : ℂ) = ((∏ j, ρ j : ℝ) : ℂ) * ∏ k, (1 + (t : ℂ) * (hB.eigenvalues k : ℂ)) := by
    intro t
    rw [eval_real hp, ← det_one_add_smul hB]
    have h1 : ∑ l, ((y l + t * (Pi.single i 1 : Fin n → ℝ) l : ℝ) : ℂ) • A l =
        T * T + (t : ℂ) • A i := by
      rw [hTT, ← hR]
      simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · simp
    have h2 : T * T + (t : ℂ) • A i = T * (1 + (t : ℂ) • B) * T := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hBdef,
        show T * (S * A i * S) * T = (T * S) * A i * (S * T) by simp only [Matrix.mul_assoc],
        hTS, hST, Matrix.one_mul, Matrix.mul_one]
    rw [h1, h2, det_mul, det_mul, mul_right_comm, ← det_mul, hTT, det_diagonal]
    push_cast; ring
  have hline : line p y (Pi.single i 1) = Polynomial.C (∏ j, ρ j) *
      ∏ k, (1 + Polynomial.C (hB.eigenvalues k) * Polynomial.X) := by
    refine Polynomial.funext fun t => ?_
    rw [eval_line, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have := hdet t
    have h3 : ((∏ j, ρ j : ℝ) : ℂ) * ∏ k, (1 + (t : ℂ) * (hB.eigenvalues k : ℂ)) =
        (((∏ j, ρ j) * ∏ k, (1 + hB.eigenvalues k * t) : ℝ) : ℂ) := by
      push_cast; congr 1; exact Finset.prod_congr rfl fun k _ => by ring
    rw [h3] at this
    exact_mod_cast this
  obtain ⟨h0, h1, h2⟩ := derivs_prod_one_add Finset.univ hB.eigenvalues
  have hev : ∀ q : MvPolynomial (Fin n) ℝ,
      MvPolynomial.eval y q = (line q y (Pi.single i 1)).eval 0 := by
    intro q; rw [eval_line]; simp
  have hP : (∏ j, ρ j) ≠ 0 := (Finset.prod_pos fun j _ => hρ j).ne'
  have hgg : gg p i y = ∑ k, hB.eigenvalues k ^ 2 := by
    unfold gg lg
    rw [hev (MvPolynomial.pderiv i p), hev (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)),
      hev p]
    simp only [← TPos.eval_derivative_line_single]
    rw [hline]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [h0, h1, h2]
    field_simp
    ring
  rw [hgg, sum_eigenvalues_sq hB]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hBdef, hS, mul_diagonal, diagonal_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hsq j)).le,
    Real.norm_of_nonneg (inv_pos.2 (hsq k)).le, mul_pow, mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt (hρ j).le, Real.sq_sqrt (hρ k).le]
  field_simp

theorem gg_scale (p : MvPolynomial (Fin n) ℝ) {y : Fin n → ℝ} (i : Fin n) :
    gg (scale y p) i (fun _ => 1) = y i ^ 2 * gg p i y := by
  unfold gg lg
  rw [pderiv_scale, MvPolynomial.pderiv_C_mul, pderiv_scale]
  simp only [map_mul, MvPolynomial.eval_C, eval_scale, mul_one]
  ring

/-- The sum of squared entries is unitarily invariant. -/
theorem sum_sq_conj {A U : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hU : U * star U = 1) :
    ∑ j, ∑ k, ‖(star U * A * U) j k‖ ^ 2 = ∑ j, ∑ k, ‖A j k‖ ^ 2 := by
  have key : ∀ B : Matrix (Fin n) (Fin n) ℂ, B.IsHermitian →
      (B * B).trace = ((∑ j, ∑ k, ‖B j k‖ ^ 2 : ℝ) : ℂ) := by
    intro B hB
    rw [trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => mul_self_entry hB j k
  have h1 : (star U * A * U).IsHermitian := by
    simpa [star_eq_conjTranspose] using isHermitian_conjTranspose_mul_mul U hA
  have h2 : (star U * A * U * (star U * A * U)).trace = (A * A).trace := by
    rw [show star U * A * U * (star U * A * U) = star U * (A * (U * star U) * A * U) by
      simp only [Matrix.mul_assoc], hU, trace_mul_comm, Matrix.mul_one, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  rw [key _ h1, key _ hA] at h2
  exact_mod_cast h2

/-- The bound for positive definite tuples, with the variance written as `∑ ‖A_i‖² - 1`. -/
theorem posDef_bound {r : ℕ} (A : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hr : 1 ≤ r) (hA : ∀ i, (A i).PosDef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1) :
    ∃ a : ℝ, (pencil A).det.coeff (ones (r + 1)) = (a : ℂ) ∧
      ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp ((∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1) / 40) ≤ a := by
  obtain ⟨p, hp⟩ := exists_real A fun i => (hA i).isHermitian
  have hT := pencil_tpos hA (Nat.succ_pos r) hp
  obtain ⟨h1, h2⟩ := capacity r p hT ((∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1) / 40) (by
    intro y hy
    have hRp := comb_posDef hA y (fun i => (hy i).le) ⟨0, hy 0⟩
    set R := ∑ i, ((y i : ℝ) : ℂ) • A i with hRdef
    have hRH := hRp.isHermitian
    set U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
      (hRH.eigenvectorUnitary : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) with hU
    have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hRH.eigenvectorUnitary.2
    have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hRH.eigenvectorUnitary.2
    set ρ := hRH.eigenvalues with hρdef
    have hρ : ∀ j, 0 < ρ j := fun j => hRp.eigenvalues_pos j
    have hspec : R = U * diagonal (fun k => (ρ k : ℂ)) * star U := by
      have := hRH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    let A' : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := fun i => star U * A i * U
    have hA' : ∀ i, (A' i).PosSemidef := fun i => by
      simpa [A', star_eq_conjTranspose] using
        (hA i).posSemidef.conjTranspose_mul_mul_same U
    have ht' : ∀ i, (A' i).trace = 1 := fun i => by
      simp only [A']
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hUU', Matrix.mul_one, ht]
    have hcomb : ∀ z : Fin (r + 1) → ℂ, ∑ i, z i • A' i = star U * (∑ i, z i • A i) * U := by
      intro z
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [A']; rw [Matrix.mul_smul, Matrix.smul_mul]
    have hs' : ∑ i, A' i = 1 := by
      have := hcomb fun _ => 1
      simp only [one_smul] at this
      rw [this, hs, Matrix.mul_one, hUU]
    have hR' : ∑ i, ((y i : ℝ) : ℂ) • A' i = diagonal fun j => ((ρ j : ℝ) : ℂ) := by
      rw [hcomb, ← hRdef, hspec,
        show star U * (U * diagonal (fun k => (ρ k : ℂ)) * star U) * U =
          (star U * U) * diagonal (fun k => (ρ k : ℂ)) * (star U * U) by
          simp only [Matrix.mul_assoc], hUU, Matrix.one_mul, Matrix.mul_one]
    have hp' : MvPolynomial.map (algebraMap ℝ ℂ) p = (pencil A').det := by
      rw [hp]
      refine MvPolynomial.funext fun z => ?_
      rw [eval_pencil, eval_pencil, hcomb, det_mul, det_mul, mul_right_comm, ← det_mul, hUU,
        det_one, one_mul]
    have hcmp := compare_diag (Nat.succ_pos r) A' hA' ht' hs' y ρ hy hρ hR'
      (cc_ge (show 2 ≤ r + 1 by omega))
    have hUUe : UU (scale y p) =
        ∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A' i j k‖ ^ 2 / (ρ j * ρ k) - 1 := by
      unfold UU
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [gg_scale, gg_pencil (fun i => (hA' i).isHermitian) hp' y ρ hρ hR']
    have hev : MvPolynomial.eval y p = ∏ j, ρ j := by
      have := eval_real hp' y
      rw [hR', det_diagonal] at this
      exact_mod_cast this
    have hsq : ∑ i, ∑ j, ∑ k, ‖A' i j k‖ ^ 2 = ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => sum_sq_conj (hA i).isHermitian hUU'
    rw [hUUe, hev, Real.log_prod fun j _ => (hρ j).ne']
    rw [hsq] at hcmp
    linarith)
  refine ⟨p.coeff (ones (r + 1)), ?_, ?_⟩
  · rw [← hp, MvPolynomial.coeff_map]; rfl
  · have hf : (0 : ℝ) < ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) := by positivity
    rw [← Real.exp_log h1, ← Real.exp_log hf, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

end BapatGurvitsStability

/- BapatGurvitsStability.lean -/

/-!
# An exponential stability bound for Bapat's inequality on mixed discriminants

For `n ≥ 2` and positive semidefinite complex `n × n` matrices `A_1, …, A_n` of trace one with
`∑ A_i = I`, let `D` be the coefficient of `z_1 ⋯ z_n` in `det (∑ z_i A_i)`.  The theorem
`exponential_bound` says that `D` is real and

`D ≥ (n! / n^n) exp (∑_i ‖A_i - I / n‖_F² / 40)`.

See also `permanent_bound39` for the stronger diagonal case.

The proof follows `results/bapat-gurvits-stability/stability.md`: a capacity induction that
eliminates one variable at a time and carries the variance term with bounded constants, followed by
a comparison of the variance terms at the all-ones point and at an arbitrary positive point.  The
ternary determinantal representations used there are replaced by a proof that a sum of a convex
function over the roots of a hyperbolic family is convex (`Majorization`, `Roots`).

* `Line`, `Majorization`, `Stable`, `Roots`: stable forms, their real roots, convexity.
* `Local`, `Elimination`, `Step`: second-order data and the inequality for one elimination.
* `Capacity`: the induction on the number of variables.
* `Compare`, `Pencil`: determinants of positive definite tuples.
-/

namespace BapatGurvitsStability

/-- Complex `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The mixed discriminant of `A_1, …, A_n`: the coefficient of `z_1 ⋯ z_n` in
`det (∑ z_i A_i)`. -/
noncomputable def mixed {n : ℕ} (A : Fin n → Mat n) : ℂ :=
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
    Matrix.of fun j k => ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (A i j k)
  M.det.coeff (∑ i : Fin n, Finsupp.single i 1)

/-- The squared Frobenius distance `∑_i ‖A_i - I / n‖_F²`. -/
noncomputable def varianceSum {n : ℕ} (A : Fin n → Mat n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ‖A i j k - (1 : Mat n) j k / (n : ℂ)‖ ^ 2

open scoped ComplexOrder

theorem mixed_eq {n : ℕ} (A : Fin n → Mat n) : mixed A = (pencil A).det.coeff (ones n) := rfl

theorem varianceSum_eq {n : ℕ} (hn : 0 < n) (A : Fin n → Mat n) (hs : ∑ i, A i = 1) :
    varianceSum A = ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ∀ i j k, ‖A i j k - (1 : Mat n) j k / (n : ℂ)‖ ^ 2 =
      ‖A i j k‖ ^ 2 + if j = k then -(2 / n) * (A i j k).re + (1 / (n : ℝ)) ^ 2 else 0 := by
    intro i j k
    by_cases h : j = k
    · subst h
      rw [Matrix.one_apply_eq, if_pos rfl, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      have h1 : (1 : ℂ) / (n : ℂ) = ((1 / n : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [Matrix.one_apply_ne h, if_neg h, zero_div, sub_zero, add_zero]
  have s1 : ∑ i, ∑ j, (A i j j).re = n := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, (A i j j).re = 1 := by
      intro j
      have := congrFun (congrFun hs j) j
      rw [Matrix.sum_apply, Matrix.one_apply_eq] at this
      simpa using congrArg Complex.re this
    simp [this]
  unfold varianceSum
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, s1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The segment from `A_i` to `I / n`. -/
noncomputable def perturb {n : ℕ} (A : Fin n → Mat n) (s : ℝ) (i : Fin n) : Mat n :=
  ((1 - s : ℝ) : ℂ) • A i + ((s / n : ℝ) : ℂ) • (1 : Mat n)

theorem continuous_mixed_perturb {n : ℕ} (A : Fin n → Mat n) :
    Continuous fun s : ℝ => mixed (perturb A s) := by
  let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (Polynomial ℂ)) :=
    Matrix.of fun j k => ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C
      ((1 - Polynomial.X) * Polynomial.C (A i j k) +
        Polynomial.X * Polynomial.C ((1 : Mat n) j k / n))
  have h : ∀ s : ℝ, mixed (perturb A s) = (P.det.coeff (ones n)).eval (s : ℂ) := by
    intro s
    have h1 : pencil (perturb A s) =
        (MvPolynomial.map (Polynomial.evalRingHom (s : ℂ))).mapMatrix P := by
      ext1 j k
      simp only [pencil, P, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum,
        map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      simp [perturb]
      ring
    rw [mixed_eq, h1, ← RingHom.map_det, MvPolynomial.coeff_map]
    rfl
  simp_rw [h]
  exact (Polynomial.continuous _).comp Complex.continuous_ofReal

/-- **Exponential stability of Bapat's bound.**  For `n ≥ 2` and positive semidefinite `A_i` of
trace one with sum the identity, the mixed discriminant is real and at least
`(n! / n^n) exp (∑ ‖A_i - I / n‖_F² / 40)`. -/
theorem exponential_bound (n : ℕ) (hn : 2 ≤ n)
    (A : Fin n → Mat n) (hp : ∀ i, (A i).PosSemidef)
    (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1) :
    (mixed A).im = 0 ∧
      (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp (varianceSum A / 40) ≤ (mixed A).re := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hn0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : ∀ s : ℝ, ∑ i, perturb A s i = 1 := by
    intro s
    simp only [perturb]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul]
    have : ((1 - s : ℝ) : ℂ) + ((r + 1 : ℕ) : ℂ) * ((s / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) = 1 := by
      have h1 : (1 - s) + ((r + 1 : ℕ) : ℝ) * (s / ((r + 1 : ℕ) : ℝ)) = 1 := by field_simp; ring
      exact_mod_cast h1
    rw [this, one_smul]
  have key : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (mixed (perturb A s)).im = 0 ∧
      ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp (varianceSum (perturb A s) / 40) ≤ (mixed (perturb A s)).re := by
    intro s hs'
    have hpd : ∀ i, (perturb A s i).PosDef := fun i => by
      have h1 : (0 : ℝ) ≤ 1 - s := by linarith [hs'.2]
      have h2 : (0 : ℝ) < s / ((r + 1 : ℕ) : ℝ) := div_pos hs'.1 (by positivity)
      exact Matrix.PosDef.posSemidef_add ((hp i).smul (by exact_mod_cast h1))
        (Matrix.PosDef.one.smul (by exact_mod_cast h2))
    have htr : ∀ i, (perturb A s i).trace = 1 := fun i => by
      simp only [perturb]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ht, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      have h1 : (1 - s) * 1 + (s / ((r + 1 : ℕ) : ℝ)) * ((r + 1 : ℕ) : ℝ) = 1 := by
        field_simp; ring
      exact_mod_cast h1
    obtain ⟨a, ha, hb⟩ := posDef_bound (perturb A s) (by omega) hpd htr (hsum s)
    rw [mixed_eq, ha, varianceSum_eq (Nat.succ_pos r) _ (hsum s)]
    exact ⟨Complex.ofReal_im a, by rw [Complex.ofReal_re]; exact hb⟩
  have h0 : perturb A 0 = A := by funext i; simp [perturb]
  have hc := continuous_mixed_perturb A
  have hv : Continuous fun s : ℝ => varianceSum (perturb A s) := by
    unfold varianceSum perturb
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT zero_lt_one
  constructor
  · have h1 : Filter.Tendsto (fun s : ℝ => (mixed (perturb A s)).im) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (mixed (perturb A 0)).im) :=
      ((Complex.continuous_im.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [h0] at h1
    refine tendsto_nhds_unique (h1.congr' ?_) tendsto_const_nhds
    filter_upwards [hmem] with s hs' using (key s hs').1
  · have h1 : Filter.Tendsto (fun s : ℝ => (mixed (perturb A s)).re) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (mixed (perturb A 0)).re) :=
      ((Complex.continuous_re.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun s : ℝ => ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp (varianceSum (perturb A s) / 40)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
          Real.exp (varianceSum (perturb A 0) / 40))) :=
      ((continuous_const.mul (Real.continuous_exp.comp (hv.div_const 40))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [h0] at h1 h2
    refine le_of_tendsto_of_tendsto h2 h1 ?_
    filter_upwards [hmem] with s hs' using (key s hs').2

theorem sum_single_eq_ones {n : ℕ} (f : Fin n → Fin n) :
    ∑ j, Finsupp.single (f j) 1 = ones n ↔ Function.Bijective f := by
  constructor
  · intro h
    refine Finite.surjective_iff_bijective.1 fun i => ?_
    by_contra hcon
    have h1 := DFunLike.congr_fun h i
    rw [ones_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero fun j _ =>
      Finsupp.single_eq_of_ne fun hj => hcon ⟨j, hj.symm⟩] at h1
    exact zero_ne_one h1
  · intro h
    exact (Equiv.ofBijective f h).sum_comp fun i => Finsupp.single i 1

/-- The mixed discriminant of the diagonal matrices with the rows of `A` on the diagonal is the
permanent of `A`. -/
theorem mixed_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    mixed (fun i => Matrix.diagonal (A i)) = A.permanent := by
  classical
  have h1 : pencil (fun i => Matrix.diagonal (A i)) =
      Matrix.diagonal fun j => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i j) := by
    ext1 j k
    by_cases h : j = k
    · subst h; simp [pencil]
    · simp [pencil, h]
  have h2 : ∀ f : Fin n → Fin n,
      ∏ j, (MvPolynomial.X (f j) * MvPolynomial.C (A (f j) j) : MvPolynomial (Fin n) ℂ) =
        MvPolynomial.monomial (∑ j, Finsupp.single (f j) 1) (∏ j, A (f j) j) := by
    intro f
    rw [MvPolynomial.monomial_sum_prod]
    exact Finset.prod_congr rfl fun j _ => by
      rw [mul_comm, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  rw [mixed_eq, h1, Matrix.det_diagonal, Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  simp_rw [h2, MvPolynomial.coeff_monomial, sum_single_eq_ones]
  rw [← Finset.sum_filter, Fintype.piFinset_univ, Matrix.permanent]
  symm
  refine Finset.sum_bij (fun σ _ => ⇑σ) (fun σ _ => ?_) (fun a _ b _ h => DFunLike.coe_injective h)
    (fun f hf => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩
  · exact ⟨Equiv.ofBijective f (Finset.mem_filter.1 hf).2, Finset.mem_univ _, rfl⟩

/-- The permanent case: for a doubly stochastic real matrix `A` of order `n ≥ 2`,
`per A ≥ (n! / n^n) exp (∑ (A_{ij} - 1 / n)² / 40)`. -/
theorem permanent_bound (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp ((∑ i, ∑ j, (A i j - 1 / n) ^ 2) / 40) ≤
      A.permanent := by
  obtain ⟨h0, hrow, hcol⟩ := mem_doublyStochastic_iff_sum.1 hA
  let B : Matrix (Fin n) (Fin n) ℂ := fun i j => (A i j : ℂ)
  have h := (exponential_bound n hn (fun i => Matrix.diagonal (B i))
    (fun i => Matrix.PosSemidef.diagonal fun j => by
      have := h0 i j
      simp only [B, Pi.zero_apply]
      exact_mod_cast this)
    (fun i => by
      rw [Matrix.trace_diagonal]
      simp only [B]
      exact_mod_cast hrow i)
    (by
      ext j k
      rw [Matrix.sum_apply]
      by_cases hjk : j = k
      · subst hjk
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, B]
        exact_mod_cast hcol j
      · simp [hjk])).2
  have hv : varianceSum (fun i => Matrix.diagonal (B i)) = ∑ i, ∑ j, (A i j - 1 / n) ^ 2 := by
    unfold varianceSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · beta_reduce
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have : B i j - 1 / (n : ℂ) = ((A i j - 1 / n : ℝ) : ℂ) := by simp [B]
      rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hp : B.permanent = ((A.permanent : ℝ) : ℂ) := by
    simp only [Matrix.permanent, B]; push_cast; rfl
  rwa [hv, mixed_diagonal, hp, Complex.ofReal_re] at h

end BapatGurvitsStability
namespace BapatGurvitsStability
open Matrix
open scoped ComplexOrder MatrixOrder
variable {n : ℕ}

/-- The same rational minorant on the entire interval of positive ratios. -/
theorem log_barrier {z : ℝ} (hz1 : -1 < z) : 3 * z ^ 2 / (6 + 4 * z) ≤ z - Real.log (1 + z) := by
  rcases le_total 0 z with hz | hz
  · exact log_upper_nonneg hz
  let g : ℝ → ℝ := fun z => z - Real.log (1 + z) - 3 * z ^ 2 / (6 + 4 * z)
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt g (1 - 1 / (1 + x) -
      (3 * (2 * x) * (6 + 4 * x) - 3 * x ^ 2 * 4) / (6 + 4 * x) ^ 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun z : ℝ => 6 + 4 * z) 4 x := by
      simpa using ((hasDerivAt_id x).const_mul 4).const_add 6
    have h3 : HasDerivAt (fun z : ℝ => 3 * z ^ 2) (3 * (2 * x)) x := by
      simpa using ((hasDerivAt_id x).fun_pow 2).const_mul 3
    exact ((hasDerivAt_id x).fun_sub (h1.log (by linarith))).fun_sub
      (h3.fun_div h2 (by linarith))
  have hm : AntitoneOn g (Set.Ioc (-1) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ioc] at hx
      exact (hd x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hx
      rw [(hd x hx.1).deriv]
      have h1 : 0 < 1 + x := by linarith [hx.1]
      have h2 : 0 < 6 + 4 * x := by linarith [hx.1]
      have : 1 - 1 / (1 + x) - (3 * (2 * x) * (6 + 4 * x) - 3 * x ^ 2 * 4) / (6 + 4 * x) ^ 2 =
          4 * x ^ 3 / ((1 + x) * (6 + 4 * x) ^ 2) := by
        rw [eq_div_iff (mul_ne_zero h1.ne' (pow_ne_zero _ h2.ne')), sub_mul, sub_mul,
          ← mul_assoc (1 / (1 + x)), div_mul_cancel₀ _ h1.ne',
          mul_comm (1 + x) ((6 + 4 * x) ^ 2), ← mul_assoc (_ / (6 + 4 * x) ^ 2),
          div_mul_cancel₀ _ (pow_ne_zero _ h2.ne')]
        ring
      rw [this]
      have h3 : x ≤ 0 := hx.2.le
      exact div_nonpos_of_nonpos_of_nonneg (by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h3 (sq_nonneg x)]) (by positivity)
  have := hm ⟨hz1, hz⟩ ⟨by norm_num, le_rfl⟩ hz
  simp only [g] at this
  norm_num at this
  linarith

theorem ratio_abs {d : ℝ} (hd : 0 < d) (s : ℝ) :
    s * |d-1| - s^2 * (1 + 2*d) / 6 ≤ d - 1 - Real.log d := by
  have h := log_barrier (show -1 < d - 1 by linarith)
  rw [show 1 + (d-1) = d by ring] at h
  refine le_trans ?_ h
  rw [le_div_iff₀ (by linarith : 0 < 6 + 4 * (d - 1))]
  have e := sq_nonneg (3 * |d-1| - s * (1 + 2*d))
  rw [sub_sq, mul_pow, sq_abs] at e
  linarith only [e]

theorem ltwo_lone (u : Fin n → ℝ) (h : ∑ i, u i = 0) :
    2 * ∑ i, u i ^ 2 ≤ (∑ i, |u i|)^2 := by
  have aux (i : Fin n) : 2 * |u i| ≤ ∑ j, |u j| := by
    have hp := Finset.single_le_sum (f := fun j => |u j| + u j)
      (fun j _ => by linarith only [neg_le_abs (u j)]) (Finset.mem_univ i)
    have hm := Finset.single_le_sum (f := fun j => |u j| - u j)
      (fun j _ => sub_nonneg.mpr (le_abs_self _)) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib,h] at hp
    rw [Finset.sum_sub_distrib,h] at hm
    rcases le_total 0 (u i) with hi|hi
    · rw [abs_of_nonneg hi] at hp ⊢
      linarith
    · rw [abs_of_nonpos hi] at hm ⊢
      linarith
  rw [Finset.mul_sum, pow_two, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h' := mul_le_mul_of_nonneg_right (aux i) (abs_nonneg (u i))
  rw [mul_assoc, ← pow_two, sq_abs] at h'
  exact h'

theorem column_pinsker (p d : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    (h1 : ∑ i, p i = 1) (h2 : ∑ i, p i * d i = 1) :
    ∑ i, (p i * d i - p i)^2 ≤ ∑ i, p i * (d i - 1 - Real.log (d i)) := by
  let u : Fin n → ℝ := fun i => p i * d i - p i
  let s := ∑ i, |u i|
  have hl := ltwo_lone u (by simp only [u, Finset.sum_sub_distrib, h2, h1, sub_self])
  have hi (i : Fin n) : s*|u i| - s^2/6 * (p i + 2*(p i*d i)) ≤
      p i * (d i - 1 - Real.log (d i)) := by
    have e : |u i| = p i * |d i - 1| := by
      rw [← abs_of_nonneg (hp i), ← abs_mul]
      congr 1
      simp [u, mul_sub]
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left (ratio_abs (hd i) s) (hp i)]
  have hi' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, h1,h2] at hi'
  change (∑ i, (u i)^2) ≤ _
  change 2 * ∑ i, (u i)^2 ≤ s^2 at hl
  change s*s - s^2/6*(1 + 2*1) ≤ _ at hi'
  linarith

theorem compare_diagonal39 (hn : 0 < n) (A : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (hoff : ∀ i j k, j ≠ k → A i j k = 0)
    (y ρ : Fin n → ℝ) (hy : ∀ i, 0 < y i) (hρ : ∀ j, 0 < ρ j)
    (hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ)) {c : ℝ}
    (hc : 1 / 38 ≤ c) :
    ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1 ≤
      39 * (∑ j, Real.log (ρ j) - ∑ i, Real.log (y i) +
        c * (∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) - 1)) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let d : Fin n → Fin n → ℝ := fun i j => y i / ρ j
  have hd : ∀ i j, 0 < d i j := fun i j => div_pos (hy i) (hρ j)
  -- linear relations
  have s1 : ∀ j, ∑ i, (A i j j).re = 1 := by
    intro j
    have := congrFun (congrFun hs j) j
    rw [Matrix.sum_apply, one_apply_eq] at this
    simpa using congrArg Complex.re this
  have s2 : ∀ i, ∑ j, (A i j j).re = 1 := by
    intro i
    have := congrArg Complex.re (ht i)
    simpa [trace] using this
  have s3 : ∀ j, ∑ i, y i * (A i j j).re = ρ j := by
    intro j
    have := congrFun (congrFun hR j) j
    rw [Matrix.sum_apply, diagonal_apply_eq] at this
    simpa using congrArg Complex.re this
  have t1 : ∑ i, ∑ j, (A i j j).re = n := by simp [s2]
  have td : ∑ i, ∑ j, (A i j j).re * d i j = n := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, (A i j j).re * d i j = 1 := by
      intro j
      have e : ∀ i, (A i j j).re * d i j = y i * (A i j j).re / ρ j := fun i => by
        simp only [d]; ring
      simp_rw [e]
      rw [← Finset.sum_div, s3, div_self (hρ j).ne']
    simp [this]
  have tl : ∑ i, ∑ j, (A i j j).re * Real.log (d i j) =
      ∑ i, Real.log (y i) - ∑ j, Real.log (ρ j) := by
    have e : ∀ i j, (A i j j).re * Real.log (d i j) =
        (A i j j).re * Real.log (y i) - (A i j j).re * Real.log (ρ j) := fun i j => by
      simp only [d]; rw [Real.log_div (hy i).ne' (hρ j).ne']; ring
    simp_rw [e, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, s2, one_mul]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, s1, one_mul]
  -- quadratic sums
  set S11 := ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 with hS11
  set S1d := ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * d i j with hS1d
  set Sdd := ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * (d i j * d i k) with hSdd
  have hS1d' : ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * d i k = S1d := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [norm_symm (hA i).isHermitian]
  have hy2 : ∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) = Sdd := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [d]
    have := (hρ j).ne'
    have := (hρ k).ne'
    field_simp
  have expand : ∀ α β g : ℝ, ∑ i, (∑ j, ∑ k, ‖A i j k‖ ^ 2 * ((α + β * d i j) * (α + β * d i k)) +
      2 * g * ∑ j, (A i j j).re * (α + β * d i j) + n * g ^ 2) =
      α ^ 2 * S11 + 2 * α * β * S1d + β ^ 2 * Sdd + 2 * g * (α * n + β * n) + n * (n * g ^ 2) := by
    intro α β g
    have e1 : ∀ i j k, ‖A i j k‖ ^ 2 * ((α + β * d i j) * (α + β * d i k)) =
        α ^ 2 * ‖A i j k‖ ^ 2 + α * β * (‖A i j k‖ ^ 2 * d i j) +
          α * β * (‖A i j k‖ ^ 2 * d i k) + β ^ 2 * (‖A i j k‖ ^ 2 * (d i j * d i k)) :=
      fun i j k => by ring
    have e2 : ∀ i j, (A i j j).re * (α + β * d i j) =
        α * (A i j j).re + β * ((A i j j).re * d i j) := fun i j => by ring
    simp only [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum, hS1d', t1, td]
    rw [← hS11, ← hS1d, ← hSdd]
    simp
    ring
  have q1 : 0 ≤ Sdd - 1 := by
    have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      quad_nonneg (hA i) (fun j => 0 + 1 * d i j) (-(1 / n))
    rw [expand] at h
    have e : (0 : ℝ) ^ 2 * S11 + 2 * 0 * 1 * S1d + 1 ^ 2 * Sdd + 2 * -(1 / (n : ℝ)) *
        (0 * n + 1 * n) + n * (n * (-(1 / (n : ℝ))) ^ 2) = Sdd - 1 := by field_simp; ring
    rwa [e] at h
  have q2 : 0 ≤ S11 - 39 / 19 * S1d + 1521 / 1444 * Sdd - 1 / 1444 := by
    have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      quad_nonneg (hA i) (fun j => 1 + (-(39 / 38)) * d i j) (1 / (38 * n))
    rw [expand] at h
    have e : (1 : ℝ) ^ 2 * S11 + 2 * 1 * (-(39 / 38)) * S1d + (-(39 / 38)) ^ 2 * Sdd +
        2 * (1 / (38 * (n : ℝ))) * (1 * n + -(39 / 38) * n) + n * (n * (1 / (38 * (n : ℝ))) ^ 2) =
        S11 - 39 / 19 * S1d + 1521 / 1444 * Sdd - 1 / 1444 := by field_simp; ring
    rwa [e] at h
  have q3 : S11 - 2 * S1d + Sdd ≤ ∑ j, Real.log (ρ j) - ∑ i, Real.log (y i) := by
    have aux (j : Fin n) :
        ∑ i, ((A i j j).re * d i j - (A i j j).re)^2 ≤
        ∑ i, (A i j j).re * (d i j - 1 - Real.log (d i j)) := by
      refine column_pinsker _ _ (fun i => (Complex.nonneg_iff.mp (hA i).diag_nonneg).1)
        (fun i => hd i j) (s1 j) ?_
      have e : ∀ i, (A i j j).re * d i j = y i * (A i j j).re / ρ j := fun i => by
        simp only [d]; ring
      simp_rw [e]
      rw [← Finset.sum_div, s3, div_self (hρ j).ne']
    have e1 : ∀ i j, ((A i j j).re * d i j - (A i j j).re)^2 =
        ∑ k, (‖A i j k‖ ^ 2 - 2 * (‖A i j k‖ ^ 2 * d i j) +
          ‖A i j k‖ ^ 2 * (d i j * d i k)) := by
      intro i j
      rw [Finset.sum_eq_single j]
      · have eq : (A i j j).re = ‖A i j j‖ :=
          congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (hA i).diag_nonneg)
        rw [eq]; ring
      · intro k _ hk
        simp [hoff i j k (Ne.symm hk)]
      · simp
    have e2 : ∀ i j, (A i j j).re * (d i j - 1 - Real.log (d i j)) =
        (A i j j).re * d i j - (A i j j).re - (A i j j).re * Real.log (d i j) :=
      fun i j => by ring
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => aux j)
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j i =>
      (A i j j).re * (d i j - 1 - Real.log (d i j)))] at h
    simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      t1, td, tl] at h
    rw [← hS11, ← hS1d, ← hSdd] at h
    linarith
  rw [hy2]
  have q4 := mul_le_mul_of_nonneg_right hc q1
  linarith

theorem posDef_diagonal39 {r : ℕ} (A : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hr : 1 ≤ r) (hA : ∀ i, (A i).PosDef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (hoff : ∀ i j k, j ≠ k → A i j k = 0) :
    ∃ a : ℝ, (pencil A).det.coeff (ones (r + 1)) = (a : ℂ) ∧
      ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp ((∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1) / 39) ≤ a := by
  obtain ⟨p, hp⟩ := exists_real A fun i => (hA i).isHermitian
  have hT := pencil_tpos hA (Nat.succ_pos r) hp
  obtain ⟨h1, h2⟩ := capacity r p hT ((∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1) / 39) (by
    intro y hy
    let ρ := fun j => (∑ i, ((y i : ℝ) : ℂ) • A i) j j |>.re
    have hRp := comb_posDef hA y (fun i => (hy i).le) ⟨0, hy 0⟩
    have hρ : ∀ j, 0 < ρ j := fun j =>
      (Complex.pos_iff.mp (hRp.diag_pos (i := j))).1
    have hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ) := by
      ext1 j k
      by_cases hjk : j = k
      · subst k
        rw [diagonal_apply_eq]
        symm
        exact Complex.ext rfl (by simpa using
          (Complex.pos_iff.mp (hRp.diag_pos (i := j))).2)
      · rw [diagonal_apply_ne _ hjk, Matrix.sum_apply]
        simp [hoff _ _ _ hjk]
    have hcmp := compare_diagonal39 (Nat.succ_pos r) A (fun i => (hA i).posSemidef) ht hs
      hoff y ρ hy hρ hR
      (cc_ge (show 2 ≤ r + 1 by omega))
    have hUUe : UU (scale y p) =
        ∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) - 1 := by
      unfold UU
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [gg_scale, gg_pencil (fun i => (hA i).isHermitian) hp y ρ hρ hR]
    have hev : MvPolynomial.eval y p = ∏ j, ρ j := by
      have := eval_real hp y
      rw [hR, det_diagonal] at this
      exact_mod_cast this
    rw [hUUe, hev, Real.log_prod fun j _ => (hρ j).ne']
    linarith)
  refine ⟨p.coeff (ones (r + 1)), ?_, ?_⟩
  · rw [← hp, MvPolynomial.coeff_map]; rfl
  · have hf : (0 : ℝ) < ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) := by positivity
    rw [← Real.exp_log h1, ← Real.exp_log hf, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

theorem exponential_diagonal39 (n : ℕ) (hn : 2 ≤ n)
    (A : Fin n → Mat n) (hp : ∀ i, (A i).PosSemidef)
    (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (hoff : ∀ i j k, j ≠ k → A i j k = 0) :
    (mixed A).im = 0 ∧
      (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp (varianceSum A / 39) ≤ (mixed A).re := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hn0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : ∀ s : ℝ, ∑ i, perturb A s i = 1 := by
    intro s
    simp only [perturb]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul]
    have : ((1 - s : ℝ) : ℂ) + ((r + 1 : ℕ) : ℂ) * ((s / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) = 1 := by
      have h1 : (1 - s) + ((r + 1 : ℕ) : ℝ) * (s / ((r + 1 : ℕ) : ℝ)) = 1 := by field_simp; ring
      exact_mod_cast h1
    rw [this, one_smul]
  have key : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (mixed (perturb A s)).im = 0 ∧
      ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp (varianceSum (perturb A s) / 39) ≤ (mixed (perturb A s)).re := by
    intro s hs'
    have hpd : ∀ i, (perturb A s i).PosDef := fun i => by
      have h1 : (0 : ℝ) ≤ 1 - s := by linarith [hs'.2]
      have h2 : (0 : ℝ) < s / ((r + 1 : ℕ) : ℝ) := div_pos hs'.1 (by positivity)
      exact Matrix.PosDef.posSemidef_add ((hp i).smul (by exact_mod_cast h1))
        (Matrix.PosDef.one.smul (by exact_mod_cast h2))
    have htr : ∀ i, (perturb A s i).trace = 1 := fun i => by
      simp only [perturb]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ht, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      have h1 : (1 - s) * 1 + (s / ((r + 1 : ℕ) : ℝ)) * ((r + 1 : ℕ) : ℝ) = 1 := by
        field_simp; ring
      exact_mod_cast h1
    obtain ⟨a, ha, hb⟩ := posDef_diagonal39 (perturb A s) (by omega) hpd htr (hsum s)
      (fun i j k h => by simp [perturb, hoff i j k h, Matrix.one_apply_ne h])
    rw [mixed_eq, ha, varianceSum_eq (Nat.succ_pos r) _ (hsum s)]
    exact ⟨Complex.ofReal_im a, by rw [Complex.ofReal_re]; exact hb⟩
  have h0 : perturb A 0 = A := by funext i; simp [perturb]
  have hc := continuous_mixed_perturb A
  have hv : Continuous fun s : ℝ => varianceSum (perturb A s) := by
    unfold varianceSum perturb
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT zero_lt_one
  constructor
  · have h1 : Filter.Tendsto (fun s : ℝ => (mixed (perturb A s)).im) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (mixed (perturb A 0)).im) :=
      ((Complex.continuous_im.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [h0] at h1
    refine tendsto_nhds_unique (h1.congr' ?_) tendsto_const_nhds
    filter_upwards [hmem] with s hs' using (key s hs').1
  · have h1 : Filter.Tendsto (fun s : ℝ => (mixed (perturb A s)).re) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (mixed (perturb A 0)).re) :=
      ((Complex.continuous_re.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun s : ℝ => ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp (varianceSum (perturb A s) / 39)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
          Real.exp (varianceSum (perturb A 0) / 39))) :=
      ((continuous_const.mul (Real.continuous_exp.comp (hv.div_const 39))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [h0] at h1 h2
    refine le_of_tendsto_of_tendsto h2 h1 ?_
    filter_upwards [hmem] with s hs' using (key s hs').2

theorem permanent_bound39 (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp ((∑ i, ∑ j, (A i j - 1 / n) ^ 2) / 39) ≤
      A.permanent := by
  obtain ⟨h0, hrow, hcol⟩ := mem_doublyStochastic_iff_sum.1 hA
  let B : Matrix (Fin n) (Fin n) ℂ := fun i j => (A i j : ℂ)
  have h := (exponential_diagonal39 n hn (fun i => Matrix.diagonal (B i))
    (fun i => Matrix.PosSemidef.diagonal fun j => by
      have := h0 i j
      simp only [B, Pi.zero_apply]
      exact_mod_cast this)
    (fun i => by
      rw [Matrix.trace_diagonal]
      simp only [B]
      exact_mod_cast hrow i)
    (by
      ext j k
      rw [Matrix.sum_apply]
      by_cases hjk : j = k
      · subst hjk
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, B]
        exact_mod_cast hcol j
      · simp [hjk]) (fun i j k h => by simp [h])).2
  have hv : varianceSum (fun i => Matrix.diagonal (B i)) = ∑ i, ∑ j, (A i j - 1 / n) ^ 2 := by
    unfold varianceSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · beta_reduce
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have : B i j - 1 / (n : ℂ) = ((A i j - 1 / n : ℝ) : ℂ) := by simp [B]
      rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hp : B.permanent = ((A.permanent : ℝ) : ℂ) := by
    simp only [Matrix.permanent, B]; push_cast; rfl
  rwa [hv, mixed_diagonal, hp, Complex.ofReal_re] at h

end BapatGurvitsStability

set_option autoImplicit false

namespace OneSidedEstimation
noncomputable section
open Finset

def tax (D x : ℝ) := (x / (D - 2*x))^2

def price (D a b : ℝ) :=
  D * (D*(D+2*a) - 4*a*(D-2*b)) / ((D+2*a)^3*(D-2*b)^2)

def slope (D a b : ℝ) := -2*a*D/(D+2*a)^3 + 2*a*price D a b

def budget (D a b : ℝ) := a*b*(D^2+4*a*b)/((D-2*b)^2*(D+2*a)^2)

set_option maxHeartbeats 800000 in
/-- The quadratic touches at b and has double contact at -a. -/
theorem majorant (D a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hD : 2*b < D) (hx : x ≤ b) (hc : 4*a*(D-2*b) ≤ D*(D+2*a)) :
    tax D x ≤ budget D a b + slope D a b * x + price D a b * (x^2 - a*b) := by
  have hd : 0 < D := by linarith
  have hA : 0 < D+2*a := by positivity
  have hB : 0 < D-2*b := by linarith
  have hd2 : 0 < D - b*2 := by linarith
  have hT : 0 < D-2*x := by linarith
  rw [← sub_nonneg]
  have eq :
      budget D a b + slope D a b * x + price D a b * (x^2 - a*b) - tax D x =
      2*D*(x+a)^2*(b-x) *
        ((D*(D+2*a) - 4*a*(D-2*b))*(D-2*x) + D*(D+2*a)*(D-2*b)) /
        ((D+2*a)^3*(D-2*b)^2*(D-2*x)^2) := by
    unfold budget slope tax price
    field_simp
    ring
  rw [eq]
  have hr := sub_nonneg.mpr hc
  have hs := sub_nonneg.mpr hx
  positivity

/-- A variance cap or the saturated case of zero price. -/
theorem cappedTax {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (D a b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (h0 : ∑ i ∈ s, p i * x i = 0) (ha : 0 ≤ a) (hb : 0 < b)
    (hD : 2*b < D) (hx : ∀ i ∈ s, x i ≤ b) (hc : 4*a*(D-2*b) ≤ D*(D+2*a))
    (hv : (∑ i ∈ s, p i * (x i)^2) ≤ a*b ∨ D*(D+2*a) = 4*a*(D-2*b)) :
    (∑ i ∈ s, p i * tax D (x i)) ≤ budget D a b := by
  have hd : 0 < D := by linarith
  have hcost : price D a b * ((∑ i ∈ s, p i * (x i)^2) - a*b) ≤ 0 := by
    rcases hv with hv | hv
    · exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hc)) (by positivity))
        (sub_nonpos.mpr hv)
    · simp [price, hv]
  calc
    _ ≤ ∑ i ∈ s, (p i * budget D a b + slope D a b * (p i * x i) +
        price D a b * (p i * (x i)^2 - p i * (a*b))) := by
      refine sum_le_sum fun i hi => ?_
      exact (mul_le_mul_of_nonneg_left (majorant D a b (x i) ha hb hD (hx i hi) hc)
        (hp i hi)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum,
        sum_sub_distrib, ← sum_mul, h0, hm]
      linarith

theorem attained (D a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hD : 2*b < D) :
    a/(a+b)*tax D b + b/(a+b)*tax D (-a) = budget D a b := by
  have hd : 0 < D := by linarith
  have hB : 0 < D-2*b := by linarith
  have hd2 : 0 < D - b*2 := by linarith
  unfold tax budget
  rw [mul_neg, sub_neg_eq_add]
  field_simp
  ring

/-- A one-sided decoder of a bounded fiber must also pay for bias.
The slack quantifies the exact obstruction away from endpoint support. -/
theorem oneSided {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (m l u : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (hx : ∑ i ∈ s, p i * x i = m)
    (h : ∀ i ∈ s, l ≤ x i ∧ x i ≤ u) (hu : m < u) :
    let V := ∑ i ∈ s, p i * (x i - m)^2
    V + (V / (u-m))^2 ≤ ∑ i ∈ s, p i * (x i - l)^2 := by
  let V := ∑ i ∈ s, p i * (x i - m)^2
  have hV : 0 ≤ V := sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have hs : V ≤ (m-l)*(u-m) := by
    calc
      _ ≤ ∑ i ∈ s, (p i * ((m-l)*(u-m)) + (u+l-2*m)*(p i*x i - p i*m)) := by
        refine sum_le_sum fun i hi => ?_
        linarith only [mul_nonneg (hp i hi) (mul_nonneg (sub_nonneg.mpr (h i hi).1)
          (sub_nonneg.mpr (h i hi).2))]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ← sum_mul, hm, hx]; ring
  have he : ∑ i ∈ s, p i * (x i-l)^2 = V + (m-l)^2 := by
    calc
      _ = ∑ i ∈ s, (p i * (x i-m)^2 + p i*(m-l)^2 + 2*(m-l)*(p i*x i-p i*m)) := by
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ← sum_mul, hm, hx]
        unfold V
        ring
  rw [he]
  exact add_le_add_right (pow_le_pow_left₀ (div_nonneg hV (sub_nonneg.mpr hu.le))
    ((div_le_iff₀ (sub_pos.mpr hu)).mpr hs) 2) _

end
end OneSidedEstimation

namespace Erdos36Overlap
/-- Upper certificate for the restricted word. A and B denote aligned
products of nonnegative inward amplitudes at (15,18) and (15,19).
The lag and box hypotheses are verified separately in the report. -/
theorem cubic (e d g l u v w h A B : ℝ)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hg : 0 ≤ g) (hl : 0 ≤ l) (hA : 0 ≤ A)
    (k10 : d ≤ e*h) (k46 : g+h+3*l+2*d ≤ B)
    (k12 : g-u+v-h+d ≤ e*(g+l)) (k8 : u-w-l+d ≤ 0)
    (k3 : w+h+A+d ≤ v)
    (hu : B ≤ e*u) (hw : B ≤ e*w) (hbox : e*(u+v-e) ≤ A) :
    (2 + 14*e + e^2)*d ≤ e^3 := by
  have h1 : A + 3*d ≤ 2*l := by
    linarith [mul_le_mul_of_nonneg_right he1 (add_nonneg hg hl)]
  have h2 : (2+e)*h+(13+e)*d ≤ e^2 := by
    linarith only [k46, hu, hw, hbox, mul_le_mul_of_nonneg_left k3 he, h1, hg, hl,
      mul_nonneg he hA, hA]
  linarith only [mul_le_mul_of_nonneg_left h2 he,
    mul_le_mul_of_nonneg_left k10 (show 0 ≤ 2+e by positivity)]
end Erdos36Overlap

namespace OneSidedEstimation
open Finset

/-- Squared loss dual for a capped quotient with edge constraints.
The nonnegative cap variables also represent zero caps on goals.
The dual uses flow balance as an identity of linear functionals. -/
theorem lossGap {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (cost y : E → ℝ) (mass mean var cap h r z : V → ℝ)
    (flow : ∀ f : V → ℝ, (∑ i, mass i * r i * f i) =
      (∑ e, y e * (f (src e) - f (dst e))) + ∑ i, z i * f i) :
    (∑ i, mass i * (var i + (mean i - h i)^2)) -
      ((∑ i, mass i * (var i + 2*r i*mean i - (r i)^2)) -
        2*((∑ e, y e * cost e) + ∑ i, z i * cap i)) =
      (∑ i, mass i * (mean i - h i - r i)^2) +
        2*((∑ e, y e * (cost e - (h (src e) - h (dst e)))) +
          ∑ i, z i * (cap i - h i)) := by
  have point (i : V) :
      mass i * (var i + (mean i - h i)^2) =
      mass i * (var i + 2*r i*mean i - (r i)^2) +
        mass i * (mean i - h i - r i)^2 - 2 * (mass i * r i * h i) := by ring
  have ee : ∑ e, y e * (cost e - (h (src e) - h (dst e))) =
      (∑ e, y e * cost e) - ∑ e, y e * (h (src e) - h (dst e)) := by
    simp only [mul_sub, sum_sub_distrib]
  have cc : ∑ i, z i * (cap i - h i) = (∑ i, z i * cap i) - ∑ i, z i * h i := by
    simp only [mul_sub, sum_sub_distrib]
  simp_rw [point]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, flow h, ee, cc]
  ring

end OneSidedEstimation

namespace OneSidedEstimation

/-- Plug-in regret identity for a fixed evaluation quadratic.
The sign convention is C = minus the signal-error cross moment. -/
theorem plugInLoss (A B C x : ℝ) (D : ℝ) (he : D = A+B-2*C)
    (hd : 0 < D) (hx : 0 < D-2*x) :
    let R := fun g : ℝ => A - 2*(A-C)*g + D*g^2
    R ((A-(C+x))/(D-2*x)) - R ((A-C)/D) =
      (A-B)^2 / D * tax D x := by
  dsimp [tax]
  have ht : 0 < D-x*2 := by linarith
  field_simp
  rw [he]
  ring

end OneSidedEstimation

namespace PrimeSpectralBounds
open Finset
noncomputable section

private theorem small_remainders (n : ℕ) (hp : n.Prime) (hn : 3 < n) :
    n % 2 ≠ 0 ∧ n % 3 ≠ 0 := by
  constructor
  · intro he
    have h := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he)
    omega
  · intro he
    have h := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
    omega

/-- The gap estimate works on any strictly increasing prime subsequence above three. -/
theorem prime_step (a p q : ℕ) (ha : a.Prime) (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < a) (hap : a < p) (hpq : p < q) (x y : ℝ) :
    (7 + (p : ℝ)) * x^2 ≤ ((q : ℝ) * x - a * y)^2 + a * y^2 := by
  have ra := small_remainders a ha h3
  have rp := small_remainders p hp (by omega)
  have rq := small_remainders q hq (by omega)
  have gap : 8 + a + p ≤ 2 * q := by
    by_contra bad
    have h₁ : p = a + 2 := by omega
    have h₂ : q = a + 4 := by omega
    rcases show a % 3 = 1 ∨ a % 3 = 2 by omega with h | h
    · apply rp.2
      rw [h₁, Nat.add_mod, h]
    · apply rq.2
      rw [h₂, Nat.add_mod, h]
  have gap' : (8 : ℝ) + a + p ≤ 2 * q := by exact_mod_cast gap
  have hs := mul_le_mul_of_nonneg_right gap' (sq_nonneg x)
  have ht : 0 ≤ (a : ℝ) * (x - y)^2 := by positivity
  linarith only [hs, ht, sq_nonneg ((q : ℝ) * x - a * y - x)]

/-- Take p 0 to be the last head prime. The boundary payment is p 0 times
the endpoint square. Extending the vector by zero eliminates the terminal term. -/
theorem prime_tail (p : ℕ → ℕ) (hp : ∀ i, (p i).Prime) (h3 : 3 < p 0)
    (hinc : StrictMono p) (x : ℕ → ℝ) (m : ℕ) :
    7 * (∑ i ∈ range m, (x (i+1))^2) + (p m : ℝ) * (x m)^2 ≤
      (p 0 : ℝ) * (x 0)^2 +
      ∑ i ∈ range m, ((p (i+2) : ℝ) * x (i+1) - p i * x i)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ]
    have h := prime_step (p m) (p (m+1)) (p (m+2)) (hp m) (hp (m+1)) (hp (m+2))
      (lt_of_lt_of_le h3 (hinc.monotone (Nat.zero_le m)))
      (hinc (by omega)) (hinc (by omega)) (x (m+1)) (x m)
    linarith only [h, ih]

section Switch
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def signAtOrigin (x : G) : ℝ := 1 - if x = 0 then 2 else 0

theorem switched_sum (f : G → ℝ) :
    ∑ i, signAtOrigin i * f i = (∑ i, f i) - 2 * f 0 := by
  simp [signAtOrigin, sub_mul, ite_mul, sum_sub_distrib]

omit [DecidableEq G] in
private theorem translated_sum (f : G → ℝ) (i : G) :
    ∑ j, f (i+j) = ∑ j, f j := by
  exact Equiv.sum_comp (Equiv.addLeft i) f

/-- In particular this applies to every power that is an XOR convolution.
The coefficient of the zero-frequency sum vanishes exactly at cardinality four. -/
theorem switch_moment (f : G → ℝ) :
    (∑ i, ∑ j, signAtOrigin i * (signAtOrigin j * f (i+j))) =
      ((Fintype.card G : ℝ) - 4) * (∑ i, f i) + 4 * f 0 := by
  simp_rw [← mul_sum]
  rw [switched_sum]
  simp_rw [show ∀ i, (∑ j, signAtOrigin j * f (i+j)) = (∑ j, f j) - 2 * f i by
    intro i
    simpa only [add_zero, translated_sum] using (switched_sum fun j => f (i+j))]
  simp [sum_sub_distrib, ← mul_sum]
  ring

/-- Flipping the origin hits each real sign character at once. -/
theorem switch_visible (χ : G → ℝ) (h0 : χ 0 = 1)
    (hc : ∀ x y, χ (x+y) = χ x * χ y) (hn : 2 < Fintype.card G) :
    ∑ i, signAtOrigin i * χ i ≠ 0 := by
  rw [switched_sum, h0]
  by_cases h : ∀ x, χ x = 1
  · have h' : (2 : ℝ) < Fintype.card G := by exact_mod_cast hn
    simpa [h] using sub_ne_zero.mpr (ne_of_gt h')
  · push Not at h
    obtain ⟨x,hx⟩ := h
    have ht := translated_sum χ x
    simp_rw [hc, ← mul_sum] at ht
    have hz : (∑ i, χ i) = 0 := by
      by_contra hne
      apply hx
      exact mul_right_cancel₀ hne (ht.trans (one_mul _).symm)
    norm_num [hz]

/-- The switched character is an eigenvector with nonzero entry sum. -/
theorem switch_main (f χ : G → ℝ) (h0 : χ 0 = 1)
    (hc : ∀ x y, χ (x+y) = χ x * χ y) (hs : ∀ i, χ i * χ i = 1)
    (hn : 2 < Fintype.card G) :
    (∑ i, signAtOrigin i * χ i) ≠ 0 ∧
    ∀ i, ∑ j, (signAtOrigin i * f (i+j) * signAtOrigin j) * (signAtOrigin j * χ j) =
      (∑ j, f j * χ j) * (signAtOrigin i * χ i) := by
  refine ⟨switch_visible χ h0 hc hn, fun i => ?_⟩
  rw [← translated_sum (fun j => f j * χ j) i, sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  have hd : signAtOrigin j * signAtOrigin j = 1 := by
    unfold signAtOrigin
    split <;> norm_num
  rw [hc]
  calc
    _ = signAtOrigin i * f (i+j) * χ j * (signAtOrigin j * signAtOrigin j) := by ring
    _ = signAtOrigin i * f (i+j) * χ j * (χ i * χ i) := by rw [hd, hs]
    _ = _ := by ring

end Switch
end
end PrimeSpectralBounds

set_option autoImplicit false
namespace WalshPeak.Exchange
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X Y D : Matrix ι ι ℚ}

def t (X Y D : Matrix ι ι ℚ) (k j : ℕ) : ℚ :=
  trace (D * X^j * D * Y^(2*k-j))

def V (X Y D : Matrix ι ι ℚ) (k r : ℕ) : Matrix ι ι ℚ :=
  X^r * D * Y^(k-r)

def gap (A B : Matrix ι ι ℚ) : ℚ := trace ((A-B)ᵀ * (A-B))

omit [DecidableEq ι] in
lemma gap_nonneg (A B : Matrix ι ι ℚ) : 0 ≤ gap A B := by
  simp only [gap, trace, diag_apply, mul_apply, transpose_apply]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _

lemma cross (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D)
    {k r s : ℕ} (hr : r ≤ k) (hs : s ≤ k) :
    trace ((V X Y D k r)ᵀ * V X Y D k s) = t X Y D k (r+s) := by
  simp only [V, t, transpose_mul, transpose_pow, hD, hX, hY, Matrix.mul_assoc]
  rw [trace_mul_comm, pow_add, show 2*k-(r+s) = (k-s)+(k-r) by omega, pow_add]
  simp only [Matrix.mul_assoc]

lemma dist (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D)
    {k r s : ℕ} (hr : r ≤ k) (hs : s ≤ k) :
    gap (V X Y D k r) (V X Y D k s) =
    t X Y D k (2*r) - 2*t X Y D k (r+s) + t X Y D k (2*s) := by
  simp only [gap, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub,
    cross hX hY hD hr hr, cross hX hY hD hr hs, cross hX hY hD hs hr,
    cross hX hY hD hs hs, ← two_mul, Nat.add_comm s r]
  ring

private lemma grouped (f : ℕ → ℚ) (k : ℕ) :
    ∑ j ∈ range (2*k+1), f j =
      (∑ r ∈ range k, (f (2*r) + f (2*r+1))) + f (2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ _ (2*k+1), ih, sum_range_succ]
    ring

/-- Rational trace exchange, with the exact remainder in Frobenius squares. -/
theorem sumSquares (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D) (k : ℕ) :
    (2*(k:ℚ)+1) * (t X Y D k 0 + t X Y D k (2*k)) -
       2 * (∑ j ∈ range (2*k+1), t X Y D k j) =
    ∑ r ∈ range k, (gap (V X Y D k r) (V X Y D k (r+1)) +
      2 * ((r:ℚ)+1) * (k-r-1:ℚ) * gap (V X Y D k r) (V X Y D k (r+2))) := by
  let e := fun r => t X Y D k (2*r)
  let f := fun j : ℕ => (j:ℚ) * (k-j:ℚ)
  let G := fun r => 2 * (f r * e (r+1) - f (r+1) * e r) - 3*e r
  have hstep (r : ℕ) (hr : r ∈ range k) :
      gap (V X Y D k r) (V X Y D k (r+1)) +
      2 * ((r:ℚ)+1) * (k-r-1:ℚ) * gap (V X Y D k r) (V X Y D k (r+2)) =
      G (r+1) - G r - 2*(e r + t X Y D k (2*r+1)) := by
    have h := mem_range.mp hr
    rw [dist hX hY hD (by omega) (by omega), show r+(r+1) = 2*r+1 by omega]
    have aux : 2 * ((r:ℚ)+1) * (k-r-1:ℚ) * gap (V X Y D k r) (V X Y D k (r+2)) =
        2 * ((r:ℚ)+1) * (k-r-1:ℚ) * (e r - 2*e (r+1) + e (r+2)) := by
      by_cases h' : r+2 ≤ k
      · rw [dist hX hY hD (by omega) h', show r+(r+2) = 2*(r+1) by omega]
      · have hk : (k:ℚ) = r+1 := by exact_mod_cast (show k = r+1 by omega)
        rw [show (k-r-1:ℚ) = 0 by rw [hk]; ring, mul_zero, zero_mul, zero_mul]
    rw [aux]
    simp only [G, f, e, Nat.cast_add, Nat.cast_one]
    ring
  rw [sum_congr rfl hstep, sum_sub_distrib, sum_range_sub, ← mul_sum, grouped]
  simp only [G, f, e, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.mul_zero]
  ring

theorem traceExchange (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D) (k : ℕ) :
    2 * (∑ j ∈ range (2*k+1), t X Y D k j) ≤
      (2*(k:ℚ)+1) * (t X Y D k 0 + t X Y D k (2*k)) := by
  rw [← sub_nonneg, sumSquares hX hY hD]
  refine sum_nonneg fun r hr => add_nonneg (gap_nonneg _ _) (mul_nonneg ?_ (gap_nonneg _ _))
  have h : (r:ℚ)+1 ≤ k := by exact_mod_cast mem_range.mp hr
  exact mul_nonneg (by positivity) (by linarith)

end WalshPeak.Exchange

namespace WalshPeak.Exchange
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma flipBound {X Y D : Matrix ι ι ℚ} (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D)
    (h : X - Y = D + D) (k : ℕ) :
    trace (D * X^(2*k+1)) - trace (D * Y^(2*k+1)) ≤
    (2*(k:ℚ)+1) * (trace (D * D * X^(2*k)) + trace (D * D * Y^(2*k))) := by
  let F := fun j => trace (D * X^j * Y^(2*k+1-j))
  have hs (j) (hj : j ∈ range (2*k+1)) :
      F (j+1) - F j = 2*t X Y D k j := by
    have hj' := mem_range.mp hj
    calc
      _ = trace (D * X^j * (X-Y) * Y^(2*k-j)) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub]
        dsimp only [F]
        rw [pow_succ, show 2*k+1-(j+1) = 2*k-j by omega,
          show 2*k+1-j = 2*k-j+1 by omega, pow_succ' Y]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_add, Matrix.add_mul, trace_add, ← two_mul, t]
  have hsum : F (2*k+1) - F 0 = 2 * ∑ j ∈ range (2*k+1), t X Y D k j := by
    rw [← sum_range_sub F, Finset.mul_sum]
    exact sum_congr rfl hs
  simp only [F, Nat.sub_self, Nat.sub_zero, pow_zero, Matrix.mul_one] at hsum
  have hx : trace (D * X^(2*k) * D) = trace (D * D * X^(2*k)) :=
    trace_mul_cycle _ _ _
  have e := traceExchange hX hY hD k
  rw [← hsum] at e
  simpa only [t, Nat.sub_self, Nat.sub_zero, pow_zero, Matrix.mul_one, hx, add_comm]
    using e

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/-- Each coordinate flip is a permutation of the sample space. This covers
    independent signed translations, for which the square sum is N times I. -/
theorem finiteMomentStep (R : Ω → Matrix ι ι ℚ) (D : Γ → Ω → Matrix ι ι ℚ)
    (flip : Γ → Equiv.Perm Ω) (v : ℚ)
    (hd : ∀ i w, (D i w)ᵀ = D i w) (hr : ∀ w, ∑ i, D i w = R w)
    (hflip : ∀ i w, D i (flip i w) = -D i w)
    (hstep : ∀ i w, R w - R (flip i w) = D i w + D i w)
    (hsq : ∀ w, ∑ i, D i w * D i w = v • (1 : Matrix ι ι ℚ)) (k : ℕ) :
    ∑ w, trace (R w ^ (2*(k+1))) ≤ (2*(k:ℚ)+1)*v * ∑ w, trace (R w ^ (2*k)) := by
  have hsym (w) : (R w)ᵀ = R w := by
    rw [← hr w, transpose_sum]
    exact sum_congr rfl fun i _ => hd i w
  let a := fun i w => trace (D i w * R w ^ (2*k+1))
  let b := fun i w => trace (D i w * D i w * R w ^ (2*k))
  have hb (i w) : a i w + a i (flip i w) ≤
      (2*(k:ℚ)+1) * (b i w + b i (flip i w)) := by
    simp only [a, b, hflip, Matrix.neg_mul, Matrix.mul_neg, neg_neg, trace_neg,
      ← sub_eq_add_neg]
    exact flipBound (hsym w) (hsym (flip i w)) (hd i w) (hstep i w) k
  have hi (i) : ∑ w, a i w ≤ (2*(k:ℚ)+1) * ∑ w, b i w := by
    have h := sum_le_sum (s := univ) fun w _ => hb i w
    rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, Equiv.sum_comp (flip i) (a i),
      Equiv.sum_comp (flip i) (b i)] at h
    linarith
  have ha (w) : ∑ i, a i w = trace (R w ^ (2*(k+1))) := by
    dsimp only [a]
    rw [← trace_sum, ← Matrix.sum_mul, hr w, ← pow_succ', Nat.mul_succ]
  have hc (w) : ∑ i, b i w = v * trace (R w ^ (2*k)) := by
    dsimp only [b]
    rw [← trace_sum, ← Matrix.sum_mul, hsq w, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      smul_eq_mul]
  have e := sum_le_sum (s := univ) fun i _ => hi i
  rw [← Finset.mul_sum, sum_comm, sum_comm (s := (univ : Finset Γ))] at e
  simp_rw [ha, hc] at e
  rwa [← Finset.mul_sum, ← mul_assoc] at e

theorem finiteMomentBound (R : Ω → Matrix ι ι ℚ) (D : Γ → Ω → Matrix ι ι ℚ)
    (flip : Γ → Equiv.Perm Ω) (v : ℚ) (hv : 0 ≤ v)
    (hd : ∀ i w, (D i w)ᵀ = D i w) (hr : ∀ w, ∑ i, D i w = R w)
    (hflip : ∀ i w, D i (flip i w) = -D i w)
    (hstep : ∀ i w, R w - R (flip i w) = D i w + D i w)
    (hsq : ∀ w, ∑ i, D i w * D i w = v • (1 : Matrix ι ι ℚ)) (k : ℕ) :
    ∑ w, trace (R w ^ (2*k)) ≤
      (∏ j ∈ range k, (2*(j:ℚ)+1)*v) * (Fintype.card Ω * Fintype.card ι : ℚ) := by
  induction k with
  | zero => simp [trace_one]
  | succ k ih =>
    refine (finiteMomentStep R D flip v hd hr hflip hstep hsq k).trans ?_
    rw [prod_range_succ, mul_comm (∏ _j ∈ range k, _), mul_assoc ((2*(k:ℚ)+1)*v)]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

end WalshPeak.Exchange

set_option autoImplicit false
namespace WalshPeak
open Finset

/-- A count strictly above the previous level. -/
def hits {ι : Type*} (I : Finset ι) (s : ι → ℕ) (j : ℕ) : ℕ :=
  (I.filter fun i => j < s i).card

/-- Consecutive roots give a nonnegative polynomial on integer counts. -/
def pair (a n : ℕ) : ℚ :=
  ((a : ℚ) - n) * ((a : ℚ) + 1 - n) / (a * ((a : ℚ) + 1))

def upper (a L n : ℕ) : ℚ :=
  1 + (n - 1 : ℚ) * pair a n * ((L : ℚ) - n) / L

def lower (a b n : ℕ) : ℚ := 1 - pair a n * pair b n

lemma pair_nonneg (a n : ℕ) : 0 ≤ pair a n := by
  unfold pair
  apply div_nonneg _ (by positivity)
  rcases le_or_gt n a with h | h
  · have h' : (n : ℚ) ≤ a := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  · have h' : (a : ℚ) + 1 ≤ n := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

lemma pair_zero {a : ℕ} (ha : 0 < a) : pair a 0 = 1 := by
  simp only [pair, Nat.cast_zero, sub_zero]
  exact div_self (by positivity)

lemma upper_valid {a L n : ℕ} (ha : 0 < a) (hL : 0 < L) (hn : n ≤ L) :
    (if 0 < n then (1 : ℚ) else 0) ≤ upper a L n := by
  unfold upper
  by_cases hn' : 0 < n
  · rw [if_pos hn']
    have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn'
    have h2 : (n : ℚ) ≤ L := by exact_mod_cast hn
    exact le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (pair_nonneg a n)) (sub_nonneg.mpr h2))
      (by positivity))
  · have e : n = 0 := by omega
    simp [e, pair_zero ha, ne_of_gt hL]

lemma lower_valid {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    lower a b n ≤ (if 0 < n then (1 : ℚ) else 0) := by
  unfold lower
  by_cases hn : 0 < n
  · rw [if_pos hn]
    exact sub_le_self _ (mul_nonneg (pair_nonneg a n) (pair_nonneg b n))
  · have e : n = 0 := by omega
    simp [e, pair_zero ha, pair_zero hb]

variable {ι Ω : Type*}

/-- Finite layer sum for a nonnegative score, with arbitrary level spacings. -/
theorem layerSum (S : Finset Ω) (I : Finset ι) (s : Ω → ι → ℕ) (f : ℕ → ℚ)
    (hf : f 0 = 0) (d : ℕ) (hd : ∀ w ∈ S, I.sup (s w) ≤ d) :
    ∑ w ∈ S, f (I.sup (s w)) =
      ∑ j ∈ range d, (f (j + 1) - f j) *
        ∑ w ∈ S, if 0 < hits I (s w) j then (1 : ℚ) else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm (s := range d)]
  refine sum_congr rfl fun w hw => ?_
  have hzero (j : ℕ) : 0 < hits I (s w) j ↔ j < I.sup (s w) := by
    simp [hits, card_pos, nonempty_def]
  have he : (range d).filter (fun j => j < I.sup (s w)) = range (I.sup (s w)) := by
    ext j
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun h => lt_of_lt_of_le h (hd w hw)
  simp only [hzero, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, he, sum_range_sub, hf, sub_zero]

theorem peakMoment (S : Finset Ω) (I : Finset ι) (s : Ω → ι → ℕ) (f : ℕ → ℚ)
    (hf : f 0 = 0) (hm : Monotone f) (d : ℕ) (hd : ∀ w ∈ S, I.sup (s w) ≤ d)
    (a L : ℕ → ℕ) (ha : ∀ j ∈ range d, 0 < a j) (hL : ∀ j ∈ range d, 0 < L j)
    (hcap : ∀ j ∈ range d, ∀ w ∈ S, hits I (s w) j ≤ L j) :
    ∑ w ∈ S, f (I.sup (s w)) ≤
      ∑ j ∈ range d, (f (j + 1) - f j) *
        ∑ w ∈ S, upper (a j) (L j) (hits I (s w) j) := by
  rw [layerSum S I s f hf d hd]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (sum_le_sum fun w hw => upper_valid (ha j hj) (hL j hj) (hcap j hj w hw))
    (sub_nonneg.mpr (hm (Nat.le_succ j)))

/-- The transform of a vector in rational coordinates. -/
def transform (I : Finset ι) (H : ι → ι → ℚ) (x : ι → ℚ) (i : ι) : ℚ :=
  ∑ j ∈ I, H i j * x j

theorem parseval [DecidableEq ι] (I : Finset ι) (H : ι → ι → ℚ) (N : ℚ)
    (hh : ∀ j ∈ I, ∀ k ∈ I, ∑ i ∈ I, H i j * H i k = if j = k then N else 0)
    (x : ι → ℚ) : ∑ i ∈ I, (transform I H x i) ^ 2 = N * ∑ i ∈ I, x i ^ 2 := by
  simp only [transform, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  calc
    _ = ∑ k ∈ I, (∑ i ∈ I, H i j * H i k) * (x j * x k) := by
      refine sum_congr rfl fun k _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = ∑ k ∈ I, if j = k then N * (x j * x k) else 0 :=
      sum_congr rfl fun k hk => by rw [hh j hj k hk, ite_mul, zero_mul]
    _ = _ := by rw [sum_ite_eq, if_pos hj]

/-- Diagonal action, measured on any input. Column orthogonality is sufficient. -/
theorem diagonalBound [DecidableEq ι] (I : Finset ι) (H : ι → ι → ℚ) (N : ℚ) (hN : 0 < N)
    (hh : ∀ j ∈ I, ∀ k ∈ I, ∑ i ∈ I, H i j * H i k = if j = k then N else 0)
    (x y lam : ι → ℚ) (hdiag : ∀ i ∈ I, transform I H y i = lam i * transform I H x i)
    (M : ℚ) (hM : ∀ i ∈ I, lam i ^ 2 ≤ M) :
    ∑ i ∈ I, y i ^ 2 ≤ M * ∑ i ∈ I, x i ^ 2 := by
  apply le_of_mul_le_mul_left _ hN
  rw [← parseval I H N hh, mul_left_comm N M, ← parseval I H N hh, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [hdiag i hi, mul_pow]
  exact mul_le_mul_of_nonneg_right (hM i hi) (sq_nonneg _)

/-- Finite operator moment. Both input and output may depend on the sign sample.
    A nonzero maximizing Walsh row attains the squared norm ratio, without normalization. -/
theorem operatorMoment [DecidableEq ι] (S : Finset Ω) (I : Finset ι) (H : ι → ι → ℚ)
    (N : ℚ) (hN : 0 < N)
    (hh : ∀ j ∈ I, ∀ l ∈ I, ∑ i ∈ I, H i j * H i l = if j = l then N else 0)
    (x y lam : Ω → ι → ℚ)
    (hdiag : ∀ w ∈ S, ∀ i ∈ I, transform I H (y w) i = lam w i * transform I H (x w) i)
    (s : Ω → ι → ℕ) (v : ℕ → ℚ) (h0 : v 0 = 0) (hm : Monotone v)
    (hv : ∀ w ∈ S, ∀ i ∈ I, lam w i ^ 2 ≤ v (s w i))
    (d : ℕ) (hd : ∀ w ∈ S, I.sup (s w) ≤ d)
    (a L : ℕ → ℕ) (ha : ∀ j ∈ range d, 0 < a j) (hL : ∀ j ∈ range d, 0 < L j)
    (hcap : ∀ j ∈ range d, ∀ w ∈ S, hits I (s w) j ≤ L j)
    (k : ℕ) (hk : k ≠ 0) :
    ∑ w ∈ S, ((∑ i ∈ I, y w i ^ 2) / (∑ i ∈ I, x w i ^ 2)) ^ k ≤
      ∑ j ∈ range d, (v (j + 1) ^ k - v j ^ k) *
        ∑ w ∈ S, upper (a j) (L j) (hits I (s w) j) := by
  have hpos (i : ℕ) : 0 ≤ v i := h0 ▸ hm (Nat.zero_le i)
  refine le_trans ?_ (peakMoment S I s (fun j => v j ^ k) (by simp [h0, hk])
    (fun {i j} hij => pow_le_pow_left₀ (hpos i) (hm hij) k) d hd a L ha hL hcap)
  refine sum_le_sum fun w hw => pow_le_pow_left₀ (by positivity) ?_ k
  have hs : 0 ≤ ∑ i ∈ I, x w i ^ 2 := by positivity
  rcases hs.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hpos _
  · exact (div_le_iff₀ h).mpr (diagonalBound I H N hN hh (x w) (y w) (lam w) (hdiag w hw)
      _ (fun i hi => (hv w hw i hi).trans (hm (le_sup hi))))

/-- Four oriented sign rows forming an affine plane, together with a fifth row.
    Here u is the sum of the first four after pointwise multiplication by the
    sign sample, and z is the fifth after the same multiplication.
    The two alternatives are the two possible orientations of the plane. -/
theorem planeObstruction (I : Finset ι) (u z : ι → ℚ) (N : ℚ) (hN : 0 ≤ N)
    (hsize : (I.card : ℚ) = N)
    (hn : ∑ i ∈ I, u i ^ 2 = 4 * N) (ho : ∑ i ∈ I, u i * z i = 0)
    (hz : ∀ i ∈ I, z i ^ 2 = 1)
    (hp : (∀ i ∈ I, u i ^ 2 = 0 ∨ u i ^ 2 = 16) ∨ (∀ i ∈ I, u i ^ 2 = 4)) :
    (∑ i ∈ I, u i) ≤ 4 * N / 3 ∨ (∑ i ∈ I, z i) ≤ N / 3 := by
  rcases hp with h | h
  · left
    have e : 4 * (∑ i ∈ I, u i) ≤ ∑ i ∈ I, u i ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases h i hi with hu | hu <;> nlinarith [sq_nonneg (u i - 4)]
    linarith
  · have e : ∑ i ∈ I, (u i + 2 * z i) ≤ ∑ i ∈ I, (2 + u i * z i) := by
      refine sum_le_sum fun i hi => ?_
      have f : u i ≤ 2 := by nlinarith [h i hi, sq_nonneg (u i - 2)]
      have g : z i ≤ 1 := by nlinarith [hz i hi, sq_nonneg (z i - 1)]
      linarith [mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr g)]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ho, sum_const, nsmul_eq_mul, hsize] at e
    by_cases hsmall : (∑ i ∈ I, u i) ≤ 4 * N / 3
    · exact Or.inl hsmall
    · exact Or.inr (by linarith)

end WalshPeak

/-! The rational detector model for the single mark (1,3).
The formulas for the matrix and responses are input definitions.
These theorems make no assertion about analytic limits. -/
namespace Mark13
noncomputable section

def A (x : ℝ) : ℝ := (x + 2) / (2 * (x + 1))
def B (x : ℝ) : ℝ :=
  1/24 - 1/(12*(x+1)) - 1/(8*(x+1)*(x+3))
def response (t x : ℝ) : ℝ := (1-t)*A x - t*B x
def D (x y : ℝ) : ℝ := 1/12 + A x * A y + x*y/(6*(x+(y-1)))
def mixed (x : ℝ) : ℝ :=
  -53/53760 - 57/(5120*(x+1)) + 1/(48*(x+3)) +
    1/(128*(x+4)) - 1/(128*(x+5)) - 1/(960*(x+6))
def projection (f : ℝ → ℝ) : ℝ :=
  -f 1/48 + f 2/32 - f 4/96 - 3*f 5/1280 + f 6/640 + f 7/6720

set_option maxHeartbeats 1000000 in
/-- A single linear combination works for *every* positive degree. -/
theorem all_rows (x : ℝ) (hx : 0 < x) : mixed x = projection (D x) := by
  unfold projection mixed D A
  norm_num
  field_simp
  ring

theorem norm_residual :
    529/25804800 - projection mixed = 4426027/619934515200 := by
  norm_num [projection, mixed]

theorem response_residual (t : ℝ) :
    (1-t)*(-11/7680) - t*(31/114688) - projection (response t) =
      -41*t/7372800 := by
  unfold projection response A B
  ring

/-- Ordinary columns already fit the unmarked response. -/
theorem ordinary_rows (t x : ℝ) (hx : 0 < x) :
    response t x = (4/3-349*t/360)*D x 1 + (181*t/4320-4/9)*D x 2 +
      t/32*D x 4 := by
  unfold response D A B
  norm_num
  field_simp
  ring

def score (t z : ℝ) : ℝ :=
  19/27 + 991*t/3240 - 1864813*t^2/21772800 -
    2*41*t*z/7372800 - 4426027*z^2/619934515200

theorem score_gap (t z : ℝ) :
    128987643609263/132052724446327 - score t z =
      4426027/619934515200 * (z + 3447444*t/4426027)^2 +
      132052724446327/1541872010649600 *
        (t - 235801722616320/132052724446327)^2 := by
  unfold score
  ring

theorem score_max :
    (∀ t z : ℝ, score t z ≤ 128987643609263/132052724446327) ∧
    score (235801722616320/132052724446327) (-183666578135040/132052724446327) =
      128987643609263/132052724446327 ∧
    (4061265542324/4157771773255 : ℝ) < 128987643609263/132052724446327 := by
  refine ⟨fun t z => ?_, ?_, ?_⟩
  · apply sub_nonneg.mp
    rw [score_gap]
    positivity
  · norm_num [score]
  · norm_num

end
end Mark13

open MeasureTheory

namespace Mark13
noncomputable section

/-- Inner marked integrals with remaining length a and mark v^3. -/
def first (a : ℝ) := ∫ v in 0..a, v^3 * (a-v)
def second (a : ℝ) := ∫ v in 0..a, v^4 * (a-v)
def shift (a : ℝ) := second a / 2 - ∫ z in 0..a, first z

theorem first_eval (a : ℝ) : first a = a^5/20 := by
  have h : (fun v : ℝ => v^3 * (a-v)) = (fun v => a*v^3 - v^4) := by
    funext v
    ring
  unfold first
  rw [h]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem second_eval (a : ℝ) : second a = a^6/30 := by
  have h : (fun v : ℝ => v^4 * (a-v)) = (fun v => a*v^4 - v^5) := by
    funext v
    ring
  unfold second
  rw [h]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem shift_eval (a : ℝ) : shift a = a^6/120 := by
  unfold shift
  simp only [second_eval, first_eval, div_eq_mul_inv, intervalIntegral.integral_mul_const,
    integral_pow]
  norm_num
  ring

theorem constant_integral : shift (1/2) - first (1/2) = -11/7680 := by
  norm_num [shift_eval, first_eval]

/-- Evaluation after splitting the triangular hat into the empty and singleton terms. -/
theorem hat_integral :
    (∫ x in (0:ℝ)..1, (1-x)*((x-1)*first (1/2)+shift (1/2))) +
    (∫ x in (0:ℝ)..1/2, (1-x)*(x^3*((1/2-x)/2+(1/2-x)^2/2)
      + first (1/2-x) - shift (1/2-x))) = 31/114688 := by
  have a : (fun x : ℝ => (1-x)*((x-1)*first (1/2)+shift (1/2))) =
      (fun x => (-11/7680) + (23/7680)*x^1 + (-1/640)*x^2) := by
    funext x
    rw [first_eval, shift_eval]
    ring
  have b : (fun x : ℝ => (1-x)*(x^3*((1/2-x)/2+(1/2-x)^2/2)
      + first (1/2-x) - shift (1/2-x))) =
      (fun x => 11/7680 + (-119/7680)*x^1 + (11/160)*x^2 +
        (83/384)*x^3 + (-113/96)*x^4 + (221/160)*x^5 + (-29/60)*x^6 + (1/120)*x^7) := by
    funext x
    rw [first_eval, shift_eval]
    ring
  rw [a,b]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
     intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  norm_num

end
end Mark13
