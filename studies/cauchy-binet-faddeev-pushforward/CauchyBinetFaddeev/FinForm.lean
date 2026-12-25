import CauchyBinetFaddeev.CauchyBinet
import CauchyBinetFaddeev.Faddeev
import CauchyBinetFaddeev.Resolvent
import CauchyBinetFaddeev.Positivity
import CauchyBinetFaddeev.Chirality
import Mathlib.Basic.Real.Basic

/-!
# The main statements for `N` points in dimension `d`

The theorems are proved for arbitrary finite index types. These `example`s restate them with
`Fin N` and `Fin d`, where `u j` is the `j`-th point.
-/

namespace CauchyBinetFaddeev

open Matrix Polynomial Finset

section CommRing

variable {R : Type*} [CommRing R] {N d : ℕ} (w : Fin N → R) (u : Matrix (Fin N) (Fin d) R)
  (S : Matrix (Fin d) (Fin d) R)

example (p : ℕ) :
    (det (1 + (X : R[X]) • (∑ j, w j • vecMulVec (u j) (u j)).map C)).coeff p =
      ∑ I ∈ univ.powersetCard p, (∏ i ∈ I, w i) * det (of fun a b : I => u a ⬝ᵥ u b) :=
  weighted_cauchy_binet_charpoly w u p

example (p : ℕ) :
    ∑ i : Fin p → Fin N, (∏ a, w (i a)) * det (of fun a b => u (i a) ⬝ᵥ u (i b)) =
      (p.factorial : R) *
        (det (1 + (X : R[X]) • (∑ j, w j • vecMulVec (u j) (u j)).map C)).coeff p :=
  ordered_tuple_pushforward w u p

example (p : ℕ) (hp : d < p) :
    ∑ i : Fin p → Fin N, (∏ a, w (i a)) * det (of fun a b => u (i a) ⬝ᵥ u (i b)) = 0 :=
  (pushforward_vanishes_above_dim w u (by simpa using hp)).2

example : adjugate (1 + (X : R[X]) • S.map C) =
    ∑ m ∈ range d, (X : R[X]) ^ m • (faddeevB S m).map C := by
  simpa using adjugate_one_add_X_smul S

example : faddeevB S d = 0 := by simpa using cayley_hamilton_termination S

example (m : ℕ) (h1 : 1 ≤ m) (_ : m ≤ d) :
    (m : R) * (det (1 + (X : R[X]) • S.map C)).coeff m = trace (S * faddeevB S (m - 1)) :=
  faddeev_leverrier_trace_recurrence S h1

end CommRing

example {K : Type*} [Field K] {d : ℕ} (S : Matrix (Fin d) (Fin d) K) (t : K) (x : Fin d → K)
    (h : IsUnit (1 + t • S)) :
    det (1 + t • S) * (x ⬝ᵥ (1 + t • S)⁻¹ *ᵥ x) =
      ∑ m ∈ range d, t ^ m * (x ⬝ᵥ faddeevB S m *ᵥ x) := by
  simpa using thomson_schur_quadratic_resolvent S t x h

example {N d : ℕ} (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j) (u : Matrix (Fin N) (Fin d) ℝ) (p : ℕ) :
    0 ≤ (det (1 + (X : ℝ[X]) • (∑ j, w j • vecMulVec (u j) (u j)).map C)).coeff p :=
  (weighted_gram_pushforward_nonneg hw u p).2

example {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hM : RightCovariant M) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (hdet : det Q = -1)
    {Y : Matrix (Fin N) (Fin d) ℝ} (hY : det (M Y) ≠ 0) :
    Y * Qᵀ * (Y * Qᵀ)ᵀ = Y * Yᵀ ∧ det (M (Y * Qᵀ)) ≠ det (M Y) :=
  det_separates_mirror_image two_ne_zero (.inl hM) hQ hdet hY

end CauchyBinetFaddeev
