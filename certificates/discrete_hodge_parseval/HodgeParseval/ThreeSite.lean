import HodgeParseval.Decomposition

/-!
# Three sites: the general identity recovers the constant `1 / 12`

With three sites there is one triangle, and `P K P` is a quarter turn of the plane of
vectors with zero total, scaled by the curl.
-/

namespace HodgeParseval

theorem sum_three (f : Fin 3 → Rat) : sum f = f 0 + f 1 + f 2 := by
  show f 0 + (f 1 + (f 2 + 0)) = _
  grind

theorem fin_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have := i.isLt; simp only [Fin.ext_iff]; show i.val = 0 ∨ i.val = 1 ∨ i.val = 2; omega

/-- With three sites every entry of `P K P` is a signed third of the one triangle sum. -/
theorem tangentPart_three {K : Mat 3} (hK : IsSkew K) :
    tangentPart K 0 0 = 0 ∧ tangentPart K 1 1 = 0 ∧ tangentPart K 2 2 = 0 ∧
    tangentPart K 0 1 = cycleSum K 0 1 2 / 3 ∧ tangentPart K 1 0 = -(cycleSum K 0 1 2 / 3) ∧
    tangentPart K 1 2 = cycleSum K 0 1 2 / 3 ∧ tangentPart K 2 1 = -(cycleSum K 0 1 2 / 3) ∧
    tangentPart K 2 0 = cycleSum K 0 1 2 / 3 ∧ tangentPart K 0 2 = -(cycleSum K 0 1 2 / 3) := by
  have h00 := hK 0 0; have h11 := hK 1 1; have h22 := hK 2 2
  have h01 := hK 0 1; have h12 := hK 1 2; have h20 := hK 2 0
  have h3 : ((3 : Nat) : Rat) = 3 := rfl
  simp only [tangentPart_eq hK, cycleSum, rowSum, sum_three, h3]
  generalize K 0 0 = a00 at *; generalize K 1 1 = a11 at *; generalize K 2 2 = a22 at *
  generalize K 0 1 = a01 at *; generalize K 1 0 = a10 at *; generalize K 1 2 = a12 at *
  generalize K 2 1 = a21 at *; generalize K 2 0 = a20 at *; generalize K 0 2 = a02 at *
  grind

/-- Three sites, triangle sum form: `‖P K P‖² = (2/3) ω²`. -/
theorem frob_three {K : Mat 3} (hK : IsSkew K) :
    frob (tangentPart K) (tangentPart K) = 2 / 3 * cycleSum K 0 1 2 ^ 2 := by
  obtain ⟨a, b, c, d, e, f, g, h, i⟩ := tangentPart_three hK
  unfold frob; simp only [sum_three]; rw [a, b, c, d, e, f, g, h, i]; grind

/-- Three sites, applying `P K P` twice to a vector with zero total. -/
theorem square_three {K : Mat 3} (hK : IsSkew K) (v : Vec 3) (hv : sum v = 0) (i : Fin 3) :
    act (tangentPart K) (act (tangentPart K) v) i =
      -(1 / 3) * cycleSum K 0 1 2 ^ 2 * v i := by
  obtain ⟨a, b, c, d, e, f, g, h, k⟩ := tangentPart_three hK
  rw [sum_three] at hv
  have hv0 : v 0 = -v 1 - v 2 := by grind
  rcases fin_three i with e' | e' | e' <;> subst e' <;> unfold act <;>
    simp only [sum_three] <;> rw [a, b, c, d, e, f, g, h, k, hv0] <;> clear hv hv0 <;>
    generalize v 1 = x <;> generalize v 2 = y <;> generalize cycleSum K 0 1 2 = w <;> grind

/-- **Recovered constant.** For the skew half of any matrix, the square is `-(1/12) ω²`. -/
theorem square_three_curl (A : Mat 3) (v : Vec 3) (hv : sum v = 0) (i : Fin 3) :
    act (tangentPart (skewHalf A)) (act (tangentPart (skewHalf A)) v) i =
      -(1 / 12) * curl A 0 1 2 ^ 2 * v i := by
  rw [square_three (skewHalf_skew A) v hv, ← curl_skewHalf, curl_skew (skewHalf_skew A)]; grind

/-- The same constant read from the energy identity: the turning rate squared is
`‖P K P‖² / 2`, which is `ω² / 12`. -/
theorem rate_three (A : Mat 3) :
    frob (tangentPart (skewHalf A)) (tangentPart (skewHalf A)) / 2 =
      1 / 12 * curl A 0 1 2 ^ 2 := by
  rw [frob_three (skewHalf_skew A), ← curl_skewHalf, curl_skew (skewHalf_skew A)]; grind

/-- The energy of the one triangle, counted over its six ordered copies. -/
theorem tripleEnergy_three (A : Mat 3) : tripleEnergy (curl A) = 6 * curl A 0 1 2 ^ 2 := by
  have h := parseval_general_half A
  have h3 : ((3 : Nat) : Rat) = 3 := rfl
  rw [h, h3, frob_three (skewHalf_skew A), ← curl_skewHalf, curl_skew (skewHalf_skew A)]; grind

end HodgeParseval
