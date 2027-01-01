import Theorems.PerfectPowers

/-!
# Pillai's conjecture in the form stated by Formal Conjectures

`Catalan.pillais_conjecture` in Formal Conjectures (commit b160bce, marked `research open`
there and listed in its `FC100OpenSet2`) is the statement below, copied. It follows from `Theorems.pillai` of lsernau/abc-lean by renaming the two
exponents. Formal Conjectures writes the equation with truncated subtraction on `ℕ`; because
`c > 0` this is the same as `a * x ^ n = b * y ^ m + c`.

Exactly as strong as `Theorems.pillai`. Nothing here audits that theorem.
-/

namespace PostAbc

/-- The statement of `Catalan.pillais_conjecture`, relative to upstream `Theorems.pillai`. -/
theorem fc_pillais_conjecture (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x^n - b * y^m = c }.Finite := by
  refine ((Theorems.pillai ha hb hc).image
    (fun t : ℕ × ℕ × ℕ × ℕ => (t.1, t.2.1, t.2.2.2, t.2.2.1))).subset ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hmn, h⟩
  refine ⟨(x, y, n, m), ⟨hx, hy, hn, hm, ?_, ?_⟩, rfl⟩
  · intro h2
    apply hmn
    have h3 := Prod.mk.inj h2
    exact Prod.ext h3.2 h3.1
  · generalize a * x ^ n = u at h
    generalize b * y ^ m = v at h
    omega

end PostAbc

#print axioms PostAbc.fc_pillais_conjecture
