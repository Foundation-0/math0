/-!
# Bivariate polynomials over `Int` (Pure `Init`)

A polynomial is a list of terms `(coeff, xexp, yexp)` representing
`Σ coeff * X^xexp * Y^yexp`.  The representation is unnormalised.  `combineLikeTerms`
produces a canonical form (distinct exponent pairs, nonzero coefficients) used for
the zero test; `eval_combineLikeTerms` proves it preserves evaluation, so a zero
canonical form implies the polynomial evaluates to zero everywhere.

`combineLikeTerms` uses structural recursion (`List.foldl` + `insertTerm`) so that
`decide` can evaluate it on concrete instances.
-/

namespace Poly

/-- A bivariate polynomial over `Int`: list of `(coeff, xexp, yexp)`. -/
abbrev Poly := List (Int × Nat × Nat)

/-- Evaluate at an integer point. -/
def eval (p : Poly) (x y : Int) : Int :=
  (p.map (λ t => t.1 * x ^ t.2.1 * y ^ t.2.2)).sum

/-- Addition (unnormalised: concatenation). -/
def padd (p q : Poly) : Poly := p ++ q

/-- Scalar multiplication. -/
def psmul (c : Int) (p : Poly) : Poly :=
  p.map (λ t => (c * t.1, t.2.1, t.2.2))

/-- Multiplication (unnormalised, structural recursion on the first argument). -/
def pmul : Poly → Poly → Poly
  | [], _ => []
  | t1 :: rest, q =>
    q.map (λ t2 => (t1.1 * t2.1, t1.2.1 + t2.2.1, t1.2.2 + t2.2.2)) ++ pmul rest q

/-- Power by repeated multiplication. -/
def ppow (p : Poly) : Nat → Poly
  | 0 => [(1, 0, 0)]
  | n + 1 => pmul p (ppow p n)

/-- Substitution: `F(G, H)` — replace `X` by `G` and `Y` by `H` in `F`. -/
def pcompose : Poly → Poly → Poly → Poly
  | [], _, _ => []
  | t :: rest, G, H =>
    psmul t.1 (pmul (ppow G t.2.1) (ppow H t.2.2)) ++ pcompose rest G H

/-- The linear polynomial `a*X + b*Y + c`. -/
def linPoly (a b c : Int) : Poly := [(a, 1, 0), (b, 0, 1), (c, 0, 0)]

/-- The Pell polynomial `X^2 - D*Y^2 - N`. -/
def pellPoly (D N : Int) : Poly := [(1, 2, 0), (-D, 0, 2), (-N, 0, 0)]

/-! ### Evaluation lemmas -/

/-- Power addition law for integer bases. -/
theorem pow_add_int (x : Int) (i j : Nat) : x ^ (i + j) = x ^ i * x ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ]
    grind

theorem eval_nil (x y : Int) : eval [] x y = 0 := by
  simp [eval]

theorem eval_cons (t : Int × Nat × Nat) (p : Poly) (x y : Int) :
    eval (t :: p) x y = t.1 * x ^ t.2.1 * y ^ t.2.2 + eval p x y := by
  simp [eval]

theorem eval_append (p q : Poly) (x y : Int) :
    eval (p ++ q) x y = eval p x y + eval q x y := by
  simp only [eval, List.map_append, List.sum_append]

theorem eval_padd (p q : Poly) (x y : Int) :
    eval (padd p q) x y = eval p x y + eval q x y :=
  eval_append p q x y

theorem eval_psmul (c : Int) (p : Poly) (x y : Int) :
    eval (psmul c p) x y = c * eval p x y := by
  induction p with
  | nil => simp [psmul, eval_nil]
  | cons t p ih =>
    simp only [psmul, List.map_cons, eval_cons]
    have h := ih
    simp only [psmul] at h
    rw [h]
    grind

/-- Evaluation of a scaled/shifted map over the second argument of `pmul`. -/
theorem eval_map_shift (q : Poly) (c : Int) (i j : Nat) (x y : Int) :
    eval (q.map (λ t2 => (c * t2.1, i + t2.2.1, j + t2.2.2))) x y =
    (c * x ^ i * y ^ j) * eval q x y := by
  induction q with
  | nil => simp [eval_nil]
  | cons t q ih =>
    simp only [List.map_cons, eval_cons, ih]
    rw [pow_add_int x i t.2.1, pow_add_int y j t.2.2]
    grind

theorem eval_pmul (p q : Poly) (x y : Int) :
    eval (pmul p q) x y = eval p x y * eval q x y := by
  induction p with
  | nil => simp [pmul, eval_nil]
  | cons t p ih =>
    simp only [pmul, eval_append, eval_cons, ih, eval_map_shift]
    grind

theorem eval_ppow (p : Poly) (n : Nat) (x y : Int) :
    eval (ppow p n) x y = (eval p x y) ^ n := by
  induction n with
  | zero => simp [ppow, eval_nil, eval_cons]
  | succ n ih =>
    simp only [ppow, eval_pmul, ih]
    grind

theorem eval_pcompose (F G H : Poly) (x y : Int) :
    eval (pcompose F G H) x y = eval F (eval G x y) (eval H x y) := by
  induction F with
  | nil => simp [pcompose, eval_nil]
  | cons t F ih =>
    simp only [pcompose, eval_append, eval_cons, ih, eval_psmul, eval_pmul, eval_ppow]
    grind

theorem eval_linPoly (a b c x y : Int) :
    eval (linPoly a b c) x y = a * x + b * y + c := by
  simp only [linPoly, eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

theorem eval_pellPoly (D N x y : Int) :
    eval (pellPoly D N) x y = x * x - D * (y * y) - N := by
  simp only [pellPoly, eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

/-! ### Canonical form (combining like terms) — structural recursion -/

/-- Insert a term into a normalised accumulator.  If a term with the same
exponent pair exists, combine coefficients; drop the term if the sum is zero.
Maintains the invariant that all exponent pairs are distinct and all
coefficients are nonzero. -/
def insertTerm (t : Int × Nat × Nat) (acc : Poly) : Poly :=
  if t.1 = 0 then acc
  else
    match acc with
    | [] => [t]
    | h :: rest =>
      if t.2.1 = h.2.1 ∧ t.2.2 = h.2.2 then
        if t.1 + h.1 = 0 then rest else (t.1 + h.1, t.2.1, t.2.2) :: rest
      else
        h :: insertTerm t rest

/-- Combine all terms with the same exponent pair; drop zero coefficients.
Structurally recursive via `List.foldl`, so `decide` can evaluate it. -/
def combineLikeTerms (p : Poly) : Poly :=
  p.foldl (λ acc t => insertTerm t acc) []

/-- `insertTerm` preserves evaluation: inserting `t` adds `t`'s contribution. -/
theorem eval_insertTerm (t : Int × Nat × Nat) (acc : Poly) (x y : Int) :
    eval (insertTerm t acc) x y = t.1 * x ^ t.2.1 * y ^ t.2.2 + eval acc x y := by
  induction acc with
  | nil =>
    rw [show insertTerm t [] = (if t.1 = 0 then [] else [t]) from rfl]
    split
    · rename_i h
      have ht0 : t.1 = 0 := by simpa using h
      rw [ht0]
      simp [eval]
    · simp [eval]
  | cons h rest ih =>
    rw [show insertTerm t (h :: rest) =
      (if t.1 = 0 then h :: rest
       else if t.2.1 = h.2.1 ∧ t.2.2 = h.2.2 then
         if t.1 + h.1 = 0 then rest else (t.1 + h.1, t.2.1, t.2.2) :: rest
       else h :: insertTerm t rest) from rfl]
    split
    · rename_i hzero
      have ht0 : t.1 = 0 := by simpa using hzero
      rw [ht0]
      simp [eval]
    · rename_i hnonzero
      split
      · rename_i hkey
        rcases hkey with ⟨hi, hj⟩
        rw [hi, hj]
        split
        · rename_i hsum
          have hsum' : t.1 + h.1 = 0 := by simpa using hsum
          rw [eval_cons]
          grind
        · rw [eval_cons, eval_cons]
          grind
      · rename_i hkey
        rw [eval_cons, eval_cons, ih]
        grind

/-- Folding `insertTerm` over a list adds the eval of the list to the accumulator. -/
theorem eval_foldl_insertTerm (acc : Poly) (p : Poly) (x y : Int) :
    eval (p.foldl (λ acc t => insertTerm t acc) acc) x y = eval acc x y + eval p x y := by
  induction p generalizing acc with
  | nil => simp [eval_nil]
  | cons t p ih =>
    simp only [List.foldl_cons, eval_cons]
    have h := ih (insertTerm t acc)
    rw [h, eval_insertTerm t acc x y]
    grind

/-- `combineLikeTerms` preserves evaluation. -/
theorem eval_combineLikeTerms (p : Poly) (x y : Int) :
    eval (combineLikeTerms p) x y = eval p x y := by
  unfold combineLikeTerms
  rw [eval_foldl_insertTerm [] p x y]
  simp [eval_nil]

/-- The zero test: `isZeroPoly p = true` iff the canonical form is empty. -/
def isZeroPoly (p : Poly) : Bool :=
  match combineLikeTerms p with
  | [] => true
  | _ => false

/-- If `isZeroPoly p = true`, then `eval p x y = 0` for all `x, y`. -/
theorem eval_eq_zero_of_isZeroPoly (p : Poly) (h : isZeroPoly p = true) (x y : Int) :
    eval p x y = 0 := by
  simp only [isZeroPoly] at h
  split at h
  · rename_i hnil
    rw [← eval_combineLikeTerms p x y, hnil, eval_nil]
  · simp at h

end Poly
