import Poly
import PellCompactCert

/-!
# Conic-model certificates for genus-0 curves (Pure `Init`)

Extends the squaring-chain Pell verifier of `PellCompactCert` to arbitrary
genus-0 curves that admit a polynomial conic model.  A certificate for
`F(x, y) = 0` consists of:

- integer polynomials `G, H, K, q` in variables `(f₁, f₂)`;
- an integer affine map `(f₁, f₂) = (a₁₁X + a₁₂Y + b₁, a₂₁X + a₂₂Y + b₂)`;
- Pell parameters `D, N` and a squaring chain for `X² - D·Y² = N`.

The verifier checks two polynomial identities by symbolic expansion and
canonicalisation:

1. `F(G(f₁,f₂), H(f₁,f₂)) = q(f₁,f₂) · K(f₁,f₂)`;
2. `q(a₁₁X+a₁₂Y+b₁, a₂₁X+a₂₂Y+b₂) = X² - D·Y² - N`;

and runs the squaring-chain verifier for `X² - D·Y² = N`.

**Soundness** (`exists_curve_point_of_verify`): if all checks pass, there are
integers `x, y` with `F(x, y) = 0`.  The proof is pure algebra: the squaring
chain yields `X, Y` with `X² - D·Y² = N`; identity 2 gives `q(f₁,f₂) = 0` at
`f₁ = a₁₁X+a₁₂Y+b₁`, `f₂ = a₂₁X+a₂₂Y+b₂`; identity 1 then gives
`F(G(f₁,f₂), H(f₁,f₂)) = 0 · K(f₁,f₂) = 0`.  The solution `(x, y) =
(G(f₁,f₂), H(f₁,f₂))` is never written down: its size can be exponential in
the certificate's.
-/

namespace CurveCert

open Poly

/-- A conic-model certificate for a curve `F(x, y) = 0`. -/
structure CurveCert where
  G : List (Int × Nat × Nat)        -- x = G(f₁, f₂)
  H : List (Int × Nat × Nat)        -- y = H(f₁, f₂)
  K : List (Int × Nat × Nat)        -- cofactor: F(G, H) = q · K
  q : List (Int × Nat × Nat)        -- conic in (f₁, f₂)
  a11 : Int  -- f₁ = a11·X + a12·Y + b1
  a12 : Int
  b1 : Int
  a21 : Int  -- f₂ = a21·X + a22·Y + b2
  a22 : Int
  b2 : Int
  D : Int    -- Pell parameters: X² - D·Y² = N
  N : Int
  pellCert : List PellCompactCert.Step

/-- The affine map as a pair of linear polynomials in `(X, Y)`. -/
def affineFst (cert : CurveCert) : Poly := linPoly cert.a11 cert.a12 cert.b1

def affineSnd (cert : CurveCert) : Poly := linPoly cert.a21 cert.a22 cert.b2

/-- Check identity 1: `F(G, H) - q·K` is the zero polynomial. -/
def checkIdentity1 (F : Poly) (cert : CurveCert) : Bool :=
  isZeroPoly (padd (pcompose F cert.G cert.H) (psmul (-1) (pmul cert.q cert.K)))

/-- Check identity 2: `q(affine(X,Y)) - (X² - D·Y² - N)` is the zero polynomial. -/
def checkIdentity2 (cert : CurveCert) : Bool :=
  let qAffine := pcompose cert.q (affineFst cert) (affineSnd cert)
  isZeroPoly (padd qAffine (psmul (-1) (pellPoly cert.D cert.N)))

/-- The full curve verifier. -/
def verifyCurve (F : Poly) (cert : CurveCert) : Bool :=
  checkIdentity1 F cert &&
  checkIdentity2 cert &&
  PellCompactCert.verifyRes cert.D cert.N 1 0 0 cert.pellCert

/-- **Soundness of the conic-model curve verifier.**
If `verifyCurve F cert = true`, there exist integers `x, y` with `F(x, y) = 0`. -/
theorem exists_curve_point_of_verify (F : Poly) (cert : CurveCert)
    (h : verifyCurve F cert = true) : ∃ x y : Int, eval F x y = 0 := by
  rw [verifyCurve] at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hAnd, hPell⟩ := h
  rw [Bool.and_eq_true] at hAnd
  obtain ⟨hId1, hId2⟩ := hAnd
  -- From the Pell chain: there exist X, Y with X² - D·Y² = N
  obtain ⟨X, Y, hXY⟩ := PellCompactCert.exists_of_verify cert.D cert.N cert.pellCert hPell
  -- hXY : X * X - D * (Y * Y) = N
  -- Set f₁ = a11·X + a12·Y + b1, f₂ = a21·X + a22·Y + b2
  let f1 := eval (affineFst cert) X Y
  let f2 := eval (affineSnd cert) X Y
  have hf1 : f1 = eval (affineFst cert) X Y := rfl
  have hf2 : f2 = eval (affineSnd cert) X Y := rfl
  -- From identity 2: q(f₁, f₂) = X² - D·Y² - N = 0
  have hq_zero : eval cert.q f1 f2 = 0 := by
    -- checkIdentity2 says: isZeroPoly (qAffine - pellPoly) = true
    simp only [checkIdentity2] at hId2
    have hZero := eval_eq_zero_of_isZeroPoly
      (padd (pcompose cert.q (affineFst cert) (affineSnd cert))
        (psmul (-1) (pellPoly cert.D cert.N))) hId2 X Y
    simp only [eval_padd, eval_pcompose, eval_psmul, eval_pellPoly] at hZero
    -- hZero : eval q (eval affineFst X Y) (eval affineSnd X Y) + (-1) * (X*X - D*(Y*Y) - N) = 0
    rw [← hf1, ← hf2] at hZero
    -- hZero : eval q f1 f2 + (-1) * (X*X - D*(Y*Y) - N) = 0
    -- From hXY: X*X - D*(Y*Y) = N, so X*X - D*(Y*Y) - N = 0
    have hPellZero : X * X - cert.D * (Y * Y) - cert.N = 0 := by grind
    rw [hPellZero] at hZero
    grind
  -- From identity 1: F(G(f₁,f₂), H(f₁,f₂)) = q(f₁,f₂) · K(f₁,f₂) = 0
  have hF_zero : eval F (eval cert.G f1 f2) (eval cert.H f1 f2) = 0 := by
    simp only [checkIdentity1] at hId1
    have hZero := eval_eq_zero_of_isZeroPoly
      (padd (pcompose F cert.G cert.H) (psmul (-1) (pmul cert.q cert.K))) hId1 f1 f2
    simp only [eval_padd, eval_pcompose, eval_psmul, eval_pmul] at hZero
    -- hZero : eval F (eval G f1 f2) (eval H f1 f2) + (-1) * (eval q f1 f2 * eval K f1 f2) = 0
    rw [hq_zero] at hZero
    grind
  -- Return the curve point
  refine ⟨eval cert.G f1 f2, eval cert.H f1 f2, hF_zero⟩

end CurveCert
