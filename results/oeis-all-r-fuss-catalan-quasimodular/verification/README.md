# Independent verification

```
python3 verification/verify.py
```

Python 3.8+, standard library only, about ten seconds. Exit code 0 means every check passed.

## What this is for

The Lean development proves its theorems inside the formal algebra ℚ[E₂, E₄, E₆] with the
Ramanujan derivation. It does **not** formalise the step from that algebra to Hanna's
bivariate power series: evaluation at q-series, Jacobi's identity, and coefficient extraction
are stated in the top-level README as the informal part of the argument.

This directory tests that informal part, and re-derives every explicit number appearing in the
theorem statements, with code that shares nothing with the Lean proofs:

| file | role |
|---|---|
| `hanna.py` | solves Hanna's equation `x y A^r = Σ_{m∈ℤ} (−1)^m x^{m(m+1)/2} A^m` directly, coefficient by coefficient, for any rational `r` |
| `qm.py` | exact arithmetic in ℚ[E₂, E₄, E₆]: Ramanujan derivation, covariant ladder, `Ψ_{k,j}`, Master Formula, evaluation at Eisenstein q-series, exact linear solver |
| `verify.py` | the checks |
| `data/` | the OEIS triangles A355350 and A355360 (rows 0..12), reproduced from OEIS under the [OEIS End-User License Agreement](https://oeis.org/LICENSE) |

## What is checked

**A. OEIS.** The direct solver reproduces A355350 (`r = 0`) and A355360 (`r = 1`).

**B. The bridge.** For eleven rational values of `r` (including negative, fractional, and
critical-line values) and all columns `k ≤ 13`,

```
[y^k] A_r(x, y)  =  x^k · F_{r,k}(x) / (x; x)_∞^{3k}      mod x^24
```

where `F_{r,k}` is the Master Formula evaluated at the Eisenstein q-series. Equivalently
`A_r(x, y) = Σ_k F_{r,k}(x) · (x y / (x; x)_∞³)^k`. A negative control perturbs `β_k` by
1/1000 and confirms that every column `k ≥ 2` then fails.

The three classical ingredients of the bridge are also checked separately on q-series:
Ramanujan's differential system; the hypothesis `8θJ₀ = (E₂ − 1)J₀` of Theorem 2b for
`J₀ = (q; q)³_∞`, together with its conclusion `J_m = c_m J₀`; and the bilateral expansion
`Σ_m (−1)^m q^{m(m+1)/2} e^{mu} = (q; q)³_∞ · g₀(u)`.

**C. Theorem 1** over `R = ℚ`: the threshold law and the group law on random inputs, with the
Lagrange flow computed by fixed-point iteration (not by the Lean recursion).

**D–F. Theorems 2–4**: the seed identity `Φ(g₀(u)) = e^u`, weight homogeneity, the critical
line, the closed forms of columns 1–8 at 57 values of `r`, the Burgers completion, the
`Σ₁`-coefficient law, the `k = 13` onset, both weight-12 decompositions (solved from scratch
as 7×7 linear systems over ℚ, with determinants reported), and the q-series reading of the
result in terms of Ramanujan's τ(n).

## What this is not

Sections C–F duplicate what Lean already proves; their value is as a guard against a
definitional slip in the Lean *statements* (a wrong normalisation would make these fail).
Section B is evidence, not proof: it is an exact check of finitely many coefficients.
