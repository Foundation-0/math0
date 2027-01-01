# CLAIMS_SPEC.md — Hagihara arXiv:2611.10920v2, Conjecture 3.3: machine-checkable claims

This file is the **only** input for the blind independent re-checker (`independent_recheck.py`).
Everything below is a concrete algebraic identity, a formal-series identity, or an exact rational
witness. Recompute each from the definitions given here. Use int / fractions.Fraction only.
Never use floats.

Notation. The recurrence is

    (5)  f(n+3) = f(n+2) + P(n) f(n+1) + Q(n) f(n),       P, Q ∈ ℝ(x). The witnesses use ℚ(x).

Δ is the forward difference, Δg(n) = g(n+1) − g(n). The Laurent expansion at x = ∞ of a rational
function R is written R = r0 + r1/x + r2/x² + …. "Leading term of R" means the first nonzero
c·x^e in that expansion.

---------------------------------------------------------------------------------------------------
## R1. Triple-root g-form (p0 = −1/3)

Put g(n) = 3ⁿ f(n), B = 9P + 3, A = 9P + 27Q + 2. As a polynomial identity in the independent
symbols f0, f1, f2, P, Q, with f3 := f2 + P f1 + Q f0 and g_j := 3^j f_j (j = 0..3):

    g3 − 3g2 + 3g1 − g0 = B (g1 − g0) + A g0.

## R2. Double-root a-form ((II-1))

Let s > 0 be a parameter, a = (1+s)/3, p0 = (s²−1)/3, r0 = a³ − a² − p0·a, k = 3 − 1/a.
Put g(n) = f(n)/aⁿ, β = (P − p0)/a², α = ((P − p0)·a + Q − r0)/a³. As a rational identity in
f0, f1, f2, P, Q, s, with f3 as in R1 and g_j = f_j / a^j:

    Δ³g = −k Δ²g + β Δg + α g,   where Δg = g1−g0, Δ²g = g2−2g1+g0, Δ³g = g3−3g2+3g1−g0.

Also: 3a² − 2a − p0 = 0; 3a − 1 = s; k = (3a−1)/a;
r0 = −(1+s)²(2s−1)/27;  r0 + p0³ = (1+s)² s³ (s−2)/27.

## R3. (u, v, φ) system (exact)

With k ≠ 0, β(n), α(n) symbols, let g0..g3 satisfy Δ³g = −kΔ²g + βΔg + αg at time n. Define
u = g + Δg/k, v = Δg + Δ²g/k, φ = Δ²g (at time n, and the same formulas at time n+1 using
g1..g4, where g4 is defined by the same equation at time n+1 with β', α'). Then exactly:

    u(n+1) = u + v,
    v(n+1) = v + L/k,
    φ(n+1) = (1−k)φ + L,     L := β·Δg + α·g,
    Δg = v − φ/k,   g = u − v/k + φ/k².

(Only the time-n equation is needed for these three identities.)

## R4. Euler regime of (II-3): exact matrix, indicial cubic, Hagihara's threshold

X(n) = (g, nΔg, n²Δ²g) with Δ³g = BΔg + Ag. Exactly,

    X(n+1) = [[1, 1/n, 0], [0, 1+1/n, (n+1)/n²], [(n+1)²A, (n+1)²B/n, (1+1/n)²]] X(n).

If B = 9p2/n² + O(n⁻³) and A = α3/n³ + O(n⁻⁴), this is I + M/n + O(n⁻²) with

    M = [[0,1,0],[0,1,1],[α3, 9p2, 2]],
    det(γI − M) = Φ(γ) := γ(γ−1)(γ−2) − 9p2·γ − α3,
    Φ(1+τ) = τ³ − sτ − C,  s := 1 + 9p2,  C := 9p2 + α3.

For P = −1/3 + p2/x² + p3/x³ + …, Q = 1/27 − p2/(3x²) + q3/x³ + …, one has α3 = 9p3 + 27q3.
Hagihara's constant c = (p2+p3)/3 + (2/(81√3))(1+9p2)^{3/2}. With s = 3t² (t ≥ 0) this is
c = (p2+p3)/3 + 2t³/27, and the identity

    27(q3 + c) = C + 2t³

holds. Also τ³ − 3t²τ + 2t³ = (τ − t)²(τ + 2t), so Φ(1+τ) = (τ−t)²(τ+2t) − (C + 2t³).
Eigenvector: M·(1, γ, γ(γ−1))ᵀ − γ·(1, γ, γ(γ−1))ᵀ = (0, 0, −Φ(γ))ᵀ.

## R5. Cube-root regime: exact matrix and M0

X = (g, Δg/h, Δ²g/h²), h = h(n) > 0, h' = h(n+1), σ = h/h'. Exactly:

    X(n+1) = [[1, h, 0], [0, σ, σh], [σ²A/h², σ²B/h, σ²]] X(n).

M0 = [[0,1,0],[0,0,1],[−1,0,0]]: det(μI − M0) = μ³ + 1; M0·(1, μ, μ²)ᵀ − μ(1, μ, μ²)ᵀ = (0, 0, −(μ³+1))ᵀ.
With ω := e^{iπ/3} = 1/2 + i√3/2: |1 + hω|² = 1 + h + h²; (1+h+h²) − (1−h)² = 3h;
(1+h+h²) − (1+h/2)² = 3h²/4.

## R6. (II-1) discriminant identity

β1 := p1/a², α2 := (p2·a + q2)/a³, b := p2·a + (a+p0+p1)²/(4(3a−1)) (Hagihara's b). Then

    k + β1 = (a + p0 + p1)/a²,
    (k + β1)² + 4kα2 = 4(3a−1)(q2 + b)/a⁴.

The slow Euler matrix is M_s = [[0,1],[α2/k, 1+β1/k]], det(γI − M_s) = γ² − (1+β1/k)γ − α2/k.

## R7. Cubic modulus identity

If z, u ± iv are the roots of χ(Z) = Z³ − Z² − p0 Z − q0 (so z + 2u = 1, 2uz + u² + v² = −p0,
z(u²+v²) = q0), then u² + v² − z² = −p0 − z. Also χ(−p0) = −p0³ − q0.

## R8. Refined (II-1) coordinates — formal series claims

Let k be a symbol, ε a formal variable, and β(n) = Σ_{j≥1} b_j n^{−j}, α(n) = Σ_{j≥j0} a_j n^{−j}.
Primes denote the value at n+1 (n^{−j} ↦ (n+1)^{−j}). Define

    ν = α/k,  ζ = −β/k² + α/k³,  μ = ζ/k,
    G = [[1, 1, 0], [α/k, 1 + (β − α/k)/k, (−β/k + α/k²)/k], [α, β − α/k, 1 − k − β/k + α/k²]],
    R(n) = [[1,0,0],[0,1,−μ],[ν,0,1]],  R(n+1)^{−1} = [[1,0,0],[−μ'ν', 1, μ'],[−ν', 0, 1]],
    N := R(n+1)^{−1} · G · R(n).

(a) Euler case: ε = 1/n, j0 = 2 (α = O(n⁻²)). Then
    N[0][2] = b1/k³·ε + O(ε²);  N[1][2] = O(ε²);  N[2][0] = O(ε³);  N[2][1] = b1·ε + O(ε²);
    N[1][0] = (a2/k)ε² + O(ε³);  N[1][1] = 1 + (b1/k)ε + O(ε²);  N[2][2] = 1 − k − (b1/k)ε + O(ε²);
    N[0][0] = N[0][1] = 1 exactly.
(b) √n case: ε = n^{−1/2}, j0 = 1. Then
    N[0][2] = O(ε²);  N[1][2] = O(ε⁴);  N[2][0] = O(ε⁴);  N[2][1] = O(ε²);
    N[1][0] = (a1/k)ε² + O(ε⁴);  N[1][1] = 1 + (b1/k − a1/k²)ε² + O(ε⁴);
    N[2][2] = 1 − k + (a1/k² − b1/k)ε² + O(ε⁴).

## R9. √n slow block averaging (K-transform)

In R8(b) substitute a1 = −k·η² (η a symbol, so κ := −a1 = kη²). Put h = ηε, h' = η·ε·(1+ε²)^{−1/2}
(the value at n+1), and the slow block

    S = [[N00, N01·h], [N10/h', N11·h/h']].

With c := 1/2 + b1/k + η²/k, κ'(n) := −c·ε/(4η), κ'' := κ'(n)·(1+ε²)^{−1/2} (value at n+1),
K(n) = κ'(n)·[[0,1],[1,0]], the matrix Z := (I + K(n+1)) · S · (I + K(n))^{−1} satisfies

    Z = [[1 + (c/2)ε², ηε], [−ηε, 1 + (c/2)ε²]] + O(ε³).

## R10. Gap exponents at a = 1 (k = 2, b1 = p1)

Euler (m = 1/2): slow exponent (2+p1)/4, fast exponent p1/2 + 1/2, gap −p1/4.
√n (m = 1/4): slow exponent c/2 + η²/2 = 1/4 + p1/4 + 3κ/8, fast exponent p1/2 + κ/4 + 1/4,
gap −p1/4 + κ/8. (Here κ = 2η².)

## R11. Lemma Q∞ majorant identity

Let L, F0, F1, F2 be independent symbols and put F3 = F2 + F1 − L·F0, F4 = F3 + F2 − L·F1,
F5 = F4 + F3 − L·F2. Then, as a polynomial identity,

    F5 = −(L−3)·F2 − (L−2)·F1 − 2L·F0,

and at L = 3 this is F5 = −F1 − 6·F0. (So F5 < 0 whenever L ≥ 3 and F0, F1, F2 > 0.)

## R12. Exact rational witnesses

Here d is fixed by the case even when a displayed coefficient vanishes. In II-1, disc denotes the numerator (k+β1)²+4kα2, before dividing by k².

Hagihara's threshold (Theorem 3.1 (II) of arXiv:2611.10920v2), with P = p0 + p1/x + p2/x² + p3/x³ + …:

    (II-1) p0 > −1/3:  s = √(1+3p0), a = (1+s)/3, b = p2·a + (a+p0+p1)²/(4s),
           R_P = (a³ − a² − p0·a) − p1·a/x − b/x²,          d = 3.
    (II-2) p0 = −1/3, p1 > 0:  R_P = 1/27 − p1/(3x),          d = 2.
    (II-3) p0 = −1/3, p1 = 0:  R_P = 1/27 − p2/(3x²) − c/x³,   d = 4,  c as in R4.

Q ⪰_d R_P **fails** iff Q − R_P is not identically 0 and its leading term c'·x^e has c' < 0 and
e > −d. In (II-3), when q0 = 1/27, q1 = 0, q2 = −p2/3, the x⁻³ comparison is decided exactly by
R4: 27(q3 + c) = C + 2t³ with t = √(s/3) ≥ 0, and C + 2t³ < 0 ⟺ (C < 0 and 27C² > 4s³).
In (II-1) the witnesses below have rational s, so every coefficient of R_P is rational.


For each witness, check: P and Q have no pole at x ∈ {0,1,2,…}; Q(n) ≠ 0 for all n ∈ ℕ (use the
rational-root theorem on the cleared numerator plus a sign argument, or an exact argument of your
choice); the listed Laurent coefficients; the listed derived quantities. Here "fails" means
Q ⪰_d R_P fails, i.e. the leading term c·x^e of Q − R_P has c < 0 and e > −d.

| id | P | Q | case | listed data |
|---|---|---|---|---|
| W1 | −1/3 + 1/(9(x+1)²) | 1/27 − 1/(27(x+1)²) − 1/(9(x+1)³) | II-3, x⁻³ failure | p2=1/9, p3=−2/9, q2=−1/27, q3=−1/27, s=2, α3=−3, C=−2, 4s³−27C²=−76, Φ(γ)=γ³−3γ²+γ+3 |
| W1c | same P | 1/27 − 1/(27(x+1)²) + 1/(9(x+1)³) | II-3, holds | q3=5/27, α3=3, C=4 |
| W2 | −1/3 − 1/(9(x+1)²) | 1/27 + 1/(27(x+1)²) | II-3, p2=−1/9, x⁻³ failure | p3=2/9, q3=−2/27, s=0, α3=0, C=−1, Φ(γ)=(γ−1)³+1 |
| W2c | same P | 1/27 + 1/(27(x+1)²) + 2/(27(x+1)³) | II-3, holds | C=1 |
| W3 | −1/3 − 1/(18(x+1)²) | 1/27 + 1/(54(x+1)²) | II-3, p2=−1/18, x⁻³ failure | p3=1/9, q3=−1/27, s=1/2, α3=0, C=−1/2, 4s³−27C²=−25/4 |
| W4 | as W3 | 1/27 − 1/(54(x+1)²) | II-3, x⁻² failure | Q−R_P leading −(1/27)x⁻²; A leading −1·x⁻²; B leading −(1/2)x⁻² |
| W5 | as W3 | 1/27 − 1/(54(x+1)) | II-3, x⁻¹ failure | A leading −(1/2)x⁻¹ |
| W6 | as W3 | 1/54 | II-3, x⁰ failure | q0=1/54<1/27; χ(−p0)=χ(1/3)=1/54>0 |
| W7 | −5/16 | 25/864 − 1/(64(x+1)²) | II-1, s=1/4, x⁻² failure | a=5/12, k=3/5, r0=25/864, b=25/2304, q2=−1/64, q2+b=−11/2304, α2=−27/125, disc=−99/625 |
| W8 | 1/(x+1) | −4/27 − 1/(x+1) | II-1, s=1, x⁻¹ failure | a=2/3, k=3/2, r0=−4/27, p1=1, q1=−1, α1=−9/8 |
| W9 | 1 − 3/(x+1) | −1 + 3/(x+1) − 1/(x+1)² | II-1, s=2 (p0=1), x⁻² failure | p1=−3, p2=3, q1=3, q2=−4, b=25/8, q2+b=−7/8, α2=−1, disc=−7, gap −p1/4=3/4 |
| W10 | 1 − 3/(x+1) | −1 + 5/(2(x+1)) | II-1, s=2, x⁻¹ failure | q1=5/2, α1=−1/2, κ=1/2, gap −p1/4+κ/8=13/16 |
| W11 | (2−x)/(3x+3) | (2x−53)/(54x+27) | II-2, x⁻¹ failure | p1=1, Q−R_P leading −(2/3)x⁻¹, A leading −18x⁻¹, B leading 9x⁻¹ |
| W12 | −1/3 | −x−1 | II-3, Q→−∞ | Q ≤ −5 and abs(P) ≤ 1 for n ≥ 4 (Lemma Q∞ needs only P ≤ 1, Q ≤ −3) |
| W13 | 1 − 3/(x+1) | −2 | II-1, x⁰ failure | q0=−2<r0=−1; χ(−p0)=χ(−1)=1>0 |
| W14 | −1/3 + 2/(9(x+3)²) | 1/27 − 2/(27(x+3)²) − 4/(27(x+3)³) | II-3, holds (exact boundary) | p2=2/9, p3=−4/3, q2=−2/27, q3=8/27, s=3 (t=1), α3=−4, C=−2, C+2t³=0, c=−8/27, q3+c=0, Q−R_P=O(x⁻⁴), Φ(γ)=γ³−3γ²+4=(γ+1)(γ−2)² |

Hypothesis of Conjecture 3.3 on P for each witness: −1/3 − 1/(9x²) ⪯₃ P ≺₂ 1 − 2/x
(check from the Laurent coefficients: p0 ∈ (−1/3, 1), or p0 = 1 with p1 < −2, or p0 = −1/3 with
p1 > 0, or p0 = −1/3, p1 = 0, p2 > −1/9, or p0 = −1/3, p1 = 0, p2 = −1/9).
