# CLAIMS_SPEC: what `independent_recheck.py` must re-check from first principles

Context: Hagihara, arXiv:2611.10920v2, normalized third-order recurrence

    f(n+3) = f(n+2) + P(n) f(n+1) + Q(n) f(n),   P, Q in R(x),  Q(n) != 0 for n in N.   (5)

Notation used below:
- g(n) := 3^n f(n), Δ is the forward difference, D := Δg.
- B(x) := 9P(x) + 3 and A(x) := 9P(x) + 27Q(x) + 2.
- b_n := B(n-1) and a_n := 1 - 27Q(n) - B(n-1).
- V(n) := Δ²g(n) - b_n g(n).

The data file is `cert/wave2_certificate.json`. Rationals are strings "p" or "p/q". A polynomial is
`{"vars": [...], "terms": [[[exponents...], "coeff"], ...]}`. A rational function is
`{"num": [c0, c1, ...], "den": [...]}`, with coefficients in ascending powers of x (or n).

Every claim below must be recomputed independently; do not trust the file. Where the file states
a value, recompute it and compare for exact equality.

## R1 Operator identity
If (5) holds, then g(n+3) = 3g(n+2) + 9P(n)g(n+1) + 27Q(n)g(n), and
Δ³g(n) = A(n) g(n) + B(n) Δg(n).
The file's `operator.A`, `operator.B` must equal 9P+27Q+2 and 9P+3, with `g_scale` = 3.
`operator.a_plus_b` must equal 1 - 27Q. This is a_n + b_n, where a_n := -(A(n) - B(n) + B(n-1)).

## R2 V identity
ΔV(n) = -a_n g(n), using R1. Check as an identity in formal variables g(n..n+3), P(n), Q(n), and
B(n-1).

## R3 Lemma B kernel identity
Take arbitrary sequences a_k, b_k and a start (g, D, V)(n1). Define the system
g(n+1) = g(n) + D(n), D(n+1) = D(n) + V(n) + b_n g(n), V(n+1) = V(n) - a_n g(n).
Then for every n >= n1+2:

    g(n) = p(n) + sum_{k=n1}^{n-2} kappa(n,k) g(k),
    p(n) = g(n1) + (n-n1) D(n1) + V(n1) (n-n1)(n-n1-1)/2,
    kappa(n,k) = (n-1-k) b_k - a_k (n-2-k)(n-1-k)/2.

Check the file's `lemmaB.kappa` and `lemmaB.p` polynomials against these formulas, using vars
[n,k,a,b] and [n,n1,g1,D1,V1]. Check the identity on many exact random rational instances for
n up to at least 60. Check it symbolically, with the a_k, b_k, g1, D1, V1 as indeterminates, for small n.

## R4 Finite tail identity
For n < M and the same system:

    g(n) = g(M) - (M-n) D(M) + V(M) (M-n)(M-n+1)/2
           + sum_{i=n}^{M-1} (i-n+1) b_i g(i) + sum_{k=n}^{M-1} a_k g(k) (k-n+1)(k-n+2)/2.

The file stores cD = -(M-n), cV = (M-n)(M-n+1)/2, wb = i-n+1 and wa = (k-n+1)(k-n+2)/2.

## R5 Sums
- w(m) = (m+1)(m+2)/2.
- sum_{m=0}^{n} w(m) = (n+1)(n+2)(n+3)/6. Check this as a polynomial identity and numerically for n <= 300.
- (n+1)(n+2)(n+3) - n³ = 6n² + 11n + 6.
- The generating function sum_{m>=0} w(m) y^m = (1-y)^{-3}. Check that (1-y)³ times the truncated
  series is 1 + O(y^{L+1}).

## R6 Rate identity
(1-u³) - (1-u)³ = 3u - 3u². Hence (1 - K0^{1/3})³ < 1 - K0 for 0 < K0 < 1.

## R7 (II-2) reduction
Let P(y) = -1/3 + p1/y + E(y)/y² and R_P(x) = 1/27 - p1/(3x). Put e = E(x-1). Then

    1 - 27 R_P(x) - (9P(x-1)+3) = (-9 p1 x + 9 p1 - 9 e x) / (x (x-1)²),

which is O(x^-2). The file has `II2.remainder_num` and `II2.remainder_den`.

## R8 (II-3) reduction
Let P = -1/3 + p2/x² + p3/x³ + F/x⁴ and c = (p2+p3)/3 + 2r/27, where r is a formal symbol
standing for ((1+9p2)/3)^{3/2}. Let R_P = 1/27 - p2/(3x²) - c/x³. Then

    x⁴ (27 R_P - 1 + 9(P + 1/3)) = (-9 p2 - 2 r) x + 9F,

and c' := 9p2 + 2r. The file has `II3.remainder_x4` and `II3.c_prime`.

## R9 Examples (exact rational functions)
- E1: P = (2-x)/(3x+3) and Q = (2x-53)/(54x+27). This is the theorem's case.
- E2: the same P with Q = (18x-53)/(486x+27). This is a control where Hagihara's condition holds.
- E3: the same P with Q = (x²-7x-9)/(27x²+54x+27). This is the "trap" example.

For each example check:

- P and Q have no poles on N, and Q(n) != 0 on N. Prove this for all n, e.g. by rational roots.
- b_n = 9P(n-1)+3 and a_n = 1 - 27Q(n) - b_n equal the stated closed forms as rational functions.
- p1 = lim x(P+1/3).

- The stated limits x(Q - R_P) or x²(Q - R_P) hold, with R_P = 1/27 - p1/(3x).
- `hagihara_II2_holds` is true iff Q - R_P >= -M/x² for some M. That is: lim x(Q-R_P) > 0, or
  that limit is 0.

For E1 additionally check, for ALL n >= n_start = 1:
- b_n >= 0, b_n -> 0, and a_n > 0;
- Lambda·a_n - b_n >= 0 with Lambda = 1;
- a_n - K/n² >= 0 with K = 1.

The listed `cert_*` coefficient lists are the cleared numerators in the variable m = n - 1, taken
after reducing the rational function to lowest terms. Each is stored as a canonical primitive integer
polynomial (content 1, positive leading coefficient). They must have nonnegative coefficients and
must equal the true reduced cleared numerators.

- For E2: a_n < 0 for all n >= 1.
- For E3: A(x) = 9P+27Q+2 = -1/(x+1)² < 0, yet a_n < 0 for all n >= 1.

## R10 Orbit facts for E1 (exact)

For each initial vector (f(0), f(1), f(2)) in `orbit.runs`, compute f(n) exactly for 0 <= n <= nmax-1.
Here nmax = 300, so there are nmax values in total. Then check:

- `sign_change_indices`: the list of n >= 1 with sign(f(n)) != sign(f(n-1)), where sign takes
  values in {-1, 0, 1}.
- `num_negative`: the number of n with f(n) < 0.

- `first_V_negative_while_positive`: the least n >= 1 with g(j) > 0 for all 1 <= j <= n and
  V(n) < 0, or null. Here V(n) = g(n+2) - 2g(n+1) + g(n) - b_n g(n), and n must satisfy
  n+2 <= nmax-1.
- `first_negative_after`: the least n >= that index with g(n) < 0, or null.

Also check the Casoratian recursion W(n+1) = 27Q(n) W(n) exactly. W(n) = det[g_i(n+j)], for the
three unit initial vectors and all n up to nmax-4.

## Code constraints

- Pure stdlib.
- Only int and fractions.Fraction; no float anywhere; no `/` operator on numbers (use
  Fraction(p, q)); no `assert` statements.

- Use your own strict JSON parsing. Reject duplicate keys, floats/exponents, NaN/Infinity, and -0.
  Rational strings must be in lowest terms and validated with re.fullmatch.
- Use `with open(...)`.

- Exit 0 and print a final line `ALL CHECKS PASS (<k> checks)` only if every check passes. Otherwise
  exit 1 with a reason.
- Output must be deterministic.
