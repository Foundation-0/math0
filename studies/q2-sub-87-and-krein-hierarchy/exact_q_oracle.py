#!/usr/bin/env python3
"""
exact_q_oracle.py — Pure Exact-Q Independent Verification Oracle
Covers BOTH Q2 < 87 / Binary Q2 < 63 (plus degree-1 sharp C=1 and degree-2 C>=9/8)
and the General-Dimension Krein Curvature-Rigidity & Metric-to-Krein Hierarchy.

Strict Zero-Float & Hermetic Execution Contract:
  - Pure fractions.Fraction & exact int arithmetic only (zero float literals, zero float(),
    zero math import, zero true-division `/` on ints producing float, zero bare `assert`).
  - Self-AST auditor verifies this file itself obeys the zero-float / zero-bare-assert contract.
  - Runs cleanly under:
      python3 -I -B exact_q_oracle.py
      python3 -I -O -B exact_q_oracle.py
      python3 -I -B -W error exact_q_oracle.py

Scope. This script re-checks, in exact rational arithmetic: the two rational SOS identities and the
constant arithmetic (C < 87, C_binary < 63), the four-point switching identity, the 2-bit OR
value 9/8, and the finite-metric computations (triple/metric axioms, split counts, negative-type
values) for the six witnesses. It is NOT an independent check of the variance-influence
inequality itself (that rests on the Lean proof), and it does not test the Lean statements.

Negative controls. `mutation_controls` perturbs one coefficient of each SOS identity, one entry of
a metric, and one switching-identity coefficient, and requires the corresponding check to FAIL.
"""
import ast
import itertools
import json
import pathlib
import sys
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


# ============================================================================
# 0. Self-AST Zero-Float & Zero-Bare-Assert Audit
# ============================================================================

def self_ast_audit() -> dict:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(__file__))
    float_literals = 0
    bare_asserts = 0
    banned_imports = []
    banned_calls = []
    raw_int_div = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("math", "cmath", "numpy", "scipy", "decimal"):
                    banned_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module in ("math", "cmath", "numpy", "scipy", "decimal"):
                banned_imports.append(node.module)
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                banned_calls.append("float()")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Disallow int / int true division; all divisions must use Fraction or //
            if (isinstance(node.left, ast.Constant) and isinstance(node.left.value, int) and
                    isinstance(node.right, ast.Constant) and isinstance(node.right.value, int)):
                raw_int_div += 1

    require(float_literals == 0, f"Found {float_literals} float literals")
    require(bare_asserts == 0, f"Found {bare_asserts} bare assert statements")
    require(len(banned_imports) == 0, f"Found banned imports: {banned_imports}")
    require(len(banned_calls) == 0, f"Found banned calls: {banned_calls}")
    require(raw_int_div == 0, f"Found {raw_int_div} raw int/int divisions")
    return {
        "float_literals": float_literals,
        "bare_asserts": bare_asserts,
        "banned_imports": banned_imports,
        "banned_calls": banned_calls,
        "raw_int_div": raw_int_div,
        "verdict": "PASS",
    }


# ============================================================================
# 1. Exact-Q Certificates for Q2 < 87 & Binary Q2 < 63
# ============================================================================

def eval_deg2(c0, a1, a2, b11, b12, b22, s, t):
    return c0 + a1 * s + a2 * t + b11 * s * s + b12 * s * t + b22 * t * t


def switching_value(coeffs, w=(3, 1)) -> Fraction:
    c0, a1, a2, b11, b12, b22 = [Fraction(v) for v in coeffs]
    h, z, o = Fraction(1, 2), Fraction(0), Fraction(1)
    return (w[0] * (eval_deg2(c0, a1, a2, b11, b12, b22, h, z) - eval_deg2(c0, a1, a2, b11, b12, b22, z, h)) +
            w[1] * (eval_deg2(c0, a1, a2, b11, b12, b22, h, o) - eval_deg2(c0, a1, a2, b11, b12, b22, o, h)))


def step1_ok(A, k, c3, r0, rem_th, rem_0, rem_k) -> bool:
    for ti in range(5):
        th = Fraction(ti, 4)
        lhs_c = c3 * th ** 3 - 4 * th + A
        rhs_c = c3 * (th - r0) ** 2 * (th + 2 * r0) + rem_th * th + rem_0
        if lhs_c != rhs_c or lhs_c <= 0:
            return False
        for xi in range(5):
            x = Fraction(xi, 2)
            lhs = (3 + A * x + x * x) - (3 - 2 * th ** 4 + 4 * th * (1 - th * th) * x + (1 - th * th) * x * x)
            rhs = (th * x - k * th * th) ** 2 + rem_k * th ** 4 + lhs_c * x
            if lhs != rhs or lhs < 0:
                return False
    return True


def step2_ok(beta, A, s0, qa, s1, rem2) -> bool:
    for xi in range(10):
        x = Fraction(xi, 3)
        r = 1 - beta * x
        lhs = beta * beta * (3 - r * r * (3 + A * x + x * x))
        rhs = (1 - r) * (r * (r - s0) ** 2 + qa * (r - s1) ** 2 + rem2)
        if lhs != rhs or (0 <= r <= 1 and lhs < 0):
            return False
    return True


def verify_q2_sos_certificates() -> dict:
    # Step 1 exact SOS:
    # (3 + (59/50)*x + x^2) - (3 - 2*th^4 + 4*th*(1-th^2)*x + (1-th^2)*x^2)
    #   = (th*x - (707/500)*th^2)^2 + (604/250000)*th^4 + ((1707/250)*th^3 - 4*th + 59/50)*x
    # and (1707/250)*th^3 - 4*th + 59/50
    #   = (1707/250)*(th - 221/500)^2*(th + 442/500) + (114761/62500000)*th + 24758546/31250000000
    A = Fraction(59, 50)
    k = Fraction(707, 500)
    c3 = Fraction(1707, 250)
    r0 = Fraction(221, 500)
    rem_th = Fraction(114761, 62500000)
    rem_0 = Fraction(24758546, 31250000000)
    rem_k = Fraction(151, 250000)

    require(rem_k > 0 and rem_th > 0 and rem_0 > 0, "Step 1 SOS constants must be strictly positive")
    require(2 - k * k == rem_k, "2 - k^2 mismatch")
    require(4 + 2 * k == c3, "4 + 2k mismatch")

    # Verify algebraic identity across 25 exact rational grid points (degree <= 4 in th, <= 2 in x)
    require(step1_ok(A, k, c3, r0, rem_th, rem_0, rem_k), "Step 1 SOS identity or positivity failed")

    # Step 2 exact 2-square SOS for beta = 6/25:
    # (6/25)^2 * [3 - (1 - (6/25)*x)^2 * (3 + (59/50)*x + x^2)]
    #   = (1 - r) * [r*(r - 77/100)^2 + (321/1250)*(r - 4201/5136)^2 + 20323/20544000]
    # where r = 1 - (6/25)*x
    beta = Fraction(6, 25)
    s0 = Fraction(77, 100)
    qa = Fraction(321, 1250)
    s1 = Fraction(4201, 5136)
    rem2 = Fraction(20323, 20544000)
    require(qa > 0 and rem2 > 0, "Step 2 SOS constants must be strictly positive")

    require(step2_ok(beta, A, s0, qa, s1, rem2), "Step 2 SOS identity failed")

    # Rational upper-bound certification of C_unrestricted < 87 and C_binary < 63:
    r2_hi = Fraction(141422, 100000)
    r3_hi = Fraction(173206, 100000)
    require(r2_hi * r2_hi > 2, "r2_hi must strictly exceed sqrt(2)")
    require(r3_hi * r3_hi > 3, "r3_hi must strictly exceed sqrt(3)")

    k_unres_hi = 2 * r3_hi * (1 + r2_hi) + 4 * beta
    c_unres_hi = k_unres_hi * k_unres_hi
    require(c_unres_hi < 87, f"Unrestricted constant upper bound {c_unres_hi} not < 87")

    k_bin_hi = 4 * r3_hi + 4 * beta
    c_bin_hi = k_bin_hi * k_bin_hi
    require(c_bin_hi < 63, f"Binary constant upper bound {c_bin_hi} not < 63")

    # Rational 4-point square-domain switching identity on [0,1]^2:
    # 3*(G(1/2,0) - G(0,1/2)) + (G(1/2,1) - G(1,1/2)) = a1 - a2 for all degree-2 G(s,t)
    for basis in [
        (1, 0, 0, 0, 0, 0, 0),
        (0, 1, 0, 0, 0, 0, 1),
        (0, 0, 1, 0, 0, 0, -1),
        (0, 0, 0, 1, 0, 0, 0),
        (0, 0, 0, 0, 1, 0, 0),
        (0, 0, 0, 0, 0, 1, 0),
    ]:
        require(switching_value(basis[:6]) == Fraction(basis[6]), f"4-point square identity failed on basis {basis}")

    # Exact degree-1 sharpness witness (C = 1) & degree-2 lower-bound witness (2-bit OR: C = 9/8)
    # 2-bit OR on {0,1}^2 uniform: f(0,0)=-1, f(0,1)=1, f(1,0)=1, f(1,1)=1
    or_vals = {(0, 0): Fraction(-1), (0, 1): Fraction(1), (1, 0): Fraction(1), (1, 1): Fraction(1)}
    mean_or = sum(or_vals.values()) * Fraction(1, 4)
    var_or = sum((v - mean_or) ** 2 for v in or_vals.values()) * Fraction(1, 4)
    # Inf_0: E[(f(x0,x1) - (f(0,x1)+f(1,x1))/2)^2]
    inf0_or = Fraction(0)
    for x0 in (0, 1):
        for x1 in (0, 1):
            cond = (or_vals[(0, x1)] + or_vals[(1, x1)]) * Fraction(1, 2)
            inf0_or += Fraction(1, 4) * (or_vals[(x0, x1)] - cond) ** 2
    ratio_or = (var_or * var_or) / (Fraction(1) * inf0_or)
    require(mean_or == Fraction(1, 2), "OR mean mismatch")
    require(var_or == Fraction(3, 4), "OR variance mismatch")
    require(inf0_or == Fraction(1, 2), "OR influence mismatch")
    require(ratio_or == Fraction(9, 8), f"OR ratio expected 9/8, got {ratio_or}")

    # Single-point control (the real mutation controls are in mutation_controls): tampered beta = 23/100 (< 0.23922) FAILS Step 2!
    beta_bad = Fraction(23, 100)
    x_test = Fraction(9, 10)
    r_bad = 1 - beta_bad * x_test
    tampered_lhs = 3 - r_bad * r_bad * (3 + A * x_test + x_test * x_test)
    require(tampered_lhs < 0, "Planted-error control failed: beta=23/100 should violate Step 2!")

    return {
        "beta_exact": str(beta),
        "C_unrestricted_upper_rational": str(c_unres_hi),
        "C_unrestricted_lt_87": c_unres_hi < 87,
        "C_binary_upper_rational": str(c_bin_hi),
        "C_binary_lt_63": c_bin_hi < 63,
        "degree2_OR_exact_ratio": str(ratio_or),
        "single_point_beta_23_100_rejected": tampered_lhs < 0,
        "verdict": "PASS",
    }


# ============================================================================
# 2. Exact-Q Verification of General-Dim Krein & Metric Hierarchy
# ============================================================================

def verify_krein_and_metric_hierarchy() -> dict:
    # (A) General-dimension Krein flatness & non-compact Pell boost in n = 5 over Q
    sigma = [Fraction(1), Fraction(-2), Fraction(3), Fraction(0), Fraction(-5)]

    def Q_sig(u):
        return sum(sigma[i] * u[i] * u[i] for i in range(5))

    def B_sig(u, v):
        return sum(sigma[i] * u[i] * v[i] for i in range(5))

    x = [Fraction(2), Fraction(-3), Fraction(1, 2), Fraction(7), Fraction(-1, 3)]
    y = [Fraction(-1), Fraction(4), Fraction(3, 5), Fraction(-2), Fraction(2)]
    z = [Fraction(5, 2), Fraction(1), Fraction(-2), Fraction(9), Fraction(4, 7)]
    dbl = [2 * x[i] - y[i] - z[i] for i in range(5)]
    sub_xy = [x[i] - y[i] for i in range(5)]
    sub_xz = [x[i] - z[i] for i in range(5)]
    sub_yz = [y[i] - z[i] for i in range(5)]
    mid_def = Q_sig(dbl) - 2 * Q_sig(sub_xy) - 2 * Q_sig(sub_xz) + Q_sig(sub_yz)
    require(mid_def == 0, f"5D Krein midpoint defect nonzero: {mid_def}")

    # Kernel descent check: k = (0, 0, 0, 17, 0) in KreinKer(sigma)
    k_vec = [Fraction(0), Fraction(0), Fraction(0), Fraction(17), Fraction(0)]
    require(all(sigma[i] * k_vec[i] == 0 for i in range(5)), "k_vec not in KreinKer")
    require(Q_sig([x[i] + k_vec[i] for i in range(5)]) == Q_sig(x), "Q not invariant mod KreinKer")

    # 5D embedded Pell boost on (0, 1) where sigma[0]=1, sigma[1]=-2
    u_orb = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    for step in range(8):
        q_k = Q_sig(u_orb)
        q_e = sum(v * v for v in u_orb)
        require(q_k == Fraction(1), f"Pell boost failed to conserve Krein norm at step {step}")
        require(q_e >= step + 1, f"Pell boost Euclidean norm not unbounded at step {step}")
        u_orb = [3 * u_orb[0] + 4 * u_orb[1], 2 * u_orb[0] + 3 * u_orb[1], u_orb[2], u_orb[3], u_orb[4]]

    # (B) All 6 finite-metric witnesses
    def check_metric(name, n, d):
        for i in range(n):
            require(d[i][i] == 0, f"{name}: nonzero diagonal")
            for j in range(n):
                require(d[i][j] == d[j][i], f"{name}: asymmetric")
                if i != j:
                    require(d[i][j] > 0, f"{name}: non-positive off-diagonal")
                for k in range(n):
                    require(d[i][j] <= d[i][k] + d[k][j], f"{name}: triangle inequality failed")

    def count_nonzero_splits(n, d):
        nonzero = 0
        for mask in range(1, (1 << n) - 1):
            A = [i for i in range(n) if (mask >> i) & 1]
            B = [i for i in range(n) if not ((mask >> i) & 1)]
            if A[0] != 0:
                continue  # canonical representative per unordered bipartition
            iso = min(
                max(d[a1][b1] + d[a2][b2], d[a1][b2] + d[a2][b1], d[a1][a2] + d[b1][b2]) - (d[a1][a2] + d[b1][b2])
                for a1 in A for a2 in A for b1 in B for b2 in B
            )
            if iso > 0:
                nonzero += 1
        return nonzero

    def neg_type_eval(n, d, w, squared=False):
        require(sum(w) == 0, "Weight vector must have zero sum")
        return sum(w[i] * w[j] * (d[i][j] * d[i][j] if squared else d[i][j])
                   for i in range(n) for j in range(n))

    # 1. Tripod K_{1,3}
    tripod = [[Fraction(0 if i == j else (1 if i == 0 or j == 0 else 2)) for j in range(4)] for i in range(4)]
    check_metric("tripod", 4, tripod)
    require(neg_type_eval(4, tripod, [Fraction(-3), Fraction(1), Fraction(1), Fraction(1)], squared=True) == 6,
            "Tripod Schoenberg failure mismatch")
    # Star kernel determinant for unit arms = -4
    # [[1, -1, -1], [-1, 1, -1], [-1, -1, 1]]
    det_star = 1 * (1 - 1) - (-1) * (-1 - 1) + (-1) * (1 - (-1))
    require(det_star == -4, f"starKernel det mismatch: {det_star}")

    # 2. Cycle C_4
    c4 = [[Fraction(0 if i == j else (2 if (i - j) % 2 == 0 else 1)) for j in range(4)] for i in range(4)]
    check_metric("C_4", 4, c4)
    n_c4 = count_nonzero_splits(4, c4)
    require(n_c4 == 2, "C_4 should have 2 nonzero splits")
    require(neg_type_eval(4, c4, [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)], squared=True) == 8,
            "C_4 Schoenberg failure mismatch")

    # 3. Octahedron K_{2,2,2}
    oct_m = [[Fraction(0 if i == j else (2 if (i - j) % 3 == 0 else 1)) for j in range(6)] for i in range(6)]
    check_metric("K_{2,2,2}", 6, oct_m)
    n_oct = count_nonzero_splits(6, oct_m)
    require(n_oct == 4, "K_{2,2,2} should have 4 nonzero triangle splits")
    require(neg_type_eval(6, oct_m, [Fraction(-1), Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(1)],
                          squared=True) == 8, "Octahedron Schoenberg failure mismatch")
    # Exact 4-split cut decomposition check
    oct_splits = [{0, 1, 2}, {0, 1, 5}, {0, 4, 2}, {0, 4, 5}]
    for i in range(6):
        for j in range(6):
            rec = sum(Fraction(1, 2) for S in oct_splits if (i in S) != (j in S))
            require(rec == oct_m[i][j], f"Octahedron cut decomposition mismatch at ({i},{j})")

    # 4. K_{2,3} (5-point Bandelt-Dress split-prime)
    k23 = [[Fraction(0 if i == j else (1 if (i < 2) != (j < 2) else 2)) for j in range(5)] for i in range(5)]
    check_metric("K_{2,3}", 5, k23)
    n_k23 = count_nonzero_splits(5, k23)
    require(n_k23 == 0, "K_{2,3} must be strictly split-prime (0 nonzero splits)")
    v_k23 = neg_type_eval(5, k23, [Fraction(-1), Fraction(-2), Fraction(1), Fraction(1), Fraction(1)], squared=False)
    require(v_k23 == 2, "K_{2,3} cut-cone failure mismatch")
    require(neg_type_eval(5, k23, [Fraction(-1), Fraction(-1), Fraction(0), Fraction(1), Fraction(1)],
                          squared=True) == 8, "K_{2,3} Schoenberg failure mismatch")

    # 5. K_{3,3} (6-point Bandelt-Dress split-prime)
    k33 = [[Fraction(0 if i == j else (1 if (i < 3) != (j < 3) else 2)) for j in range(6)] for i in range(6)]
    check_metric("K_{3,3}", 6, k33)
    n_k33 = count_nonzero_splits(6, k33)
    require(n_k33 == 0, "K_{3,3} must be strictly split-prime (0 nonzero splits)")
    v_k33 = neg_type_eval(6, k33, [Fraction(-1), Fraction(-1), Fraction(-1), Fraction(1), Fraction(1), Fraction(1)],
                          squared=False)
    require(v_k33 == 6, "K_{3,3} symmetric cut-cone failure mismatch")
    require(neg_type_eval(6, k33, [Fraction(-1), Fraction(-1), Fraction(0), Fraction(0), Fraction(1), Fraction(1)],
                          squared=True) == 8, "K_{3,3} Schoenberg failure mismatch")

    # Planted-error negative control: tampered Euclidean square DOES satisfy Schoenberg PSD!
    sq_d2 = [
        [Fraction(0), Fraction(1), Fraction(2), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(1), Fraction(2)],
        [Fraction(2), Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(2), Fraction(1), Fraction(0)],
    ]
    e_sq = sum(w_i * w_j * sq_d2[i][j]
               for i, w_i in enumerate([Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)])
               for j, w_j in enumerate([Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)]))
    require(e_sq == 0, f"Euclidean square parallelogram energy should be 0, got {e_sq}")

    return {
        "krein_5d_midDefect": str(mid_def),
        "pell_boost_8steps_conserved": True,
        "starKernel_unit_det": det_star,
        "c4_nonzero_splits": n_c4,
        "octahedron_nonzero_splits": n_oct,
        "k23_nonzero_splits": n_k23,
        "k23_cut_cone_violation": str(v_k23),
        "k33_nonzero_splits": n_k33,
        "k33_cut_cone_violation": str(v_k33),
        "euclidean_square_control_energy": str(e_sq),
        "verdict": "PASS",
    }


def mutation_controls() -> dict:
    """Perturb one coefficient / entry at a time and require the corresponding check to fail."""
    A = Fraction(59, 50)
    base1 = dict(A=A, k=Fraction(707, 500), c3=Fraction(1707, 250), r0=Fraction(221, 500),
                 rem_th=Fraction(114761, 62500000), rem_0=Fraction(24758546, 31250000000),
                 rem_k=Fraction(151, 250000))
    base2 = dict(beta=Fraction(6, 25), A=A, s0=Fraction(77, 100), qa=Fraction(321, 1250),
                 s1=Fraction(4201, 5136), rem2=Fraction(20323, 20544000))
    require(step1_ok(**base1) and step2_ok(**base2), "unmutated certificates must pass")
    one = Fraction(1, 1000)
    rejected = 0
    for key in base1:
        mutated = dict(base1)
        mutated[key] = mutated[key] + one
        require(not step1_ok(**mutated), f"mutation of Step 1 coefficient {key} was not detected")
        rejected += 1
    for key in base2:
        mutated = dict(base2)
        mutated[key] = mutated[key] + one
        require(not step2_ok(**mutated), f"mutation of Step 2 coefficient {key} was not detected")
        rejected += 1
    # switching identity: wrong weight must change the value on the coefficient basis
    require(switching_value((0, 1, 0, 0, 0, 0)) == 1, "switching identity baseline")
    require(switching_value((0, 1, 0, 0, 0, 0), w=(2, 1)) != 1, "switching weight mutation not detected")
    rejected += 1
    # metric: perturbing one K_{2,3} entry must break the stored negative-type value 2 or the metric axioms
    k23 = [[Fraction(0 if i == j else (1 if (i < 2) != (j < 2) else 2)) for j in range(5)] for i in range(5)]
    w = [Fraction(-1), Fraction(-2), Fraction(1), Fraction(1), Fraction(1)]

    def energy(d):
        return sum(w[i] * w[j] * d[i][j] for i in range(5) for j in range(5))

    require(energy(k23) == 2, "K_{2,3} baseline energy")
    mutated = [row[:] for row in k23]
    mutated[0][2] = mutated[2][0] = Fraction(2)
    require(energy(mutated) != 2, "K_{2,3} entry mutation not detected")
    rejected += 1
    # a metric violating the triangle inequality is rejected by the same test used by check_metric
    bad = [row[:] for row in k23]
    bad[2][3] = bad[3][2] = Fraction(5)
    tri_ok = all(bad[i][j] <= bad[i][k] + bad[k][j] for i in range(5) for j in range(5) for k in range(5))
    require(not tri_ok, "triangle-inequality mutation not detected")
    rejected += 1
    return {"mutations_rejected": rejected, "verdict": "PASS"}


def main() -> int:
    report = {
        "self_ast_audit": self_ast_audit(),
        "q2_sub87_and_binary_sub63": verify_q2_sos_certificates(),
        "general_dim_krein_hierarchy": verify_krein_and_metric_hierarchy(),
        "mutation_controls": mutation_controls(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
