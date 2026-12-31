#!/usr/bin/env python3
"""verify_glennie_global_j3o.py -- exact, zero-float, standard-library certificate for

  THEOREM.  sup |Q(A,B,C)| over all spin-1 triples of J3(O) equals 4/27, where
            Q(A,B,C) = (1/3) <G8(A,B,C), C> = <C, (U_B U_A - U_A U_B) U_C (A o B)>.

Coordinates of X in J3(O) (27 reals): X = (d1,d2,d3 | x1,x2,x3), x1 = X23, x2 = X31, x3 = X12.
Arithmetic: int, Fraction, integer polynomials, Q(sqrt2,sqrt3).  No division operator is used.

Fail-closed protocol.  MANIFEST lists every check ID, in order, section by section.  CHECK()
accepts only the next ID of the manifest and only the value True; anything else prints one FAIL
line and raises SystemExit(1).  Loops are counted: every(cases, n) is True only if exactly n
cases ran and all held.  After the run the recorded list must equal the manifest and have length
EXPECTED_COUNT.  Everything runs in one process, so no result can be reused or repeated.
Option: --json FILE.  Exit code 0 iff the manifest is complete and every check passed.
"""
import ast
import json
import math
import sys
from fractions import Fraction as F

MANIFEST = (
    ("guards", (
        "S0.no_bare_asserts",
        "S0.no_true_division",
        "S0.only_int_str_bool_none_literals",
        "S0.no_inexact_or_dynamic_names",
        "S0.math_used_only_for_isqrt_and_lcm",
        "S0.stdlib_imports_only",
        "S0.completeness_guard_rejects_tampering",
        "S0.check_gate_refuses_non_True_and_unlisted_IDs",
        "S0.counted_loops_reject_vacuity",
    )),
    ("algebra", (
        "S1.octonion_table_equals_independent_Fano_table",
        "S1.norm_multiplicative_symbolic_|xy|^2=|x|^2|y|^2",
        "S1.alternative_symbolic",
        "S1.linearised_norm_laws_symbolic",
        "S1.nonassociative_e1_e2_e4",
        "S1.Jordan_table_equals_octonion_matrix_product",
        "S1.trace_form_associative_<XoY,Z>=<X,YoZ>",
        "S1.trace_of_multiplication_operator_is_9_tr",
        "S1.Q_agrees_with_independent_oracle_off_slice",
        "S1.G8_all_27_coordinates_agree_with_independent_oracle_off_slice",
        "S1.<G8,C>=3Q_off_slice",
        "S1.G8_vanishes_on_dense_H3(H)_triples",
    )),
    ("identity", (
        "S4.MASTER_IDENTITY_Q=-2V(c)Im(x1x2x3)[z1(z2z3)]_e1",
        "S4.every_monomial_has_multidegree_(3,3,3)",
        "S4.shift_invariance_and_no_diagonal_dependence",
        "S4.[z1(z2z3)]_e1=-Im_det_M",
        "S4.det[A,C]=2i_V(c)_Im(x1x2x3)",
        "S4.BEDROCK_Q=Im_det[A,C]*Im_det_M_B",
        "S4.antisymmetry_all_transpositions_on_slice",
        "S4.nonzero_commutator_with_Q=0",
        "S4.independent_transverse_rows_with_Q=0",
    )),
    ("witness", (
        "S6.Q(A*,B*,C*)=4/27_exactly",
        "S6.A*,B*,C*_spin1_X^3=X_trX=0_trX^2=2",
        "S6.maximiser_frames_pairwise_mutually_unbiased",
        "S6.rescaled_witness_lies_in_Z[sqrt2]",
        "S6.canonical_slice_maximisers_signed_values",
    )),
    ("reduction_symbolic", (
        "S3.phi_u_is_automorphism_for_all_|u|=1",
        "S3.real_plane_rotation_is_automorphism",
        "S3.cyclic_permutation_is_automorphism",
        "S3.jacobi_step_preserves_|x1|^2+|x2|^2",
        "S3.step2b_real_x1_is_fixed",
        "S3.step2b_x2_becomes_real",
        "S3.fixer_of_both_unit_slot_vectors_has_dim_14",
        "S3.fixer_acts_on_Im_x3_with_orbit_dim_6",
    )),
    ("reduction_constructive", (
        "S3.step1_jacobi_executed_all_slots_incl_equal_diagonal",
        "S3.step2c_every_imaginary_unit_moves_to_e1_by_Aut(O)",
        "S3.step2_normal_form_reached",
        "S3.step2_composite_is_automorphism",
        "S3.step2_composite_fixes_the_diagonal_frame_and_C",
        "S3.step2_vanishing_slots_are_skipped",
        "S3.step2_Q_invariant_and_equal_to_master_formula",
    )),
    ("bounds", (
        "S5.AMGM_certificate",
        "S5.trX^2=sum_d^2+2sum|x_i|^2",
        "S5.projection_|z|<=|x|",
        "S5.V^2=t2^3/2-27det^2_for_trace_0",
        "S5.slot_product_A_|x1|^2|x2|^2|x3|^2-Im^2=Re^2",
        "S5.slot_product_B_|z1|^2|z2|^2|z3|^2-h^2=sum_of_squares",
        "S5.bound_chain_Q^2<=(4/27)^2_link_by_link",
        "S5.frame_constant_V(1,0,-1)=2_and_(4/27)/2^3=1/54",
        "S5.frame_factorisation_Q=Phi*V(a)V(b)V(c)_symbolic",
    )),
    ("equality", (
        "S8.hadamard_|z1|^2|z2|^2|z3|^2-|det|^2=sum_of_squares",
        "S8.left_multiplication_by_C_is_complex_scalar_multiplication",
        "S8.C-part_of_xy_is_hermitian",
        "S8.C-part_of_x(yz)_is_-det",
        "S8.SU(3)_moves_any_optimal_B_to_any_other_of_equal_sign",
        "S8.U(3)_elements_of_determinant_i_do_not_extend",
        "S8.signed_permutations_are_automorphisms_and_preserve_Q",
        "S8.argument_permutations_change_Q_by_the_sign_character",
        "S8.scrambled_maximisers_reduce_to_the_canonical_triple",
        "S8.Lie_stabiliser_of_(C,A)_has_dim_8",
        "S8.Lie_stabiliser_of_(A,B,C)_is_0",
        "S8.canonical_triples_generate_J3O",
        "S8.witness_(A*,B*,C*)_generates_J3O",
        "S8.e1_e2_e4_generate_O",
        "S8.finite_subgroup_enumeration_stabiliser_order_1",
    )),
    ("direct", (
        "S9.universal_bound_on_dense_J3O_triples",
        "S9.frame_bound_on_dense_J3O_triples",
        "S9.frame_bound_is_attained_for_non_spin1_spectra",
        "S9.exact_field_laws_and_signs_in_Q(sqrt2)",
    )),
    ("derivations", (
        "S2.basis_size_24+28=52",
        "S2.every_D_k_is_a_derivation",
        "S2.dim_span_D_1..D_52_is_52",
        "S2.all_351_inner_derivations_in_span",
        "S2.derivation_equations_hold_for_all_52_D_k",
        "S2.dim_Der_J3O_at_most_52",
        "S2.orbit_tangent_at_C0_dim_24",
        "S2.24_Peirce_derivations_span_tangent",
        "S2.stabiliser_is_the_28_dim_so8",
    )),
    ("variation", (
        "S7.gradient_formula_at_a_non_stationary_point",
        "S7.scaled_value_Q'=32",
        "S7.euler_<grad_s,X_s>=3Q'",
        "S7.gradient_zero_on_all_of_f4^3",
        "S7.each_orbit_tangent_dim_24",
        "S7.hessian_form_equals_second_order_Taylor_coefficient",
        "S7.hessian_72x72_symmetric",
        "S7.hessian_inertia_(0,20,52)",
        "S7.hessian_48x48_fixing_C_inertia_(0,20,28)",
        "S7.diagonal_f4_in_tangent_coordinates",
        "S7.diagonal_f4_orbit_dim_52",
        "S7.hessian_kills_diagonal_f4",
        "S7.exact_hessian_spectrum",
    )),
    ("definition", (
        "S4.Q_direct_equals_adjoint_form_symbolic",
        "S4.<G8(A,B,C),C>=3Q_symbolic_on_slice",
    )),
)
EXPECTED_COUNT = 102
RESULTS = []


def manifest_ids(manifest):
    return [i for _, ids in manifest for i in ids]


def completeness_error(got, manifest, count):
    """'' iff the list of recorded IDs is exactly the manifest, without repetition, and has size count"""
    want = manifest_ids(manifest)
    if len(set(want)) != len(want):
        return "manifest repeats an ID"
    if count <= 0 or len(want) != count:
        return "manifest has %d IDs, expected %d" % (len(want), count)
    if len(got) != count:
        return "%d checks recorded, expected %d" % (len(got), count)
    if list(got) != want:
        return "recorded IDs differ from the manifest"
    return ""


def fail(name, detail=""):
    print("FAIL " + name + ("  -- " + detail if detail else ""))
    raise SystemExit(1)


def refusal(name, cond, position, want):
    """None if the check is acceptable at this position of the manifest, else (failing ID, reason)"""
    if position >= len(want) or want[position] != name:
        return "GUARD.unexpected_check_id", "%s at position %d" % (name, position)
    if cond is not True:
        return name, "condition is %r" % (cond,)
    return None


def CHECK(name, cond, detail=""):
    no = refusal(name, cond, len(RESULTS), manifest_ids(MANIFEST))
    if no is not None:
        fail(*no)
    RESULTS.append({"check": name, "pass": True, "detail": str(detail)})
    print("PASS " + name + ("  -- " + str(detail) if detail else ""))


def every(cases, n):
    """True iff exactly n cases were produced and each one is the boolean True"""
    seen = 0
    for c in cases:
        if c is not True:
            return False
        seen += 1
    return seen == n


# ------------------------------------------------------------------ integer polynomials
BITS = 3                                   # exponents 0..7 per variable, packed in one int


class Poly:
    __slots__ = ("t",)

    def __init__(self, t=None):
        self.t = t if t is not None else {}

    @staticmethod
    def lift(x):
        if isinstance(x, Poly):
            return x
        return Poly({0: x}) if x != 0 else Poly()

    @staticmethod
    def var(n):
        return Poly({1 << (BITS * n): 1})

    def __add__(self, o):
        r = dict(self.t)
        for k, v in Poly.lift(o).t.items():
            r[k] = r.get(k, 0) + v
        return Poly({k: v for k, v in r.items() if v != 0})

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-Poly.lift(o))

    def __rsub__(self, o):
        return Poly.lift(o) - self

    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly({k: v * o for k, v in self.t.items()} if o != 0 else {})
        r = {}
        for k, v in self.t.items():
            for l, w in Poly.lift(o).t.items():
                r[k + l] = r.get(k + l, 0) + v * w
        return Poly({k: v for k, v in r.items() if v != 0})

    __rmul__ = __mul__

    def __eq__(self, o):
        return self.t == Poly.lift(o).t

    __hash__ = None

    def degree(self, n):
        return max([(k >> (BITS * n)) & 7 for k in self.t] or [0])

    def reduce_square(self, n, repl):
        """substitute var_n^2 -> repl until var_n has degree <= 1"""
        out = Poly()
        for k, v in self.t.items():
            e = (k >> (BITS * n)) & 7
            p = Poly({k - ((e - e % 2) << (BITS * n)): v})
            for _ in range(e // 2):
                p = p * repl
            out = out + p
        return out


# ------------------------------------------------------------------ Q(sqrt2, sqrt3)
class K:
    """a + b r2 + c r3 + d r6"""
    __slots__ = ("c",)
    SCALE = (1, 2, 3, 6)

    def __init__(self, *c):
        self.c = tuple(c) + (0,) * (4 - len(c))

    @staticmethod
    def lift(x):
        return x if isinstance(x, K) else K(x)

    def __add__(self, o):
        return K(*[a + b for a, b in zip(self.c, K.lift(o).c)])

    __radd__ = __add__

    def __neg__(self):
        return K(*[-a for a in self.c])

    def __sub__(self, o):
        return self + (-K.lift(o))

    def __rsub__(self, o):
        return K.lift(o) - self

    def __mul__(self, o):
        o = K.lift(o).c
        r = [0, 0, 0, 0]
        for m, a in enumerate(self.c):
            if a:
                for n, b in enumerate(o):
                    if b:
                        r[m ^ n] += K.SCALE[m & n] * a * b
        return K(*r)

    __rmul__ = __mul__

    def __eq__(self, o):
        return self.c == K.lift(o).c

    __hash__ = None


# ------------------------------------------------------------------ Q(sqrt2) and dual numbers
class R2:
    """a + b sqrt2 with exact sign"""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a, self.b = a, b

    @staticmethod
    def lift(x):
        return x if isinstance(x, R2) else R2(x)

    def __add__(self, o):
        o = R2.lift(o)
        return R2(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return R2(-self.a, -self.b)

    def __sub__(self, o):
        o = R2.lift(o)
        return R2(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return R2.lift(o) - self

    def __mul__(self, o):
        if not isinstance(o, R2):
            return R2(self.a * o, self.b * o)
        return R2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __eq__(self, o):
        o = R2.lift(o)
        return self.a == o.a and self.b == o.b

    __hash__ = None

    def inv(self):
        n = F(1, 1) * (self.a * self.a - 2 * self.b * self.b)
        i = F(n.denominator, n.numerator)
        return R2(self.a * i, -self.b * i)

    def sign(self):
        sa, sb = (self.a > 0) - (self.a < 0), (self.b > 0) - (self.b < 0)
        if sa == sb or sb == 0:
            return sa
        if sa == 0:
            return sb
        d = self.a * self.a - 2 * self.b * self.b      # nonzero: sqrt2 is irrational
        return sa if d > 0 else sb


class Dual:
    """x + eps y over R2, eps^2 = 0"""
    __slots__ = ("x", "y")

    def __init__(self, x, y):
        self.x, self.y = x, y

    @staticmethod
    def lift(o):
        return o if isinstance(o, Dual) else Dual(R2.lift(o), R2())

    def __add__(self, o):
        o = Dual.lift(o)
        return Dual(self.x + o.x, self.y + o.y)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.x, -self.y)

    def __sub__(self, o):
        return self + (-Dual.lift(o))

    def __mul__(self, o):
        if isinstance(o, int):
            return Dual(self.x * o, self.y * o)
        o = Dual.lift(o)
        return Dual(self.x * o.x, self.x * o.y + self.y * o.x)

    __rmul__ = __mul__

    def __eq__(self, o):
        o = Dual.lift(o)
        return self.x == o.x and self.y == o.y

    __hash__ = None


# ------------------------------------------------------------------ octonions (Cayley-Dickson)
def cj(k):
    return 1 if k == 0 else -1


def cd(n, i, j):
    """e_i e_j = s e_k ; doubling (a,b)(c,d) = (ac - d* b, da + b c*)"""
    if n == 1:
        return 1, 0
    h = n // 2
    if i < h and j < h:
        return cd(h, i, j)
    if i < h:
        s, k = cd(h, j - h, i)
        return s, k + h
    if j < h:
        s, k = cd(h, i - h, j)
        return s * cj(j), k + h
    s, k = cd(h, j - h, i - h)
    return -s * cj(j - h), k


OT = [[cd(8, i, j) for j in range(8)] for i in range(8)]


def omul(x, y):
    r = [0] * 8
    for i in range(8):
        if not (x[i] == 0):
            for j in range(8):
                if not (y[j] == 0):
                    s, k = OT[i][j]
                    r[k] = r[k] + x[i] * y[j] * s
    return r


def oconj(x):
    return [x[0]] + [-t for t in x[1:]]


def oadd(x, y):
    return [a + b for a, b in zip(x, y)]


def dot(x, y):
    r = 0
    for a, b in zip(x, y, strict=True):
        r = r + a * b
    return r


def veq(x, y):
    return len(x) == len(y) and all(bool(a == b) for a, b in zip(x, y))


# ------------------------------------------------------------------ J3(O): P(X,Y) = XY + YX = 2 XoY
OFF = {1: 3, 2: 11, 3: 19}
ADJ = {1: (1, 2), 2: (2, 0), 3: (0, 1)}
CYC = ((1, 2, 3), (2, 3, 1), (3, 1, 2))
METRIC = [1] * 3 + [2] * 24                 # <X,Y> = tr(XoY)


def build_table():
    tab = {}

    def put(i, j, k, c):
        tab[(i, j, k)] = tab.get((i, j, k), 0) + c
    for i in range(3):
        put(i, i, i, 2)
    for s in OFF:
        for e in range(8):
            u = OFF[s] + e
            for d in ADJ[s]:
                put(d, u, u, 1)
                put(u, d, u, 1)
                put(u, u, d, 2)
    for a, b, c in CYC:                     # slot c receives conj(x_a y_b + y_a x_b)
        for i in range(8):
            for j in range(8):
                s, k = OT[i][j]
                s = s * cj(k)
                put(OFF[a] + i, OFF[b] + j, OFF[c] + k, s)
                put(OFF[b] + j, OFF[a] + i, OFF[c] + k, s)
    rows = [[] for _ in range(27)]
    for (i, j, k), c in tab.items():
        rows[i].append((j, k, c))
    return rows


ROWS = build_table()


def P_poly(x, y):
    """P for polynomial entries, accumulating in place"""
    acc = [{} for _ in range(27)]
    ys = [list(Poly.lift(t).t.items()) for t in y]
    for i in range(27):
        xi = Poly.lift(x[i]).t
        if not xi:
            continue
        for j, k, c in ROWS[i]:
            if ys[j]:
                r = acc[k]
                get = r.get
                for m, v in xi.items():
                    v = v * c
                    for l, w in ys[j]:
                        r[m + l] = get(m + l, 0) + v * w
    return [Poly({m: v for m, v in r.items() if v != 0}) for r in acc]


def P(x, y):
    if any(isinstance(t, Poly) for t in x) or any(isinstance(t, Poly) for t in y):
        return P_poly(x, y)
    r = [0] * 27
    nz = [not (t == 0) for t in y]
    for i in range(27):
        xi = x[i]
        if xi == 0:
            continue
        for j, k, c in ROWS[i]:
            if nz[j]:
                t = xi * y[j]
                r[k] = r[k] + (t if c == 1 else t * c)
    return r


def add(x, y, c=1):
    return [a + b * c for a, b in zip(x, y, strict=True)]


def scal(c, x):
    return [a * c for a in x]


def ip(x, y):
    r = 0
    for a, b, g in zip(x, y, METRIC, strict=True):
        if not (a == 0 or b == 0):
            r = r + a * b * g
    return r


def U4(x, y):
    """4 U_x y = 4 (2 x(xy) - x^2 y)"""
    return add(scal(2, P(x, P(x, y))), P(P(x, x), y), -1)


def Q128(a, b, c):
    """128 <c, (U_b U_a - U_a U_b) U_c (a o b)>"""
    w = U4(c, P(a, b))
    return ip(c, add(U4(b, U4(a, w)), U4(a, U4(b, w)), -1))


def Q128_adj(a, b, c):
    """same, using self-adjointness of U (cheaper symbolically)"""
    return ip(add(U4(a, U4(b, c)), U4(b, U4(a, c)), -1), U4(c, P(a, b)))


def grad128(a, b, c):
    """trace-form gradient of 128 Q in its third slot"""
    def m(t):
        return add(U4(b, U4(a, t)), U4(a, U4(b, t)), -1)
    w = P(a, b)
    z = scal(-1, m(c))
    g = add(m(U4(c, w)), P(z, P(c, w)), 2)
    g = add(g, P(P(c, z), w), 2)
    return add(g, P(c, P(z, w)), -2)


def E(i):
    return [1 if k == i else 0 for k in range(27)]


def slot(x, s):
    return x[OFF[s]:OFF[s] + 8]


def elem(d, x1, x2, x3):
    return list(d) + list(x1) + list(x2) + list(x3)


def oct_(**kw):
    r = [0] * 8
    for k, v in kw.items():
        r[int(k[1:])] = v
    return r


O0 = [0] * 8


# ------------------------------------------------------------------ independent oracle
# Octonions from seven oriented Fano lines (no Cayley-Dickson recursion), honest 3x3 octonion
# matrices, and the unscaled Jordan product with Fractions.  Shares no table with the code above.
FANO = ((1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 4, 7), (1, 7, 6), (2, 5, 7), (3, 6, 5))


def fano_table():
    t = {}
    for i in range(8):
        t[(0, i)] = t[(i, 0)] = (1, i)
        if i:
            t[(i, i)] = (-1, 0)
    for line in FANO:
        for r in range(3):
            a, b, c = line[r], line[(r + 1) % 3], line[(r + 2) % 3]
            t[(a, b)], t[(b, a)] = (1, c), (-1, c)
    return t


FT = fano_table()


def fmul(x, y):
    r = [0] * 8
    for i in range(8):
        for j in range(8):
            if x[i] != 0 and y[j] != 0:
                s, k = FT[(i, j)]
                r[k] += s * x[i] * y[j]
    return r


def to_matrix(x):
    M = [[[x[i]] + [0] * 7 if i == j else None for j in range(3)] for i in range(3)]
    for (i, j), s in (((1, 2), 1), ((2, 0), 2), ((0, 1), 3)):
        M[i][j] = slot(x, s)
        M[j][i] = oconj(slot(x, s))
    return M


def from_matrix(M):
    return [M[0][0][0], M[1][1][0], M[2][2][0]] + list(M[1][2]) + list(M[2][0]) + list(M[0][1])


def mat_lc(*terms):
    """linear combination of octonion matrices"""
    return [[[sum(c * X[i][j][k] for c, X in terms) for k in range(8)] for j in range(3)] for i in range(3)]


def matmul(X, Y):
    return [[[sum(v) for v in zip(*[fmul(X[i][k], Y[k][j]) for k in range(3)], strict=True)]
             for j in range(3)] for i in range(3)]


def mat_jordan(X, Y):
    return mat_lc((F(1, 2), matmul(X, Y)), (F(1, 2), matmul(Y, X)))


def mat_U(X, Y):
    return mat_lc((2, mat_jordan(X, mat_jordan(X, Y))), (-1, mat_jordan(mat_jordan(X, X), Y)))


def mat_triple(X, Y, Z):
    """{X,Y,Z}, normalised so that {X,Y,X} = 2 U_X Y"""
    return mat_lc((2, mat_jordan(mat_jordan(X, Y), Z)), (2, mat_jordan(mat_jordan(Z, Y), X)),
                  (-2, mat_jordan(mat_jordan(X, Z), Y)))


def mat_H8(X, Y, Z):
    w = mat_jordan(X, Y)
    return mat_lc((1, mat_triple(mat_U(X, mat_U(Y, Z)), Z, w)), (-1, mat_U(X, mat_U(Y, mat_U(Z, w)))))


def mat_trace_form(X, Y):
    T = mat_jordan(X, Y)
    return T[0][0][0] + T[1][1][0] + T[2][2][0]


# ------------------------------------------------------------------ G8 in the fast coordinates
def triple2(X, Y, Z):                       # 2{X,Y,Z}, P-scaled
    return add(add(P(P(X, Y), Z), P(P(Z, Y), X)), P(P(X, Z), Y), -1)


def H8_128(X, Y, Z):                        # 128 H8 = 128({U_X U_Y Z, Z, XoY} - U_X U_Y U_Z (XoY))
    W = P(X, Y)
    return add(scal(2, triple2(U4(X, U4(Y, Z)), Z, W)), U4(X, U4(Y, U4(Z, W))), -1)


def G8_128(A, B, C):
    return add(H8_128(A, B, C), H8_128(B, A, C), -1)


# ------------------------------------------------------------------ exact linear algebra
def rref_rank(rows, ncol, inv, zero=lambda v: v == 0):
    """rank by sparse exact elimination; rows = list of dict col->value"""
    piv = {}
    for row in rows:
        row = {k: v for k, v in row.items() if not zero(v)}
        while row:
            c = min(row)
            if c not in piv:
                f = inv(row[c])
                piv[c] = {k: v * f for k, v in row.items()}
                break
            f = row[c]
            for k, v in piv[c].items():
                t = row.get(k, 0) - f * v
                if zero(t):
                    row.pop(k, None)
                else:
                    row[k] = t
            if c in row:
                fail("GUARD.elimination_stalled")
    return len(piv)


def qinv(v):
    v = F(v)
    return F(v.denominator, v.numerator)


def rank_q(vecs):
    return rref_rank([{k: v for k, v in enumerate(x)} for x in vecs], None, qinv)


def rank_r2(vecs):
    return rref_rank([{k: R2.lift(v) for k, v in enumerate(x)} for x in vecs], None, lambda v: v.inv())


def independent_r2(vecs):
    """indices of a greedy maximal independent subset"""
    piv, idx = {}, []
    for n, x in enumerate(vecs):
        row = {k: R2.lift(v) for k, v in enumerate(x) if not (v == 0)}
        while row:
            c = min(row)
            if c not in piv:
                f = row[c].inv()
                piv[c] = {k: v * f for k, v in row.items()}
                idx.append(n)
                break
            f = row[c]
            for k, v in piv[c].items():
                t = row.get(k, 0) - f * v
                if t == 0:
                    row.pop(k, None)
                else:
                    row[k] = t
            if c in row:
                fail("GUARD.elimination_stalled")
    return idx


def solve_r2(cols, targets):
    """coordinates of each target in the independent list cols (or None)"""
    n, m, T = len(cols), len(cols[0]), len(targets)
    M = [[R2.lift(c[i]) for c in cols] + [R2.lift(t[i]) for t in targets] for i in range(m)]
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if not (M[i][c] == 0)), None)
        if p is None:
            return None
        M[r], M[p] = M[p], M[r]
        f = M[r][c].inv()
        M[r] = [v * f if not (v == 0) else v for v in M[r]]
        for i in range(m):
            if i != r and not (M[i][c] == 0):
                g = M[i][c]
                M[i] = [a if b == 0 else a - g * b for a, b in zip(M[i], M[r])]
        r += 1
    if any(not (v == 0) for row in M[n:] for v in row[n:]):
        return None
    return [[M[i][n + t] for i in range(n)] for t in range(T)]


def inertia(M):
    """(n+, n-, n0) of a symmetric matrix over Q(sqrt2) by congruence LDL^T"""
    n = len(M)
    M = [[R2.lift(v) for v in r] for r in M]
    alive, pos, neg = list(range(n)), 0, 0
    while alive:
        p = next((i for i in alive if not (M[i][i] == 0)), None)
        if p is None:
            pair = next(((i, j) for i in alive for j in alive if not (M[i][j] == 0)), None)
            if pair is None:
                break
            i, j = pair                      # row_i += row_j, col_i += col_j
            for k in range(n):
                M[i][k] = M[i][k] + M[j][k]
            for k in range(n):
                M[k][i] = M[k][i] + M[k][j]
            p = i
        s = M[p][p].sign()
        pos, neg = pos + (s > 0), neg + (s < 0)
        f = M[p][p].inv()
        alive.remove(p)
        nzc = [k for k in alive if not (M[p][k] == 0)]
        for i in nzc:
            g = M[i][p] * f
            for k in nzc:
                M[i][k] = M[i][k] - g * M[p][k]
    return pos, neg, n - pos - neg


# ------------------------------------------------------------------ deterministic integers
class LCG:
    def __init__(self, s):
        self.s = s

    def z(self, m=3):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.s >> 33) % (2 * m + 1) - m

    def vec(self, n=27):
        return [self.z() for _ in range(n)]

    def pick(self, options):
        return options[self.z(len(options) * 50) % len(options)]


# ------------------------------------------------------------------ explicit automorphisms
ID3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]


def qsqrt(v):
    """nonnegative rational square root, or None"""
    v = F(v)
    n, d = math.isqrt(v.numerator), math.isqrt(v.denominator)
    return F(n, d) if n * n == v.numerator and d * d == v.denominator else None


def integral(rows):
    """(common denominator L, L * rows) with integer entries"""
    m = math.lcm(*[F(v).denominator for row in rows for v in row])
    return m, [[int(m * v) for v in row] for row in rows]


def is_zero(x):
    return all(bool(t == 0) for t in x)


def tri(u, s, x):
    """phi_{u,s}: x_s -> u x_s, x_{s+1} -> x_{s+1} u, x_{s+2} -> u* x_{s+2} u*, diagonal fixed (|u| = 1)"""
    ub, t, r = oconj(u), s % 3 + 1, (s + 1) % 3 + 1
    y = {s: omul(u, slot(x, s)), t: omul(slot(x, t), u), r: omul(omul(ub, slot(x, r)), ub)}
    return elem(x[:3], y[1], y[2], y[3])


def lin(img, v):
    """the linear map with images img[k] of the k-th basis vector, applied to v"""
    r = [0] * len(img[0])
    for c, w in zip(v, img, strict=True):
        if c != 0:
            r = [a + c * b if b != 0 else a for a, b in zip(r, w, strict=True)]
    return r


def on_slots(g, x):
    """an octonion map g (list of images) acting on the three slots at once"""
    return elem(x[:3], lin(g, slot(x, 1)), lin(g, slot(x, 2)), lin(g, slot(x, 3)))


def conj_real(R, x):
    """x -> R x R^T for a real 3x3 matrix R"""
    M = to_matrix(x)
    Z = [[[0] * 8 for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                for l in range(3):
                    if not (R[i][k] == 0 or R[j][l] == 0):
                        f = R[i][k] * R[j][l]
                        Z[i][j] = [a + f * b for a, b in zip(Z[i][j], M[k][l], strict=True)]
    return from_matrix(Z)


def images(f):
    return [f(E(i)) for i in range(27)]


def is_automorphism(img):
    """product rule on all 378 basis pairs, and the images span (so the map is bijective)"""
    m, J = integral(img)                     # J = m * img has integer entries
    ok = every((P(J[i], J[j]) == scal(m, lin(J, P(E(i), E(j)))) for i in range(27) for j in range(i, 27)), 378)
    return ok and rank_q(J) == 27


def is_oct_automorphism(g):
    e = OCT_E
    return every((veq(omul(g[i], g[j]), lin(g, omul(e[i], e[j]))) for i in range(8) for j in range(8)), 64) \
        and rank_q(g) == 8


OCT_E = [[1 if k == i else 0 for k in range(8)] for i in range(8)]


def mirror(n, x):
    """reflection of x in the hyperplane orthogonal to n; the identity when n = 0"""
    if is_zero(n):
        return list(x)
    f = 2 * dot(x, n) * qinv(dot(n, n))
    return [a - f * b for a, b in zip(x, n, strict=True)]


def basic_triple(p):
    """for an imaginary unit p: units q, r with q orthogonal to 1,p and r orthogonal to 1,p,q,pq"""
    n1 = add(p, OCT_E[1], -1)
    q, t, w = (mirror(n1, OCT_E[k]) for k in (2, 3, 4))
    s = omul(p, q)
    return q, mirror(add(s, t, -1), w)


def from_triple(p, q, r):
    """the octonion map e1,e2,e4 -> p,q,r (images of e0..e7)"""
    s = omul(p, q)
    return [OCT_E[0], p, q, s, r, omul(p, r), omul(q, r), omul(s, r)]


def transpose(g):
    return [list(c) for c in zip(*g, strict=True)]


def perp_unit(w):
    """a rational imaginary unit b orthogonal to w, or None if the search finds none.  (Over the reals
    one always exists, the space of candidates being at least 6-dimensional.)"""
    for k in range(1, 8):
        if w[k] == 0:
            return OCT_E[k]
    for n in [O0] + [[int(k in (i, j, l)) for k in range(8)] for i in range(1, 8) for j in range(i + 1, 8) for l in range(j + 1, 8)]:
        y = mirror(n, w)
        for i in range(1, 8):
            for j in range(i + 1, 8):
                for k in range(j + 1, 8):
                    for l in range(k + 1, 8):
                        r = qsqrt(y[i] * y[i] + y[j] * y[j] + y[k] * y[k] + y[l] * y[l])
                        if r is not None and r != 0:
                            b, f = [0] * 8, qinv(r)
                            b[i], b[j], b[k], b[l] = -y[j] * f, y[i] * f, -y[l] * f, y[k] * f
                            return mirror(n, b)
    return None


def reduce_A(A):
    """Step 2 of the proof, executed.  Returns (steps, image of A), or None if some norm is irrational.
    A step whose slot (or imaginary part) vanishes is skipped."""
    steps, A = [], list(A)

    def go(tag, f):
        steps.append((tag, f))
        return f(A)
    x1 = slot(A, 1)
    if not is_zero(x1):                      # 2a: x1 -> |x1|
        r = qsqrt(dot(x1, x1))
        if r is None:
            return None
        u = scal(qinv(r), oconj(x1))
        A = go("2a", lambda x: tri(u, 1, x))
    x2 = slot(A, 2)
    if not is_zero(x2):                      # 2b: x2 -> |x2|, x1 unchanged
        r = qsqrt(dot(x2, x2))
        if r is None:
            return None
        w = scal(qinv(r), x2)
        b = perp_unit(w)
        if b is None:
            return None
        a = scal(-1, omul(b, w))
        A = go("2b", lambda x: tri(a, 2, tri(b, 2, x)))
    m = [0] + slot(A, 3)[1:]
    if not is_zero(m):                       # 2c: x3 -> alpha + beta e1, beta > 0, x1 and x2 unchanged
        r = qsqrt(dot(m, m))
        if r is None:
            return None
        p = scal(qinv(r), m)
        g = transpose(from_triple(p, *basic_triple(p)))
        A = go("2c", lambda x: on_slots(g, x))
    return steps, A


def run_steps(steps, x):
    for _, f in steps:
        x = f(x)
    return x


def in_normal_form(A):
    x1, x2, x3 = (slot(A, s) for s in (1, 2, 3))
    return is_zero(x1[1:]) and is_zero(x2[1:]) and is_zero(x3[2:]) and x1[0] >= 0 and x2[0] >= 0 and x3[1] >= 0


def jacobi(C):
    """Step 1 of the proof for C with exactly one nonzero slot: make it real, rotate it away"""
    s = next(t for t in (1, 2, 3) if not is_zero(slot(C, t)))
    x, (i, j) = slot(C, s), ADJ[s]
    rho = qsqrt(dot(x, x))
    if rho is None:
        return None
    u = scal(qinv(rho), oconj(x))
    gap = qsqrt((C[i] - C[j]) * (C[i] - C[j]) + 4 * rho * rho)
    if gap is None:
        return None
    lam = (C[i] + C[j] + gap) * F(1, 2)
    v = (rho, lam - C[i])
    n = qsqrt(v[0] * v[0] + v[1] * v[1])
    if n is None:
        return None
    c, z = v[0] * qinv(n), v[1] * qinv(n)
    R = [list(row) for row in ID3]
    R[i][i], R[i][j], R[j][i], R[j][j] = c, z, -z, c
    return lambda y: conj_real(R, tri(u, s, y))


def unit_oct(rng, lo=0):
    """random rational unit octonion with zero coordinates below lo"""
    while True:
        x = [0] * lo + rng.vec(8 - lo)
        r = qsqrt(dot(x, x))
        if r is not None and r != 0:
            return scal(qinv(r), x)


def rotation(rng):
    c, s = rng.pick(((F(3, 5), F(4, 5)), (F(-5, 13), F(12, 13)), (F(8, 17), F(-15, 17))))
    i, j = rng.pick(((0, 1), (1, 2), (2, 0)))
    R = [list(row) for row in ID3]
    R[i][i], R[i][j], R[j][i], R[j][j] = c, -s, s, c
    return R


DENSE_ROT = (((2, -1, 2), (2, 2, -1), (-1, 2, 2), 3), ((2, 3, 6), (3, -6, 2), (6, 2, -3), 7), ((1, 8, 4), (8, 1, -4), (4, -4, 7), 9))


def dense_rotation(rng):
    *rows, d = rng.pick(DENSE_ROT)
    p = rng.pick(PERMS)
    return [[F(rows[i][p[j]], d) for j in range(3)] for i in range(3)]


def random_automorphism(rng):
    """images of a dense rational automorphism of J3(O)"""
    r1, r2, r3 = dense_rotation(rng), dense_rotation(rng), dense_rotation(rng)
    u, v = unit_oct(rng), unit_oct(rng)
    return images(lambda x: conj_real(r3, tri(v, 2, conj_real(r2, tri(u, 1, conj_real(r1, x))))))


PERMS = ((0, 1, 2), (1, 2, 0), (2, 0, 1), (0, 2, 1), (2, 1, 0), (1, 0, 2))


def perm_matrix(p, sg=(1, 1, 1)):
    return [[sg[i] if j == p[i] else 0 for j in range(3)] for i in range(3)]


# ------------------------------------------------------------------ C^3 inside O, e1 = i
def cmul(p, q):
    return p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0]


def cbar(p):
    return p[0], -p[1]


def cadd(p, q):
    return p[0] + q[0], p[1] + q[1]


def c3(t):
    """complex coordinates of the C^3-part: (t2 + i t3, t4 + i t5, t6 - i t7)"""
    return (t[2], t[3]), (t[4], t[5]), (t[6], -t[7])


def c3_inv(z):
    return [0, 0, z[0][0], z[0][1], z[1][0], z[1][1], z[2][0], -z[2][1]]


def cmat(X, Y):
    out = []
    for row in X:
        r = []
        for k in range(3):
            t = (0, 0)
            for a, yrow in zip(row, Y, strict=True):
                t = cadd(t, cmul(a, yrow[k]))
            r.append(t)
        out.append(r)
    return out


def cstar(X):
    return [[cbar(X[j][i]) for j in range(3)] for i in range(3)]


def cdet(X):
    t = (0, 0)
    for p, s in zip(PERMS, (1, 1, 1, -1, -1, -1), strict=True):
        m = cmul(cmul(X[0][p[0]], X[1][p[1]]), X[2][p[2]])
        t = cadd(t, (s * m[0], s * m[1]))
    return t


CID = [[(1, 0) if i == j else (0, 0) for j in range(3)] for i in range(3)]


def cmat_eq(X, Y):
    return every((bool(a[0] == b[0] and a[1] == b[1]) for r, s in zip(X, Y, strict=True) for a, b in zip(r, s, strict=True)), 9)


def su3_map(Tt):
    """octonion map fixing 1, e1 and acting on C^3 row vectors by z -> z Tt"""
    return [OCT_E[0], OCT_E[1]] + [c3_inv(cmat([c3(OCT_E[k])] * 3, Tt)[0]) for k in range(2, 8)]


def random_unitary(rng, det):
    """Gaussian-rational unitary matrix with prescribed determinant (a unit Gaussian rational)"""
    N = CID
    for _ in range(4):
        R = [[(v, 0) for v in row] for row in rotation(rng)]
        ph = rng.pick(((F(3, 5), F(4, 5)), (0, 1), (F(-5, 13), F(12, 13))))
        k = rng.pick((0, 1, 2))
        D = [[(ph if i == k else (1, 0)) if i == j else (0, 0) for j in range(3)] for i in range(3)]
        N = cmat(cmat(N, R), D)
    f = cmul(det, cbar(cdet(N)))
    return cmat(N, [[(f if i == 2 else (1, 0)) if i == j else (0, 0) for j in range(3)] for i in range(3)])


# ================================================================== sections
def s0_guards():
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    nodes = list(ast.walk(tree))
    CHECK("S0.no_bare_asserts", len(nodes) > 10000 and not any(isinstance(n, ast.Assert) for n in nodes))
    CHECK("S0.no_true_division", not any(isinstance(n, ast.Div) for n in nodes))
    CHECK("S0.only_int_str_bool_none_literals",
          all(type(n.value) in (int, str, bool, type(None)) for n in nodes if isinstance(n, ast.Constant)))
    names = {n.id for n in nodes if isinstance(n, ast.Name)} | {n.attr for n in nodes if isinstance(n, ast.Attribute)}
    CHECK("S0.no_inexact_or_dynamic_names",
          not names & {"float", "complex", "eval", "exec", "__import__", "random", "getattr", "globals"})
    used = {n.attr for n in nodes if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name) and n.value.id == "math"}
    CHECK("S0.math_used_only_for_isqrt_and_lcm", used == {"isqrt", "lcm"})
    mods = {a.name for n in nodes if isinstance(n, ast.Import) for a in n.names} | \
           {n.module for n in nodes if isinstance(n, ast.ImportFrom)}
    CHECK("S0.stdlib_imports_only", mods == {"ast", "json", "math", "sys", "fractions"}, ", ".join(sorted(mods)))
    toy = (("s", ("a", "b")), ("t", ("c",)))
    bad = ((["a", "b"], toy, 3), ([], toy, 3), (["a", "b", "c", "c"], toy, 3), (["a", "b", "b"], toy, 3),
           (["b", "a", "c"], toy, 3), (["a", "b", "x"], toy, 3), (["a", "b", "c"], toy, 4), ([], (), 0),
           (["a", "a"], (("s", ("a", "a")),), 2))
    CHECK("S0.completeness_guard_rejects_tampering",
          every((completeness_error(*t) != "" for t in bad), 9) and completeness_error(["a", "b", "c"], toy, 3) == "",
          "dropped, empty, repeated, substituted, reordered, unknown, miscounted, empty suite, repeated manifest ID")
    no = [refusal(*t) for t in (("a", False, 0, ["a"]), ("a", 1, 0, ["a"]), ("a", None, 0, ["a"]), ("a", [True], 0, ["a"]),
                                ("b", True, 0, ["a", "b"]), ("a", True, 1, ["a"]), ("a", True, 0, []))]
    CHECK("S0.check_gate_refuses_non_True_and_unlisted_IDs", refusal("a", True, 0, ["a"]) is None and
          [t[0] for t in no if t is not None] == ["a"] * 4 + ["GUARD.unexpected_check_id"] * 3)
    CHECK("S0.counted_loops_reject_vacuity", every([True] * 3, 3) and not every([], 1) and not every([True] * 2, 3)
          and not every([True] * 4, 3) and not every([True, False, True], 3) and not every([1, 1, 1], 3))


def s1_algebra(rng):
    v = [Poly.var(i) for i in range(16)]
    x, y = v[:8], v[8:]
    CHECK("S1.octonion_table_equals_independent_Fano_table", every((OT[i][j] == FT[(i, j)] for i in range(8) for j in range(8)), 64)
          and len(FT) == 64, "Cayley-Dickson recursion against seven oriented lines")
    CHECK("S1.norm_multiplicative_symbolic_|xy|^2=|x|^2|y|^2",
          dot(omul(x, y), omul(x, y)) == dot(x, x) * dot(y, y), "16-variable polynomial identity")
    CHECK("S1.alternative_symbolic", veq(omul(x, omul(x, y)), omul(omul(x, x), y))
          and veq(omul(omul(y, x), x), omul(y, omul(x, x))))
    z = [Poly.var(i) for i in range(16, 24)]
    xy2 = 2 * dot(x, y)
    CHECK("S1.linearised_norm_laws_symbolic",
          veq(oadd(omul(x, omul(oconj(y), z)), omul(y, omul(oconj(x), z))), [xy2 * t for t in z])
          and veq(oadd(omul(omul(z, oconj(y)), x), omul(omul(z, oconj(x)), y)), [xy2 * t for t in z]),
          "x(y*z)+y(x*z) = 2<x,y>z = (zy*)x+(zx*)y, 24 variables")
    e = OCT_E
    CHECK("S1.nonassociative_e1_e2_e4", not veq(omul(omul(e[1], e[2]), e[4]), omul(e[1], omul(e[2], e[4]))))
    mats = [to_matrix(E(i)) for i in range(27)]
    CHECK("S1.Jordan_table_equals_octonion_matrix_product",
          every((veq(P(E(i), E(j)), scal(2, from_matrix(mat_jordan(mats[i], mats[j])))) for i in range(27) for j in range(27)), 729),
          "all 27x27 basis pairs, matrices over the independent Fano table")
    PB = [[P(E(i), E(j)) for j in range(27)] for i in range(27)]
    CHECK("S1.trace_form_associative_<XoY,Z>=<X,YoZ>",
          every((PB[i][j][k] * METRIC[k] == PB[j][k][i] * METRIC[i] for i in range(27) for j in range(27) for k in range(27)), 27 ** 3),
          "all 27^3 basis triples")
    CHECK("S1.trace_of_multiplication_operator_is_9_tr",
          every((sum(PB[i][k][k] for k in range(27)) == (18 if i < 3 else 0) for i in range(27)), 27),
          "Tr L_X = 9 tr X, so automorphisms preserve tr and the positive definite trace form")

    def oracle_cases():
        for _ in range(4):
            A, B, C = rng.vec(), rng.vec(), rng.vec()
            a, b, c = (to_matrix(t) for t in (A, B, C))
            w = mat_U(c, mat_jordan(a, b))
            q = mat_trace_form(c, mat_lc((1, mat_U(b, mat_U(a, w))), (-1, mat_U(a, mat_U(b, w)))))
            g = from_matrix(mat_lc((1, mat_H8(a, b, c)), (-1, mat_H8(b, a, c))))
            G = G8_128(A, B, C)
            yield q != 0 and 128 * q == Q128(A, B, C) and Q128(A, B, C) == Q128_adj(A, B, C)
            yield veq(G, scal(128, g)) and sum(t != 0 for t in G) == 27
            yield ip(G, C) == 3 * Q128(A, B, C)
    r = list(oracle_cases())
    CHECK("S1.Q_agrees_with_independent_oracle_off_slice", every(r[0::3], 4), "4 dense integer triples, all Q nonzero")
    CHECK("S1.G8_all_27_coordinates_agree_with_independent_oracle_off_slice", every(r[1::3], 4),
          "4 dense integer triples, all 108 coordinates nonzero")
    CHECK("S1.<G8,C>=3Q_off_slice", every(r[2::3], 4))

    def quaternionic():
        return [t if i < 3 or (i - 3) % 8 < 4 else 0 for i, t in enumerate(rng.vec())]
    CHECK("S1.G8_vanishes_on_dense_H3(H)_triples",
          every((is_zero(G8_128(quaternionic(), quaternionic(), quaternionic())) for _ in range(6)), 6),
          "H3(H) is special; the same code gives nonzero vectors on J3(O)")


def D_op(x, y):
    """matrix (list of image vectors) of 4[L_x, L_y] on the basis"""
    return [add(P(x, P(y, E(k))), P(y, P(x, E(k))), -1) for k in range(27)]


def act(D, v):
    r = [0] * 27
    for k in range(27):
        if not (v[k] == 0):
            for i in range(27):
                if D[k][i]:
                    r[i] = r[i] + v[k] * D[k][i]
    return r


def f4_basis():
    peirce = [D_op(E(i), E(OFF[s] + e)) for i, s in ((0, 3), (1, 1), (2, 2)) for e in range(8)]
    so8 = [D_op(E(3 + i), E(3 + j)) for i in range(8) for j in range(i)]
    return peirce, so8


def flat(D):
    return {27 * k + i: D[k][i] for k in range(27) for i in range(27) if D[k][i]}


def s2_f4(peirce, so8):
    DS = peirce + so8
    CHECK("S2.basis_size_24+28=52", len(peirce) == 24 and len(so8) == 28)
    PB = [[P(E(i), E(j)) for j in range(27)] for i in range(27)]
    CHECK("S2.every_D_k_is_a_derivation",
          every((act(D, PB[i][j]) == add(P(D[i], E(j)), P(E(i), D[j]))
                 for D in DS for i in range(27) for j in range(i, 27)), 52 * 378),
          "Leibniz rule: 52 x 378 basis pairs over Z")
    r = rref_rank([flat(D) for D in DS], 729, qinv)
    CHECK("S2.dim_span_D_1..D_52_is_52", r == 52, "rank %d over Q" % r)
    allD = [flat(D_op(E(i), E(j))) for i in range(27) for j in range(i)]
    r = rref_rank([flat(D) for D in DS] + allD, 729, qinv)
    CHECK("S2.all_351_inner_derivations_in_span", r == 52, "rank stays %d" % r)
    p = (1 << 61) - 1
    eqs = []
    for i in range(27):
        for j in range(i, 27):
            for k in range(27):              # unknown D[a][b] = b-component of D e_a, index 27a+b
                row = {}
                for a in range(27):
                    if PB[i][j][a]:
                        row[27 * a + k] = row.get(27 * a + k, 0) + PB[i][j][a]
                    if PB[a][j][k]:
                        row[27 * i + a] = row.get(27 * i + a, 0) - PB[a][j][k]
                    if PB[i][a][k]:
                        row[27 * j + a] = row.get(27 * j + a, 0) - PB[i][a][k]
                eqs.append(row)
    piv = {}
    for row in eqs:
        row = {k: v % p for k, v in row.items() if v % p}
        while row:
            c = min(row)
            if c not in piv:
                f = pow(row[c], p - 2, p)
                piv[c] = [(k, v * f % p) for k, v in row.items()]
                break
            f = row[c]
            for k, v in piv[c]:
                t = (row.get(k, 0) - f * v) % p
                if t:
                    row[k] = t
                else:
                    row.pop(k, None)
    CHECK("S2.derivation_equations_hold_for_all_52_D_k",
          every((sum(v * D[k // 27][k % 27] for k, v in row.items()) == 0 for D in DS for row in eqs), 52 * 378 * 27),
          "the linear system whose rank is used next is the right one")
    CHECK("S2.dim_Der_J3O_at_most_52", len(piv) == 677,
          "full rank mod 2^61-1 of the derivation equations is 677 => rank over Q >= 677; hence Der = span")
    C0 = [1, 0, -1] + [0] * 24
    tang = [act(D, C0) for D in DS]
    CHECK("S2.orbit_tangent_at_C0_dim_24", rank_q(tang) == 24)
    CHECK("S2.24_Peirce_derivations_span_tangent", rank_q(tang[:24]) == 24)
    CHECK("S2.stabiliser_is_the_28_dim_so8", every((veq(act(D, E(i)), [0] * 27) for D in so8 for i in range(3)), 84)
          and rref_rank([flat(D) for D in so8], 729, qinv) == 28, "kills E1,E2,E3; 52-24=28")
    return DS


def kernel_q(rows, n):
    """basis of {c : sum c_i rows_i = 0} (rows: n vectors)"""
    aug = [list(map(F, rows[i])) + [F(int(i == j)) for j in range(n)] for i in range(n)]
    m, r = len(rows[0]), 0
    for c in range(m):
        p = next((i for i in range(r, n) if aug[i][c] != 0), None)
        if p is None:
            continue
        aug[r], aug[p] = aug[p], aug[r]
        f = qinv(aug[r][c])
        for i in range(r + 1, n):
            if aug[i][c] != 0:
                g = aug[i][c] * f
                aug[i] = [a - g * b for a, b in zip(aug[i], aug[r])]
        r += 1
    return [row[m:] for row in aug[r:]]


def combo(cs, vs):
    r = [0] * len(vs[0])
    for c, v in zip(cs, vs):
        if c != 0:
            r = [a + c * b for a, b in zip(r, v)]
    return r


def s3_symbolic(so8):
    u = [Poly.var(i) for i in range(8)]
    N = dot(u, u)

    def sl(i):
        return 0 if i < 3 else (i - 3) // 8 + 1

    def phi_cases():
        img = [tri(u, 1, E(i)) for i in range(27)]
        for i in range(27):
            for j in range(i, 27):
                a, b = sorted((sl(i), sl(j)))
                w = Poly.lift(1)
                if a and b == 3:
                    w = N * N if a == 3 else N
                elif a and a == b:
                    w = N
                yield veq(P(img[i], img[j]), [t * w for t in tri(u, 1, P(E(i), E(j)))])
    CHECK("S3.phi_u_is_automorphism_for_all_|u|=1", every(phi_cases(), 378), "symbolic in u, 378 basis pairs (Moufang)")
    c, s = Poly.var(0), Poly.var(1)
    R = [[c, -s, 0], [s, c, 0], [0, 0, 1]]

    def red(v):
        return [Poly.lift(t).reduce_square(1, 1 - c * c) for t in v]
    img = [conj_real(R, E(i)) for i in range(27)]
    CHECK("S3.real_plane_rotation_is_automorphism",
          every((veq(red(P(img[i], img[j])), red(conj_real(R, P(E(i), E(j))))) for i in range(27) for j in range(i, 27)), 378),
          "symbolic in (c,s) mod c^2+s^2=1, 378 pairs")
    cyc = images(lambda x: conj_real(perm_matrix((1, 2, 0)), x))
    CHECK("S3.cyclic_permutation_is_automorphism", is_automorphism(cyc) and every(
        (cyc[OFF[a] + e] == E(OFF[b] + e) for a, b in ((1, 3), (2, 1), (3, 2)) for e in range(8)), 24),
          "x-slots are permuted cyclically with no conjugation, so phi_u may be used in any slot order")
    x = [Poly.var(2 + i) for i in range(27)]
    y = conj_real(R, x)
    n0 = dot(slot(x, 1), slot(x, 1)) + dot(slot(x, 2), slot(x, 2))
    n1 = dot(slot(y, 1), slot(y, 1)) + dot(slot(y, 2), slot(y, 2))
    CHECK("S3.jacobi_step_preserves_|x1|^2+|x2|^2", red([n1 - n0])[0] == 0,
          "with tr X^2 invariant: killing x3 raises sum d_i^2 by exactly 2|x3|^2")
    # step 2b: psi_a psi_b with imaginary a, b
    b = [Poly()] + [Poly.var(i) for i in range(7)]
    a = [Poly()] + [Poly.var(7 + i) for i in range(7)]
    y = tri(a, 2, tri(b, 2, E(OFF[1])))
    CHECK("S3.step2b_real_x1_is_fixed", veq(slot(y, 1), [dot(a, a) * dot(b, b)] + [0] * 7) and is_zero(y[:3] + y[11:]),
          "a*(b* 1 b*)a* = |a|^2|b|^2 for all imaginary a, b; symbolic")
    w = [Poly.var(7 + i) for i in range(8)]
    bw = omul(b, w)
    CHECK("S3.step2b_x2_becomes_real",
          bw[0] == -dot(b, w) and veq(omul(scal(-1, bw), bw), [dot(b, b) * dot(w, w) - 2 * bw[0] * bw[0]] + [-2 * bw[0] * t for t in bw[1:]]),
          "b orthogonal to w: a = -(bw) is imaginary and a(bw) = |b|^2|w|^2; symbolic")
    # infinitesimal corroboration of the G2 step
    e1, e2 = E(OFF[1]), E(OFF[2])
    ker = kernel_q([act(D, e1) + act(D, e2) for D in so8], 28)
    n3, i3 = E(OFF[3]), E(OFF[3] + 1)
    CHECK("S3.fixer_of_both_unit_slot_vectors_has_dim_14", len(ker) == 14)
    r = rank_q([combo(k, [act(D, i3) for D in so8]) for k in ker])
    CHECK("S3.fixer_acts_on_Im_x3_with_orbit_dim_6", r == 6 and every(
        (is_zero(combo(k, [act(D, n3) for D in so8])) for k in ker), 14), "rank %d = dim S^6; it fixes the unit" % r)


def generic_A(rng, mask):
    """dense integer A whose Step-2 norms are all rational; slots outside mask are zero"""
    def square_vec():
        while True:
            x = rng.vec(8)
            if qsqrt(dot(x, x)) is not None and sum(c != 0 for c in x) >= 6:
                return x
    while True:
        x = [square_vec() if m else [0] * 8 for m in mask]
        if all(mask):                        # |Im x3| after 2a, 2b is rational iff |x1x2x3|^2 - Re^2 is a square
            y, n = oconj(omul(x[0], x[1])), dot(x[0], x[0]) * dot(x[1], x[1])
            pool = [t for t in [square_vec() for _ in range(60)] if qsqrt(n * dot(t, t) - dot(y, t) ** 2) is not None]
            if not pool:
                continue
            x[2] = pool[0]
        A = elem([rng.z(9) for _ in range(3)], *x)
        r = reduce_A(A)
        if r is not None:
            return A, r


def s3_constructive(rng):
    # step 1
    def jacobi_cases():
        for s in (1, 2, 3):
            i, j = ADJ[s]
            for gap in (7, -7, 0):           # d_i - d_j; |x| = 12, and the gap-0 case needs sqrt2
                d = [rng.z(5) for _ in range(3)]
                d[i] = d[j] + gap
                x = scal(12, unit_oct(rng))
                C = elem(d, *[x if t == s else O0 for t in (1, 2, 3)])
                if gap:
                    f = jacobi(C)
                    yield f is not None and is_automorphism(images(f))
                else:
                    h = K(0, F(1, 2))        # 1 over sqrt2
                    R = [[K(v) for v in row] for row in ID3]
                    R[i][i], R[i][j], R[j][i], R[j][j] = h, h, -h, h
                    f = (lambda M, u, t: lambda y: conj_real(M, tri(u, t, y)))(R, scal(F(1, 12), oconj(x)), s)
                    yield h * h * 2 == 1
                y = f(C)
                gain = dot(y[:3], y[:3]) - dot(C[:3], C[:3])
                yield is_zero(y[3:]) and K.lift(gain) == 2 * dot(x, x)
    CHECK("S3.step1_jacobi_executed_all_slots_incl_equal_diagonal", every(jacobi_cases(), 18),
          "3 slots x gaps 7,-7,0: slot is killed and sum d_i^2 rises by exactly 2|x|^2 = 288")
    # step 2c: basic triples
    ps = [unit_oct(rng, 1) for _ in range(10)] + [scal(s, OCT_E[k]) for k in range(1, 8) for s in (1, -1)]

    def triple_cases():
        for p in ps:
            q, r = basic_triple(p)
            s = omul(p, q)
            gram = [[dot(a, b) for b in (OCT_E[0], p, q, s, r)] for a in (OCT_E[0], p, q, s, r)]
            g = from_triple(p, q, r)
            yield gram == [[int(i == j) for j in range(5)] for i in range(5)] and is_oct_automorphism(g) \
                and lin(transpose(g), p) == OCT_E[1] and is_oct_automorphism(transpose(g))
    CHECK("S3.step2c_every_imaginary_unit_moves_to_e1_by_Aut(O)", every(triple_cases(), 24),
          "10 dense rational units and all 14 units +-e_k, including p = e1 and p = -e1")
    # step 2 end to end
    masks = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    cases = [("mask%d%d%d" % m, m) + generic_A(rng, m) for m in masks] + \
            [("dense", (1, 1, 1)) + generic_A(rng, (1, 1, 1)) for _ in range(4)]
    o, z = OCT_E, O0
    hand = [("x1 negative real", scal(-2, o[0]), o[2], scal(3, o[5])), ("x2 negative real", o[3], scal(-3, o[0]), o[6]),
            ("x2 negative real, x1 zero", z, scal(-3, o[0]), scal(2, o[7])), ("x3 = -e1", o[0], o[0], scal(-1, o[1])),
            ("x3 = +e1", o[0], o[0], o[1]), ("x3 real", o[0], o[0], scal(-4, o[0])), ("all real negative", scal(-1, o[0]), scal(-1, o[0]), scal(-1, o[0])),
            ("x3 = -e1, x1 = x2 = 0", z, z, scal(-1, o[1])), ("A already in normal form", scal(2, o[0]), o[0], [5, 3] + [0] * 6)]
    for name, *x in hand:
        A = elem([rng.z(9) for _ in range(3)], *x)
        cases.append((name, tuple(int(not is_zero(t)) for t in x), A, reduce_A(A)))
    diags = ([1, 0, -1], [2, 2, -4], [0, 0, 0], [5, -3, 7], [1, 1, 1])
    form, aut, fixc, skip, master, nonzero = [], [], [], [], [], 0
    seen_masks, labels_match = set(), True
    for n, (name, mask, A, red) in enumerate(cases):
        actual = tuple(int(not is_zero(slot(A, s))) for s in (1, 2, 3))
        seen_masks.add(actual)
        labels_match = labels_match and actual == mask
        steps, Y = red
        img = images(lambda t: run_steps(steps, t))
        C, B = diags[n % 5] + [0] * 24, rng.vec()
        form.append(in_normal_form(Y) and Y[:3] == A[:3] and lin(img, A) == Y and
                    every((dot(slot(Y, s), slot(Y, s)) == dot(slot(A, s), slot(A, s)) for s in (1, 2, 3)), 3))
        aut.append(is_automorphism(img))
        fixc.append(lin(img, C) == C and every((lin(img, E(i)) == E(i) for i in range(3)), 3))
        A2 = run_steps([t for t in steps if t[0] in ("2a", "2b")], A)
        want = [t for t, on in (("2a", mask[0]), ("2b", mask[1]), ("2c", not is_zero(slot(A2, 3)[1:]))) if on]
        skip.append([t for t, _ in steps] == want)
        q = Q128(A, B, C)
        V = (C[0] - C[1]) * (C[1] - C[2]) * (C[0] - C[2])
        B2 = lin(img, B)
        imd = im_det_M([slot(B2, s) for s in (1, 2, 3)])
        master.append(Q128(Y, B2, C) == q and q == 128 * 2 * V * slot(Y, 1)[0] * slot(Y, 2)[0] * slot(Y, 3)[1] * imd)
        nonzero += q != 0
    n = len(cases)
    cube = {(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)}
    CHECK("S3.step2_normal_form_reached", n == 21 and every(form, 21) and seen_masks == cube and labels_match,
          "all 8 zero-slot masks, 4 further dense triples, 9 hand-made boundary cases; x1,x2 >= 0, x3 in R + R>=0 e1")
    CHECK("S3.step2_composite_is_automorphism", every(aut, 21), "378 basis pairs each")
    CHECK("S3.step2_composite_fixes_the_diagonal_frame_and_C", every(fixc, 21), "C with distinct, repeated and zero entries")
    CHECK("S3.step2_vanishing_slots_are_skipped", every(skip, 21), "executed steps = nonvanishing data, for every case")
    CHECK("S3.step2_Q_invariant_and_equal_to_master_formula", every(master, 21) and nonzero >= 4,
          "dense B; Q(A,B,C) = Im det[A',C] Im det M_B' after reduction, %d values nonzero" % nonzero)


def slice_vars():
    """C = diag(c), A in H3(C) (9 vars), B arbitrary (27 vars): 39 variables"""
    v = [Poly.var(i) for i in range(39)]
    C = v[:3] + [0] * 24
    A = v[3:6] + v[6:8] + [0] * 6 + v[8:10] + [0] * 6 + v[10:12] + [0] * 6
    return A, v[12:39], C


def im_det_M(z):
    """Im det of the 3x3 complex matrix of the C^3 parts, e1 = i, C^3 = <e2,e4,e6>_C"""
    rows = [((t[2], t[3]), (t[4], t[5]), (t[6], -t[7])) for t in z]

    def cm(p, q):
        return p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0]
    im = 0
    for (i, j, k), s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
                         ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)):
        im = im + cm(cm(rows[0][i], rows[1][j]), rows[2][k])[1] * s
    return im


def s4_identity():
    A, B, C = slice_vars()
    q = Q128_adj(A, B, C)
    V = (C[0] - C[1]) * (C[1] - C[2]) * (C[0] - C[2])
    xs = [slot(A, s) for s in (1, 2, 3)]
    zs = [[0, 0] + slot(B, s)[2:] for s in (1, 2, 3)]
    ima = omul(omul(xs[0], xs[1]), xs[2])[1]
    h = omul(zs[0], omul(zs[1], zs[2]))[1]
    CHECK("S4.MASTER_IDENTITY_Q=-2V(c)Im(x1x2x3)[z1(z2z3)]_e1", q == V * ima * h * (-256) and len(q.t) == 576,
          "polynomial identity in 39 variables, %d monomials in 128Q" % len(q.t))
    blocks = ((0, 3), (3, 12), (12, 39))
    CHECK("S4.every_monomial_has_multidegree_(3,3,3)",
          every((sum((k >> (BITS * n)) & 7 for n in range(lo, hi)) == 3 for k in q.t for lo, hi in blocks), 3 * 576),
          "so every exponent is <= 3 and the 3-bit packing cannot carry")
    CHECK("S4.shift_invariance_and_no_diagonal_dependence", every((q.degree(n) == 0 for n in (3, 4, 5, 12, 13, 14)), 6),
          "no diagonal entry of A or B occurs; V(c) is shift-invariant")
    d = im_det_M(zs)
    CHECK("S4.[z1(z2z3)]_e1=-Im_det_M", h == -d)
    # det [A,C] for A in H3(C), C diagonal: entries a_ij (c_j - c_i)
    x1, x2, x3 = [(t[0], t[1]) for t in xs]

    def cm(p, r):
        return p[0] * r[0] - p[1] * r[1], p[0] * r[1] + p[1] * r[0]

    def sc(p, r):
        return p[0] * r, p[1] * r

    def bar(p):
        return p[0], -p[1]
    c1, c2, c3 = C[:3]
    X12, X23, X31 = sc(x3, c2 - c1), sc(x1, c3 - c2), sc(x2, c1 - c3)
    X21, X32, X13 = sc(bar(x3), c1 - c2), sc(bar(x1), c2 - c3), sc(bar(x2), c3 - c1)
    t1, t2 = cm(cm(X12, X23), X31), cm(cm(X13, X21), X32)
    re, im = t1[0] + t2[0], t1[1] + t2[1]
    CHECK("S4.det[A,C]=2i_V(c)_Im(x1x2x3)", re == 0 and im == V * ima * 2)
    CHECK("S4.BEDROCK_Q=Im_det[A,C]*Im_det_M_B", q == im * d * 128)
    CHECK("S4.antisymmetry_all_transpositions_on_slice",
          every((Q128_adj(*t) == -q for t in ((C, B, A), (B, A, C), (A, C, B))), 3),
          "+ Aut-invariance + reduction => total S3-antisymmetry on all of J3(O)")


def s4_mechanism():
    # each factor is an imaginary part: noncommutativity and independence are necessary, not sufficient
    o, C0 = OCT_E, [1, 0, -1] + [0] * 24
    Ar, Ai = elem([0] * 3, o[0], o[0], o[0]), elem([0] * 3, o[0], o[0], o[1])
    Br, Bi = (elem([0] * 3, oadd(o[0], o[2]), oadd(o[0], o[4]), oadd(o[0], o[k])) for k in (6, 7))
    com = mat_lc((1, matmul(to_matrix(Ar), to_matrix(C0))), (-1, matmul(to_matrix(C0), to_matrix(Ar))))
    CHECK("S4.nonzero_commutator_with_Q=0", any(not is_zero(t) for row in com for t in row) and Q128(Ar, Bi, C0) == 0
          and Q128(Ai, Bi, C0) != 0, "A real: [A,C] is nonzero but singular; the same B gives Q nonzero for x3 = e1")
    CHECK("S4.independent_transverse_rows_with_Q=0",
          cdet([c3(slot(Br, s)) for s in (1, 2, 3)]) == (1, 0) and veq(P(Br, P(Br, Br)), scal(24, Br)) and ip(Br, Br) == 12
          and Q128(Ai, Br, C0) == 0 and Q128(Ai, Bi, C0) != 0,
          "B = (0|1+e2,1+e4,1+e6)/sqrt6 is spin-1 with det M_B real and nonzero")


def s4_definition():
    A, B, C = slice_vars()
    q = Q128_adj(A, B, C)
    CHECK("S4.Q_direct_equals_adjoint_form_symbolic", Q128(A, B, C) == q)
    CHECK("S4.<G8(A,B,C),C>=3Q_symbolic_on_slice", ip(G8_128(A, B, C), C) == q * 3, "39-variable polynomial identity")


def spectral_V2(X):
    """squared Vandermonde of the spectrum of X, from traces of the traceless part"""
    Y = add(X, [1, 1, 1] + [0] * 24, -F(X[0] + X[1] + X[2], 3))
    t2, t3 = ip(Y, Y), ip(P(Y, Y), Y)               # t3 = 2 tr Y^3
    return F(1, 2) * t2 ** 3 - F(3, 4) * t3 * t3


def s5_bounds(rng):
    p, q, r = (Poly.var(i) for i in range(3))
    s = p + q + r
    lhs = s * s * s - 27 * p * q * r
    cert2 = s * ((p - q) * (p - q) + (q - r) * (q - r) + (r - p) * (r - p)) \
        + 6 * (p * (q - r) * (q - r) + q * (r - p) * (r - p) + r * (p - q) * (p - q))
    CHECK("S5.AMGM_certificate", 2 * lhs == cert2, "2((p+q+r)^3-27pqr) = manifestly >=0 for p,q,r>=0, zero only for p=q=r")
    x = [Poly.var(i) for i in range(27)]
    nr = [dot(slot(x, i), slot(x, i)) for i in (1, 2, 3)]
    CHECK("S5.trX^2=sum_d^2+2sum|x_i|^2", ip(x, x) == dot(x[:3], x[:3]) + 2 * (nr[0] + nr[1] + nr[2]),
          "tr X^2 = 2 => sum |x_i|^2 <= 1, equality iff the diagonal vanishes")
    z = slot(x, 1)
    CHECK("S5.projection_|z|<=|x|", dot(z, z) - dot(z[2:], z[2:]) == z[0] * z[0] + z[1] * z[1])
    d1, d2 = Poly.var(0), Poly.var(1)
    d3 = -d1 - d2
    V = (d1 - d2) * (d2 - d3) * (d1 - d3)
    t2 = d1 * d1 + d2 * d2 + d3 * d3
    CHECK("S5.V^2=t2^3/2-27det^2_for_trace_0", 2 * V * V == t2 * t2 * t2 - 54 * (d1 * d2 * d3) * (d1 * d2 * d3),
          "=> V(c)^2 <= 4 when tr C=0, tr C^2=2, equality iff spin-1")
    xs = [[Poly.var(2 * i), Poly.var(2 * i + 1)] + [0] * 6 for i in range(3)]
    t = omul(omul(xs[0], xs[1]), xs[2])
    CHECK("S5.slot_product_A_|x1|^2|x2|^2|x3|^2-Im^2=Re^2",
          dot(xs[0], xs[0]) * dot(xs[1], xs[1]) * dot(xs[2], xs[2]) - t[1] * t[1] == t[0] * t[0], "6 variables")
    zs = [[0, 0] + [Poly.var(6 * i + k) for k in range(6)] for i in range(3)]
    t = omul(zs[0], omul(zs[1], zs[2]))
    CHECK("S5.slot_product_B_|z1|^2|z2|^2|z3|^2-h^2=sum_of_squares",
          dot(zs[0], zs[0]) * dot(zs[1], zs[1]) * dot(zs[2], zs[2]) - t[1] * t[1] == t[0] * t[0] + dot(t[2:], t[2:]), "18 variables")

    def chain():
        for _ in range(40):                  # every link of the bound, on dense slice points
            c = [rng.z(9) for _ in range(3)]
            C = scal(3, c + [0] * 24)
            C = add(C, [sum(c)] * 3 + [0] * 24, -1)
            A = rng.vec()
            A = A[:5] + [0] * 6 + A[11:13] + [0] * 6 + A[19:21] + [0] * 6
            A[2] = -A[0] - A[1]
            B = rng.vec()
            B[2] = -B[0] - B[1]
            W = ((C[0] - C[1]) * (C[1] - C[2]) * (C[0] - C[2])) ** 2
            pa = [dot(slot(A, k), slot(A, k)) for k in (1, 2, 3)]
            pb = [dot(slot(B, k)[2:], slot(B, k)[2:]) for k in (1, 2, 3)]
            links = [F(Q128(A, B, C) ** 2, 128 * 128), F(4 * W * math_prod(pa) * math_prod(pb)),
                     F(4 * W * sum(pa) ** 3 * sum(pb) ** 3, 27 * 27), F(W * ip(A, A) ** 3 * ip(B, B) ** 3, 4 * 4 * 27 * 27),
                     F(16, 729) * F(ip(A, A) * ip(B, B) * ip(C, C), 8) ** 3]
            yield all(u <= v for u, v in zip(links, links[1:]))
    CHECK("S5.bound_chain_Q^2<=(4/27)^2_link_by_link", every(chain(), 40),
          "Q^2 <= 4V^2 prod|x_i|^2 prod|z_i|^2 <= 4V^2 (sum/3)^3(sum/3)^3 <= ... <= (4/27)^2 prod (tr X^2/2)^3; 40 dense slice points")
    # Corollary 3: the frame factorisation and its constant
    vals = ([1, 0, -1] + [0] * 24)
    CHECK("S5.frame_constant_V(1,0,-1)=2_and_(4/27)/2^3=1/54",
          (vals[0] - vals[1]) * (vals[1] - vals[2]) * (vals[0] - vals[2]) == 2 and F(4, 27) * F(1, 2 ** 3) == F(1, 54))

    def frames():
        for _ in range(3):
            sc, g = zip(*[integral(random_automorphism(rng)) for _ in range(3)], strict=True)
            X = [[sum((h[i][k] * Poly.var(3 * n + i) for i in range(3)), Poly()) for k in range(27)] for n, h in enumerate(g)]
            VV = Poly.lift(1)
            for n in range(3):
                a, b, c = (Poly.var(3 * n + i) for i in range(3))
                VV = VV * (a - b) * (b - c) * (a - c)
            spin = [lin(h, vals) for h in g]
            phi8 = Q128(*spin)                # 128 Q at spectra (1,0,-1) in the same frames = 128 * 8 Phi * unit
            unit = (sc[0] * sc[1] * sc[2]) ** 3              # frames were scaled to integers
            yield 8 * Q128_adj(*X) == VV * phi8 and phi8 != 0 and F(abs(phi8), 128 * 8 * unit) <= F(1, 54)
    CHECK("S5.frame_factorisation_Q=Phi*V(a)V(b)V(c)_symbolic", every(frames(), 3),
          "3 triples of dense rational frames, symbolic in all 9 eigenvalues; Phi = Q(1,0,-1 | same frames)/8, |Phi| <= 1/54")


def math_prod(v):
    r = 1
    for t in v:
        r = r * t
    return r


def witness():
    """A* sqrt3, B* sqrt2, C* sqrt6 over Z[sqrt2]"""
    r = R2(0, 1)
    A = elem([0, 0, 0], oct_(e0=1), O0, oct_(e1=r))
    B = elem([0, 0, 0], O0, oct_(e0=1), oct_(e2=1))
    C = elem([0, 0, 0], oct_(e4=2), oct_(e2=1), oct_(e0=1))
    return A, B, C


SC = (3, 2, 6)                               # squared scalings of A,B,C


def s6_witness():
    r2, r3, r6 = K(0, 1), K(0, 0, 1), K(0, 0, 0, 1)
    A = elem([0] * 3, oct_(e0=r3 * F(1, 3)), O0, oct_(e1=r6 * F(1, 3)))
    B = elem([0] * 3, O0, oct_(e0=r2 * F(1, 2)), oct_(e2=r2 * F(1, 2)))
    C = elem([0] * 3, oct_(e4=r6 * F(1, 3)), oct_(e2=r6 * F(1, 6)), oct_(e0=r6 * F(1, 6)))
    q = Q128(A, B, C)
    CHECK("S6.Q(A*,B*,C*)=4/27_exactly", K.lift(q) == 128 * F(4, 27), "in Q(sqrt2,sqrt3)")
    ok = every((X[0] + X[1] + X[2] == 0 and veq(P(X, P(X, X)), scal(4, X)) and K.lift(ip(X, X)) == 2 for X in (A, B, C)), 3)
    CHECK("S6.A*,B*,C*_spin1_X^3=X_trX=0_trX^2=2", ok)

    def frame(X):
        S = scal(F(1, 2), P(X, X))
        I = [1, 1, 1] + [0] * 24
        return [scal(F(1, 2), add(S, X)), add(I, S, -1), scal(F(1, 2), add(S, X, -1))]
    fr = [frame(X) for X in (A, B, C)]
    ok = every((K.lift(ip(p, q_)) == F(1, 3) for a, b in ((0, 1), (1, 2), (0, 2)) for p in fr[a] for q_ in fr[b]), 27)
    CHECK("S6.maximiser_frames_pairwise_mutually_unbiased", ok, "all 27 overlaps <p_i,q_j> = 1/3")
    s = [scal(t, X) for t, X in zip((r3, r2, r6), (A, B, C))]
    ok = every((K.lift(a) == (K(b.a, b.b) if isinstance(b, R2) else b)
                for X, Y in zip(s, witness(), strict=True) for a, b in zip(X, Y, strict=True)), 81)
    CHECK("S6.rescaled_witness_lies_in_Z[sqrt2]", ok, "A'=sqrt3 A*, B'=sqrt2 B*, C'=sqrt6 C*, Q'=216 Q")
    # canonical maximisers on the slice, scaled by sqrt3 in A and B
    A, B, C = canonical(-1)
    CHECK("S6.canonical_slice_maximisers_signed_values",
          every((Q128(A, scal(s, B), C) == -s * 128 * 4 for s in (1, -1)), 2)
          and every((veq(P(X, P(X, X)), scal(12, X)) for X in (A, B)), 2) and canonical(1) == (A, scal(-1, B), C),
          "A=(0|1,1,e1)/sqrt3, B=(0|e2,e4,e7)/sqrt3, C=diag(1,0,-1): Q = -4/27, and Q(A,-B,C) = +4/27")


def canonical(eps):
    """(sqrt3 A0, sqrt3 B_eps, C0) with Q = eps * 4/27"""
    return elem([0] * 3, OCT_E[0], OCT_E[0], OCT_E[1]), scal(-eps, elem([0] * 3, OCT_E[2], OCT_E[4], OCT_E[7])), [1, 0, -1] + [0] * 24


def s9_direct(rng):
    """tests that bypass the reduction"""
    r = []
    for _ in range(40):
        t, q = [], []
        for X in (rng.vec(), rng.vec(), rng.vec()):
            tr = X[0] + X[1] + X[2]
            Y = [3 * a - tr for a in X[:3]] + [3 * a for a in X[3:]]
            q.append(Y)
            t.append((ip(Y, Y), spectral_V2(Y)))
        Q2 = F(Q128(*q) ** 2, 128 * 128)
        r.append((Q2 != 0 and 729 * 32 * Q2 <= (t[0][0] * t[1][0] * t[2][0]) ** 3, 54 * 54 * Q2 <= t[0][1] * t[1][1] * t[2][1]))
    CHECK("S9.universal_bound_on_dense_J3O_triples", every((a for a, _ in r), 40), "|Q| <= (4/27) prod (tr X0^2 / 2)^(3/2), 40 triples, Q nonzero")
    CHECK("S9.frame_bound_on_dense_J3O_triples", every((b for _, b in r), 40), "|Q| <= |V(A)V(B)V(C)| / 54")

    def sharp():
        one = [1, 1, 1] + [0] * 24
        while True:                          # polynomials in the maximiser: same frames, other spectra
            g = random_automorphism(rng)
            X = [lin(g, t) for t in canonical(1)]
            co = [(rng.z(5), rng.z(5), rng.z(5)) for _ in range(3)]
            Y = [add(add(scal(a, one), scal(b, x)), scal(c, P(x, x))) for (a, b, c), x in zip(co, X, strict=True)]
            Y = [integral([y])[1][0] for y in Y]             # both sides are homogeneous of the same degree
            v = [spectral_V2(y) for y in Y]
            if all(v) and all(c for _, _, c in co):
                yield Q128(*Y) != 0 and 54 * 54 * F(Q128(*Y) ** 2, 128 * 128) == v[0] * v[1] * v[2]
    gen = sharp()
    CHECK("S9.frame_bound_is_attained_for_non_spin1_spectra", every((next(gen) for _ in range(8)), 8),
          "8 dense triples with the maximising frames and other spectra: |Q| = |V V V| / 54 exactly")
    sg = [R2(a, b).sign() for a, b in ((3, -2), (-3, 2), (1, -1), (-1, 1), (7, -5), (0, -1), (0, 0), (2, 1))]
    CHECK("S9.exact_field_laws_and_signs_in_Q(sqrt2)", sg == [1, -1, -1, 1, -1, -1, 0, 1] and R2(0, 1) * R2(0, 1) == 2
          and every((R2(a, b) * R2(a, b).inv() == 1 for a, b in ((0, 1), (3, 2), (-5, 7), (F(1, 3), F(2, 5)))), 4))


class Taylor:
    """x0 + x1 t + x2 t^2 over R2, modulo t^3"""
    __slots__ = ("c",)

    def __init__(self, *c):
        self.c = [R2.lift(v) for v in c] + [R2()] * (3 - len(c))

    @staticmethod
    def lift(o):
        return o if isinstance(o, Taylor) else Taylor(o)

    def __add__(self, o):
        return Taylor(*[a + b for a, b in zip(self.c, Taylor.lift(o).c, strict=True)])

    __radd__ = __add__

    def __mul__(self, o):
        a, b = self.c, Taylor.lift(o).c
        return Taylor(a[0] * b[0], a[0] * b[1] + a[1] * b[0], a[0] * b[2] + a[1] * b[1] + a[2] * b[0])

    __rmul__ = __mul__

    def __eq__(self, o):
        return all(a == b for a, b in zip(self.c, Taylor.lift(o).c, strict=True))

    __hash__ = None


def s7_variation(DS, rng):
    Z = [rng.vec() for _ in range(3)]          # a dense, non-stationary point
    gz = [grad128(Z[1], Z[2], Z[0]), grad128(Z[2], Z[0], Z[1]), grad128(Z[0], Z[1], Z[2])]

    def partials():
        for s in range(3):
            for i in range(27):
                Y = [[Dual.lift(a) for a in z] for z in Z]
                Y[s][i] = Dual(R2(Z[s][i]), R2(1))
                yield gz[s][i] != 0 and Dual.lift(Q128(*Y)).y == METRIC[i] * gz[s][i]
    CHECK("S7.gradient_formula_at_a_non_stationary_point", every(partials(), 81),
          "all 81 partial derivatives of Q by dual numbers at a dense integer triple; every one is nonzero")
    X = witness()
    g0 = [grad128(X[1], X[2], X[0]), grad128(X[2], X[0], X[1]), grad128(X[0], X[1], X[2])]
    CHECK("S7.scaled_value_Q'=32", R2.lift(Q128(*X)) == 128 * 32, "32/216 = 4/27")
    CHECK("S7.euler_<grad_s,X_s>=3Q'", every((R2.lift(ip(g, x)) == 3 * 128 * 32 for g, x in zip(g0, X)), 3))
    CHECK("S7.gradient_zero_on_all_of_f4^3", every((R2.lift(ip(g, act(D, x))) == 0 for g, x in zip(g0, X) for D in DS), 156),
          "3 x 52 exact components")
    # tangent bases
    TB, TI = [], []
    for x in X:
        cand = [act(D, x) for D in DS]
        idx = independent_r2(cand)
        vecs = [cand[n] for n in idx]
        TB.append(vecs)
        TI.append(idx)
    CHECK("S7.each_orbit_tangent_dim_24", every((len(v) == 24 for v in TB), 3))
    H = [[None] * 72 for _ in range(72)]
    for s in range(3):
        for i, v in enumerate(TB[s]):
            Y = [[Dual.lift(a) for a in x] for x in X]
            Y[s] = [Dual(R2.lift(a), R2.lift(b)) for a, b in zip(X[s], v)]
            gs = [grad128(Y[1], Y[2], Y[0]), grad128(Y[2], Y[0], Y[1]), grad128(Y[0], Y[1], Y[2])]
            for t in range(3):
                eps = [Dual.lift(a).y for a in gs[t]]
                for j, w in enumerate(TB[t]):
                    H[24 * s + i][24 * t + j] = R2.lift(ip(eps, w))
        for i in range(24):
            for j in range(24):
                a, b = DS[TI[s][i]], DS[TI[s][j]]
                sec = add(act(a, TB[s][j]), act(b, TB[s][i]))
                H[24 * s + i][24 * s + j] = H[24 * s + i][24 * s + j] + R2.lift(ip(g0[s], sec)) * F(1, 2)

    def second_order():
        for _ in range(3):
            co = [[rng.z(2) for _ in range(24)] for _ in range(3)]
            Y = []
            for s in range(3):
                d1 = combo(co[s], [act(DS[k], X[s]) for k in TI[s]])
                d2 = combo(co[s], [act(DS[k], d1) for k in TI[s]])
                Y.append([Taylor(a, b, R2.lift(c) * F(1, 2)) for a, b, c in zip(X[s], d1, d2, strict=True)])
            c = co[0] + co[1] + co[2]
            t = Taylor.lift(Q128(*Y)).c
            form = R2()
            for i in range(72):
                for j in range(72):
                    if c[i] and c[j]:
                        form = form + H[i][j] * (c[i] * c[j])
            yield t[0] == 128 * 32 and t[1] == 0 and not (form == 0) and t[2] * 2 == form
    CHECK("S7.hessian_form_equals_second_order_Taylor_coefficient", every(second_order(), 3),
          "Q along 3 dense curves (exp(tD)A, exp(tD')B, exp(tD'')C) modulo t^3")
    H = [[v * F(1, 128 * 216) for v in row] for row in H]        # Hessian of Q itself
    CHECK("S7.hessian_72x72_symmetric", every((H[i][j] == H[j][i] for i in range(72) for j in range(i)), 2556))
    pos, neg, zero = inertia(H)
    CHECK("S7.hessian_inertia_(0,20,52)", (pos, neg, zero) == (0, 20, 52), "(n+,n-,n0) = (%d,%d,%d)" % (pos, neg, zero))
    H48 = [row[:48] for row in H[:48]]
    ine = inertia(H48)
    CHECK("S7.hessian_48x48_fixing_C_inertia_(0,20,28)", ine == (0, 20, 28), "nullity 28 = dim so(8); %s" % (ine,))
    # diagonal f4 action
    co = [solve_r2(TB[s], [act(D, X[s]) for D in DS]) for s in range(3)]
    CHECK("S7.diagonal_f4_in_tangent_coordinates", every((c is not None for c in co), 3))
    diag = [co[0][k] + co[1][k] + co[2][k] for k in range(52)]
    r = rank_r2(diag)
    CHECK("S7.diagonal_f4_orbit_dim_52", r == 52, "infinitesimal stabiliser of the triple is 0")
    zeros = 0
    for n in diag:
        nz = [(j, v) for j, v in enumerate(n) if not (v == 0)]
        for i in range(72):
            t = R2()
            for j, v in nz:
                if not (H[i][j] == 0):
                    t = t + H[i][j] * v
            zeros += t == 0
    CHECK("S7.hessian_kills_diagonal_f4", zeros == 52 * 72, "nullspace = diagonal f4 exactly (52 = 52): no extra flat directions")
    # exact spectrum relative to the trace metric on the tangent space of M^3
    G = [[R2()] * 72 for _ in range(72)]
    for s in range(3):
        for i in range(24):
            for j in range(24):
                G[24 * s + i][24 * s + j] = R2.lift(ip(TB[s][i], TB[s][j])) * F(1, SC[s])
    spec = ((F(-4, 3), 1), (F(-10, 9), 3), (F(-8, 9), 6), (F(-2, 3), 7), (F(-4, 9), 3), (F(0), 52))
    got = [72 - rank_r2([[H[i][j] - G[i][j] * lam for j in range(72)] for i in range(72)]) for lam, _ in spec]
    CHECK("S7.exact_hessian_spectrum", got == [m for _, m in spec] and sum(got) == 72,
          "; ".join("%s (x%d)" % (lam, m) for (lam, _), m in zip(spec, got)))


def s8_equality(so8, rng):
    # Hadamard with an explicit sum-of-squares remainder
    z = [[(Poly.var(6 * i + 2 * k), Poly.var(6 * i + 2 * k + 1)) for k in range(3)] for i in range(3)]

    def nsq(row):
        return sum((a[0] * a[0] + a[1] * a[1] for a in row), Poly())

    def minor(i, j):                         # 2x2 minors of rows 2,3
        a, b = cmul(z[1][i], z[2][j]), cmul(z[1][j], z[2][i])
        return a[0] - b[0], a[1] - b[1]
    w = [minor(1, 2), minor(2, 0), minor(0, 1)]            # det = sum z1_k w_k
    herm = (Poly(), Poly())
    for k in range(3):
        herm = cadd(herm, cmul(z[1][k], cbar(z[2][k])))
    rest = Poly()
    for i, j in ((0, 1), (1, 2), (2, 0)):
        a, b = cmul(z[0][i], cbar(w[j])), cmul(z[0][j], cbar(w[i]))
        rest = rest + nsq([(a[0] - b[0], a[1] - b[1])])
    det = cdet(z)
    CHECK("S8.hadamard_|z1|^2|z2|^2|z3|^2-|det|^2=sum_of_squares",
          nsq(z[0]) * nsq(z[1]) * nsq(z[2]) - nsq([det]) == nsq(z[0]) * nsq([herm]) + rest,
          "remainder contains |z1|^2 |<z2,z3>|^2; equality with nonzero rows forces orthogonal rows")
    # SU(3) = fixer of e1 in Aut(O): the product on C + C^3 in complex terms
    x, y, t = ([0, 0] + [Poly.var(6 * i + k) for k in range(6)] for i in range(3))
    lam = (Poly.var(18), Poly.var(19))
    L = [lam[0], lam[1]] + [0] * 6
    CHECK("S8.left_multiplication_by_C_is_complex_scalar_multiplication",
          veq(omul(L, x), c3_inv([cmul(lam, v) for v in c3(x)])) and veq(omul(x, L), omul(oconj(L), x)), "symbolic")
    xy = omul(x, y)
    CHECK("S8.C-part_of_xy_is_hermitian", xy[0] == -dot(x, y) and xy[1] == dot(omul(OCT_E[1], x), y), "symbolic: U(3)-invariant")
    det = cdet([c3(x), c3(y), c3(t)])
    trip = omul(x, omul(y, t))
    CHECK("S8.C-part_of_x(yz)_is_-det", trip[0] == -det[0] and trip[1] == -det[1],
          "symbolic: SL(3,C)-invariant, and it determines the C^3-part of yz")

    phases = set()

    def su3_cases():
        for n in range(12):
            eps = (1, -1)[n % 2]
            N1, N2 = random_unitary(rng, (0, eps)), random_unitary(rng, (0, eps))
            phases.add(cdet(N1))
            phases.add(cdet(N2))
            Tt = cmat(cstar(N1), N2)
            g = su3_map(Tt)
            img = images(lambda v: on_slots(g, v))
            A, _, C = canonical(eps)
            B1, B2 = (elem([0] * 3, *[c3_inv(r) for r in N]) for N in (N1, N2))
            yield cmat_eq(cmat(N1, cstar(N1)), CID) and cdet(Tt) == (1, 0) and is_oct_automorphism(g) and is_automorphism(img) \
                and lin(img, A) == A and lin(img, C) == C and lin(img, B1) == B2 and B1 != B2 \
                and Q128(A, B1, C) == eps * 512 and Q128(A, B2, C) == eps * 512
    CHECK("S8.SU(3)_moves_any_optimal_B_to_any_other_of_equal_sign",
          every(su3_cases(), 12) and phases == {(0, 1), (0, -1)},
          "6 random pairs of Gaussian-rational unitary matrices for each determinant +i, -i")
    bad = [[(CID[i][j] if i else (0, CID[0][j][0])) for j in range(3)] for i in range(3)]
    CHECK("S8.U(3)_elements_of_determinant_i_do_not_extend", cdet(bad) == (0, 1) and cmat_eq(cmat(bad, cstar(bad)), CID)
          and not is_oct_automorphism(su3_map(bad)), "negative control: determinant +i and -i are not exchanged this way")
    # permutations of the frame
    signs = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    A, B, C = canonical(1)
    mono = [(p, s, images(lambda v: conj_real(perm_matrix(p, s), v))) for p in PERMS for s in signs]
    CHECK("S8.signed_permutations_are_automorphisms_and_preserve_Q",
          every((is_automorphism(m) and Q128(*[lin(m, v) for v in (A, B, C)]) == 512 for _, _, m in mono), 24)
          and len({tuple(lin(m, C)[:3]) for _, _, m in mono}) == 6 and sum(lin(m, C) == C for _, _, m in mono) == 4,
          "24 elements, 6 orders of the spectrum; only the 4 diagonal sign changes fix C0")
    CHECK("S8.argument_permutations_change_Q_by_the_sign_character",
          every((Q128(*[(A, B, C)[i] for i in p]) == s * 512 for p, s in zip(PERMS, (1, 1, 1, -1, -1, -1), strict=True)), 6)
          and Q128(A, scal(-1, B), C) == -512, "Q is Aut-invariant, so {Q=+4/27} and {Q=-4/27} are different orbits, exchanged by B -> -B")
    # full normal form
    witness_signs, spectral_orders = set(), set()

    def scramble(n, eps):
        """a dense maximiser, and its image under executed Step 1; redrawn if Step 2 meets an irrational norm"""
        A0, B0, C0 = canonical(eps)
        for _ in range(100):
            N = random_unitary(rng, (0, eps))
            u, v, a = unit_oct(rng), unit_oct(rng), unit_oct(rng, 1)
            Rp, Rr, h = perm_matrix(PERMS[n % 6]), rotation(rng), from_triple(a, *basic_triple(a))
            X = [tri(v, 1, conj_real(Rr, conj_real(Rp, tri(u, 2, on_slots(h, t)))))
                 for t in (A0, elem([0] * 3, *[c3_inv(r) for r in N]), C0)]
            f = jacobi(X[2])
            Y = X if f is None else [f(t) for t in X]
            if sorted(Y[2]) != sorted(C0):
                return None
            Ps = perm_matrix(tuple(Y[2][:3].index(e) for e in (1, 0, -1)))
            Y = [conj_real(Ps, t) for t in Y]
            red = reduce_A(Y[0])
            if red is not None:
                hit = [p for p in PERMS if conj_real(Rr, conj_real(perm_matrix(p), C0))[:3] == X[2][:3]]
                spectral_orders.add(hit[0] if len(hit) == 1 else None)
                return X, Y, red
        return None

    def normal_form_cases():
        for n in range(12):
            eps = (1, -1)[n % 2]
            A0, B0, C0 = canonical(eps)
            got = scramble(n, eps)
            if got is None:
                yield False
                return
            X, Y, red = got
            q = Q128(*X)
            witness_signs.add(q)
            yield sum(c != 0 for c in X[0] + X[1]) >= 24 and not is_zero(X[2][3:]) and q == eps * 512
            X = Y
            yield X[2] == C0
            yield red[1] == A0 and [t for t, _ in red[0]] == ["2a", "2b", "2c"]
            X = [run_steps(red[0], t) for t in X]
            M = [c3(slot(X[1], s)) for s in (1, 2, 3)]
            yield is_zero(X[1][:3]) and every((is_zero(slot(X[1], s)[:2]) for s in (1, 2, 3)), 3) \
                and cmat_eq(cmat(M, cstar(M)), CID) and cdet(M) == (0, eps)
            g = su3_map(cmat(cstar(M), [c3(slot(B0, s)) for s in (1, 2, 3)]))
            yield [on_slots(g, t) for t in X] == [A0, B0, C0]
    CHECK("S8.scrambled_maximisers_reduce_to_the_canonical_triple",
          every(normal_form_cases(), 60) and witness_signs == {512, -512} and spectral_orders == set(PERMS),
          "12 dense maximisers, both signs, all 6 orders of the spectrum; Steps 1, 2 and SU(3) executed exactly")
    # stabilisers
    v1 = [act(D, A) for D in so8]
    ker = kernel_q(v1, 28)
    CHECK("S8.Lie_stabiliser_of_(C,A)_has_dim_8", len(ker) == 8)
    CHECK("S8.Lie_stabiliser_of_(A,B,C)_is_0", rank_q([combo(k, [act(D, B) for D in so8]) for k in ker]) == 8)

    def generated(gens, mul, rank, dim):
        """dimension of the (Jordan or octonion) subalgebra generated by gens"""
        span = []
        for v in gens:
            if rank(span + [v]) > len(span):
                span.append(v)
        i = 0
        while i < len(span):
            for j in range(i + 1):
                for v in (mul(span[i], span[j]), mul(span[j], span[i])):
                    if len(span) < dim and rank(span + [v]) > len(span):
                        span.append(v)
            i += 1
        return len(span)
    CHECK("S8.canonical_triples_generate_J3O", every((generated(canonical(s), P, rank_q, 27) == 27 for s in (1, -1)), 2)
          and generated(canonical(1)[::2], P, rank_q, 27) == 9,
          "so an automorphism fixing A, B, C is the identity: the full stabiliser has order 1 (A, C alone generate only H3(C))")
    CHECK("S8.witness_(A*,B*,C*)_generates_J3O", generated(witness(), P, rank_r2, 27) == 27, "over Q(sqrt2)")
    CHECK("S8.e1_e2_e4_generate_O", generated([OCT_E[k] for k in (1, 2, 4)], omul, rank_q, 8) == 8
          and generated([OCT_E[k] for k in (1, 2)], omul, rank_q, 8) == 4)

    def unit_autos():                         # all signed-permutation automorphisms of O
        us = [scal(s, OCT_E[k]) for k in range(1, 8) for s in (1, -1)]
        for p in us:
            for q in us:
                if dot(p, q) == 0:
                    s = omul(p, q)
                    for r in us:
                        if dot(r, p) == 0 and dot(r, q) == 0 and dot(r, s) == 0:
                            yield from_triple(p, q, r)
    G = list(unit_autos())
    fixA = [(g, s) for g in G for s in signs
            if [scal(c, g[k]) for c, k in ((s[1] * s[2], 0), (s[2] * s[0], 0), (s[0] * s[1], 1))] == [OCT_E[0], OCT_E[0], OCT_E[1]]]
    fixAB = [(g, s) for g, s in fixA if [g[2], g[4], g[7]] == [OCT_E[2], OCT_E[4], OCT_E[7]]]
    CHECK("S8.finite_subgroup_enumeration_stabiliser_order_1",
          len(G) == 1344 and len({tuple(map(tuple, g)) for g in G}) == 1344 and every((is_oct_automorphism(g) for g in G[::7]), 192)
          and len(fixA) == 192 // 2 and every((cdet([c3(g[k]) for k in (2, 4, 6)]) == (1, 0) for g, _ in fixA), 96)
          and len(fixAB) == 1 and fixAB[0] == (OCT_E, (1, 1, 1)),
          "among 1344 x 4 signed-permutation automorphisms fixing the frame, 96 fix (C,A), all of complex determinant 1; only the identity fixes (A,B,C)")


def sections():
    peirce, so8 = f4_basis()
    return (("guards", s0_guards),
            ("algebra", lambda: s1_algebra(LCG(63))),
            ("identity", lambda: (s4_identity(), s4_mechanism())),
            ("witness", s6_witness),
            ("reduction_symbolic", lambda: s3_symbolic(so8)),
            ("reduction_constructive", lambda: s3_constructive(LCG(67))),
            ("bounds", lambda: s5_bounds(LCG(64))),
            ("equality", lambda: s8_equality(so8, LCG(66))),
            ("direct", lambda: s9_direct(LCG(65))),
            ("derivations", lambda: s2_f4(peirce, so8)),
            ("variation", lambda: s7_variation(peirce + so8, LCG(68))),
            ("definition", s4_definition))


def run_all():
    for name, run in sections():
        start = len(RESULTS)
        run()
        done = [r["check"] for r in RESULTS[start:]]
        if (name, tuple(done)) not in MANIFEST:
            fail("GUARD.section_incomplete", "%s recorded %d checks" % (name, len(done)))
    err = completeness_error([r["check"] for r in RESULTS], MANIFEST, EXPECTED_COUNT)
    if err:
        fail("GUARD.manifest_incomplete", err)
    if not all(r["pass"] is True for r in RESULTS):
        fail("GUARD.recorded_failure")


def main(argv):
    if argv and (len(argv) != 2 or argv[0] != "--json"):
        fail("GUARD.unknown_arguments")
    ok = False
    try:
        run_all()
        ok = True
    finally:
        if argv:
            with open(argv[1], "w", encoding="utf-8") as fh:
                json.dump({"theorem": "sup |Q| over all spin-1 triples of J3(O) = 4/27", "complete": ok,
                           "expected_count": EXPECTED_COUNT, "n_checks": len(RESULTS), "checks": RESULTS}, fh, indent=1)
                fh.write("\n")
    print("MANIFEST complete: %d distinct check IDs, %d expected, %d sections" % (len(RESULTS), EXPECTED_COUNT, len(MANIFEST)))
    print("SUMMARY %d/%d checks passed, 0 failed" % (len(RESULTS), EXPECTED_COUNT))


if __name__ == "__main__":
    main(sys.argv[1:])
